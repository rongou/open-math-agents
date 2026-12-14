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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,false),(1400,false)],[(1724,true)],[(1385,false),(1387,false)],[(1385,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004e002a1d4c10045800d7003600099004c82f00261d541002062004bc2e40261d4c1004a803ad9541004a003ad94c10049802e9948100494032594010048c48802e594010048402a59501003f802e19481003f002e19401003ec02619581003e402619441001ec035d9501001e4031d9501001dc3c802dd9481001d43c002dd9401001cc029d9501001c4025d9501003c4032e5181001c802a61081001cc0261d1c1003a0032d91810000001bc100b96450400e200875470400e000875450400be00875430400b900b65450400b700b65430400b600965460400b400965440400b200965420405001d9518101700a9832040600261cdc10160098735040500261ccc101700876350400a600875350400a100b653504007f00b6533040000002f0401d94d8100284032e49010000000fc100a9822040000001f040261c8c1001d8032d890100000003c1008762504006d00b652504006b00b652304006a0096524040068009652204006b00b432504006900b432104006700943250400650084321040063007432304006100743210407c0190c94101d00643230406c0150c94101900543230405c0150c84101200875150403402d944c101100432170403c010c854100d00432130402c010c8141009004320304000000cf0400002fc10000002bc1000009f040000008f0400001fc1 0x10a965480401610d8654804013f0a865480401f10d765480401ef0a7654804026f0cb98380401f00ca983804026b0cb97380400fc0cb87380402610d9653804023f0c9653804023d0a9653804012b0c8653804023f0cb94380400f80cb74380402380cb643804023309654380401b507654380402350cb97280400e60cb872804022b0d965280402290c965280402270a965280400f50c865280400f30a865280402240cb64280401a307654280401a107653280400b40cb87180401f90d965180401f70c965180401f50a965180400b40cb74180401750765418040173076531804017107652180401eb0a9650804016d076540804016b076530804016907652080403803fb714100c00fedc10402803b72dc100800edcb50401803b72cc100400edca5040000005f0403b724c1006e80372e501006e00372e401006d8032ea5c1006d0032ea541006c8032ea401004cc036a6101004c4036a6081004bc036a6001004b4032a6101004ac02ea6081004a402ea6001004a803e61cc1005fc03f2d881005f403b2d881005ec03b2d801005e40372d901005dc032e99c1005d4032e9941002bc03ee5941002b403ae5941002ac02ea59c101700fb865040545ac032e194101500d98610404c0326184101100a986104006e16300cb7650404402a5d841003b40321d84101800ba9570403002a5d541) (cond (Nat.blt j 3) 0x403b0fe432190403aefb432190403aceb432190403aacb432190403a8ba432190403a6b9432190403a498432190403a2b6432190403a0f54321904037ee54321904037cb54321904037aa5432190401befedcb090401bcedcba090401baedc960904036cfeb65090401b6edcb4090402f5b987409040366fb65409040364eb65409040362fb65309040360eb653090401aaedcb20904033cfb6520904033aeb65209040278b964209040336b65420904033afb43209040338eb43209040336ea43209040334b943209040332f543209040330e543209040174edcb109040172edc9109040324fb65109040322eb6510904016cedc410904023eb9641090402fcb6541090402fab653109040238b9621090402f6b6521090402faf4321090402f8e4321090402f6b4321090402f4a4321090402f294321090402f064321090402ee54321090402ed0fcb9880402eb0ecb9880402e90dcb98804026a0fea9880402680eda9880402660eca9880402640dca9880402620dba9880402600cba9880402bb0dcb9780402b60fecb680402b40fdcb680402af0ed96580402ad0dc96580402ab0da96580402a90ca96580401770ed86580401750dc86580401730da86580402a70cb98480402280ca98480402a30cb97480401340cb874804027c0dcb6480402770d965480402750c96548040273 (cond (Nat.blt j 4) 0x7fad94e4100cabb72d0e4100ca3fb72ca4100c9bb72e8a4100c93b7258a41011a118ee61d8a4100c83b72d4a4100e9eea5d4a41012cd0f6e61d4a4100bebb7194a41012b3fad94a41012abb6d94a4100bd3b72d0a41010cee61d0a4100f93ae590a4100dd2e6150a410128d0b661d50a41011fbed950a41011f3ad950a4100b9bb72cca4101096e61cca4100dd7ae54ca4100d9ae614ca41011d4ffe61d4ca41011c3ed94ca41011bbad94ca41011cbfad0ca41011c3f2d0ca41011bbb2d0ca41011b3fa90ca41011abb650ca41011a3ee50ca410119bae50ca41011932a50ca410118aea50ca4101182e610ca41010fae5d0ca41010f0f8e61d0ca41010ebed90ca41010e3ad90ca41010d8dc2e590ca41010d3f950ca41010cbed50ca41010c3ad50ca41010bbe950ca41010b3a950ca41010aae950ca41010a0c86e550ca4101099082d950ca41009abfb72c641009a3b72e86410099bb72d464100bb6ea5d464100fdbfad9464100983fb710641008fbb72d0641008f3b725064100e80dee61d9064100afae615064100fabed95064100fa3ad950641008cbb72cc64100adae614c64100f8bed94c64100f83ad94c641008abb72c864100ab2e618864100ae7ae54864100aaae614864100edbed94864100ed3ad94864100bcae590864100ec2d950864100cee61cc864100eb2d94c8641 0x1654b21b0404f3953b21b0405f2653b21b0405f065ba41a0405ee65ba21a0405ec65b421a0405f0432961b0404ba852941b0405e9573875921b0404b6853921b0405e356f879651a0405e1749651a0405bf739651a0405bd729651a040567879631a040565879621a040563879421a0405b7758421a0405b8432761b0405b6432751b040533437651a040531327651a0405b0432651b0405a8654ba0b0405a6652ba0b0405a4651ba0b040534876b40b0405a0653b40b04047d952b40b04057c652b40b04057a651b40b040578654b20b040576653b20b040574652b20b040572651b20b040570654b10b04056e653b10b04056c652b10b040570432b10b04056865b210a0405694f3875960b04056a432620b040568432520b040566432510b040564321410b0403a8fedcba90403a6fedca990403a4fedc9690403a2edca9690403a0edca76904037efedcb5904037cedcba5904042337aedc9759040421fba97590403ffeba975904052beda87590405294b3eb98759040370fedcb4904036eedcba4904036cfedc64904036aedca649040368edc96490404ac4a7b987649040364edcb549040362edca5490403e9ec975490403e7eb975490403e5ba975490404f147bb9875490404ecfeb65490404eaedb6549040334edcba39040332edcb5390403b9ba975390404e546fb9875390404e0))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1b65e43b04072e87cb63a04072b875ba3b0406b3987b43b04072465ba43a040725875a43b0406b26ad876943b0407216ab875943b0406fd6a9879653a0406fb849653a0406f9749653a0406a3879643a0406a1879543a0406f5758643a04053cdcaeb2b04053adc9eb2b0406ecb65ea2b040536dcbe42b0406e8b65e42b040678876cb2b0406e7875cb2b0406e8b43cb2b0406e6a43cb2b0406e4943cb2b0406e2843cb2b0406e0643cb2b0406bf65cb92a040668876ba2b0406b7875ba2b0405f2964ba2b0406b0654ba2b0406ae653ba2b0406b2943ba2b0406b0743ba2b0406ae643ba2b040633987b42b040636876b42b0406a5875b42b0406a0654b42b04057d953b42b04067c653b42b0406a0643b42b04067865ba42a04067665ba32a040677621875962b0405ff874962b040562854962b0405fb873962b040672843962b040670743962b04066b5f5875942b0405f3873942b040536853942b0406635ef879652a040661849652a04063f749652a04063d839652a04063b739652a04063963e439652a0405e3879642a0405e1879632a0405b7638437652a040636437532a040634432cb1b04062c654ba1b04062a652ba1b04062e432ba1b04062c432b51b0405b1987b41b040625875b41b0404ff953b41b0405fe653b41b0404fb952b41b0405fa652b41b0405f8652b31b0405f6 0x721fadac101fb2a1fadac101fa9f9661fadac101a8b727a9ac101ca365fa9ac101c9ae5fa9ac1001834a9ecb6a040060cb63b2da81001830d7ecb6a040060ba9fb2da8100182c7ba87ecb6a0407b8a87db6b0407b67b1987db6b0400609aa772da81001824a8dcb6a04006089bba6372da81001820a7dcb6a0407fe6ee97dcb6a0407fc7aa87dcb6a0407fa6eaa97cb6b0407f87a6a87cb6b0407f67a477f987cb6b0407a287cba6a0407a077b987ba6b0407eceb6fb5b0407eaeb6fa5b0407eb87feb5a0407e987fc65a040630dcaeb5b0406b7b97ea5b0407e1dae965a0407e187dc95a0407bf87da95a0407bd87dc65a0407bb87da65a0407b7a7d965a0407b57b787d965a0407b587cba5a0407b387ca95a0407b187ca65a0407ada9c965a0407aba8c965a0407a9a7c965a0407a77a987c965a040729a7c765a0407a37a587a965a0407a0b65fe4b0405eaedcfb4b04077cb65fb4b0405e6dcaeb4b0405e4dc9eb4b0405e2dc6eb4b040774b65eb4b0405bedcbea4b040770b65ea4b04076eb65e64b0405b8dcbe54b04076d875d94b0406fa876cb4b04063b975cb4b040767875cb4b0406f4876ba4b040763875ba4b040761875a94b04073f6e9875964b04073b6e7879654a040637b95f43b040736b65f43b040734b65ea3b04057edcbe43b040670b96e43b04062db95e43b04072c) (cond (Nat.blt j 8) 0x10c9732804325cc601525061b19060c42fd7854f52a5794c5d5028106e327541a041d5082016e66e40f83108041b3ad908241424839641a04ba5ae43e1c86013e8729641a0485d502810fdca38068f25ca810a321080401267f60618402e551c14f72050feb988050a1b199b829d50e010ab06b16d0fdca780407a64b36c7d4fddbadad54fd29479c01d4c901658818003fdf853c418387740fdc98805dc403ee604142100fba850431d50e0100feba605fe18b110a20a61660fdc728043f71ce010fdc878040321c88100c8732041fc9851bc784032195010c854380518c1d5086011aa5bad2c10c964380432590a01565b642109044014e7ad08424107321080403fa42c10f81ad19f94a11b86c01d4842010753218057a0017d0f87438045f9ffd3c12981d5042011e1eb64109043e1cc601739641a0406feedcfebb0406fcedcfbab0406faedcfb9b040062cfb7f2e68101bdb72bae6c10018afdaecb9a040062b72b72e68101bc3b73ee2c1002c7b7f26281002bfabf2628101ce36bb2e281002af6bb2628101b9b73ae62810018226e4dcea98a0406e2edcfb6b040768c97fb6b040060921ff71a8100182287feb6a040061c8182087fcb6a0406b8dcaeb6b0406b6dc9eb6b0406b4dc8eb6b0406b2dc7eb6b040738d97eb6b040736c97eb6b040734a97eb6b0407f0d87eb6b0407ee (cond (Nat.blt j 9) 0x44f81a0f062982fddc05e01a52c8ac928101e66fe15df96916a023f03746ac06346e01da4597ba54a06a5ed52c147b6f501d90db9ef89b818f16665e252e0f40f50f70a57660ca97380429c20c842010adea5210907ad4842410c97218065ee94a81a97b52b065e950a81edba54905ba401ae061e02c5d885a9b4a42a47a47b27ba4720c9743805bbc21cc420107a70014c404167b3ccecd8d20873218041977065ccfc8010c40417670e600eb64507ad0c424115da418e26354a1321540b04507c19daaa5ed0ec15db84032e9541019ad9a5ab421c842010780ca9728065e990e81a97e54b07a9bd52c16b0008cd8d4019485c100532030421cc8201739642a04019084c10a74ee73a230431520b0421d0c601005d4e0f7060fc5fc3d41e10e4192a64cd419345674b962d5b34f96f56f377926f1314af6eb00ea65704bc92290c1ba032a5d2012f9084310804fea5310907ad4c42417a5ee94e81a97b53b065ce94ac1edba52905a980261343f72a2012c5a0a0a87318046005a01acb73c6e86e6220064a43c0037259414a10a200f8744053a8b90c988f12a97f96902910dd48281317520a050dd486810f8430804290c4201239a4c653a05ad03f7292013fb014c046420001d50c814f8061c406e9090fd0ed8004e81820009753505c3fd0c973080401d4c08100c973205f0628403e1cd01 0x11b87e427c3745b256876c38ef0ed2ea5886411d4d908681054210806ea590a4157e13d0754308050d88428102ea50864100942150402a591410096412040190844101db418720ca8738043721ce011b917bdcfea8a07aa7edac1007f818e01211850628c699df09a819375f01281781761a852212b0fc12412c268063f18915b83f46a84e84b45983f71c60112676700c8712044a0fa95dbfad0424112b12c12d67112e131007e83f52f9cf1a817d95814b148088888018223ba7bc5e00c1b97901b41810b80063a42c85ec294909f95ebdde58dd5f4afc19340f5403e84c84c5be401f80fb4bc06c4b400ca963043bc2b93b47d4025d90412ac0a8743804ab4192e6a35ff56b5b51310e62f11320e80a8732804c9d906813af0a87218043a03a43ac3b001f1063842a87ec5cc3d12d5cccb0659019625756232b74fd066c819b000e543205f9032d50a01409c43ac7183c01d4c8201127075310805abdab419b66edeb6310904ae84900190c4414bb6297277b537b0674e106a06b0e1013e8af839d5f00062bc2c42d801d4c8810079c3a92ac1cdb0a0169062c47c5ca5ded9ac68d2f54851cc1d09f4d95a30196c67f6250075200043f8325c8201eb6210905ce5886813475af00ea5430403a951417a300eb547054d83bc3d7a9084241a97b42b04ce1be92b801ce0d4cd695df401bc075)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x41a4186c06e63243e37487ba43a04187b0fc12000a901974066fc6819d819bd06a0696f66fa37854de9ba0e81ba830b71bc0819252a87b467a57446c372061b9d9819c02a3065cc19287ed5019bc6750686f937f4dfc419be17f6f53776e70075326046e8de1ba02d5ee88a032990e0106755ef41928ba9640906ea590641543fb21e010dc8728050b51d419cac86eb4b046b0ca190281528641a05eb03720ca010dc85280723ad0e81c8ea65a05b83a9bed2c1017e81eaa5ad0ec1326410a050c001eb1e91a133d5f7009c01960066ac5b198956e20ca943804d8c1a3a7a75403b2a5017ae062881c4b00dcba405ea4198fdc694306d0c87328041a87d82957b818240018f27a31f11fb2b72ad2af1f3ba95219054ba6541904b0dc952804fe039dca55068147dc95eb4b06996d06c166506b2f31a101fd0197d1f4063a418e500ecba10499c03fae9417721ba6386e45320624282f42ae17e1321ea641ba0b04021cc9010dc9728042f84d51d725ba92c1460fea410904023c7741e27a67e80fec988047addec186f785c4b0a630fc56ec1bca7a100dc984043725ce0119fa42b9946d27d101d88420118ed85c2e99486413ff23b23976762d015c8dc8d89d995b99a88e2996c86c1016b8ca8f80ee1d90de3b258864156b76f2c61c85a532f24a0000c840810532108056c0190599de8186f 0x5085942c1eb6f54b0418f1012f818e82a62ac0e60d97438065f29528116432a6e4001833064d4196a4ab0ca8728057901967062992c018e4063a019203b0068d5880019509c127f2a32a106ac8259086010ca642805707b3f3004210304029950417eb5f1387952b4360c86010e83218042ec4f40361cd0100e873404bacaed7acc1e810182d3315b7ba52109048ca5f294a8114727d00bb89f82d3fb2e82415a3521ba0b043fb6620197cb52a049e0365c8601004fc361cca017e97eb2e10858818bd3b5296dcba40530ba6540905d9cb9c02e40617fc26a060b82a81dc9d1b07806080196b0650b9006540304019508c10c18ac0ca6528049a560a96674791018b73b713c13800b80182a0bb6763b40659dfe0998299ef13068c46726b63210905f847801b6996d0ec10075212051ecc84321c86010018250b66713ad3af0b00658802a590c17f2260064fdfe818ee0bd1f3076321806ea58ca41ba65329050b58e4beda0b5067060943721c6014ee19b1e60864218054e190a817e6fb421090437214e0179d0079bfad082410a3316420a0438c00619818623a40ca6538048df25bad2c10aca65b42b057d4780ce46e80065e819e51a6064ac1a0ab81a5ee9cb17895e93d0fc0fb0df854240c78cfb8183e3a006d060ebfa90864133b1b80048deb00194c901375008d8187043622e) (cond (Nat.blt j 13) 0x588cabc18a96330018a24fc747ac18f85221b7063813f821084201459c43a003fb2941064e0bd03b818a22f00aa06a8df811981c81d019342f242073c1605240649055b05a0387c42907a8192e12c3640c18a62c798f8bfad0c24101cf98e14ca5ee90e811c18293e70020679c336a061d003fb367183f4484ef4a845ac0069f4fe819e5078fecba1907fb2e924136652852c564061c89f88c849848863e223897cb43a0448c03f6061f0d8802ea51c10f77af27b22fba6410904365cca0123397ca43a043f80061cc1975066a93ac18989419a84f50ed4fb063f4fcdecdee5edd558e33514187733dba9f54b049f01c032e02e807a786886806e93c95c0786e99442415eb01cd1a5a0063d804f73ef28cc4196d13a4418f97b37b57af061bc19710669939de6210669018f3066e17b5cb772ffaac1068881b1d0ae86c114365d0a012f2fea6519046d95ec2e990e01017cdecc5dc5e13a418f51b85675e357f001868065a8197f4e05d7e8197d061e819e55ee4f00ca74380550648c18f13e7060e491ba0d8743804694ca13985e075e47245f0064543ba1b0432bb453845ccca5421090404eb0639c19317b1333fa5210905d2e94a8120928b063ec04e8008743404183117e4bf062d4321d0e01064d0186236600ba977057adbcc99db2019ed7abfeb5209069d2d4ac1087421807d5084241 (cond (Nat.blt j 14) 0x1157ed58d93553298a812837150e011e1dcfea5a04010614cdc75eb244b21532cac1012e5e063cc192573553f33300a9625046b06c6ea4842414d79ea5bacac14ba127d8ea95a0615328ac10d854380402a52e3006420304b9aea5882412e85360119c029951415970fa2a12364a6ba64209048d88dc06f4334066881970064a9198a06dbc5e1500a652507ee994a410f62ee4a24a60e20874308048d90d484281234ba62109047f96f479c5d765bacac1feb2109040063881a2d062f976ec0678018f0068ed81c19f158cb018fa3386e66b43204cafc6065e8196843e0ca6548045bcc0ef0054213058d11e91f028c8aeea5d0a413c29c365cc60126023f2310018bd6af4818b96e7327066ec18eb068d93da9eb6b0419eb40cc8be8d2b9068ec4d019b61a3436064b01ab9772103d0f91c885f84900261cc4147d53b2eea550a412b42ad2b1001a3606ae002e951c16bc7760688db8859ae9950a410f1ba6520904390ac801d484012a8feb4219047f8192c46eba42109042bcfbc7f8bfe5f290a81ba97329044f406b476e067ed6d81e2a5ed92c11bb7e97ef46f064d45ccedc4f4aacc9d486810ab0053692ff0a76272b3062b58dc0062a019aa062e81a250629818e4063f019bf52052652207763a066f41847bc6ec6599d8bdb69fadac10ec0af1bfa9952410c036a5c0136532b0a3 0x419f05b816800542100765bad2c11aa7ac33b1694fc13f5be2707282692fd13e001b6472b06d801aa617c06bc50a41a61064d419330629dcf5bd5aedbfd9bc4ec2068ac19ed5b50c19eb1a97b14b71a12fc13e1385bd1ed001b3456a4f806d8d5995f85f4cf55a019b64fad96ea4b0419b32654b533200193a068f0196c06adc1938065d82cc1ba776806a9c28c2d01a6d0b2401aa31e006bb9098784193237a7f806291ce9bc9ae17a99b95f04e0a068b019f606790197e4ba0054201041be2065e421d0820156453e06edd3e0ce1886e82c10c19ad07e974ba2b04aec488ab4af004f3973ba2b0419724f62a72a627163023a620d96ea2b07fa884241012bc1b325bf53b563007541404a2e93273294f40a0330642ba0b07fa90824137e1f612e421ba0b044b91d49f65f2d0a811bc00192b068b4193d0a4739074068f8de52a41967009864104192e069e41b4a808f01941b2b14186806ef45c93b832190e01060cee990864137a0075424049dc7bd0cc6e44a0c9c007f7344a4064981a28064e01bc1a39064a81a7506927c2380617e02f406bb0de81d50c6011e30075434041b251a0068887bcdc81a71325705810c00329950176d1e900dc8700432950e01ba9fb6b05399390ca81ba1b6431090590ec86c10fed878047e5fe520682cbec01cc85017801cc4081a54eb2b04321c4201))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x465632685f93a715fd43e045e55651e32395ff6252ba0cbb84ccbd8bacc95042812ee2746a422a01894adddbccf407f206bcc1a6227f1af1ac4b06641f01f900d066d41a8998980190842012635f43a2066881aa406006ad4188eb0680182053e347b01af1066801ba97701a71210613e4066e01a7c1b173e06e9d388197657ad2c1068c419fb4a7233062942952b499d7d4dfc18b9062be1b290e8127b0d953280470d853280617290e811ee1ec66fd86eb4b06ea5042410d86328047c400ab3ea56d0ec11ec062a80066a5e065d41b7e76517c0f658ee41831323065dc1a79541aaa1a673323a6c7cc197b06b988d17a96ba4b05fd05f4e814c85d13064e914b6641a3847c13107a101c211a90d871080528401d4408112401fc54bcc067b54b41ae208193d3741a31a51c69040c52c622e67726f206b407f052e2c19ec06eac1ae11e817d303658c60117b37214021d5041d85eb4b047088a99cc9ac41a9003808bc55e41a500c98d92ea5082410be1a25e21e01a3d8ea65a0617290a810d85218040067881ba106ef56986f8da43658ca01171001ab57b41bc088b86c85e54917b19981b7f17017e3675a4011c468dddc2d92eccf00065901a66065d8beda9649041a76065841b6a7311680e2fea964904e9060659beea5924136b13f1ab0065413046a45981aaf06af42e82e05bdbf01a2e (cond (Nat.blt j 17) 0x56d7aea5924156006f8c1820061a8ee569bf90842410c87318053e93b372bedac10095819be06bac8e81abc2a9dcfebaa05db4bbcccc19efba9eb6b041c2f63e63863c0ca9528048d7aea55241ba9e54b042061cc192f57f2f82fc066841a77567001a74538e542109045f80381aef066e819ae37b06bfc1afd06ad019207b67a876e76006c8c1b6a2a11692c606ab01aa463e62e0052101041a390698dbac3069841a2b6b36351e2081a3f5350669c5dcbd004fe1b5060a07e004ab43b2e712efea6509045c81a6e53217917a17b2fd1a4001afe5f35f557ffea6529041fd0e0028c84c100a4213059e81a24067b1a99aa1aa81a6e069d95814996f8ebc1d9086015b97e356b2f92ea001ae50669019b006aa89dc4fc437106be5df9eb0186a0d8f17c0eb16c81a2456a7f8532265fea321904006b8c19a2066b81aa827513d06bcc1b3e08dbc1af77620679819fe622628624068e0bc4af44a14904f0187c4f41253ae432236068d99d1aa00066a41aab066ec1b260669c19fd07006ec01ba106777706af048c6b84844a130c1ae2066b419a10619dea5d85c9d8dd6c469c8942ba1b057e8ea18e01a3862062606e068d8bbcaedff1488eb0d808d04d19c84a9a981a34011066e41b819a506eb9dd46b0498198fa419a706aa41b2412106506ae83fc6d9d8c9a819fb06bd87c49901825068 0x43aa1ce0147647228b4f64e8067a8180c34c98f47c236482e14001be506d0704ff06e9119c02a5cc810dca7380559d294b952b4b8c025d4dc10dc953804037260810ea97380436a5ce011794e82fa0eda7380419e10fea7380594b2c6c1952cb1b069fb19681a7dc65a0403fb194146dfe64209048983fb68e01d95e64b068f654a8101a4ec070ec1c2506d95fc818f6061881b2030b80bbcacbad908641287063f41aa1069fc61035a13bb336839642a041a7411ed96017693a42a5cca012e37be1437260e012af6717e53ff3b706494cc99f405c1c3500753120418f7069ec32e02f2a508641219b9388ff0bc4192267c015e5088ffd08004e2413060e0ad81ca97e806cec03fb2d412a706bd4b914fc1bfa0a9731804de0cd590d87318054bd2f4010c40c12ae33852a4b80feca8804fe801cc8541eca9649049f0ce8ec440648d4b772ff92c1dc9fb6b045e49ec0069f2e5f90ec1c97e43b0773fae68127700406cec0112bc00c1af500206be00068f019fa067a0181306bd49901ae62b33003aea54177730432f62d08f9c18ed0639d9a58fd994d26132e2fa38f064a49a41a71062e4045e067981af326206b90ac4a77633c067e036362f82c9070cc19662eb2ec081a705663391a83383230019f741d067941af226106b8cac09eba962905dd0bd891c1c312e92ea06ccfae994a41)) (cond (Nat.blt j 19) 0x405744bfb2d0a4112a339ec964290400e20bf0a606fd92e41b210738019630aa0740643aa07543b481933301b7906c9d785fedb9d4d884281063c81c01c4606ffd3e13e8ce0dc14813b93993881e81ec40a764380419730619d7e401908401069f0c01b8d58d4d419a1062dd94f2cac10c05b75b536b4694e3061bc056a06ac0cc8032590c1964cb2b057d13e14d90828146532d0760a75e32b8002d02dd5981b81bc1fcdc079d4d94a32a590a41a96cb4b053b03ec1832ecb42190419eb0658c1a81f49e506b37334f147ba8d973a05ce9be0eb527a8327510a05ee40070982c42b95801caf4d0a81d41be54a80630640690fa9738041e019019314230a97438057d10f01c625a85ac4e64ea0780643264ee50196673a068d101bf52e068065ca5d32cac1074210804197e42d1d1974cb1b059532c6c158c9d042810683a4252d5ccb2c6c116a371ce81017b01c6f06880192a4dee9ee2a7fb5a810feda88041acc9d50281ed65419042a0c8201a8d653a04007d071f82a5cc2013f8441c2006b915f82a550e017b1365532c6c14a2067d96522001bf107907c52b06006ec11cce3c18fd5e14295754b32f34bb2f1411065481c2f0640719119c01d504813fa00421000401084081007421504dc908419e3007542605d6bc839542a050f590ac42c1642b41b07ed9086414a0115c836a1ce01 (cond (Nat.blt j 20) 0x4caeea1d0a41528072973b10b041ca5ced0ac1b973209042c96cc184360c8201068b82abfb2c42410f80e783a952a05f001cb913a0fe071b94c43b419bb67f4e7073b500e95e712d06cbc96f2a7edac10748402d904c13cef41d360748938c19e7142d0d2790095430041aaa943b20b04f3f8069e41a254f2cac16000c1a63066dc18f953f065061157edbec03195141001cfa067a7ed9042414fc017dc37190e010a5641cb0b053e400e8067e03ad4e005bb12c0f00718148c2fc19ad6714b9072ff29fadac10ba5b80fe0d7543804e80ee41aff06947d073c82989ac8e8369d0e01500369cc810da73080436a50e0176d43d61ce59028164b210a0419e76e1a74cb2b06a532cac14e9076739420a0419ec067c82b7b27edac1739542a041a78d7ec95a06a572d2c10b90da95280400fb06fada0bf065f0196c381c3f070ece972a590641065066fca9649046844fc395cc93805973b41b05dfc1ae50edb97805cf81874062b8ecc369cca015712370720019a406ad15f95d818a8061f03b61ce0100d8732042892f835d90e0157fecb41090559bb7f2a2810fed73804057d36437d5334a006b8c1cec06e941b335ed0609cea81f4ed850a70fda738053cb6bfb2281fec9649040064ec206ec41aa756f061c4b01bb81ceb43b2d4ca41118951d69f72d681066a8b3c2944b773fada815f11fe 0x49bc182fa93b41b0418b406cb95d0e36a57106c1060ccca5442817f24e1001d291a91aa068ad0bc3a41d74535075c8eec1cc1a39181b2300b41030650ec42c1062e55cc28c1833069ac29cd069e54a04d12fcdc52f99b418bf0aca9cb43a04ca5502811801a50e40097313041da216f06896a4f2c6c1953cb1b0436a4ca0106b0da9538041ec292a532c6c1739541a04182906c8c1a61329410a041f12cc2508420107e069b4017b62867a0ba0818f80e756906a068063005e989d9e41b39623065ac29cd8d5842adf841881a65018a04f4fbd0a16f84bd4ac1b6e0b8075dc19fa075841fdaf959d498ff81d2c068281cfa070c01bf406ef99e02a590e010fb062c50d049c1a7d00b64330590ec42c143e4ff0d7ecc068e41aef7330ba53d081a8033a0c012d0a85790a9075004bc312c0a75780a8fec954904007490ac84bc4c82b04d0ae06e005ff170067c5ad53f4f98ffc4982bc4d138c1d38072c0c00dca80076a3adac15ef5fb1274290fa8738050a42a1cc201a7dc95a06a3fada817b14a106600b6423041981a2c726874cb2b054bc2f01a392a04e806a0f406b86a5b2c6c16c48dcca586c132b1274ef1ad1290058c595aa94344a41c7953c0f8067993c81cf86dc073c01b3a0a4074ed2e03d17c84e03b2a0e010652c1b3106c8d7b4372ea201064d0b941c0361cc201070320))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1065d019bc1637341818625b55b9007d8032a5941074e40329d84162f2ba4ad62b077901dbc67d6e11a31706a1065c41b23066e4a160731954cb0b065532cac14fc5b04f8421cb0b056cd4a11a0ab4fb803ed91416f3ed9fb6b065f710a810ed973804006b85dc41b291b04f6007ad291888193600dca84051e56076c895b74ee1bb5fd469673079886f81aef1bc43a06dbd3e10cc18af11ca54c6810053103041b65063bc2c01aff1340ec56d0692f81647250b50079d2817f9aa99c257190e8109aacbd8588196306bd44c82e55ac01e51e40e9235fcb43190401e35ba47c1286e21763806711e2076f801d8c481076fc6b04806941a6206ed90dd1c01a4c6e066eca9631904e1b30c2dc19856a31750ee0096530043c41a7e0e20e0006f86f41cf25b566b29af5b062841dbc1a9066fc19717216fb46106df46a81a6d06bd4193b7f7060fd2063944e9694bb818657de06096a56d06c14f34c01ba1bc1a0073c16cc766921aeca1af0fb076e81a3d52f0b30759c1884e0bb0606ea5994372e9e01079973b21b04cf03a0e8c1e83b128a9ced0ac112d62e0f606aabfb2c86410ba0a40bc6401b61b700a873205ad45e81cea5ad66300dca8205b1312e50769c032a55c1ca9eb6b046983c90061d81db117e071e8a73a641a056801d90420136c0fd138ca54209041a3ffecb409040372d141 0x49d81e3e06bddeecce41a7b076a99b41adc8c1a4182133f07f33a5393604fb12106fbc1b670043211041a780769cea85b17a079c1e3006916d35ab19a29f259281a8c964a05da819018c1a7236767acaeb98a041841c6f0feca78041c700da843807b23edac13e10e442c1d7ec85a05406fa05fd8c90e084281a82c91b05cf6a0a8101fd81e01c3e0d8b93bc187c962cb1b040070f01d7b0d55c1a66061e1400c962504026500dc95404cd41c39075e18ed96f10718c3b6a1e010fda83806a1b2cac120032a1541a54cb2b0436950e0100da654047dafeb6a07153acac136400a0da853804186a538621a041be1036bb25681dafec5a044d806e34aaa8dc95a076bae62810a85438043fb69e0132406cfd0ba4872c2c1063b00075881aaf06c57566506d18022d6bc068c81d616240dca83805ae41aad7715e1076e599d6e403729c017246621f40e15ae686b9ee01dac00a87300420bb01ae08a46e002a1cd0107356f4e406aa55ed38ddb56d41dbb077c01bfd47e1f14b72d79801950941068b01a2a06dc81bb266c0b46ac0bd150839521a046062c772c8424152a572cac11a700c5d082815a00bb064ac1b6501d997b16920e550681641b20b04e06d88076307798ee17801ba31e457d0a832180401fb067d41b33a96b42b05fe9886d02c1063f60e5886815650a831080401f70779c1dbf) (cond (Nat.blt j 24) 0x1069e01aa4072e9db81cee2b05a80a7531804ad41e77008743605da0182a06d90e98eb32d0c42415ebfb4310904186c22d4e5064072e1f814d9d6ba0b207f6e0762072f01941980078fcb801df46b730186507b88a07ae01ee707aa99ac1b61076941a690708c1ba306a941877069dc032d490100b92030419e900b52130402e484c1065adce419774a14db8c1cb907889bdcf1c183f0a75308055fa0c6482c10d4f5a8650ac86c1063c802b8078dc1eba00b95370402e50c41060e5989ab4372a1e0110290299e802accfc03fad1412bb07cb99c99f29d72d2c1062e01aac001d775640da87180436a0c601065bea32d0e8106aa0a9419642b600ab98e81a7106b8c7e8ce01d3b066f429d4420177807e07c072b2a1b2d2c1086431804183a0d5b80069a41a3d060955b4db50c6c82c101cdcaa01ea0075d81c67071f41a3b068bc1ab10608d9998a07a41ee400b42130402d080c172b6694aa4fbfecb209045fcb2109072d0842411ef96dcb4a041c79071d59ed9dc1cc0071801a281e2726069b01d6f071d99993e6e60c864106df41b7906d9436a0ca01c96fb4b05bfda8c2a190e0106e86dcb4a059ec3b618a01001b41825001afa079841ee106df81aea7be06c4fe6370d8ec1bbc63e070e01aa2009e01af97bd4fd079801a7d076b19bc1b5c941ac1823643b20b04206ee80273272 (cond (Nat.blt j 25) 0x4ca01f2f301beb06d0678c1c6b062b49076d41a3707c066dc1ea90a9531804182607bd41ba807e07ca402e14dc106bac1deb06af5e8d3ac1b77061ec18790676fd07dd819274f407206cd41affed96429041e17a01ddfc20c6c82c10750f50f300706f981cb200b321304187100cb3240403202ff07cbc406f8c02d884c1077916c418b65a926b06d881af82f5062884941924096210805b98c941f78001e6e2fc2fd074981cbc06ac1106df8e062881b26061e01f39341bba10900d8654041e383f736606bec1bf16ba3f86e107a0d964280499c0079ac5072e4a06edc02194d8128187e06ee8d06de81cf07f86f20b777a00a86540402a18d010e706bd81fc18a207001e947061ec6066941cb5061c41aff077901ceb073fc4fce56b6bb06fec1bf1062853e802f22f32f518187a1419a4072d0187006bf9df81cfe7740eda9780437673bfedfcbaa041b2a07023f6b8061f81bf800bc83061dc2066841cb1061b41afb073eca06cadadc8f81bf7061f40072c02061b0506dc81a0c01dfc4072bc1aaf076f8ae5de52b8b84aec62660ec86c10d831080402ea776072e81cfc060d1db11bc36a5d20106cd4076e7741f800ed984047e01ca9069f41db806dac4a4787b2c84241066079d1cf9af87ec02e5771072d41c6f074b4186d7672b92a0b9731090402e6775076d037261201072901b2c 0x5ab018fb0097433041a7c06882a532cec1749531a0436a506010874108050654c28100da0da8dac1bc186a3c1b6406ad9fe0372a120107c8c1b2f1b62e607da01c2d072b58b59b819f9067dc18f16a81ea5ad4ac1eda9629041b3507d3201e9063c41a2b26ca95b21b041a761ea067c81db8062b8746ca9cb54a050e54428126000d901eb83612c18a90680729c1863202fdb901b2906abdfc46c0b801f730709c1981e295f60097623058c10dd88681075fcbe8ad11c81b67076cc18a9543b21b04fc419a4eb97429065d2d4ac106cd01b2c33a97cb54a056d4033c101f6c06107081f078897bc18f416300b642104032d0901793cccc4d880079f0ce9fa4ce4cdc032dc901741c7c00b7203042a5c820107d981bfa6402d880c1077ed7a018ed06bec1f2407c801aed06afc1e002d480c1281d74241df0075e81d78005320104a801ab966a06cb4ca8bf4025cc841139a93b42b04192f13a54ce419e711eb4ab8edcba836a4c601067d0c6588281634004a19d84e0c5d8828100207cad1071c01a3839a98182c1e2001b7d07bac1efa401bef062c4d0778c182b06994a081f7c6f406d5f206b84032b10f06fb818b0066e8c07ab05060a81ef906eb01c6e0a206bc01df006b89ea13c01b7c07cc81c019e606ce81b3e06cd97b81b1c89adc1b2c0773ee07efe431090403ad0c81076001e77))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x5ba41bb876f0a0841be006f919d07474070c81c300054303041dbf063dd2d41ff4176a1cca4132b4bf7836a55201ba95329040060eceb01cc9064dc1ff6063c41fbb0b0073bc1dc1c6f064c41a3b0ae07fd1b91da81ffc06eed9bd0c5882c146e070b01dbaca96329041faa631b20b041bba079b98ec1db63a00e5849631a0418ef06acc2a1d06011505d4c2810a8410804007b98183306b063a41fab0a80719c3a41a3f07ecc2981b01ce706d07e88917d6eb1cdbc19ef068cdaf01de776212d063ad8fc02a1d101141b6c0bf064a82a10c2010a84318050dd44281069cc1aaf001ee107bcc28c1e64631067073881a040a872080419bd071841f7c6e5369068b41de1081fad0a0069706981c00060b01db636606be1ed0de01b7200df01ef0379063063841fab0a0072fc19c1e6162e06d84187b060a41ae71e82f80600f76fc481ffa07fb1ac87681b41bcdb019e307ec81aa906da46077b418e36b56b6066cc1da10b1eb97329052ac1bae06dc01e2e376531b20b043725d20197cb53a0403777818bc07b072e9b0f26f706dc01bf806df10e929c3bc19c7c4037337607a061d5a07ed01b7d301b6f06cec1ae10608c788bc9d062ec1f7d072e42e41fae3c1aa332e731920b04d98183a279a95cb3b04306fd41a7d437319540a043ac18c7b4036f3720a7076070d41cb50778c18b96ab (cond (Nat.blt j 28) 0x4fc818f4501b60062882b01fae068a84cc1ff36ae07ac130700a97418041a2b72e4f9065079942060ac1c27065a4ee1ef01da3001ff176c2b207ab818b641eec2065a0edc1da200fc8fbc1ff076b2b1062d4f6b47ba061ecdd01ead063c41b3d061fc8f82063dc193d074fc1d7f2280d98d489584db81b6f00fc4fb81fef76a2b0062d0e7b9061e818be373063c01b3c061f88f462302276f50da972805985480db01b6d073fc8894fd0c72c2c10ed9728041ce797dc43a0418f000fb0187507a9c18eb06cdc1879238075f434fc36806da5fdd972d0e81062c8007da4fa81873075e4193907a941fec134b932109041d7a062b89a41d898c8654c281073fc36a48601321b40b06a72cca8100f84f91207f89cf4a8c4079fc18e306cbc1871230141bf506fdcca0ac066fa232061fc18ab1c80ae0b23b725fbca2cd80c3403e03e34418e2a96cb2b041b2d061bc1e41f7b067dc4801fe073b2a10f87308041e7c07e948b59e9eb01d4d22f7f83b406290b0053205041bf13242ac007320005bd4187a062982a54c20100953020429c2ac03fb19c17e7a93cb2b07f994ca413360da9308076a7996c1001fb50a09c1a2877f078e801d0c58106be47d4006fa01c760a08c0150c58100ec81fe20b7073d81c7606de01f82d41e818f8401938064f81abe069881ffd07fec1af000532000402d8c841 0x153b3a7074e81836651cb0b0418f1010a41dd09818b8064a01a01b74062d83801fe2068f859c7f81ffd068d9dbc1f310cfb5fc01e7a073d81a78069a01a6e37b737723074c81d305a13f867e282424481e7c079981aee069c01da873f06da8067f679069bc1aed73e0769c1b69001d509018b64274c1d6807ab01f2f064981981b72062d02f81fe0068f05941feb76d49cb47072a01d6406ef01c2c064e8193477a7ad3f67e5e64210905fa96a02a5c860167a3f8062b8fe9cf01e620d9f325f90ac14e042b3fa0108c192206db818b07696bc3fa3fe06492e5f90ac1429010841bcff818b0064801801b6c062b82e01fba068d84fcd075881ea631c9c1f2907a901e7213518437373b2cfc19d83069901a68431678c97e54b04007dd81c760a0d42833075981bec6eb7380e27236766ec00ff81b0fec18fd741b69062ac2d41fb7068cc1a2b069b419a7075941ceb0a676b973cb2b05cecfb5da403fc06a3f9063edb06d9c18a90b307ed41a3113a201d3d07a847722068a5d882069ac19a50758c1ce906fc41e217693f773a0a27683ec001a4fecfe01e6c07dd018fa06d9818a87616b4dc9fe6b0403f99541071b01e7c602c01fb2068b84dc5074e81e7e11bfcdadccc33f4b97e54b041e35068fc282c074fdb91cc5b95bf0006fb01d2c068e969569969d6a01e78001daf22b0799403f5063)) (cond (Nat.blt j 30) 0x41ab2ed7fb6b0418750ed743804193074dc62a045621cb0b05e81cd1dac00b4466463185e81ee906595bfde061f42941bb1063cc3f41fff069ec6901a732b23fe4366bd5763e200eda84041d7406ed0dc833b706ad01df07b27a37b1076a994b2c2c1061bc192b002c4ed84997c6d5084241002bd1850f85d41eb206581be99061e01bac063b88d828350a0069b8ab41fad060a023f33f96b85713bd3fa073901bb033506ac01aa63b373b124075b004600ae43d17407ac4193f07f06eac18ed0f707fe41a7517e0c19028a67660a97428041d68075a819741225ae073981aba010f82b0193d07d069ac18251726f758187506ea418eb0f507fdc1a7317c0dca8280428662a90e5069d15896fc676b069f0021cc98100874260428710749860098421041c273b633956a18cd50e484281002990e019370776f140186f0e0069bd6e94f5aa41a657ff16c07aa41ba306394a901afd00972130428ab072f8b069f81d2208ecd59c3063f1cc48d01d622f20f22f1332076c0a06db00074841cb906184fc418fd0028d0d49869972cac1063f4187716807a95593b6bedac1063e03fb60e0122f83da92a06a4b2c6c1076a550ec42c106d903a90e548281329001ed0b50b058428a1072d01e7e14192c06c06de018ba0e407f981a6216b279733763074e01b6e0e8076a8019440c1ba96109041ae2326 (cond (Nat.blt j 31) 0x106395d0a1d81d2f060855c58c0197b064dc23ed2ed2e47b20bf6ff72d5be42a070ac1dbd5fd0e00769cafc19b12e00e20e1012b43ed2a9c074b8182062f064d8ffc19ac7660a506390287106fe0193a2f90d195c916f50810a58ec1c2a081de8066c818336aa0a9569012a41935076ecaf01c29065e418b72be065ccb80b060c82a15a0afdaa419af012ac3e419aa7640a306389a074b1ff98b4196e0b70ea06fd819381620a1901ae00a1b402150d811e82f62d6e909857b0085321804025cc9412b33aa072ad9532cac1062c8196e00192f076d41c230032105045c82077a818818b0065b00078d427ae07ca41de30ba062bc4001dbe654cb0b0418ad0dc652804047d47f0ee4a007485fcd88819293f20a1a0286a06596ea54c24127c36937a37e414bd8b401084041061801e23141ae57a4078bc3076d4e88be0ca5506812fd001b7d00b5403041f207a5011e81e25739521a040254848177c0b211df9eb81e29329521a0459002a4c90106decbc01dad0038d1d4025cc8c17ab0ba3e0164076acc654828106de004720e0065c5cac1a818a90b106ef418ff1290a0ac1aa71b02be07c8c1ee307a9c6992078adde0d06ae41d81dfd0fa0054211041aa85ff7ab5f3009742304dbc33ec5a0064d4dac9b50e548681002075f44001e2677306ad028a1fb62109041db17397a5770001e24771 0x40066c5ddc0066c08f40066bd3a404fc4b7013ed1c00066b037260a01013e04b004f74e20059c372c8601013d03cc04f600dca950404f400dca9104006685da004f100ca9670404ef7a800286200976430400a1ac187700283a1e600283c00985370400a1e402dd4dc1004d0032d494100283300b85270400a1cc02dd49c1004b8032d0941004b0032cc941012f12e44a8f0688c1d3d0a29019bb0fb06bac1ae90709c19690608818a34300a4c87181a6106bbc1a69062841de10699d0a15843b44069ec1a37079ec1e77075ac1df306d8c1b6106ef41afb3e10d8720804bddca54c281012d92e03a8196200fdcb3041d67073bc197d06cfc1b3b52806bdcbc1f9804b408a067f81964066d91ecbb579c3a004b62419fd066d41c210658cc89dbc1e79432072064d41bff070cc18a5422071ac19fb0cfd4cf0f8cbb1ee8672700321000419ba6240788801220a0a12d019b32e00f317272c079dc193306ffc1961320430074de98b2c6c1070c0ffc6067e8287b068fa1ce98ac1076dc1877012c43fc19b006ff0193e2fd42d079d0036a58c12e2062ec192f070b4ff019f5074cc1dbf76906fe43bc1abd061dc3067dca9428a407b87dc64a041aee06bd01a767bd7a9068e8e80183406c88fb9c803897f838c1da8066c804ae0fc4ab066b43b41bf9064ec594286706b8cbe9d9c28721ec0a6)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x14bb0a37d2b92f92ff5fb25281003c03f81af20a5d418b1774073b81f3c130068d01a7007cc01ee206106612f42b001aef0ac0ef0fd06bc42972137063841d0196c27a065a1ce50868107bd018ad319420a04006bb03b03e81aee07ba01dac06ae8282c06594688ef018be062b40082b03003e01aec0a5b41aa46b562a077d01b30003dc1aeb078941b3106ca43a41aa30a00c1a2d87dca4a041a68078641b220e407ae81ba807290196b1ba003d41ae90788e1e950e8106cb83982969077b01aa0062201ae606cb001d50d816630a7a01e01f37077bc1ded66964d4d20618d0841bb1067539621a059eb63b2968107c66916cedfca5a0553698a810ed543804006bfc297a0bf069e513c1bc2ec1b81af906dfc1af558196207ce400c840c176a07ac18c6d02c106f95ca58c6810d872180401e3331015cd9c00573dcafb9b040571065a00570065ac056f437015b8ef0056d06988056c4b8015ad1bc056aa96ca4b040568a95c64b0405663e001591e8801b2a8dcb2a0401b074dcb2a0405601ae17f006b54fccf001ac53e43d006aea132cac1006a528c01a82fc0069cda001a60b2006954dc5f401a4a83cb2b0401a2873cb2b0401a0963cb2b04017e863cb2b04017c472005ec1aec005e81aed005e41aee005e01aef005dc1af0014a2a5b2c2c1014981c6d014941c70014818e404ff62a 0x107c06cb1aa900c20669419a90a8bc1b721f5162063b418fe060f9a8c4f1f901aec00206b943881a734324d5884e41b2d077a42bc19f106ab401c4a81ae4481fa8069903841a7243156107bd02f8e204e01b2c079981d6207a06ca9aa028aa1a10a6b42993c81c03b61c60106406dbc1c2f072b41f7b078c5ab81c45f819efedb2109069536cac12803b695010ed540804012406af8c07e881a3e0bb069b10ad4ec1eee0b821c86582c1074ec1cc1b2317a13106c941e3f0a6981fc1ef913d070da9fb6b0419e800fda84041aa30fd8718053a01981ca46c1b66070985d69532c2c107dc419d53718a8175f001ab70b406995090517417c0a7843f41f7b068dd4d01ee70b1821960b043b608601074cc1ac1afb12906bf41dc1be30a7883800361c901064edea06804cc00f912706bec1ab33c46e463907bc41af908193a0be001ab238363812606be8297b6e3076e01af8064cc19350818ea07fc01ae00f8065c41977066b01d685a20b2068c82bc1a60063e46c4182a1b066f5ba5a9001ab13426376e20f70b9062e0c07d84286d06c9c00f60818b777a1c7a0006abc20650f10e20760b20a6b83d4187806fdd1c81bb506ecc1f7d0a1ad0c44dc1c800b10bc0f412206bd81e300a5dc1aae07006ef83841a3c06bd19c86f490625a21418e6181971072065b435d0860187da94a052a01db04ba) (cond (Nat.blt j 35) 0x41c311273780a7caa172d2c1edfb98a042a761c18270719c1b2d24b0018c28ac0a7cc4f920a4ec19fc45006106eb01e7a0a7d450a3a029610689828263bb07ff81a340a7edb8429d50a0156973f063983062dd2f51cd6dc19a14b506ab52f97981f37432653cb0b04286c00180015085816bd73c0638c28a80a7bc4e8d0678ee5084241342936067dcb701ba707fe41a2f0a9c01ba92419ec071841c29165060842e41b273a707fec1a23edafc9b043b614e013e00c3d6a371968100fc02a14860185dcb4a0617710a8107cb10b4006e8429fc7ed07eb41c6906dde5b2d0e8107ee81d780140a1f429e206cfcfc819b806e9419bc0a988008292b067b01fee2419e049ae81b3e0120a1ec29e212d0a78028b70a3f81e650c1dad37f401b7b281ee308e075e54fc283b078a41b63067801fa530044287a0a6fc1e640a2d828fd00fecb7041dab37d201ee10a7804ace06de429e206bec297300c9545041bbe143136075c802e5084107ecc1c2d06fbdf9c18b2002a1972d0a810a0ddfbc3942a6c066e80061d019b8077881c2a07ec250b2c6c1079cc024286e0a1a81c2e0a40da8728041d6b069bc0066d0014c84c1065f0016b0dc6538041eb5077ec1b35066c8197a07ddc19b1002fc1e2800c96450419bb07ef4006b981a740f90e343313a06cb829af079a04b1407ea958c1a66074c01d64 (cond (Nat.blt j 36) 0x107bc41a33629073841f7307d8c1bf9064c048e5932c6c10a191242b06d0a85328048063101ef906dbc032504c107d901d2485cb43a0418a20028641a1b710e8154187e07484ef65072c2c10a863280418a40028e80a8b41f6a06fc1706e0a5dc1a380a0e81be007cb81f3e06da0fa217710e810698d1001f428e606c0a5d41a361429220a0e15905902a2b0a088372d0a010dcb438042a7f1a4079a81a2607d981f3a06fb03d8f84f902838a8dcb3a05e3fe001e419a647e001e10181f2b07fa450a3f419c2970068c4283353f0a3842a28173121381ee107ff41df1066fa50ac42c15220c1a60edafb9b057ad4dc1e6507cf41a21001d42a711760a2f8190296d068b828300a3e94f0d0054212041fe507c9c019484c1241ebc07fe01dec495cc1f22063882971068d828363eb0a88c5b82aa53f70f6a8dcb5a0402a148014270eda52805907bae9772d2810ed85280419ff4e1068cdce950a81fc941090419f70c1f33001ac29fb1660623ea06a0ec94380508c1f310718c19f50180a5841a220a0902967068b028b20a7e459175819c3d41a01bb206ec07077881fee076b01f3e0e406db02874062f81862060a54060983f82a58c6010c18b0073e418f1942cb0b04182e0019950a4f819ff513101dbf07fac1da90e10a1c428af0a7d85841901baf0a0842964068a41b69060fc18bb4419f4 0x107e9818b10a4a028a4065bc6b01ab206a981de4572ec6fb4b0436a14a01666d8ec65a04281e9400828680a5dc2a710b006b070d01eb207eb81a6e0050e207ca42867078ec1a350a8ec1b2d4791393f4067ec196307a8c29760a1f46c029b407de4187607ab41eab17107a9d7f05b874784a07794690a8070d45bc3f6a1e0116f46adafc95a051c327fada8146b7ae002f930abd01ea507acd20aae8e1bf3c2a6c07c941ea907a9c685d9c29b6069dc287916a42b47776e76d070c4196716c34242d1300a18c1b41ea3474002f52381f2407aa11341ea60a6d41a760a1e05a51d81c3016b42a17b0abcc1aae16c00dc65405dcc0315094100c532104293f5a107dc45ecfb0032a0cc116a00c8327042ae0008532104032149010a8421804032a15c1a8dc64a045810dd0f119000b21c60065421042079e829a9069a8286c13d07be019ea079e15b82a2222e22f07da02af11723e3065c57ac5884d908000b01440a29c28a50a28c1bbd3aa137076fc19312f40728c5d81cab2f60678c1f61261ed8fb6b043b61d201002b41ce246d064b81bba002b029310a3d41ec1a7d0c18291f20a40aaebfb1952413f80a5ec00620790a6881a630a3cc1ffb482164077b41beb0a0bc00a90a3c81e029a1069881841ffa441bf40a19029a7069b01a7a0a8dc5a8eed20aabc37250a0106fc4c072a41f7d))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x10719920a6a01e7a06d8018a80abfc1ce80a75328041aaa062cc2871070dc29f6152c52cc1badd96e43b042a58ca01074b45d4197e07fdc85d4c2810778000f80a68c19700a1af72fd0ec11be1c7a10a428b20f043f073f01d2a42f0abc45e41ff44e42f80a96218065b2cca81003d170aa907bc2dc60a2bc3cc6c01c3d1e54266211bb24297f079c41b37061fc1f3b1fb062dc1a7e16f00eb9450418bd7630a4d06e01ba60a190e7a40a75218041ba34a94a70c1aa09832109042868439429001cf31a947e342b1ec400ef4828aa17b0628c78108440a5e81e6c06cc8187a07cd81e68069881a73081c3007af82af1069e1cfc1ba206e81e8129880110ee0a2a45e818a20799c1a7207cd41a610689c196f07fb46d478c30a5e41e6b06cc418790a9f019634ad065c13fd98c44b81818b1069e1395cfb21fad2c106df958003c3b01f3306894196d0a680287106cec58c28a71b3079941e2d07faddf4ff81a3f0a9941b374a32c1a7028614196e4fd661061c0c85d02c15e50a6a41ab6061b76bfae681062d260ed0ac17e7017d41e6d070cc1c2907adc2aea1a20a0fc1a71062ac1a76062c81ebb1a11ad06acc347614291ea400e728297b0a28855f40a1b01e60181a6b07cb81a3a0a9801b3247e13e3f906cd9de01e6c079f81a7406f07dd81c32070a01eb60aba46841a72069c05881fa2 (cond (Nat.blt j 39) 0x7613a4ac10058028c1d429eb066e1f07aad744297f0a2c41c210a5a41f770abc08ec1fa70aca81aee063f41f3707ce42a380a8e86d373ee628106ac558d1c4292200dc8720403721d0106fe87d1fb849402190c010a61ed293c53cc3fb696014f706fe8029d4d0143d06ab41a428a7076bc1f21074e41d2d0a731080418280fc0a2a01cb20668429508601738621a0619324ac1a5d864a0761bacac10028f84aa4e146a46e1bd074d818f50f60a1894e108681318420a0419ba004c01cc29390abe08b08bc2af60a5bc28a10a2ac28a30639c4aee0c842410a29028a6b732109041c77071d41c3f0c76328043258ca014419ae0a89371fedac1071881bea071b05fd39d0f538918d3811cc012a06d0a5a42b2622d22f0ac9069029330a5edf0a6d41ea706db418b5066882aa72310a09db987981cf5076953ddc86d02c1821b40b041c71341ab60a9532805bd032588601066a828790a1ecc9c1c35070ff65b90ac107398f17906ed90dd2f2a32cca814b90da82180401225c7a430a4b41c6d1a917d0a49d3841a2f066901cf507ffc1de7321760b053ac1d2c0abec2872077b13b01a334e24f00120a2ec3fc6f01c691ac062d07c42ab20aac07ec422717c0838cd073fc00ff0624310acfc1967063801aa33bf06ab50890e90cc1ef00a39003729c814b34b5001803f42ae33c28b80fc1b9 0x10a3b2a3250e814ea832910b04ca1042810a386a13246c1005f83847e429a92c1fb50b30a8a419f606321080419e306bb01b2807dc81f7407dd81d680a9d42a771f14af241f6c2307c1aef0a5801801848d0182e062141c3a094c829624f452b4b8227064fc18a80a0c800bf242c41fe3533723538070ed2a01aef6a2079d41f630a2ec19e5862cb1b042830061e68f618a810deb001790bc181b241f40a69019bf07dc85075e81f680ae0a89019f107dc02a711ed4ab0a9cc1f6e066f81a22075902b29274225178064b5ce190a81067805bd2cfb6d086410a2d8293c079c04854b128c1abd52ea75db4b0400a9bc1fbc5790fd06dc801740b70a90a7fc19ec0ac909bc1fbb07307afc29b30a5f428e506b065241f2b07be41eed07ad428c1b221ea735578070cc1f6707db41d3f4a6072d41dc1ba3070c41f6f52b52a13c00a8532041c6207ce037294e0106bd84d4193585c942a0697250a81064d036948601dcfe98a041bf5e96fb4b04016c0af0a10a7dc19e406b07adc18dd070b429bd00fdc93041fa207ba01bae063d82afb26607ec8c07d801cb47f50738019f70a53218042b7007dbc28a300b9433041f7007db04b06f4b07d901c6647b0a4b019637fa4a400c864504196077a0a4b489403fb25c14fc4fe369d7652c1a5d863a0697610e811fb516320a051f41de4077dbfa484241)) (cond (Nat.blt j 41) 0x401d88481217420a041a6f0a3b81bba1aa006f050739c2b6a63a076a41ded5290698028bf06ca001bb10ad03c02b690acf8b8828b827963900b6403041d2b527077add901a3e217640a0401b80ed0ada0acc19460acd4afc9c8282d0a2d49d002e508c1074801db606d901e240a7e029f6076f08e41f2200a872404aaca804f82a084201066b81d20829631a041cf1077f488c1a3d006cc3d81803a02a3e07cc01bf6064f81a2b0a9802b632ae22e0a7d029be582bf30a1e8286e073f02e01a61068ec6b41a350a1981e220aab41be20a0d08a53948073d028620aed41b3c0a1c81eb00608c28f2071915a870a5b81c70072884b802a1488185c943a0437294a01066ba97250e810620da5328041881c35008a029ee72e065dc49c9c81b787621000ef0e12270a7b593c2b3c2a70a1cc1cf51a6077ec282d0a0fc2aa60acf88a029b70a19c298aa41a340b107fcc1ae52750acb428750a8dc1f2906fbc193706bf8a06ea480a3ac499cb43561563628070f6572d0e817fb07e9801aa0ed6b72250a7ac283d0aa908812f01df70a6d428650a5bc036a1c814e4060e82190420106690ca1906810688838d3bc1971a85cb3b052f89aded828650e30e10029b00adac1ea2632b10b045c02ac01a30e61fe0a79028360a9f47e52d4293e071801c620a653a5380a5a13e82fd2f81e22065fc1ffa (cond (Nat.blt j 42) 0x470656dac40181881c34005341c39005688437210a04011b07cb8011a0a39400d90a68800ce541b6100350d06d8800ce473002351cc00920789c05854c29f22f107db01c287ec07f980085b419b5002071b001d007f940181a7f007343729d201009281e21009077d802c2aad00b22146500a22000a8742040207f836a1d2010061fc069f401ca88018af00205b40213c801c1d240060a7a401429ea0040a7b400c29f00020a8ec01f10adfc283806ca84982a7c069a5a073f08e0187a242a300a6b01b7706de028260a2f018a10abac1b7f2677b2523072b830a5881b79063806e41b75075a84ed582a0f24ac1007bc4c87602b7d06dd428240aba499548558c2836073e81b62072b81b6a0ad881bf05ab5a6768124068e9980292e5a80a2e9ab01aaf06de8a801fbe73a842a054f558d68c1b721a200842130697259281a82cb1b075fb296815676e20120addc309dcc1ffe074e801e808282f441cf3068cc3f42b765355a10a2cd8e41a3406dcc292756707784012a1e72bd369972d2c10a0b4f073c41b39061bc1aff22d0fb0add06077dc1b6e0b0981b6a07ec41faf53553357f06f8c1be1061d81875074e53e01a6f27412e277a8c543a054e0c868166000c85340402a14d0157912f57626f12256b56c57256d56e062c401e10adbc600b64270490a09c1af9069842bb706990021d0941 0x400844c1bb200420da3d972a040101941ef50061cb972cb1b04015806ba76cb1b040105f9f8801174a80070620a5e00))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
