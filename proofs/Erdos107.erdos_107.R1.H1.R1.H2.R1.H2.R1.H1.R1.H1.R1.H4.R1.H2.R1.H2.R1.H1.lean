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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,false),(1400,false)],[(1724,true)],[(1385,true)],[(1387,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x42dc4f032d94601001ec32e0c601004e032d8c601002b832d4c601004d032d88601001cc32e1c201004cc32e54201002a44b832d9420101700fedc50405403fb704101300edcb50404403b72cc100f00edca70403403b729410048c032ea54101f00cb980040000003f04036a6101001b403661c4100000017c100edc670400f400cba650400e700fb9650400e500fb9630400e300eb9650400e100eb9630400bf00eb9610400bd00db9610400bb00ba9670400b900ba9620400b700ba9600400c380032e194100d0b300b986104050032e954101200cb9500402402e6144100700a98510400b300a87550400d30025000af100261d541002b4000007c100987530401803ad94010040a900cb65404000000cf04298032d94810018003a5940101e00a9650040700261958101a009865104007f00cb94404007a00cb64604006d00b964704006b00b964504006900b964304038025951810019402e58d41001b8032d89010018402e589c101f00b96250407402e588c10000002fc1009652604006500b432504006300b432104006100a43250407c0250c94101d00743230406c0190c94101900643210405c0150c94101500543230404c0150c84100400b9615040000006f0402e584c100c004321504028010c84c1008004320504018010c80c10000002bc1000009f040000008f0400001fc1 0x400b1edb6209040265fb96209040263eb96209040261b9642090400e3e65420904026afe43209040268fb43209040266eb43209040264cb43209040262fa43209040260ea4320904023eb94320904023cf64320904023ae6432090402380af654320904007513fedcb109040227fb96109040225eb96109040223b9641090401a098731090401ffb963109040179985310904007f65431090401f9b9621090400b9f65210904007965421090400a365321090401fef4321090401fce4321090401fab4321090401f8a4321090401f664321090400f80fda9880400f60eca9880400f40dca9880400f20dba9880400f00cba9880401620fec6580401610feb65804013f0fdb6580400c2ec0082f0013b1e00dcb65804017a0dc96580401780da96580401760ca96580401280dc86580401260da86580401240ca86580401b50cb98480401b30cb97480400ef0cb87480401af0cb95480400eb0cb85480401231a80cb65480401a90cb98380401a70cb97380400e30cb87380401a30cb95380400bf0cb85380400f717c0cb653804017d0cb94380400b90cb84380401760cb64380400ec0cb54380401750cb98280400b10cb87280401710cb95280400ad0cb85280400e516a0cb652804016b0cb94280401660cb64280400bc0cb54280401620cb63280400a10cb871804007f0cb8518040) (cond (Nat.blt j 3) 0x40226fe65329040224fa65329040222ea6532904037dfeb432904037bfea4329040379fb94329040377eb94329040375ea94329040373ba943290403712e3987432904036ffe6432904036dec6432904036bfb64329040369eb64329040367ea64329040365ba64329040363336b9643290403612ae986432904033f000000f061d90ca4100cf3a550ca4100ceae550ca4100ce2a550ca4100cd8a966150ca4100cd0cc61d50ca4100cc86a7d950ca4100cc069f9950ca4100cb86969950ca41005ac8d7fb72c641005a48cfb72e864100beffae5864100be458fb6e586410058c8b7b72d064100bd7ee59064100bcfae590641004efb6d5064100be49ba61d5064100bb7ae58c64100bd49aa61d4c641005b79950c641004cc7f7b72c864100b97ee58864100b8fae5886410098261d0864100afee5908641008e661508641008ea61cc864100ae6e58c8641008ce614c864100597d94c86410058f994c864100afbed0c864100af3e90c864100aeba90c864100ae2e90c864100adae50c864100ad2610c864100acbd90c864100ac3990c864100abad90c864100ab2990c864100aa8485950c86410039c6c7fb72c241003946bfb72e8241009dffae58241009d42ffb6e58241002fc6a7b72d0241009c7ee590241009bfae590241009dc7b261d4c241003efa994c241002d45ffb72c8241 0x61d6582c1012cd0ca582c1012b908e1d6482c100ffa14e482c100ffe1e59028100ff61e54c28100fee1e50c28100fe61e58828100fde1e50828100fd61e48428100c914c9902c100c894c5902c100cc9485902c100bc950d882c100bf14c5882c1011dd0c9842c100ce14590c28100bd94d90828100cd14590828100cc9458c828100bc14d90428100b895188428100bb14d88428100a98dc3fb72ea4100dbbfb72a64100db3fb72a24100a80dabb72e9a4100da3fb725a4100d9bb72a5a41009e3b6ea5a4100d8bb72a1a4100d83b72a164100e989cbb6e5d641010c3aea1d641010b8e8ffa61d641009b8ce3fb72d24100cdbfb729241009a8cd3b72e924100ccbfb72524100cc3b72a52410098bb6e1d24100cb3fb71924100cabb729924100ca3b725924100fc3fae5924100fb88e3b6e5924100c8bb721924100c83b7255241008cbb6e55241008c3b6e1524100fbbae1d524100f8bfae58e4100f808abb6e58e41008a8bd3fb72ca41008a0bcbb72e8a4100893b6e98a4100bbbb7258a4100edbfae58a4100ed07fbb6e58a4100ba3b7214a41007f0b9bb72d0a4100ebbee590a4100eb3ae590a41001e8ca661d90a4100c93a6150a4100ec0c9661d50a41007c0aebb72cca4100ae3b71cca4100e83ee58ca4100dfbae58ca41001b0bee61d8ca4100bdba614ca4100e88bde61d4ca41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x173cb62a0405e753cb62a0405ba964ba2b0405b8963ba2b0405e3943ba2b0405e1643ba2b0405bf943b62b0405bd543b62b0405bb43ba62a0405ac96ba42a0405b7543a62b0405b2527875962b040525874962b040520854962b040521873962b0404fc853962b0405ab843962b0405a9743962b0405a7543962b0402684f7876942b0405a04f5875942b0404f3873942b0404ee853942b0404ef879642a0404ed879542a0404eb879632a0404e6859632a0404e7879532a040570758642a040571437532a04056f3e6543642b04056d3e4543632b04056b432cb1b04056a53cb91a04053a964ba1b040538963ba1b040536962ba1b040561432b61b040532962b41b040530964b21b0404aa854961b0404a8853961b0404a6852961b040535432961b0404a5873941b0404a0853941b04047e852941b04052a47f875931b04047a852931b04052647b875921b040476854921b040477873921b040472853921b040473879641a040471879631a04046c859631a04046d879531a04046b879431a040469879621a040467879521a040465879421a0404ee758431a0404ec758421a040370532641b040362543621b04036c532621b04036a536421a0404b8964ba0b0404b6962ba0b0404e1432ba0b0404b2961ba0b0404b0962b40b0404ae962b20b0404ac962b10b0404b7432b10b0404b2427 0x40624dc7e65b04066ab97e65b040668a97e65b0406f2b87e65b0406f0665987e65b0405fadceba5a040668d8eb65a040666c8eb65a040664d7eb65a040662c8db65a040660c7db65a04063ea7db65a04067da7d965a04063a6bfa9cb65a0406386bda8cb65a0406366bba7cb65a0406346b96b887cb65a04063262aa97b65b0406306b4a87b65b040154880114b400d5800096cc062a6ae623987b65b0406ac87ba95a0406aa87ba65a0406656a887a965a0404e8dcbfe4b04067ab96fe4b0405aeedcfb4b040676b96fb4b0405aadcaeb4b040672b96eb4b0404bc5a6dcbea4b04066eb96ea4b0405a2dc8e64b0404b4db8e64b04067686cb94a04067485cb94a04067275cb94a04066da9cb64a04066ba8cb64a040669a7cb64a040667a5cb64a04066595cb64a04066385cb64a04066175cb64a0405b7a8cb54a04063296ba94a04063a5af875964b04062eb96f43b040478562dcbe43b04062ab96e43b040633a8cb63a040631a7cb63a04062f85cb63a04062296ba43a04056e86ba43a04062857d875963b0402ec57b876943b040624579875943b040577879643a040572859643a040573879543a0405fc758643a0405f0b96ea2b04043a524dcbe42b0405ecb96e42b0405f7943cb2b0405f5843cb2b0405f1a8cb62a0405ef85cb62a0405ed84cb62a0405eb54cb62a0405e9) (cond (Nat.blt j 7) 0x5bd535ffc8fdb5a043f21c201141a552a58a810fca878046cafdb5a0401341d0918dc8f9ca4ea0ea8032a55810fdba580432950e01a54b62b04012b12f1250fdb98804f90688ff98c48e031d50e015ea6aceda9509057ddbcc036a59c10630ff0fdca78048c1984fb86c08992d54e43f721e010796ea0e70bd0bf0750c85438043f71c6010fdc728043f71ce010fdc70805027a22400c8712040321c88100c8732040321c0810754108041d5086012ae2321aada6410907ad904241307a85b64b043f6ea2013700cba958043edad03f6e1e0185ba64a044c58a15b87ec6003c87f032a10e010ca8538043f6a16011f7201d4c8201569021ea5828185a964a043f6a1e010ca8528076a3992c1266e642109041d48420100ee4d957a07c4dfc4f4029d51010a754380429d0c6014a11f00785e9016d372ffaac1019f3b73eeac1019ebb73ee6c1019e372bae6c1002f7b7ee6281002efb3ee6281002e773ee6281019afb3ea6281019bb72ba62c1019b373aea281002c59ab73ae6281002bf6bae6281002b72bae6281018fd99373aa6281002a72b6e628101cabae7f9ac101ca36e7f9ac1018f3b73edac101c93ae7edac101c8bae7e9ac1018db72badac101a93b7ed9681018cb723a56c1018c371fa56c1018bb72b996c1015836eb996c1018ab727996c1014f36e7996c10189b723996c1 0x15a20e20bb0e718d00cb8cc14ca586c10e70c85328042e216a50e810feba8804600aadbe018274b52356e86f26e02b30be075321804fa19a58b4394ca0000ba870046baea7992c1eba960907aea586410ca9428061ea50e81421960b04c8819c017b1a51a16ac07d0fb66c73d07847543b2ab6bc0bd1790feca7805cbd16a754ab803f6e90100fdca6045586f2a57992c113512f0fdb858042a41e402ea14011a10b13f5005d05f81c50d07c91b8b6a12a871ae5ab42d85c81d51888919a41d83d03b9d846108a8a81fd1d57f7de0b40600a1ea62109049f418d200dba6104fd99005ec5c41b90c47bd1ac867e2a506f6aa0b316f0723f767a2a30c87438056a4dd81c83c03a9cf403aa59c10790c8730805a941d001d4c0014235b0ea95309050c7da65a050005a8fc19fc036e554142f1254f46ae2235260c8731805ce550681005b85b05c19dd8edcdd8b419818c2a059019d098790026190414331f543f009862105bb59c418c9e01800399514120f9cf942e42a150e010a86438042a190a014665e156b06d0790a04742d9edcea18a814270fca738072bf6e2810036730ca87380459c5ac4fceec1b0016413a5cfe86e10d199c9b81d50c60167e6724271e957262e1ef2657b9e6431090558c1d4c42010732108054e588681db6210907b5884241073da6210905f54ba62a048eed5358ac1))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x55e82884e8000642100581650ef6253f22b007d13d3664cc9904281770ea9410904eb8022a22177e77012317b304906843f726201061bd9ad7ad3d8c880194844144c006532104ce94b8ee8673d4303e0eb9420907ae5086410d148c59082813ef0e500194190198390ec801002590c010096437049d41802fc18818418c384ebc0007543404aa49cd4e418380001d4c90107013406290700a85ba94a0616e90e8153666b2a4129005bc5a5ef0285ca83214c2013848918158ba90842410c9643804f83aa590a4100187056f2fe6f96355b5853ba2b04ee49190ac01e81b013e0ea1a66f57211681627b507a7b3741c9cec186a4f83c186e56d2fc6f70ca854804321506016315b1549631a04ed4a52f074310807ad8c4241ea63109050903214c601a85b63b0616a58e81853a62b0616e98e81612c4a6aa01b9c32a1d2011e71eb1bf216006e82f04d1e94f72d060f13a89a9bf5e9d023813a06c00ea643046844bc5dc1d50c2010b60a00bb1780be0e21818276235a3431620b050d8842810a0eb9210904db5bc03b03a43943c5de906a4eba96290401b377e21c9818354e326317b12900ca87605dfc82300ca754805bd0adcaecaf42f8d0e5b85e64b05dd43fae1e0167e0d9d0c2bd0e60bf0eb290b6e9f996c130077800eb64305bfc182e4bc23c6ef77900e9643043b01d826343ef0e4 0x13a86a716700a91fa89ec5f47d41f96ad6c4186607c6e66665710e00b021794217e0b546b0b84bd0b90bb0bc0bd0f60e80018655ec6656e5063a4be17fc38c5882846c46a86d83d439c04e90e40c85408043857f402a02777e600fdca4045e07c01dc18b95785325ba006542104ca51660381e16943258c601101d884201054210804ea01dc07fc5b532529af0019480410c8520804cc418be0bb1c2882bc6992dd18c1cfad084241fe421090616a50a81a96b42b076a7f92c1767016b4bf4e950841b44cc1bc07e563306a6b30761a10e51a9006320305c980258c9012ea006fc18a85a92f96206a476a060c0dac3258860129d8d3e21aa50e811cdc42f45f038068431a472264b9c2a58ca01006ed7f018a43ed528641a07ae504241521743218ca01009b448cda42d85d10ae16a58a81127551e80eba964907b6a5924100a9645042cdfd48f036a1ca010fd363102c05b90944891d7ad8842413ea16d8ac100ce8d885b42c5aa6a16d0ec1a96b43b045c0dd1022ea5042411723bd008c04c86c07d07b86a9ff438803a994c10609032ea5e017f35204be23c7b57a777776573957806513164e3343f233a23aa590241ea9641904aa0806298ae0db8377976733a1650a928c85902c1285b0edc006291b85ba42a04288321486013f64660f300cc469c685fd02e5fc8a94d94af44d3ad908641) (cond (Nat.blt j 11) 0x5ff819287246a05e75a528906e21b83aa54ca4154187b2667e90c1b9eac2b0bd0887b6a15241487e9301fccb88186d1e423c7211c1ad9f59b43b498818af17400ea65704039950c100ea5470418b47ae33b2eb062916c55bc1866060e018287f60bf4a33e53ed3eb7fa0bb0b600b9c18692be1e057ec8db95a048ddbf0019500410650bd57823c1350ea1f51390751831d4ca017362b91b1f6e56811bb186fc8f078c1d9ea56b15a83a4da0d9818273fc07a0b01fb00b88ae46ec8cc2e8a849dd600fdba505e94f063ed5e0bd15d17f0db050710a7532804ad69f6e56811b70feda78048ac1c402b41b622e5b666f6f3063dddec9c89f12885061ac8a81f1ee4b907c76a3996c1eda8649047a54e190a8100ac06c88a97d0d903f728e011b02ad0a75308053d93f02c81c0f9829d486014eb4390a32108068f214a8100accaa8c1ac2687b72240ab1819303f83be5e05ba6f56755a45a0411e88b03f7292011aaa4c963a04a98290c42010a75318053a002a532326d1a71ff0b01a31e92652a31ab1a61af1fb0be33b15c986f802a41a626226c7b12241fe061c44d8186f3c03fb68811f90bc1003ad91c1073302064a03ec2b4ce86edc8c02a12ff7ae1a32211fb061b84cc03a991c107100ba953048f5ee0186a539642a0443b21a117c3a823e0754208046a868fad9082411bc1a67bf 0x55ec3854a46945d93bc19b774c963a0431cc42010fdc74805988033533b2376e02f36ba00c854405d95edc19b82b42ae0648479818ff464460061d43210c6010a73208047f548a9f210e817ea0fc1bf2320c8421804aca12e98a81265063d212a58a81a84b62b05ff16ac6a1234032c22e2a66b72ee060d4ba9cf419b02360618c8c8ce8bb018f100c754405fe8a0ca95480472ac07c0a2a4c853a0447e20c7421804243a4301b901dc9bc95a53dc284057807b6f1a3c752a050ac000dca84047a5684ccc006496ea7996c100ca853045ec798c9002ff2212793bae54ca4127e063ac6c18e8df06d47f098802550c012fb1fe27f2489c6c12060d078c88ccaccb4c84af418e257b1787ec0ca95380432a50e012fdeba954907aea50a410ca973805ce550a81739420a05d940060e802e551c13723ae3aaeb95429045065cc1dc881bf88cc3dc6f90b402f2370065e819780075424043f001d4c80122914ea8e9ae57992c177001ffcbb87c09a161ac6790f9244007532204898321cca0176d3a200bd1ff0bad9d8da48bcba47b06cc7a44d07b49943d89ac18b817d2cc346a418240ec6e6623201b89c4f489b47b87c47d4e845064e9cd9ad97840259098107000ba922043c018be7b800a9421043e958803f13f31f41b222701fdcb9818711e82606710f1266062cc5e061c8063d003ad51c1)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x100311c9c500e98df45f89fcbdce32115ad46337062dbae7d96c1feb954905c9032550e0100de59950a58dc2b4ac82b8842f00de09e8bc803fae5416216353f566ffeb95390418a34aa2ba3742772ec27406587fa54ca414a30f83273292acfeb6429049dc9e49e8ac0a909f49f8bb05bbfaea5a41064e0186201ea55e9fc418b1eb9f64b0403793701f62722ea1710a32274c19b7066d4ec0eb18b1bc45ec5eb95309041cae5790ec10e12a71277bf36c7e9387d49be56e90e8133f06488bbd7f44a4183c00db0dd45b4f066cd8c18a09b8b999b9c9c19af2232ec064e47f83254ca0149a9d4e56cc5bc60c8d83812968f258a81062842f0de0bb0192f230060e4de8db84c47940372369109acb8cc066b19ac5a819b062d416c45b5285153d6253a53a97a8066b88807bd69c5f4325486010bc1ee5790ac13655f70fb1ee268060d87063f0ba4ce448c036d36f3662682e02419a9668167066b58a8d5ae16a47c47e394e8b6e73a23a6066ac7f47b019b9731428eb95209043cc29d482010c75208045dc3d83dcd8656e90a81db6fe4b047a09897c4cd4ccc18f62e3060c099c9909e03aea56d0ac126a07e27d87a953a04036733e062b4d94187b1f52602b800eb95304af4192a1ef13e3bb06c16067906066d009853105e006543105b99ae8bd4be43254c2010c9531804e1419a87a472462f 0x154e0dc87080419ba294958a56e5485c07118193a4af08192e38182c7a83a126d72f2e01ca8cb94c889e81cc19660a502552d8ac195ba64a04bfc1821a64210904af005b4069d0182177d7795242bbc8ea65a0418fc062a09f41d16de52e98a81c8eb94a0403ec6be77d06084194372152010dc874805cd090dc871805b8578558723ae568100642030654ee8ac1085420805696552e8ac162647e2215b400f8dc0dc873805be1d9c3062c5fdddcdad12d91811e0aa92f10e134f0068c56e94e88b05a8ab2486e82c157900192f3e07650fec87805806383b2190a411e1ec8632905bccb06a066a0eace4eb291d402190c01060a5eaeea590a410dc84380418b93ea3260dca87804cdc980edc4b0bf44d14e1082816e0538641a07213acac1165534feb210904073972c43227c2f820ec862f023b3203321c03b37386e93003721d010dc75380419f6063d10a509c9e4bd437214e013ae4be2376a832e1032a592012eb2fb0dca85804000a962506ea588241ba96219047d04c89d2ea48424156100ec403726101327321065d019727be45ce99fd994cac8e58c52b52d5095afc18e23613651ba2818e0062d07fc4a94e5882814ba4ffad882412e92a8063a2152d8ac13a26f82b12b8065a41873183f642109048a13063d0026d2e35262e073a852a04bdc3729ce0100be58f4aecabcd2f7) (cond (Nat.blt j 15) 0x56916a04a42f47f50e83a00066e91ac390e0dc8728056a1ca019bd06aade809b440a3282ed69802e508c13d89c200a53e064ddce80066d919c1ab606ae01aba0e02819ba07f07377d26a069a06435060eb6fa4b0500679cc953b42b0402e508411fa67462c064cdadbe90842416f31220019b10bb7782650dc8518042c89e614ed0ac173218192f5feba96329040066c4193f00eb6450721bad2c142a1ac0ad03fad08241feb4219048fd8b4c8c00669d0e02c41bc1dc1c1db88ec1e81d81b9099544395dc0197b0620649d006aa5cc02d3fad8864100eb6250403aea54106e06f6c1c484ef0854318042150c2012f2449f49f90bcbf41fc03b2a1016694ec86c1953b21b07b2950a4113438dec077866e5fe954b63b0429d0c20126947c66e2b35ec3aaba953290448a1ea5528137607200197842942f06b0674c18f822c0a27cfdffad8ca41067060514e18f14d01bc290306ab018ab060e5ec54f03dcbcc19354b0063842b4abd7c1c3a6a94b62b0548caac4b41bcdcc042607f70fd1263a0a2408a53b62b041914c418f400feb6505cf02c5b3d2f8b8ea56d92c13ff2884753300dca5380436cdba54ed8ac112601ecc2989064e4bac9e00063b850cba538042b14ea58a8100bc0bdc2ab23ae968100bd21e950e813af06100182f27d076065a42a003f73fd07034f94290193a38021d5041 0x1012c03c81841b3806cd84e10a819b10670ef5f65f0241b320f314790af8fa4cb47e81b6500632130454ad063f1133652d56547d0e842d065d1bcc1e42f0fc07069d18a654ad86c1065f5987a952a0590f53f900ae15a14a81824012ad2c41b2d1334250ea06cf018b206280187a0f253b5612b93e4062e019706efc8eb64a04faffad8424162d06cd404a8644c1089f066a43a81b28067ed798606c06d47600864340558d7bc93e03241f14a532e5819a60d7acd065a1a84fa018bc381976ba96319040081974062e8183667b5f927b2663e6007209e8994f9404a3067d81ae4504acff5a5e15e90669039403fad1417e000b9433054d4abcee8bf87ac18f247fc86e43b04c9cf065fca0dc85280455e110196eba9640906ea590641140062c4182d6725f010026a065a8182c72b5f1527528631a04193d3bb009dc9bc63ba00b9413058900477065d9ed4fc4e4650b028b4818f012b7270659aa56d0ec10ca9528049916dc9cc9affad042413b5952b41b0403f03beeca9649042e52840066fd1c02c89cc3a41f02a070af6419e35ae72e4c50096427055f5a8d5eda958dc381643d0a8068feb640907fad90641203a41b5a9d8ec4f0ce13d5aacb2f463312c3eb6fd064f04b85c84bcee42d4046c067dc2b839553c35aa72a7a206af41abb08196b47c3b80b43ea2f346a1bf6b44c9)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x47071007fea421904ca9be0fb80523069c8c9818334a313b6bf5633418be6f1065881825060e40214c8410832108041a6e73f06c6e71254e90ac1334fea420905bccc94fa40068ddaf86e1bc8ac80527068e93f41b818419f013f06e8cca1323132b43637a2672324fb3a4781b7d069c16cc1b3e0e153d064f018b8065c81978500214c8014580a85328053dc32a0ca0128806bbc19e97aa4605a687ba43a07faa5924100fea4504a0698323aa56810659cbb0bd18f06a50dffa9042410698254a906c10018c1aac10ae949d48c1964061ba8e43b040066f04e42854840060dcafb9b04ad819ee013b93dd8c03258ca010a47a9167013b01a294f6401b722f7007653104be5090da0c068f81b2c1ff22006dad684192a0629823640c00d0ac19a92e056e62e001a3606b20006ded9d0aa8010c40412e50763108058a818a702172d0e81c85e43b053d41934013b1388606da0bb47d87dc306d895e0fed0d044f6b85e43b041932013a9380406d98bad8a8dc4fe41b751f41f527933d2ee066cdf889955d87bccf018eb0669418e9063bdc901a2b421065a599199819ff0cc37f536331062dcfeb8a0404e80feb98806e7a99281066ac02ea508106a810861ee99281fea610907aa7d92c132a952a61b06e3aa56810019e6373069b824b9339330335012c032ea1e010fbba8e65b0773faea81 0x1068b0e09c67f62906f8019bc3bd72943b3bb439063d81aa01a70660b3015e95c15d82d01a634a7067146a06bc69c78589818ba063896f97982a150a0142e068a02a10860108193933967e63a1b501cc5cf419b83aa7af015d818c1aa75ea068fc1b3b0b00ae1d4d14c94ab73fa628106b901aa2069d9c621062dd6b4ef032150a0146d0688c8ec18b409cb9ce819b53a77ac015bc1934fe62109059e2e1398ac106aa00069dd09018f14a6425473eb8542904056a56b420839642a04acc2a0c860100a853404056a06abd580290d8c187006e8c1862060815f0197f063ecbb1cb8f06d94449df87395d15c92c85e1bf0266e2f806ebceb00586c1cce172d0a812f1014f41a7417c00a8732050881f92f818261bd0a75428054e4006aa55914e8907e065e4183c06df4cf4186a7782070feb858041ec5c5bd431aa853b92b04bc0e900ec853290721790ac130ba5ca4006a8c19737720a852180418353360618c61dbc41aae00a06bac1a2506c854b8484188288be41a31562dcafe9b041f803fa5941061a002be3fa33466900183006dc42069a58f0b981b7d37a03ae14ca41b85e42b042a14c6012be6fe001a7853352953006d06391bdc1968569060ac1b6c32c060e4183f06bf819f87b946f493061a52a45845a1b95137b1c594ba42a060ee90a8166106a98fc9d960e548681662241a61) (cond (Nat.blt j 19) 0x106d91e8d0a81c2c67d068a9ffea2109050a0f952a08be54e886c10e801798480ba01af567663a4256725b806aac81c97a0006421305c4e806fc3fa550a410c8b21ea592810a922103b2a58a4142406a8849c04a14216e206684006a9019b042d1225e55b9437430001ae506a8d6c024e14f4472120121070c17916e10e50bd0d4006ab16f41aa637e0f7065f81af865a8437150e01dcfeb5a06d5398ac1069536112912aeea7f9ac1dcfba5a0404a71b5cadb95a047d005b55ab5b11e21ea1e3343bc1c2f066f01938064d81934064c07846f4a6bb76f6b76bf06bb11d81ab806990018840c14382ad7726ae081a790f75ae26c4252aa001ba606db93be1ee9528100ba950046e9a9c3bcfe7aa7d96c106b9432d0c601b8ea94a0650e986c1016b168819271b8064b46e418ec1ba10398196d59d88a941aaf064942b4306d9d3a01b79fea9629040069bc3b56c1690fb4fec05a957f0605fd0e3069c8f106f98d418f10c19b0064911a82a1502016aa7ee065a403e643c3e85f3065a07b9aac0069d56996901ba15fa0e0069bc03f72d410bd25a85aa52f01ab6eb852190402a149010a82108060a590681110d8fa13eb8541905289297f990424106ba01ab84fb0668192af0019a5063fd0fd4e9a801aab015f01afe1ed5f1066f8193e061a4c90ea02a1482012fa061b8057b497bc18a70b5 0x7fb21924157f00ec984049a47841cb02b277017f5634a7069f41aa906db5b83fb259241fa9640907ea59064100ca96304ca1902810dc832807b23d0ec1c8eb43a041abf1ac5631a43e3015ec9e8aa4062006bc4988a905c41af306fbc4903842897f07bd55a01622fe4b21704c1aef091b45005841af206fb95fd2c525fb27162f0a9642804bec5ac32a1c601463062066a005fc13e06bbc1beb57c4ae3c1aeb5fe5f82fa16c061e832a5d20172d4ac344097841b7406d901b327390600019f5064c93941b1c9b73eea2814bf0628405f806ca41c2a16813a06bac1be75784aa2c1ae7061d8a5fa0ca9728051e019330cba658059d01ab1721960b04321c8601732eba64290444b1064ad4cf723f9ac14ff00c865605bed3d005fa084d16b96d8bc13cc1b272f532a43e00197a7232ef2e6017d0192a56e06ecd4d01be55fcea9fe6b041b41b6606cd81b2406495bf5ec4f9d6ac1b2e34290ae93c0afc1e8af81aa6017d97b17c81b97a06ec2b59a819221301f82241a322b22372a6a2064e81c2b0624354b42f806c95106ec41ba553206f8ce066ddbf1be818206f823323d112dd192a54c8641fea9619043d4006cb82a999c1abc3b41e54e98ac1fea620904029884c1c8ea64a0481f54f26b3b54ea2b05350006ee81bfa0ee1f5fea960907fa9886414b14ee23f46612a0ba94280405bf1f7)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x10da954804767484ca62a041b64627019e19f81b7007906d0787a62e97a82bf79f76400b642505bb4227706e91a7ab1c006db99d81dc1ac1d8ad426705e23382be001b6d67507606a0756dc2b422c2ad06cf8de81949cded5cbc1b2e067f836108601060f03bf63aa528126d001b6a6720730670722b115ca08a5ec1bc1e80b8ddf89f818a661906a8c1a6d069fdcb1ba14c436150e0166d63d509e0bb49c49f9b8c1c36d8eca5a041b3ffeca969049b4dd0006d999b81bc18c1b8ab5de83539060f02007c5f841b3c067f8006d919b1006d06106c2a4060c00259094100642120402a590c1072b9ddcae8197f2a8775275061f4f40ae01b240a7321804029d4d0166500dca7004ec90b818a4060b0806cd41c39ba621090452e1621b40b058c01a7f36a5b2d2c185ca62a041b2d063f0072b50a0da9538043260001b3763f06051f146069d041f63ae56817281c01e0060cc1b2c069c8006cd18f1d45c2740608803721c810fed878041a6f063a9886e82c12f87231f70d85218047cd890063d06cbd8dcc5c9d9d8c9bdfec98c186b76727e73d1ee5ab00fa96507b23d92c1ec8fb4b048762065b8a9499bfb215241621ec8f65b04ab819bb068ad3c48b53f58b9dc13801ae9221063c1fe003fb294126a13a23195ba62a043aa54e0106fd2a56d8ac106bf4062d63606c9403fb2d41301b2d 0x1001d6100b8641041bfd73022f0ec8528057c8183d063f418b5ba96109041aed06e9c006ebdadc2e02b02dc9b8b074fdfdc1c2c7fd33f2f67e37bd3260dc7528041f01f4037214816a107877f3e27b17695ee5323ff6b30704216310da852805ac065f5081c2706fddcb018f82e122c071e489c1ba32b22602286202fc01acc2ccbcbfad90e4126600b6427049b09d5d9c1d2706ac11e4d94196106e812808f079036a54a014ae23e23d001b7406db01bf2eb6f43b049841c254a4001ba56ad0ae0a20ad2e47b52ec7b92e5061c4ae418e10730742647bb2fe181c78065ad8e58dd8c4ca5cadfadd8c19e7067f419e57230dd9dd56c2ae25aa56e81d08420153a0c0068d1efccc01bb8001ba26aa0ab07f0aa0700712e906fbcac55e96941c6fd8eba5a041b7833701ab9aa01ba00a907d0a87b62f92e77b42e0061b1ee0bbc1b81bc8fdb7267e673e5d5cc506ddc1c6d06af4197a0707a27746fe09d8982b506b001b7f6a70a807c0a706d06e2bf074ac1a3406d80186f509d8eb94a0763a996812b853301aa81b7c6a47b20a50790a42f3066e8b8dec1375e6a27cfc188036a14e0167f56e23a59f85c84bd0aec18672af062ddeccba81a41a81c767cc2fffb62109059bb6a7adac116d90842415ad7aa40036151017b33061d9e7b2bedac106d9c06696f3d8eb64a04c0d8542805ebc1b34) (cond (Nat.blt j 23) 0x650ec86c1b943109041cf737c06da4dc17b81a7aa96cb2b04bbb69bacac1062e81bed6ee00dca6304dc82c61729928101bfccf81c2007694252d57c66078052a7b227377c7644e77f60699819f006fb40061d4dd01aae06fb0006fd1bf1c881c390fd0f10fc33b33432836b060b01822070f419c1930063803981c01da261b63d5c8c98d5199be82dd1a160d85328042adb06137706ca01edec42074f00070ac2b81b771c01d950410da943804c0764108048a8306f9939aa5ae92c14e606db41b6b06be418a20b4781be125cc00076a01b2a06a9819a5063bd77a1741b70232733001da77720a84bc200258c8012260da932804206c9c1aa30668818ec51df9a06db48bdcc0076f06f81d72e92814bf26b06bcc1b6706d948ac2baea4c424106ee8187f7295e17290e81002852d82953ac506ef01ce04bdba6321904187851dda17298e81632b40b0419a406c941bb50a8001d7c06bf81a7a632ba0b04a77240006efdb9c3a02f039cbcc18fb0ad0ae6b344d8c04f277a73006bac0562006321205dd00258c941001ba706e941ba37780a64b81f54b176e06ec4197201b84c80bb414c84201621181d2106bb507bc776074d9dd1dc818f20745f9101baf06bd41a71065c02070b484f11fd06cedbf80061ae506e82c11f84bc1f9060881834001c52992b07c002d8c9414ba7664ac101868 0x1360d8ea95a043614c201853cb2b0435303adba9421904193a01f8dfed3b40084140070edd8c1c3a0681641381633b200edba5041cf94ae070bc1c2d0fd4f876006981a98481f800072f81c39761072985884d8584ec019819558c18c1a773b1068e41db01271283a0076901da27ab46e7f76291240f17b73b23b5070c01b763a1064e418f95ab62b001cbd072bc1c38760065eda9629045804d04fcdf9fe4ddc18d584185588be018fb069d41a37076b8494499806484b070b81b74068c419ef37f064dc186115cac488df03085421804601085882c12fa072bcbdc0069c43ac49032d086e82c156e061d9de0eac7f407393783710648650ae82c10c182c7b67ee6655a2854ba2b058841c72063bc0064a94f18800072c81ca4070b5cd5e13612a13536d6995375d4e0bb818f1069acea83ec3f002ea51c14ea3ac068c87075e4de83c8be81bff2f876e7200fd0c1928063f17faea50824153900025084c1ba4210904186c85ca42a04e800072ac1c2672e4ce8ce98e904bc48c4b8d9818f033a06580db5fa12530401a64068981d7f0f40f57ac064f1f90019080415774b15f7ba954290418e40ed37d082f1be03bcbdcbf4de00854cb2b05e801b6f643b20b040728072941c20071dc4a43f44a0d314a8a52b2e1068f8df402a588c1075e03b43b94c14c5ffde9419f95705ef06fda50ec82c1))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x401d50c4132d067f81b32001caf7b70607e7072d9c8cffce406e06b06dcfb81b213f600a873104029d0d017b117b075d43fb65e012aa1b2cec1202190c6010863218041b3606ca7b658ca410da8548069f65928172a4fa001ca57ad1a21ad3e5074f01dea06aadefcd95584197502a1b2d2c1a8cb43a04021d9041431b20b04f01e9c1c7f7ae41edc1ca61a817c069fdbccfbde8c9f81df61a73f6070d8018c4141060d8018c80415206be7a30085323044fd3c1c801ca71436a0c601831920b04700b920304706f980a83cb2b04182506f90d020c6c82c1318620a041be1a86cb2b040662076431805fdc1af1001c70778073d41ce717916d1783af06b884f84fcec0f9c1f41a7007c57a07a57b331064d070075433041afc0659ceb56d1af1ae9dd44c938d9103066e419370d85318044e4ec41af7069a03f41c6536c00196d3eb06ea81c6400e7fe06ee58c6c82c1001cef073841c6a7721731671723aa07707657407457532b064b81aa8065901a6a1381393b137e3c19e42419a20543108058ec6071801ba606c881a63953ba1b044cc48027b8076ccc01dbc1cec5716b00629ceb8ded8943ba1b0650ae86c160197f061856e01823001ce907191db01c45b41dbb16116c3780669002e484c106cc81a41c3413b1eb06f56d06d06a84193d0032102058d019bc065e9aac18a21301313a9 0x10043103047061b49062d41caa328641a056fc36a0ca0173e074072f807fc073d018221fd1f11fc0a5060b01cfb06bd1da1191fe0bcc9067f01c612019fa070dc7881dbc069ed96209050c90e81b3107857607d7f3567777073f81e41c41cd5ac28a610c42410da8438041867a84cb2b06d90c4241318420a0418ac0718c0079ec1b7a0af42b001cec07d060901cf31f51e906bb1d810f1fc0bac7d01b91081e7a06de42b90a807f3073ac1f01823073c87d07a01aeb73f43b7ef2ea06d407cd1881cf407688576f53f1ae7f156e0629cda0e060e4032191410a86318041c6e0ee062de18f2cac1066e81a3c600075e81dea075c0d7eb5a027e073c81c81d41b4021880810700da820804bb0866a5fb079f00190c4410818818d6b41cad72d001e7a070981ba27fd0659ff90c4241086210804186b321b40b06a32cca8100187a33b062aaa1b252c101f901cbc076fc1d6500b8637041b02a58c601078ac78c6dc1aba078c4788fe41b2c3ee4310709c1ba9062881888066078067b019ee065c019fa0dc750805500cb424041e3800b4203041ae900b321304371ce94a85e5ef14c460075436041871181a270609c2e41901ae101ef01cb4078964c6c82c1065a4191fac1cba1bc1b006acdc9d08c1ab51bb3f206c94fe8fcd0a8648750197d141cbe737527176a7db94a05ee02d54b429d44201) (cond (Nat.blt j 27) 0x1065e81b7443d463769730001d33060ec390186b074e88f08c08ed1e90183060dd28de9c1c7206be559d4c6582c1075cc0074c4183938428dcc0150c48123922d2384a747707394371cc601141927073a12a01a731fd1fe33d1b56f6062b4184fa818ed07888182307389ecc1a255a31f0180074b8183c101ea7065982fc1e2b23722b07af01cb90668819341ac073a400c840011be062bc2a10c601001833074ac8d08a08cc8073912901a750bc0618c1d3246a06df47e47e91c92bc1c7a077f9ffddfd1ec182f1b17af57f060a69f614e81082f01ce5775777001ce2137069cc5315430a04781dd0da81878127062b8c5508281071f01cba0688c19fd0e61e8b942109041968001e78071c83001d24060b08b48848b10e0b06980307ac86079dc1c7100b6203040074881dad0b3060e88ac7fc1938feb5329050b4c801e370ca53180418247be470001cff0609c182f2281fc22747618192d17243f067ac2c01837074991992bc58ddcc1eb616246f256881823060947895cde8c5d08079901c6200b940306506d02c1066c5d9878a086502c1063b036a08601001cfa060882ac18320748488c7dc8887a01de206f4610748c1afa76e46a7fe2f93c8068881a200719c1c3d3870ddf95b9fe95f418b6062c8dddd072c41868481c7f4c018c80810018267fc0748c5b5b07667d62e07abc1c27 0x109dd819600e71a8071cc0076b818a73b107bb81c6e068d40214c4c1067f1f8c35d4ca0143275da84a041c3f0fe4f2074cc4074b6a0f2c6c1642acca10428101806aa430fc0a90018aa066d00062a970018a24b90018a14e00018a043700187f4b700187e4aa001d7400fedb5040075cc9c000628c9c40061e53a00061e08f80076d0eb40077959e40077c80194c441001df0675001872075a81878061e57061b8de0707ad49cc99c9c92c4192c7315984e167e7b673c6ef7ab061c019fc071e48b402e505413fa5bd070a1fb41d740790e74bb073f1df4021504c1a84cb1b041cf400b9103041a72832910b043901c40061b01d64061c89b49849b12ac192644186872b4124bb728063a819223e17b0736061a889d6e1fa030053214041c72071e01cc18b900186a07588187041c98efdcd0f061989ac8fc9a92a41924729392e418e87ae061a08956d9f987a01d6d0688819ec07bd002e48441070c03bd4e1886811b50d7543805ac11cc1a7547e065d41c3e07ae01cfc431732060dc3fb5ce0173da82a045538421a041b41b10e084281438620a045069901ce7001c2e070c801d509815e47a11340085213041a61a82cb1b041ce300183d23d47c3f406cd41afb4e5065a41967062ec197b76a43e001d34060f08f48c48f11ec18f60e5061b01d3b3f34a47a806cd01afa7e04e4065a018ba)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1005072800101d23003073002079ec0176077b018fd1c1c72182060e41869535063a44fc02ed0722ec181c7152206b070d82c9ca41abc135071cc1cfd0752b306c074258e0a9c18ea2a6060bca9538419f806cb01f3d076841aee568435210a059801d70062de14b2c6c1a3d852a04008ba41b81be023e002b45c01ebe07ab018f74352e806d2e7067066842b018e37a60ab07c070fd307206ff5ec430618c1dea265ba863290419f4068881a7e52b07cd528c3b85f01be4072b44f03bd8d828c1cb5002ad106fedebc1e81f280aa2e606b2e506506d077983fb68e0163027f063889f818286370a73108041ca206fac1a79069ac1cc1ec1caa2a1932cac106ad81b2a1019fc942b10b041d660b406ccc5862cb1b0400073214056b41aac201d690028c1a01bef3f806fccaf818caf4198a91d072c019e9067dd8c81f2c47aa3d862a0528b61bad2c1001a7007bf41a6206a072072841c3277a738641a044fc1d64738621a04c95042815a60678dce190a81075ac1ca5665001a81ef82b66cad55065bc1e818b1774079501bff07b6f2789f1d076d87060c43fb6960162026f062c97f81cf5071dc1968429005310004294c420107cb81cb71ae0e10fa1f3071e419780a54fea5d843a041a7dd84eb2b040781901ef2074062acac152af381bf90756ec076c8036a148100dc856043714ca01 0x12eb063f018f40ed5318054f718a81001bc1c5c069bcad01b2d0853108041832069d8a8ca90006d07207b07507806b077681b003eea541062b81e310658018b0079841a7206ca8b4019620675ae324a96cb0b06a5b2c6c1626067881aa2067ea54f2c6c100dc95404ec46060b43061bcb8df9c19ae87a942a0400710744d4068b8afc18f0063a03b550e0154dc62a04006106b8c1d6a7e1066a4006106006c06d0e8963cb1b041a7d073f81a6906b941abd061d25872c2c106df819f01803259141737941cb0b040741aca0630676dfd81a61062841e32062941a6306bed6a10f43b614e01066b03060841b240758e5932c6c1067ac00656480819b2069c818612b50019019c032590c1964cb0b041be906dbe17718a813fe0024c19e901449a45f06207ec81d3f072dc1cb32ca182ac1af2068e81a625757f95250779d8872c2c1575064a402a151013bf067e0aac1ef3062d0187a84dc62a043b610e0101855d65a2c4d482819254201018730789258b2c6c1962cb0b041af706da5d900552204c851c19223fd075bc1cef06da01af6763019072b8206df41b7b197f04068e403d8063faea7d96c1077b8186b016351220fba9629041dec061a40501dff064c01b76568002071a40281f40241f40201f401c1f40181f401428401028400c1df80030779401cbd40201b6800706dfc0181be2) (cond (Nat.blt j 31) 0x42063b81e6a079c81a2d0698c1aef077a9e8c00b40e007f0b60b80ba06ac8bdcb9d7201c3e070a070ad066a0186b141fef067901d65073b81da906dea1b250e81063912c53a14b41b3776cfb9410904881ea02a18ca01002b02d13068fa172592815295f806cac1ab5078b818e006fac00aa0ba0b110e849068f01e7106cb01daf063b9ab0f001e02b42d42e02cc2a82d81aab2f02e0401f6c07a80507137d06d066f41b7312c0768818be5c1ae7fb6321905e881b41b302ec068b92a819a00a50800b70ae0b1361fba9649041e6d063a800a60a50730b40740b10b20ad079f028300a0c8c07da03f97a01abf068dfed908641076a419f436c7cfbc61419d0c5842c15c1917c019f5431065ec2802002c82a42b9bfba9619041e6806394006e06f0ac0b00a70a0b419f06cfad50b2c6c1076901b2106bfc37250e012e2067c10b01976101c2806388032a5001ba9f64b040079896fdb002a42842a82981f41e829c1a41a7c0639018e0063991079c418be0798503890a0941ae61781c18b70c1ba4068b00190404107689c641af95bd2bd065c419eb060d000a50a20a8176332701d5d065c01b2046b2bc0ed8528052c217710e81fb431090419a7001f81d01d42841e31078d65b2d0e81068941ab17dd94007207407d07f0a2201b2e062e01a7a06cc8aa81839953cb2b04184c0dc5318041a3e (cond (Nat.blt j 32) 0x4a1210e507bb43b05f018bc0c409fedff01a70062e8183c01d243dc48880f5284801eec17b07632180658f2cac106eac3a41bb1076060e650b2c2c106a90ae65932cac10054d50f60fb41dec89019084201073ccb889c44a9dcc18ab0030f006ec8008287a014303e03f10b81f3b009642404282811dd41afd942cb1b07ee5086410ad064bc1ee00080f50f00f20f8190a81f370a0950872c2c11b60a0fc1a77218d129bed08424100fb9450419f7064be17710a810ab0021d2b40085b000ed243c42d81da607ae01927008183c01e7142207cbc1ffd1af06be018390063211041e7806c1fa07ad81a3b064940082b41879002066d40082e400c2d80082825002ec2e43842e82a03a43801b7906b841801f7c24bc418a006b8ccd18988068cc1af333f068ac1874066c42d84070ac18fdfba9609042063858c81839741837002e02dc2e42fc2f83942981b771cbbc1ae1624781f7a06afc187e332181af133d068a41872066bc2d1984307df04073ad6e81aa1062b9088197d002f83902d82e038c2942ddd07de41b7606af86061f4cc4506bc0cf003fae5c107de803fa59c12ec073a01abe62106898186f066b16dc1a220b1068b81e7b5f800dca54041ac19fb3fe06f070060d018bc002e82c82d1907dd41b7206ae82061e4cb4ba81abc5ff069e01deb301bec0af47c066a800b10b2601ab3 0x40083201a71003381d6800312726900206ae006c4a5a7049c6284c81a8b12f1ad501d3106efc307d881be5fb9420904bb41d2206a801ab87a6064b8186c2f9079063b19cc1bac019241a03d04b48186ad2074bc182a0758c1d7d069a4aa19c8186b06ee418eb0041280dc75180400c1941bb200206ebc0111067fb92109040081981e63004b4194e12a484944a0180196307bd040f3142201bed06ec58ccd66a069dcbc1df40064129344b04843e849c196600ed87404196107bc803258941921cb0b041ba70ed7518041aa823806ae1d772528101e123))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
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
        exists_eq_left, v1385]
      cases h 5 6 9 <;> cases h 5 6 11 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1387]
      cases h 5 6 9 <;> cases h 5 6 11 <;> decide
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
