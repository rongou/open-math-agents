import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,true)],[(564,true)],[(1724,false),(1400,false)],[(1724,true)],[(1385,false),(873,false)],[(1385,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013200eb96104013000db96104012e00ba96704012c00ba96204012a00ba9600401c03ae194100513100cb865040440326184100f12200b98610403402a6184100312900cb7650403c3f002e5d841002d80321d84100700b985504012000c87510400d50025800fc07a0098755040081d400c1d800d70020ab003d81d00261d4c1003d4032d9501003c003659501003b803659481003b002e59401003a802a59501003a002619581003980261944100290035d950100288029d950100280025d9501002d802e59141002d002e590c1002f0021d51c1002e8021d50c1002d802595181002d002595081001c801d9518101a00fb9350406003ae4d4101600eb93304050032e4c4101200ba9370404002ea4c8100e00b9831040000001f040261cdc100c00eb63504007c00d963504007a00c963504007800c963304007606f00b963504008d001cc1b002e58cc1001c402a58d41001bc02a58cc100000003c1008763304014025d4dc100400b65310400840019419802594d010018c02594c410000000bc1007653604048032e498101500b96270404c02e588c10180096327040580258c9410140096323040400250c80100e0054320040000007f04032e450100f00cb614040000006f0402e585410060096313040000008f04010c848100000033c100000bf04000000af04000027c1 (cond (Nat.blt j 2) 0x4017c0ca86580402670cb98480401290ba98480402630cb97480401610cb874804023f0cb954804013d0cb854804026b0cb65480402660d965480402640c965480402620a965480401660d865480401640c865480401620a8654804022d0dcb92804022b0cb98280402290cb97280401270cb87280402250cb95280401230cb85280402310cb652804022c0d9652804022a0c965280402280a9652804012c0d865280402270cb64280401e207654280401fd0d843280401fb08743280401f90a643280401f708643280401f507643280401f307543280400e70cb87180401f50cb65180401f00a965180401ae07654180401bf0cb92180401ed0cb62180401e809652180401a607652180401e10a432180401bf08432180401bd07432180401bb06432180401b905432180400ad0cb87080401b507432080401b305432080401b104321080407003fb714101a00fedc30406003fb704101600edcb70405003b72d4101200edcb30404003b7294100e00edc9704017500ecb9404017300ecb9004017100dcb9404016f00dcb9004016d00cba95040000005f0403b72141001a0032ea1c100198032ea14100800da98204018032a610100400ba982040000003f0402ea60010018c032e1c010039802e61d410059c0372d88100594032e9941004e003ee5941004d803ae5941004d003ae58c1 0x1008d3fb72c641008cbb72e8641008c3b72cc641008bbb718c64100cbffad8c64100cb7b6d8c64100df7b658c64100defb258c64100de4dcbee58c64100ddcdc3ae58c64100dd7aa58c64100dceea58c64100c98bca61d8c64100dc8bc261d4c64100d9ae590c641007dbb7248641009c6e614864100da8ba261d4864100cfae590864100bbbee4c864100bb3ae4c8641009aae60c864100cf4cdae58c864100bdae54c864100bd6d94c86410078bfb72c24100783b72e8241006fbb72cc24100afffad8c24100cbfb658c24100cb7b258c24100cacc93ee58c24100ca4c8bae58c24100c9eea58c24100bfae590c241006bbb72c824100c90a8a61d4824100be2e590824100aa3ee4c824100a9bae4c824100be4bcae58c82410068bb72c424100bbae5904241007ee61504241009f3ee4c4241009ebae4c424100bb4b9ae58c4241009b261c8424100b8ae5884241007be61484241009c2e4c84241009fd94c8424100ad43b2e620100acc372e6201005d43faa6201005cc3b6a6201005c43b2a6201005bc372a6201005b43aea6201005ac32ea620100a94372e5e0100acc3fb2da0100ac43f72da0100abc3b2d960100ab4372d960100aa03f65960100a983b25960100a903725960100a883aa5960100a8036a59601009f832a59601006883b6196010068037219601005f836a19601)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1012f10ebee61d641012e90e3ae61d64100d83b72e924100cfbb721924100cf3b71d924100cebb721524100ce3b71d5241012bbae1d5241012b10ab661d5241012a90a2e61d524100cc3fb72ce4100cbbb72e8e4100cb3b72a4e4100eb3aea5ce4100ca3fb718e4100c9bb7298e41011e7fb258e41011dcc8bb7258e41011d51bbfae58e41011cd1b3b6e58e41011c7faa58e41011bfb6a58e41011b7b2a58e41011afeea58e41011a7aea58e410119f6ea58e4100bc3b7218e4100dbfb25d8e4100db7ae5d8e4100daeea5d8e4100fcbae1d8e4100fc0ef2e61d8e4100f9bfb2d4e4100f90b8bb72d4e4100fc0b83b7254e4100afbb7214e4100af3b71d4e4100cf6ea5d4e41010c3ae1d4e41010bb2a1d4e41010b2ea1d4e41010a8ea2e61d4e4100f87fad94e4100effb6d94e4100ef7fa994e4100aabb72d0e4100dfae61d0e4100fd3ee590e4100fcbae590e4100bf766190e4100beee6190e4100ea0dd261d90e4100be7a6150e4100bdee6150e4100fc0dba61d50e41009dbfb72ca41009d3b72e8a4100df0da2e61d8a4100fa0d9ae61d4a4100d92e61d0a4100f90d8a61d50a41009abb72cca4100daffad8ca4100eeffa58ca4100ee7b658ca4100edff258ca4100ed7b258ca4100ecceb3ee58ca4100ec4eabae58ca4100ebeea58ca4100d88cba61d8ca4100eb8cb261d4ca41 0x10138e192e8ec1017a6a5ad0ec1017a95a21d650ec10179658facac1016f2e5b8cac10178658f2cac10178e1f2d8a8101786172d8a81016ed6d258ee8ac1016e56ca58ee4ac1014e261eccac1016e21d6ccac1016b2592ccac1016aa5ae8ca81016b596d0ca81014ba1d258ac1015814b21da4cac1016b14aa1d64cac1014a21d24cac1012b61524cac1016914921e594a810168a12594a8101681d2594a81013fa1e590a81013f21e550a81015dd3ea1e50ca81015d51fe1650ca81015e1d6190a81015d9d618ca81015bd5d1d610ca81015be58f2c6c1015b559a58ee86c1013da4cae86c1013aa61ecc6c1015aa1d6cc6c1014fa592cc6c1014f258acc6c1013b24cacc6c1014fd4e258ec86c1012fa1d2586c1012f21d24c6c1011861524c6c1012e21ca4c6c1010f614a4c6c1012d21d2486c1010e6152486c1014c212594681014b9ca594681014b10a594681012aa1e590681012a21e5886810129a1e548681012921e4c86810138909d94681013fe58f2c2c1013f53da58ee82c10129a4cae82c1012924c6e82c1011e261ecc2c1012824c6cc2c1013b2592c82c1013c53aa58ec82c1011c261ec42c10139a592c42c1013ad39258ec42c1011d24cac42c100fbe1524c2c10139919a1e594281011921e5482810118a1e4c428100dabfb72ea41011c90fbee61da41012f90f3b661d641) (cond (Nat.blt j 6) 0x69f72da8101bfdac21f72da8101bf5896a5f2dac101bedab2a1f2dac101be5aa99da61f2dac101aa21f2e9a8101a999ca61ee9ac1015eb723ad6c1015e371fad6c1017e765fad6c1015d3723996c101baae1f996c101b995c373a5968101b936ba5968101b8b2ba5968101b8363a59681017936ba1968101af98f261f6d6c101af18ea61f596c101aea1f71968101ae21f6d968101ad2a365968101acb1f65968101ac29f65968101ab9ac21f659681016ca9f61968101ab6a72d968101aaea32d968101aa69f2d968101a9da9a1f2d968101a921f29968101a82a3259681019fa9f259681019f19fa1f259681016829f219681019eaa1ed96c1019e17da61ed96c1019da1ee99681019c99d21ea59681019ca1d72d2c101985d72e5281019bea32d9281019b6572d9281019ae172d9281019a21d6e92c1019997921d6592c10198978a1e595281017b7adbf8ec1017af6dbf8ec1018ed8d2e5bf8ec101393b73ecec1018dfa5becec1018d725becec101787adbe8ec1012f372bacec1012eb727acec1012e3723acec1016e76dbacec1018a765bacec10189f25bacec101896a5bacec1016fb657acec1012b372fa8ec1017ff65ba8ec1017f725ba8ec1017ed7d2e5ba8ec1017e65b72ce81017dea5b2cec1016aa1db2cec1017da1d72cec10169a1dae8ec1017ca1d6e8ec10179a592e8ec1 0x43f71d2014b000653230578dabd38d1d4cd52ac1a15098c6c12621c32a1d201603f729201585b029d4ca014cedcfa4c752a0429084201005d05b8df1801a9c1803ef236e5681c8db65a07ae550e411a40c954280799508641654e32b0418bf8c842410039dd9802e4c8c123240d916c94b94858c2c1ea32109050858c2c10c852180429d486010754218044e08c03f729e0156bcadb98a0616e8ca810ca854804cbaa16ccac14fd0cba878043faea20113d365002e1acc3f7262013351310fdc878058d15a03fb262016272ef4fb5ff33700db986043f6e620100fdb940403f6e10136b2ff1314ff5b1eb6543904fb05f0ed81a81c81d8c860100c8654043f61ca010fd87480432150a011e93bdb65421907acc842410742108040626edcfebb040624edcfbab040622dcbedab040620dcecbaa0405feedcfb9b0405fcdcaeb9b040763daecb9a040079edfc98a0400775f6dcec98a040075daec98a0405f2dceb98a0405fd5f0dcea98a0406f86e4987fe6b0405ecedcfb6b0406f46e0987fb6b0405e8dcaeb6b0405e6dc8eb6b0405e4dc7eb6b040663d97eb6b040661c97eb6b0406e8d87eb6b0406e6c87eb6b0406e46b0987eb6b040639c97ea6b04072fd8ecb6a04072dd7ecb6a04072b6bc87ecb6a0406baa87db6b0406b86a4987db6b040725a9dcb6a040723a8dcb6a040721))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x54881981ac1c84981cc01690b33e71e30b46355af6b33eb39e9d1f51c4edc7ecebc182e6a96a30f77a15634652b51d9526431a07ae50c6412e327500c87220431d4ca010fdc72804eb001630ad3e11bd0ae63f3a52af0f123d52f7ab62f5ab0a00bb07f0a30a21bb2e10a5eb94309042948590c2815e10c96218043218860186a932a04a8aa1accac13b13af0a55b557f3e9004f0294298ee86d829d8a1689a98ef82a1ab8b67e672103a91b0fd86f10d02bad94842410634770c752180418c5f801397e9060a81e828cedd7ad26371b30a447d435063546321a04325906010853218041d5042013f7416320a043215060152d2a3004c81f0ec1790b6306321ac07d0e23f240e346c9bb838184b042e4e6309f8a80190a0752108042a9cea64219041d5082010a7542804291098c42811a553306f2ed0705f30ca85280616e99281ba8543905af81c55b1b004a41cce9d6ec01d950416261a20736281841a80b64240c96428048853cc3fad960177d07e06000495ed5c812f4f06f3a317f0700b55b70766bd0bf0b30783f342b43707b4c1f1952ccac117c07d06607c0a81f457c0048d2ed88c1b4e845f41b96d4b0c8742804b00754220430af3bb1a10c76328041c42f007af0ff5a706937d5b117906a0af00c874405ce8032150010fdc548044b003aa59c1ea65439045f1ab94f00321d081 0x1061d418296e36e5131062d8498f0735fb683bc4dd40a63218041cc014c84816f33091710db709dc3802b13e42bc18e9d72cec13de00784186012d47306f5f776f23b2e32e543f4f74330dc9748043ed96cc86810bc1e119b949ce996ccac118329952014a74370feca88057e91900060e9dcd0ed1bc4b19859cd9bc9bd1ad98d42bf2bd42d4f15fd0f6467749321a044882a1d06014a5006e04a8490199ff018a9076421805ad41a99948a4280f0a35c89d3110dd2cc36b91d1bf73fae28100e9ce856bc2880006321205afc186c0863218057a05809358b83721c601c86eb3b04e8802e4c841feb3209041ecde8ad90817c2ea590a416252311311c01ac060b83e1a5e26be6e26ee00b63230569d3bd3acb9cb953844e43fae620163c2244b64e20fec878043721d2015ea4ee62022c12c0dca878072bae62810feca78047f69d32cec10da75480429d502010a7541804036a1d01daeb98a043fb69201a4dc83a046c8eb65a043721520133f548320a0402e484c118f01aead95042413029d0420131d20c8681c83eb2b0400608daa5ad5bf128d1850b4ec47cd1ac1d4c86010e40065325052dd2c575e91f50b10f500a8742047a03729d201005b9da42e0fb18807a02e463ee0fc4283bc1ee66e0bf4741280e17003215081654b21b041c45f036ae0befeb2109049ec016a0b43e85fc0bb1e4) (cond (Nat.blt j 10) 0x152e2645665f616e0683c6dc4f4d0b332e2b80bc207c373fa62816869002a15081dcaf98b072a3acec10dca548043b5d2a0ca8126e1b32f80640018e97f15f11636b50b20bf0aa56b064c85eb3b042a18ca011b00a85328072a3adac17d007066d062ec18402340e71a0dcfeb9a041f9a942b0c855946ac6b00232060b5fe1ef403aea1417315377ba7e90a90e417d6771311a70a85428044bc68d4a07a803b219410743108041f818bb1950e413b936b3a7ecb310904b3c7061dcfeb6a0773faea81a8dc65a0599cc9d9fcab76bfae6810fda8780402f42f627c061008956f56076320805c905d5ef165c1f0186872217063a1b207b4766a007d6199912c5ec01d509010f537dba9543904309d07d07e27a57c61a37a0168d864de402201ae16c2ee27807c07b6c18a45a25cbc01d8c4201377c8ea95a06ea4c4241b6421090437214a010eb3bb007e96c9be85adec81c46a19d87358c11b18f1eeae9950e4116513a0f606c06a2e7255218ca8127017107e074fb321090723a9968107144187c2e6ea6fb3b058b4000a7544043985a83c029d08601065748632a0418801f06f01617a800b654505952e8ec1066060c9bb04e818765724a862417c06546066a0dc8728058bdefeb3219043a42f84b42fc4364ec9643906ea590e412621419819400bd642b31b07facc4241018f89a85a818001e5 0x4ea56ad98d09cff470feb8780441ea2271b91a01a26b446e0b4ec85439041f8b4ff761ee8c68174032b12263f3f7063bdea569d08ce959dc18f36f77ab17b2231e91e81ec87ba32a04fe93f04c081051878c701d12206606832912063d3f73f53a3627675063c42f43e5bd5dc4485ea44f111b43f922273512f0032103048807907951e07182a148601c85e32b06172cca811bedcbfe3b0406e51b43230fa060f4bc43f41e8701bb818a6060d93d120619952e8ca8195ba32a0515240cb541805ca65528c6c14406bf1e4529ba8e65b05bd18dcafe9b0403fa59410018bd7772f90f05753f13735f76656e577912c6bf7e34fb16b1ba3f316d1b71ae67f16973d43973f401a8b9c86bb00dba95046a436ea1e010f100ba857041b72b6e5681eba54390432950a01001826dcbfeab041835fea3109053d254a8c6c1b8ea95a040063f49b4480a31ae403f72d412ec734624176062c1da9db1ac9ed93b8a1fadcfb98a054ad3a418b56375e94eb5675ff3250b61653b718ee45f4413d1ac1e11a956feb85439044e8c73042a13efe931090401733b81e16f41a41a11a7b85e32b0401f62e61f4060805b05b53982c5bb94b89d0ba05d3f9950e417f92b51f76a71761710f6243dc02646f62f84e20bd00dc984040262063c82e97e85b1d883d46b86cfed950e41b6543190418267f82261f607175c)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1421530b042a1d0a010d87428044d821c842012f92f54e31605a373957513fa65b31b04bf15b02a996e8c6810aa00be0dc95d8990da97a0ae03725ca012bb0dc984804193a7f412c009864104f8d9bdfd479c8d9fa47a04a049c4b42a190a0146c0a9642804197909cc55b4d9c3ecbdcbd5ca559402f223e3f057a1372f00da8728042a1c820100a8722076bfb22812e40fda72805abe9f725681654b30b07b2550e41729540a040064b1f9858029429dcd0da1da81f04e03f1a568412e070e62291bb1b833898421090458c37210a011611210f23ad92810ea43d3ed0fc53772701aa3fad90e412217b500b88196156273e36272e22e245a13167064e4e90de03dc7f6552ccac142d1b1221fa32109047e4cc01872578cac113b5310dc9548044e5c814f03e6a56ccac100ca9630432a5520100193967242a0e31f512b0ef0019382d4e41b43b44c9cd41d81e1c95e85ef44c59c4019484411dbe84084f44f90a03847cc4a43b4067b62bfeb6219047c8784197122f3fe00ad54d4cd418f97b37b52211a71a842f3250b41311300f0064e43b14f58dd0b432a54a011a80b84740ba1a9142dc2be54acc6c10ed0018f67b07b26726205244aa43c43a3ba1ee42042a22b1bd1a442c1a6954ba3b052b723ae56814700b60018c38c3fc4a01b01b8cbdbedddc49c18f37ad7af16212667b62d 0x5ebcd008ad8901885bded8dd18802a5d06010a97428046ed05d8c281427630a04dc802a1d1010a84208042a1042014e5849621a0402d9494137ad88424123e0019210fd00ba6520598007ff067c5fed1a519dea432a5d2011615e45e01ae7ac63e0fa00da4ff418617f97fd1fc2b57afec97439041c84ecb321904afd19518c8dde94a13e0076422052f17c847a86803f91f82884bb303fae5e01063f3ad948641b65e32b048c89ef71bf8ec10be0dc654805972cca8100fc9fc87c5160021d09010617c180cec18c689495795dec4d17a5dfd6bc3b41943b807a03360c184033b2a70743b5429065fc18391715b93ad62b1702fb17c0642383ef5c377f335974b32b05f0019e93393ab2a53b342716e2367ed066fcfb56dd8a4be45e818c19b4ec9321905291ac95720590c018e631de8ceaa5accac1152a51b61f2cca811796f86a617a1d6c0899dd1886cc2c15bd749621a045e45f0cc802307e7066e4f9c51775ad7714315bb6a31783315c2a1c86014a800752120594acc6c1005c929421d08201210445a14553d8032d2792ed16e1e057f0bd433fea3219041d4c420165ba32a0592e8ca810ba47fc9eb64a05008742180437250a014f00019b53257b9066acee4dfd68c9c4ddd7d4b94598f41167f006531305bb00194c0c13f13fb1b608642080421908601749642a051e1094c4281) (cond (Nat.blt j 14) 0x14018b252a476067f18c818600dc87080721ba52c16403a50d4109b2a0238009cdb2383018ae5265d862e7f66b6464060e019ea6e8063e94990c2815f121dcfae548641b95e32b054a482ad1c9f4cd4bd88e403fa4d4113916286cb32a048d42a188601eca8649040068dd899fb89ad32301018a64fe6ae6e0063c88bc7cc7b48ccbcc8d14929d72d2c10a752080404119c19ed6237eb6bd063bc18f525fdddd589d7d45952f5197faa59241062c018f0061d8d917914c1498183065ba40a0650ee82c10a9c86ea4b069390c281fea32090403a90dc1001a317e3ba932190478d8e12e13e018a86a2a96cb4b05fa46898acce418271fb1bfc86eb4b053f003ad0d41feb431907fad0c2411bc260071277575267017d1ef0193442c43667c5e64ec7e8061d12c803a5068d419a02382f17eb067a418a51e10be3ff3f76ff1c2881ac6061e4bd85e4196b064f45ecf8c7f019306736ab17507b1760d85428045ec5f0036195017e1d8feb6a043f61c60152d17647f7f742517a17b001a303a02ec3fa067ec1a53a93b1be81f51b91e003b259415fd767067f0fc4192d7372a92327e51cbc05cc9f0bd81965064dc5d592f72f81f64a107621080419292acec96219045b69f7196811737ba47a7f274a962a045d03f69d201001a293790a407722c2e57bf060b50b511ba62b3613393d30819227bb 0x17307b07018306740fed98807b6590e4146e0fed87804193f360060d4923a2f52b617acec17b4131a86cb3b05c35b0da8528069f614a812a30feda78040069f99b4183300fecb5059f8eb0187a726064e12c1cc95a8ce4182efecb3290415084201864cb3b05ead5ec0069e4ab41d9c899a12b0193a064d01830068d1fd8c063891b09c8b57628187626a1c9c457a2522544e0e66c27f060f08808c48d49d49d91a8233a56657c33526b22f001821528641a054a18c6815a7268231001a752a946826e0c9b44062f8182c063c9506606d00e9433041a01b41b81bc8a8ab8cc1584cd4b95194ad4cc89c578c9c14e48c199c1a41837001a73060a802e50c416e9465062ec1a2b068f41a3b6734ed6ef7a72b22ad063bd4fcab0b8cacccc0dad7854954dccb19958170060d5932406768186ba86cb4b045e09b004a3068a5be4192b63f37f1a76716ed7a52b02ab4ab23c53d2aa63b2e1063ccac4ca96fd48c063e062c88918e8df88ed9c006f7064a58f4a881a899db062f4b0888c02a163c6f6064a01a4999a062f0a061a818245346e4064b9fa92815a88063a9ba9dd9ef89948a4150c42012682695c27e156f588f807f432c00a7524048550c2810bb0a721080488dca18c681239009e98d5bbc192106223f4c18b50c186313b2190e4100dcc5ec197d77947f0a30a45312fe2b5009ddf23c)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x10b87f1526310a0404bd0e60019325bc0e527e001aeb6b7070061f41b1ba4fdc18e54fb06a8dad418c187f77106a9de0647637f1571060e469dcfc19334b106107d7d3bc19418ab0622a04ed2a43b006006b12ea190e41ed86439041b418e52e90684b13a707e0c006ba01b41a01aa46b4061f1b73c061e81a5b993e15b9c062a09f4a85d760793b1f76e7ee07a061b9ac81801852b8188193006a80690e5a817314cd8206407f07007e06507c2e84ac067001b018790686e517fb2cc641664135622624d8eb65a041ec18818cb94190006b901ae14f4296905881a4191ac018760656e256a6018a427927d061e17738060c9ab9c74192076a0793a23d2a018cb9111ffb2cc24100b930305086cc2c1821930b06a32d0a81340a8cb32a06a132cec128c00d0606da9c186d71ae53ad584f061ec9c09d1a953501a610fed658041828760065c9c26d964cb3b07593acec1062a13f2a324ca81201b0dd435d48601a75d64b0542b575da84a0436a08601a84c93b048610c281001ab067a21380947629d881af3069b19f018640dc9150618916ae536101870265269147e5cd819682632d241ca064b41ded818818362fe4def84ecc06760198d38ac0f001aaf06ab143dd841af2069ad9ec186300b643105c8818603dab12f94d3fb2e8e41061b498899aa172d2c11f5724ecfb98a052bc3b21ca01 0x136b0a74208065932cac1064b94e003fb25410ec8748058a86067f9518842813eb061ccbc218b2c6c12ead86eb3b0693618a81019e418e70638ffa484241067a0dfdd2188681863cb2b0761ba4ac1a4d863a04006ab01aab06cc0506bd419af0b8008654604026190c17af7ad5b97ab0638c2a42950f42a818f1064acb982d4ba81bf2a190e4106f064b1af0cc0cb42bd3d0006cb02d1ed5bed4fc19ed0679c18e3063841ae50b072d43b064a41aa1065066ac19a96f16418c298f2fd6290a90bb7a360e062f57e4fb43dc03729c010ad32e064a82ecb9c1b307448802a50c41063a418e700feca5045063b0186a6fc0f9321ba0b04da59dd7b43ec03a90d4157cd86ea4b043b47001b250b4066881af4ba9430906e8c8424136467216e2b90fc568d86eb4b061b28ca810d8621804006bfcb6ee062d829c18b40a372042e063f18065f0c581e57f02b9dd803721c8107b00c864505e9819b8066f9ec828cdb8294842016215e93b86276a92b27ebfecb10907613acec1062f610b2c6c1a5d842a06ea4c82410feda58041afb2f92b2063d4298006bd5b9018ac07d062a81e5bd909018f2381972fec864904b06e5f10a376b30197377d066d4187152706ab5b841bc182332eed943190650ee86c1b94310905f8018b4ba943190402a591412ab07f063b8bc81c69db652c1a75d94b0429d8ca01) (cond (Nat.blt j 18) 0x41824489a3b2bee6c14fb4ef123124252cd2dcbac0372a0414e23b606bf9fd96a0182efe96439055a432190a01062f018e02e9062d99a10d0bb0ced6895b17b83b29d20112600ca833069720ca815352ea0da5218051ecfa0007506d9419ff06a881aa84a51c806cec94f30fb0fc06d844a049019b5067bc1a21065f4606bdd68418272e13a7ec8fb6b0445622f13fdb9542190448c3a41971065bd5e4eb4190cd018315e54783e5064bc9e61724ca81001c419fd0608d3ec1b61067ec491251bed5cc2f439c007006d8019fa069f41aa34a000dcba0043fb6ea0106cd3b6d90e414eb0f30f45610f506900986400419ac0679819f8066d8192e54de819763080e20f656e2cf06edd0064902fc36a102010da84180402190081008641205bd818f406398f82a1b2cac1548621a04006dc81b700f8065067c402d50c41fecb43905f0af0f30b06310b21ef0bf0b10b3001b32067b019ee0b85641462f70b542f208a004eb1fd0da87080436a1d201065a43c83b9f06cbc19e906c948a5b067ac1a2d0628c60b50e95612fb0da85480518c02150cc1061e42c0021908810da842804006d941a280ed0a300b9313059e5be58c4ed46d82854cc00eb601b2806789ef82f018fa52c0e00e70e536752a2f23633643b7006540304019504c1006542305b8dba418e1062dc187100964250588818b2065 0x4fc44b5054c428116f065d8847937d001bfd06dac1bec1741707ed4fb5b516906cacea01902a5906010688038002e4c9c116f3a03be681aad069fd0844c8fcdc849a0e062cc18a336d3a500b8313042987654b31b05c956ed6dc49cf88281cacfac5aa9f6d9681a7d854a0429d4c6013f1062c1054c8281005ac59df902e10c0f916a8594f9819e20da8318041b85850618c281418320a05d96a0f2cac1fecb20904042742b42a002c4187962908dc8ec10990a90a4006eed8a018b406489ef13a82c11ddaa065ae5aa3b56aa11ab15098c2c107207d3bd36913c5ab00dca72040625062c418ff06ec90ad1e8ca90b51dcdc7b64c42414285e66f833e00da50d10a51e0dbc0264067a81ab771d0aa7f05b6060a0da14a04c02578062b818726223384a837036b36f433477001ab66dc5b50609d49c4bc19e90a9068d5298183b0608c1b2b0688cc982a1506012f74314ab3e92fa113b8ee82069d92b418ee36906199189880eb55e96b84d588938005b30618c4e8fe4fa51ccab403acc9415fe5781334be7ae3e00669019625f854013806ae1db495b17ff06c9c2841afb0dc8648043b2192010ec96480403fb21413bb0639418e30639cd883218ca0143a5f85f45a857224a204b4bcd294fc8cd8be86fb3b0558c013112d067e01aab06ac52b90441e81f81b6e068a01a2a069c81b64)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x5580fdc1abc1e30b31e01830638829c18b40a900da872041af91b742e200644b81aba1e1061d8cf3b6d50e415f31b34a5060e4fd02c01b8019040c106f90e1bc954cb3b04b94b3819bf437068bd4ec1a6b07b5ff5fd06b1b31b8439068d72a18424100863100420a2183b419b117c072001a2885a964a04eb836150601d8ec95a040071812e81a2e1ae06ac0447c1c19b837b07d54ee45dd3c43a90a18c681001c3006ea81c2d060b8fa4d068901a6206ee84881aae1b54244e924186a0a52caf00150c54147942d0c75418042a55060132d004310204026151c1feb54390419b03e25b00720e46285f65f80750fd6f81a94e942a3e1842931b058c4384000edcb10419b952b060fc6984e55f40067f018245283bf628068e01ecac8206f6e22b40120e200fedb4041824060883d8036e60810688c19b752f17b0653468908c35ef5f73b347e06b727473065fd90ac42c1001c2006df41bfe00b83230436a0ca014b8343c41a7d1a43680b4008543105bb1ce11b82e04e4ed858c2da10a4c2c1842910b050a0c428100b93050402e44041a83cb1b043ec006fd81bf44b0156ee9f6592814674a23ff471063e9798fb5b89cb1cb82d81c6000b9311049d4eb4006fcc1bf14ad00b532305fc45e0fed5058c2c1065c819ba5f05e25be77a064d0d853f83c8fa4cec29c3d4fd85b1afa14f2c6c1 0x1068d5fc40072bd8c15ac1b30654cb3b056c7b6bee6c106a80fb03724ca010eda878041ca906089ec818a4424155a023fd5375295a567e77a4a5001b2b77b854cb3b053f10c13f9faa4c72c2c1001ca75637743a24f83a45664ae5697780019211f15a9069e40072941af406db1585dc9ae06f1ab88dde8875a8069e07c25b2cca8100c9645042a588601943cb1b0650f2c2c14e14ba4f10018fafb9430907ee50c64106be92dc8b53b89952f80061ac192306bf40061b018326fa068f81a3a062995e0006aad0b53e198c8885bc5ac7dc1afb53c4ed06bdc442e5e51f11fe068f421331a106e065f50c90cc7001c2006aa93dc36550a0116d06be48819847d45a4036191015e242b1ee068e8fdc7ec1af44ea53942a3e900d85440763aa56810c1a4197642d42e0d9642804000ecb3304fb9d063006c18c87b80062dc4151906a97b32b04006184dfdbd41d4c8201217530a048fc365c86012e397ba32a05d841a7100288ff12d9906cc2c1001b380feda88040372a0814691e71ed1e9061984d84e81bb406a802a1906012f23af0bc0b05730a9069858ad1912e1518c42814ef4f4a4d962a05dd4ff402cc40c112a16712b129001b2f067d559c1b73063bc7883fb6da015b86c29d88601071f81977067ac1b2101d068d04c90f81bf209a5645b61bf019844c401d5048142406fa12068d0183c) (cond (Nat.blt j 22) 0x49dc1af9074e81aa9074e16e01beb2a0063f47b41be9069e419b97b7066dffb2e8a416b206af819e24b71730bf1306f200edb330471e80c6a8183f1a91e60da8648047a13f07a53f4006bd41d364ff1b04fb27a4fca74db3b0693614e811e1853cb2b054844c8006f8c9f09e018f5074b01a67067fc02d880c1060d81838541620b053f86a84813d49d005fc620520001cb506dbc1b71063841a2f066f4197b5eb076063c41b3f06c941ae76f54ac06306b37f12606070c0c1cb70709c19b34316e34e1081a23069a44d007bc061895811e805f106206b841901cec073a818657a30639d19cfa477bb53f5af5ad2f45b00eda71805ef802a1c481060fcc872c2c147672872c85dc32a057cc3b615201024cb2c6c1932cb0b044a804c61c018c85c1100258c801067da58b2c6c15e506ad40006521304e006321004b3c1b6048c4e6852cb1b045081ca506fd51a4ffdac5ab52e10c1eb55a96e005e047b7ee628106abd2072e81833062d55e59ed0d43b61d20142d7aa5675b5001ceb3380053217041928061d9ae95a0dfb65219053fce5ed4312be42a0eda7480558dd2a14a815b0018d8fd17916e0186e0190d78c0066c1ee96d81aa6001b33290e5fcde8d49549c9068dc75b5001cb106cc95b4306fa019fc066b8186e3f25e06a46a04ab2de815b96ad4f7ed9086415234226bf525437 0x11e43fb6714f262e060f57a8bc53dc2fc22241b856f02a172cec17610d85328041d67d8ec65a07b1becec1008ec1be74fa2bd06ca48dc1be34fe7e50d9641804a98a8c3f4043e06bb48d41be16b72bf2392e82e07b14fa1af138096421804183c7e23b32a46b42a6921b30b043f6a72d0a81065a036a48601014895bcb91f880064c51bcf9d1c0006af070fd06ef82c067387307be074ed1fd952c42c14bf068bd2c001d500816fa874cb3b04361d0201001d3a06adc032cc5010f7073f01bb81e9066b8032d050100b4103041d904201075f002e440c1075f802d840c10708418cae8ad8193306ffc64b5068a4183b6a506884ab41af5068ac1a3506cadcdd3b86a98dcf84217e062e47a0006cd19814ac182062b0d4d0acdbe04fd6947d1509842c10025a20608189c79dbf801361301e973900192e073c81bac075881d36068c819680eb63c52d00dc874053854993b1fec889898ab96e14bd5fc1b2b5a12ab060953a1ed65928c6c14e3feba319041aeb001b281e11e42a8548631a040218c8814b106ac04b15e84c04cc0074ddbbca8d6c4aa1bb44d14995e96d47b41a2d08a952dd8807a56c8ea41aaf011c02fe18f2c6c1001d345ae1f4546320a04218c820147f0b55212a0064f29d76cec120a8948c0229061e81ae2fecba09040073f59f9be08809e93dca941aee1e206bc003726001))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x16a24327325607a67a0066a9b901b6a728060a8ba65cacc6c10dc98280660acc6c10da9728042a084201da9eb6b06a365ca8113f009e01c24073914b01da837906a981daa08ef94e418227f07f67f406d89db1ad0197e32077857d061c99f58bce844b04bd48c0076cc1cfe06aed8b49dc1c23273071c41b6d06cdc58dbf41cae072b019f1066f41a2906de4bfc1ca61360d76328041da66ec00dcba404aa9bb4dfc4a81b3f0fed74804df5ff80361d0016765fc061b72cc8424167700206cc44f41ca6066dc1b7366f0698c0270077b58f57e41bfc66d072d02ac1c2e070c94bcbfcbc8c801b3e0c4fd6c5797fb2c8641076f0182f06db41b6b071cd6a41f8026a06fd89b81d7e5310698178d9b1799fe95a818ec063981ed79c0075e89b41bf90719d4b0bbc1b3b072e54848a819ef26906fd41c65067adbacbccbf019e90748c19b747206c8492f47e552e16c1e3061c47d1acd4b5db5ac41b377f72b942f217540a0543e700b9527041c216e70cb5208048655028112f0052101053cc197a951b30b0436a54601009941bf152426e06c84b9c1b33072c53e49841bed2f406eedce56dcbb45075dd4a01abf2c3f58bc1b2f06cb58c89a018615ee065d54993eda85ed53f55de1728ca81d8ea65a0436148601001afd060e41bb75b362d7332ee7352e906aa49841bed2f0065b53fc1b65528 0x55e8ba02e96d9a9818be3627b66a42bb6a7367062d819ec5ec141ba406e8819e02bd067a8257b076f41830060a85d41dc1e40064d41d2542f4a9064cc5c2e988424107785ca62a04006cc01c2a67e4a706181eb819be00ecb3504c84d9436a55201fec3219050a65530cac1064b06b90a81c41876001dbe2b1070f49b8d901a2b7bd5ec17144195b06fe5d26f06d06dec1e4036309ef0f001dbf3b00629d8ac1abd36264cf819bb0729419bd1bb6e93350818ab19800d84cf419ba6e82ae070e81cfa56206af0aa81c36571076f81de062c08183806de01b76066d0ac5eb819be56e2bc062c818b433662e53953e165063e8edd5804c40076e0ab58ad9e8d80cf019b96e7070e41cf9561076fcaa41c351672f92f6275063e54fc306ddc1b75066ccac1eb419bd56d2bb539062cccd6a56d92c17e61633b5001d2f0728419b91b733133e33a2ab070dc19f3106c1d858a59e019b76e506fd4a9c1c337330df954dc756b7a9018cd985ea1abd6bc18a400cf11e819b1731071fc19b71b532f338066d5b8c1bf3067c4a941c312a9070d432d50a016756263b11ad73e73c11e99e8003721c015670a9542804cb94c8689ef802a1070b55a0a941c315636a2168531829641a050d8a729641a04b205a4a01cb8a881c2e67fdb6543905bfcc9dbacb33000b6543046941cec534072f01a32258a4186a) (cond (Nat.blt j 26) 0x421d0420101007f5b27e5001e262e6071c8ba81c7637d072f81d38073fc1bb806eb01baa06cd83ecdb1bd1498de4196e062c0187e067f019fa067d9a801cfb7263701855a9070f9fa1ac96a8be17981966063b8dc9ad1adc3065a018e62ee070897f020a93343418384f74b7013c5ae4186946a001e242e4071c0dec1cfd06ea01bb636a061f01d36072f01baa524067e1c90ba01c743770f9062b99f9bc819fa073e4db840d69df997901960077903d6a4c84241236001e2206cc8196a470071981c22070801826475061a01a6206fe91b1cc06900078841d33073e81ba706ecdbbc19f7073d8dac1abf063e51b8de01ba537436706fd41cb9072cc18fb062f59847070841bff0609418670698594ae86c1071a01bf872e0639018e2061d821084201475465427531a042c0365d0a01064d65d2e8ec1070b00073d01ba106eb41ab9072b418f5062dd8ec1d2d372072cd3ec19ef6fb06dfcdb819eb2bb0719cd841873063cc1b2b2bf071ad5f9ef55fcbb579018e3367062e5b919d98f418e563f4bb0659f63ae5681064a8f9c1c30854ba3b040081caa340077dc1de606ab59c41b354650738cdb8b06decda819e76f5081ac1b9ee4dad6dda881939001df6073881b3446406ab19c0a36d06de8da419e66f406df019f426d2b6071895f41db4077a81dec2ba3bb2e306e062c81c2e7b86a2 0x42068b01b7a06ca07845b05c57dc1a2a061b8dc8fb521b6064e17981cb80788818783eb73e1a0401c361bc459f108c00c1b73074cc1bf17b50bb070b4361c860106fe018f84745e4062e0187a070c0183e762101c341af15ec1690006dc41d2d0749c1bed7a7739070a43a1c860106fd818f60bb5e2062d81878070b8183c760edafc9b041c311ac86dcb3a05eb1680006f9419213a20779c30748c2cde85ebc18690b600d8742040101ce31402d948c1076f02f018f806f8818fe4a2073f0b90a06a901ac3881c2a0ee002073e40073d0edc0078b81bfb06efc18fb47f06084321c8601064a8ef01aa4060b81bf867537b072f81cf614ec419fe06db01afa1b313e068b858d7a418603be1a8070a81caa3bd116e01df4061a9cc05c9d77252810709c6b61b70ca8166c3f300fc46980063d9ba8eb41a2a2fe0818c2c9407089794a852e0182a7fa72e070b09c4ead8b0b8418fa6eb5af4e4060d0b900078e01e397a9063d51e41cb9075a40254c8c13ab073c81dea072c01c3c070e81c38070d8183c0054211041b75068941a79069dd0e5285294037260814b13a0061c803b6594176300feb35056e46e46d1af579d1b8025d0841d65e32b0579aa52ccac173906efc187f361652b30b051b10c4407b1ba770a8d654a0579d0bd05d4828101e0da97480436a506014bf749521a0506548281)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1721b30b058fc329946010a9721805ec81e01e81f83d48d08d5faaa32d52816614a907c001a42141d3206c801d2e5b80fc076b86a1de81c2e7f2071a81ab206bc06f5da9e801b36001a1b079d8407ba01d2f06be59841d3106bfc1d29074b41ca50718c1c61061dc18690758c69cfe81a790b0069dc9dc1c6f6322ee1a63f177b06194ab19c199caec19e907ad1cc802e4c94107ac48e5afc5e4192a06fa068e486c82c11a3066e419b76a032c2a26773f6001958079d81c24641c222cda01cf428fdc1a742056ba730d652109041ca1061cc186500b6303041be0060b81f1e819acec98b4ba4fb0fc57e0196006ee19d07a4fcd78c9fd95084241620001841ea07f050718fcc1c22072f81cbc072e81cb80a906ef81a6e06b801ce4062913b81ad3ed3ccfa819644ea7ae062f02a108601065947fea365d2810732280e90113de10306aa52070e43b4a6b3070ad486cc2c1072e8eb018ea001d390e97e507284f9ded4038c3c2074e01c3449f91ac01bf4072e8a7b400d68e06a94fb01a691b4071945068e41ba71ee179072dd890187b521640b04032a19c11e1a64cb0b041ce00091ca070c5efc372d4a0129aabed48424106fb41cb300fb655043b61ca01ed8fb6b0400c1d3b002075f80075fc1d660681e206fcc034c06fb019284ac6a33a9073b01d383819222043bf2ee068f069c1c38 0x4006062f01f77100185cc800607ba01f465002c118800a03640028002e994c1001e3600a865404007ae119c007adddcc0078d4ae8007ad4dc8007907b941dd3501abf06edd4c8523a7b1071e41c6b060a41c7306c8c1c6f060c4193352bedfcbaa044b7f2cc4241fcb3219044a01970538001ee10a2060c4f074401d41bb352e06afc1eb70670ea338434074941ce30738418e506c8c1b2106abc182353c42b7ef063f5998a06adc4071bc1aab6756740669438c20e54e80e406bdc007b80e074073665673066881d2806ff94b81bb252dba97439054844a0030182e07f0723439c1e701c1ab40ef073801aac539063881d2206406ba81eb24a3065e9bf8182a064b02cc49cfb8fad3fea56cc6c1065fc19a10668d4cc2fd48019f5542b31b047a9cb54a050a5442810da9428040181b018280791c3841cba06a994cc18bc072c01ab632f06be9e07ab11f419746f8075e09881c667f8064992d94b0fa0f953e419b6065f02e92dc19fc427510a05946cc2c100207ad5cbc0081bbc00207594006607ac8f2c1cb606e913fc30053210041d2f001c41eb0060801df2063064241cb2069f94ac1cb406d99ca96f4a35dc81aba070d058419e6062d01ca8064801c3606cd81960074a152cc8681075e43b6e620106bc01a7a075d19d41aee06af01a6e3be06ad01eef4f8079812c1b9002dd89c107e) (cond (Nat.blt j 30) 0x1760074f12f41a7e4e80a94bc071002441bb30020a4003068dc010b73300329bb40081d3400324186500320cd800c1b3500306cd80181d40181dfe00807500706488018192f005073e00101cf9003074e80081d73001d81d78074f81d22064b876190eca878041b0527e08ff4d3b04aa06b06dec1b29061ece8128ccf96dcdd0db41cbf5818ef0749419dca07b56fc1901c6b4819ab722005074075d8182a073e81f230c19c223806be01bf4064e90f942a22a506891d84a9c0073064ac327c074ec1cbd061f41b612ab070cc1b418d9e0187f7fe270067271001bb6067c81cbc601bf2002071073ec3278001c01d72078e9e26c067c018c006f073e44060a4194364196f063adc06c8daf81d376b50649c1cf707abcfdcde862e647f0768d6c41d213b94a15018dfe85c9dd4c91e08eecbc51a8b001901b226734ff2af001b41cf70609c18c1b216bc00eda95041d34075b81a81a5df419ec0617d5c49a13078d8372cca012723f32f277114196b2a5075d51982073f4c8cee51f4ca8bc4c9c1ca7001cf4060901801afe6b9375073d81822369720001ec2cc00e0135001e86f800791e9001d87c000770751f2001d07d000732e70039529800720e44b000390dac00e2dcafb9b04006d6a0001b48a000bf42b002fbfb24c641001a5a800068edb3219040066522001941bf9002dcfac00623f9 0x100308b40a0036c187f00358188bec00818502fe00207039ecc0082e00081a6400d45524407ee82c650b2c6c1061e29b7252810030640eda65804009e064774002075bc00d4253fc00c1de9002077a8010b20b9c00c1f240030ac006065f00141bfd00551c8c015b070cc011a06cd800d927500260ba4038f4585564370684bd074edbf818673ba3785f13a70c1fad07ea81f88c48c02017391553501a42ac1aee07b07906c0020730c1a2d0a00172ce4d51c948c065074e018644ba6fb3b73755ee3a443407780192e07d36507cb12c41a5d881ac1a00181c41a2d07f081fae069941cc1d2f009313550291063074d818624b86f93b53735ec3a2079f0192c4327e97b13774bf)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v873 : CC8.value h 873 = h 3 6 9 := CC8.value_turn h 3 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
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
        exists_eq_left, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v873]
      cases h 5 6 9 <;> cases h 3 6 9 <;> decide
    · revert c7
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
