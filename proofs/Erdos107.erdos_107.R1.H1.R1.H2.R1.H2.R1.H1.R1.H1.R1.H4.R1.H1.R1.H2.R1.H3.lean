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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,true)],[(564,true)],[(1724,false),(1400,false)],[(1724,true)],[(1385,false),(873,false)],[(1385,false)],[(854,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013d00dcb6404013b00cba650400e500fb9650400e300eb9650400e100ba9670400bf00ba960040144c4032e194100d00c98610402c2e402e61841001d44ac032dd941001f80325d941001f002a5d941002980361d941002902f40261d941001a403ee55410019c03ae55410019403ae544100700fb8550401403ae154100f00c985104035d00b98510400f200d87510400f000c87530400ee00c87510400ec00a87550400ea00a87530400e80a300987550404803ed954101000eb65504038036d9541002e403659441002dc03259541002d4032594c1002cc03259441002c419402e595410022800ae06200b96530400ac00a96550400aa00a96530400a800a965104006d00b765204006b0a400976520400690a20097650040000003f0402a6108101f00987450403c02e590c100000003c1008764704007600965470406c01d9510101400987370401002e58d410000001bc100b96330402802d94c01008009653004018e007653404010c007653204000000df0401950d4100000007c1009872304074025948c10000000bc10076524040740290c90101b0084324040640210c80101700743240405401d0c8810130064320040440150c88100f005432004020025944c100b004321604024010c848100000033c1009650304010010c810100000023c1004320204000000af04000027c1 0x4022c0fc753804022d0fd653804022b0ed65380402290dc65380402270da65380402250ca65380402230d865380402210c865380401ff0a865380401fd2250d765380401fb2230c765380401f92210a765380400e70cb98280400e50cb972804012c0cb87280400e10cb94280401280cb842804012c0cb74280402340cb632804009c0041b600406c00543070400879000c7e80087ec01e21ea07653280402260da43280402240c943280402220d843280402200c843280401fe0a843280401fc0c743280401fa0a743280401f809743280401f608743280401f407643280400e50cb84180401aa1b207653180401b007652180401a107632180401ea0a432180401e809432180401e608432180401e4074321804017c1a407653080401a2076520804017307632080401bc0a432080401ba08432080401b80743208040178076510804016907631080401b204321080407c03fb714101d00fedc10406c03b72dc101900edcb50405c03b72cc101500edca70404c03b7294101100edca30403c03b725c100800dcb94040180372e40100400cba97040000007f04032ea40100400edc87040000005f0403b721410018c03b2e0810018403b2e00101f00cba850400e700fa9840400e500da9820400e300da9800400e100ca9840400bf00ba9820400bd00ba9800405c0372dc01003e402e61d41) (cond (Nat.blt j 3) 0x100e98cebae59424100e92ea59424100aa2e6194241005e7fad50241005df72d50241008c3b72cc241006fbfb14c241006f3fad4c241006ebb6d4c241006e3f2d4c241006db72d4c241006d3fa94c241006cbb254c241006c0af3ee54c241006b8aaae614c241007f3b72c824100adbee54824100ad3ae54824100a8ae614824100d80bd2e594824100bcae590824100bc2e58c824100982618c8241004dbf94c8241004d3b54c8241004cbb14c8241004c3ed4c8241004bbad4c8241004b36d4c8241004ab2d4c8241004a3e94c82410049ba94c824100492e94c8241004889d2e54c82410048098a614c8241006d3b72c4241009bbee544241009b3ae544241008eae614424100be0ab2e594424100aaae5904241004abed4c4241004a3ad4c424100498982e54c424100a8ae5884241008f2e5484241003a3d4c842410039b94c8424100392d4c842410038a94c84241005c43b2e6201005bc372e6201009803faa6201008f83f6a6201008f03b6a6201008e83b2a6201008e0372a6201008d836ea6201008d032ea6201004fc372e5e0100ad83fb2da0100ad03f72da01004e432e61201008a832a61201004d432e5d201005f032e1d20100aa8372d9201001ec36995201001e436195201001dc32195201001d42a1952010049c32e60e010049432e5ce01005b032e1ce01009e8372d8e01 (cond (Nat.blt j 4) 0x7fb728e41011eae61d0e4100ab7fad90e4100aafb6d90e4100aa7b2590e4100a9d193ee590e4100a9518bae590e4100a8fea590e4100a872a590e41009feea590e41009f4eb2e6190e4100ce3fb72ca4100cdbb72e8a4100cd3b72d4a4100ccbb7194a4100fbffad94a41011ebb6594a41011e3f2594a41011dbb2594a41011d10a3ee594a41011c909bae594a41011c2ea594a4100dd2e6194a41010bae61d0a4100bfbb72cca4100ff3ee58ca4100febae58ca4100daae618ca4100bdbfb72c64100bd3fb72864100bcbb72e864100f94ffae61d864100bbbb72d464100bb3b7254641010f4fe2e61d464100ba3b719464100e97fad94641010c3b6594641010bbb2594641010b0f83ee594641010a8efbae594641010a2ea59464100cb2e6194641007ecee2e590c64100adbb72c864100ed3ae58864100c92e618864100db3ae54864100ceae614864100fe0eb2e594864100eaae5908641007c7ed508641007bf2d50864100e92e58c8641007b3f94c8641007abf14c8641007a3b14c86410079bed4c864100793ad4c86410078be94c864100783a94c8641006fae94c8641006f0cbae54c8641006e8bf2614c8641009bbfb72c241009b3fb728241009abb72e8241009a3b72d42410099bb725424100c8ffad9424100ebbf659424100eb3f259424100eabb259424100ea0cf3ee594241 0x405ea965cb1b0403e5542cb1b0403e4532cb1b0403e2532ca1b0405e2576965ba1b0403f6530953ba1b0403bc532ba1b040570963b51b0403b1643b51b04056c962b51b04056a964b21b040568963b21b0403e8522953b21b0404b6864921b0404b4863921b04056e879631a040571427651a04056f327651a040560427631a0405a4965cb0b0403a0532cb0b0405a0534965ba0b0403e24ee953ba0b04037a532ba0b0404ea951ba0b04052c963b50b04036d643b50b0403b84e4953b30b040572526965b20b040524964b20b0403b24be953b20b0403a2531b20b04056a4fe965b10b0404fc964b10b040364532b10b040362532a10b040529327650a040527417650a040525317650a040523217650a040338321510b0403ecfedcba90403eafedca990403e8fedc8690402f73e6fedc7690402f73e4edca7690403e2fedcb590403e0edcba590403befedc9590403bcedca9590404a53baedc975904052bfed87590405293b6edc8759040527edb8759040525eda8759040523eba87590405214bced987590404ff4bafb987590404fd4b8eb987590403a8fedc6590403a6edca6590404f0fec96590404ee3a2edc96590404ec4a0feb96590404ea47eedb96590404e8fea96590404e6eda96590404e4eca96590404e2fba96590404e0eba9659040372edc8659040370fedcb3904036e))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x101ca2a32d928101c9a9f2d928101c921f2d9281013d6a3195281013ce9f195281013c61f19528101ada61ed52c101a9ae5bd4ec10139f193acec101396993acec10168372f94ec1015fb72794ec1015f371f94ec1015eb71b94ec1019e2e5b94ec1015db71394ec1012df59394ec1012d6d9394ec1012cd93714e81012c593694e81019de93594e81019d613594e81012ae9932cec1012a65932cec10129e1932cec10129659328ec10128e99314ec1014e6132e4e81014ddd32e4e8101abaa72d8e8101ab25f2d8e8101aaa1f2d8e8101aa2932d8e8101a9a532d8e8101a92132d8e8101a89d32d8e81011bd93294e81011b593254e81018ce93194e81018c613194e810119d892592e8ec1018c261ed4ec10118e992d4ec1011857fa592d4ec1017f25ae94e81010f592e94e81010ed92a54e810188612994e810188a1d258ec1018821d254ec1010cd58a19254ec1017e5d2194e81010d94ffb0a81017aae5b94ac1010ca94f94ac1018ca5972cac1010ba54f2cac1018da5f2d8a81018d21f2d8a81018ca132d8a81018a16f2596e8ac1016ea592e8ac1016e258ee8ac10179261ed4ac1016d2592d4ac1016ca58ed4ac1016c258eccac100fe15aa54eccac100fda14ea4ac1016e21d254ac1016da1ce54ac1016d21e590a81016ca1e58ca81017cd6c21e50ca81017ce1d72c6c1 0x1017ddb9b71fa9ac101eb6e5fa9ac101edf21fa9ac1001834d8ecb6a040060c97b75fb2da810018307b187ecb6a0405e9d7eca6a0405e7d7ec96a0405e9a7ec96a0406b4dcea96a0405e1d7ec86a0407a5a87db6b0407a3a87d96b04006082a372da8101ff96f69f72da8101ff1dc65f72da8101fe9dee1f72da8101de61f729a81016d69f725a8101dd61f725a81016bf1f6a5a8101dc61f6a5a81016b69f721a8101fb1d86a5f2dac101fa9daea1f2dac101fa1da5e8a61f2dac101d9ea1f25ac101d961f2e9a8101d8e1f2a5a8101cafadbf96c101ca76dbf96c101ed325bf96c101ec9d9ae5bf96c101c8fadbf16c10198bb73ed6c101eb3a5bed6c101eab25bed6c101befadbe96c101e9ba5be96c101eae1ffad68101ea61ff6d681018d372fb56c1018cb72fad6c1018c372bad6c1018bb727ad6c1018b3723ad6c1018ab71fad6c101bcf25fad6c101de761fad6c101ddf21fad6c101dd5cc261fad6c10188371bad6c101af76dbad6c101da365bad6c101d9b25bad6c101d92a5bad6c1017db72fa96c101d9f61fa96c101d9721fa96c101cf365ba96c101ceb25ba96c101ce1bb2e5ba96c101cf6a1f6d6c101cedbda61f6d6c101ccaa5b6d6c101cdea1f2d6c101cbaa5b2d6c101cce1f2e968101caa5b2e968101cbdbaa61ee96c1016eb71f952c1016ce1f2e528101caaa72d9281) (cond (Nat.blt j 8) 0x11da7bd30d63c5a21e6060f59b1699e4224600d4c9dac189cbd2a9ae1ad818723f6da810687879c4f5f071004d99a1dbd0b184ba17443e0f874180401d904010fec98805de0fe4036e618100fdb84043f61d2010f874280418340a767f4327f6d6817b300dba850403f6e9016301ba3f646600fdb940468c5d43f6592010fdc7480403721dc100dc87004cc5d3254a8174c953a043721920112a52679cdccedb2109057dc48727f6ca816f94e19724ac12999c01206bd3f60fdb98804fa5e883f7262013f000fc984043f258e01248061850d09c9ca5c8d0a002d4c9414234eb0fc874805cb448140fdca88043dcaa8fdb6a059e11a9bbfad4842415eb13d0fc95280403e70fc9648049a96c16903f254e01139009a1dd50a9db403ea59010fa8748043e990a014633f74b96f00742108057a00760edcfebb04073eedcfbab04073cedcfb9b04073adcaeb9b040733daecb9a04077aedfcb8a0400e1edfc98a04006083b7ea628101cc372ba62c1002edcbb73b26281002e76bb2628101cab73ae628101fd9ca373aa628101c9b73ae9e8101c9373ae5e81018c7b5fedac1018ce9ffada8101fce1ffada81018b71ff6da8101beb72badac101be3723adac10189dbdb71fadac10189f69fadac10189729fadac101ee765fadac101edf25fadac101f8761fadac101eff21fadac101ef6a1fadac1 (cond (Nat.blt j 9) 0x1007632604d060f46e8032a58c10a87428042a1cca0132b071cadb98a055b94983f7292013ed7ae18507621080429084201575a4c962a0405ed6ab0632af5007e57ad7ab0bca4c963a04dcc0062fc6c02cd1a81c163326ec0feb53805285b8c2dd6065237253f5f89ea021cc8601007321205e902dfa948424136e6a1f258e810c87218061ea58e814e1ee94a814a843c6b60018b61a777c0aa4610670af754f57850dcd32939b8cbf5aec014c844156a210e9ad0b0ca9648050f61ea54e8174a953a05551184ee5700ca8420612a54a81519e5127d0a9632804017f22757d5355b90a247174ba53a04bda1ee94e8172f2093ceccc350ed053d4520018ab17c07f4367029125325b642c00b953304bf432a1d20146c47aa96b53b043fae9e010feba88043258c6010c96328069d2d4ec1a87b53b04018c8441321650b04329d0a010c87328054bce950b4210842010fdc8480613258a81003fae5e010feb9880428c87ec2ca005a1c8c1ad0890e967ad42e67a7a143e783f6e5e010690fd984805fa50c0900b543504aee612d4ec12306dd8dcadccd3d0df2a3259281974b53b04325cca01069a97b53b041e832a5d201004f99c1dddf43406047831e8d090d383f6192015a717b406063b5da83e1cca015f85ec87c953a04183e0fdc87805eb02db61bad6c16b701bd44e19a9dc50b8677d3fe 0x112f064d36bfae68113a0609d68a9976cac17adc8fda6a04022d7ea060b94d41828061804c13fc1dc4d4de48ac4f84060901f1c849cc0254c941a4c953a04057c56c7aaa8fdc6a0402287e512e12b4fa06906a10183b0608c30e0062ac621ca820a416207237427c56a1327ff015ddff84c4a8c0063bd5d04c1ff402257fa1284f70660677390a06275ff4275ed064a018ee26b2795a71a31797330fdc73806ebfae68173c652a0403fae9810fa732805c8a9f254e8127b1c1ec4e401fe7b91214f07324f40ba37400c96440432590a017bd4c19aa060a5ff5fadf9c193f2e887c964a069f2592810b20e10fdca78058cd6bca8459418818285f76bd25ef84842951b044adbc02a019aa5b94ec10a300192536c07c7a60ca84280612e94e8184a953a06a12d4ec14a64aa07c72006e4f20169c18204e7c8db94a07236d5281b94e53b07b6d442416756e51f7120c8db64a0590ad46c1007a819633600ed4bc6fe38429089f94351aa4cb53a04ead4a401e8063dc196130cf884207e77fb7f70076322041b4da5c8d90ea4b96fb198854d52c49bd585aad1adef9084c963a04025485410ef681b01e528dca87b52b05d87a952a041b51dd1edbc5f4e3001e83f01fdbe801e10e44b300c9642043f7192016a757556b077061895a55dcc9d4428169f9c3e0ca88006f418ec064d818ccfcf0e04af)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x114186e187f47bcba5abd8b4a9db9d2dd9c44f8ddc325d0a0184c732a052cc4c1dcc4b7adbd4ec1060c0056d0600a12e13f16e3009e85c81dd9f05f55b1eb8ff0031d0c4160ec45d5884afc1a3100feb5505b8018a766a3ee74cb53a07fad4424136c3740b76a2932b51b043f710a010b64bc74c932a04db50b18c281180271565346ec4e04943f721a011735627a40628c1871061bc18690ab3b43be4324346f442c396c17981a335ae1ee84cb53a04dfe1d32cec1087420805dec595ad43fa1920130ac8b809ca13254e8116600fdc64046911e1cf9ef05cbfac842410618099e197acac1d65eb2b045e1f9ea3fb5a81009954e45a14dc18e818186606190183e655b45fddf6612d8ec1feb6329047844edd3258e8142ea58ca412670098018e3063a54d058d3e94c836a86a03b63b232c064060bc3fc0325d0011371bd5ed4770ff0a7120261121167179008f9fe598002550d4157716006580a8c6ece9c4d41fc4e4ac419eb060b0182832987c954a04c903e048c191cd86a06e05d85bcae070b8626008edfe1fc9fc44f9e16150025d90010096433055ac025d0dc10ef0f0062ed5c95c0463a732632b97321904193a27d2730fc1b50fd12f0fe1331b30679432190a01169620008d43b43b04e149c1868060d94f4916f00ca966048e9eb84ec0321d0810c87418044aa5d2c86c11af227 0x10ca97380612a5ce8122f0710018ed063cd798193b12f0a64b663401794193a73b46907c5e76e53e95c9c49f41b8d17f0698cb064881f93dc1fc1924141b021d086011a50a8421805fb46bd1a4d5a52737ff1792f722b06741d2a4ca810019fe3e54655e10f4064d85d5494021d09010651ea0780636fc6fa0fec728041aab931b50b05085942c172c931a0590019f82730645bb064c10fc5bc1aa14e767166b07f7f7062c05c469cbbc5223eca9519049a87166009956e4192e6b70a61220fec74805d069c018ad1a40feca880499c51784fb4e36677f367d0ca963805d2a58e811fd0dca74804023f567b63210905ea31fad8e814f70dc7328040062c84e1a941a620666af5775af06491c956c59acbd418ec4f56b906817d6c4a1397fad8864128b25ab3ad8c864107a1311232bd193c45b91c56c8eb97a045e65ee94e81972b51b055b1f985e45ea12a5ca811f14c064d974b63b0489405a687c962a0421c842016603a8063e4e995b16984f818660096320050a52d5600eb6350559018e1438feb310905ef5cb2cc68113600ec72404acf1d394ec11e600ca93304313e4e138371d0a011691fa021324ca8184a932a043fb212010dca8480721f94ec12a20ec01acdde44cc8060dc02a2060f5ed018bb1a553c13b068576787b03f72160100fdc82044d059c197900fec8604f6a1063) (cond (Nat.blt j 13) 0x11281a300b632505e858a5886d42c13780a9621805d2588681a63b52b041aa70a874180613298e8136d63d0ab06500db88559884b12c83a4372102010dc8418042ce12588281849721a048a7fad882414fb4403682367b04be7cd6fa065dc3ccfb8f0600dc9848043c1ce5d955fcd2d9c439418a518fc97e53b042a5cca01849732a04d807dc186e57a5f4063d87d479c7c57e002ea5d41061c403622304b81dab01ae71ad0a74f60b16f4636ec97439048803725ca010a7729631a042ebfad8c6414f44a40a91f157400cf48ad2cc37259201c96e53b05bb55ccf85ce40372610148ae0b80b901f43725d20100fec8404025d0cc11f60fe87480725394ec10619437250a0118cc81c0a2ae08947a07606f0060ca63280418418e4429631a046d298ed46c15e4334005d85ddd258ca8187eb63a058cad46c10018352ad62706a0690018ff7724a05fe5fc12e063acb0dc8748040321d101274272063b403aea401066c11e4792a52d4ec11e51b8060f802a5d00123f0640c6814f5bb5acdafca8432194a0101dad1d41936063fa9321ce810feca4804a8dcc59956941926178152fc05ba5f20659dda02a57d0e064cc18ff063e4d07b2aa0677306643380be5a40649418f7fa52109050f4325c8601feb520907f948424116f97ba52a0721f94ac1973b52b056b42a1c860106098beaa5ed4ac1 (cond (Nat.blt j 14) 0x101ddc1a761b723084c973a0419f700cd4d9de94192f00fa81b6306bb4da0ae119158040af12d2246221241653740e23343667a4064b8006bb0d9c18fb00ecb530418e266e172062c048d8831fad4e8112a00f981b81ae93644382b44606ba067e419e50678419bf541a2d42c405840321d00136f1200bd32f42d361dcfe98a04183a760a4c853a0419610e306085cd4d9599c19ba23a0dc72180418b65a0fb5210904fd71fa58a81062c8321886011032a18e0174a863a04c843f0006afcce0193a328a86eb5b061aa54a81dcfea8a07aa7ed6c100197406bf9aac032191010af1f152416c5721ab6285e46f4062a8182e16e0639019ad176865cb2b0533bb064d41931a8fec6a04bb932e52a53b63a40f000eca650403b2065a41b6e07642180419e427f42b06be003fb2d8107707500dc96404e8ce8429cab0183156906494a800361d1010d8741804ff43610820100764120449818755b50d8410807f2c8424116100cba250418b66e03ae20ea839089f2a7ad6c1ca9eb2b0489a12a48681061e7b2484241065ef197acac12a3d8fec6a0418e40036a1d20100a8742076bfb22810fda7480400b8223ca6eb5b061e994a8100de41a302671227e14ef0700604de0717af6e33ff065f8197007d4819ac065e019725fd07e236ec963290549325b94ac1061dca2fd3217c3c8032e10814ba 0x419b366f0feda780437214e01ba92109076bae6281621864a92b05972a4a8100da864041b31370066b8372a1e01a65cb2b072bae62810feca680404310689819ee7252ff0658c2e41a92ac1b0ab018337f906ed861ff1f032d1bb4a1060851dc02d4c8c10076320043d108fb2cc864157e0a100cba350419f0064eca765433001a21064060b8a9c1b2f3aa1670dc741804688188182362d2c1a3a6636612be27706ed494e37f1063c4182b0c1aac064d432a54e012b146e3b624694ed0488dd81c81cc006cb0d8c37294e0114ec84811c293214a8100ca85104499d2a146813a716401090bc91f85fc6e91a8fe0fd920a42a142607e1600108c18252f147d0648cdb5e943ed2dd1cc182317e84ca53a046e11991a0192c3f63f4402889fd0901f04f80421066e01a2406de819b713c6188c1b2437f0dc74080401d9008106084bb51e41bb70639ca543dd1bc5e89063fde84192d7b7425339108e5fbc02590d410dc9638044dc03fc46c1772ea47611188b886c8032a54c126327906be032e9d2012400be3ed3eb6711c1e418b9276a95cb1b0403f7067e81afa343bd19c5c818bf0053101041bae7f82e4462470069fc1a797a000ba97705eb429d442013fa32e2031aa77c3e83e60d87328041cc9c0fd44b04bc03f22e046c008743104210c4201238ba7431904fc44b84af29fad6c1))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x4295c3e51c5dcadc36a5920106be14b41833066ccff419bfea6fb5b04eb41b63061a01c2e9908641428651a0723a99281063017f018760a02770ca64280419b906457d7e357bc8ea96a041983cf73fa9a81001a7706ad4ab92b97f9f81bb01b2b066d819a8062c800698929c1a7c375521066e43801baa06406ad0196362b26b069c81a7606aa01c35070dc898c06626c5712ad22d00ec955053e818625fc47a478061f01d0c420100b531304197e0b206900cb536047d4ed8186d59fda8eb6b055c850711be5ae4a00da6428043f6a1e01dafec6a04006e850803e0032a1c012fa011f01a377703b636a4f62e2066b82d41b7f06efd098cb843385f25eea7cb54a061ea59281501981a00479068d81a3476d3b33674f35fd06a00b5431041972061c3facc86413aa00eb43504eb9842190433e9f2192813cd564013941b765f70ed2f07f2a3ad2c1ca8eb6b041a380a842080402a108810a8642807213acec10dca4280418ee0dc8428072ba592810a747e011a4e8ccdd38d7b4eccd9803b219415380c3fb29e015438532e4014b89b52e818300dc642804006dcc1a21067edce078d476c5e65ea06590eb8ba88e419340648018666b067266406089f9818a8062b01a750709c1a771fc065c87dc1d908201064dc3fb21e01068e721bad6c1008652304037219010dc863804ced0e3217acac1 0x10feb87806e3aa5281942a51b04006d88cf41f832ea1e010e2ba8e53b0773faea81013ccf85f9c2c01ca106c801af406b881abe070d9b27c064ec1933063959a56fd0f4a06d810b41ba66670dca6480440b13c32f900ca961042ac1e02fc2f4027906389b886f1f901bf90649818a27e21b606bfc6f5b809ece3a04232f9582997001aaa4ef06a94ef41abc2b25f952c106af56e819ee06bec19aa2b206bbd6c8bd09d21f2d528100b6435046c86b418f8061c8785bc9af0db41a1fa18c6d42c12271ad4e91f4013a8192a5b6067a81932660273062f019a63b8067d03841c227b8102a56b8bc21f29928156f63d00ea533053b1989df0006a89eec19275b34310679c9c018b900e543504192e63c070a721f952c10dc872805ad9ac86c0306fb418fa061d9ed86a81af31b16b426fec9510904dccfd8bb09079280065f82e45067c018ec06191dd9c89b801af126d72808fd419be37263a36e01ed4bdcba81dc8c8eb64a0652e94e814f7065d40064998d0ce9ec8d9818fa061d86e4da81aed0ca942804db49a2ea5442413ef942b51b04b9323ae5281070012e41d81ae6065d58f41aba0719c1c697ad2383a7067ac3c94cd300eca9404a942bc1af7da9eb5b050076369198b4372d4e01c8eb53a0589c53ff3b20dc8328041d0ca1942816f3063bc18bd067840069bc1a2c0a3066b018aa6b4) (cond (Nat.blt j 18) 0x41aa323f0fd2843af5692e3074060ac5181bf47fb06c1c1bfc2af060fd9201aa124006da5598014c8041067941b3c06cb1206a85aec197b060dd7adf8c8b07fc19fd23d0fb00874220488473ac5622e0301c4f8018280cba8480402ea10817f60670feb84804aa418394ee3aa5e81069ea5d294ac1021f2d4e812ba5419e5001af753c0709c1cec073a81b6906cf41b2b06c9c19ec071fcfe1ac98a01a3c3f406fb41976063c97901b6b068810060b888cb0c1b23243c8d951bc1a343ec638849632a040060b00372a54108192b63b5fb5f90f3125060d43800624068e1591000fca95057a6a32d52810fca878042f00c84e53b04b9419bb2c006c9c1aed064c002950d41071d0eb01a3b3ad781831068fdf95687ba54a05aa3fa94864106aec1a7b6ff63ba52a05c80ef99c11847eccdd206af8006ba0fa57e41a753e50638c1b3c067c60ca546c15b4064a81a2c6a2067a0bc01c6f3321f13303333be06bb4398a066d01a2400fe955054e7727f96c1dcbfe5b0403fa954143bdcfb98a04c3300bd068d41ab72b922206bbaa325528108a06a00daf72bfa6c10ab0f0001abe32706b9018b906cc819e75ab06484193d06ed01c6678cd97fc1ab13af3b326943632c06acc7172a3952c106ba599ae1394ec10b7dcfeb8a0400ca8328048001a2737929ff41a2b7b1dcbfeab04e81fd3fa944241 (cond (Nat.blt j 19) 0x1062c41c3606afd1a41c3e0b6067afa9bd4ec14600ba632804072409f911841aa6071bc3001963064fc19c9c807e47e226843f2673fa46306646b274001b3d101a33320b74e53b04c8773fade810371ff96c107f2fe331001cb542c7286fc1c9f885a407398ed0ed54430141ab00628a12a58e81073d418ff6a106eb01c81a2deb93209044e81f0bfaa72d4e81010064e019bc6246f8060e8ff818a206ac018360a7061e81d019f234eb4ebe5d294ec106dd01abb2a72e923823e06095ee41bb40002a1d10157d060f53ac0372a1012770ab06d8ceb018363fa061f8187606ab028c06f3301b7406ae41b64501d6012e34b066dc19330619ded41bb04a7060842060ec1dc1f8fd16ad32a20019b6064c9ed01baf06080186606ac89d17f94b882a17262a3c84e52b04a908c15e48ca125886812f6b97e52b07a98842410a506b8a5ce98ac1060ef23aa5e81501c2307b070ac186e001b41ba1f2d4a8107927d495c818382f00a1015cd0acd43022d0018e0062f0c237001b2e06ab401cc8081087320805b8509c18bd06d9832674cbb019c0394c941065809cc1ba10109418bb06d90182b06706e0c87208055e84b87e52b04193d27006df8006a99b80522f1019a4060d1fa03060a01901acff15e2e1f94ec1067c4006dac1c276be22ddcfeb9a0419a17e54275ef067fc30679c1b3e06cb94 0x41b74334374064eca652905dd405f606fac1bb3546d41c6d4e406ca01cbf0feb518043fad4a0166e6604664ab4ac0ae00b53110402d4c8411f65e60dc973804ac81c76071d0192b2b65e3441929066b43f97dca1dbf44067cceec1aeb1ff17432d5ef27152006596a7fad6815230da95380419b93e01a21705c0072dd2992941cf1070841befb9721090418f50d87218052f49b0a5ea06da09c4193e006f8032cc941ecb3109041bfc06fe927f5001b6e06fac1ba5072c52801ceb00ca765043d86d85ac985d8c0254c0c13bb06ad819e8eca9309045841bf8874a93b041ab84b506eef63fada81064d41b25017892c08073941cb1072ad8f10d18c838d1e81f03fcae81c67068e018fc064d8a9c18ea00eba850469d2f81bee06f883b803b215411791a0069f01a6c06ae81aea06d813cc8066a836f473c00eca64048e4087a642a044f44fb6bfada81001b7806dc56ed2a41aed0a02538419b506aa41bee06fb1394ed80190c5c106ec51c81d01924064b01a41c3d06388a856b81b3a06cd9f9018f22b24aba8dc96a07b2c842415be00fda84072bfae6813a7d8fca6a04036a59011a106bd00073896cc1e10e5cd4206fe81ab35a126d47022606dd80073856c9281ca0606106ea41dd0e1cd16516c0bb932aa072a403b21d41563301d3b06ef01bb01df9d1901aa71018ad06aec2f81875))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x439c19e306c3a860197b070913061941a27063fc7b0193f43306ff01c3c0699c1c743c1d2606cfc19fd4bd291a0fb02fc1db73684e00a30618c04397a44af076d92e01bbe4bc061892fc062b06f981bb1581a81ca20eb1323a61ea4f9501a61066f419756b1070891068a440fb06500ca96704032a58011ad06ccc4d818ed064a41cae06cdc1b294e1072d818bd12e0fa4367a106fe01db34ac06eec183f4bc06bfd2e41ecbf01e81b635b9018a13d91066e819ce8d3065c81bff381860068881dad070dc1d31069e819361e706ce8d473ec962190466230ef1cb8c446f0b94ec62557d3633a3eb6320904192225d886b52e403725d0106fd0183b37c76b003a1d8bb2d442412f8001b2c1f9063c01d3a018841c284ef2819b306037c30196b06fe07060e419fb1e05fd0e92bd091a5dcc3941b214b90f9072c81aa97232e72bc6e52e94682f4018801c272df37b4ee065a81bf71819fa064b83fb21601073e17f4cecdec18fb1a64a084a962a041bed2e407106a98361d0a010765eb017f13a81a3206bd12b018a02e27ec47d325074c97e818ea33806c9818f8017ec1bb800c9842041c2d06fe41bf352473e5203ac4b70a806be81cab0f2b63e52b04bf8006ed435c6dc1c6f5ec2bd5ea064a9db92c13f819f2071f41c7b070ac1bf906fdd8064c148819201255fe06fbd3a49e018c196a5f6 0x10778c1b3e071ac1ca106c065d0953c7f2164a8cb53a048945a97a403721d0100dca70041c6426242f26523331c412981960ca442c1328651a0402e5454100b9103041b6106ce4a240071ed00719c1dbb072941b3406cd81c6306400fedb4041a402d4c0c106b801abe063c01b2406ae9c881d7906cd83fb6620169bb61f659281a7d964a0418c8e14ec1bf31f20da853806a172c6c11d147a1e406ce41867328510a043b2592010da832807fb254641a8c953a040731a84cb3b047070b50001c25070901c26071d81b257ed070e01dac071a81df755b073d01cb006da58dd8d58cc1bbf0dc9538041ced734603fb65e0122c0738002d5094152206a980372e901074062fc1af906bcc1b3f6bd06dbdbdfb1bed6c1ec9fb5b055d96ac7bc36a192010da842804afecb32907fb2c42411b63b25a8176c1ae0d964280469d90b2c6c146ad8ec64a041bfe001b646ec0719c1af67be070a41bb616a1b2d6c10688c89478005ec57400d86440436190a011a62ab06ae001c03fb2d41072a41c7106cc97b003fae101621065b43fa1ce012fd0fed87804f99e8c19395e5070f81bad06b961bb2d681018bd3f4eb84f41b81ca6447b8ea83bc1d28685071d819210e9069a419e5065f419616b7070d01c2643506aad506ff81a29068b440638c1b3d0c1c364bb4b772b06adc4982a213254a810a1003) (cond (Nat.blt j 23) 0x41ab4079e8406fa8edd5903568071fd5b11b97bc9c939400ad45db41be34c19b3627234102ac1f881f8062b41def072a81dfe073a01b77072f01e691c1ab30c1be9069cc1af73b6563073ab63aa52815661ff071f55a91c17b49c138c00ab76b06f851066c58948c803721c810a81f5062a82901881c06301ca7077ec1cb9073941e66066b0928196c063e018b60739c18fe0d7ad3849b91a81c7b2363ae52816f11f906db4006ec9598182e5620029c1e003fb25410a0781b003b72c411c1ce006dbc1cb40798403fad4c16e657ad8e964a041c74467267101bbffecba0907fb2e86410658c18ef062b48897881bab53f0609d4ec0072bc1e3c069981aea2215e106ea14f94d94e807fd06797fb2e8e4106ee80072b818c1cb806d9c182f072b01e39077065fc1f4906085606bcc1b3906e941aef5be7b9069d402190881078d867457f47c998366a073b579003fb29412a02f2001c63072d41b6446c071dc1bb22ae87a954a049cc00786ec06467a069076001c60072a01cb206d841829078cc1ca67fb06dfd6e01a6f23875006ba5ecc1c41dea066bd88c1aed469071c08903b49a9bac9a7c954a040070f81e3307590cfc1df1071b81c72072901e3106f065dc2a590a012294fe4ea5bc26e0d6d41b7c4209832109054f5fcc35ff5089c9a45266001c3b076bd8072b41b3c060901c6f (cond (Nat.blt j 24) 0x1067c89895d01b60061b80074901bb3061ed7d0e0e1072e838838c2842bc1941ce6078e81ea50e9098a81ae12673bc21480ab52b52a5cf41b3f00d073dc3a01bf0061b042660a81418d699e06cc81c24001d2206ec418795f20bf072e03b619201071c01cf507a8819e40ec14462706fba1b2d4e810d8632805688193206cb818c1c20001ce0078d044fa2a700206ff81841881936063b81cff001aa7234073f80073ec1bac2b400c8651041ba9061c57a81cee311fc1ba7065a418ef86cba5a0772e84241002d81d02898072e41e2d073ac1cf7079e01e7a0bc06077c06fd01bf2074ac18819e4067881d6763607678e066e880ba2f809b70192e064a818e80c6b81cf9227064c018bc062e8d57a317f41cad4f347c2a0001ca40b5072e1f0bb77b06fc418419e163506fcc1d2a0678c1d660750730a15dd1c2e4d077f41e2c073a81cf6079dc1bf777f06a841b2506e8c1cf81b922e1489818bb0e5b2d4e813e3062e0f578072ad7ed1e93c49f806e7066dc1df2072d81e2a073a01cf4079d41b7506f85bf57e97ad3c060fc842804087ca54a047e1ca01b2400c0701f773b06c8c0073e43dcafb5b041f818292e00a7072900072bc1ce106ae01aac4721f40728c7f763b25281062c6532d4e810130af76f06f955066d58a41cac078801cbe079ac8d87e86062bc2b4280a0c1ec1c7fb254241 0x43c8182600ed96504a278066b55e419690618c1931a8d642a04af91ac9e085d0c281829631a042a084201001e7012a0e8068d01d2d0f6781ba0060a8036e60810e9075a84bc2ac906f946201bab062cc1d28074f81eeb068c59c001d084814ba5ec00edb630436ff323464320064ac3a765b94ec1001e68079ac4ac49438c3c429d9fecb509041d39004321104acc02d940c107b919a57981cea26c071801d63ecbfe5b041bbd060a4c86d42c1a9cb32a041d2206dd5ffc1cbb00b950306086542c1068959ec1b7f0629c03b2d54106dd83fb6a2010da821806a32cca812f92b40689cc0da9218041960921b50b04025084810dc87180402e509417e4001e36070c402e544c1079a40190844153b52e064b5fa4394aec989f9418692f1632b50b061ea58a81063cea5b14ec1001d2e06ef418a5073b01cf0074881eaf07ac43b419f50f3601de4071f4832f2e61850e007d2e96697ed061cc1abb06e067c41b6106ebc1bfb074c0f9b6a3ad6c176673463306f990aa14681dae964a04acc1cbd4f4001c277af071e41cec073f81eab0e40e56302e906fdca901873013071e03a02982d01a81d2906ee019f00ee6362f30fb081db52019fe0039c1ce6074a01bb7061fd2a7d864a04afcbc430f907aa81dbd3281c2902c81a01ce9073ec1ea8067b83b01d311003b7204163f663233061ac9a00))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x10fed74804d94d99d3614e8136774da83a0419646b6a83cb2b04372a1601001eab074d05941a6d12316b07c9c1da6075e81d68070d44c439c1e41be706eec189fdc18ef061941901c316e326925acc5e17d4809ab18a41969621063c41ca7068b4007a9c1eaa074cc4c01e01be6063b81d67164069b01bba06191b881da57f6070c09a01c3421ac85dc706598196a5f416a076ec3c01a701220e65002d944c1076989f41c81eba5a00749ccb56b590a946c1060e82fc5982068a968cae01d390e00019670728c32e992015fc46f065902eee98c8241074d90940073f8abc98caa81a2606399dd8007a801d27129075f858c4f43ec2fc1c5d06fe41865069941d6006ecc183d6bb341b01bbf0639c1881bb7681eb4075c81c7b76d515e8b06313124be01a6b0700da97280442ad060d0182c2a5066e819762b62ec0da942804a9444314be708650c2817018c0079f04fc1c7712506d06eec18e3074f04e43dc2ec940707ac01a15d84b452f45b3068f5e06ecc1b1f0699c1a6106ebc18396b7581d6e075e8193f064ec193da94c53b040190854106546087da94a041d2d062b04e82b003350da8728041828064d95f80074881cfd074c01d741391330f10ff0b50674c1bef2a2060841a3d074d81ba9060ccb0f37a706fc403550d41073b81bb4062f3fb2d4641381d30068e6a1f552c132c3290e8 0x17d6816689bd0006cc5c44d41852fc197b1b9101d670656af077b01dbe5704eb4ec274d86e52b042bc2a18860147201f91979f891d51952f01978077ac02d8c84106ce4021d098107db05e41f296bf546b81ab66fc077ac5b04c0c16e441db9072da1f254a81295e41b7f00eb6250761facac133e590a4d873a0419aa417320a04b10197f963cb2b07fad486413fb13601ee86986b0c62a060cb65bacac106aac1c2147327d2600a246601ee01eea076fc1de1492c0196c00dc9800458c68c1aab1a900b52130402d884c1065cc9881977073acdf41f8284c0a04ba1c1a35d96e52b042a10420123a001ee417e00b6523041af706bd41af133020dd803729081062e293658e815e75a556906fddfd559de8419bb064f41de00709c1a23001d6b17a06a89ba01db5076dc81a007c9568c1c2206ec01a20066f01f20ecafb9b041de0070955955ac1ca107690fe41d2d074a4500ed8650763b29a81565378062cc19290feda4805498ca5ea10ac00c3fb61201178062c9de1588dd558c19266b95247a6001d643c5cc1a7b13117906abc1929064b41ca707295bc55f01c770718c1bfb06ea419f9067a419b5065b41db8076bbb3ee6281076e41bfe0f753e6a400db325041c79072ce1d36cec1075ec5d3b6194a41008652504fb8d8c03721981008632104d8dde9d8b617acac1073d419b1364) (cond (Nat.blt j 28) 0x1067a01ab02b91098429418ac001d39062fd7ac1c67ba521090613658e8106ab61f294a810a123d7b0001de4073ed7f0ff8182d6a34ff0679ddcd19d1c000778c1e2d078c41cfa5fb061a07e01eef760062e16898d0a890b0dc019e8067a9ff8dd91981b7c00d87420419331e30a87e1001824076ec1b86c0187c1f01ae061e803b6d4c107c981e2c17107d07da9c813ec1af71f507e9819bb341d3106dcc182973d0761018217e757f0f5631a95cb2b04db01c7a7fa3720d87408041a71423001fa307a1ec06bd07c9289284800feda4041d83fa9d20106fa4d953a06936d4e8106e5f2d95eb2b07fb254a415b27b80689819a8078ac1c72069b803e137806dac1d3f001f2707ca81e211e41a21660724f05c1fa20a006bb07a81c6067e065b87077bc1f7b068066c01b3c06ce3fb2e8a4177562f5a15a9074940371d10100dc842041b6500dca40041b5fe8d901adcbbb6a54a4162156f7f1351d01d6f3bb06d94007c906f81c3a06c4ea066981df9401b6807ecc5f0581107df019e407dc81d2e1e46019b027f066d01d280bb061c02f51fd99d9ac1aa6074813b53f0b67900dca80058b838cabc9b41aeba96b52b0436a5d2010da9418049d51f528c21d042010648c010c4001419320a05482a4ed4ac10da93180407e8073f81df1485d0188707dc86d01abc7e617f4694793b0441a68 (cond (Nat.blt j 29) 0x41c3e0ed6428040078bc1e2806eb81c78073d81bea071882dc1e7f7aa07a9418666419f4067e199c1d62068881d6607a8c7079a4ae45fc806a881de624a001871078b81ea60a08c1ca906afc1ab17a953854d07ab01ce9071ec1c77061fedb209042d41d7e964db2b04186300fba9505e901d780e21d5067c019f4663074f819fe865cb0b041d61079fa1b72568142f0798c03b61901069f41dbf921cb0b0597724a81001ca07a0edfb98a041ca50779c1de32af0bd229972c2c1201dbe2400619490689c1c7d77d52c00dc982041ab2079e41d64060c81ee706db01ca27352d8914f01de40778003f66101ed8fb6b05fd81868060a81c7407d8ffb2c82410b500eda84052802dbb6bee6c1078d90b0036a5981075f80077cc1c75775460066f5184d071c4182b77d100078fc1df207ab81ce043f2f80052101041d23073dc4078f01e3a066f43b61d201532060a01e75061f182fe84db53a05ab02c81ab7240077b81df36f443b07c841f3b069c0018c84c15786e7074a41da5069dc1e72061e41c615418ad075941c730ca962805dc060be0af57484db63a055d01dfca7cb53a06a36d52810da732804491ec80071a5da41c374f6069b400779c187207ccdeb81eb70fedb78045f48841ff2078e81e363ed281d39074dc18731a72418ab77b5271403b2e84117f6003ae95c1069b5486e82c1 0x41d796a107ad81a33067ac19ef2684ae075c41d21fcb3219041be2062901de607c9fb7f2ea8107784192a772d681234001eb2072c41ca5066941db906dac7c8fb41aa91000a0c41e7339bc81f2811dd019a487fb54a041db777c06da4dec7c03b21ca0106a9802c1e3507ab81ebc06cbc1d69081ab106abc1c35075d41dbf061f4196742543c077780079bc1ebb075a01af806398a078d1fb01efd075c19e003150d4187dc54a043b61ca0106a8515003b6e50157fb6e8241076ec189f941db906584ffd0d81c58061dea3655281070b01e7506a9213714e814200ed84280400a0901e6807ac81d677e3264075a4607e80407a881ea46e5079e81c81879070a41baf06cf41b3306a94506a8419b9076e5e7e1076d4193d72c0628c7901d3907694a062f4b561f714e813556f23c1ae0062a1173d62672a002822079901e6606cec1b31076ddc7bf076cc193b0709d80065321041e7f07abc1d647e0261952cb1b041a2b1b407be5e901d650ed8538041f7b66a072b01ae4079fc01d8c90106ea403619441865cb1b04f066c46f0fcc1d35074c41d7d065ed7fb5b0418b46ed96dc53a061b714e81962cb1b043b6592010a8632807b67ed6c1a86db5b04036a54c10eda848043b6a1e0127b1f272b0799c1aae74dc53a043b5d0a01014e81869067adc0748c1d6f068ffb5bed6c106299e9c1978)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x41f2953600282406e8ddec1a6b5ba07cf01bab060b4182906e9c1b7d0e5072a41c6106ef41be90788c1efa060fc1d6f0c182f4fb101b7306cb41ae107c801f280dc873805c881b781346705fd063c80077f5dbc182906fc400a0841ca607c841db406ee8183c078a01a68778060b13e040c1a747705ea6313b60bf76573a063c19ba129cca817a47a10779ddf419bf00287e07bc418237a007799df019be001b256f86664a57eb6a526807ad9eb4007aa41eab07bd41daa069c9ac819c1ee507b9c18262a7296cc18e200dc962041a630b44be076841d7b0779c1a6f063fc287b060801cb74a03350c1c6b06fc41b7506b9c19c1dfb067c41e42801ec1ff40608c1df7082bc1d01d899c00af2fe46c1419f818007a981fec07bc81da76af07b901deb07dc019a307d901da52a7077d460adedafb6b07b6bed6c13cbed1a419ef3b2a7ed6c1067d01dbb7f29a81001dec06f34980007ba01eec07685ff49f81ff206ec43718ca01069a07c41f34682141a3a067c8826f075e01d28079907001e7e07ba81d7f069941ebc072ecb77f0a1f419af43f0778c1ce906dd58c72c2c11fb3f606bd83b21c601002839079ed66fa07cc0277c066b0a07781e941b723a41f92c1ab00018f107b981d7b541a610a1b41a631ec07ae01d73076e5fc8886dcb5a041c3c581ab606ab8d380079e01ee0079e81ee4 0x43881b2906dbc1ae1067959c41f2a672081f6607cc95cc1bb73af3e06af63c064c4006da81d2a7e26bc3f60ff6a977a06da019307e56ae062001eee07d901f305717ee060dc0064c01eed081c225ea06fb03a818705a3071e01ef307c9dfb41836074a15c01f63001f646da0619d4cc19230630c1e391a3081d27077ec1f6207cc1007d80707c981b3b0f60e9061b41ca15a707abc1eab3771a50f04fc0f107a9c3c8008282f1c5001f3064ae18061957c81a7d00ba307041d3406188032e80c10be078e40595061897bc1ce6063f81dfa074b1298b07c8420f10e40e9071f01e6c01550186152d06abc1c31078a438c284007fd544c1860063e94b17b41f3d06ab0b84b9823c1aaa0a2d81f3507ca41dac07889b060ecbac1cf22f3001f3c4d2060fcb80b941aab5ec078c41c3d07dc94ac02a1910136ea8ec96a0440648ce9c2b83faa1e0106a983981a81f31336075c01da856d2285f63aa5a81001ebd6e6078b0e34183a063d94993b8206a909f01f2f6c1da6215003a15d0707b91a72f001ef5064801ebd30b060e018f407ccc1ef907c842c01ba4335063c979579c182600b53150402d4844153e077c81feb6f306a817d83944f41860060f003eea5c1070c55d418330648c4a84cb2b05df3b7f2a28150000a8740059d43b69d201063dbb6bee2c1578001eb37fc07ef41c62073b81eed) (cond (Nat.blt j 33) 0x45073981d6e06fe84e01b3e06d898cb2c6c1067e5fdc1f7600c64350474ed061e501280ef76fa8dc64a042e81f2c0b9001efa58a065e818a40a0ac1dc307dc41dea0ed8638041de756607cc81f640a3c41e6d07ac41e636a4068bc1876074c419f50a6113a81ee31250ec064ac0202829501978062881d4212906b881c6a0f10798801c28284c1977062841d02862062cc1973079ac192f072fc1d67071f41bf30f006cdc1b7d06bbc19f367f07ce036a58e011220690c1b7806ce9fc03a82de9f714e810ea7a706dd4193d7f26bb06f001f7107cf41be2521cb0b04ee61f714a816b8665064e8007994d07fd01be706fa44076bc1d73073bc1ca70708c1981f32078ec1bed067b49d1ef0206af59e58cd9e8a07db81f3a57b06efcedcfa1add990193900193a07bc01e64070881e3a06fb019ec301949cdeec1cee07da41dfc071a81d7207fa41c2c5f407fcc1be60a3a01f6707cec1f29fb6320905fa53811b8186c525067e5d881f204ef6eb00193807bcc1e62281c2a5f207fc41be40a18430a3981f6507ce41f2707799fd01aae068901e380f2072d81d3e06fa84a01ac1b2e067a9fa01f674bf061ae5472c2c15237604224ed07bf9ba40201c2807dfc283f101ab8070f81ba806b981e360edb988043980372c8c1001e3d141fec06efc1be162b103e81981921072c41d39071bc1be5 (cond (Nat.blt j 34) 0x41fb12c1fb307e941bf0208946e04076a81da807aa01a2aec7fa5b05cd5cf43b1d0a010a4d01be0060f407dc06075e07e881eb307fa8282a060c01c6b0a0a0cd41eb132107b841b21060b03658ca0146e07ce81a2c06ef99effa948241060e81ee1725070adab4192b0d9721804061b0a3f9951a076bc407eb01be907ce41f7e7bf07f8850a3bca06084ad8293d07ed01ead2fd071f418f167d07af430768d2ac1afd060a0182963ba51a051a81f365b206ef8192c060ddc880068841a234675b1015619452073801b3a07de41dac06f881d2407efffb2e96410a0b81ea92f97fd071e418ed67907ae41b3d141fb407e801c251760c7e82077c5fd9eb9fe81f743b663829a9c0067f81a2042d3b5015496301ea907f802820060981c6107ff8cac1ea72f700db842045d9eac1a22077b804134540a39c32a552017f82ad0a4d01fab07a90bd01c74063a19d01eb406ed0018c8541060ac1b7d632ba1b04ddc1ae042c5a8101bb0060b42924637081abe1f31a6009067e763ae5e81078c1b8002c1f296ee74ba63a041924fea6319040183070d00141c6900507ab80181c6500607e9c01842f90051e80041f500333800233d01c0c1c7006fd01a7c08007707fb01e77079a41bf100196807bf9a070e98882873070d02871079c8e0a0bc197a065f818a807b1c28f607dd41f6907cdc1dec56b 0x4013a3f8004dc4d13f001326b8004d9ffc01362f4004bc19b9004d0be4012d0679c012c664004ac19eb004ab6bae5e81004a0484012d363004ac1a7e004a81aa5004a90c80124dc9fb5b040127ec7fb5b04012306e9c012206ed0012174ca63a0400ff7f5003f9d3294e81003f018f5003ec1926003e818e4003d21ced4ac1003ca1ced42c1003dffb299641003d41d2f003caea5d0e41003c41d66003c7fb2d4a41003b81d7d003b5fd800e9edb63290400eb2f1003a41de2003a1bd800e72780039cbe800e50798000e5fecb3090400e3079cc00e1079d000bd079d400e01ea002fffb148241002f1cac00bb7b1002f0bdc00bb3b0002e97a000b9279002e09e8006881ae800b62a2002c43b21d201002bdbd000ae67c002b418a1002b0ff400ab0c874280400a9060f400a86690029dc8c00a61f300295e9800a42250029803fb2cc1001fc03f72cc100288d90007b00eba95040067a48cc00762ac001e4ab4007b76f001dc78c0077637001d86fc00756bb001d198c00730e80028ee0619400726a80028ef22d001bdbbc007dc801d908810029327f3001f75062f8007dd00294c941001f727aa0028e623e001f6a629001fa7060b400a380a8000a3889ec007ec802d4c141001fb033801f06306206007ad0c9018280729018f86a40a28c1fe90a3d912bd0a590c073a81db606d901bec))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x10769c29640e2075d41ffd7b40829e80ba065b56ace065e0286f073edbc4197607e001e340a9a4e064bc6073f028f307fb03e41dbc068c03a41fee0a49429650eb0769829630e1069a0365cca010c29819a40d97428042dc1cf806c981b3a065d4829bc03881a6a001fe90a7dc285ec002a58dc1078c02a6528192bba96219043d01db7068ac39029b607fa429200a5803981da10a4f82f032a5ca010668070659aea58c6410b207ad428ee06c841b3506dba93109041ce1f294e81132742931b05ba0196d0698a13658a810b9004c41ca806cc018270b377a7a9001ef307efc29ed07707f8428f80a4e02f81d790a4d82d0196707ec400c840c1581c2a064f81d38068e98b0365cc6017eb065d838819777a800193012907f881e240a2ac1ef007ef03a41dac068802e41fec0a39c28b30a2b41d380c29b707d0a306fc81bf80649cb81da41d320b476b3def93a763aa5e8100192e12707f801eee0a3941d360a2ac28b10788828a907ee839c1daa067f82dc1ab60a7a01c81fbc0a3cc29330b9075d029310af0c1b2a0a176287ca63a05d8c19242bd074bc2c4c068e5398007ef828a9061c01eec0a38c1d340a2bc1e200a29c1ab41caa01af40b007f068e0b853943658860187ca62a06e9884241003d81eac2a30a2fc016213e27c00584a80013c2a3004fca9401372af004f4abc013b3b6 (cond (Nat.blt j 37) 0x107bb83c03dc1d240c3ecdb693658a81070ec19683e27f0077b57843f000aa901efc1840a4a4e07c06bd829370c1af8061d82a3a4fd3f9077d1780cb13ddfbc2d1ca01c340a384da93a043e400fe065801f41c6a001c6d076d44bc3d0b0790a5902aaf1640e407a9c1eaf079f599d6ec193f06af43cc1a77eda951904b942c4b8c1835001db312d0f2241dc296213d074b41ee507ef41ea507ab420a48028fe571367061c43d01af30fb0c1e80075c81937075a81ce807ed000e007eec1e7d07ab419360a1cc28fc6723650f2003d43dc4c4296207657500ca843044c81830083981c630668c1d290be070004fc1eb80a9d4193b07407ac81ef40a7cc1b38069b01be9f214e810a1b41d250749caf819b7064ec1a6fa4d862a043b400a4a81ff5122082a32077f41c6306a0b206bcc3c03c83d81c01a39069a44cc286b078fc28e40650a4801eef07b95b91cd8007fd8292d0a5b43cc1dae0a5ac3a41ff41210a4a42a36065a05c42a22077901a02b01a380aa903c429e316107fe81af006e801e3c0a9c428e3061641d245819373880dc0a06fa081b6406cd81b3a0618c3b01d2250197f001d23068dc3c2e98c864169be01f848028f907fd01d7a0a0882fc395efe98ad46c1101cff065f1e9aa5ed8ec1583a213298a812f3001977060f41fc1a3400f0a3d01fed0a7ec2941fef0a49829660ec 0x10619004c1de03c4d46a44a42822075c82e81ab80a0c81c2e0a0d01cb006e0a69c29ed0bc0a5dc1aba3292c4a86ac6a909c19ea076f8c86542c142774cb32a04369c860172da7cb32a04187574a632a04186674a921a0698ed42c1da9e53b048658c2816a1066e400b20a5f429e3072918fc1be20e6a6cb52a04bf1c94186e74a962a05d2988681074d4006006ca05076c81ff407591fa028260728800c841410ab07cb459c1b6d97cb53a0420a7ec1b7006dc9fbdfc84bd18dff57b8bbdce01ab2002adcbc39018682f62f806aa44941bb3065c419ef071ec4b82b4007ca85b9c0aa5c1de616012550b0fe0fd0a8ac1ba00c19bb074f81ef209cb819ee0e3065c0186706ec8192a1242f706aa006c4e81f7306ee41eff0fc06db42d1fb01cfd07f9c1da15b90c0684e4907dc81bb80a8541de413e1230fb06df81efe0fc485d41eee0aaac197107ca02ab02019ec06db02cc616412806b882076801fe62a8073f05074f0197200292c0a73208041ef4a7d963a04197b121129069ac052520187e12106c801a6a128003da1f658e8106db81af407bc04802927068075e8a881fe001cb4196706bdc1afd06ea4187b0fb064b59a4048280d285b41ee60aa8c196907c808074d019b1065a82aa8082a2113a06d80b997883f9cb01aa6002aa507bfc91c292c076ec4d43e9107f0a4e84e003b2d5c1)) (cond (Nat.blt j 39) 0x5e00216816906ffc5c01beb0a71a607efc1c250a5b029720a6983d45e5206dc418ef5ef07fdc3a43b0296a00296b0a5b429710a60a6fc2a250f41b4073a01ce66a148b070929b2d4e810648c19a96e13e2170105dd006dbc1825063b61298c281065f97b1ae8df81d32639520a045a400a20f00a5a4e1c19a63bf16d0f3084fc1fac6ed0a2d000a10ef0a5a0d1819a53be16c0829720738c1ab512f060c81e2f1ad062b03c829a0077ac1df1061d81d2b1459c3004d039800f00a9b81bb306bac39550a5c29f214a8107fa000a5a0297c16e0e406ebc388ea429600a0f400a58c297b07c0ea0a695e844e04b86e44901de6077b0316416700dca8204ee01b650619818700789438800a5e429a31361b7077a84b02078a03ac186f0749000a6884ac1e429b206d8429781351b6077a42a5c8601009732104de81de10a4f01d2577c0a5883945a40372a18106d802f418be577061b96f8186a078f03ac1a858800a4f81d429ae060f0293a0a5d01b3d0a5f819b4066d41cb317a0e513e166625071fdde90c84c449c3adfb44ac3fd0f86941d237ee0073200042ec29650a4dc361c8201061a04dc186406006c8c19b73ac13b078e4dc4dca1f6a4e817eda93c52b045b4dcc00a5e550a0d82834077882f01c300a0905d81d740c4e01b20066901cae0e016162012c1ad429077821f2cca81 (cond (Nat.blt j 40) 0x401c7c801c1e7b0060a8dc01c5d801c6c401c1b7900606df001428ad0040a2f000c28e90020a7c400a7982f41ba512b401b86c46d07b8e06e9c18c694d063e030aab05d85b84d44d05f829b80719c1f7d07dec58c690293312f13006480513c13b13f071ac5dc19351790dca7280429b92018bd06e807077002ec4a4e06c1b206e9418468c6bc1fa91ba06c9c3162085f01ff36f1070e41b7f00d06b06c9018fd1381390ba1281b106e901806881b260da7428047a89063d01ba1287a06b82a7c1b40ada06b429f00a7c829e2123062804fc4ec4f81f770a4bd1d85d45c432e9ca01178932b50b052803068901b7b0769c1c829b472a931a0418b70080661e61418f00b51231ac06dfdb17d1b00a7b92801e7b0618d0cc36a4ca016b6a93b51b050a4c4281002c43fc40621a806ded717906de42a5d0a011bf1a90a7a429b90a1d83f01cf2061dc1afa063cc4c85b07b47b018b2421950b053e90b41e750029ad0a5e429750a5cc90abbc5c05bc58c1c2617706fc861793ec07ff820f30fe06bd81eec0a2f80145e02974205b82b43ecfa81ce506fb693718e8116e070905d41bf03ea1761e11ea0a5c429ab0a5f4296f00b520104286b7b707fbd8f254a811243bb06da000a5b840aba84f86f829a80a90f706bd43078dc1abd0fa29bd06d4296c0a3d418b40a1a5ed41fb3122077e69f254a81 0x10050c207106e2ed004781ff400406029925486810034069800ca64fdc00de06ecc00d91ed004401d230040697e5d2c82c100331d88008e423002381a0cdc00875419fd00248196a00206fac0087c8050235c7c1b330a01780a7881fe32bb0020615a300c65208f348d41feb078ec29fc1e00a2f429e01637b61ef0759c1be706594010f06e880148071e401491b80064c5980141be00050c282f0042360041f20040a3a80153401a7c00506dd0015557900622a0070a5f801c6f00202a3200a1b600a1e30091e40081f2))))))

theorem ok : empty (outer blk 41 700 42 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 41 700 42 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v854 : CC8.value h 854 = h 3 5 6 := CC8.value_turn h 3 5 6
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
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v854]
      cases h 3 5 6 <;> decide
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
