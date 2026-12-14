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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,true)],[(564,true)],[(1724,false),(1400,false)],[(1724,true)],[(1385,false),(873,false)],[(1385,false)],[(854,false)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100b00edca50402403b728c10000001fc100dcb940401003b721c100000017c100edc830407003b2e00101a00cba8504018032a610100400ba982040000003f0402ea600101500cb8700400a700b98750400a500a987104012200ecb6404012000ecb600400fe00dcb640400fc00cba670400a700ba9670400c3e0032e19410090a300b9861040503d0032dd94100600c8765040100321d84100000003c106e009876504014900b98510400e800a87530400e606800987550401803ad9541002c01c002e595410021800ad06d00b96530400b200c76540400b000b76520400ae00a76540400960025c00819c00a90a20097650040500261d14101e00b964504007c009654704007a009654504007f007654604007d007654404007b007654204038032e4c4100c00b9831040000001f040261cdc100a00fb6350402003ad8d4101300c963104044500b963504008d00e000006f0402e58cc100b00a96310402c025d4dc1001b4021d4cc101400c65330404802d94c410105402594d4100e4c02594cc100c00865330402802194c4100800765310401801950d81004006543404000000df0401950c41004009652704000000cf040259494100600765260401001d949010000000bc10076522040200250c80100600843200401001d0c90100000023c1005432404000000af04000027c1 0x488ae594c64100882e590c641004f7b72c8641009b87c261d48641008e87eae5948641007e2e59086410069ee55086410068661508641007f87cae58c8641004bffb72c2410078ae61d0241008b07b2e5950241004a7b72cc2410088c8a07a2e594c2410079ae590c2410048fb72c82410088878ae594824100782e5908241005bee5508241005a661508241007986eae58c8241003dffb704241003d7b72c4241006d2e59042410058ee5504241004f661504241005aee60c4241006e06b2e58c4241006aae5884241004e6e5484241004ce6148424100682e4c84241002f03b2e6201002e8372e6201003a03b6a620100398372a6201003903aea62010038836ea62010038032ea62010079c3fb2da01007943f72da01006dc3b5d9601006d4371d9601006cc369d96010029032e61201006bc35d95201006b431d95201006ac29d95201001f032e60a010069c35d94a010069431d94a010068c29d94a01006841d950a01006a02a10ca010069829d0ca010069021d0ca01006883590ca01006801d90ca01005f83150ca01005f02950ca01005e82150ca01005e01d50ca01005b429d94601005ac1d950601005a41d948601005c01d0c8601005b8190c8601005b0150c8601005841d950201004fc1d94820100598150c8201004ec1d9442010058810c8420100f00fedc50403403fb7041) (cond (Nat.blt j 3) 0x1952b30b0402bd951b30b0402b3854b20b0402b1854b10b0402af852b10b040320932b10b04013b74a530a04013941a530a040137418530a040135218530a040361427650a04033f217650a04012f427530a04012d417530a04012b217530a040129421530b0400e3415320a0400eb425310a04033cfec875904026f2bcb9876490403382bab987549040223fedcb39040221fedca390401ffedcba390401fdfedc7390401fbfedc6390402b8fecb5390402b61f7edcb5390402e4fec95390402e21f3edc95390402e0fea95390402beeda95390402bceca95390402fe2a0b9875390402e5fec65390402e31e7edc65390402e123afeb65390402bf238edb65390402bdeda65390402bbeca65390402b92beed965390402b72bcec965390402b52ba27afb965390402b32b8278eb965390402b12b6276db965390402af2b4ca965390402ad2b2ba965390402abed865390402a9ec865390402a71f2b9865390401a9edcb4390401a7edc943904023ab9874390401eb23898764390401efb9854390402b2234987543904027e23eb96543904017bfedcb290401e122eb9876290402aa22cb98752904022ab9874290402a62289875429040272232b96542904016fedcb32904016dedc932904026726c22cb965329040169fedcb190401fcb987419040266226b965419040163edcb31904023d262 (cond (Nat.blt j 4) 0x1d95eb3b04046cc95eb3b04046aa95eb3b040475d65eb3b040473c65eb3b040471a65eb3b04046f474965eb3b040460a95db3b0404a2875db3b04046965dcb3a04046765dc93a0403b1876cb3b040436a95cb3b040478875cb3b04043fa65cb3b04043d462965cb3b04043b865cb3b04043965ca93a04043743c3fc965ba3b04043543a3fa965b43b04046a875a93b040431865a93b0404663e8875943b04042d378865943b040462875cb2b0403e2987b32b040373876b32b04042a3ea965b32b0403e8964b32b040377954b32b0403b8874962b0403b6874952b0404323b4875942b0403653b2876932b04042e3b0875932b040360865932b0403ac874932b04033c864932b040361854932b0404223a6879432a0404203f0659432a040420758642a0403fe758632a04017f748532a0403f83fa758432a04037a987b31b0403e43a4965b31b0403a2964b31b040331954b31b040327854b31b04037c962b31b0402f8862b31b040329952b31b0402ff852b31b040370932b31b040366987b21b040370964b21b04016d74a531a040360872931b0402f0862931b0402f5852931b04033a874921b0402ea864921b040336879321a04013f728531a04013d428531a0403a3427651a040139427531a04017174c530a04032a987b30b040374334965b30b040332964b30b0402e1954b30b0402bf 0x13ce002f8cf0a89180ca90b8af01d4c860127f0fdc98804ac83f729e010fdca88042e03ea1ca010fa8748045d0dd0cb03e9d0201a7c654a069f2552812b73a13690fdc648041d908201074210804ee3acc8424164c932a043d00477edcfbab0402bd475edcfb9b0402bbedafb9b0402b9ecafb9b0402b9dcfeb9a0402b7dafeb9a0402b5cafeb9a0402b3469dcaeb9b040462daecb9a0402adedfb98a0402abecfb98a0402ab461dceb98a0402a9daeb98a0402a7caeb98a04043bdcec87a0404a187fec6a04056be8fcb6a040569d8fcb6a040433dc8eb6b040431dc7eb6b040477c87eb6b04042ddc8ea6b04053fd8ecb6a04053da8ecb6a04053bd7ecb6a04053946d87ecb6a04046b87eca6a04046987ec96a0403ffdcea96a040465a87db6b0404634b0987db6b040461a87d96b04052ba8dcb6a040529a7dcb6a04052743b87dcb6a04043987dca6a04043787dc96a04043587da96a0404ff433a87cb6b0404fd43147e987cb6b04042fa87c96b04042d87ca96a04042b478987ba6b0403e1dc5eb4b0404f2875db4b040425876cb4b0404ee875cb4b0404ba965cb4b0404eba7cb64a0404b6476965ba4b0404b4474965b94b040466987b54b0404e2875a94b0403adedcfb3b04047ae95fb3b0403a9dcbeb3b0403a7dcaeb3b0403a5dc9eb3b0403a3dc6eb3b0403a1dc5eb3b04046e))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x13a032a336474378065603a1507a16e16c1644e20e06ceb029ce893c12c04f945f13620fdc628042b00325888100c96400473fd1e11e75cc0a1281cc02cc404100b32010468c5fc1b50bd085b0a4542cb1b055324ca81874cb2b0429d0f802b12af87c954a0401d900815803bc3b25f13801d4c88107532080401d8c98157facc824123e1f20762108041d9086012e8006f46eced5194bdd184d9450b50671310ad07412b36d13b4af3793310fdc868054e4390828b30d389f9d319428174c651a045c8a808c0fa8e1ae1001291b73eb3b15e032d4612f343d36106e5203673272ed0c75308041d4c42014a9566009543104dc82f8da1b0fdc748042ec0325d001784a02901ad312232600c6542061f1952810fdc548042a1d02010a87418049c65d2cc6c1166feb310904032e37a00feb9404f36d3392f92bf7d1f4d9d1383f7292010600610f824bf01951b8cf82a1d0a01062269a8fe96a045b85a4c652a04290842012ae0660a87218046c403a41b407521080418c03b43302b647433e20bc029d4c201534a7fdc6a06a3f71a8148017c36c3200feb98804cacac51bcce4321952010a86548050ecba4f4232b53ff00eba95043faea2013214a70690ed00ca966043f721e010ca65480428b236a5a812ed1390612bf00da8650723f69a810ca9548043f6a1e010fc874804690dd2ea1d0a41 (cond (Nat.blt j 7) 0x6a3fb1a811390e307d006f89b018d3c8fd87889804f97a49a0361952012617c1d4fac1f86fc6b4185300a95400436a552010dca5480431341361b400fda84055011810d8999d4ec3f01bc13823c0a70b2693f94a18b19dcef329fadac10dca748043729ca01202e4298288aec9de1f2cca81a9cb32a0402a588010a50dca62804daceec21c8420172a651a04006cca5eb3b044f4cd43e1d0201006ad0cd0a44ac372a1201383b801d4c9010a34f952f5fd6680613b706a009542504ac91d19b831a21a012200eca65041d019400fd8748040361d101d8fec6a04361082010600a60af12084a652a0763f29a81226005fd1848b4ff59800150c0c14ee58eb1f4b42c6803fb2a20120032e8d4122071b4b00e06720074304045d4ecc5fcddc746723f42f0074200043a4361c820147f0e987a932a072a7acec100ff93f064a05663743ae07017a10dc8a821ea5528100ff12a88111f8ec8dc82a81b859bb2cc42410da8718049d804f75e536387cb54a050c0fd9506cc2c1277076410804016d56600ca87004032a5d013a14af00ca767055d52e96f98a43fb26201377287b47bc7cc3699520107e00da9640460dc962806a3725a810a50e1dafec6a051c64eb3b0403ea3e0874cb3b058dc794295b4b14e75b53370bb309ad0b4fd41942bc2c06942c919c01601f01ee5f73e83be4780a5 0x11654ff1c1bc02a1d1011301360ea007641204f8469ccd42a1082014301301e627e0fec84805284c632a049c0043d2294b14a72b70ae53d46122d1a96342b306d2ad0f71230fec648055b83810d83fb6e60142d1f50fed988050c88a07d82a83fb6a20134a0be00a6542042f81ac8428128078081b805790ca7328041b4029d0c41ca4eb3b043729060133b3a908741080400be1771791f7065079005f1090a88037299811f30dc6548041d89b01ec3f85e004772a707e52d4311fd17927d13d53f56966d6b80ba00b321504c80ae8194371906010ea00dc96404037299013af16fa64cb3b04194fe1ca99068175f007c8a818f95899982a908053f04fc3bc4b247846c52636a2fa2b442a0be0a50e587c642a047d43c8c3ab171418947cc188d075743007c09f97955819902a0ff82d18f01c8d0cfb93e8ee92c11d91a9490da0be0ac8ab90a02f028c80e31f40f12ca3aa1703d8907c8184c07473b29d4e41007b91d91b09f18e94d14f9988298ff02bd491aac01d4c4810e70bb0bc0bd0076316041ebb2cc82412f32ad07e00764100401d908010bc0eb0d8741804021d09013a11e91bd1e1601acec529c5853ee506cc2c13ea3fe407a8598549caa50681007909c91b02a01998e0031d90015ee6a207b3f10a406826726d4f70bd0f93fb1e700ca9430450da87480438c4a81f5d32cc681)) (cond (Nat.blt j 9) 0x6e60842410ac0feca7805c8c37208601dcfe96a072a3a5ac1c8e932a07fa4c424114372a1e011fedcafb6b0432a4c6011b710bc05021e9952811232eeea9fb3b0773fa9a81009dc037261011fe1f04b447a1ab22c012a49d5cb0c8dcd85c1ba44b528d6ac1bd1ec98c1c1285a80800c964404032591814b50f526d0d87428042ac01d908810653333ab0c3d8bed69469d2a44b49d42c6a532cec10b3005187627012889b84991f16901a11d08f01a51e81fc19c816d87c964a051bcafc37190a0107632e4fe3a614032cc941ecb321907b2c8424162101398bb04a06b1cf86e06dc026747b2f54e506146d2350624730780600ff4751286432590601418a10f07810c11a95e88811f9c26a447983729920138dac50e9263a8c964a045b0ec82a10860184c952a04dd17a8c892f01acb9869802ef36742b5754792651e15a51f95a75b10ab46b0ac0ad0b374a651a0418c371d0601153fced5906cc2c141a650a072bad92817804b92bf17f0640a874cb32a042ac21d086013f3008e0b993812d83c1198372592015f942156b46f23b1b700a9642040299500107c0f61af4391ef2d5ed2ecae44bc48d4cc4e4a9dc27b84c631a061f18c681083888d42dc1f429d101198c438220350f87faa36592811330a8410804f98022f4634b74ad250d47f4a43b060218e9a8c39d0f43c1e2b32b91290fe (cond (Nat.blt j 10) 0x16b277426e5ee069ec85209040214c8010dc8328057a47c1ef86801b9ee11a403218d010dc84280403b21941c8ea96a07213acec136a3660a843080468c8daa319528127607900bd55cc6b548c6d81fc284c67b7695a71c6a12c57b57bc010840817441e536a36006515f4a03385fa06f0dc84180499323a552810fc3300710148d5bd3fc6c88949ad3bc3725520123433c2600148cbbcdf54855b56845d188d49c1ec69d3f46c01e43721d2010dc87280440e74f32bb0e84f90d24552212674eb56100dc966048c08ec3cc8f0cf802eb3791705ff1a34f91ac0750770fec87805abd8c14a1499490037219010dc8648069f721a810ee3bb42d0feda78049c0036a198117e36b0feca68049c040dca8680498cdbc500a9325059e8500ed4dd6192a4ac1ba9321906ea48424167600af56ccfdd5bd69c5d53ac5f819da887cc4843a1952010086542047c363aa5a8100ec86704372152013425701c620ca9f282fccb089c1856f93060161014d59bc214c8601feb210904600eb3250402b353b16b4e1174755affacc8641328c86eb3b07217acec1322748632a04214c42010b50a74208047f0c1f85b3210eca72c2c8e4e40f22d4521e854c85600ab1aed4d14a8026191c1009642304026109c10096425054e85812d85a525f86fc4a652a4fc1a21ec1750a74108047d8bf4be47c96b7ecc84241 0x59f14f1a996a8be96c8e8029819819c3d4bc803714217f64316bf6f9790fdbcd4d4be59ed6c4dfc2942a08a55fcbf43ba9db2d2c1a75cb4b05ba4369d4a0100a7524058c57dc29e9f725a81215430a04150c42015a60606680a865280529c824a00da0fd9fb48815d88a5bb9ae03d01fc3c81f01ed27b27b60098641044c40261504107f72853c2e00af5a253056a27c67a57e0ca9648061ea592812e40e712171ad8384ac06450d82e0800a7424054853f596614a1728631a07724c4241a86c93b0405b9a86cb3b0430a85f60ad0b00af0670a74218052a418c07e100b93270402cc84c100b921304218c860147c6280b24f400cdc38c7bd5947e03841ac3721c6016a67aa66c1825b00e866046e00cd5ee8f8deb47b558c02e4c8c13f63f04202a222763e4f24ee4fe5baec931090489599d1c51855ac91c8a7c962a04ac82bc2d4af803313bf5637b60bd1e953f1f20bb0640650686756a17a51b666556928fb4fcddb2cca8126427e223414d13b93a88d088802e4c4c143f43d46d0dc8628061ea58a810ca96280429c842015672aba7cb32a049802b429f2a3adac1016c0ca0ed94e86b58f15808fc2d07814d87a42c9b71f7e90054313059ddded3209d47e9ae57cc010c8401181d48e8a8373faea81563598cc8efb25482413a61e087a952a0436a54a0126227e0178d5fd9c401950841)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x589dcbc5a44a03c83cc3720c601ec8fb5b058c4fd51e7b23ecec1fb54219044d8ca8046a5ec073060a99e18c9899db9cf1ce95f9b90bb8d897e8fa03c43b92c996342ab75c06830ce85acfd04f4d984dc1b05062941b429d486016696bd727008652004aa83cbb2188641017a11981bd889ce15e8182667462e20cd9b81563033e5f63e40ea4ae1673f01393621330f376a2ea2a700dc872043b1a95ccdd8d2dd28d2cc2f9aec1e297721281343fb6960166533d00da87604036a19016ef0da6428041846f5ca8043d5e143f7315736f73376b95ef3bd0e672f7632e338a81245d00985210418740dc85380438529546e95776e15e567d73b25cd4447b47d5437219601542d2a53acec1003b1ac002a50d414352b7054210805db2a52810fec658052918e1c809903d84ec2f8043343572756932d6af5e53b3315bdae58d58ccb737341877005420004dba942090405b44307e70609d8a90c9c91598ca9ab1788ec02d91e890b956c6b62b672200b8323041b91842951bd1b5ca4944895014a1cc00c8534043cd6c85eb4b049c403ad0d414ac2a2010b5584c95a9d6f4eac2c51d4bf7b2a50e410ff3b6016b50a50adbf54fcc8da956ecea403721d014680dc7528051942b51c558dab4ab5d72a52810ca932806ea50c241ba9431904b3099eea4c42414a24b62780dc8528043900422420536 (cond (Nat.blt j 13) 0x418b57e85664fc32253e12265ce9889dc01dc1c88a98d8ff88ad8f0190852256e37f126060842931b069f658a81a8cb54a045a01b8edc063e72a54d81cd9f91b91a91db9dc9ef10a81cc1b9fcc02cc84417002cc40c16b032e6b66fe41e0ec8728041d4180737817b5290ec20cfd2cf5fb21a811620fed74804588ec4774da82a0552084281a82cb1b040319edda41a8195fa9addae44062f12b6a172cec113c0da8548044f0eac07a6005421105abd29c198cd498c38803b619416c2f50a18c68146d5f10f3729f594a81744dce98062f1f56213e91f6465673062060991fd294cc48fc356b6af3232e687d954a057b913004b33276a93683242e22393623a31054691c062c6a06703f67c7c97f8f987cd8919a99a18d97d8c98ba8cb8bc9aa0b1cd9cc8d9b08e03aa1d2013603b7a8fed6a0515fa583fb69201a4d962a0693594a815214632f7019e97c0bb19a98c08d995626a62fa2bd42a5e85e6542b31b0402cc41410873e63ea6b047800eb4c2d1dc06226b06765ec2e866662c232324063989c5541ed47a17d0ef07a43b21d2010ec8708043b21c6015c183563f62f42353f4ef0fed87804ce429d0c2013a767deb5421906e610864100fecb507fb2cc2417fd2e946d42fd8ec96a069f6552815b70fea8c954a076a3adac10da842804066763d77b57f3655bd5a32b93237616bb62b 0x16a96fd6f37bb0bc26f41bec2c13f53e53ecdbcee58b4cb8de5dece84b8a1f24ca811ef4b8604a76bb25a811ae01a9818f76ea06399d62c3657b87f80b90b4060e49b02990802f82a4935be0b0ad4fa6e657256453807113f77877218ff06b591ac1275e9db2cec14fb6ed076321804e984c5d804d58b1bf07aaa1b2cac1748621a04061b95ebc1965064c02d02bc906d0670086540041961932cec101ba02c42b018310b60a106255b89ec0186977443e2716a86685261a566a3a03aecb321090418660a924067c4d88835d0860112b0ae0a9060b82cc1f9afc18bb33a26100edcb105bb02859a8b1a108fc0299a90df006e36bd7eb7f515fbc6c1d36a0e810630645e4548321a05ca6a0f2cac1013a5ae418b55fb3340a3060a1d9d4dd4d41845e81813ad7bca9436a0860107da8cb32a06a324ca811b9ec9fb3b0406706b200a7544042881f418220a70723e96b37a1062bc8d59850a48d999c03729c01185d29f595281a75cb3b046c4c953892a00361948168066a6be6ae062a81f41e08c18f10908c5989f76011af0b3301a95f44ba54e901a833a51aa6ec6e85a9f6592813bf17001cf9fb1bb1dd9de9f901ec1d9fec6983dcda92f8d16e385bcef943d6d9072844066771cf5895fad0c48b58e50848b98fd5a53fcc955872f658a810c23a133d2fb7c9c9e3bc014dc1855fcb88ce40664)) (cond (Nat.blt j 15) 0x1842cb1b04a066b4b0c9147015a018fd064f50060a1c90183a67c7e235cf83fc3e9be13982c16c11981838393b8187f1381a55785a6061a8186006088b07f1f34623c36a0ca010086522058e9581ea82bea0f2c6c10ed7528054a0c428175da84a06e50c4241a84cb3b054a10c681014f8193356e7fc060d85ed5f1be818306727b86ee063f85804fc69458418281e8772738865cb4b0458c59059468deac5c05b0053c064c43cc3b847fc6f8060b99c1ed9bb12e82910e8182ca85cb4b041839063ec5f56c4ad17857a4182f56b579060cd6fc36a14a014341e507113c13b13e06090681db858006bd4a70f00eb061c0a8dabd1dca91ad5c8418fd7ed07466337c45006467b0e46ad4611c7901c0372376956956b5ff060ec183107563b625345b4ed55c61f2d4a811bb01fb4186e1e1060b56c52954bd4c44f0ef59f45a8fcc5ac273f2b01f91ba52b2f463f3b301c9002cc84013e90cb3218054a05a42e006b77210ea27d4a16fb2ca782f9a9c18295af06e7e9da7eb6b04036a1c010b81dfa50ac28420610a01ec0019256726fa76056000b9303041827821930b05486cc2c17aa32d4a8101ae55fcec4ca82ec07e00e1061e5e911b8a85ae15f86d59e8ec0ca4401bdc191bc5efd1dc380806290032a19c11018777a246e46c27f6b66760af1b36783ae2bc3bcda8ec6b050d57fecb319040 (cond (Nat.blt j 16) 0x419eb2459458018e52f87244ec2f900eda910539d3e4c904d0990d85cec182753d5a71f0236088fd7c51acfc1aedadc6a8fbd8f405a8864a93b051ec8e4072c5aa0619818a20679c19e9145844f018e1065c1d91af86a54b81824060890bbfb2e92417396fd060b549d2c5cc43c45946857c44c031711a41a51af1b03eb1a66391ec62706d3fd0d86528045b88fc05311a027a47701ca9ca16984f44e018bd2f006e061981966762062901878061d1ae8182042a7365265240ee16212d7fb6cc864126400db43504947e22f162a75db4b04580306788187b0618469c8b46a29db6d2c1066536061b06a86cded9df06a06a47a1fc06c4006185cf418736b57fb061fc18a57b97a10a75208057c96fb613acec17f56751680a5210805f896a5d842a04057c5418ba13312e064060f1ce0186e6b07f672c4fa0e45e406177227d061e838818b3138123061b01893f0183406281ef1489dc0193c06313f066c911d7b96e97a9d7f26721af6c4b5976a12811647bf2c3fb5d6010fed65805ded1573d6ec84a0438418600d7642805cb407767ae4e44266aa7f03f40d7520805fac02c840c123f7e475da94a056cdedf6a7ecec10da865806a1b2c6c186a932a04021884010d86218041f83e8280284056c6a07e66fc4ea0b45b40628c19ab061b81864060987660005421005595ebc2d0875dc84a049 0x1061e5df4032a59014e43bb06b066d8bd08063b019c18ae063d86ac698192b063360064b8e00e87440403fae1013403b610c12b000d8740058884e836a5920152173917b6b56bb6ef84a952a04ef405eb7e5064062fdea418e5060062ac6905fc192406870ce419be7c2f0186d775796adb00ca8620555f03a02a1259c818622104ab748652a049b8ded4fd7b52ed2cd0d4ec8eec35e10e6fcb3109053f93b04013ff63b29a810fe87480403fb610101ef418a517c177063f018143317e937b4744b74b548ae179cf850bda9418ab2e4060ccdbc552d3a6196ece84fb873c07bc3555a217b176063edf4ccc018a2066d42cdb062d9e8018a4062f06f836a4ca014b34b52b63aa40ef179612a4ca815ba42c060c056ec7e66a23a33be0da74280418a72e0a74cb3b054a0df16d9ca98c6813e8240084210804182f6e53a60e8721804369c86013b74f32f36ff74a952a069f254a8137401ec16d895762818387603c18aa774061e018b02c187216f16a063bd31cc9019b3209ab69bacec152336d2263e07bb060a51d97e48e80361d08152a12047e4e8d7eca6a0403b2ccc15aa01ead6c445711418332818a576f061cc1975061f418ab185a859418ea380372a0012fe23a23b3291f6a7acec12633675f57b53f401cd1ea16b803ae8d41060bdcdc606285dac186f065c418790629c014c8401))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x13e662c2752bb6764754f073c7604744a66b200182962f1e80a80648dfb455c18b57b9063c419290a40651bc2f06651e3065a030658548403fb29415a44bf1ec7781b72e70018270a606485fac18ef0649c28818c79831ba2ee6631e1065982a81f8dec18ed7a30fe1189ddbc18ad3223f64f762142b2b20676235ff3ec6254793ff061f528c1c9a95ce509d8c6811ae3ef06e24fc0fa807b1377138062955cdeec6d0f854ec07b00a728197d062c1ed194fc2ff4028c18fe7e8063b018ea1e31be0658c1ecde0dd9e895a8dddea06dddb06e049d67a06a20fb064c81b1be8463e788e5dd8d90ed9cd990acc6c13ec5ad72a951a04f9804f9063edf9418e9067ac36590a0146b06791a81cc86a250acc6c142aa7cb54a06a72d528187a942a04ebcf80f94ec0062107a063d5efc18e3067941a601ba0c90fe2018a7466065d9eadcb5195a8698acc6c12673e24f201e94dac196c12c061e403b298015667ae57600eba6304698ecc03b2e9815c07a1074066fc18b71b43672fd102128061d54bd58df8459c1a005fafecba39045061fd8b5e8ccd889cc9d3ac0062e06c46b0193107506936608694376e0e900187152d7bd140073065a4187c7a0153a0efc1bc19ba2f8063c018fa1af1aa064bc19cd91ce06903cffb2cca416bd6e366d6296b525d84a79b3b20eb6f9a7cb52a05c01fb41c01966 (cond (Nat.blt j 19) 0x5b89aa11060d0197c065d8196a25eb03d4b063c93f17c818fa00dcb33052e07f9ffc70639c18edba3210905ad1ad831d482010ec8658043b88e8dd4cac372a5a0112762586ca32a04066f7f57f3671060fca060b4193d065d4181a8419637a54f54b22645e9228223066a0eefb6cc82410ed5ea00dc8760418fb00dba350418f0062b8196c060d81a2e061b83a48dd3b018704366ac6a86ba320ba94219059bc39cd800371d40153c0f386ca94a05db2a4e811b30d763280407ec060d97678061a07fcec9c1f354ff0e061c0390c9c34e64306b6632d86eb3b047b806641fd695676309f7fb2c86411f032448fe41ac18e97ed1f7065f03802d0ec4cc03069802d42bd6c51b87b29972cac12fb07d33c5401fa1f5065e82f82c8ebc18f95c7b9edc4c92061ec9062e5a8401d480810da7208059c4cb01ad8e419610054201048e996a4ca8152f46833213d3361730874208069f24ca8174a932a04fdc0639060a47c87b4197220bc4bd0fbcf061062fdf8ca66b0656330b64ef2f662f1e11f76f31e21e82f2fec932904363c85ca93a04cb14a40fea932904032a4cc11c03b2a481018c87ac86818b80d991e064a819f80698c2bc798196b67462e2bc2bd3ab0a92e62e3ba9320904193b2e673f6e943600182a0689c7a47901969069bc192a0a50a9067d019247ee063c819861bd1cbc49bc2 0x10715a5001adad033315a86c006a35fa5fdc7a4193b6276ed0c00676b86b262a32e0d872180406bc063065067064d0835c88d9d206ac5ff019b0061e90d41a5bb9bf99728ca811e53a85634717f56b506ab19a53a4193b627ed8fb6b043b61d2010ed87280424b33b155ac1c6da99806390d00188eb121b2edafb6b05ab93840063a5addad5d060dc181e0c35d4c201064b01a7c061c1fa83064c16a818667f006381fb18d18d8193a247f938476fe064995e04064d0af0edc19ae1646606e66f657c3a130f6624e234e01acc18356de69c064adbcc18236bb064bd6a5fbc18bf7eb064e5ab5aa465ff1fd5771c19331726a71419ad0649cc8cc915ece4e12bd6af33e6f910186f75dc94a04aea50f2c2c1001a74066913d4186e7bc065c80069a1ac576af060c5869ffc192b7e76b77eb064d403eea541572064b8ec419266ee5a46a85fa00ed874045b12e818ff6a3235062e4c872c2c1061b0183e06ab43724ca0100c973105fa0a91af1bb0ddc3b61960163786dc32a042a1886014b50c39daad5bc3b6a1e01010399fd2cd8cc1925ca9fb3b0435f41f5a86cb4b054d47d44d06a84cc1861065dc0359770ca813760fd87a621a041974a6dc32a04183d4aa0ed654805dedfca6a040157b837260a010035ec37700322d00353e0020668c07fc6787fa6763e222f22a0f306706ac018b0)) (cond (Nat.blt j 21) 0x10ed652804ccc693b7f25a81536fc9520907f24c42413a90d79dda81b92e058446fe002bc18ff7250629c2c02b190ae4fc066ac1e17a419a54e876f42825bfcf281b625695a50649c757107b1019f90638c19e7068a57bd9c4c38ea1edd50a4c6c13695e572076832e17f06c53213f4b66fc87a652a0407240ad0ab0a96fc00cb435041ae975dcb4a046c1ab0192c5e8241edec94b8d94ca879806ff0628419330a74c2a82a0299be5389da4957f064841a230053200041b3b5620d7210804035d49014f3066881bd780197c3ff6f275dcb3a0532a10649c18ed5a54b2c2c173e37d5bb0648019bc062e019ee0691aa6a6943cb1b05784c881d24c72c2c15267aa32233d6f40018e724288a0a02d0cd98d38418bb737767065cd7b418e906b932cb1b0419a200c943504d86dc93a05db7252812803b61901066f818ba64dc93a04af03b590a01063d000818f9002067e000639c18bd061cdbb41d4186f0780760742c58819ed067ad68c19e7062ac18a906294183d6ff0679419690edb9880578818b8060a018f8062b3fb6cca416e56e1065c5adc9cde7de956bc3b5d5201065a9d7724e81a93cb2b040324c941932cb0b05ba9d76a4e81921cb0b05fc96b13a5f77c4f236f56c6e0001b9b8c1b01a8193b07045fb4f51ca4db88066f4193715af5afcffcbb5bdd3c4ec04964a32b0403ee8d41 (cond (Nat.blt j 22) 0x4da81a400e973a31ab1134a1fd102a487fc0e1772ce8101cf818e00e70e93dce1aa8a2c20a77ee535067902c588819be065a8193014901cf418bf0e70e60e87372471b856b5340678c2c188419bd6270639c5e003b6a1017346240da65280559c073a062f0394196e0e3734187568107dc88cb068f9d531067802b57f9a9828c3b614a017f585dc93a04aa41cd0b54cc0737062e41ac2f8389cc4306dd95ed4b819bd0aa5fb066dc18e773373d066ccdf019297e9a93cb1b040069064dde856d5f0019680bb0bf0680bd06dcc1a3833e5785c18e473e730066c18a8037218813783be064fc19250627e568b3b672306e71de419084201064e019f4063c19772528133a640064a818c2ec1902e5ca93cd477a696c15064c81a34495f070093215045064ed660ec9b6ff07e1c1a23063b419f1064d57c02339114f400b70b9062fa1b7256816237000b572c062b82dc2d8181c99dd965ac064b948c19b207f5f0066b17d99e069c5901d12f859ca72401cb5cac18ad0b50b60b47dc953b9dd555ab064b41a2f3d0522066c41f97bc19ab5f56772c19a731be418bb067fc33351a6063a44539067b453ae064c57b018f10734bd16625c8c00b472a062b019240b50b378c5767244ed774516a8192c068b81b6756e38f521066c01f57b819aa42d5f46760a02419fe063a019ec18193606699be018ba 0x40102641907900104bc18660acc6c100441ab80142ec360842010056c3f61ca01003640361c90100261ebc012a35921012b5860b34cb0b41c6b3f2cc8241b32c10b05abbb7f2ea810678439419fb0f8b32dc1b046d1d995e98f419a20044dafc0101a3c004307d000cb3a2003064d40141978006069a401819645b5005065b56fc0182997c80181aaf0070629801818bf005063f8010193100306ac000dacc00819e60020f40628400f10f20f37625090dc95280418ad098f4bd818f71e2003ac1b6f766063a01e83bc1e03b43c5d812894f419ec0b962a06799ce87481a2636d3b762e0eda748046b989819690095327042e8ca41ba35a86b00ad31eb8ed02fd5c82a18ca0136d06dc1cfc0361944110e9c196e064d1fd01ac206ca01a24622061c800ea063fd1)))))

theorem ok : empty (outer blk 23 700 24 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 23 700 24 CC8.ok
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
