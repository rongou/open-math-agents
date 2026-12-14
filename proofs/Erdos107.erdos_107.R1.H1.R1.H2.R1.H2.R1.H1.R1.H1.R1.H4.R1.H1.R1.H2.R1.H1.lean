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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,true)],[(564,true)],[(1724,false),(1400,false)],[(1724,true)],[(1385,true)],[(873,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x405003b72141001b00372e101001a80372e081001a0032ea141002e0032a6101002d802ea6081002d002ea60010038002a61c4100400edc65040000005f0403b718c1004a403b2d8810049c0372d90100494032e9941003d403ee5941003cc03ae5941003c403ae58c1003bc03ae5841003b4036e5941003ac02ea59c1003a402ea580100900fb8650401c03ae19410050f100cb86504048032618410100bf00b98610403802a618410030e900cb7650403c2e402e5d841001b802a1d8410038802a1d4c10038002a1d4410020750034c0094002ec1b00261d5410020720026000b706800987530400b600cb6540400a900e96500400a700c96540400a500b96500400a300a96500400a1009865604007f00986510400a200d76540400a000c765404007e00a765404007c0097654040000003f0402a6108100d00987450402c0261d0c100000003c1008764504007500875450400690096542040000001f040261cdc1001bc032d8d8100a00a96300402002618cc100600976330401002590dc100000033c100964350407c0210c90101d00743240406c01d0c88101900743200405c0190c88101500643200404c0150c90101100543220403c0150c8010000001bc100b961304000000bf04025945010070043212040000002f0401d9408100000023c1004320404000000af04000027c1 0x11bb0da86380401b90ca86380401340cb95380402730cb65380402660c965380402640a965380402670c7653804012a0cb98280401a10dcb7280401260cb97280401750cb87280401220cb95280402610cb65280402340c965280402320a9652804017f0a865280400f80cb94280401670cb84280401b70a9842804016b0cb74280402310cb642804022907654280400ec0cb932804022b0cb63280401e60c963280401e40a963280401670d863280401650c863280401630a863280401f907653280401fa0a943280401f80d843280401f60c843280401f40a843280401f20c743280401f00a743280401ee09743280401ec08743280401ea09643280401e808643280401e607643280401e407543280401ba0c965180401b80a965180401e10cb63180401b907653180401b7076521804012207632180401b60a432180401b409432180401b208432180401b007432180401b10cb65080401af0cb630804016a0c963080401a507653080400f007632080401a40a432080401a209432080401a0084320804017e074320804017c043210804007300fedc504007100fedc104006f00edcb704006d00edcb504006b00edcb304006900edca704006700edca504006500edca304006300edc9704006100edc93040200372e50100600cba9704010032ea5410000001fc100cba900405803b721c1) (cond (Nat.blt j 3) 0x403a3eb964290402a5edcb32904033db9873290402a1fedcb1904027fedcba1904027dedc9619040377feb9619040375edb9619040277edcb5190402e8ec975190402e6eb975190402e4ba97519040378ba87519040376327b98751904026bedcb419040269edcb319040267edcb219040361eb962190402b2b98521904033db96421904023ffedcb0904023dedcba0904023bedc9609040335feb9609040333edb960904033e2efb987509040233edcb409040231edcb30904022fedcb20904022dedcb109040327fb96109040325eb961090401f00dcb9880402b10fea9880402af0eda9880402ad0fca9880402ab0eca9880402a90dca9880402a70eba9880402a50dba9880402a30cba9880401be0dcb9780402fd0fecb680402fb0fdcb680402f90ecb6580402f70dcb6580402ea0dc96580401b20cb98480402730da98480402710ca984804026f0ba98480401aa0cb97480401f90cb87480402e70dcb6480401a40cb95480401f30cb85480402e10cb65480402b40e965480402b20d965480402b00c965480402ae0a965480401fb0d865480401f90c865480401f70a865480402ab0c765480402a90a7654804016c0cb983804016a0cb97380402a90ecb6380402a70dcb6380402620fc96380402600ec963804023e0dc963804023c0da963804023a0ca96380401bd0dc8638040 0x1013921d6e86c1013891ce1d6586c10109a14e586c1012d1d2594681011ea1258c681011e1d258c681011d95258c681011d20a58c681011c9ca58c681012b509d94681012acc9d9468100fd909d8c681011fe586e82c1010ee1ce582c1011f8ca594281011910de1e58c28101189d258c281011808658c281010c61e584281011e4c9d94281011dc85d9428100dc7fb72ea4100dbffb72a64100db7fb725a4100dafb72a5a4100da7b729da4100fe9087fa61da4100d97fb72d64100d8fb72e964100d87b729d64100ecbfb25d64100ec0cf7b725d64100ebbb6e5d64100eb3b2a5d64100eabeea5d64100ea3aea5d641010f0ccfb721d641010ebb6e1d641010e3b6a1d641010dbaea1d641010d0f97fa61d641010c8f8fb661d641010c0f87ee61d641010b8effae61d64100c8fb729964100c87fb72d24100bffb72e924100bf7b725924100fdffae5924100fd7b6e5924100bdfb721924100bd7b71d524100d9aea5d524100feb6a1d524100fe2ea1d524100fd8e9ee61d524100baffb72ce4100ba7b72e8e4100b9fb7254e4100b97b7214e4100b8fb7194e4100b87b72d0e4100affb7250e4100af7b7150e4100aeffb72ca4100ae7b72e8a4100adfb7258a4100ec7fae58a4100ebfb6e58a4100d90daee61d8a4100ee3ee1d4a4100edbae1d4a4100ed0d96e61d4a4100d8ee61d0a41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x69f2d9681017dd7da1f2d9681017d21f299681017a2a32596810179a9f259681017917ba1f259681014c69f219681014d2a5ed96c1017a2a1ed96c1017995de61ed96c1017921eea56810178a1ee99681016d97821ea59681016fa1d72d2c1016f6a72d9281016eea32d9281016e69f2d9281016da1d6e92c1016d15961d6592c1016a158e1e5952810129fb73ecec10129772bacec10128f72fa8ec10128772398ec1014e661f98ec1011f772794ec10158a93658e810139693618e8101686a72d8e81015fea32d8e81015f65f2d8e81015ee972d8e81015e6572d8e81015de172d8e81015d6932d8e81015ce532d8e81015c6132d8e81015bd532d8e81014aa17258e81014a293258e8101499d3258e81012a693218e81011a4c753a0403e131d4e81013fa1ea58e81013f216a58e81013ea12a58e81013e1d2a58e81013d952a58e81011e5d2a18e81013c94d13961d658ec1013c138e1d258ec1013b91da15258ec1014912fe1e594e810148a12594e8101481d2594e81014a21d72cac10149ea32d8a81012d661eccac101482a6d0ca81014812c61d658ac1012be1d258ac1013c92b61e594a81013c212594a81012a61e590a810129e1e550a81012961e5cca81012c128e1e58ca81012ba1258ca81012b1d258ca81012a95258ca81011ee1e54ca81013991e61e50ca810139a1d72c6c1 0x40621dcae98b0405ffdceba8a0400b35fddcec98a0400b1daec98a0405f9dceb98a0406a35f7dcea98a0406f1eb9fe6b0406efdb9fe6b0406a4d87fe6b0405efedcfb6b0406e9eb9fb6b0406e7eb9fa6b04067c87feb6a0405e7dcaeb6b0405e5dc9eb6b0405e3dc8eb6b0405e1dc7eb6b040631d97eb6b04062fc97eb6b04066ed87eb6b04066cc87eb6b04066aa87eb6b04066866f987eb6b0405b3dc9ea6b0406addb9ea6b040621c97ea6b0405ffb97ea6b0406b5daecb6a0406b3d9ecb6a0406b1a9ecb6a0406afd8ecb6a0406ada8ecb6a0406abd7ecb6a0406a95f197ecb6a040630a87db6b04062e635987db6b0406a3a9dcb6a0406a1a8dcb6a04067f5e298dcb6a04067da7dcb6a04067b62487dcb6a0406795e1a97cb6b040677620a87cb6b0406755fe625987cb6b0405fc87cba6a0405fa621987ba6b040565edcfb5b04066cb87f65b0405b4d97eb5b0405b2c97eb5b04053ddc6eb5b0405aed97ea5b0405acc97ea5b040537dc8e95b040535dcae65b040533dc9e65b040531dc8e65b04052fdc7e65b0405a0b97e65b040634d87e65b040632b87e65b0406305e1987e65b040525dceba5a040523dceb95a04062a87dc95a04062887da95a04062687dc65a04062487db65a040622a87c65b0404e062087cb95a0405fe87ca95a0405fda9cb65a0405fba8cb65a0405f9) (cond (Nat.blt j 7) 0x11ee33c0ca7308043f29d201cafdb8a07b6e9ce410ca8748043f6ea2011f800a969d2d8ec10690fdba780401f660ee88a17d9b5f0edb643904ddd5d4ffc7941b93ed5a4aa4af58ed8a57a488c3f729e012159b6e7996c1e654319041c01d0c42012ede65310904321c8601729531a0401ed3cec47fd7b4a8d3c59d90c5585bfbb6e54e41532961b053b4c2432150a010c8532804b8d50a586c1edb85390419c03f6e1010650fd85480761798ec1005bc5a723f6d6817ce34af3a5508641060061007813e83f6e6201465832960b043a9390e887c16fba9950e412730fdb658046b1bb57503f20ca012af167c8da65a04ec87db698c8241edb63290570a853280571a36032d50a01edb54390552e98e8167647a1f2bf6d6810ca542804982952d8ec1edba969043f6e9601011a83f2a1e012ff1b3003f83f7262014ed00fc98404ec0da86f16a89803f215201353f52bc5e43f721e010fc8748043f21ca0100dc855044c48e49b49e4e9403994d415ea5b8e6532090798c8424127e074210804ddf9950864100fc954043f150a01012fccf46bd5f41d4bf43f25d201eb6543904025950011ae0fc9548055c4dbc025d0cc1234376eb6530907ad94c6410fc9418050654c281749531a0421d04201018b7b73eeac1018afb73ee6c1018a772bb26c10189f72bae6c101897b73ee2c10188f72bae2c1 0x1c8db95a042bfae550e410c9542804db11c85829531a049009e97d89a9881436e0ac00c8722040321c9010075210043f71ca01c7db65a0488fb6d8c64106c3a40c821080401e42a60e8089a90c85a8a903e19c801e33256a56b77f87fa2a50e70ea07232900b65350422c3c0d18000b6545058c98b10d05a10b99a83d0a83ad90c24107543080407757fa1539c5949f4766b0a232101dd02fd4d1ae1f20bf89f9fc5ac19fbb6d95241735243f6d8e010aa626260438eb6320906d8c842410bf6661600e62fc00c865406d950864107b006d54b5ac580b80b93e339af58ecd3ed23b0fdc8480727f6da8100c9842051edb6529051edb650904ca9898be8be14e8325d0a016a166f3bf3713a544210842010c97328043f65d201e5321090765f94ec1006a5485a954d4f8c1c8d7a8303fb262016b03ea0af0b000c87440510c8741805af588801d50081135eb654090559323f6da81edb651907b6d94e413372e952b0fd984804ec003f6e501016c96814c88b07f01c41b82950d8fc0eb84e1ad4bc88f94a18b01c1762452a20ee08c0db819dbb890fd8748053c46f53246e653219059cb994842410a75218047dbb6e9d64128e2c894d00ae08981a04c94b0fa88e18981a94908a9ba17f81acea14887d8321d0201367edb6309053a8c0cba74804ebd0b4ba52a401d4c8010a7532804321cca01))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x1a4c752a0481b91232fb87a953a041e81f003ad0c75328057e0ba85cc781a7e46d880186b0f60e8ea6540904bf5eed6fcbe5b66d72f5ad00651010470c7510805cdcda43f7292011b20fc5642fc0743002673a716b060fcea4ca4187c73b6e90a46692f52e5559c5716e7bf1bb594060a9cbdacc18a40af6d4acc9e9f2592816f41213aa5f82c5d01d41a4aa8a816a06c0018c4041532610b041801d4c42010c95328044a3aa54c641ba8531907ae14c64137506b0feb87807aea586412ed0018795202fc6ea3a05ee061cc3adbf94321610b045a15f4598c9de2752711a50754218044803294ca0154dbd760195ea6e9798ec15ac0cba548059eba96090552a4ca813002340712b213b1a80feb65805eac03aa59c1374061a4384b803fae620163b6336b16b36f372506198bcc182913547f5614ff6b92f13e36bf00a754404031d51013732ab5e10ea06400b6435059e19cba98c824140010c844113a0074212043a4c86582c16532109044d83a4ecc4d0bd6e5798ec1531960b049845c58e43214c6010ca854805486582c1a85b63b0616e98e810c8521804d77185a932a055d2ea798ec100d8a10a586c110039951412f99084241018e08f88d0590032151010be0ca8428059d02fea12d8ec184ba63a04cb83faea2017653f55690ca954806ea7996c100cdbf9950e410ae1201690af0b6 0x112f4fa00b8479499c9acfb41b0042077c7a07b6064ac31d4c2013f13ef441e0221b57f6610af427060cc7dc06f64384be66400af4ff418a21e100eb6510403ad94c100eb955049802a9bc1af8f995e8194bd81bd6b65321906d94842417ae00fdc1c598c18b66b966b3350a51be061161060bc8ac1884cc2981b4da4182762b5872fb2f32f100c7532041ac03214d810ad0c8321805dc0f901b47f85a0da0d8032ea0e010bf2c3841f909e0ea54a810af3803f133f63306b32f12b665062c1d4906542109043210860143363b1b622307d0609c1f84e44ac194d85ffd88c4a8f65a6e373d0bf654e63b044d102261bb45da81d4c8601465849521a0420653bc3ac0e60e700cd4ca44981e4ce5213f33f3374ab0b70ca974807aea58a41eba952904ff1d25886810ca95380431d48601eb621090654ed8ac11c03e2718b8c806a47d81c1fe81c58d818a112c0fe60cd1fc97d83f401d504813401d5088128b0fa32e0706226a272e776202c04946bf995042411f712d503c832104201c7db95a04be42de1254ca814340ae1370b7a95b63b072b6e62810a712e47a32e00ee4c9c1a58b418782f71230f5546210a055f8fb1db98905fc7b0199fc019ce32a7e85ec00c8742043f71d2010c8742805aa4ae4ac4acca63f5ff006532107ad8c86411c4ddcca586c1742961b0448029084201) (cond (Nat.blt j 11) 0x10715230dad42060dc18215394a922107f5791ae00d81fc819a826456e5240761b45600730b7001829061bc0372e94100ecba305595b9428003fae9414a41affea530905fecc85d42c106e1ae00ce51e48f559dacc3cc1938064d5efdf9df9419690a307d06500753220401d4c9010753208042a9eb03ac6a85d419250097431041d57849a49b49bad97a8ec1b65eb3b045ec032590017786ec0f00fdc64804ba7ad8c42415b80601018626b86a44b45b23c77e8ea321090596e8ca81012bc192c7bb2616e97730d2cca0a87428054b0df818c032b46b22f53917d4840752108045f42ed906da4c652a04388032846822c53647acc84241482a1c8601a97b32b04ddc1f1c52501299ea92aaea5d0e411851d38c800c89291ab9ea08994c19f0187252a3b4fea65390599c7ea974390529832a5ca010874218052f90854c2c1087210804043b6a516d427531a045b7a9484241217530a065ee94a810c972180402f5647e548d9bd117a005321305bf1be9be10f90e945e22ac67e00eb65507ad9486414a400ea65707ad4c8641ea53219045493bdcbc1990ddf844163a97b53b065ee94e816614f5012c071402eb47d1ef4f90a40fdca8804ba02a1cca014ad078eb65109069325ce81327510a05ed002e51e97a57a37a15711818b4147e7ad94ca416a042a42c66a4e407d00c9840069321ce81 0x1539c8eb65a07fad8ca414b37695610678d1d4186300feb6504793f98c8641065c94f4aad2bd0b4a7270648c32ac1e62ae37e98c864134cc801cc95ba63a0403a98cc1a6321090723a996812bba65421904067b50473b014d14d819b846a060e14b04c083e018a9c2103159e807391b648bb40954b63b049bb23ae56812b40c04e12a360601ad85ed17ec48052f066c518c18310dca878050da1e94ca81511ef23ae96810dca548049f4037e4be42c7667327a000dc98404bc773ee62812ee00feb970418f1063bdab59ad7acbc4f5bb16a832961b050e88a018283f64be1aa72c3b23b413923f0c85418048fffae54e4152c72813652023f534069ea63109045d818e76eb185ccb851b43729d20174a832a04a8c5b3d8c842417bceb9f63b0404a817014af804b16e9061b46d9929e95dcdc94ffcfbc9e0b94b8c18e706395985784b9c58148d0c5ffd2d4685c8ceac715c1ff1262371a63edfeb853905ee88afa98c86412b716e16b062fd2945b5b8ffaea5a412ba018f48c7d94c864176c1006214bf67d06184182d4ad0f50f63a70e7168f65210905df3ae7d96c100da12a09b0695fb82062f0bb82a1df9db0fb8193726f0fd2ba0b0628060f83902c403671a47ed26b5756e1feb651907fad94a41feb653907fad942410a90717f34bb060b52b52a419b02fbfeb530905bb06d00325d101)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x10ba3667550a986c100021d09017b37e90622883633620e2ba8e63b045066901964063066cbfaa58241ea9f63b048a42ea4ca0101e901988c93921ea4ca811fa22600cf4bd5c0ba954804194193d063007e86e92e87f01a696f04ec062e94c9ea803f72d417bf067a8c908f903cc9829419ec23b065effa550e413a277edcafe9b072b6e568106080c96ea7f9ac1325dcfba5a04006989ba539418b352b0063215046a9de019746f04c633234bf482ff543ba1b05953a8ec100a631304afffa8c4241001a3c6e34bf062b4cb01c87e255298ec17ae00bd837150a01dcfeb5a0773f99681b54e63b0419c0a954219041b1e9c1ac1a02a40538063a91d01a2f2a54a41e6068cdae92d818a453a068c47906907a5de1dd1fe01a39322547b82ac6cd0c01a8c91ce02a0af4ae87e81834653e8187400a8544052bccdcfebaa06ea3996c12019630648f72ffaac14a4602ea54e01fea6109046cc182cea9f65b0650a986c1b8ea94a0407601fa0cba878045f8073806946287a954a0404660fec878051d5da5fa41dc1a83721d2010dc87280549d5c559c19fa062e41867067cd29418731b65294610dc8548043fb29e0138da653219046e81d85fd62f0caeb98a07fad84241072068954cad86c11e30dc84280723ae5281942b61b0652e98e81064adcbea52d4ec10ca9428061ea50a812fc5c0 0x51dc1c8cb01b83c403b2594152eec63219047e5952d8ec13e406ada95318ec16392f8064a95cb3b04ef0198be419c07fb066fc1a2906b0dca638041a3600ca861041ae606aed5ac1dd7b4192d27c065fc1ae4517c58ac1aae56d06a8c01d50981064e0dec81cee0685257e2f200b6323049dde7eea7adac12f300feba405895fb6ea550e4146a78197b2cc824178180184006af4d5ea7f2066d89f0bb58b8b8c8a81840068b41abe06acd58c19315e7060d432a0ca010ea8328043ea0ca01468a8feb6a05e3b322d4fb4f90bd0ab060063f568c32a33ad2773ac37757db85e63b042ec30018bb0e0dcfeb8a07723f9ac1b84e63b043a000655bb065b41ab20087324056f97e01a7b06acc1aa853806498600954350402614c4162000a853406d94c82414ee0ab01f5b50659d4d57adf8419a506ab81aa3533064854ca582c100a953504e2bcfb6543906d950c6413a3652b31b06ea7edac132ba9feb6a072a7adac100feba60403ea55017af0fa5428050b07ecb3109043fb29601a54cb3b040069fc1a745244169818e62357b2065d819e0ba6321905efd3c48c52fc03fb2d412321f00a000eba91054dfb2a586410dca858042001a254b822c1ec5e853a4ec22e069edc893f818ec5644bc25eb03729960100dca84042ed4c03721c2014ef0bb358bfb2a58241534eca6109048c003729501) (cond (Nat.blt j 15) 0x1066e085b22f4060a99e96f0197c5f806cb15f0df403b2a441068c44f418b706ccd78c19b1667067a45804fd8844b80214c8813fa57c0a10e50619038caf98d8f804e0684efc4bc4c00067d418a3064ac1b3c06cc578419af665062cc698356553bdcfe98a04ca05065f05b829c28c193e3e62f82bd42e06180c9004ff1a306ce81b2f5bf066b50a90b10b4cb804fe63e066c8018c84415ab2ed0608d5ec18b1063fc196706ce01b2d5bd066ac6069d418a92a91381a10a253f32d3a200fe96507727f9ac13a90f306957f74a962a0469404f93380feb63804ba0b7f60dc9848043725d20163e5ee067a02a5cca0122a001b2f06c916d0a881a76069a0b883fae5e012e3068d85120061853bc4274b97421904cf43ea5d201062b4298006aa13c09f81a7206990b801a3300eba85041a43f373fae6810638929003fae5010fe983806e60c8641dcfeb6a051b0ae01881b2506be96a8197862e06c8c3e1d0a010f87328058a96a819bc07a3330063205058cac42c13a40a854280436150a012a000a86540403619501064d8feb6a04188b24281d33a654cb3b07b258424152d0fd8728043f61c6012a1ea58681062c83f6a1e01dafeb9a0407ff4a147d0fea878057b00a8dc63a052a98cb2c6c17f3012d01aef06b915d02817d819362a506bb5d5fa5760608819e606588032a58c11c9f81e8d7f9 (cond (Nat.blt j 16) 0x13400a9742805580192807c973cb1b065f2d4e8100eb5350466b397c653a04a915e94ea5f718e81283b65d201ed9fb6b040063f0ac003194d410dc6548041aad4e2d65eb3b043fb662010feda48043fb6a201a8d654a0443b42f22e6a4d952a07657acec1019f8994d8ad94c42410a842080509cc4281001b83e43fa5d2015250019a206dcccacc3793775fa066f9a882328060069ec1a7d5347760629859402cdd819a106dc8ca8de17e419bd6a10638418019ed00532110499418f0064883d4192477c4f4060b818b81e86b067e068a019b426b5f00feca8804706062d0617670628c589dac18a906a945902e99520174ba63a07fa994241fea6519041973321650b05bc8e8c073d54e8c5f6e5f98ec100197706da01b3d5ed066ed606a9418fb123063856ac9069b01925119bc18b91683b73e14a10b23a95b92fc56f2e3dcfba8a04cf16fb6ebf9ac1125061f40181878137065d01b6506ce97a819b866e069a4c981922063d83a56a05901a3f5b82fa062f81ae94c1aa2063e01b3f066c051671666286b61356b4243614ca016251250a8d8ea95a04bdc6e83ccbb3faa58641061ec4d8006ced6d0bd969018ba064a0f069f818f40fc065c02ac60019b9256ccbd4182b5a3062e41927381a7d063cc3ec196f2199d9ec20aa140524063c038c196e06cfcbdc7666066997805896881b3b3b3 0x1066a3b254ca41ba6532905d254c281202a1d020156c5e6064d82d05f80727426061e418f5653ba2b058cae82c12b001791c90197e355a90f55c83bda9819a456c1ff065e108c19a076a0d8742804ae16f57842bc5e419315670ca6548043298ca011cf10dfee994c641653ba1b0578418ab018c6e82c1ba631090418ea5be02e994c241653ba0b056ec18e701be16e0196c3f7065c81b2427500eb6330403ad8d414ef4ee2f31753742a132a42f2662a73fe096c819241e37ec06bdc192a063e8e981b261e50a32b657456e065804016d5bd41971183a02fdce435019838169dded0a0af8abc93b25f8cac130a01cd59d41a39067e7b25d0e417380dc972804ad1dc4ad4ad80732672068d8196a067d9fd819327340fae5d0e41735066f4ac9dbcaccad006ee7f4063c819387ddd1084adcaa02a5c8601b97e32b07f8c8424100fe6350772ff8ec10af97cb32a042cc0ca9db6b046ccbf5ef006e5069dc9c1bb4bb4006d856918cad46c1064fd5fc36a5d201574061d8fac018c84c1ca9621905bd09dc3aa5d20156332dda9eb6b043d81af2064e14902a54b0fdc197facc8641009754704372552010a506dd4193b5231b6064fd497ed8c8641db6321904192d067f42d3fb2c42417260e4952cb1b06a5b2c6c11908dce8ac5ccb2c6c112200c743505af019f2a8dc74a052061fd3bd9472c2c1))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x40664067e194ec82c144eac1b393ac1f006cc41b33fb653290594eccac10600718819fb0aa5e70e716b723068857a49f1b067f41baf06ea81ba85bd0649c29c197d00fec6507b594ca410fc07e317ad78fb2bedac1066b18e8aa94cb3b0480bc0a974180459c2fc3e83ee9365ce81603ee5cf2cac1417320a042a104201849621a04eb13540067caa5b2cac1070d819ef07e5bb0bb953cb2b040194c9410679cdec1b2937c1e006c841b250728f6d94ca416f42d8c18803b2a12010f084a953a042cea572cac10da941804956b004310005064c82810f0a93cb2b040254c4810da9318040628067a16c0037260010e46e9067a4928b3a1749521a04393f9884241a4d953a0765798ac1018881c23066f01ad6a02a1b9019e25aa23d06aa019e6362066d819be067901afa47b1715b012d33b254c241ec65309042ec1b6e1370667d690196e1b60ec5fe0da874804bd180a87418076a3adac1394e42ec6a8d9594ec86c106ba9d24c828106bc7fac84241a4dc93a0724facac1017dc19b14701666b9066dc1815fc8c819ab0d2ec6532904b0b15f806d9018a8017d5cd419a9434485b5adc1a7b066bde57b46e5a312052c16406fd81ec19b93352e0ec63209042b82bc4affacc8241c95eb3b07253acec1749532a0437250a010874208050a54c281017b019a6555c91955e83dc1bed0726ae 0x419ac064a802d4c0c1185985a01861635677642b007e819a909373068f139dda81aee072a560da97280449b2a54c2411f90678019a8632b30b0402d8c4c106098182a06190e9cea4ea007e367f10db83b1d941a3f069841ca4067e59f59d5f0e1527444899a478c7da5d2ccac10b000ecb330406a07e0072841a3a0e96261261aa762069818a0aec1a344bf068f08b4180fa1f241bc1b81b7006dd8fa59204ec1bee06f9d7f019660ba062067d1a882dc2fd89019ee0641d51448c4fc5801a418383f5081b419bc06690c0a543e002a54c201849531a041bc28819a1003941a3006b55b104dd7e0506fa82d819f022906db1c06589cf81a3c6242b767e0b30bb620067a8180367807b7c3b195201701c7c243e8a0665b7065fc280073c068d81c7b5b707d6681390fd201b495b5019e5ee52068b48981b690680065323058077068c83857f8689ce81a386202b30724b7068d01c79fec653905124193d0b1066cc197b0649c19eb67907c1340ae4356230ea6548058c6c82c100eca6704182c067819c18116c41dd9884cc3dc36a55201066ba95329056b407b118182b683c2a365d2810f312f019bdebc1b81a290b85f5179731068b419b36692c0361d1010d87418058cd05d4c281fecb2190436104201984b21b04006772a067f01a26185123653cb2b0419a3fecb209059818b03b61d201) (cond (Nat.blt j 20) 0x46c40060b1bb01aa0db6530904706a944d19c47d41b064703b46e71f706aad9cc395eb41aa7068cdaf41a291760c6a06a99ddae423e00fc01ba87d05ec7d45f01ec6b4a001a7dfb653090419f4664653cb0b0468806e60609819d0e8ec43941ce706a804bd9b05b07c01aa666e0e0069e9495ea01aa206406f981be45667c5a47653b10b0654f2c2c116d067c05bcb1a11a323b654c2416b1a8d954a04edc69440a84218044f81865001820069f04a59163069d1e06ef95801ce1069e99985982fc66bc4ff7a22c508ed5ab85fc19ec066a8747e20917a63c17b01afdffc1a7b128605882f9d06efc9f81810ccea8ea41ce0069e59945947a41a7f6670b9069cd3f81865237fb63209047e549c3b059ced48a85a451680075312045d806bc7fc6b8072f41a761256621620bbfec9539059069dd413e181a6f06ee54edc42f3a61e54fa77d16c13820183f1a025aa45e819e70669654f2c6c1478631cb0b07ed8c42410dc6328058cc06b67f6301a6a06ed14d9742a069c03fd8f07813d5de01a6e2b300653130418392059878109d4c2813bb17952700a874404ef1a8449c5c84b019bffb3210904c872c2c100fb63505dd05a25f70ca8116600183077006cd01af4974cb3b0418330ec972804ebc186c3b03b101aac1a3f06ea54ac1a650f46311b5069ad8cc2953a802d94cc176c0699819e4 0x41b7c0ad57517f6be6bc1303711350b73ff4aa5c1aa400dca9005ae45d0b507c9b85bdc365cca01fecb539046179153c481764360d9742804594bf8cbd0d86802950dc1a6c063c950acc2c10a697cb54a040170171731067ec0069c80372e901071b81c3d01cb0186c4334ea00a6535048d55a85c45b8ca018af062c55f81ab51aa2364340d97218045069fa5f2e8e81425ba321090508a5f28ca817ed0019a8fecba09065ee8ca81321ba0b04fd45f1fac0660fba653905c95c8c1a65063ec0720061802851d0fac1aba1696a622a06ad14fdf881abc6fc6d294919bc868c1bfe5a00c6c48ac5f41b5ab87941ac1b9bb86fc1a2c092f81a41a19f01a80060fdbfc1abb15bc45a06881ab306ff55fdf841ab96a52290a06929086fb086c01b07901b5bb46f819e910367b1ba001ab206ae846f006ff15f9be859c6841d0707f6418a806ae1a91f801ba406d904d84bc1c84dd0845b9bb10886f508c19e85bf653cb1b07ed94c6411b767800183b101f1606295ef41ba13e46f72273e706abd4e81b6107517a729530a044ac361c82013fc12c6f33fd12d3fe2c18b90bd076067ec0060e01e53009532205ee41b7d3e06f32233e306acc032a59410f513f06aa92653b30b072994c2410da65480481766b31720da9328045effb2cc241122a93cb1b042d0fcc48c36a50a01429531a050a4c4281)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x41c7a3390652a4063881c3a071b0183c3fe3b500dc982041b2d064f50d1c948d81aa50698c19274b4148a1bd437194e0101ddc1c773363fb060e4188a8418bf06fd4395dd4e070dc1c693b206ff418e106cac1b2f06ccc8b8c0ca6538043063064e90c5be81ae47721f51f9235069808b81924fb65109052c0077424183606fe9f062f818c8ac1c743333f827e062f01bf20e27722c1c660769c9fc1bea06ca01b2c06cc0186c97a653a047c875e6064e41935feb63190402d944c11f4fecb519048bc88c8a3ed4c824100fb65504076d060bc1bf36018b727806194fc49dc18b506fac2eddac4070b41be306ca465072201f0065cc8b0076c06c88182e06fc97062d888c03b659c1681c6b32a3ef275062cc1be90b976900dca80041c2a075f49d41be006c98906ae1d987a4036a594110192d064ad65bc06187d4c842413fadbd4ec11fa1ea065b4898000da65307b6994641fed6519048880762060901be83418ac449b4196e26c062a81c22070d0f98df41c6206bb81af66a4066a92e453c1926091f41a3c063c81ab6068b80ba6510905946e82c17616c073e249a018a606ff81d7106080f88de41be4062a09a41ae8062901bb4060da5f298e811421cc420117f064896be94c84241b532109051b91b4196206ab80ba97319065cee86c106aac1a2301cd818767f806ba81aee06bc01af6 0x419a260197852d6296fa00ca93304372a120184a932a0407b2061d01c3807d063f01c2806d99ad8af0af418fa072901c72358add801aa87be4e74e3101fc99725f94ec1dcbfe5b04d01ebc1b6307a2b9063dc1c6f061c41c35063e4ae8a62873d072841aa54e476b5c1ca726c07789acc1cad070941b6b249e14f45622625068626db6e53b04ae9ea81afc22806c881cfe3bd0ba632807a9bd4ec1001d637ab07607084ad418f3071ac186d070c418f52b619891edd2f01b3f739071f41aa14e00086542041c283b6074f9ab81ca806cd01b660c1afe2ca08196c698a41a7e22423d06be0ad9e98023a1de9419b306bdc07a80732b2063c01c6806ff8186a070b818f22b30d885ee92e9d91ab01cf8066c0edc9d4727806fa8196a01e9c1c8ac418ef0719c1bfd061a41c2d063c4ac826207b94b97b34b806cedcd41c79069f52f0f071fc9901dba06cc41b6d4650d1889117e97f819692b306fa5e8c606bd419af066a41afb1481c07a60712b0063b81c66071e01db9061a01c2c063c0ac4e072981b3006ff01c7006ce81b6c36540d2498dcc9ec1ed9193adbf96c14604644b7fe53219057ecac1e801af20669865f7065981be60ca742805d2e94e81a74b53b0419a900ba977041af4018270641be9001aaa066901978532cb0b041af10caa65f714e8122f7a2380777066bc1ae96b901de84) (cond (Nat.blt j 24) 0x6e5c84241066a0361c8601001941964076fc1ba206da01aa2072c8ed41d3006fe1ce03dc1b724a3062e0ee8bc019018207f60da971804a89625d7fd06de41cf9073955de5ecc86810d732180419631ef00d753404035d8d011bb00d874204361d02011b1566465d2c82c11f745f9924c6dd41ee1aa01fedc06de41b3f069e41ca93ac72f543b81b6906aec1af906cc41d270dc9838041bee7f4070981e316a706b8802dcc8415611e774d873a04361cc2010d87318040361cd010ed8738041cea00753000401d4c40153b1b02b60d7521804360c4201076f60e5486812018a37ed7e13a5ca9fb6b04aebb7f2a281343fb5d2017b6d7ec95a07fb2cca411a5954cb3b046ec5dc0241b2c06aa01a66071d801950d416741b506d954bc1cbd53066e076e1efdbec1d2006abc3721ce01778077fc1aa8377073c81bba1e800a8742043b69d2010fda74805ccf6bfb2281ec9fb6b04009f8018a20ab0c1cec7ba2ea173064a01c3a001cb946f001b78341aac065c1d902a41b7206de83081926076cc1b6406d8019be06890b2f17bc47c47947a066881936072d12e419b6001caf071f53c8006dc01b762f727edac100fb65304b8003f995c177173f4ff4e94e7061ec1c3f0a40648c19e762b06d8c18ff070bc21cc86010873208053bd8ad3a13a547b54eb06296e5f94ec1066f8ba41b2a4744714e9 (cond (Nat.blt j 25) 0x4183f4230a01e73390ad06a5b5066078e819d590c17500d8722040361c9010ed872805ca50c281972b10b065cacc2c10d82108041e83fb5ca01060bc1ec5d4bb81f4bbc8a47cc5dcee0025508015e96af0084212040077e828c1ba60768c4d538418f606bf1c30d06b801cf0066981838060f01be068b0cbfc1dd706090182874d962a04e81dbcdf9ab00061802841ba406af81cee06192e9950e411324be063cc183106e9c87ff00da654041d6a070c81bac00ca96705a066ff298c864154da63a0419ab075f01af5545181bb93652b73ec06e075f81d78060d41bfb7f2ea811f6fcb32090419af7676a428b3f5300060e01e5006ed81d6436254ad01c26066e8dcc1b7c066a04ad2dc1ab6073981c96812e019e2075e418ec06bc92076210806ea58864106bd94b5da81ba43ec3223e7069060a0183006d2bf54dcb3a04ea29772ce813a01e20da9528041ac025484c1a92cb1b0450651ed0669dcfd9f036950a010ed542804e87b7f29681001b8706eac1b7106aac1cbb3be074e41c2176112006ded2b018e13e32f906d7ff065c418270620fed87805d36a4a81d8ec95a05ce0d9d9d40065a41a81b6d065e41ba706a9c1cb7063195c419b30d75328041df53b9074d01bfc73c0fb06dd929c18bc3be2f40687fa7f279f06037b1b60040fa06dd418234a6062edfe4684182106df41bf5670 0x17018a70709c1bed06c9c1d377bd06da41c37201db5071f418a306ffc1c77077881df707085c8bb2d50e413f7060dbb1950e412f70dc6528042857bc289cb41a28a7dcb5a05bb81d670679d380a9c38418370e40e30018a4067903983941dbd06fa01b22074c819e84e15ce062882f81dbf0779c036ea141070c402d95041076b8eb01c20071c01d782fe5ea730079cc187a401a24067c8900edba404a77b06fe40372d5813fc43c181b627ae3ad6ebfeb543904ab4eed2901c36a3ad6c1c54eb3b04f8f6bfb1681002f019bb08406fe41bbf06be41d290b5075c578dca41e6c061cce061e5ebc1db44b627d0b7060b42e82e40066e81e320bb06fe01bbe06be01d280b4075c1789ca01e6b061c8d061e019be0b70eda878042d4186d06cecedde9ced5b900066e018780b906fd81bbc06bd81d26429076901c6c0b83a2075b8bd01c660b25e0726079a418701819fa1f4067a01db1066f12d4b00ca857041875076e81db406aec1db8061c5f9c9e41b397a56e23b4067d4fc8406c7bb6bee6c178036a5501431066001e2c3b306b060e82b069000b418187106fc41bb706bc41d214247a7075fc1c67076b002a1c8814ae0da8728043f69ca010eda7280418210ae7bf0af00186e066b82bc1bec06ec81aec073f0ffde8ad950c2410a716006eec186906cb41d7937707184186706f8d3b01921)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x418ed12484a973a04dbc9910004c44c019a3071ec1f2a07bfc19af075f4197d065b4197b52a7790618c18613e476b00ea965041e626a453a066811cc1e3e064c01c626fe4e8001844b84bc19a107ca01efd066b41d7b1cc9c182147e0718418a1079a42bc4070ec1871065b54a01861dcfea8a07aa7edac10018e8065f90e12804a8ed80063a5c744a9cc81dab46106ebe9d32cec1068a8ba818e6065f01f2307be019a8075d90a401950dc107c90019509c173f552956532065918bcc811dc18e80a806598186a070d018e200ca977043e002a5d08174a973a0433663a200eda8404183e27e064c00063844895075fca941da30688d044193f076841d6f20700973230420e439cf03c11068b01bfc004813470077a508363b25e81064b01928060e83d83fb612011e136a4e8134ac81bf80018bb067ec3f0f075e49fcab836a50201075f019fc24a064e01de4075a001d4c9811220e91c192387da93a043c0025500810095412047b654109041bf17f22ab749321a040062cc3d0700ec984043b21d201064bc1d3f26d0b40b52650e50e672d2ac0e7654b20b043a01bec23e2a2003076b40081dae001c7b060062aca08abdd067bc1a2f075bdbd800ed0799c1c2a06fc01b2a074e90f41db80728040ec242c81c7a06281ff01d206f5075b829cc8601067a4029d8d010e7062880062a43a86 0x11c3fb69e013b82672f9071bc02d8c0c1421b30b041b25a9cb42a0436a48601002905c41bb0062b11c4197e00eb81b0ec85b00069b8db0b858d436108601001fc192c16d16e075e01d7c4eb7a547b0a60959c19aa0618118d1b0197a7b0005b45b01aad074ec1d7d4b14b073b065b4016c16b07d941f3a064067a81db8069b836a1520165da019a70668c8081deb069ac1cb532b5647b3066d4187d3fe061d5e95c6bf066ec1e79071f56f148d2b9ce4196b005a45a87201f63062767066981f38067a01db6069b1c80fc56ad6d55ed585695595590c068981ab24200c1c765a7476067f3fb2582414f96fe001e81b261363ae56810fa06bfc1863071e504432a4ca016fb015f55d1cc01e736a9071dc0164073e819b67b65a1069901866077915fcfac0162064841f3c6dd80197f07cc419e1076bc1a27069941cf3070061bc3b2152010700ec8728043b21ce0100dc8720419fb068fc1dbf6f55aa06a9cfd419f900ec954043cc3b150a010f00c032a5881068b8183c579001b41c25095e07579067cc006c06bc81c6c077f8183600eca9706ea7d8ec1fba9609043aa4ca016eb001c615750679ea5b2c2c16be6e90019418f113207cb01f21066c41d7f2c1f2e311a5ce81bb7076cc1db1068ccbcc19a5063bc363a32b060952885071941809079b41844b82cc1971374061d41c3f13e) (cond (Nat.blt j 29) 0x53841dfe150beea584241073c5d80647b85ca63a040075e41a350639588001e2067f96ec1a2e07489e9018675e35b784ca63a0772bedac1006fd1992a801be068a818ee5ff07bc1195ca800ed1bd067e419eb07f061c97f919001bb1bc1060c19f807e07ac403f72141066e418f37a9006e4400da876041d7307c9c18ab528da7eb6b0419d0d4006ad43a4036a1d0107c981fb507889ca7b69d524106fa50c803729c0106ef29d72d2c1001ab00e41b1065c019c1dbe076f01af207680480707ec41dfe077981bec068c01a2e06ef81bbc5f4073916b3aea59241067b41a2577bfeb6549041ca606fe01bb8653b40b041abf659d8fc05a419b976a56d0ec1219530a04006aa82f86ac6b01aec076d01db807890e007543504e06fccb077bca483f4187d4fa06fac85d0c281072f0590182807b91912a5019e83eb063b21f6a5281072d464a832b066d48650c2815aa718ca81a9cb32a0771becec12b2002d868c1c7c070a0f654b32b041b3372844f4001a206b881dfa066f95f178d600193f1a01a106b841df906a854095ed78ddfd788007be4193e17f0b206a801da800654330402d90c4106f985d81e280032101041da7076a401d8c881066e019ae00b654305952e8ec1061b13a4ff002e551c106ee418bd064e51843e41abb066dc18bb07294193346362328906af58eae5084241 0x177eea586410649802285fe06d94192b0649457f4ba9f65b0402260650698d8801b2707ae42981f6106162106dc6a52d8ec106ca18841ae206ba81a72075987f8563e5fb06d881eea064a3d950864100feca504381fbc1b6c5f477fd8ea94a05f078edf941ae5624001d70068a02f17952e018a777d78022013313206bfc1b235fc06af418c7e41f2f06ee7fb2e86412ba1b30c1cae06e99de9deddf01b684b6953ba1b042e401fd0601f67e05ff06b801e36099c0193c06d998ad99418b7075b018b50628c01fc06bfd806d9c1abdd8eb94a042da50ae86c15ff6330c94208059a81b36a654209046007e07dc4a84a41afa5f306ad01e9ea41abc068d17c41af807aa81db0069901d381f000feb63047064cfb23edac15b9629141d28074901bae2b000eba67046a363a99681152a81e2c76f06ad81b7a0ec842805ed401f11f2401ab6dcfb65a056d01f2106bcd7b01aad0737a2068b57a81af107a8c1c07a41f2b18b0c18ed1a4d8eb64a046078a1298f76b3001ee121341aef07a8479c1cfb5e4627061d10e0b071ddda86892942a4012006d401a2a4579c1aee07a81243373a632ba1b053981efd064a41c77073a41cff4f700fba9504a1763ad968117e0639fb7ed9681064901cf65bf54dc63a050c85e4186e0079c7a01a245e106ba01e7a06707c8ae98c824106ba57886fc03615101)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x11690fb3e6001b6926b07e95bd01dad3b77ae06eb6ea54864157b0a413c0ec9528041d7595ca63a042a4007ef49985e54064e41f790a50ee0729c1d7907e8479d6d96dc1b690ac0b6063a8186f066b4706e8c0255088172966006a9019a8075c81a20237143c129cdf8cd9ca50c681729541a04f99952cc6c10748c02340f11b7001b3f26017306d8d4f0e064cc1f7307f0e8072841d730a60b007bd48e5d9dba5bd9ba96c01fe457a141d6d67e1362320c1d2b071fc8cc3c0197b1b606e853632cb0b056e81e07c47c001710e94a0069a47ac7ca54acc6c11f3073f88d0006cec5bc1fb323c23d064bc1b3f0638018650668d4e03901c7d075bc1f771bd5ac07db41c81f6f00eba95048d1d89b941efe064f989c1f4193847d069c0032a55010ca6528041a64634063d402d949411ec06de402d8c8414ef07247a12c54ca63a06953acec15f9dcfea5a04023306cd83a88b01e428c1ee807ec41aa0069c01a6c0b3075d01e01dd8b58b96e01b3406f80282707b98192007662b06706be1d00feb670418214c1d6525a941ce106ded9e81aed0768418b85f600dc9540460bc081a26063b41b2c063b9a8c1a36019b80372958187a542a07b6950e41001be9081d3966a539069fc006bc17bc1a2006f9818e70778818e867d068c0006cb58981ae706bbc1a67625624069146f83663068c57b818b0 0x51af657acac100e2ad30b069b11289066808817f96f418ad00dca82041a69076e418b67ec5a776006bb41bad067c419290dc982806a372568152d10336d908424112106f91d8c0246ec1a65281bb506fa41be507227f074b401ba201c24061e8f8c1d685b927e0a954280401428740052a427d00406e9800c1ba10f90022a11240041b306dfc28a007bb41eb5072f41cb906bfc1e690a1bc286d0a1e81ee906fac1eb107aa41cb367b73a00a8724041abc06bd01d76074f83c867677fc0a8210804706fec00e308006dec6bc3b060a1f0287a07ba41eb10542108041afa07590286a0a1a0287707b901be607ab01ea807a901cae079a9cfd9d81af806ae01af0072981d72074e81ca4076b994ed06c1125072c5fdfb6a59241631b40b04ec41bf7001b761aa2770bd0e707cb01b7a27012e06577e5a7065a979dc848068d0032a154106add0dc7946f55ec19bb06ddc1bb70a1a96b55c01963073ec1d73062802e57c56841bb34b9226954c63b05953acec1dafe65a0418f6bb2568167f636271c54e63b046d4006dbc1fea2701a3068bc2d83801f2526979dddbe001d8c9811f80f7072c01da26f8725065881fa22275bf0ae1f92818790065425043b4193b0628194ac86c1073c81ba2074c10b834af076c0406ec169e5532cac113f069dc9845e8f9c8b85ec9801aa123f23e009ad95bb4e9) (cond (Nat.blt j 33) 0x400a42fe00c8198c00a2068b400a1daeb98a0402fcdc8fb6b04007d4bc00be01e58a00074061cc007a073c400762f566500bd01d419e700bcc3c002f2063f0006e7f80088c1dbb001b018a6001b03b615201001a9ba000695e6001be9064dc006fa1ff0006f9ddc8006b00dca8704006968006833a00283a5e000181ab40060061c4006efc029d4d01001887bdf6c1bbd74af87c4afc1a7d07e853069ec1f7f0638c19b162e069b52061904f41d635be101f73066ac18f0060b9f9428b2767064ac1bbf7744b62b9063e4ae83b29d201654b10b04906bfc1db9067dd6c81a215385394ff5a51c182052553d53c01f1ec71a2bb1ee2bc07df8f061844e81d605bb06e063801a6a62b066b90069e1f8c907cf01f3606ef12ccad91f418f62b77fa1eb341db61c25375380c1b6c4a15b15ba06ba018fe001ff9066fc19f56b41c1be506480000dca42041b6706e8765bacac1067f01beaa7dc95a0418fc0079966542b51e82b607de0a069c89060ec1a1ef4307cd81bb64ad063c07941db02b02b1134074e96d418ba0699189419a80a0dc1ffa067f1abc1be0063ee9f719681067bd6a94c14c4400acd4401bb25e37ba062edcf01bf4007521205db00481a7006ec102b11e4066902833067d95e81a6e07cc81f3007cb1f901bb2a84cb3b052a11c818eb7ef1e01bb654b21b041daa43747543b7e3 (cond (Nat.blt j 34) 0x1067f4d8dd801c2d06adcd9419c0101f3e00307ddc008284008f06a00306e00206900306eb00081dbd0022818400c286f069e41a571018a960008287a00706606e9d578217e5a006f077581bf706dcd7067c4018506e99d06dd81fba070e81ea4334066b1ccc28370c2065fc1b747a3069897073f00141b7507ee41c3973207a8c1fed06e95c07cac197d7ae06ce5a078a5ebc18f407ca40071a81db4076b1900364008180007fdc1dc1b713c60c6fd6c4c07d06dbc1d41ac1d01981f7507ebc9a41c3507084183206fcc1e7f72e069efae1cca4155cf80101d41b6f07c941ff506e06bbc1ff30c206407ecc1c33079f4cb5cb01d81a3706db41af9076b5ea01978001d0c07fd01b41b6a06a069067a10cc5d41bee0660018420732c1ff306c06da41b6d06df4286f0a1841a6b068d4372a063070c41fe307ec43c818860679c007fc81ac1c81b6806e07db01b7c079c0a06db01fe4173729070c0292307f881f70067f01bc1b6a1c6e81803c465750a1801a6a068bbb7ee628184dc63a041ee00600ed84280617718e81063b819e2155001fed06d06d9c507efc5b9c901c2b07dac1a81b6500dca72046d1a0a3f419f616c721781941b627d7ec8f65b041fbb06707d941b75079a41be506fac19bf1374818eb0789e5872c2c1068981e660029c69803265ad00285ddc03246ba00c8f72bee2c1 0x10020d56419a0003281a6400307fdc00829690024c1c710021def4008a06ee4009807700224010f706e4011007d0044c1b001028fc0090a100907c9c03052c28019af079061c41ffe00f4c81ca50b09ff82d81fe9071a41c6576236506eb41ab936706900324b14748e0a10bb07c078b8186f07ff01a3407774a852a041de7))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 700 36 CC8.ok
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
        exists_eq_left, v1385]
      cases h 5 6 9 <;> cases h 3 6 9 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v873]
      cases h 5 6 9 <;> cases h 3 6 9 <;> decide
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
