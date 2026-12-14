import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,true)],[(3567,true)],[(2509,true)],[(620,true)],[(837,false)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10a981080400f6076510804013f0b3210804013d083210804013b073210804013904321080400bb00fedc1040000009f05000fedb40400b600edca3040140372e88101b00fdc94040073640372e54101700dca9504006f00cba9104000000bf0403fb610101000dc986040380372610100c00dc9820400a600ca9840400a400ca9820400a200ca98004007b00edc7704000000cf0403725d010029003261c410028802e61c410028002a61c41001c003b719c1001b803b71941001b003b718c101800db961040081f4054a00cb96504019d009862304011d00976230400cc00207b00d000008f04032e58c100500eb8610400c02ea18810101802e6184101000c97610403800001bc100b97610402c02a5d94100900a97630402002a1d8c100600a87610401170098765040000000f05400987630401003b7154100000017c100edc530401002a611810000000fc100a9842040200261d1c10060098743040100261cdc100000007c10098733040000002f0401d94d0101b006543304040032d88c100e00ca62604030032988c100a00c962304020031949c100600c6525040100319094100000037c100c6325040200150c9c10060054325040100150c8c10000003bc100543170403801cc848100c006321204028018c8401008005321204018010c8501004004321204000000af0400c84081 (cond (Nat.blt j 2) 0x10fedb880401730feda880401710fed9880401a00fdc98804013d0feb9880401f80fea9880401f60fca9880401f40eca9880401f20dca9880401f00fba9880400c4e80372dc81004c04fc3fb6de01005b83f725e0100313400dcb5204012a1390fedb580401370fed9580401660dc98580401640dc97580400c4a80372d081004804bc3fb6d201004f83f725201004ac3fb61201003e43fae1201004e037261201006c832a61201006c02ea61201004843fb5d201004c03725d201004b837255201006a02a6152010030f200dcb320400e80f70fedb380401260fdc9380400e30feb8380401220dc983804017c0ba98380400fe0dc97380400fc0dc94380400fa0dc98280401740ba98280401b10fec6280401af0fdc628040084b801210b00feb628040083f400fe0ae0edb6280400ff0da86280401720a765280401640ba98180400e60dc97180401600a9841804016a07654180400e00dc93180400be0dc92180401380a982180400f20a9621804016007652180401a90ba32180401a70b932180401a50a932180401a30b832180401a10a8321804017f098321804017d0b7321804017b0873218040179096321804017707632180401750a532180401730953218040171085321804016f075321804016d0b4321804016b09432180401690843218040167074321804016506432180400ec 0x100cf085d9428100dd950d842c100dd10c5482c100dc90d48428100c8fb729da4100beffb25da4100be7b6a5da4100bdfb2a5da4100bd43e32ea5da4100bd0be7b721da4100bc83d32ea1da4100bc0c8fb661da4100bb8c87b261da410020fd00bacbf8acf2e61da4100bbbb729964100abbfb2596410039f2ea5964100ba3b7298e4100aa3fb258e41003872ea58e4100af3b65d8e4100aebb25d8e4100ae43832e1d8e4100adcbab661d8e4100ad4ba3261d8e4100ae3b7294e41002cf2ea54e4100abcb8a61d90e4100bfcacbb7150e4100bf4afa61d50e4100abbb729ca4100ab3b7294a4100aabb71d4a4100aa3b720ca4100bcff950ca4100bc7b550ca4100bbfd950ca4100bb79950ca4100baf5950ca4100ba71950ca4100b9e9950ca41009e3b7298641001cf2ea58641009bbb25d8641009b41d32e1d8641009c3b7294641009bbb7194641008e88bf2e594641008e08b72e58c641009a3b729824100983b65d8241008fbb25d8241008f41932e1d8241008ef2a1d8241008e49b3261d8241008f3b7294241008ebb7194241008987ef2e594241008dbb728c241008887df2e58c241009fff950c241008c3b7148241009ed950c8241008b3b7284241008abb7184241008a3b7144241009cd950c4241002171005b05ec3fb6ea01005a85e43fb6e60100317000dcb82040166175)) (cond (Nat.blt j 4) 0x1012869d718ac1011fe5d718ac1011f6a5318ac1011ec8e6e1318ac1011e6a1318ac1011de61318ac1011d69d318ac1011ce5d318ac1011c655318ac1011bcfbae4f18ac1011b6a4f18ac1011ac8a6e0f18ac1011a6a0f18ac10119e60f18ac1011948e6dcf18ac10118e9cf18ac1011865cf18ac1010fe98f18ac1010f48ded4f18ac1010ee94f18ac1010e654f18ac1010ddd4f18ac1010d594f18ac1010cc8ded0f18ac1010c690f18ac1010be50f18ac1010b5d0f18ac1010ad0d150f18ac100996cf294a810098ecf194a81010b950e98ac100e821ea58a8100df8fae1d658ac100df0fa61d258ac100de8f9e1ce58ac100de214e58ac100dda10e58ac100dd1d0e58ac100dc8ff950e58ac100ef61e594a8100eee1e590a8100d9cfe150e18ac100d9cfd950dd8ac100ee10dd94a810069ee1f186c100dc4d9ae5b146c100f966318868100f8e4f18868100eae1e55068100cf0ea61e58868100cea1258868100ce1d258868100cda0e58868100cd1ce58868100dfe1e50868100facdf61e4c868100fa6164c868100f9dd64c868100f96124c868100f8dd24c868100f85524c868100efdd60c868100ef5520c868100dc109d9468100bed51d8868100be50dd8868100ed551cc868100e9150d886c100ec5518c868100cba1da8c2c100d8909d9428100d8105d9428100cf8c5d94281 (cond (Nat.blt j 5) 0x1013e8eeed3724e8100ea6df6a4e8100eded36a4e8100ed6d3720e8100eced36a0e8100ec6d3660e8100ebed371ce8100d9ee369ce8100eaed365ce8100ea6d361ce8100d86e3718e8100e96d3718e8100e8ed3714e8100e86d3694e8100dbedf654e8100df6d3654e8100deed35d4e8100da6df650e8100cc6e35d0e81013e53bae5b28ec100c9aea718ec100c92ea318ec1013a2e5f18ec100c96e1f18ec1014be61f18ec100bf2e9718ec100bfee1718ec1012fae5318ec100beee1318ec10159295318ec10158a15318ec101581d5318ec100bbaea314ec1013f661f14ec1012ed2c2e5b14ec1012bae5314ec100baee1314ec100bfedf2a4e8100cb6d32a4e8100caed32a0e8100b8ee329ce8100c9ed329ce8100c96d321ce8100c8ed3298e8100c86d3294e8100ae6e3194e8100bf6d3194e81011dae71d0e8100acee31d0e8100ac6e3190e81013e9d5298ec1012c13e152a60e81013d952a5ce81012d61d658ec1012ce1d258ec1013c215258ec1013b9d5258ec1011e92b61da54ec1012ae1d254ec1012a61e594e810129e1e590e810139150f98ac100bdecf6a4a8100bd6cf65ca81012d4bcecf718a81012cc9b2ea718ac1012c50c2e5f18ac1012bea5f18ac1012b49aee1f18ac1012aea1f18ac1012a51ce61f18ac10129ea5718ac101296a1718ac10128e61718ac1 0x10198f71ff9ac1019eee5ff9ac1019eae1ff9ac10199ae3fa9a81019dae1fb1ac1019cf65fa9ac1019c725fa9ac1011cee9f71ac1019b51cee5f71ac1019b11d6e1f71ac1018f12a6df729a810199d8c2e5f29ac1019991b6e1f29ac1018dcde6e5bb16c10199f71ba96c10199772b996c10198f723996c10198771f996c1019b661f716c1018ad0f6e5b716c1011d6df729681017890f6e372568101782a3725681016f91bedf725681016f21f725681010beeb721681010b6eb661681010c6e371d681010bee365d681017dd7b2e5b296c101092ea7196c10108aea3196c10179ae5f196c10108ee1f196c1018b661f196c100ffee329d68100ff6e3299681010c6df299681017df71b952c100c96e7b1528100fdee3729281015e8fd6e3725281015e10a6df7252810109edf6a528100fa6eb71d28100fa6e771d28100faee371d28100ffedf71928100f9ee371528100feedf71528100f8ee35d528100eeaea7192c100ee2ea7152c1015f2e5f152c100ee6e1f152c10178e61f152c1016855dae5b152c100ecee329928100f9edf299281015c2e729528100eb6e329528100f86df295281015aae71d528100e9ee31d528100e82eb19528101592e719528100e86e3195281016ae1e5d5281016a61e5952810179a55358ec100f86d3728e81013f8de6e3724e81013f0eb6df724e81))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x5da88cd6941918cddb41b12bafec9a057a16e16c15f0e98c90bd261318ec16655ff0ba8428058e3b588424137b33d705bc698c654a05d853a4df09c830633d012c98c642a0402d4f1aad0a14a9a9041464676267632206223221c9c74d62b0491c052833816a25195891d854e9aa50981908a95f1b62a7646a2cafdc8a0403f7298100ca877047ed7f4bf43f69ce0147b682e9b72ebf71e81a74d62b04cc02e9d0e010148020f81804ff67943c5fb7386861d8a4cbc584f2f163552b1ed5ed3fb5316a03fd6c8855cd262173b5795ab7344bc36f64b9d6e54210905085942c10fd93c642a0404fb6754385f7734583eea1201a84c63b0588cca43f71520152a5243f43660a9754804acc21d482014bd0875218054dd9b4032a51c12fe0fba438044d6a31d52810fba83804b8d89c9e43eea0a0100a9820059c0fb4b1f1563985c63b057c1caa63194a81161e65210905950842410a10874218043f71d201974c52b04bd82a5d0e010139908d789bfd3e199cf903f7216011e753927d47e3e51c2a1d520100a8754042a1d4a013300a85218057ed485d82c1018912fcff16edbe06bd6c4acc3f660e012703be0a87218055a42d41d5bc91e9088ea43fd7dc2a1d0e0132c018a6ebfb6681018e12b6eb72628101896ebfb5e810188ee3fb5e81012b6e3729e81018c12aee3725e81018baa3725e81 (cond (Nat.blt j 8) 0x1839742a0407697f0007542104f84fdc2850b4a51f9801950841006521304188019084c10b75218043d43901b59229a87c54b061ea55281528522520606a72a7996c17b95b43e0dcaf65b047dc073c73a42400862140401d885013b61ea06a699d801884041007610204021840810716b31e33f9087420805880019080c106001cddf80f997c8e88be19f1ee4ec0fb9ef81c0018840c14c025949417b3443981a4d1be1f81fa4fb4f50b4c9ea65a0725f996c173a98842415fd1a31b13b1dcfe65a047a3f988424112b2f9c94e62b056882a5086013fd672a7952c10ba87180580feca8806a1f18ec100c0a90e20a80054213040325d1c10a5c9e654a04037e7ac4721b07c2956e829018c04743b35bf44a63d639180325944193c652a060e594a810fec9380579d1b40318e0de06b1e9840b87438041f83b41a94d149059cee50cc1ac021c8401158a9791c011b0900b9836058c18d18b1e88019509413731a74dd8869468c6fd784e522839642a05de41982dd086011691731d2c8838dc94e52b05788791ce5086816350b8731804df0062577d006532504e896b8cf8ad18e1dd4db0c1be1f627c4f9dc6fe5b052b3f948424113a2a20064325050c9942c1701bc25d086011791770fec9880724f94ac1c97e54b04ef17b82e1c4201719320a0405bb6b85bd5635316b26ab46e43542f62d06d 0x43ee10e011a400a46f67b47b210e51c59f51e4184752fc95e62b056f42bd9c9a46c141c02cdab88c10e5d4a810b84318045a50e548681009d88d06f001001d0c9414324720ef0fec948043d1ded6f10bdc3e10684c1a46e48c40470061803c81b10f82f0321d0e015b61ad1714418303e943713b4fd6a174f0bf1c2a4039948010c3addea631d0e810fb28f9590ff010e82e05b8f984e13e99f966a21a44429d9839421a0418cd8cd849cc199ba56e83a538daf4c650828101ec9b8d0dc2d45acf8d31354f7519edacc69c5813ec0258848147047c6bc0e50ba83180727994a812c03f995415680bec74e52b04cf2a31d0e816e50a283a652a041fd3f57f800e33d0bc2b458ceecb12d4ef319cdaad9dc2e5d0e015a7421760b045f44d9eec21d0c60100874320418241e51e3101dd1951c42e803b25d4140d00c75440404280a613c3b4119c00399494109cd05f5d8c8d42d91074010982904e8ec8025d0c811234e50ba9438057c84d8e98d3ae385f83a07daebfb1e81c74e62b04042107f17112a7afba7fe6b0772bf9ac10e31313a901fdd289423a0ee00b843407b1d48241252c000dc743804c904c9aba0e5d4a8152aa9c754a048b17982e5086014af56a0640ca754804189d4a982c143b4a90b831080407f5199601ac371d0a012fc0c7421805fa9ccda943ac1a25f195281632)) (cond (Nat.blt j 10) 0x418eb5ad6f14eb547c41b5c9defd1e43c9ef50bdf853bdbed3dd28c8a514002e6104107d00fb98404d839741a043d0713b4ba073fe6521907a99486411fa0720ca6548041982ea5ce010e0a97c65b05aac0062d58f58a53c15a1598025d0c011b90ae0b84108042e50820157922784a651a042d56950e9a9800e8168161660015f9be1eb9081ec10e8bc886231605325eb0e8167015f5b852ed82f1062b84fd3a57a825d0c201165012d55ec6fc2ea1ce016be4b84bc4e415100015084415660842108052433012c12e1b912f9b98032614412250dc8738052803fb1520100ec6510403b2544100e9651052e9bb9af06f12c018049aa1f196c12e70f85e887ca65a0418794a0973a62b061f2952810be0bf0dca978047e406b8ec95219055a5b8d7a01e03a9f8470a9632ed752190549d8428127b0b84308054c10e5482810f36e5004ac4c50d1b8005630e46bd1a71690b97548042882ea10e01060954e479fb1d486410ba954804032984c1169752a61b043982802c14b598c04a65d1992a0186d3840e04f4096bd44d4f036a046447a23e4402af2ad402e50c60147846267e514e807ec512942e118d28c4946a499455ac16a0a9654806ea7f9ac167f47520c1ab437521a04646c00187147f1211a50dc7548050d0f43e2604746a047c6a4314d02d59e00261d441849753a042e1d5201 (cond (Nat.blt j 11) 0x5ba19982e1d46010dc87180590a8c2c12f266b0bb075420804dfd9528cac10018b80fb871805e5a8472009632704026e41fb8653c0658de76e62226606d060a820659c56ab711c007e357957d1a9692b51be1d298ec11a9eca9639058a9c94026a31fa802e1cd01537064f9900b873605cd1da17f0981d8019dff8df818220609018321e806584193f6a5064c51a91b8fd9454021d09810eb1a587a963a0569919868fb24c82413dfe402dd4d01417320a045ed3c4ad41d83844c402e14d814f46fcb8fe65a0590657a12594a817889400628418a623f72b73f7a979fd4dd57cc03260d812367747f87fa060a06f80218c8014bd0098321040258c94100b8435040324c941c93ea2b0724f98ac143943dec92109042ea1d2010b87418043ee1d2010b70097211048d15890c82e1c86011697e54f94710af16e2a0f298a810fe6eaeca960907b2a4ca41741960b04d9c1836a7f9ac100fda84043f61d20127e4bc0ba9538044c0500029884c113dfea2109048c006fd733eca9529048849521a045a87a001a2063c93f9389c98bd93c81ec19237ea7e87e6293c10e018f40735b67306fa1fa4f475e060905c418dc62925c888893d85b13b8cb849e1ea5928187a654a041d08420163a27d13c7e1eca510907b2a59641642a51b05ada1f2992815b4016c588418ea4f66fe4ea063ec214c4201 0x14007ae474061e0cb019af067bc18aa47e0b8421804193c065ac18a5061b4186b62d00a973404f0641212a622b6787a86726a772d00cba71052d612994a81732a60b0419b037136f16e0939493752800ba75480421d50601753a62b05054c828100029d5141541760b04db42e15060100380187b0646a8061b419aa46f6757b9061f4a2cbc498418f40ae24183f060f57fd0fc02e5cd010f33fb25cca41c97e63b06a5f18ec107b777ea6320907f98c824197ca63a046a0066d7b10b8061d5cec97439040261d0410a4063a8187167e0618c19a04652af0a32e717a064901933062e4186d3ed062848ddfc418ee00c9323041c82811065d4623a1ee2ba1a43f877000c7327054cfb1c842413ee0a422a5f58ac157b0ba9748044c00063d402ea1d810638c01d884815bd07f0ba7218042e5c86010dc8418042ea106010be4eb0691e85795351fe84a973a05ce988681eca9729061329ce817616a0014881860065bd0d0183c3bc061c00329d94147193ca62a04032a5c0146bfea6329046e1cd96a96c003aa5d410b93108042cfa9cc4241747c95b40063998c818a007d060d0ed0183a061a1df9da89f8181ff965d5b0197306e44032a59c143d3440dc8748041a61f298a815bb5ab0640740018e12b2064dc1979060e19b41d908601060d55951ed28c7a4b3f500a953104dc16d16c00328c941)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x10a9430804bb83ee1ce0136532f264736433165067d0be58bc07b139fa9ae867e42ae1c52a927620193f00ca9770419376fa6bb062e419f64b34ab4bd062d418ab216d4e8c3ee9ce014be060c15d0b5ec3fe08ed019f1061c98b0cf8bd8c85de4a89691af1cb4bccbb0ef16b8b8418f22e001eb83fb25e0129f99ad8a95bdc18b6067cc193b6b800fcba105efc3fb2560100ca957052dc3ee9520137c4b8060a95b856242e05721b42e35e02e44ae062d019f2064c14f8bccb89ad8b9cb9802ea11812e75a7063ac18a50819ea6252792ef57d01888af80325d4c15e33f52e742b2e82e93692ea3bf57b5e12ed01bbc18ae067ad591dac192c063b018bc062e0ae91b8ae5ac8bd99f9dbcea8e90bc4bc8bcc0120062ec227c2a26ee7fd062b4a8c19ea0019670ff062d90d818ba063a8a81ad1fe1fa8be0196d065f028c78dd8db9c18ac0e6067a54911b0180cf12916b018a85a65aa449f03a8a62e849731a048dcc8c7b0c9c7b518402e9cd810fb8548050b4befb1cc4241061d9298dd84912c3b1d4c6414c5f95948c03006521204ad819bf3a0009c0af89be8f194a8101ed418ad42d6ab7ef2ef202ccccc19b6062c52941964065cc19f406d12a2af06e0043102048cda8bb24c424167f0ba931805eb99e1ab5ccc84bc93a652a05cc6982c1066dc2e5cc601377375174213acf37b (cond (Nat.blt j 14) 0x11918d0ed19dff97bea57186c1234739510a04d95ff81963739210a06a4b146c15af0002dd08812eb00b97410402e5098133f0b9210804193c5ae5aa7f5a92c61b04063666a2e0468065e19d07e81a6662462e066aea5f152c1060bc67a277c3b7101a3463b47397ca54a0402dd0d810629418f91bb006e50806cc02dd4d8163f063dc06302ba462061f8197263c46447c1717bf3ee7297bb76b7a71818f02bf106c4b8c5d9ba8029909411742681716a1621a50b04062d46163b57b063ccd00b743405190062b43f62300b8436044891815e0a0019b04d8a58f4acd0ecd84187f4376670097544041a3863e061a97e95c018f4068c50f17d80250c8c112c0639418e367f6a30639d39402e50d010a72e42a20fe1253f800b97460401d44081572fec510904646f1642767b23e1062ecaf294b146c12e1643a52b0418ab165f2992810a4feca65905fdc0068b98d018605f0566063a81a27062f12f1dadd95edcfa8af419fd0ba97180588c2850edfdcdfc019bddb88183c33c0d8c98c0183e2a6ec9f65b0519dd80011b80ce8183a6fb063d818f053c470127fec9329059e400819240177f36e329baccbc32ee0818f3063c439c2b9c80cdc18e35e10688018bf4bb01ee5625ba8cb803eea1010fba87804182c7f06e02b43003f728c16315f36252ed3ff1b83e93e7ec94329057b21ea50e81 0x1066b819ac0872108060ea50a81972c51b04e957e4eef65f952c10019bc77c00ca972065e99528101ad01ab066e6a06be26432a4b206788ee023f806f7ed4ec07143e1fb7bb07400192006a07767f6b33294b10678c186d1cedc18ed6ab4b3069f9a9514eb7fa42906684183e6e331de0187963d1419a70669419a31e16ad32e5f5ed64219047e5a1be29dec186a1ededa965905ce5842817d7b81839066001a220a53f924bb81933060a99ed2b4ecc18e96a74af7373321ab6b536f32b47367709aa47d85cccb86edcd5de0ad0a909bd8a40063eda98ca91c99d99e92b019be061a003b659414ad6b3d64e52b04ec0021cc901064f57953bd4bd90f94ac11dbb0bc0bc8ba87d64b0418610019fb07e4e03f200fec5504b98192b060899cd29419b706184ead29c6d002a594c12ee1ed0a96428059fc1979064dcd94ca0199b9d1a765394ac166c528001e019d9bda8cbe528419b3060f4e9c1a7f6a5062c59841a7d069a1ed8967d065dc19353750645214674754ad00ed955059a8b94fc1ec549bf990ca410619d8ad39445fbda9e64b05b8818382e8a87d54b0402e40a943180765398ac16f82e00199c031950417ad7af7b1459e8bc11e0df818b4066a19c9a908a99f01a741e71e113e2f90b87308047b8aaea1f596c100743120401d0c0813e4422060b81823720060f06c76a7996c127a)) (cond (Nat.blt j 16) 0x133b2ac064f41a6e7eb0dc8438041ab406cb1ba818697ba0ebfec610904187a00a76030442fa521a60b045ae13294a810019fb699ac194029cc8193a2b8266063b818419360699df901b266e400eca65043b1952010e3061840065c43f403fa19417c3fa1d20187ec65a0400f900ec652048e9b01872b3f772d06bc820def5094fe92d405cfd9cb01af16ea722064b9ca8f9834ec534472060cc00f058192b17a7293e53f5721064b40325d4416e872a38927e06ae47d81aef4aa6760ca97480403b2a5410a9742805afc2f8ac019a72a6c952109060ea54a8184a952a043b2a0e01135061a8b8c0069a43b0cd59b98e819e8067981d4842010a92108058d81a3b348b119938090097217049b90dc8428110c061ec020f9dbf41ae2063f5becedd9a5bbd0e1d4a81063d12900437610a05de0025d8441276060a8062c2365f996c13b73ed00381ad81ae46ea5d8d10c90b0fd93981ab5068c59b8fac21d0c2016bb00fec6504eede90284606ab5feddc8ee81a10d81871066e819b83818ae972c61b041fd89c2ea5ca0183a972a0765f992c13b03e6002e42e103ef06afdb9418f16a15f7065ec1ab8573065dd9e5b8dabd2fcf91dfd99ced80325d141424068a50a98b12f0baffb194241fec65190403719541361066b5fb0186a47b942c51b048062901d87e52d0376637e13e97c642a040 (cond (Nat.blt j 17) 0x17fb06298db8bbc006a0608819a672e12d067d828433354fa36a4b06b06fa069e819240d974380418b633d33e373065c5d9cbf89f8197506a981823681aed77333536b1a76e3064bdfe418b436c2cdb4c7f524db8072c12b067d01a0182006691da819763b93bb065c1d98be4b8cbf5dc9f8102f847c08a80ce9fd8eb0013d7713cbdd2bc19dffc196f7650eb8438051f8b8418a707960ba5ca84a4bec18b7431760b04da8bd91b51e5ef419a107c067c4dbc197106a89ffd624ea4cc468c30d9754805af0a80bbc192a062bd2c986400637fb065fdbcc1a73063f41e8196f06a81ff4196b76151d94b941ae7079d97e62b04d8a0e5c868143e839521a05ac019267f0062ae1329ca81721a60b04075fd41979721120067a5bb41a6d063dc196573b2b8069f9fe4af41ae1074065a5d9c1a2d7eb4c1cccf4ad9d4b186c12e0a8d754a04cf818f37eb7ef064859e4cf03c4cc10e48428101bf43f019e565fc4197573b0659cea8eb1ba41a69063cc19617372b42ee070065941a767f3761065a41b356f32e772f2752e4437520a0418fe592981b8f2037195201141a2706635c959de5cb286c1062fd4a984281062f01870652a10b043bc04dfac196f06a6f70f6066fccf4193f069c1fb4193b731101ab7a652109049b0187d1462fe1c5c0012745fa4193972f2e67272bc065b41a1bd43d019bd 0x5aa8192900c96570654f14ac16e467806acc192500ca9620419b3849653a0449c18716a44f400a632504a905a8182f7e52ea0032c8f800d7ac01818a7009069a40201a6a007069ac0181a6c005069b40101a7800306ea80081bab002d81b3a07f06c8c1b21060dc19bb0669ddf4b068cd24539c1b6a7715a70c182f4ed0619018b20fa5b306dc0fc9ce994a81068a99c001730b406ce103d2fdda55b41b2e0f7062a94e41b2c07d060d419a577b241a310659419634a7731201a6f068a57b5a8508455b106db818f606885ea50f7b54842413ff62246fa74d52b075d394ac14364a0005bc193f101a25069ac2c01b3430b4a34bb06b802c9e8d69c1e41831065841b73062b11ad3ad1b1595bedd8c25d0c6014345fe7f447ed74e62b04eec0076060b8953873e36b6f07782f86e67a056a0ad066881b31065f9dd0021d0d81068a5cac19b1066e5c84998dfdc9419ad6ff06a96e3a5d2811ad064b803b65dc1009431204025cc48109694ab418fe3713762ea4800a706cac300b8744052c41bc1827066ac18e8062d1fd5f8cdd0cbc006e060981976066a81af00a57322a3131067e8de0206cfdde8f84d88ce418e90e93634b47f0060ccab819346e801cc44c019f906d06094197576b2e8066a4291ddc63613383624b34ad4fd36d11fec3064ccdbaa719528145fd818f5001ac1aef775))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x5e8de9d9951c019fd067a763b25e81060c1c881af9067c10d0e803b00372108100da84204f81f91bea1fb2568100753200402dd4c017a966b84a953a0765798ac1175749521a058b82dddc868c19ae064cd4d82f02f4010185b9400c1b3a00c965304006ce018418c18a7781801bb506ecd6069a01beb7a651706e998f9be81a7c06dcc1bb90694c19aa1d0f41a6c76e62a151c994e82bc0dee2a1f54ac1133065ec0061703198d05069b81bb3069981be97a406e901a7a06edd8e8193b061a8af8021cc8014ed777001b2e062683069b01bb100865200419e70678ddbc7a98ad384187d006d1d601baf069881be57a006e801a7606ecd8d81937061981bad398e01b6f13846176a069b1a80a4ea66e069c9dd18c0206dd019e64a1061d93805100646cd7718781bac06eb81a6106f90d6a53bf3019a373777f06dfc1a7506ec98d41936061958dc1b6e13746006db0189a9c7ee61354ac1065db65f94ac10a9721806125c868100972140418702f70ba941804183b009741004045406ca523c706e901ba6068e41bbc21bac57610698d9dcab44065edddc1b77069b41baa62d064b98bc1b64680354c94167e67a2ad278060e19e1bb2a1f54ec127a2f2066dc196b7fd12373d5f900f1a806c98e31106e8c1a3606ee5dd01b74069a81ba762a4fe06e840314c94162b06d884ad0d294f94ac1 (cond (Nat.blt j 20) 0x106a2fd2ff73b06fa9ef54c4c941a2373d6c193807089aedee52981ab532632906085de40372a0016fc0679191a206af964047b627c6722a7eda9609056de0ca582c154bd110629123a9068e137e806ba80063b028c1b7706df02a07fc18cbe4bec1be67b9067fdce41b390678c1a2d06ff9adda841b701627b54a206ac4e067b4446d0618cda0bcfb64c8241380365cd4110540806b9c90018018e906dd01b7907e1fc0a5067a819ec2f62f806f8ded819fc73606cd819e07b247f06ab8025cc9c106fe9acd43f70e4573448feca6090421430f300e896ac187d26e001b70701f01b32066f01a267ae1cbc81bf700c975504a97ca65a041ae0a65320905ef4ba59fccf97329001b7106db01ec1f41e0bb81bf3974c63b04bbc1bba7ad067cdcb41b2d066dc1a216ab7a900b8437043c20ca982c12e5085410804ce41874324009754004de110689e5d718ec167806ae1ed804418ba1ed06d941b6a07407107606f2e72e97252f07a74fb2ef06c9c19b114192206fb19bc1b3e1307a3470069fc60688c19ef060cdca50ece9cfa5c8c1ab72e07b15757b567787a953a04e1a23d8f0395e806c419bc065855903aa4f294a81001d8e062dc7a81b01b6206d9c1c47941c01b81cc19ac2e42e67222ed06ec5e901b24066b803260c41063f81be866b06ce84b1dfd1b01a7b0065327040210c8017eb 0x12a7281b44a82bce98aa9db4ac57f4ac800a00e0064a428c1bb406ee42f83881a307f656a06efc1bee336338068f1dd81a6a0d6b9ff81c315f85dfc92fc1aee06b075061e818a4062811d10a8ba0e954b8ba65d698ac1063f4fd09f9fbc1a2b063d419b02a506b2a876b062ed7ecac0006edc384192706ec88e82f838c39838150708dce818fe6b606a88cd01c396bc06eac5f5fc12f41aec33677206e8ccf538c7b053602e47b206dd01a68568067f81bbd33c57e123ed97209041beb00a87230529801cc8041061ecba0b88b8c1c2c2e42e57a92e70689c196600192306eb81bb02360ba0b80bf441bff736063e9aa1ac81a7e330070d5ae01ba717906e95fb12e41ae82be491f92913c04cb58f98ac10ca2019f906abc19f76a957906f9c5ed28418f333c6a57e90689418ef066aa4f29ca81121002dc1e819200bf6a500c9832041a787646a85f0063e8b068c14f802e615816752622660b95418056f1eba153186c1069a4006eac2d48b81c81ba60b20b7328070b5ac01b7d06706dfc5c51f359798ac14294e706dd886a93297657e7983d62b041a2c53a067c1d982ea1520132d066885aea1758ac11bd0b975280402e1d50152f0b8521804006df81ba30ad063cc2bdef12a41ab832032273e06fb4c7e05343280c4070c725c84241714f4077853a06e7e40018f00a506dec1ba00aa0a7)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x4dbc18bc7fe06a900258c801071d881ba4e5473381ba862d06e9955819f44eb06cfc02e14d0106cd0d917e96b0183e060d9c81bc82e06d8c2d5f4012040530193d070e01aa706a8c1aab064dc197806cdc1c7473106ccc18357a91002615141063c18882e950601002e4a0fd2720b60f60fb070d41aa806a80197506cd01c7172e06cc018326ee008421405fdc1a7db8ec63a046cc19ef06a8989819321c0261500106aa40215048106a9959c1b36fe653290418351ad6f70a97528054f15cc18ec0a95218052e42b400c1a2e06e90196b06ea9fd01b2c7f2069f01c6957672053700406bfc00c1b2000206c84006ef83a83b03c8d801c65061070bdd98192a0c1a2a00dc980053f5ffc1a7777757127627a5f17e372d069fc006f842a01bbc2640ed0e82c19bf7db80cf81c636e606ed469c1f4d80192c6ba7fe069c81a6457277e6894ac4b21604601a446e56b201b7318372a12012ef7fba85c63b04dd9ad90c00214c4810a35e76eb953c61b0400eb0e806edc192c0e30e57f54e206bc437f36af339070f9b841bae0649dad444f9681e4bb2a1358ac1063f01a2000192a0a406ee88f41bb50a10e30e1068c42fc39819256b37f7069ad86b9337076070f1afc1bae1a0092ad0e45f4fd84995ac1be006fbcce41a3d777116bdffc1c325f9066e1fcd3801aef06c06de41a2d737063dc19b2 0x4193446a7e606de8e8c1874638061e1ce83c8f906a46b89d42dc02af0f4070b04e81b261351381330677c1988b5b063cd5a41c81a710648cdde12a58e813a5060d01aba601cad7c7c53f12a8183806ab9fa01841a7e06189bf8990196c0ae1e133b521960b0612948681da5e62b05cc4237a0619c192f465062adf853941b7562d061c405e0764061a81b6800aa43b84d01c2613006112d1325418fd3717e13ab64183306aa5f8c1fc1c2c070ece8018ed060bc1ab54c1ca8687b13dd294215086017c1c6624196a00a9745041abd101b653750619c1a225f97231701e70f9849752a056b4ee82069d81901820060890c8280183662a0049c4b8193f067e81c85c8007085c0e912f784984a04b4a91440dec18e8060a81ab0063e0e0728d51e74f24a000e632504dac182d06a8def5668196b06ee40261cc4106299cf13d9ceb65f98ec1064950edf202a5edd7e42ac1b6b0b7061a4186572b0e33b517a17f2660a8003944ac1bfd127609ec4884904a4a80c063d0da1ee002a1d0013a13cdd818e3060941aab241c7e407893b51ec021d048154196606ed073230ba9758042adee56cd6d4dad0dc036a11014f07b200da7400590eca848041b6472606ab97c8183ed7ec95a042bc18617230bb0bc17217723e0a0009e02f448c1bf50ff0bf403f04844063b0d81ec0de88060881a787b206e) (cond (Nat.blt j 24) 0x112e2af7690da97480418ac065b80581c7413c742061a4fccefc1d24065fc1ba3739067c0fe8df0196d0068550b117d701868252c0197007542180401d5040106de02dd506013f667b060ac18330628c1a7c0a954180402550481064c55098c2c1067dc591690ba81874719420a0404141ce201c6b067ec19723af0e70ba875804d8818eb0609ced419e6064fc1c400c1c7e00468ddc00c1c6d00506ab40197d80141ae700406ff800c1bff004129063c800c183b0031cdb000873e7002073ac00c187b0040763ac0030753ac00207094006abc1c38160074166284fc488916100cb871041a35066e4197e06df0ed81cb977e77c7705724508d398d981aba3675a87f4065f02e41a7c065e1ca8606aa8183e061b90804b91cd064c8281532760b041ba006df9de2a5718ec132c0da954804192e001b8413f070c81aa91390fc0c4ec19b406ddcec41cb456d06ad5fbdde4ff8bd9dbc1b73627061dc02a18d8107198b072a59c01a2f065b81a292fe7b23202f92fa66e46d3217e432867432900206cd4013d06278183c097800070b81a44f0ac44e84d5d063d4184183706af419256c1cb00621f44ff068070d01c632430988c835cb448c5e80070b43d44ec4c81a04d04e4ac1c06490180e9c18f4060d81abc681caf0611f34fe4ac6280e606edcde0183a06ac1fa818c19c197806f98dfc186c 0x10020c1e04ac00cd3a6003440081a41869001cab541a0cb93501986e81a41d121af42a3f67e02c1bf0065f8197c301a23068a4fc05064c11a8facfc5b80365d46010b851080545d0828100190194f32a0729c18c1c01e4634fc8197857c7bc2019b4065e8372146011e542c472007541205d068c2c185ca74a04de0006707288c32528b16c16a07406b062066a52fc192519085edc02a58cc1066b3fb28c241067e1d85d9519d1b109994a8c2c1417520a0401a706616706f0621641a46c6060e018361bc42322406fa91a418e40b43f467812c06090b954ca982c1069d00113066e0014685fd40101aea00306bac0081c781780181a07d2160745fcf13d51c17d061acc4b30c1bb9060c4182f073e0ff0fec7f41be33ec5e70ad6a10f8063841abb)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v620 : CC8.value h 620 = h 2 6 12 := CC8.value_turn h 2 6 12
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 13 14 15 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 1 2 3 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2509]
      cases h 9 12 13 <;> cases h 2 6 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v620]
      cases h 9 12 13 <;> cases h 2 6 12 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 3 4 5 <;> decide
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
