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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,true)],[(3567,true)],[(2509,true)],[(620,true)],[(837,true)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x40160075321804013e13b05432180401390b5430804013a0b32108040138083210804013607321080401340532108040000009f0400002fc100fedb404006700edca30400c0372e881001b0c00dcb95040280372a5c100800dca9504006600cba91040100372610100000033c100dc9820400aa00da9820400a800da9800400a600ca9820400a400ca9800400a200ba9840400a300c98750400a100c987304007f00c987104007d00b98710401003b7194100000017c100edc6304018184026188c100406100976230400ce0020a400f000008f04032e58c100c00ba9670402802ea588100300ba86204048600b9861040480325d841010000006f0402e5d84100d00a97650402c02a5d84100a00a87650402002a1d8c100600a87610401160098765040000000f05300987630403802a6148100f0098755040340261d4c100e00a765404030029d94010070098747040000003f0402a60c8100000007c10098733040000002f0401d94d81001a402d50d010019c02550c810019402550c010018c01d50c810018401d50c0101000ca62604038032988c100c00c9623040280319494100800c6427040180319094100400c642004000000df040318c94101100732140403c01cc848100d00732100402c014c848100900532100401c010c84010000003bc1005430204000000af0400c84081 0x47cc89661d90241003b399508241003aa99508241004ca990c82410069bb728424100693b7184241006e06af2e58424100683b7104241002f995084241002138004c84cc3fb6ea01004c04c43fb6e60100313500dcb8204012c12d0fedb8804012b0feda880401290fed9880401380fdc9880401230feb9880401bf0dca9880401bd0fba9880400c4940372dc81003f03f43fb6de01004b03f725e010030ff00dcb520400f60f70fedb580400f50feda580401240fdc9580401220dc98580401ab0da98580401a90ca98580401a70ba98580400e90fed7580400f80dc97580400f60dc984804017f0ba98480400f20dc97480400c3940372cc81002f02f43fb6ce01003b03f724e01003a837260e01005cc32a60e01005c42ea60e01005bc2a614e010038837250e01005ac2a610e01006e432950e01006dc2e950e01006d42e550e01006cc2a550e01006c42e150e01006bc2a150e01006b42dd50e01006ac29d50e01006a425d50e010069c21d50e01006944ec1d950e01004cc2ea60a01005c83f718a010029037254a01004b42ea60601005ec2d50c601005e42550c6010049c2a608601002e02a588601004a41d948601005d02e8c8601005c82e4c8601005c02a4c8601005b82e0c8601005b02dcc8601005a821cc8601005a01d8c8601005982d4c860100590254c860100588214c8601) (cond (Nat.blt j 3) 0x40334879642a04037098c621a040330873961b0402be859621a0402bc839621a04032a879521a040328879421a040376759321a0402b1537621a0402af437621a040370527321a040231432a60b04022f432760b0401e3542610b0402a1edca7690402e3eda97690402e1122cba97690402e027bedc87690402be0fecba87690402bc2eeed987690402ba2ecfc987690402b82eaec987690400849402b52e7279cb9876904026eedca6490400f1cba96490402aeed976490402acca976490402ab0f0cb876490402a9da876490402a7ca876490402a52b7c98764904023eedca5490400e1cba954904023aedc75490402afc987549040176fec6549040174234edc65490401720b7cba6549040170266239cb965490402730b8cb876390402712a3c98763904022aedc7529040228edca429040226edc74290401aeca943290401acfe643290401aaea643290401feedca6190400a1cba961904023eca9761904023d0a2cb8761904023bca8761904023926bc9876190401f2edca4190401f0edc64190402241f7cb9641904026398753190402619875219040128e654219040126a6542190401e4edca609040067cba96090401e61e0edc7609040222fc97609040220ca976090401ff064cb876090401fdca876090401fb22dc9876090401b4edca4090401b2edc64090401e61b9cb96409040 (cond (Nat.blt j 4) 0x61da50ec1006e91821e594e81010fa1e590e81012a50f21e550e8100f8f71f98ac100f8771798ac100aeecf6a4a8100ae6cf660a8100adecf65ca81011b8ad6cf718a8100acecf654a8100ac6cf710a81011a08e2ea718ac1011988daea318ac101190ee2e5f18ac10118aa5f18ac1011808d6e1f18ac1010faa1f18ac1010f0ffa61f18ac1010e8ebae5718ac1010e2a5718ac1010d88aee1718ac1010d261718ac1010c88dedd718ac1010c29d718ac1010ba5d718ac1010b0e82e5318ac1010aaa5318ac1010a2a1318ac10109a61318ac1010908a6dd318ac10108a9d318ac1010825d318ac100ffa99318ac100ff089ed5318ac100fea95318ac100fe255318ac100fd9d5318ac100fd09fd95318ac100fcaa4f18ac100fc0796e0f18ac100fbaa0f18ac100fb260f18ac100fa87bedcf18ac100fa29cf18ac100f9a5cf18ac100f907bed4f18ac100f8a94f18ac100f8254f18ac100efa14f18ac100ef1d4f18ac100ee8abe50f18ac100ee0ab610f18ac100ed8aadd0f18ac100ed0aa590f18ac1007decf194a8100a95d0e98ac100c821ea58a8100bfa16a58a8100bf212a58a8100be952a58a8100be20ea58a8100bd8d9a1d658ac100bd0d921d258ac100bca15258ac100bc0d821ce58ac100bba14e58ac100bb1d4e58ac100ba89b610e58ac100ba09add0e58ac1002c20e594a81 0x1ba9c65b0403a2ba8c65b0403a5b87c65b040570987c65b0403a1b8ca75a04037fb8ca65a0403adb7ca65a0402e287a965a04052527fb96ed4b0404eddcae64b0404ebdc7e64b0404ff371b96dc4b04036fb95dc4b0404fb36db96da4b0404ac36fb8dc94a0404aa37db7dc94a0404a83a1b5dc94a04037fb5dc84a04037db5d984a04037bb5dc74a040379b5d974a0404eb4beb96ca4b0404e836db76ca4b0404f6876ca4b040339b85ca4b040332ba9c64b040330ba8c64b0404b2b97c64b040331b87c64b0404fc987c64b040328ba5c64b0404aab95c64b040329b85c64b040337b75c64b04033bb5ca94a040339b5ca74a040331b7ca64a040335b5ca64a0404ea875964b0402fdb8dca3a04043832bb7dc93a04043632fb5dc93a0402f7b8da93a040325b7da93a040329b5da93a0402f1b8dc73a0402efb8d973a040323b5d973a0402ebb8dc63a0402e9b8dc53a0402e7b8da53a0402e5b8d953a0402f3b7d953a0402e1b8d753a0402efb7d943a0402f3b5d943a0404f32bbb8d543a0402b2ba9c63b0402b0ba8c63b0402b3b87c63b04047e987c63b0402afb85c63b0402bdb75c63b0402e1b5ca73a0402a9b8ca63a0402a7b8ca53a0402a5b8c753a0402a3b8c653a0402b1b7ca43a0402b5b5ca43a04027db8c743a04027bb8c643a0402afb5c643a040464875963b040430462))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x56f16d0032a1dc10ea3a367267043106222631d4e8120ee29d710ac1bafdc7a042e9d4e0101346f3b253d6715213aa0e537e5ae47b4bb4753611b153593c652a04714a90656c562119b10adc521640b04d087521804988046b5aa3ae53966d3c3eea1601a85c63b054f43eea0e0127e5664fa3a346e0b800a98500488c3eea0a0100a9820051e53949c469d4accdc2ed3c4ff91c52c663190a814e5d7192c10854218042a5d4e012f990842412a893c742a043f71d6010e2010f51a5690cc43f7212012a84b423a22436b3f54ee3320a8721804653d217640a04fdc4903f82a1d0a010a8421805085d82c1013a0dc42a12e90d82b0cb02a1d4e0146157c3290fdc85804d8c9e94dd90a814a7631985c64b040537bafed9a040566bafdc9a040564421badc98a0405ed3febaca98a04052fbafed7a040421b8dca7a04053c3ffb8dc97a0403fbb8ca97a040575dc7fe6b0405b2b87fe6b040571dc7fa6b04057ab8fea6a0405abd97ea6b0403ebba9dc6b0403e9ba7dc6b0405a63edb87dc6b0405743fbb7dca6a0405a1566b97ca6b0405a03e5b87ca6b0404f1bafed5a040537dcae65b040535dc8e65b0405aa987d65b0403bdb8dca5a0404f83b5badc95a0404f63b9b8dc95a0404f43e7b7dc95a0403afbadc85a0403e3b7dc85a0403b1b8dc75a0403afb8d975a0403bdb7dc65a0403a4 0x588d88509cfccf801c56c926e662557453652022c2fc2b406f5b05e25ac116e0c8851f44cffd456e444b8cb0bc87f8e0c2841b42941d75d7992c10bb0196213f13be4188d3f8ac82ea14a015fe4245af6e35332f95a91f13fc6242295ad2ff41156b06c00b853404d12a2ee296d0ca07a95c01b04d8ee803f2a54100feca60588c1acbe83fa9ce015bb47adc6fe4b041c3f9084241070c73e42b069d790ac1bafec7a041a400764218041d5ad2a17192c100b5f13f75a26b63b0bafec9a05494bad5ec78cfb97d87ed5fcbc42ea5ce01a97c65b054ed3b5c5a55af56736556100eca95043fb296013be4680af3e452631d4a81222401f116ac00e6425048ec1f04c46fd4c53e62b041daebfb168106a5272b5014f13d92f92a8f9579d18cfb4480e00ca937055dd4d5aac7c55d4b8c1b58998ddb07b5394fb4e52e15169d5f4bb42ea54e0148196a57192c11793cbbc1a87ba7fe6b0402e9cd8100ba75605599480ab82550860106d064a3c742a0449804a14c1cd4dd0e93ccae55fcf915bda8d2f4c5752401d4c941521760b06631486812e6061201b55987f0cc94b92c96ec032a55c1fe6210904fa48a8482ebf7168198c742a053d8190a919014aced11e43bd4952957816e060e9d7192c1281a93a8624eb48011dcee95959e490694b3985c63b055a93a0ab95d14a0ec549a63194a814a1) (cond (Nat.blt j 8) 0x10f10a8d54e62b04aac02e6a9c743a042942ea4c601319420a0406bc0bd63e5a83f2008743104fad8bc02dd0d011f23ae2e86327662aa2a02ee674599e95895e919772bf9ac14ee5cbad2c3657992c11e427a2ba690a981c21a42ac3a66360178c2e1442013e4517320a041d5086010b87518048e4067253a5723f4859421a0438365398ac1010e04b5ad9b9d09d79569c1916dca5ed06695ca74a05d8e9d08424137700b8536057f8f9a0e5d0a81403a4037299414bf4f100a7603047e42d42e1d4a010b97528044b43bc06a66a562866000ca9620559598c02594801250bd2e402a590c100a960305086982c1521960b040290c9415e16590a810e91aa2a285ca42a057dcb3af017c8d814f15d18e96a04e84e02e1d4e0100b873405b00b9736057ad79c41bd3e9908424185ca64a047ec56eb3a95f1003d19f5ab8fb94d95b98d12ec0329910100a6403042c8c157b8e9837214e010b853180617298a813bd5801fc26893ca62a05cc6902c14d43b200fd81b802e615815643a6839642a052d02a42e5486010b85218046b5bb4c9d8a53c439d89dbcc02e1d40100b875704b8c4d48f44e44fc021d49c15e63365654f10ac10ba853805436685a642a0765790ac13ef2240655b62b83724f00dc8738042e1cc6014a53eb852a40b061f298a81317520a05886902c10b8310804dfc0629627 (cond (Nat.blt j 9) 0x162368266f4710b034ba48008b8af0fe06ac01e72b33ef07c0002e1d18159d2e1c681007421004073b71d7e41af2aa0ba8758042e10860127042e3a8008742104ea42fc7537421a0470e701cd9761efcac52ccf0a9743805dfd1b0025d09c1009642704ef17d06c9189d0a15973ba4382ba26e0dca858055a909e16a50e81842960b05c86582c10b8530804437d0b87438042d10e94dd0828100021d08010b8721804ee06c0072866124a006542705eb08898c92911817e073ba3be6ac66a1f41f263462e4360085423050b552a5ca815e61ba52b3783ae437610a0589d5e90e1c8681972c61b04072112343a5f26f34a03fa0a9421804025908017a847c1690b54218041508420185a974a048dc8e48f4fc4032509413f25351a60a94318057f5a46912a33100c97210421782683a216d011d42d84e82ea10e0117284a972a041a14e1086812be0b531080405a64a70e977c2663c5e0e816885e92fd9b1e80b919a8ef0032e1c414715326be5b90ba9438043acdd81882ea14601242ea54a010f30ba95180402550841539421a044d838499c0372a0015c1ed5c8ffa169d0e8146566543f27d519320a04e9800ea0942108057920e5086815775b547a0bc76f2390874218045f92ac7917f14943a8032a55410098541058a03b0de17c1509d82c137b5e91b71a316d4b6110c50c5d82c1 0x4fb8ef85fc69068807bd7bc2c2fcbdd2c4fadcd41869005421204194295086015760ca521805c90183e2237741367ec5326b44323ae3342bc32473806188029d49c15aa5fe0ba1ae0a6421805ca9086810f156a5620ae2bb00875210594e90ac1652a40b04f90ed05d45e85e007b36eb71db44bdf954ad9ddab4f4e1060edafc1c8ad4f9c313a174152fc80ed17931889880adc9d57a1add50a982c1011ac9bcabc18316e7754a62b04000b875604285d6e1d2810609c06e41d576677376a2018346704ba6b806b3e016c6b4420006542505a94025d088107421080419cc5d0828106807f12f245ba0e54868101af8019508c1060b4e73f6694b36b10647fb6a52ddb1cdfb25082415f30fec98804a9e50a982c1feca609040e65210906994842412602a287ca52a056c9486982c101dec473563f73700ca942042a4be0032591c17ef07b6129da940777498f830ba9428042981e1fb51adffcac560796a34a501dd506646b076177b62456b3fa3a40a30098423052f5bb42e1c42016c2ea1c60100963250533e20098721040372a0813bc5f60ba9758045a02ea5c601759421a05ce5086810ba12d37847c3a037c6ec6e00095423042e0bc56d3b6a59241532640b04be5c64c82814240042b37ef096421804019084814f26ad01d8d9f1380190195175fb1fa08f99b9c3c45d1c0ae001d08481)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x11740b836a5b31b316f0dc851805bb59a214f10ac185ca63a05ded8ca902c13b816c973ca2b0407fe7fd0a77b817a060c15d87181b0480e89fc4189b89be08146946fc359713800b97460576078d29d968399c1ac01ff1fec31a306a0fe3a01c60a57b6178060b95d0510180cd93c1b81bd91f8a095815a07886ad96c07fa1fc0690fd3354ef47d250a5dcc2a909c87c3f8291ecdef9a8ded5afca2cc34aa59b8aaccece3c3b905273e30e47751aa52d01fe9fe41a03f0df8510cd13b90a1dc82a428ded05d8182c5720c329d4e0142519d0fc7b17bc6a16bd52942b76d66a5f23bf1632a953b16928e3407f70660fa37c70cc93b03ec594285ec1eeda81ec9af180096425040299094137c0c21b752642876a6675ef3bc1602a65381661cb2801f606316237b17b0fb875805f9c3d8cb93a03dc1f5eb1edd9f1eb9bb818a352417b2d1d82e50c601246e54dfe9884241621a10b04029884c1ea62109049f59889fccbdd0f286c1fea210904383653a8ac14f83b40b50f800f0747a56af209285e80381cde91ab9b902e50860100942140448802e5d1010097413046b001d0c401a643109069d4c4241859643a045c407e03c6145e438cbed2d4fbdce41c1cac186506a77b7a877f2616a56bb0e21b65290fb1313270dc8718043c04ad6c5895d46902c11a112d4e93eb87ca65a05cf8a 0x5f95695dfccad8e0dc5899fe472ec4ed535063ec0371914167b00b852405db4ba4b0b8210804b99ba60a9906815ef982c41b04acd2a8ba17c006ff17b5eb1fb5371e27bf0fb853804be102f06fa13e778060b1d90ba9bd07888a44063d0a26283a742a04372a0e0100c858b9fbd5952dce5331be7bb2ef5fc063cc7fcb8489d2b59d079c2e1482010764108041877fe6520905afcac365f996c1972c41b0528803d2c487e92fb628361779060e8ba599018eb24aaea5f192c1238ca7e64b04b2ab0feca88051f94dd84281fec6109044f00060f497696287b5063a50b4bd5888cecbed2adfddfd57a18e06e418247372e5060806ec186f1af6e51f35b57e3087210807f990864185ca74a065ca986c1742a61b051d86bb65f992c1002063bc0060d42f9fbc6c5cbdbe418675ad0a31371383b5079257a0bcc8a818b566a062f54cce9c3d45c02e5d0e01859743a04029d0941742a60b051ec7807f1c86982c1315420a060e5c86811f400182d22e07107b12f3675210b67e71a9060fd694eb44c05e8ab5bc5fd06062b45c96e05d59894ac2ea1ce011ed875a64b043f86c54dc3d06e94f5e9508cfcdcc6982c11790053102045d00060a1ae8182706c07612a3624fc4367a00b17e21a4060e9680032e9c417bf7ea6af7ee7e56eb062950061b82e9d46010ca6538048126062bc7e94d908681) (cond (Nat.blt j 13) 0x4b065c01867060e41837060d49cccbcbc11ce165d0a81061e88b1d89da0292a5718ec13240064325048ed389c84a9cca4aa365f90ac10a9721806165c86810097214058c07fc79945d90281009751004076363a26633767c060a4193d4a10609d5e4da59d8ebc6fd8bcdbd3fd9915ed78c8988fc198182333d07573f2d300ca64305581f6f76b932806a3263dca58c09b403eea10110c80021c84817f409e997a0990bb09989956c14918ecac405272e32652eb00d919c4ea9f88cc93e818320710694ea095b9ea18a0c98bd8300cc59d81823064dd1ec182157328d8d9c0ea5f858f8186b7a3733ed9754904bd10626527641a04ab0254842014fe018c1ce418a30731b56255b92355711fc7f970ccc1adcd45e48f1ebdecccb59c9ffc19334777fd56f33f061f1aa1b9801d90801c97421904be4192ded6421904182a2a82fd322261a85d64b0469dca57fd7f4a992f4025d4c01539210a0418ea4b186c16f501cc4182106b1ad5fd5b122d5691f47f150cac18dcb5eacc959a9fdc192b46f7f556733766437d7b56be007432504025d0c0177d2f250842411019242e42f57742fa1f2839752a048e1a2a712d2333e785a942a04072b1a75f72275631ee7eb38c95d7a533163e37762c2f183a642a04bb8f062b17e002a190c123423526d22f6be2b5218640a06a3194a810ba821804053d1e8 (cond (Nat.blt j 14) 0x5509d86c1760066a4c960e550a81062a0187237436b4a84be2e8329da5e64b0538d0b5e957c6a371d6810018fd2fe0e908e0630c1924064d4fa4ed5b88fec18333bb32b3e54f92797f73a56a86f8265675061bc927b3ff3f32b32c38c39839c9cc02fd0e83418802ea15c106488193300ba85004f99b941872066993b818785e83a04ea061c1788ec9afcfe018303b8065e802a14c015e500a953004196300ca85504efc02a5cd01062fda85bc48f99ba5d6992c1062d54e990a810ba3f63ea77c00a754505d4e98ac100ed975042ec2e8ae499d2d4186301e887f99b9fb9ed9ec8d061f1780f80037215011403b6a5413687aa0fba53804037294015b801df42ddec599cdc48061ddfa5ad81863065dd2ed067e363065cd0f4c0671b61f96695bb3bb5390b0061c4e8dbb19b549c50ba5308054ea5ca811e7ed9721905cf50a8790186c0046b2060fc19734b77e531e9cdfdba14e0842810a8982c61b05ce800b06af060f019707aa4b0060d1981f88192336a4b4060e96b1c8c010840c13370a974280725d04241150cd4e1d0a810a8741804183963f46b47732093c642a04ce0ca42a002be0a97a36396a8060d419694ad7bb00875300418fb362060c9690dd14a99bc19647232ab33432d2ac060d8cb0747463c18bf4cd80060f4af029cd85a9818330659d2ac18315a33736a03b966e6fa 0x1009521205ae42ea4860101fb41b028509dc9818b30679d4bc18b96293f3064c09a5ae5bb81801bcc7e33b5064805061ec183733e1d9e57f418e3ed621090433b2753d62b0570608407ea2666b625f8003726001701acec418335f9062fcfbdbf0187136d063f0306807d74519c8818af0678d4ac18b56215818a3435098c5df923753b93763725b501fa0991ad077be063ec0372a1c1681a4ebc183198dca3a041941e9a00ba87206a3729e813fe6fd062a819be526062c1880cd57f11061f8fa9bdd0c01868365a3c642a04db0f3b3015064067060d81841d8ed9bec18a8066f148018a65f83e86f542e06199b8d46eb7be1c44264e6009753504ddd6bc18a10be77673836e0e97a80a43a036d07a97c652a04032e0f93e56f23b36f80629419b94fd0628d7d4c9909c1837781cd48418ab3f95a542b0618db81cb9db0290ddd7fce943bd085e88edc3cc3dc9d81b0e8418b30852108055ba54b186c10018ac060c0e6e57b86f50628819b66c1c13f818a85f42418763f65f83e26ef6bd6a632406190182632d4205a06880733a2157a00260c8410af2bf5e577273426c527640a04280c65482811a12ed00c9c3c8ef9bad09018ae061e12b94b93aa8f194a8176c2f43632f5364d75e42b0400ef7b121bb8187b066bd40694f7062857b402e94d81061b89060a1c8cee9b9d0801838))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x418267e72e76ba3e9004068c9cf948c18757e63bb006532505ad96b018ee323002065b80765432063c9cfc1a2647856a062c018f006038a060a880648818ec57a57853e006532705ce14b453b81fb3b7006521306ebf996817be3a64f373c642a04dd0df4cf8fe001612430639d4e418fd14182542d73a4733eb066adb062ad7c4df0fdcde8cf41c803f99141364004fc182b6433979c2902e50fdcf818eb067fd59c18f16613763f9563063a58ecdb01823061bc18ad1d177442b738471062a41cdc99ec98c41ac1d13ac02a550c14a47b977b72d12c06081facdb18b839c3e0ad4df81ac7b01b0ce0042973646f14f9dbc42882dd0f418a73f7724064b5bb51aceecee57c4481de8ec04adfaa54b106c10c18f80e583a952a04ec8042673346c3f408ee17b8eb418a43b67b57213bf3ac0b9061004e537380639419f907e0b3561063addb9095cc91ac18a306d3f3720c97532904f9118819f44e64e20a854280519c7063ce0e950a810ba8308040214c08109b91c3ab3e2004cc3063bdcc818bf067cc1e02b54ec18e56fa3bf067bcd7683ff72c465061f419c186300ba9560419d2f807fd3661310760ab431730062f419f15390638d8cc19bd061958dd0e5be0ef4fbc4ad1cc0325d04128032e9441007653007f994ca414237ef531062dc01d4c9c177f3b436c07f95c742a06a71d0a81 (cond (Nat.blt j 17) 0x11bf3790601310064101041869060edac002e60d81064fc19af063a51bc3721d6013a62b600ba876041a77378f642109050e533cc8c01d084c10b972180418724c2e5d0a010ba7428061f299281da7e64b041a6808187632d33a006cc19a16a36332b51819610f66fb0fda7580418b00da9758076a7d92c100c9745045a85a001ae068d95d13f36a7992c11661680019c6b10f8a98506280d98d069cdc80cc8186e67c2712ae06199b88385a972a05ff05f90cc49802af33b6a582410629d5bdbc41937006a018dff6a1f192c142f0b87428040066d41806941a70069b9a8cb007652005f9dca25d4842413e3007521304fd1485842c100b875404ce9b90187e7f77ef7ff060ac18e032632942cc972109041873431853961b041860064901a3a36f7ef37e3a883a972a043f2a0e0101632848192108fb4600193c77700feba2042a594a016e6062a018a4ba9ec6b052acdc9db8017645fccd063f01a3f3233818ba478678c9521090419ea00c9851041823068b08af594842412294a747f4ad46d46b061fd095fb8182f0a833d3f22f0569063edadcd9c5f2a1f196c1189f485d5028108193f3a913c5c0060c8032a54817b8954a60b04016d7fc87a542a061ea54a813a3060b5ed1ce889088c0145a81a332f70818ae46c66c3a9067bc18f6068a8c954f9ab96c96b95c01a2f18193e2753bc 0x42f5cd9fb4cb529c07be2210bc38f114fc53bb0a26f30650668df881a20064c4bedbdce9c18e36f10ccb1299f99fa82ea5ca01062e81dc07e0065b4b8c667f062e4b94ba9d9d79419ad001a2c7bb0b91fe53ced42109055d4dfc1f9bbc184197f541abd76162300873270419a4063c12b96e8bda1e990a8172fa87d42b0402a1cd41062ccb916f5ba418bb7b8061c8efe0ca902c13f137876e377001a25068a82c81a2b42c1f710e14f2ba065d41aaf73563752b411066ac19eb0648d2a53e548cc8818b33e16f918fe8fec37b852572b0a95218047fcfa5ce97b0197e01ec81a28068a41a231f50b0167004210504b006420504197106aad49c18ff3bd53706280b06acdcc4c00c964304ee95a8ad58c819a64f46f4069a5b916065d01a2b4293a41818b46e267c420a95c41b04da09fcff80254c4013ea739521a054c5902c13e3632007b42a3290842417ab061954900299494126b26c3e462f7633e03e53e30019f8067f4294ffc7a80218c8012ac0659c1aa1061e0186625c9d8a53f42dd48601007521204197b066ec19b9063cd1e53a53ccbc818a30fc3b16e900c95450418613a3351945fd5ca572992813623b05bb065b5ca4ee47ba1ea50a815643fb66e06298182ddcaf64b04dde1f290a81007841f0183e0623ad0c183866f469062edc569069f4183c0a96428052a0077c07a079)) (cond (Nat.blt j 19) 0x41a220030688c0081b340080800bc064901a77060ec677e0f70679834b783a652a052c43a80141b2910187f06b8c19ea06bf83d819a406adc2e93c19815c999002a1cc01060d83ee9ce01526003d820b73e827c47b1e1062c93b400f523a069b419f05d40678153f500b87360568ccbc02e1d10177c6a07601f106bf59e8d8c19e46be2fb06be01a2c4ea626063d01a611c18b5062cdea07a4fd52dd7b8ed4ec58b018fa1802e1d4813b9008752604cc002dd4d810afa87d64b041c4cd818ee5b40a734077167306c0679d4d5cd402310699419e8467232060bc3b4f066e0c355f1ce99d019be06bc98801a3b3ed77606bdccf5ae01a26063b9390bd59e81ab4066c01aea6661a419f0601de899b96a90d419d0db59790ac111dbd9c41a819e55332fd2b173356b6253aa424063cdc7ab3402a5950106084bc4bc8bdea1f596c12fc063a5bfcbe97c4022d46322e067903a419b4209578736670066e81aee5fc068dc680010c41c10064305059a10bd0c358f90ac13e676f06bc0cd9865ded68dac52f418ff067f42b0eb41c0c95cfea1f58ec187a643a05fa818e32f45eb0818eb7e8062898dd0808f9088ea5dfcea000e3066f80210c8c1066b402e10d0157072e668066c81ae63e106aa1bdaa5f18ec17a32eb002fc89116d2382942064c12d8fb8bf871033aa7601ef002f9fc1aa52a0cb80 (cond (Nat.blt j 20) 0x10690715ec56a2e108006816608906a9c1841aa52a2001a019c1bc5c01d81c41997a95a0afdfd018500a8065c17c81aa84aa067e802dd488100b9756042dd4820166d2bd00b95260418f15fa5f637d0b921080496ff064fbb69042411c3065c8c9c186f001bc1801a1f5e35612b85eb7ed6886274610c1971063a8186e652a41b057a0006b7c1981a1e06d062757854fcad9fad81c1fc19675e918de1bed7c418ec5af7af4e406c912ef2a5486414b921ce548281a92c41b0549904281064d807c58986990610660642a8063068741816a9ea81b343eb4bf5bc53a2b17e64fb59486410790658418e806cdcaa019b347106d8c71bc063b818ec5e1da9e65b05bd04065a09e5cf92cdce484281739420a048e4182e064b402a3063a15e418b2066ed50a986c100185274a852d99716d419ad46b06cf58ec1a75064f5efcc76b4b9381963242f7a990864100a64230590a842c1dcfea6a041924fea42090654b286c1d95ea4b05bc0064a4ae279501b354b1064ed6b41a6d064d5edc4062a0fd654a986c12726ee3f50174082774cf5ab5292a05b30668ded41d4842015a4060dc18a7066d04f11818c150a586c106cc419b90754208057d15da0ea50a8117d429610a0418fb00231e840201869007069e001c4a43ee1ce010051270b873080401093aa0046bd0057ac005765006068800141a21004 0x10020c28dc4650033080bf003061ec00c3e028179800c7d11800141e9ad001d351d0e842c100607a4d3cc019e0ffb29064100668f9001de066e0021d064fc02142a5ca906c1006201c3b25c8641004181ba5cb286c100210e3250020e377a001b4394506c53c5043271e12018ea5ed5b30a84e506eed28c18393213283250050e606c7c0101bf400406908bfc0141913940101a50a0010e062b401019bc0060bd0619401c1b6400806bd002018032a5d601006067c80141af400406cb12a00101abd00306b880081ae30180ad0b00b26c6b9a0b4542b02bc19b60c1af30689019ee3ba2fd7ea060e8192777406ba0fe802e5c90134ba418d0f0197c066b4aa018a17610060800ac0a95d20af582a02c42a842fa76d5a30a82108041929062f5dd8b53a872a04192c57c06885fcd7cc8dc8e95f4b9418a5065e1cfc8fc00a1062888274062915f0006684e0ab0a9501b3d0ad4d00a5061f4036ea4415ba06e810d4fb8adc19a6853a62b04182716feda961904fc0025d84c1537210a04af8fe8197100288f341f829cc1a20a507f2e7737061ec18fe062c9dac7ed4dd9068100b87240419222aa13f4ef1600ae4b6060ac19b9235065b909d842810b54208042e108201634c98421904008187200206b9000819bc00307b0609400c19fc00417647500317513b0020688c0)))))

theorem ok : empty (outer blk 21 700 22 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 21 700 22 CC8.ok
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
