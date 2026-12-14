import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,true)],[(1400,true)],[(18,false),(2476,false)],[(18,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100b98610405402a6184100500eb7650400c2ec032dd94101112200b9761040400361d8c100e00d8761040300321d8c100a00c87610402002a1d8c100600a8761040101e80261d94100000003c1077009876304012100ca9550400ff00ca95304006e00a98520400a900d87540400a700d87520400a500c87540400a300a87540400a100a875204007f00a87500400bd00b96570400bb00b96550400b007900876500400ed00cb9440400e700ca9430405802a61081001a0032d9101002bc02e591c1002b402e59141002ac02e590c1001a4021d51810019c021d5101001f001d95101001e801d95081002cc032a4cc10000000fc100a9832040000001f040261cdc1001e402e58d41001dc02e58cc101500875360404c021d4d01011008753204006600765360400640076532040000009f04032d8901001a002e589410019802e588c1004008752604000000af04021d490101600765260405001d94901012007652204006e006432504006c006432304006a0064321040068005432304006600543210403c02e585c100d00b9613040000002f0401d9448101d00432170406c010c85410190043213040000006f0402e581410140043203040400188400100e0052102040300108408100a00421000402000c8410100600321020401000c8400100000033c100000bf040000008f0400001fc1 0x4023c07654380400ef0cba7280402770cb972804013c0cb75280401fd0a875280401f20cb64280401f9087542804022e07654280401320cb73280401ea0cb63280401f1087532804022607653280401ed0a875180401e20cb64180401e908754180401e708753180401e50d875080401e30a875080401e108754080401bf08753080401bd08752080401f207652080401b908751080401ee07651080402280cb21080402260a721080402240872108040222096210804022007621080401fe0a521080401fc08521080401fa07521080401f808421080401f607421080401f406421080401f205421080401f00a321080401ee09321080401ec08321080401ea07321080401e806321080401e6053210804006200fedc504006000edcb70407803b72d4101c00edcb30406803b729c101800edca50404403b2e90100f00dcba4040340372e80101000edc950403803b724c1006c40372e501006ac0372a541006a40372a4410026000819401a51a900cba90040000005f0403b72141003c4036a6101003bc02ea60010019c032e9c01003b803a61d41003b003661cc1003a802e61d41003e403b2d881003dc0372d901003d4032e9941004f003ee5941004e803ae5941004e003ae58c1005a0032a59c100598032a594100590032a58c1004c002ea59c10050e500cb865040640326184101712a) (cond (Nat.blt j 3) 0x100ab4c8ee61d8241008b3b72d4241008abb72d024100ddfee59024100dd7ae59024100dcfae58824100dc6e594824100dbee590824100db6e58c824100e832d0c824100dfae50c824100df2dd0c824100dea5d0c824100de2590c824100ddbd50c824100dd3150c824100dcad50c824100dc1950c8241007abb72c424100cdfee58424100cd7ae58424100786ea58424100984ade61d8424100cbee594424100cb6e590424100caee58c424100cfc3b2e620100cf4372e620100aa03b6a620100ce43b2e5e0100cdc372e5e0100ad83fb2da0100ad03f72da010069c32ea160100cbc32e61601007d0372dd6010068432e9d60100ca432e5d60100ac43b61d60100abc3721d60100ab478032e1d60100aac36a1d60100aa432a1d601008bc3b619601008b437219601008ac36a19601008a432a1960100bd432e6120100bcc32e5d201009c83b2d9201009c0372d920100bb432e55201009d4361d5201009cc2a1d5201009a032d95201004ec32ea0e0100b8c32e60e01004dc32e9ce0100afc32e5ce01008f8372d8e0100aec32e54e01005d832e14e01008902a614e01005f032dd4e01008f43e1d4e01008ec3a1d4e01008e4361d4e01008dc321d4e01008d42a1d4e01008a832d94e01003f432e90e0100a9432e50e01005a832dd0e010088832d90e01008a421d50e01006bc21950e01 (cond (Nat.blt j 4) 0x1013a3ad50ca410139a6150ca4101392dd50ca410138a5d50ca41013839950ca41012fad950ca4100ce3fb72c641012dccdbb72a464100cd3b725864101287fae58641012c7b2a5864100cbbb71d864100debfadd864100ea3b25d864100e9bae5d864100e97b21d864100e8eea1d864100e84fdee61d864100c83b72d4641011b7ee594641011afae59464100bdeea59464100be3fb71064100bdbb72d064100bd3b7250641011cfb2a50641005cfae1d064100f8ee61d0641010efee590641010e7ae59064100b96ea59064100d8ae619064100d8cee661d90641010c6e595064100ed6e61cc641010b7ee58c641010afae58c64100ce4ebe61d8c6410109ee594c64100adbb72c864100ad3b724864100e9ee61c864100ac3b718864100ff7ee58864100fefae58864100a9eea58864100c92e618864100c944a6e1d8864100c8cde661d88641009feea54864100fbee594864100fb6e590864100dc661cc8641009dae98c864100f9ee58c864100febf90c864100fe3ed0c864100fdbad0c864100fd32d0c864100fcae90c864100fc2e50c864100fbadd0c864100fb25d0c864100fabd90c864100fa3990c864100f9ad90c864100f93d50c864100f8b950c864100f82d50c864100efa950c864100ef2550c864100ee9d50c864100ee1950c8641008cbfb72c24100ec48c3b72a4241 0x1017dfb2a59641011d3fb72d241011cbfb725241017c51c3b72a5241011bbfb719241011b3b7259241016e7fae59241016dfb6e592410179fb2a5924101193b71d9241012c3fadd9241012fbb65d9241012f3b25d9241012ebae5d9241012e7b61d9241012dfb21d9241012d4ae7ae1d9241012cf6a1d9241012c6ea1d9241012bd497661d9241012b548ee61d9241010b3b72d5241010abb7255241015dfee595241015d7ae59524101086ea5952410108bfb72ce41011fd3d6e61d8e4100ffbb7254e4100ff3fb72ca41015ecfebb72a4a4100fe3b7258a4101597fae58a410158fb6e58a41015cfb2a58a4100fb7aea58a4100fbbb71d8a41011abae5d8a41011a7b61d8a410119fb21d8a41011949a7ae1d8a410118eea1d8a41011852dee61d8a4100f83b72d4a4100efbb7254a41014f7b2a54a4100eebb7214a410149fae594a4100edbb72d0a41012a6e61d0a4101487ae590a41010b2e6190a41010b528e61d90a4100eb3b728ca41013e7ee58ca41013dfae58ca41010951ee61d8ca4100e86ea54ca4100dfae994ca41013bee594ca4101488dfbb710ca4101483fad0ca41013fb72d0ca41013f13e72a50ca41013eae9d0ca41013e2e5d0ca41013d87d6e1d0ca41013d3f990ca41013cbed90ca41013c3ad90ca41013bb6d90ca41013b0d92e990ca41013a92d6e590ca41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x101cb90cad46c101696a5ad06c1018950a61dad06c101686a56d06c101bc6596d06c101bbe592d06c1015eea4ed06c101bae58ed06c1015dea4ad06c101b9e58ad06c101b96596c86c101b8e592c86c101b8658ec86c1017be1daa46c10198e1d2586c1019861ce586c101bb90ca586c101bb10c9d86c101ab109d9468101aa8c9d9468101b990c9946c101b910c9886c101afea5b2c2c1016ee1db2c2c101af90cb2c2c1016dceee1dad02c101a96596d02c101a8e586d02c101a86592c42c1019fe58ac42c101ac90cac42c101ab996c8428101ab252c8428101aa9d2c8428101aa192c842810168e1daa42c101a921648428101a89d648428101a8152484281019f9ce484281019f14e484281019f10c9d82c1018f0c9d94281019d94dc84281019d10dc84281019d10c9842c1019c151884281019b94d884281019b10d884281019b10c9442c1019a10d48428101998c948428101991998c908428101383fb725a41018b7fb6e5a41018f7fb2a5a41018ed2ebb72a5a41012d7faea5a41012dbfb71da41012d3b729da41014c12cbb725da41014bbfae5da41014b3b6e5da41014ad2b3b721da41014a4cb7fae1da410149ccafb6e1da4101497b6a1da410148faea1da41014855dffa61da41013fd5d7ee61da41013f55cfae61da41013ed5c76e61da41011ebfb72d6410179ffae59641 (cond (Nat.blt j 7) 0x17e687cb63a0407e4a5cb63a0407e295cb63a0407e085cb63a0407be75cb63a0407bc74cb63a040060d6a72d4e8101e9e61ed8ec101e9661ed0ec101aaea5ad0ec101cad4be1dad0ec101a9ea56d0ec101a92996d0ec101fd6596d0ec101fce5ad50e8101c85dde1da50ec101dd61e590e8101ffea5b2cac101bee1db2cac101feea572cac101fe6a532cac101fdea4f2cac101fe290f2cac101fd990f2cac101fd150f2cac101dd1fbea72d8a8101dca9f2d8a8101dc25f2d8a8101dba1f2d8a8101db2972d8a8101daa572d8a8101da2172d8a8101d99d72d8a8101d92132d8a8101d8a8f2d8a8101d820f2d8a8101cf9cf2d8a8101cf1ee90f2d8a8101acd2de1dae4ac101ed990ee4ac101c9661ed8ac101ec990ed8ac101dee592d4ac101de658ed4ac101eb190ed4ac101bee61ed0ac101a8d29e1dad0ac1017fea56d0ac101dbe58ed0ac1019f61daa4ac101e81d0ea4ac101df950ea4ac101df210e98ac101de9d0e98ac101de150e98ac101dd90ea58a8101dd10e994a8101b8e1d258ac101dc210e58ac101db9d0e58ac101db150e58ac101995aee1da50ac101ae61e590a8101d9950dd8ac101c99d910dd94a8101cfea5b2c6c1018ee1db2c6c101ceea572c6c101ce6a532c6c101cdea4b2c6c101ce10cb2c6c1016bea52d46c101bfe592d46c1016aea4ad46c101bee58ad46c1 0x10018ecd8ecb6a040063a8186297ecb6a040063a0186187ecb6a040060fea1f6dac100183d062ce61f6dac10018e2a9dcb6a04006382a372da810018bea7dcb6a040062f0183587dcb6a040060ce1f729a8100183187dc96a040060be1f6a5a810018b4060b0192fa97cb6b040062c8182ba87cb6b040062c01829061fe61f2dac101ea373add6810018b5a8d875a04006496a5b2d6c10018a80648ea72d96810018a6a8cb65a040062929f2d96810018a297cb65a040063a6e5bf92c101de3b73ed2c10018f7ca9fb4b0400638ee5bed2c10018e1b96f54b040770dc9eb4b040063bf2a7ad2c101db371f992c1017b6e1f992c101da372f952c101d9b727952c10018e5ca9e54b040062c6e5b952c101d8373ae52810018bfa96cb4b0407bb876cb4b040062eea572d2c10018b9a96c54b040060f018b7a9cb64a040060eaa32d9281001838a7cb64a040060da5f2d928100183487cb64a040060ca972d928100183085cb64a040060b9d72d92810018a7a9cb54a04006296a719528101bfea5ae92c101fd661ed92c101df61daa52c101bf372790ec101beb72390ec1015eee1f90ec1001865b96e43b0406f4dc5e43b040771876cb3b040061c6a5b10ec100187387cb93a040061c5d72e4e8101cda172dce8101fb81869a9cb63a0407eca8cb63a0407eaa7cb63a0407e897cb63a040)) (cond (Nat.blt j 9) 0x4207919f5af1b1125369061004896a2e5f992c13670c0124063ec48019f90693fc64196e66c6640a974380570feb98807ae5d4e4146fb97eb4b07ae5086410a97528058d85a8c975a0554373ed85a942a042a590e01060ad6ec5003e83d92e018265f84686fa7dbe15859643a059f56e50dd49d902815d49d906810a85208042a5cca010608e17258a81eb973090697258a810fdc85804a3efcadb98a04321cc2016ffa87b43b0400ed06390193762b00b7647058b18d113e44683f80c7643805d00feb94043f72a2010fdca580439818fe0a87438042a14ca015a22803ad91415fd1bf0a8732806e5cc8641327641a069725ce81eb6410904294c8201327410a0400bd0fdc988041f81d03fa616010fdc75806616d0ec175c943a057c03c8006183b73faec10019bfdcafe9b040060f3b73ee6c10019bbdcafb9b040066e41838dcaeb9b040060db73b6e6810019b9060d373b2e6810019b7daecb9a0400a7edfc98a040060bb72bae2c100182cdcae98b0400a1daec98a040060a373ae6281001826dcae97b0400609373ae5e810018a0b97fe6b04006083b73edac100187ce97fb6b040061eb25fedac100187987feb6a0407f8dc9eb6b040065df2a7adac101fd3723adac101fcb71fadac100186ed97eb6b040061b325fadac100186bd87eb6b040061a721fadac1001867062f661fadac1 (cond (Nat.blt j 10) 0x40064e92fc2db2b6e5e8175a943a05ecc329d4a0187a943a048b42ac38018b10c87328042b51f82c004097a5101a3f062dc183d067a4285d4e50ac1060881b05f018be0b646e0a463e1e60766ea0a9653804183152100d195d05060801a8197d17a062f02d11b11c8288329d4e013e375a964a058a0182a0a9654805bbc0178243fae5e01068ed5e55bc193677d064b02f01a23753962b05d6590e81eb6532905be99c94a94996c9ef01a70062810d10c0193b75c963a04186b0ba5bf52f2c2150c2010c76108047bdd0aa76f0a25f77a1005c05b02d51a11b018818b6062d018b0062b15d1e440325d48100c97540500b5383801b429930a75364ea16c072a3c762a04cd500a8543804490800c9850041ed1a68f21ca816620c7a07d02950c2010a3421016987007643004187d0c87438054f00985b64b06e6150a41eb6421904187c005844f4fb975329042a5d52010a443746b4fd4ad73f061acc9d4dd90a8163c536853962b0460750fdca38041828f25ca810a8530807ae5c86413ef010a01a54d890ca853804032a0c0185a964a0440c85438050c8196801edded44c50c41ac3f720e014e24220a400ca83204af60ea58a81060f18b80064984ac906466f3457b30a97538044b0198283ae5d5241b97e54b05ef19e00159cc19b7231d4c8641532641b054c9d86c106f5ee5a47807b566d 0x41a627363200c7632804406ba9616912f1f5061ec4f1fcc1aaa4293daac6bc4f8581d72d0e81230feb431904000632130418ff43d00763240418a02fa068f1cc001f14058c4a47bc1875069f418ad06abc1a271367ed0065321057d0a06bd81d8c42010c18fb063e52b56dd6842d85c5fe43fcbf617258e816e2426007b4c13f1251eb061c41a795f7132062a42c93947064a42cc025d48415b800c9650043f7196013386f0feb621905b8c1f5d4f18ac11a012f0061390ff1e5061ac1a730e0b753219042f54c9886c16631e712c6eb0fdc538059814f1d8a81018e95d93d12f018327e81c1b41a68061982c078019220fa732961b054ca586c14b00873208041833063f65320907ae7d96c1012d9f893f18d0192206290ff01a01866720eb9f64b04006b7f67e0064065e5c06a8819200628818f4061e9bf0e069f96c81e4019084c1eb63219041908e9ad9bf83fe5d7992c11f5065a084a713513b79f9c329d0e01561ea5928174a962a041bd2c8392171d0e8185c742a04214c8201063851ac4775001a780e80e91ae22e27c061b0029509010f1062f51a5d4a586c1772006b4f063cc1aa0069d418e7061d5e5decc3c81a6d061ad9067dd9b53bd3afae50c6410ae2b4370062e1aa880e40e51aa0bb061a018ba752941b0549d8c681660eb94109059de97250e81759632a043a4c9904281)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x729fadac106506633a1a117f017d54ec2983b01867009801a67069d818a67b40f5063901aec06cd4f1e5d4c8641138137009761305b99af9c90183e1e01c486614c86410dc853805ac9da217259281008e818be069c1db019c9175187d90201a271ec2803721941283725d60106188fe07e05c912b43287a02839325bad2c1665975b43b04b060b9ba80069ac5c018f1062601b4c84c94de45dce0658c2060fc6ddec56c539c4fc5bd92bf0018f06b85a647613e16e60ac00233067b01a6916e765060060b4197d383fb262011ee2019ff1e4ec962190479c3725d201060e8fc07c05a892ac320778632b41b0617190e816e2dc6fb4b06172d0e81762001a611660639e97258e81745b00294c9010fec8580419361e8060c86f86a9e916912e84c8589bb0ac832190e0176f008988885ac1b41945e04f84fc8901a3e0638818aa00a9756041ab154196b0a95328056c11258a1cd802594d4165a08516a36d6c6d42c40065a01a21a5c763a04037219011621a277c57c4b213613a7682aa0043c196531e1711371fd068d44e818bb13856567b1b7461feb63290561382ee36212e064b06804a0aa3fad90641007f0c0658897226c5b84d07e818b813516106b801abe00763200418e1062e44e01a6532573953932314475c962a044a458419281b2071feb63190401f820193e06af018b6 (cond (Nat.blt j 13) 0x44b93d0280c9504281001bbf7f6060e01836ca6e54b05ca9906814e2caeb54a05ce990a81feb51090449d69c0065cb2bad928152b0dca43807b299464147b004065d01928060abfad94641eb6f54b04196c526001833feb654904196c06588cf86d038007335b512007b4fb064ac18f70fc06d8419650fb064bc40fd141873009754104196a001ae315cc56cc3f81e53e419290fa06cfc19630f9064b7ae7d52c10fafeb954904186f0a9543804006afc1bcaccc7e506ea889cd0dca52804372952010dca53804182200a65300402a54c81065805065e0371d4e011a70f0331eca641905ca1fd94e990a811b37b9001ab30662aa1fe00dca840418b50feca88042ddee837298e01eca621904372a160106aa1ee5f0aa3793690fec75804371d4a012c458025d90c1eca76490579de7000af0ba06cd47d0298bd8bf8b087410804371d6a58a810fe6fa4e0009ec192dcaeb97a0462f64e085a743a045ec3b65d2d86c15361c0753a62b045cd5eca761904007c2ec006410304183ffeb6109045bd2e01b620dc7438052d7b1d042410f285a943a04e008532404ba819a252a741a040064f81d9042011ae0dc7328046abfad04241c7eb93a045da4cad06c1065ee16a4ca81007f4875a963a0430159c1a7f063ac18771e30dca7580461c3fb29601caeb98a05bb17812985f8bb9eb029d90e01 0x5b848a01b7b061ac19ab52d1fa66517d2214bf066f54ea1ca81853b62b042cb2bae168101006784cd41c6706f9c6068ec2dc196b06a841aa306e3446332f51794b1a73b62b05cc8eba7a04007190372a12010b30659cc068dc1be308731080419bc330069202d53b8210c42010694ef0f62c196b069ec1a7d22c1a71e206fb94e421d0c201067a85c9f917f93c0be82a1606583cb52a06d950c641feb5219046ff29bad6c1061801a40069841a3f5f306fc518dbb46e7b2994a41060a1ce99468156700cb81a720dca838060ea5ca81065a01b330a60aa069d81bbc007532505cdc591bf46703a8029d4c4100a9750042d3b294ca411b70a507a6e400a6542046c979c1a23003a81934069a81a700ad0e9eca76290402e5c8c1068d028458214e98ac1469753b62b051d83ac1a2e0fec83807fadc8641c8eb75a04012f060d018320bc06c8cc801e41a8032a15010672730dca828041e01e470b80a6075123068b8fc8f88fb01ec1f00329d581261eca7609041f16c02bc19aa122066b018625b8eb7f64b042a32badd681752b61b040069fc1809b01ba0067b019e206c005321107b294864100a8521041bac067fd82ab0b6caeb65a043729ca010dca738043729d201b653219045d9ff0f00ba647041839060b47dd02019a506687b29952417b800a754105ce994a8172a651a07297ad2c1)) (cond (Nat.blt j 15) 0x13f1065dc3fb29e01962cb1b07b27ed2c13acd7ec96a0419bb23b7ee628100cdc48c19b7063e48f4371d420163a12c06d94cc819ba066a0ff018647e05e04ac388a91e86880066d4cd44845c40371d4810dc7548041b6232f066dc19e9063bc19a506fec1a3b42142923422b2418eb5ed36b065cd5e599dffc7f43fb5d6014a175d0e81d7eb94a0400ef32f06f8ea371d681066b83e85a8371d460112306cf0ca419b10678c18e9065fc6d06fc1c3a4fb4e3128461759631a046b91c04068d0fe9088890361d0e010638d794a3ef065ad5c58fdfdc7d4b85dc43a0403290ff0f5065ec19a9067cc1bed063ac8bcfbc18376b900b9413043fb6a2011f7732941b07b6a5924106abc361cca0185da92a0763ae5e810fed858040376083804802ec9b43b03320002f82ec1a2d5e10638c1a270bc0019fe067809c018ee17c068a25d6d92c100dc83bc1abc06ad88066b81983c03b01b7906fc019c1c04d44ec6b81c294e64be2670dc8318043720c20106a91aa1fba0e594681839610a042d03f4dfbfb29da4106883a752a0419ea076001ab5071d4187506b8c1ab916a06afcdb403b2a141067c819b4065f04b94d8a0f1054310805fd5ba48b88c1d9c832f32d12c065dd0e9d868153a762a04c8773fa62810a90b9a5c864a0429f2ba5d6812202f4126fb64309040067a81ab6065d049b6bae6281 (cond (Nat.blt j 16) 0x436990e01233071fcf9d31af1ab064754cb1b041a01aee06af84e8019508c16ef0096544045a019f6da6eb5b044fc0624067d81c7800b64150418eb063bc02d440c100b6103059fdba4c9d9028106ae8313c532610b0418ed2a9010801aec06bb98b829cfe018b806390dd8d85088c33c061a0d067c0e0e9074a018ea1e2063881c72063d8900ba97006e5d4c641ba75319046f02064e59f4cf419e178e35736f1428403fc32c97cb43a0451e854db773fae68107e222da7eb6b04062607f3f0062c018bc36e3393fa101d202a60c19bc061b99e01f089d0786de9f2d0e81440062e8a90db0cdcfe00372a081060f40190c50106790010c40c10bc062d5d4f2c6c14d80dc9658046c0d8e9cf2c6c1074288021cf2c6c1874cb1b04cb8cd00173067d86c81a2c064c819e80698019fe3ee0eca8580616a58e8117d23e06bf8984be0906edaeb97a04369d0e010da73280518dcca582c1732910b0419310738002e44041274066a019b4a74cb1b04ca80064f818381437258e01964cb1b065872c2c12e967d001b3c330fed961904187f0668c36590e0167a001b64125365131071ad213b066dccc47b01bf900ca753057590070a03b818fc063e93988f03f4032a5041345d84f818ef5ef75a632a041d8c82010d7632804186e129b2d0e814bb0dca6580401e4062cc19af06db1f9418ed6333f3 0x13891d946806da8ee0310284a882068f82b01aa8434420278065880201ceb06fa4d19846706da401d4c4416a6064c0193c6f80730659843fe06a98047b075fc61a3073a41be72c4591941b37074e419a56a5064bc037261010a606a902dc1a3a6f607187cb43a0400c18bc5019687818ea0b70b50a4470065a81af80076530040073881a26062e81fc1a620a0064f08d019346dc075310804294c42010c18e60b36660b16cbc89edafb9b044001ce006efbb6d9064126c67b064941d6b067ec1cbd0688419313e3062d4193722f58c43b072a470eda758043fb6960100dca5206972d0e812e66e90648c1a2da7dc96a042a40064ac1cb91273eb064bfb25906410a8642806a3725a81da8eb6b041a89ac0072c819f6062a81bc1a3207006498ee0b064a00190c581069cc0372a1810e44621be100194c4810853108047c18d040688856be566001ca1072b419f11819231402194c811ee064cbb6a506410da96580400699c1ba9238075849a81963072a419ed063f4ebc18a10648c7ecb068a4025904c10096415041ca9072fc8812067ed8a58b41e036a50e0118980df4c9d84281065ac025840c1074eda910905a732a91b048e858da07006b001c81d39061e5e06885f0fa0073211041d2e066f818f43a6063e87c8da801d90c8162d072842d9042942b0075321045a29932c6c1521532c6c1))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x13c4f52ec19a14334b77c1aef4bf23b071b81f419b11276aea14ca4107590c886c01d3a071d5a070b0aedbd819b4076430804197d0a4074acec8806ffe60ed4ac12e9932cac1067a65932cac10ae06fd92d2e5d50a414290be06dac4ec01950cc177e0af1a4067902c20e994a81001cbf4b40b6481c242b36b206589b88196c065e10a818fc065f89d8298197607498025d91c13f530a1e406d9c1a2597cb54a069f2d52812c3a908c2e04d4ae42e40065e83102901a74064985134181d80065d51063dc1bc19a30f9065cd0941ae14b122d3068c1c68341bff2ae6bd0659c1979271065c41e01cff074841d25062a41be9066fc1d908201375074e01b322f44a84ac141bf283a642a042841a710648e50ac42c113083a942a041c404aa3a1975cb4b042acffcfaee9cc86410dc9738046e0fe42ba9d72d2c112a2ae0da7538042b4006fb8be019ba0bb0018eb063065dc50ed0659cfe4196d075069cc1969069e51ec196b072dc1b271230a8643804187c065891d81bbc537410a041ab3066c43614c2014a23671fe06fa82dc19b60128c18e7065a41c41a6f068073bc1da7075f41a33068b46070841a754770dc985804192a065981cb206c881aaa0fe37b6836190e010d8532805190193c4703e83e306ab9bf048d1f8c819c81938fecb109047d8006388196406c069a8193e073b01bea279 (cond (Nat.blt j 19) 0x4cf51b419bd00a9632049c82fc193e0b6067a85810066c01d3e0e0730074067b98a01c2600962110419ef071ed0066fd0bc1d673f82fd4b1071942a5bcc19a3723066b5b2b70e7075941b7d26b4f74e31e91790fd12e07111d068959dc3ac1c33070bdd532cac1a74c92b041ba722479eec3b07841a210ed22a0018c1c360888c1b41881ba6069900066ec1908c090e506606ad40075881b81c600a44e02ce3c19b430fccbe1bb8197e6fe066a1ca819e8064e02c019e407213a466066e8ac82e419b6075825b2d52811306258f2cac106ac818436a58e01062542b10b041bb2965cb4b04dcc43b2075d41be906dcccc594ec42c14b816e0f20b006673a942a053e47e8043e42e065209981f93a86a01afa0138c49c3dc1b6b067f41d77070c418f5002064066a0193c43813912706bc93880074dc18c1c350792e4064b419af2a70b70669c64b30748508c18bf06ffc19f507f07a08193b43712607e00192c0a4066e01984b81d36062070d01e054b206db019ae0b6422062f81bfe067d0eac1c2e067e90a8b8c1f92d03fb66201079ed964190697658e81013801c790e2781c302bf6fa066e019280a0066d01884a819a4436066a8a882c819a2066981d3206bc93888f9d101d703a7ba753290418ed067bc827e0ef06fe69d32cac14300e50f71622e60e6012f419a30649419a70af 0x1254f04ecb410905c181d41b2376306fdc032d454106ac01c0000b4315054cad06c196cb43a065b2d4e8157f062ec1aa966300021cc9010718c1b6953947306dc41d3e684f92a478c6ecf13f0c5c499cb0018bc57206fb81af2014d402a5c88172a631a069b254e81a6c943a0418b5dc9fe5b055e1ca550681fe54109040a7c943a069f254e81573062bc1a7b0096541041be0001b63074c1cec19f906bec62e147b1f206bb46b698f2c6c11300da632804584773a641a040076ad3f41c61078c45bccec1929064ac1a3b6b3737761071a418fd067f41e55dd8dd82bb070d5f00b4103051d84ac1ae81a8330feb42190698b2c6c14e4da6eb4b043fb60e0183da62a040065981d6e075c02f819e80678839c19f24740a016807c071b82c8f601ca4141a34071a01c6208f941ba606e894813b13e07c81bc0065942f419f107f167101a330718da85873707b067d419e16528c1b2b62f070b41d6f420325071b42c51cc19e70632bf0ef068b41c3b070dc543b17d4eb4f71a10651250f3136eda621905f22d2bb754a62b041baf0667e30f41e9068a43d48c800e4734078067c819be592801b2862c070a86065882e819ee07c1642d4067d01d6c071a82b93a956193fd32247006790af03b019e04c33e12b7068a8ae41c34874cb2b0474371324e712117d001e819bc511f81b26261f258e81)) (cond (Nat.blt j 21) 0x4f981abf07acc1b630b8072ac1ca1070e41c0b852c56b41c3f0096530041936077d0706b88193e0ea0076520056c41881b37069ac1e6eeda954904d20182a7be072f8186a072e07b2546d02c1a7cb53a05caa546812bf016b82c41eb64aa070e10d97f88d01b320699836a5c6010da9538054cad02c17b56a500975110436a4ca01072b4ca594681651b40b0405a60e00a900da97407b69d92411ac22a4e73f187a963a046e92cc021cc88166e00853260403725d01daec97a041cb3ec96549052b1098bf91e99d01c6a0100063203041ea4574075e41fc187406be018b6062f18cb2c2c1962cb0b057a97b02c216a58a81421072b51d529c1c652f975dc63a059b83b5d4a01fb6320907b5fedac1001e7c56c06e995d92c01bae075ec1dc1de4077b81dec070b05b41dea4b706cc81ae606b901ae27c021d09015e95bf071fd5c42a58ca01102b05e53916e87f87d81dba17a1aca7c963a04a84ab8ba6cb54a04506bc8057306ea41d76076fc032590c10a0c96e54b041aef06284d82506d42c1632b50b047bfb1bd52c1da9e54b0769fb1ac172a941a046849dd8c40070c81df406de15a08e928849c1b74072881e3b069076d81881e6e06be81af64621910845b2063b81ab606ff002fb27f076f4019504c1001c2f06643f06fb41da3b9532190402594d01077bc01d8c881077a94e01cb2 (cond (Nat.blt j 22) 0x1074d958dba214a506c1180077ed8981bfa1a51ad076981bb472400cb74405c857cc1ba506ae4193b00b74030418262a41b622c1b7622078e81ca8532740b054f846ef6f33fb0dc8528041d30852961b040072f01e3607c9002dd8c013f1732b40b061658ca8153a074b54a0183b474527310a04a017dc1ba90798c1eff28193f27d6f70769836a5ce010da9758041c27009753104f8d7d9be01bf006fb8dbc36a54a0106ddc1aab00fecb50419362666e86b43e83ac47006a074a01cf2060894a58c681529310a058c6d02c1017c8193017906ff05c41d72079f81ef60f14ea078e81b3a0065436041b7f6f5078cc02a595011b33ed56830ea41ecead1ac2b89bdfd0f881c626ba6be6b606dc019262c252d226077c57b819cda805eb075bc1ef352e2700073203046d8193e070f8590186427400eda85065cad02c1064e0036a148185a972a076bb25681073e43694ca0152a961a05acccd00077d89a459d49499c7e54b81c3606f901934064f8a881bf4001b736e306dc4288206edd6e5afc9a005e45e0079914a41d6406dc9b881ee83f106d901a78dcbfe4b064cad02c17f47f006bd8fd19db25b90ec1da9e43b064c6d02c153f06fb56f61ea4ca8133807398189caa4c681073b41c73434a75b43b052fc369d4a013a61ef001d7d078a002d950410ac06f9d6dcccc1bef076f01ebd 0x4fa41d770f3101d7f4e5001c7c5ab32a720066b9c8b73fae281173071dc00749add790ec10c19ab6ffdcfeb7a053e0f98027d5ef0af3e5a75c43b05085c98dd018760ac47a0aa001e3c66306306fe55941f6b06fd576a906ecc1cf73ae0679c1ea906f9c7301cb3832940b041cfa07ab81afa301db2461065f01eec074b81cea073a14e4021cc98153d181e666630658c1d6d073ac42e50c2ec2062ac80019345b64e8067a0063f06fc53065e41ce5065841ce766100dca8004b881ea406f8802e500c1074a54ca502c153307aa01f646a206eb01cf40a8066f81af4181d62075801868759641a042b80072c81e6a0aa0b40ac36a1302742622e6261067894c9ca594681073d4063806fa8c07a901f6067e06ea01cf00a4066e81af000b6413041bbb00b6403041da6435065c01a2e06e881def0779c19b606599cd1ef88e0fe08d56b01d62566577a72b41b065cad06c1973b41b058d4d8cbf0ec48fea16d0ac12b6075995814e50841d28531b40b054c5902c197cb53a042801cb90dc9728049a08d48d8ae80631076bc1c236251b006eb55e41e61072c46c94c9d82c1001bff5f7066adca43a1cca0156d001e2262d1b4070dc1dad076946b01e6f241f312ac3ff071fdbdc1bad0658ca2ad1bf0feda38048d06fc036e8c816296f7a32b41b041e60072b959c0294c9811dccad06c1))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x41f0307cf01d7e074e81d01c96b84a019ba076f81d3c0fd729641a044ac29018fb0a35e1001ebb6b007ee13841c620a406da018e61437258a01078072cc1efb07907eb41c33642b40b041bfa0b842f53e859642a056d01de15bb001ea507addab01c3e0a0067981dfc066c81d4036e60011e9072bc2ac1c615ad07ecdbc41bfb074fcfd92a83b41be306d8c18b307bc4cb81ef7075070bc192100dcb45041aba070f81bf64bb06ed01e2a066981a2e07ae81a01fd64b406ef001cc85415ec32e0e02750a6070e50a819f70097535041cfc0e10648819ea067e81e735fe5ab62e32a961a0419f3072fc3728ca0107aa72badce81a3c961a0419ee3a7fec76490403b25dc1283876ba5ce81dae975a0419f40da3108042f0ca401cc40c147985d972a065c6d02c10eca528041daf52a971a0402fd22fa8d975a069765ca815b6076a61725ce810740790129818ab4747770862f922b2a122c677074d56d9e8c19b75a80769d3bd68d3c01c7f0679c18a75fb17f0728c06745a4473066c819685ea4f657e066e06071f019badcfebaa053d2e9f90ec10ca7328040670079ed681c8928418a677214da15dc1c7a42fb97e43b0402e5cd4132e5f4428072a01ca0071f21f24ca81079d19bc1d793eb682a01da157b4e83ee0ea061fc19af2a70fd01bf81ee8077c9db90ed3f019ae2f20d9ba1ea58a81 (cond (Nat.blt j 25) 0x4031904c11c1bab32324ef806f86f427f074881966066a97d81d2c07bdc19ec07ff01da67720658019b24e133656b47477a076a01c6e066e81d603bed9442410dc654805a8006f56f1749f01cff76306594c7270658c19a75f307fe41fe8070f535fb33667f6fb06384f0dc6438059072c2c12fd3b80d7fc9a58da5d32c6c1001feb642cb0b0419602dce5946810ed9758055e81db6424754961b041dad075f4b8419af00c6544059472c2c101b99bf019b207fb81db80064215058a0365906011818ae5f4ed9fb6b041def97dc43a043b65ca0144007fa13c5ae01b36330070f01934067d1ae8c73207ef81f321e3071b9cc07c85a01ca0077d01d785ee16416f1a717b06fe803ed91416f516b75dc43a045a006e1249a01ceb72f00dc982041fe44ed07be01d7c271181b241bf47e5ff5ea6b22755fd077b89a01bf806fd8193cc96fb4b041c7f062d4cac36f187dc43a058e01ce6009bc7dc7d96eb4b0406bb074fc1f6707bc48e81fbf081ca3065d4add78d7d806ba074f81ef0261073908e418fc5b35f45f57365e207088007ef53981c677b70a9078941b6d067bc19bb4b4063ac3dc1bed07e2c7cca078e440b40ad33926b1642e10639f65b90ec16b6a5d962a041d73077954b806b207ee938c1c640a606da818e81c4078d81ef8070d81d81ec1d2207107bf9be01c22075a83f81a34 0x4467507e881ce66ac07a981ea8077c81dba07f898b99819cc1e6452e0cba53c8ba0585a901a6e47c069821f250e816b7074fc00c1fa007391107c0a0e16b4ba1db81c6c001aaf06a9de841d3d6b50e7069cc007ce4f07ac01e7e52d07a9028364af0cec8ce9cc0207780c80183c159b19bdb901ba8671673065b99d40076d42835071e41c77067ac1cf9065cd8a99adeedeb5dc41d3b6b30e5576001f3772c4ad341eae079f01ea20a0d02823079e019fc67e067e99e81a3a07bdc325906010c96438051d01d7a006431104db01c75071c419756af06fe53c140096515041d60074d88c8196e0e80c96548041f2a87c964a058a01e32073a019fe664b97f64b05caa58681076e12d2a36e5e814337a9ec7f64b046c91e03b1d4a0133601c901e760a0a0aac1d38074b81f2306472247e32c3a400eda84041d35074ac1efe6f76fb071ec1b75068cc1803076c5ddcc066f4014c84c1078c8d812c419624b001c85bf4aa01d2b065bc19b35ff06976f1c1ffb0a0941c69627060adc9c18ed348070dc2f41e2917ed908241093a43bd6b01b03901de80d0d94077801db02f4067881d682806fb0670a08ce32162b63e662fb641090406fd6f9623063a4a901d27065ac19af5fb06576b0a085a9ca08c2ff62963c6602c06fc6a624cf560609837260e0107ffe0ca586c10b6078881fed2700e9066)) (cond (Nat.blt j 27) 0x10a0fc1e370a0f41eef595c8287b07895fe403ad9001068c01d3e3019b837909080ea8ee0ead4c5fb807710a1e41e23068bc1d3d066dc1e21072e51e59cddcd3bc1f76701a3d00a9752041d7a52fb97421905facea2169d0a8137607a893f51e13dc65221d2fdfc0076d078e42837601ee9415b01a390a1d48077fdf9403ad9101072d81cb4068a81d38066c99b81dfc18dcc03ae51012694fa473073fc02e508c10a0e97b19cd4a41e7e7e65e1474075d36badd6814f20da5438053f1fa92e40666074bc1d71066ad6f93e41e7b4fa001f6176626907bb110a1b99fc1cb200eb641041cfb5f566f7199c1d6fda9eb6b07727f9ac16a856b34da81c7b0f5eb97419059c9aa407634bf07dcc1e2d07b9cc07af445600a1a55c81a2d078cc1f53dc1faf073d4266f079d53d02d53ccf9c61e90718c19773684f901d801e3207eb81cf40a1a02837006431505d852e41d7707d881f64281ebb00edba4054f42a99957b8400dca760469d2f56fd5b36a7ad2c1071e0073b077e598860a70a18f69fa5ac136200e9643059e41c755685284b9371dc7fe6b041a7c00fe645043c81c6f0f100288283e56707ab1707ae01eb407a994d4906df88e5e98867015ce12d0d88ee9aa3fb659241068b41c35072eddbc88036594e011bc532640b041c6d0799c1dff5626614b30052350a0e81f9307ad01ea2531 (cond (Nat.blt j 28) 0x10720da9728040077fc1f81a7f07685946c42c1651b50b058f41d75074cc1ba50b2c6c1060e036a50a01001e428b6073e81cf8067e81a6c060981d7a6ab101e62074a01a74077e81d7c0d8e81ac1d78379067c800f907807ca41c16b130a2d54344073e41cf7067e41a6b075e5aa83079841d27069cc1df9075efad9442410a676201eac1e296a2060c50e575217351664f5001fb57aa07cc03d90075069d828b2078f0df1ad0285ab3b6a59641eda960907b6a58641064dc9fb6b04190025d80c100eb6430599c1b85e4196e072f19ec1eb00dba52f82f01ffa079a01e3852837c069a9d2594681077bc2c407a26e567e0f26b2078b01e3e42e1343a90028a90ed06c07bf4191680720014c8541069a81f26069b0287e06fa0a8c1d2e426562427641a054d54dd906816ac67a078981e220a0e41e2862606a99de01eaa23922b2e906c9a9972d2c1078c4e9036994e014283a42f82f74ac4b94b427c066a14d0007e993f01b40079981941ef6755e439828a2141fb606e539078b14f01fe8074b846bd6bb062a01abc0c1cb6326061e01da8131dcfb98a041cb17ad01ed9ae09b4e80ec80078a41efd06227a49a85add401dd82862078e81e6206107bc995750a1f962790d9f41e34626073881ce07fc424b75e64b053d5bfc4c16f802777764f20a1f08081ce06b406b72a001ef97987754f1 0x10a3d8de81d2a074a02cd9c19c83f69d601077ff6bfb228177043d01fac60a2dc1eaf07ac41eb707ae5f1370b607d9c2b97a81c428f307de899c36a5d2011f6077f01da27ec423102838074d81d7e0d76438059e4f3b4060e4ec1f9cbfc18f107ffc1df5074941d23060a41821564edfca8a050e51850e8007ea8186d4750618d0f569807e61320b107d882a57941b028ee64ee1ba06079e94c4183a103060d828c02590d0123a23262a3e5076bc07e8101e7c0af07d8029d78d760d9cb0a1b04c01a828ec6ee2e77276e046b66c7e02fa01f8c4bc2b81f3f0a65e206958ed5b943079dd4b81837079ec1e755c1aaf6a66aa079ac1e676ba06badefccec8b86d9bb419ad539642a041eee23713271c9c3e93f007e17e50ac07cf42917814079cc282f075d44b419cecdb8d50a3a57c81ceb06ab45181d3b074c41d2f06a9c1e69079941e630a0dc1e2d7e37bd7ad11a914a160076420047bc9b96cd4ec1eecc97e54b049cc18291b26e93aa1a75c07e212a0a907ce82856f419113b00075431041e617b77b5079941ae50a3941d37078a401d50cc10a0c81aa2074b81d7a401e6e0a0a81d700dc943804cfa614c82410a1881aa60a2e08068901a222a407b985081ddb90af41d6857027526701ee5ec48b467b73a4060bdf8c4a41d3b0719d906d42c1066d14f0025d044101ed82a59460117d))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x45bc2a41af707e9c292b07ad5cb4287132606d9418372ee076ddd981d3b0c96538046bdbf81eee005b42929701eef30b07acdd841d3d064a42061c473e8001820060901d029282ca07ac9d801d3c16c6c28ec07b903ac1f7c0e35ff0a63f272256b061d1886572d0e810dc9528041aea6e107ee41eea3a16ae1725eb07cc90914a59068172d76262576422cec97419057bc07ff167581ee7142923181ead73b074dc1bc1ee90648d0acb8820ce981e293a70e607ddc2f97e82856f428e707b84bf9285cf8aa9cf1ff49d95e407fa0ab5b76aa061a807f90a48440c1eab739074d45943901f750bc5f807f3eb6fb501ee55b83508d0cdcf0bf1cf9885aa5d836bfae681078882dc07f74828e307aec1ac3881f730ba5f60a3fc1d63075841ab50eb061bc187d0778dfe41a3d5756f9061d57909e12955dc1fb00b16fa42f43d4305b6061cc04428e207ae83841f720b95f50a3f8c0b3081db0075881ab40ea6a1077881ffb5b5068f0ff8187242f01fe4380b0b2401ee10693a0078b41ff80788c5841f710b85f407b0a3f41ea75b735bfc28633fd2f8076a56adce082bf0f87328051edcd41f207a87f000da87705ed5fd42d15c5c844d01f2747d5a685dca2a061769ca815a300a7213042d56a28b2d068101fc81881ea00a0f01da2502e44e81f6a0b15ed0745b03f610de41dfc7b2241eba (cond (Nat.blt j 31) 0x1543620b0694b2c6c106bb81e3400197f12c07085300025949812a2075e41d7106cd41b2f538749653a04007abc1faf07ec5d801a2f0608d4d97981b33301877075dc02d95141fb6521905a88292407da41f75652b10b04025c8441078ac1a3b068fd94b2c6c12bd0fc6548045d01f6900fec6705fcbf99442414e7364da9e65b060f6a4a8100282b7f62860da95480654b2c6c10fb072d03fb69e0100183c201fa007e88b07b98186806bf9cea54a816770669428f2973b62b0419b0066b9cbc1a204e300dc7340403720c010a08c3725520133806c940060d912159c02a5cc810a2d803729d0107fdc1b6a5f806fb01c76839652a0428bd5a9feb6529053ec18b8060f9cea5468107b97fae54641067d81e7600b0a3d41fa906f8c1b237a507dfc1ff407fc81b3f070d58b81c71079b5dfc1b3b00fe96505ec01c6c079a81e620a0d419be2ac06ca01f3e674074c1cea58a81067bc1e7f0ca84380612a58a8107d8c507dbdc801e7906cd46e41b615ef0729daddad69d6d92c107bbbd9508641542961b059c01e6e001fa107ddd899ddc1b337a90798c282e06c841c7f078ec1a6577d571069b46d59d840020a4c800a4b4507dfc1da306be5dec1f7556f6241b377506cc5e9c1e61078e4282c06abc1aff06aed9d030a3ac1d6f078076d6e9f992c107bc17841e2c00307df41f73622777 0x418b20a45e36710a3b965d85e237f69b07fd81ffc07bd8d07cd9211e9c025949c1062ec1be96ea074fc1be5d8eca7a04296b5343b107ef04a01a81c01ab0002841f01ff929894193507d8cf0a3c41f3366e0a3ac18b162907af4192f07bcd78135155e107fcc1ff5073d4372992010a5d02965181da60678019be07ef818ac6ea06ac0025884c13c186f074ed4c4eb9a00dc832041a3e57857706dd15e81dbada9eb5b041fad3f70714a5952b10b04eb01e6e3a90002d884c106b801fb80a5e81fae0a59801d485410a6a400a1062981eea0786651375b70720732c296c072b9af01cee7352b30a4ec1cb0093f83065f040686b2075f9806b8998c006294293a07ba44d9cc0192b066d53e81d7d06ccc4001fa04fc06cd1d4f2cac100b9213041d7a0018a107c0735b206d0a4881fe506f6600a2f418a35fb07abc192107b941b051875b306e073a429670a4ac1f7f07c957dd5a8192707df41f350660618c40096540041a6606cc01b600769119c252430d5f2068d00075fdfc41cf53b94ef00187e0705af06a1b40a3fc1fe206c63d0a2e818a05f807ab018fe063d81ee200a87370403729c8100da875056b402a5d0815aa3670dca7180402a5c4810a4f802a550015e934a64972373a961a041b363a2075d827e8073b0ec13980073a53e4ddbb6a48641daeb65a041a2583da52a054f41b3a)) (cond (Nat.blt j 33) 0x16b70ac09431080436a50201074b800689c1d5e895bc0063d81a7c073901a760e80a4c818f867007c9029340a4a01f41ff407de99b0407ae81d6c00cb514053c9e57907fec1aa7081ded0689c1a250a09418f30690a2001b41b2c06ed82a40063cc1a730e50a4bc18f566d07c841e81d39066081aab3f20a08c1bb5068942a01deb06b003b41d34062d01a780e40a4b818f466c07c801d38065074e829b807431080590ec86c1077a01a22068802820063b9dedd801901c8fbc1fa45bb5743f106aa81bb83f26625be752cb1b053a41ec1fef43b77b079ec0063b81a74069b81d2e074c03817fdab4292a072063c0292c0a4802e8296f17f6200750760770730a0c028320a0d02838074d01841ffc7e306ac9df419c18a607fb01f7207dc002d485c16687818e5062e41d7bfecb2190418f6068a01a240baa65cb2b05407abc51a80af00eda740418783a1f7192813d6d01f7d06ec41aaf0a40aaa9dc65a04006adc1a2307f943b6a4e010c2981abe0a006de81ff233b0a68419fa009752304007da018bc0a3841d2a0b65c3b60c2013e4576078ffb6bedac1061c0dba9872c2c106cc61f6992810da6548043b5d0e010ed753805d369868175dc64a058fc1faf541960b06d950424107b0639400b30a5f81ce06ee0064317052cc29a5643b10b0402e440c10054300055fe152442c10a49c0 (cond (Nat.blt j 34) 0x14b6005e13e40065ee16a5d28100197966e00197c76b00197b4fa0019763a20019751ac001974060e80065dc9f40065c8df40065c41868001970061c80065bc6f00065b8187e005a42a4c82010059c360c820100594320c82010058c2a0c82010058431cc8201004fdea4013e5ac004f4314c8201004ec18a5004e9ec80138626004dddc801360a43108040134623004cc1a001325ef00193a4e100193927a0019343b00019335350019321e30028ba66500292b061a400a4e9ac0007cf802e1cdc100293700976230400a4d5bc40064b41931075b418f707cd41d69101d6b063bc1f710a4f5bb429b928287373d0a1a43ec1d7106f8c1beb078cc1af5005430204b07307bb04317a59ecc8464abdae985a0418bd1e01c00a39c187806291bcc18b8001e21872cb1b0418aa07cc800759418e90758c3d41d6b0629d78c18e315bc002a14c81062e19d5bb2972592816ea1ba5bc2a2062c400fb0649019200a180286a0a7981d28736075a028a207dd81f6407c981efc07bd818f84a372c07582e614ca410a4cc1fa307d9c1f2b4a07e4075b41bb932b6ec0d85438041dfa063c018be062c28f61ca817ed061ec36a14e012f5062800063ec28650ed6ba1ac081ef7063cdf801f7f003d41a4d074f029680ec62b6b90a4d81f81fc2818b039c283e0a19029e007489cc01d62144077c81b362c1b7e 0x41c7f0e1001ff63ca06488044282b0a8f5e9c3903a41ce70a48c292d1b50aaa41fed4c1a3f17a3dd8419e507fd4e064849076bc1cf10629028f306ebc283f06d0ad064d4718361c82016a3007620205cd01a6327a16fdaeb85a07fad882416a1001daa0a3b9e881b3c07ae9fe81c787c00a0946bc1e253b657300dca32043815cc1b2e65fe00241a3f0a4ac28fb0a4941fbf67b065841e2707fa5e9037214201062881c660a9c42a6f13907ac81aec0a3a84f3b6d886413b256f0bda5db64a041874071d10dd882810b3070d41f7b001a64068d8193c07f9000c29ef6c036a1c41077b97b4007fec2a2d0a79c2d83615020106df81c7207ae80701fbd07fe429e50b20a48c2dc68c1df9077cc1df10ac118d41feb07f8c9b829b8066cc2a59020177372e72b070e018a00e50b3a76cb2b041b7b001fba077b82a41df2077c01fddc82bc2d028ee0a3e0680197c066d829818793ce9c3fb692015630b100dca4204307a902f41c320750a87408041de7005f15841dec0a5841fb600ed984041ff1077c614f2cac106b881b85061c02a8192e07ed83721520106ae41df30a2dfb6588641a5d964a0418610f007da42857d41c612a0625001fa8381e3007a80193a543761b0428ada7c964a04288029d0901060f41d7b070f418bf00196653e660075b028828b007a07a983694c20153a862a040179)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x4292906cf45fc1b336790a4c41bed1c1973079dffb6c86411a2066b818e8063d418af138502adfb5300da963065cf2cac15c18b133c0a4a81cba0ed9738052ac2ba5d36cac1001e3d5c19bd0a69c28330a7f819b70a59448429ae0fc245e59cc282906cb41be70a4ac2961a73cb2b047b019fc6ee078f819e80a7fc293e07989a913ed9f9888369cc20183da72a0436310074302041d85881fbb667063b018a62b40a20029a9078ba1769d281062a05801cb107ee69cb2c6c1001e370678429f8078d43901eeb076944901c796770bc5fb078ac369d020100297d07ffc2a2b0a0ec2a6b0c2921072c41b230a85408041ee8078f04842e800a0e42a2906dbc1e2f0a4e42ab507be45a01bbb07b9c18a806cac4171065f418b785dc64a043b614e01002a260a0d81ef606ee018a506db05941ee40a4d81b68078c019bc181ff60a5e01e2e0a4c01e3452a6764ed066a80372148185d974a060f65ca817b30620788c197f062d1ed81ca3132972cb1b041fac0028310a3842a210a5cc1ff5078bc2aad071d41876078dc59818a007afc1af90a3dc5a54959c418a1765928101ea43983ac29250a4bc6dc1e2d0aaac29f90a5f028bd0a0b41ff17530c18aa071cc1874078d4297e0a9e8196b16407fcc1ebd06bdc1af50a3d418b50601677630679c1ff76a53be655ec3a5a061062842704c15981fa9 (cond (Nat.blt j 37) 0x558829700a0914fc00e707bdc1e3706fa4296f071d419346e51ff071cc025c84c1073c8296a4b30abe41bea17a001ca7064e419a00a39c1aaf07f841ef54b700ba413042960732a41b069d6d06c10a2b000658c18e92f60e40029fb066b81a3a7b20a199ed82ab21fc0a6d0c4418371c1fa407e881fb02ae0a375db64a047b80369d58106988bbc1ab87a97ab0900bc6e007df019f86b6001fa10a1e4186607cfc18e80085434043dc19317fa1af061e41c260bf06ac0ab81ff866d53a962a041cb107d002af8078e83dc2aac00654370429f40669c1a337ab0a0fdc947d429ad14a0a5ec29751371321840c1b6da75c64b056b01b0e067c81aac6ba5316692990638cc0649418bf2ed0bb002ae107c9c6a001340a7844bc29f1066901a307a80a0f029aa0fedba80460a4f41cf1073bc1b3f06380292b6c70696b7067bc00aa982a2306fe01e7c079e84841f3606cf82dcb906f81cec07c90369502010719d52a58e81004a8297900edb63042a620a2c02872064182aa2067a9aca176d92816018e00739c1bf307cbc00a8ac19f462e6aa001ce9073841f2f481bc1fe90728c0065898f42a29067c98b1aa007c1e650799c1e630679419f30a79030ad00d98520419746ac001e637419e30a6b428390a89019bd0a0bc1e610a78848829711270a6d029650a59c296b1f30ab9d10688dbd42a4f 0x10ab8428b9065c9d9c1d614a0474a3d972a0405a8066845a05942010080081e233290a1e418a20a7cc00abc81fe406eb85841fb806bc802a58d011355a406790183713413d13f0ac893fc28b50a2cc40a1de5b72d28112a3658e81139002aee184e0db9832190418f9941b10b041a220a18028aa832cb1b040321cdc1002ae907eec1ba513807ebc1b61a8c963a04186e076e95d6a3724e810a0ee4cb2c6c1002ae507edc1ba113457807ecd1ac29e3061d03066e0182b0a4f44cd4dc5a01b73061ae0cad06c10a1a81b6212c4b60a2881fac06ca0007ed41b7f132077cc28e30a1a41dad07cad2d5bd8186907eae0ca506c106ce01b6606cb04a84a04980372140106c94182b6fb0a1fc1b31077940361cd01002abf0a6e429b30c1e6f077bc29ab0a19429bf061b8bd41da907c9c1e67233942b41b041bf8063d4297e0f90a1e01ca46f407780196372e0a2f028a0077a805700608c19340adc41f7d0028fe13c2300a8bc19e20a7a0180186b0abd8296a0a4e028f00fc5e812a130069901a66068b8025d50c156c1c1975009643204a98c9c3e58d5ce590a8100b6423041e6006af12f52d41cfc074a9a06df94e508281642b10b04282a070f81c36226062ac29aa01efc6e828737395682429a91cbad7820f2d0a817fa7750ada94fffad0824107fc402d0814156200764240402d04041)) (cond (Nat.blt j 39) 0x41dad07fac19ec0b20649400600a3b01aea1443c2b78063e5fec19e5062ba9d4c86410a4cc6f85d05c828f100da75404286036007db0dfc19f0067a428320af064881b680adf418390b400c060fc28f30618c2baf0a8bc6a019f10b20a0c45ac1b69066d41b3d06d94282b0fb061ddd95bf9dbc1d2906d848d81f63001ae670b061882ae90a3a3b69d8e41eda753905ba80369d941eda762907b69d864117e0a7bd790187e0c2a291a2064b01d25067ac186700b6435041b3a0029ed5447b1066e801d4c8c12fb69cca410c0076b8ab019e40111ab0a88c19a00a7f44068bc1a3f066f1fa81837feb642905ed81b34062860e9d0a8106cec70029fa13e386a02a20065f429e60a2b02a260a2e819a207ee029e2075c0197e066ac2b6f6370c85308041da9070841ea97e60fd0c2be15258ac1065dc29f2002b270d58400a2f1ba8196107ed000a7d44e429fb0a78428a70a88418b0065d84f81c7d1b4065903063b419b4065f7ae5d0a41075b058400a7cc4ddeb029f97ae0708c1bf106fce5d2d8ac122373f0a6e018a35af83a720a0419796b4d8eb75a07fadc8241002af607a8818c00ace450a7cdb741e290a1fc29f9062a0cbc1de3082aae0788d499cb400ace040a7c9c0abe01ea80a7901e280a1f829f80629ccb81f606c192f0a2c81dfa0a2b214e50ac1078941de15e5077d429e7 (cond (Nat.blt j 40) 0x1067842801a320a3f8292c06f066dc19f00f60a4c819f3061ec8842063b0906ab828ec063c49cc1bac0090ad8419f20a6841fc1a310a964180428fc0a9d819250a4a81a290aba41fac07da14dd8428106ea41ba70a3b418ee854961b04eb12f02950420106abee17992c1fe64109040063901aa60a4b818e9073c81ba4067f43f8007706606c84272b240076065061e0292c061f1fc828f40a4881f7407ac01eaa069b01cf0070c01bba0a8b86f4a8021a3067cc19fb0a9880075064061dc29350ac801df51ef0aba01ced077ac50a6bc19ad068a5bbc18ea1e01ae974cb2b0419e30a8d990b2c6c1fb64219050ac1aa8001c418018730a49c1c2b073ac18777ed089dc19f6066a019e17710a8f43dc18e6063881ce51a106ddc4c81b7d1aa066b01db5002a621bb074f02864062a81b70001af90a3ec1bdded44d0081a210669c71a20a894300f0a8e81b828fa06be1349d061c029240a3b08182a260a8901c70070a01ee007ad3b6a58a4107fb43faea20117f2731fa0768b29d4ca410da7508040581a587e50a39c1ffb0e307fd419a01e017c0a3ec18b000da96504eb43dd7d58002b7f0670a3cc1af12c0194c8c107bd86cc1efc54ec818680a3f0186c7b67e20a39019be065e819e318307fe03801cba1f80da75480400a7f150d886c106ff46cc1fe384a963a041d26002ba00a5f4197c 0x10a7b819ec069a1cb87fc1a27069e81a23077d81dfe1b70a9073f02a7a537420a0419fe0f606bd5be41af906bc428ff0a5a54d01928074b45d12982d82a7b01c0a5b02ae9284f029300aaa81e604b067820293e0b20a10c1ae0068f5fe9bc1bc420a2984e0007e941bbd06eec1922067d4f077f47ec6d01a2101a0a5b02b2d00ca863042b2214292d0aa9c19360a4ac293b0abe818fb07de55981bb1108893bf723f9ac107ec01f745429b0081eec0029390a5cc29a5073dcc1ef4600a9fc19fd00206ee029620c1bb4069c800a5f42bad0adb459019ec077cc1cff0a0ec00a58018fb064bc1ef807ee82a62075e028340a9f019fa0130a5ec2bab0adac29270aa8419300a4942a41a3b1820abd018f50a0cc1f735600a9841df107be45893a41bb50a4fc192e07bdc00a8068e82bf61440af9d20a5e82baa0ada8293406ad81a330a5a02b330c4b85b04a05ec196c064dc1a6e0a9801df0070a01ef007bd05861771d2817b90018f60a1e828a6063dc19e706ec800a48c2a7d078cd28d9ac2a77064f828630a0bc6a06c400a4068d87073382b68063ac293e0a58029760a4882a7c064ac296a0a5f08841cee073e050a9d87b828780a1d802950d0106e941ba706eb402a10d016e11e46e04357ea0a3c818ee068a418b80a5a829d04201073b41a6706ea41fe70a4dd3840282b620a5c87f41cf4))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x106976b0a4c46981cd1f81afb6ab56606cac3a00381f380a9f03908f830aad81a330064217043079ec1e7d06b8c196a772065cc5a41b21462002301e7a079f01ff60e223c0699c28b622d461071e01a762281f406ab41ae206c801969065c9dc402c1e7907fd42afa0e10b01b40c1a66076bc2c3322c06a9c4d81b6ba85b64b0418e60029ab0aadc19660a6a4907ccc2a77079dc2b200aac42aab068b07d07c81d33155d8dc1db87c07d47c41934983b62b041a2706f906b819f9507dc1b34078883f6a0e01ec97219047b00141f2f0abf02aad068a07c01d2f0aa8c29f50a9cc1e710bb0aa0799c20add429bf1ed063841ab506d944ec197f073841cb50609418241a8062d94f01be51a43fc0040abec2aac0689c7bc2bbc2f907cb81d2e0aa9829a60aac829f40a9c82af30ba0a90688c19fb401b70060daa0ed8ac11a9065f4212a13c002e029c1834081f2c0a9c04c81eee1ff07ed8b881901a350029630a4d4184d101fb507bc41eeb06ab4192306b94296d074c41c7106fec2a6f1fe2e1086a81be3069f41928076941a270aaa400a4d0306ab020a2a84f000a585f2c2933081ee906aac192106b8c296b06fe47f01eef071bc2a6d2bf0aa0a9ec1fb30b522f069a48801a2406306446e06bac078a0a5b82aeb0a5c02b760a4c82aac079892c829600b422e0afb19e8c0acc42b2713e183 (cond (Nat.blt j 43) 0x1eb95219041da207a9818a900198206ac830abb41e7f0b1f41fa9069941ae007ecc06018d00a8a818b007b995a804cf6d7a899028bd066bdf89bd4044184181f063713060f81f36070b01f2e0a8a1aec5f007d806149606606bf05f4193b0698c006451168f54194c5c6069d89a42a6a2aa0ff170062b02a2c0b0da0e590a810abec1e2106be9ecd68402d944410a1b828640c2a6afb97549041aad72c0080a8a029260a491c8c1aad72e7bb0162cf7d5069c49902a655e2064b81b6707ecc1a766f90b2dc2af10abb419696b606af41f6f07badd5258ac1749652a042a656fc079e429fdeb652190400c800fdcb50400819ac0050abf00156065d0018456d00d06dd40341ba000d07aa40302ba700c06e9c02c2ba900d26700c26000d26000d0a7f80308bc02c29fe00a0a7fc0242a200080a88401c2a220060a9940142a760040b08400c2c220020b08c00ec266582b2d07a90c2c2abe068ec1a39241961101aaf0fe9758041b3d5a21fc06ccc1fb5068d9d942aad224ec974290404c80aaec61fb2730aca81a361fc07cf42aa10e9263068e0723f6b30aad49065e45bc4e41a7b72606d8c2ae1edb6429042068ec2baa06dc85ad10070e7261182ab9068d9107cec2a7f0aca01a341fa16d069e41b6116110193c7612200740aaa41d85065dc4dc8ec02d9094100b6215042aad07fe41e27 0x418e80ed9748041de000cb4ed818b0a7dc65a04007806e07407b0a60760a007206ed4196f1f20ac9c7ac880029d4c0116f071f819ddcc2b3683a542a05dcc3f9ffc7c81ba50eda53804286ca5dc64a043ec0076281c02841b41ee8063a02c720ace1e0ac88798be819253790aa984f420aaa018c6a42b320a1a83ec3e81ba2525001bc907207806c06a07b9c18e70b1c5d0aa944f06a82590c20127a2e4547643a0552590e8173b0065431041d2d07adc2c653b00748c1a280b2a82aef0abec23bd06fe50dc1f23467061cc00670650a8e8e98e9c29b23a90dc6538041c7706dedee018714aa001d01a4206807b802bb506e901ebe07cd01969061dc187b062c0006306706a7d7e81966142b2f081f330a1a542e2068bc29370a4d41e310a8fc9f01aeb071a5fc9d9400620660697840acb819fb401e345f9065949cc1da60a9d926ed06bd0a0a9f82964069d8287cec9651905fc037259201001a9f06306d0696d7d8196227006decb07cbc1fa34028290719c70a9ec40abf41eafec975290418b1076a82a26066efae5d4a417ec0019c1a9c060066617cc193f201fa007cb0d102a78076a81b780a0981c64242c6207bf0ec8286226d541a3b0a8c01bf00ab920ea54a81ec952090433ac7e9001901b9c541881b750a08c1c67064dd2a95f01fff46d0018828320769ae5f996c10a89429ff)) (cond (Nat.blt j 45) 0x1078a41e2b069f41e7f7b32ea7a8003802dc2c429ae0a9f9bdcba8b9dab5cca546c1739652a041e2a1029fa002a82c03882dc2d02b82f01bf1066ac8b82c2006fac1cbb5ff0a3b5eb5ebc1a790789428ab2300800e10b006a0bb1fd1e90029ad0a6a42a7f3f53ec0759c2b33069b000ab0ac0ae0b10bf0a80b40680ad8019c03b2a10107c9418f90b1ec1df30dc84380419240b2b88882b7407a748dd90eca538047069ac5e01d7b075fc1da3072ac1cb10ad8c2b670ec8308045e180084302041e7597542190419720ab802a78070e01df2543610b041a42a71066ea54ad86c1002942a02902d82882b371fb588c01efd063f42ca70adb41cc2bf406efc1be5065fd10b1fc2abd077bcfcc50a1fc1f3d1c1c3307294fdc4282067f81ded063d01ef13ec3e1067070d400aa975cb2b041c390acf4efc018183f4e3077a8ac800a40aa07a0ac07c07e1fe06f9c2b331f722c220062a5c988b5388f94ad0ac41eb7077a41dfd0789418f02220a7a428b3775543b10b0400a207e07f07c0b007bdc18f70ad9c2ca106d40b0aadc2c7906efc19790acc47d48a82bec0a1e41f37722070b4fc4029949411030eda73805df4d801c313630a1d4007907c07bd018f40b1f81f34070a8fb8bb4322200283f39da81ee70a9acedc00730770a00acb07c02b261ff0a1d01bac53c102b3407b9a5d76cac1 (cond (Nat.blt j 46) 0x17c00f60fa0f10ea38398d0a70f80fe071bc1b7b102bb5377081af906bf41f333f32b906ab49b1fb5e072842b250a39400f60f034394c0e70f70f50fd0ea0a60e9202cb23e80a5a01da20ae801e723f22b806ab028fe063d09ac1c327ec771a75cb2b04f909e02d2a0ae942b6f064ec2b7b064f49f0f942a330ad3e6003cc3d43d83b8b0e3282903883ec39480ed1c39c1abe06de01c6c069fd5c41eb80a6e829b80096215041e6f3ef2b506aa538c025944410a3e818f00ac83b6a546410a79429e10a6f41af70aac429790adb41e392687bb065f10c419a23e2a65cb1b042a2e0030e5064f40083b41c6200206ef400c1f01ffe0020b3f001c20038c2f02d41e43c02dc3882fc3a90dc51aa06db41ab3064dc197406ce02ba707ab429af0a6b41cbf4b90abdc29bd0aabc1aef063bff6d9464100965250428f1078bc8f828b706ece5972c6c177a001d42ec2f82e0207e8c1bb5064cc1b340ae8c1ea91bb1bd06b9c28f7079ac00b50eb0b20ba0740e70e60e00bc0bd0b70e30adb08c02c290b09c1f32073066e44072b81cb4073abfb25924107ddc1d7b063842af10638cca8bb1ee49807e763b25e8173d002d02e83a02f438c1c42b6922d32d2819a506df820668018e7066c418e806f9400b10b30e00b907a9028ee0b0941bf0182aee0a6d029ac0aa9802d944c10a39c24f6062f428af 0x401423c4dc1ac3111840182b610050b488014cdc01840da950804018c0c1d401819111b30051231018ae00518025940810060b9151c80183e419260060c1f2300570fe00142b290050b4f80143d8282f0040f50a5d00104901f3d0030aea800d6076a400950a5f004c3f540f01c28bf181aff3ef0a5bc1da90ae9c1ead0a4bc21f50aeec00fb0ac483f130f60ed403d03bcf3860a2f8506bf8fb8296e076a02ba63f8063e81e780a4901ab20ac802cb6779071d070669cfeddc5ef92dc2f418c01d509817267bb068ac2b690aca42bab0720a2fee55042410a8e0faa9b2552810b1436003ec3c83acf0e7382a03e41f340a43f42ba06ab82b2626d))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2476 : CC8.value h 2476 = h 9 10 12 := CC8.value_turn h 9 10 12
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
        exists_eq_left, v1724]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v2476]
      cases h 0 1 2 <;> cases h 9 10 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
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
