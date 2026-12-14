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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,true)],[(1400,true)],[(18,false),(2476,false)],[(18,false)],[(1726,false)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x402a1d8c1002a402a1d8410029c400987650400a5000001f040261d8c10019802a615010019002a61481003dc0361d501003d40321d501003cc02a1d501003c402a1d481003bc02a1d4010028403ad9541001fc03ad94c101b00cb65604064032d950101700cb6520400e000b96570400be00b96530401c0321950100500a86540400e400b76500400e20b90087650040000003f0402a61081001a003ad91410019803ad90c100000027c100cb6440400aa00b96470400a800b96430400a900875460400a700875440400a500875420400ac00765460400aa00765440400a8007654204007a00b9633040000000f04021d8cc1001e0021d4d81001d8021d4d01001d0021d4c81001ec01d94c8100400eb62504000000df0403ad88c1001a002e589c10019802e589410019002e588c1001b801d94901001b001d94881001e40390c941001dc02d0c941001d402d0c841001cc0290c941001c40250c941001bc0250c841001b401d0c941001ac01d0c8c1001a401d0c8410019c0190c941001940190c8410018c0150c941001840150c8c101f0054321040000006f0402e584c10000002bc100875120402001d9448101500432170404c010c84c10000000bc1007650204030018840c100a006210104020010841410060042103040100108404100000033c10032103040000008f0400001fc1 (cond (Nat.blt j 2) 0x1009d032e606010049832e14601004a832dd4601008d4321d4601008cc2a1d46010068c32d946010068432d90601008b421d506010099032e4c601003f032dcc6010089c21d4c601005c02a608601003d832dc8601005cc32d88601007fc21d486010059421948601008901d948601003b032dd4201007dc321d4201007d42a1d42010059432d942010058c32d90201007bc21d4c201004fc32d88201007ac21d48201004c421948201007c01d9482010079421d44201001d003fb7041001e003fb2d41001d81c003b72dc1001b803b729c1001b003b72941001a803b728c1001a003b725c1007b8032ea5c1007b0032ea541007a8032ea4010018003b72141001e80372e101001e0032ea141003d0036a6101003c8032a6101003c002ea6081003b802ea6001001d0032e9d41001c8032e5c010028403a61d41001fc03261c41001f402e61d41001ec02a61c4100e00fec650403003fb18c100a000005f0403b719c10048803fad9410048003fad841002f03f803b2d881002e83f003b2d801002e0032e99c1002d8032e994100300fe96504013d0f400eb96104013b00db96504013900ba96704013700ba9600400c03b218810050ea00eb8610400c298032e194101312f00b98610404402a618410050a000cb7650400c02e9d9c100d12700b97610400af00c87630400ad00c87610400ab 0x100e9d94c8424100e94e9fd0c8424100e8ce9790c8424100e84e8e90c8424100dfce8590c8424100df4dfd50c8424100df8372e620100ab83faa620100ab03f6a620100aa83f2a620100aa03b2a620100a98372a620100a903aea620100a8836ea620100a8032ea620100db0372e5e0100a8c3f72da0100da032e61601009e032a6160100d9032e5d60100ca43f61d60100c9c3f21d60100c943b21d60100c8c3721d60100c847b832e1d60100bfc3ea1d60100bf436a1d60100bec32a1d601009ac372d9601008fc3f619601008f437219601008ec36a19601008e432a1960100ca032e61201008e032a6120100c9032e5d201008ec372d920100c8032e55201008c02a615201006d832dd520100b84361d520100afc321d520100af42a1d5201008b432d9520100bc832e60e010088832a60e0100bb832e5ce0100894372d8e0100ba832e54e01005f032e14e01007e02a614e01005f832dd4e0100aa4361d4e0100a9c321d4e0100a942a1d4e01007d432d94e0100ae832e50e01005b032e10e01007a02a610e01005b832dd0e01007ac32d90e01009dc21d50e01009f81d950e0100ab032e5ca01009c4321d4a01009bc2a1d4a01006fc32d94a0100a9032e50a01006d02a610a01004e832dd0a01006dc32d90a010098c21d50a01009a81d950a01006c432d8ca01008f421d4ca01)) (cond (Nat.blt j 4) 0x100ea3ae5d824100e9aea5d8241010a3b61d82410109bb21d824101090e87e61d824101088dffa61d824101080df6e61d824100ca3b72d4241010a7fad9424100ad7b6d94241011bbae59424100c83b72d024101087fad9024100ab7b6d902410119bae59024100fb8dae61d9024100fe7fad8c24100bd3b72c824100bcbb728824100fcffad88241009ffb6d88241010e3ae58824100f80cf661d8824100fafad94824100fa7ad908241011af990c824100f97fad84241010b3ae58424100ed0cc661d8424100effad94424100ef7ad90424100eefad8c4241010effac84241010e4997b6c84241010dffa884241010d7ae484241010cee5c84241010c7f9884241010bcaa7b5884241010b4ac3b1884241010acea7ad884241010a7e98842410109fa988424101096e98842410108cfaae588424101084dca1d88424100ffff948424100ff7ad48424100fefe948424100fe7a948424100fdedd48424100fd7d948424100fcf9948424100fc6d948424100fbff908424100fb7ed08424100fafad08424100fa7e908424100f9fa908424100f96e508424100f8ee108424100f86dd08424100efe5d08424100ef7d908424100eef9908424100ee6d908424100ede9908424100ed65908424100ecfd508424100ec79508424100ebed508424100eb59508424100eafa8c8424100ea798c84241 (cond (Nat.blt j 5) 0x1015bffad94e41011abfb72ca41011a3b72e8a410119bb72a4a4101193b7258a41016bbfae58a41016b0fc7b6e58a41010fbb71d8a410128bfadd8a41012b3ae5d8a41012aaea5d8a41014b3b61d8a41014abb21d8a41014a0a87ae1d8a410149aea1d8a4101491286e61d8a41010b3b7254a41010abb7194a41014affad94a4100edfb6d94a41015c3ae594a410108bb72d0a4101083b7290a41009b7ae1d0a41011bfa61d0a41011b6e61d0a4100fe3b7190a41013e7fad90a4100e97b6d90a41014fbae590a4101182e6190a410139118661d90a4100fcbfb2cca4100fabb724ca41008dfae1cca41010e6e61cca410139ffad8ca41014bbae58ca41012d90ce61d8ca4101387ad94ca410158ffad0ca4101587fa90ca41014ffae50ca41014f7b610ca41014eeea10ca41014e6e610ca41014dfadd0ca41014d6e9d0ca41014cee5d0ca41014c6a5d0ca41014bff990ca41014b52a7ad90ca41014afe990ca41014a7a990ca410149d3b2e590ca4101497ad50ca410148ee550ca4101486a550ca41013fe6150ca41013f6dd50ca41013ee5d50ca41013e7d950ca41013df9950ca41013d69950ca4100db3b72e8641011b7fad94641011affad90641012cbae59064100bd7b6d8c64100d8bfb72c24100d83b72e824100cfbb72a424100cf3b72582410129bfae5824101290ba7b6e58241 0x5c86502c101c85485d82c101bfd085d82c101bc1bf485d9428101bec85d9028101be485d8c28101bdd085942c101bd5485902c101bccc85902c101bc5085882c101bbd085842c101bb4c85502c10159bfb72ea4101593fb72a6410158bfb725a4101583b72a5a41013bfb6ea5a41014f3b72a1a41014ebfb71da41014e3b729da41016a3fb25da41016994d3b725da4101693fae5da4101689387b6e5da4101683faa5da41015fbb6a5da41015f3b2a5da41015ebeea5da41015e3aea5da41017ebfb61da41017e3fb21da41017d9483b721da41017d0db7fae1da41017c8dad2b7b6e1da41017c3b6a1da41017bb72a1da41017b3aea1da41017a959ffa61da41017a1597b661da410179958fee61da4101791587ae61da41013b3fb72d641013abb72e9641013a3b72a56410139bb72a164101393b7259641018bbfae59641018b11c7b6e59641012fbfb72d241012f3b72e9241012ebb72a5241012e3b72a1241012dbb729d241012d3b7259241017fbfae59241017f1187b6e59241012bbb71d9241013cbfadd9241013c10efb6dd9241013ebb65d9241013e3ee5d9241013dbae5d9241013d2ea5d9241015dbb21d9241015d0bb7ae1d9241015caea1d9241015c13b7661d9241015b93aee61d9241011dbb7255241015dffad95241016fbae595241011c3b72e8e41016e8fffb6e58e41))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x76db90ac101ffae5b90ac101b8258f90ac101ec6db98ca8101e8a1db2cac101e821db28ac100183074cb92a04076797cb62a04076587cb62a040763a5cb62a04076195cb62a04073f85cb62a04073d75cb62a04073ba4cb62a04073994cb62a04073784cb62a04073574cb62a04073354cb62a04073173cb62a04072f7f543cb62a0407624bb876ba2b0407b6965ba2b0407ef843ba2b0407ed743ba2b0406b7987b62b0404b1874b62b0407ac963b62b0407e5a43b62b0407e3943b62b0407e1843b62b0407bf743b62b0407bd543b62b0406a7987b42b0407284a1876b42b04077c963b42b0407b5743b42b04047b87ba62a0407b143ba62a04047787ba42a04077296ba42a0406fa876a92b0407a9743a92b0407a7943a62b0407a5743a62b0407a343a872a0407a143a962a04077f43a752a040669874962b040667873962b040779843962b040777743962b040775543962b0406e263f876942b040771439752a04076f439652a040639879642a04076b439642a040635879632a040767543762b040736765437652a04067da6cb61a04067b75cb61a040724965b61b0406ac425876b21b040627873921b040625879621a040728437651a0406a4876cb0b040731721cb0b0406a03f9876ba0b04072d921b50b0406f2961b20b04067a876a90b040727721960b040725421960b040723 (cond (Nat.blt j 8) 0x7adbe92c10018e7eb6f54b040064bae5ba92c101f8372b992c101efb727992c101db76e7992c101eeb723992c101ee371f992c101896e1f992c1001827987e64b0407b2dc5e64b040761db6e54b040063eae5b952c101eb373ae928101eab73ae528101ea373aa528101e9b73ae128101e9373add28101e8b73a9928101e83739d52810018a1b6e654a040061ca1db2d2c101eda172e128101eea972dd28101ee2172dd281001835a9cb64a040060cea32d9281001831a7cb64a040060be5f2d928100182d87cb64a040060ae972d928100182995cb64a0400609e172d928100182575cb64a040060e16c61dae92c10018365af876b94b0407b1987b64b0405ab87ba94a0405a987ba64a040060ba1daa52c101ea61e595281001837eb6f43b040732dc7e43b040061f2e5b90ec101cbb71790ec1001822876cb3b040062ca172e4e8101fa6a32d8e8101f9e9f2d8e8101f961f2d8e8101f8e972d8e8101f86172d8e8101efdd72d8e8101ef6932d8e8101eee132d8e8101ee5d32d8e8101da661ed8ec101d9e61ed0ec101fa15861dad0ec1014fe1ee98e81014f61ee90e8100183896ba43a0407e073d876943b04073b879743a040739879643a040060f151d94e8101f96d97a8ac101f8ed93a8ac101afb72f94ac1001828b96e52b0407bdb64e52b0406b8dcbe42b040525b87e42b040665 0x1759631a05b9c294c860157c1be01cbddc5ea5efc193b3ed00db983056d12c119803f6e5013612fd0fd9858042a1486010a8543806616d0ac1985b62b06616d92c1631065c94c54dd886816700a85318041d908601859643a0538fb6590a410a8643806a3f65a810018aeedcfbab040062b3b73ee6c10018aadcaeb9b040062a3b73e62c100eaf2bf6e2810018a4dcaeb8b0400628b72ba62c10018a0dceba8a040079061fb73b2628100187cdceb98a040064d0187adcea98a040061e372ba5ec1001876dceba7a040061d373ae5e81001872dcea97a0406bfb8ea97a040066eb6e7f9ac10018beb97fe6b040066dbae7e9ac10018aeeb7fa6b040064f21ff6da81001864dc9ea6b040066b9fcf6e7a9ac1001860dc7ea6b040062c365fa9ac10018aec97ea6b040062b2e5fa9ac100192ed87ea6b040064b321fa9ac100192aa87db6b040063ce9f72da810018f10649a1f72da8100192487dca6a0400648a1f725a810018eb061f2a5f2dac10018e9063faa1f2dac10018e7063f01879987cb6b040063ea1f2a5a810018f8061d661ee9ac1001923eb6fe5b04006487adbe96c1001968b96ea5b0407fadcae65b0407a9db9e65b0407f6dceb95a040062d6a72d96810018b3a8cb65a040062c69f2d96810018af97cb65a040063bfadbf92c1001936b96fe4b040063afadbed2c10018e9)) (cond (Nat.blt j 10) 0x158d77eeda96490518c1c432a5d601281aae0bb061e0ea9ce590a810ab0ca943804187e10a985eda94090508c1a33754940b0400620631231b966d087321805cf001d900013ff061cc01d500c10018f90ca962807b6a582410700bd7e1066c10ac53730ca74380493e272c0ca9428076a7992c10118df8d0bc1f32bf6e681064a832a5d20100dba85050c003f6e901769004d060fdc9880509507bd0c974380402a5d0814275a907400ba9750419200050620af7a906533f3f57ed10182b1f7a87b64b041c43f6ea2010f13f55b176d1f9064f800096425056ad4f402d9094166a26a0ea6aa0f873180403e1cd01839621a04c5d082810f8310804033a087430804021d0d010f874380580c874380421d0c6010bf74a962a050914c0f903f7216017f91bd0854218048063e018ec974b62b06ea5d0a4167a6320ca973805ce588681431620b0421cc4201003fae62015fae5d0a415e143973d749652a05d5258ac14f17ef7abe6543090550e582c10fd77d01c901a8ed109914b44643e42fa0a9642805ddc3f290e013224f21326bc19dc1d98193f87a964a04ee421d086010fca74804029d08c101bf418cffddb50d509cfd41ac2a108601065b02a1d0e014efe984209043f29d6010a74208050c800fdca58043f72a2010bd06085ebc70fdb9880418f54a44764343b4728759643a05d4e58ac1 (cond (Nat.blt j 11) 0x172c14cb0b76c1280a87318044f0fec398c007a98817881b326306220b84bc7725ac404ac3f729e0112b1e7069ac18b9060fc4e84ecc6697290076430041d90c20113d00432010448aa3f71a815f15f385c643a069f190e81a5c643a0439829cc82010a53108053998802ec321cc601016d818764242a627a0fa0a54318050dd8868101d8d3cc19ab066dc4dc18630608d8bd666163b0652a312bba9620906a5ad4ac1008543604214c86013419250c97538065d6d92c1062cc708431080550d886c100b654004325952010feb54804573e064a000b9531620b042c032594e013f5ba965290405a30669ee5d4ca410fb0c9754804214c42013ee0b208543180404be12200ca96604193f5bb065d432590e010ca6438054ba9642907b6990a411a37f37efc8da96a0723f69a81dafeb9a0404a74b100fdb8405fe82f019360af3d5882fc3f6e52010fdb958043f6e5e01062065ad49c190195eb51cfb6a58a414432a592010ca9658045e002e590415fb00b96510418f2062d018787e2068d41af0975b21b065d6d0ac16746e4732c8fdb6a0439032190e01864db2b040064a028560ee7f2067850f0e913142c58f026cfd1cf818781b80019e44637b7060b538c025d90c163a00976030419a206ac42f8187b14aac2bc7859d4a0628dd94b429061f4c011d0192407d48e80193c0b36664f8553 0x1066dc1b6d7b90b00c831080429c4c444b4061007310204bec321c4201005a80321cd011672f8063f85d45b0023d67106edc1ba56a367512b52f06285af5df41d8f0ba37d1b112c5ff57f1ff0fc0a74045d858192f32d061f45d1c8dbdc5b194ae86c1652ba0b0419b1787001ba26a007312966e37a064e819383917c19b018543aa5cca4197a643a04186afea642904013f131063d8590006ab0025d88c10ad13f1a513d07f063d3ae5d4a41008c81bac06de99e19a84814901a2262a56a0feb948043fae56010671266c6b0187839ac049ddc01a41d90c6010ac36f1a37af0fe5710ee079749621a047064b8192c00654270520668c4134ba973290520c97318041d84985f029001320e313313a16f135065e0c550828101aa0da001950c4100654330418f82f613d0874108044b04d1dc44b5d8dce5906811c4bc0062ad0dc186b5fb067cc19ff4f52eb17313a00874360497a20c962180558c5437a97b64b044bc4884a02e4512906c065d84ac18feb975209050c5482c1003b039d194188019484c1076065c918aea5d4a4107300480f900325d1010b40c9421806a52d8ac1007d97b9bc83913a04dce13800ca971047cc1a79063ec18ad00a9756041b2647e43a0096525042a5486010a95438057ac032594010fdc658057f442ab482950860176e954b62b040062f03881b3463266c0e3)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x15ac179063447903250c60172700974370402e5d141064848064dc19291bb06c98dc4ddd21b91311214ff74c963a05da1ae03f71d2010659c329d520112827a127ea63109041a21ba7532905d6e98e81401ae24418f1019d96d88f3236e52810f17c025cc4c167aa4c42416a36a10680feb84804c84ba93a0402aa06afc5e19b019a6067f81bb40608018ee3dd0e486c10668ca0c18fb1aa23517c00ea9670418dcb08374063a01ab900a9cda5d1756690668c1af45ad66f26d1ab72b85c963a043fc7dc329d4e01065be9d6d92c175ba64a043fae9e0106acfaea58a41063840067d01baa7f606db8197e1b7543921b043b4192d0ef00eb95505a80aa019f8060b018300e674ba52a0418bd5b9001d0c42010e81dbd613258e81063903f72120172b57f064bc00648859d993ae5cca414bf0bc06d07c317620a0419ec05431080418d2ec3b4027406bac19701625660614a807416e2366f848d180261d041063f458803ae5d414ba0b76e80770c843180419e700c874405e5760e81744b63200ea009bc4f41bd6c5ce529418831a617017117d17e575062e41d05cc19e532f752960b045cc1c45f8196c00196906ced1f4c9ccbc31d086010ae0fdc7580401d0c4012b8e643109040068d818e20087431041984d84e8c84ccc3faea201066981a77759621a0418a50feeba974904006ae92dd0 (cond (Nat.blt j 14) 0x4389eb018703ee069b819a05602e60a0517320a05dec32144201859431a040062a818b253a4bc22c641d9581a2f01f44f2062b83fae920152562906ce8196900ca018a84e00fdc438041a23062bc7d42fe990c424136e3aa12f062a83081a2053c5c19b07f6013cc31ea008ec2e41bf23723e60ba01d2e98a81a74b62b041b320a006587aea50a41eba9609046e90c6582c1019b57ac29d0860106dbc1b6d52c0ca86180402a1910123627e19fd0b016fdf8418a31c1b7d06dec19b1065cc0329d50100ca850054f59949ec32150e010a8431806617992c10ac00187b4ff061cd5d48a48a92947d80329d1811b70ca4318050c5d82c100bbc1c370be1fc733723071a46f57841a6306fe418653dabd8b56d4b0a9643805ad1ac0182876ecadb98a0419710659c1b604ef22387a963a056e888c6ac1d47e819361c7d81dc7b84b94d13c17c9bb8329d06011ef13f417620a04ea84f421504201068ddd52486c175a963a05400b986d02a5886016a7068e41bef060ec1a9d1aa1e674a952a057a8025484c11e7068f5e6e513c1332341317c19e175a964a0402e106bd81c290b01ee7256f50649c1967065f46bd6cc1aaf00ca976045a8193a0a406d6a27fa00c9644046161f258e81064c09a970953fc067070800060acba87b63b04fc81dc1aed7018fc00aec6a59f43258c6017f4066d81c34 0x59e56e41a2d00e896b89c19d01a26281bf584a962a059bc1882c09984c83290c2015e85b66a61ae068a8a902a59520143f2a454a962a0422af069f1a0bd0a700ea6e5f996c1607d150dd86c10079c1a70063e81b682240ca84380418d4ac3943063f403aa594133e32406f9419ea00ddc9959a418f7529146801a73063d46063fc192111fd418f1b94e62b041a6a0819b606e9c1d55069c19b16b01a2000dd418fd5a52636670b6063d418ff18f27a43527967b3e1276596ac523f13067500dd098999818f452600c9746045f018fb5a30b4063c43f718a01063f0ca9953c441ba3066c83309dd0c89d99e03909cd35a8a84b62b048ec4b19c400b1063c018f8069b87a16a032a55201a95b62b050e548681108c81b43b3aea59641ba9e65b056a419230018ea063c96c968002d94941233a97b65b0404295ad27700ca7560432950e011fea54b62b059903fae960100d888c18d018612e98a81068ec321086015a85760b273c00a65250419e926306fae5ee9968185c974a046d498968d52e98a810cb5438040068b87d652e98a81163dbafe6b041976001a3326e0ec501c250708cfc4031d91017b43f83f606890bb83b14dd086812fbc7db94a04014c40817b77a120ffc7ba1650868106d8c4f01972001a2d06fd818b95591bb2832d0c6010e000c8644041b7e1899801d085012c1bfa3e8)) (cond (Nat.blt j 16) 0x419bd0678419e306ba41975065b419f900b6325059581932063c1b069d988842ab0c73218041cea00c7434053c90e068003e92b76bb593601a73066d57fc1a3306aa41ae5067d55fdce594a810a006a8819e606be8706f80dd8db0ab41a62141bf9068a0412774a961a04bf458c321d060132b6ec2302ea4ec0126ab0c04b01622e506ab9ba8ca4ba08b93a80425d7992c106ee8d981a3c37006af819ee00cba930446e72e54e722b32613d13e1600cba73804388873a942a05994006ae819ea00c873604321d0a010c8321804ab85d832ea0e010bcba9e64b060ea50a8163e001ab30678c3fae5e012e333206e9818b24e66622751e5ced8ac11b62bd00ed01ab006780a89a98bd4bd92e0ec8bec1aa42f9067f832e1062c11f19802a1d0a0102e5f992c106284325d0a0163c00ebc1cf727d6a1074a45f819f52bc7e37f328bc079cbc46eceb41c3306cbc1a7f0699c6f01d2b062cc8072ec1937771063a4192522ca5c964a0697258e81a7c964a069f258e810b00a73218044ccae019f4060f1d4e486c11ed1ea2b300ea01bff069801c2a2761755ee1b82f5738854962b046e06e86e518ded46f00175068b0acdee802619041067ac1abf7bd0b707490192d0649418ed063ad6e49f00261844106a801d07c4b66a08aec284ae81822067f8cf02e00068a56dd6cd4d4a9826b10b72bf (cond (Nat.blt j 17) 0x4a070f802ea1c0106cbc02a1cd013660729c2a0c86010678c408da9a7bf4007ea5fe6ec0a8721804043a065a0196634d9ced8e8660ed8ac137aa5c983a0404353790c19633643b30709c32a58e017c04352e9281af55eb06ea4c8dc9c27650709cd892b5edd0841a2f066e41b6748920a800434072950c8dd9c88ba0906bd01b64073d419f43227261b3069c07be9ced8ac17bd503f29ce016e27380c9721804cd6a5ed0ac153633827acafeb9a054dd90a814a6279068a3ae5d524106cfc042c07184be9df97883f71ce0106dfc1d390770709c1a750764a346f064dc1a25067bc1b3f973a42b05ef8ef832594a011a26bf066b41b7f18db81af906bcd09dd6e98a8136a070e72b6e5e810699c68dd6a58a81a75b62b0441a4001d32069a09b8dad4a94a0ca0d95ca84e01a01a7e06a146fc2069901c3576e5fe4e81dad0006f941abaea5924183a962a0407aaa87b62b05abc321c860100ff5006cb4badbbc81c42bc4c1cfc5251b34f1c7db63a041d30db6fe4b0419b7001da36b206498194c9ee5cc424106fa54a48beea5902413f62bb33a37400fdcb95ba4325cca0106c981d3c0c9642804ca54d418bf2b40a8732805ab019f63f2063f8cdb2a76dac110cdc1a3d2acb97e63b06a5ed8ec12fe06f840067f81aee06ca08edab9d52582c100fb8af1b801d360606aa6a206780019084c1 0x5de81d70069b9b88e07807907791791667e0c762180429d8860133a7741c1c4788ee9089fc9ef93f819b20e806a800329cc8106ee41ec1839009652405ce81bfa75a942a047fc6ddfec1d81afd2ed87a942a061729ce810a43a57a70047662a03a87f233a011fc1db536d06b8ccf83d81d7e5b15bf00a753104eadfc03c93889f8efc1a6267e1b27e806be01abe1b3a96b42b04047c067f001d88481076c4da5db41aa3327621a04018c84c10a45f1095bce981c6966b35f07c47b4773f53bb011e0d99da81a01abc1c86bc06589fa90e9e0a900ea637051d4eec1a773b906b865ee8ca8173c060b0cbc1ab62004750a806e941d3d068ec1db15b1074d81a35076ac1dbb36376706ae41da32801d8c8810763218041f81a7d069ec60c96328042a58ca01064edf8c2896c4ed41f81abb46f97ba43a04ec9ee9cd81ab0329a97b43b04056437b070f9682a5ad0ec107a33046b3e93af001d7a07f06df01df1066e01d2d068b19882841c03724327641a041979001cb546a072b41ce1075e19f01b7a00b8647041a3106dd4cddcec02dd91c1068c82e41dae24bf4390c88df02a190a0106c9c64653a972d06abcdbceecac5a2b20c1c37374b97e54b05a069801b7802a5ed52c1ba97549041a3f06dd40072e5188bdc1b3206af0555cb063a93a3839642a04a001ab45f6075b99c81bb42f4541b20))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x4ec41b7c3f106380022d0b75ef00c973004f88fa4fa8fac04bf24b063bc1ce606eec193d1bc0789c1921076dc1e39070cc1de4068bc19f53ad7b106c8cafc18a346926706cfc1b313e3266074b95e57855fc8e8ca48070b41baf32a4bd42143b3690c8ac9d42d57b5684f841bbd3e932d3ea06de5cf2c8681062f13918981c38069a802bd062841ce406ee4193b070c419f352b46f06294ca41bbb10ca8c88caceb01b77974b52b041d64062ebfad482410719c03e432c32d0c74318041af932d721061dd9d404b83a67aa1c9b91a818a032f4293303316fe3e2332012dc1e313a507684182b060a41d780639c192142a5eb076ac1865065061a518418f906ea41b37076bc5074981c25060bc626d012d8e901afa33a0e906f98da81d7e241e3042909642180401908481076a0186257806098f85ff8ad01922061a01af4067b97c0ca01894d908681063dc1c211fa75c963a049a0182a0c7620805bafae508241316420a04bc048cfc078c1b2957d060e46c09a804ae0e106ef81d6f075c41d76362077d0df1e801af2069d01a6e077a9ba17a9a068b9407e4dc6a44051c1c7e06bb8eedfe040ba36847006db803a991c197ba42a041a7001ff53bcaac1a6f6ab012a81de65e661a81b9103783eb3ec4a8074b01b7a0703fb67c6ea3fc06bc1ff214e50ac10fd3f0012a01bb8075a41a68376 (cond (Nat.blt j 20) 0x418b30728ca072ac91c1e02bc8d5bdc1b7b183b0406d84186b72175ba42a041d4c801c7c06da81872759640a0400ef0a23b72fe759642a04186f001ce00757e23bb231001c6f06c8428d7b402d8c901001d644f9074f01c6d068bc67b3070a54ec1af1070b418ab071ec01948041072881dfd069a002d084c11460719cf95fa402dd89c100b7213043941cf10739456e73a40e60bb3ae4f3471437013d01d37071a002e189c1077e01a6300b8213041c62068a01cf93e07e471e078e81922064d01bee065c14e87bcbec1e36078c0192e281cee0738818eafeb9829056e588423fb27c3f32e7327065acb993bceed0cd1b404f06205b8063a01ce0073b0ef9f88fee5cec86c119fd43f720e0127600c9830057e660ec86c13390a8310804cc17a4ee90b4bb119cfcc006e80fadcc0cbc9d804e9075813541e31064acedc1b2f2c18ab2b6859621a04643908d846d97b86f40074f939c1cee453063dc1be3065941c3b067f41e2f064a4ed54bcbc01e250648c9062a47901e2b6f96f71d4d41b6d6fb2b47b906cacfc49c8c65882811f227638af01c3057a5326fcfeb93290509cfa41b6f4615a5973ba2b04ba018a206c900074e938c1b693b11418a56f72b006094d3c18f3073a81bbf065847814ac1c37067e5ed41c3106ec4cb9fa4f9d68cfa0fcc1be108cc08accd9c841bb5063840327330 0x10dc8548043fb216010dc85380419ec064c214e58ac13a106b94e8800a706191706b981abc6f42365bc728070d0647e53a076f81bf47a24a91418300c1a645f05fc111dd182612d8ac14e5001c60079b01dbc0ff7f04e44a643e6e2017e50f538c1a356217e51a7014e1307adc1a7c091e94d81c7a7a42ee07ab9e99098182a370364076f0d941c3e47906ae01ae0074d01ba24ea06df8f1b106c987014dd206addbbc8c41eb6069fc1d3e06ac41abf060fd09418294b906eec1daa06094b0659d0b40399094157e10cfc8cdbe9ba0a883074c81be04e876c4f2070c10e0fec1ab82351b42360759d3981b76feba96904006ad0182843a4b05b042333b72206dd16d81d654f21fc06ad801c19637e706c9c1b21068cc1bed06cc41c655f52e9093952bcdfc40019feeb9f64b05edc1c3b014c0ff8182206de8fa4206dc0cc41a221a17bc014bcff4182106dcc1d60067d65ee992817aa17f7ba014b4806ab41ab73fb7ff06dc41c3d07a0076420041a3456e56c17d06c901aee0718018be070d1f881ca26b62e20c1b76feb97490529cf90406dac18755ef0a07bb0fb025d6d8ac1352ec187d0018aca97b62b05edc3dc0526075c4fd1fe01b6a071e91078c01e2b068f01a764802e484c10f5481ea8079f5efc02d0844138025084c10064201041c323b600b43150558d5858d41af906b8c1c35)) (cond (Nat.blt j 22) 0x4991fc4be29d6d8ec1073e2125d4e813fc3f6001ead06be01abe06ca01ca44aa46d4b2a74b52b0508002d484c14f707480c8819a4323071801ca43f4001bb14644ad46f1f1067fc1eaa06aed29c1af54af0b74b000187871688e077d54b81bf606ed01e6506ab019b45e65e4067b9ae0d304c819e66aa3ee193dd9a0b62e063b819a806f925ed086810649c02a5c4810ca9718043729c6014fc001df006cfc1b6106ddc1cb3064c41ca7060d41cf542e101c690a97538041fc187a063a01bb806ef8186c40bea9d6d0ac1001ded16f753a42b058ffb29d924166806390e063981bba433063f8006dfc183166b072bc0078e419e25b2066a01a3606a801e3b061b105760feca88054841be906e9c1bbd0dc8518058641ee9063f15981e77060981d90420107642080539c3a25d6d0ec1859721a07fad04241feb4209041b3406cb039418ba06ec002ea5dc1160a75b41b0509d3a83729d6010dca8580729f90ac185a721a0404f306eec1baf077ac1c6f070e41be3079ef2bae62810feca48043fb29601101e2e0789c1a6e065d968019b07fc67a4b20c8063b1fd92e44b01b22c87e42b0400799dbb01ae406a0f2066999a92d92d42c9df81b2a001bfb078e41c33079981de506ed41c73070fd7fd7f41eab06dbd1fc19a566766d4aa0d88d9a52c12d5ea41aed069fcec4ed8290c4201001bb3 (cond (Nat.blt j 23) 0x16f70b86b5070941c75079914b13e91070d42070bd7c429c1cf15f307f07be81b7506cac1b653c1d770739c1caf0fe075fc3073cd1bd184dc93fd1b82a45078566001cf0063a15c018e2070060002941f51853d41a6d069ac7975b63b041a44060e019e0eca7629052a83729d20156c002a5d520133b063a818bc070a005ed6ef0fec988041d3a43f4f74390fe6f80640fec84807b25d4a413f0066f0fba12a5ce815650dca848040079bc19e507bdc1d75060bc4b41804b018b50a97438041c20063880073841bf142f0768c2a81df60668c1921dcbfeab05df8706d901afa14182a071d9d4ee8ac10819e15eb074f4182b06dcc1cbd367001d30075901cb4071f03ac1d6c975ba2b050bd943442e01de81cbe43a754ba2b053a41ca9438530001d7c0a3075981d32772181e6c071e04072f0a9106a02a300dc754041b3fdc7fa6b040060845001d2e2b97a806cf92a56900069d419b75e1006521004182006da01cb233c001c69069bc1a6b27a150bc18a95a1fea6209046bcad5fc85180062a54c52e93b01dbc075cc1e819c19a3062ccb074a4ad41b2f47a7fd26c7a326d00e6525041c6e5e015fe81a68071990b0c87adfd96c1062946bf27add2817ee0dc94380407640dc5438049af73ee968126b01d94af43710c601774626001979072ec1ef3067b41b2b06b8447f33f0066a50941c7d 0x106a900064b41cbf071fc1c695e3072ac3c58dc38c2d81d69074d5bcc1fa1071941a7b73b4f8401f3a73f0680e40fa0fb0dc8528041ae6628068a81b2e06af0c56f32720193456165d0e811a165cc681101f64076a9f90186a06ee837210e01c8eb94a05ff8bf02901e65064981c7443b001bb306da51e0ef8efc016f427067c01c72013a802a5d4815ac0e40e56e685a974a06169d0e8106aa00074f41f75069bc1f2e7019210639c18b906d8e165d0a812782616a5ce814e40e05a7018a829c1d26070d818fe5b4071f01d3a07dc81a6c72c4e96e40e26280b4079ec1c3a7d1d100639018be06fe01bfe06d801b2a276073901c28074f11d880719029818f81c60818b6062981afc06bc01c6a001d3727a539742a04c063eb27add6810dc953804014e8ce841e363a2071953d804250f7071901e35001d33062f41b3906fc57fd5fc02a5cc810a529d4ed8ac1eca760905ad818ac53a742a041d2d0dca53807adfd92c1caeb75a0405fb079981e018ef5a50be6bb073dc1c27071b41d2b07d8c1a3d6fd4ba6b50b35f90a5079b01c7b079a81c2b0728505325205c1c3b0ad201c355f71c02dd88c15201e8543729ce0106185f9cac41cb362b62f10183f06ab41cab2c19c3c72badd2810609837290e0101ea81a10998990a805f5281c7b063a42b41e6607257f0719dabc1d2507cf41a37))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x41d611c1d79068ac26776ad797997a40678181d78068a81cf4065b01817068982b41cfc073c84881eeb081f3906e801aa86ba6b81205eb0fa4e2001d77068a41d75074fc1f7467b069bc1b730799c196b075cdcfc02e990c15e64e2072893c1380257b241cb06726a80f90a106fd81bac5e75a04ef001d71072854d13841da5076ec19690648401908441071881bf42e0072072b83c0196207107006c019cc19676d2068841a6b0798c1e650a807ef418b9074ad9c43f42071c41c6b074b5ad41b730768c1927001ce600ba877041fbd062dcf076fc1d2966f07b881d23074e41aff07cf41f6e065e403aea1415e306a801d6c206062e01a6e074a81b240be0c2a41ae2081bf006e992d4fed2f40060f43078001f3a07dac19625ea07b073d800a607700ba845041834001d3306be41f375a207da0021d0c8156c075881dc1ca46660a557006fa82912e01d24001c77528574076d7fadcca41115a90c5942c16543109041b66074800062b401d0c4c1069881d364b706de818320b806d001cfb07ad12e8ec81d40101cf2008543406e614ca4107eb00068dc1b3b0659c1f2f06294507aec1eb90729d6ec3d18f446f37272ad57b063ad5e8207e8cd069fd1d40069060b01820124471061a01d366ec068060a83e72bae12810019ea06d901a6c67a063b16bc1bfa222060b805ab985b43b041efb (cond (Nat.blt j 26) 0x10738819780ba654807fa9942410090649c1d7907cc81d735ee6ad073c41929101c6107194de418e9075edbe41b750f40f3066f41cfb1819e1074841ef20fe2baea7f65b0418fcb9ea74a041db3017ad1b4282a181924075c3add4ca416a9073b41d634e2078cd2ac3c019b9073df73faea81066f01cfc07bb41a7a0f92b5fea65290449802e994810f9001ab106a9579806b86b607ce81e7617d62554a0819f062865101ad41f3962477776b076cc1de707cec1ea56b3066b41d3d073f5790fac1aa316b76d1d7c8ef01ffb5e54610f20a973180446dc670081b3415d077c80070f41c2f063a6e1398ac1076a8013e081c3b070cc18e70618c1fc04f71eb43e06fb10f4006e84193d072842a5d0a01320001e7d6ab6ad079b45d01f7006cbc6073d41cbf5bc623068c41ae306eed888193f071bc9d42a5c8601b97e42b041c696e9dcbfe4b05287cb42a041cfd01aa81b2a07dac1d22079d81db007cb01f2e079a05bc1ba6068e019e2064d029d90e01294b17d4372616010fda758057d57ee9f725a810719bb2590a415f8001f606a46a2075d01fa707c981e726a00086536042a14ca0100a8534057cc1f7b07294994506c852e82f045aedcfeb9a041a780dc9838057c099c1bff001a205ac27136a071c000758c1d65075e57b5cf458373fae281dcfb98a06e17992c163406be00065b41858 0x41b65072c55b119018716a50873208052e82481d7007d845b5f4fa017a06c85a81ebb2a58a4167f4f95a7001ff500eb943041bac07fb41fef6f84bb06ab828b1073f01cec071e0f075b0e5e51af0a9751804bf82070dd9fd5d41d332e12cc00286006ab019ba079f002e5c9c1071fc1f145d9028107c0739003fa514107cdcafe9b06a72d0a811ba85a921a04fe6172d0e8156d074ac01cc84c1b97e43b042a5cca010019fb067fc1d39064001fe1272073882838073b81f2f069a04ecd27300fea4507fa995241fea6409041cb70ba65280419aa066c06a41e70078dadd790ac185ba43a041de22eb562073f819b0ea6f43b042e98ca0101bd41f6007d6226e14a407495d12a07acc6e8283f064ec1dad6f317f30ab860a1e81cef073b7add042412af0a974180419ef074b58067cc1d3307c904c002e99081ea6f54b04007ced7f5af11fd8064d81da200eb755041b771802d9504177600ea65704a981b6307eec1a6f0678d8c198189179018395fb071b44a10067a41e670749c1c7f071e5264ba52a076ebf96c1067ac1d29012064c01fb85f76b6077e81de606db825624b836f079801ca2064c96e439d7e1a621001df944192f07edc28335f66b5478073e5e8490778c49019e50748ce067a41d2907be81a2512600fea650455ffb74ea2b06dd398ac146a070e81c6000a5213048078f40)) (cond (Nat.blt j 28) 0x106e919ee5f2d0e810ea001bfe0076432046e0283e0a1e828694b5073a4340dec97429041d6e6b3007b975429047219fc1d3a0a2c0922863907ac81a3801de428760dc9808041b2600b6427059b828ad98b420a0428fd073886ec9754906e5d502412220dc9738041eab973b42b041a306310041f43645bb075e4c9f25f90ec107101dbc1e6d0e8079ad6edafc1d7b0dc97580402a5d5015e75b7060955f46a0182b5b2168073b654ed8ac101dac1fb20f30b31a007ca48c01df1076c41d7b678077079ac1e690b433f1f56c1e7b060b53431241f2d06d6240bb7fd1c50ef0a0dd1d97959c1a88282167907ee86996c01ceb063fc6f773fad6811aeb54e62b0771ff9ac107388012785a943a044e12c01bb4001dbf0cba858047e41a740a901cbc1e3f06f9c1e730a2ac1e61337070cc2ac1f212280768c2ea5d60107dcc1f7107cd81b2017f13f068ebfa98ca416ed97ba63a04712a85ba63a0617298e810a1f81e7a0feb8580419e942c1280ac0ab073842e108601424b8ea94a041e2f06584007e841e38726078d81bbe4b80789018267fc00cb75604ffc1d65079a41e7f070a41ef71fe0bd5a31c1cb9072f4ff9d4e98ac1098f41e6606790000ba742045f59b44bc1d24077eba9fd92c1b9ea75a0400e00ba6218058dc5f45cc007df1bf53801ab30792ea06ec41ba756b15a918a01c71 (cond (Nat.blt j 29) 0x5bedb98371d0e01631065d41d6300283706f901ef20a4a81c260098633041e2b071cc28af0a4b41e6b07edc02d95141070a11e01d7a073f918802194c01749653a041d3e07cd02c5b816a978407bd1f216512509eec4981e750688c07bc1f107de8a845901c81fac06bd14121077d9ee04f437261201070bc1fad07e941b69123078fc9941dc282e2c1a2100854310428a8079b87b428b77b4182061c87c5fc87d41f64068881cf8001de7678121067fc1e6d7b30a29c19c3725d201424973b52b041c31074ddae58958981e71628075941f31ec96529041cf44385b90a96e16bf001de36740a3fdec42876070d595a71f00dca01daf075d725f952c1063062001c335ad07a95aa81da512f074cdba939980a6eca965904181aedb85af41cf05b5001ae907dbc9d81fa1243d81deb3a306cfc1fa3205c6a16d0ec1a85b64b0428e50a1c01c2f075be16990e81721eca6429041be37a50d86438041df8d8fca6a0407aa07aa01f6826f07de81ae200eba95043b81de37a512a12257a06cdc3c428a66c286a441d29547621a04bb98542906e61502410d25026f90759828bc548d19941ebe0699000709428a20a3b41ce532d5ef5fc07bcc1e7157d77f6b01216ae4b8078001c24206fd5d8286507d889a449572271750da97580486f46265fc0fd004310307ad0c4241775073b5100b6423041ce0 0x107bedc8de66f0badcfeb7a041d7a13b01ffc18c1e69072c41eb10a5ad1a81e6107aa48d01fbd2e4071ec1a350769c1d3957f664078fc283006ef48f08f419bf0c1f6d11ed59c8657466c0bf2007fe07cb81881e68072c01eb007ad028ec0a5a91a41e6007aa01ff423307ef0b8d1401e380608058c807bc01eb8072d9b071e81a34076981d3857e663078f8282f06ef08ec8f019befea9629041fa307dac3fadd2017b20065303059badfa9968156ffea63090599a12e98e8101b079841ca907ab5fe4296307a8428a9070fc1ca14a9081a3f681bf9001e240a4f81c3c0a5881c3e3028f56b5681e60072a028e407ad81ef06f8090bc7073e9cb41aaa01fd59078fc1ca707a9c1e3707ad41ef722a07eccae81bf7076bc1d33064e41f6b5f8009752105bffaea54a41739651a041e32074f01bb022f07e89d6e88681075940078c81eb007da90a5fe92941da2078c15d01b2c013078e41ca107f9403725d010dc7548041efd0a4d41c31070cc1ea57eb2770a2ec2939079dc0372a541225181c3400765300420a3a807ea0a1c81efa381e34071f01ea27e82740a2e01df8078b01eaa1ff07ea0abdaa4907d901a32423075e08073b99069f9c85d32d4a81065ef72ff96c1075a01d74524064c8007ae41ea11019fd075bc1d210ba62c84a963a042a58c601632638074cc1f33063b400a4b81de2))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x107a889b41ff62fd070b019f21bd06fd81eaa070a8be820a2e81f287a577c063e01cb80028ae079dd89028a8070b57c855b70cba758055d400a2b01e52801e77079fc1ce70a49c292307bb41eeb0a29828a21001d909010a59188419ee070a81bfc0a5f01c3606fc97bc1c78079d3ae9d8a415b3352d4c070001d81e7c073901eea060c0af029200a4901e600a5f11f41ebc07bc830a3d41cb262c0b662407c91cc5bc427a5769729071992076c9594494285cedd85cf41d70635001e2b0788418a96eb001830074079e81ce207ba0182e2ba07b98287d0a3f81e3e47b07bc09941fee2f507d801f2c40507ca9cbdbbc407ba828ba06706f0e9441faa072b803f99541061f41dbbb74e52b0519d78c1d3206b88072f07c9c2977078ac1a99edd90398e0769c5a00060b01c01e76072f81ee4060a89841fea2f147707ca01f3c0a5d01c703042653cad81ebe0a5e01eb6069d01a62070b81db4075983fc1bee06f6710675776790fec748059f81f7916fec7532904b78007fa41ee10a1e828f7078dc5b81af706bbc1be912457653e0a0f1ba01ca7141a7174a963a041c2a0cba748052a6e9f996c1072f007276eaba7e64b05195cea58a810a4bc1d3d075e5cb5cea4868172d0018210a5a41941e6b072cc1eb70a1b828ef0a5ad1b08d81fbf2e6078ec18231662c1ef307aec1cb9077fdce03 (cond (Nat.blt j 32) 0x1001e1c989b01d43c01f3607ea8025d50414f607bd4c0a1a4dc1eefae550a41078c81de407db848d78860a0b81fa6065b0019040417b3077bdc89d4e586c107dc8371d4e01eb754290429c0074941df17e9539641a041ff20040a184da039d3b81cb7069062844fc1ee332d06f07e84287f07ba41eed0680600658c1d23079d41de377a7e70678dfddee81e2307fc401d509c1085d58881ebc1e700287d07b9c28774fb66d6790018a02b500187f1f800187e0e400187d0dc9818040061ec03b2600100187900dc984040061dc03726001001b7f00db98004007b9c88c00a29d7ac00a2c003aa18810028b000cb8520400a388026190c10028b600b76430400a381bf800a1f403a588c10028bd6330028bc6fb0018640a84af071e09e4282232928186212024706da828b107a90bb8286007aa81eee22d3272ef7b8073902d97fd791598df41a7a11dec1e3406ba85ca9e64b0616a50a81001de1067cc307f062001e3006b992a1c98007ce41dbf067c45e81f41db90f800183e27307ff0c8c4060f03e81e7e2e807fd81b6a282881ee80a2f81eb073f56900dca86041a7385a964a046856f00060ec41c1fd298283707a841ea507b949c01ff93200a2f41f7d07cad2a5dddea1dfc297f069c41cbb0778c1d75063ed45d882812fc52f1a9670071e3b21cca411be07aac0060e0407cd81f01e7a 0x5a9d2c41e6b069b4007fe82a3007cd01faa4367a4060b81a2a0a9bc28227a906606ea01faeeb954090400b407f981fe812c5330a3901f2e07ca81f320690a298eb42a30073f1af01d2c6cf30c941f28081d68078a1efc182c5fb068a0183c079a0283607ee1bb418e60a0f8dc81a19a06ec8b41f22001ec1fe3066841f3906f26c073bc1937075941eb70a3e87dc9fe6b057ae9f2192810c032a58c10c1efe229012b98886f8ddc0dc8fe6b042926ba9fe6b04032a18c1dcfba8a041f3806fb801100a907ef5ac41fbb12152878287b3a200feba404207ee0197607cb8186826106b064b07d41d3a001cef0a2dc1f2107bf41f2507dec1d3b077edec81a217ff5ee067ec182f078ec1e2f0a0a41fa56e00a0c5b63b07bec1c7910bf5ae1acdf980343f94941cee07bf01f2407de9b0a1e0dfd8071e0bdc406c06598197a854ba2b041a77074e41df9067fdae1ff41e2d0a09d92e886816b06b57e3003ec1f6160287537c07be4a54bd028e80a3c8807cdc292607ca428790a7fc28b307bf41f2137924d8818a7177627975a63b043fadd601c8ea97a07faa582410b73ec06ba41d5fa81ea106ce7aa7d92c10ba942804006ed8183c7b10b406b9800a6c01f7d37206ed400f24f9073881e81fac07be0f0a1b0dcc9b837b3079f81ea006da01faa065c01de807ae9be1fcc1f7822dd7992c10ae)) (cond (Nat.blt j 34) 0x4290007fcc8c71d790ac11290a200d16b5720600a0dc29ef075d41a632802a58d0107ec03c8282407c741e324b606ef82a4c86010a58029360a60a38cfa8976f1e10648c2867107069e6e4f90ac1660068801ea43e6081bb44ea069d0aa41aa607dd80072ac1ca92a807dd406c28320a7a85981f6407db028c28e03e7061d5d6508681072a402e508c12a5074901f72066a800a00a2f4f9050a4e8293016356a07ea43ac1ffd075616078ac282f0a79c1d6d068ec20c6ec18fd4af06eddda429e007d8428fb07afc1ebb0a8d49d0193b1fd2a53e107dc41ca527506ebd39400758819f44ac07c9804ad85a963a041bb4766004fd5981fa50e707fe41c5448193f07fec1e270065403041cae07cf01fba07b0a2e0efcc07ce81c64337066f803fa90c107594186c07aec1a310c283775ba43a04fe428300a1b81bb606eb9edd4c4013b56207e8438c1ff506d40e0780a2d4ef01f39241f37334fea96490418a207da0193a076d81c60066e8e8bfa904241075841a2f078841ba507cfc01d48581060e9d6e90681975a41b05d658ca8163ba41a041fba741ba84e33b273a067d8013353a07de42ec1fed0652060700a2b4ed024ee07ca48d0013253907de02e81fec0641c507ff829b607cc01f3807fc0beca964906a5b2d2c1070f8dd81df2073c01d018ea00b9403051bc1f3d0a0b41b73 (cond (Nat.blt j 35) 0x41b7906088186508187a06fdcc0798c1ffd0100a3a82ae307a982ab20a2e069828220e106bd028601a0543961b0418f307fbc1ca5eb9f65b055e41ef6002c4282d3468c1fa90a9c41d3d07fe49075bc03990841067e019fe0f70a994706bd818750618c3fb10e0100e742104186c00ec42304039d49410dc42180419bf006075a05f01f360a1a81f26067e909c2c818ea0050a9a41d350a0a428a50a8d85ec1f7906a941fa10a19d0ec1e3f072ac3063a418620b106b8500a8f0407a9d1e80105e81f7807e8029320a8a83b83b01e64075b819fc073a01caa0a7dc19703be0a0f82828063a018e0076801bec07ea01a6a0a2b019e0072f13901d3a3f8075e17068f01a387a01828a40b04a4531640b041abf07bc418600a8e81aa3381ea50fec738051dc017707dd41f7d07ef42d028f13f857e0ff0a0cc28310739c2a41b028630a7ec1a81e3f642a594e011c1be80a2a0c0d00a5bc1fa20a68419bc072a81d362a74dd4e50ac10a1fc2ad1fc1abb07bb41eb106a959b40285d15ec1fba0fc0a0b82981a419c1e3c0a0c01ce458506f9828a60b10a3b8fd418a35230a080192e3ba0c1eec06a90852b00eca7505aac00670a0f829ef062841eee2148431d90a0117157807edc3e4282b0a3064078e4282d0738530a96528041be20a28829ef07db82b428ea3f100fe64504a80791d72d0a81 0x17f2368069a11a81801d6c06591f06ef828a21418e4062a418bf681cae0dc8508050ca165882814bf07af01f28581b386a66a51e4064d829b7feba929041fe50040a2801c819600789828b46c1d681e80a6801cac00eb980041bb3069bdaa029b4068e41fe3082a2707ff50dc1927002068f01ff40a9b01c018b8061d51b8192800206c06f076c419bb063d01f3d001ac1b87901fea743078801ea8076c001d90d010638d09d5c81cf352d7e95c1de106a9518406c2ab206c1e20a5e81fe407fa028280a2802a630a2b8287a0ab981841faa077804dc2aa506ed018e30a3c81b36007543605f9c314c860106006a881a7406243e501e68064e01c2007bf930cb42180418c03ad084100eb4230403ae49c100eb94504286b06df419f500ea923046068c028b625d46582c198fec5a0437144201c5e421a0400a1ac18ad062a01b2374ba92a046b82670061cc192043c00196d0a7801834362070f509001b207fe01ba40a8e1c0ef0a4b10cc1fe0061bd5c41b7e068e19cc1a24090e818f40fc06185bac1fe84221006ac87a962a050801fe6dcaf98b04007ce10e400a59418f3c8eb97a041fba002a6a07484286f0a2f401d4c94106ff0014c8481079b41f710a18403d21828ba082874062dc1e6c066981bfa07cf0286c0a1e01cf60050a0c42a624469c1fed075cc60a0fc19fd0fc0a9a81f6f)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x41ffa00feca5041cb96b00d84218040361d101d8eb94a0763aa5281066adf9d0a01ffd6a50a7b80309081ce01620a3b02b24077f81abe37c0a6e01eb8076d0e8818280a09019b8064e0eb019ba069c018f862a7f2071a0ea818f706df92881be610f98506da002c837b0a3ac2b23077f429b50a0b4282b062f1881db01963065941cc03fb254107ad81db23a006ba81826073b01c660a089ff19ec19b6064d8ea0ea81b7c4a0066e16f76ba6128106f8c1f310da421804f8a9325ca810040a6fc01429670040a5a000c29b30020a6d004428ad081fbd0ca0101f40a6b01a6a342822064e80181f4f0a2fc2af7077c428ab1f307fc429ab0639850aaf41f37075cc2ab407b941961064e419c1eff0a084f941ab106aec3101dad066d4292906fdc1f3b062c47b41af7c74e52b041ec18b84f1062e4007b3428bd0abd41def1f1075c41951bc1ab3069b42ab90aaec2ab207bf52a4193f07b8c28a907fdc1ab56251e1060981e3f062dc18270028660a1f828fa1267ff069b9fe428aa7fa002063882aef2c1e47bc1ff50a1ac18f006ef43f43069ac193d062c01cef062ed79028a9076a41be30a1942839078fc1b002828ba0781ee07fd01c3e5be07aa81f320a19018ef0730090a2941dc7b428330a1a41bbf062ac79c1b3b07ca41ebf062c818b3062d002028b80761ec0a6901fee0a0c82af4 (cond (Nat.blt j 38) 0x1009743505ded77af61eb9a06dfc02a480c107cd8006e0acb42b2f0ac981f714fd3e10a4c42b690798c28ad0abac283b4b64b50a79419fd1e63f706c84fcea5b2cac185a731a05ddc1f317aba96b20b05cc6582c1001a41d340778028624e0001a41a070a4ac2b63078f428f7079e428270ad9c18650a0065881b2100c5434041afe069b80372940100dc850043fb696010fed8580440018c18828f1079cc292506af41aaf0699c2867065fc1db90ac07095be81aab082a790a1bd2a419790018428f006ab828660668068c1e7806b802a250a0d02abe064a818e74e0065e800600a3bc1fff060f42923141db70739c19af0aa0a1f4192a070a4025d08c10a3b0192e063d0293fae50a410a3950e58868107dc01f7206e88281bc1bbc8b819a00a8841b0283001c0acf429210a3ac1ffb060e42b3b0a3fc2b37078c4287b541cf506bc418ae5028750a0d76bae62810a19819ec1828ae0a1e363ae5e8118361cc601070882afa0abe02af13ba07cf01b664e807bf9d9002e480c1777731920b0405828f90acc41e2b0a3941ff5060cc1aef4740acd4ea42b370a3ec2875060d4ee4ee0ed071440cedcecc361d0e013e5066d81e6c001ba1076d41da50a09c00abd0506fe81b763b20120a3841ff10a10a3d42b2d0789c182f06bac3214860107ee0ee00070fc1eb507aa428230120a5a819be 0x106588369d0e0106bdc036a5d0157deda96590400a90a6c01f720729018a1078e818a90a4b818af002a019c29a13e8065c829af4ed0ace02937066dc1d290a38d2dd2c400a7078c81ca00a3c82aab0a8a82a364ec0085435042b360650a4d4297f0ad9c1fe13e6065c02066d41d270a3852d52bc00a50640a5f81fe03e5065bc2b660acf41fa8078c01c7e0a3c01a360a8a82a340a5a02ba0079e82872471068d2a12d8ec146a4660a6942472064e55f018a54b20a3c429b1078d400a30ad901f6c07ef81c7e061ec1e340628c2928062a400a20a5942b7d079dc1b3b6840c1e2d985b63b041c7a0a3902b24002879066f41ee14f4001fd77829620ade81e740a2f82afc0a4c0fc81e01dc1b340a1e01953d828aa0ad802b3e068c02b3707e88806ba050a1b139d39829f6068b87dd0a1ebcaaaa5ac86c14234b63ae9e8107d881a4194199d0e586c10667bb001ec1f8293e0add81e7006cd01d34153c82b3a0acf02b3307df94a861d2e41b304c2b2f21a0a2e8292a0a7a819aa06e068c0a2320cfe019c18819fcd8ea97a041eb142a001e41f622428b6063f0fec198fdcfe800780a4ec2b73079b41b31074c4037215014ee0acd82b380acbc1f7a526853921b043714c60107cf81a264b306ca82926342b2900753230428b300a7545042e06066894f2a4a810828af063bcfd1f3f03f3001e7e)) (cond (Nat.blt j 40) 0x10cba84804b064a8af000ed0a6c02be807b882b0293a063b819a206eb829e400652110429f50a5c429f30ae901fef07ed419c297b0a2ac2b7c064f8292b0a79c2933541620b042c81e6e1c1eee0d841080420a7ad2f13d418f0078ec19a80a2f56bc18c18a34b54b6003a429f007ec92ac19ed0d975480418f4ed97329041825849731a0400e80a4b01e680d8431805cd8ec74a07639d52810a78c03fb1d41fe7532904007ff01ffa07fc81cb80729829260a4910f82981a6007d981c2207fd840c00be07494286f07dc4292b00296a065d9dbd2ac2aa1069b028b00a2a81961074f9dc01935002f02baf072dc1c3d073ec1e6d0b00a4a4307c8d2f400bb0aee02b6b0a9801f6a079981cb40a49829200aafc1a6c341fee070f830aeb81cb6070f01cfa079b0292807c892f363add2810ae5336fd0a3d529819e9002f02e429680a1e0192b0a8f02a684fe63a6b80a8f81e0297c102a28067a01d3a0ac0a4a93a0193163462976c1c25d08601d8ea73a042838336002e41d429650a1d428a30dca838051c01a64a83b62b041afd4a20d8321804806bf8196cd8e973a076bb25e81065ec2ac283ce97f54b0400b20af241e3a072a028fa069802ab30a3d81d780a8c82a340a8f8a06e0a5c82baa07a9029a83ef77e065e480a1f11ec1a3eecafb9b04b474d8eca7a051bc1af60a6b8547b (cond (Nat.blt j 41) 0x44b429bc582b3e06ab81f647eb0add82b2f0a6f81ba2d8ec75a07b1fe9ac1068ac2b760acc55d8eb95a0510a6f41e6f0adade8c1f3b00e65450428e80a5a029ec0a8881ab80a5e828f60a3d01ae80fc778076d363aa56811828fb0abb01e7995ba64a04ea0283c77f53ba62a048066f81d028a7d8eb53a07ad7d92c10029b20a38829e607c00ba95706a56d92c10a0d294ed8ac1770839542a0419b706d0a28363a94e81ea5f64b040063ec2979532060b41aab0ab8028e90a3bc1d7d561060ac182c003ec19fb0ad982b21064a029ac063e8293a0a6a829f40aef0283607f910ec19b8066cc19274ef067fc1e6c5310a3b81aaa0740a3a001650e10ec8538042b2a06db036150e01003dc2d829ba07dd81e6e075f858429340a3d019e1742960b0419ee066e4215082011fa06da000f40a68c28b30ad0730ae901966081e6b077ac1d7b072fc29670a4d5b805a01ea507cec2961003cc2c829b60afc16066f42b01c81b82bee07ba02932648c8292c0b9068c03fb662010a49c2af85030acfc2b2d07a8c1aad754b63b042a320a7f81cec0a4e17a828340a5f82e17a418284bf077801aa00a39028be06a003c02bc29b30afb53066e81bd60a4a41a2d0b60a4942af64828fb06a842beb07b942b7b0a4bc293d063c419a5101f35073a428ed23e070f41e730bd079e41efd0798439436a5d201 0x107980d883982964072d81ca233c57e37c0a29028220eba738041a2c07684196b3220da9648076a794ac1005b85bc5b41a370aec029f20a6e803299581fe65329041fb2065b003f2984106ca55ac2c7c0a294287d0a1fc28610759c233a0ae06abc0743a61b041d31073a54b029a5daeb74a041b305f2163074a01ca6524005992cd2d01ff90a6cc0165067e81965075801c2607bd829ea06cc1e981860065ac282e072c01ce256d06dd0006ffd498cac1aa90058c2bee0afb01c3807ea01fa6074f0ac428a00a0c81ee0130065936badd681066b8dcc1962069c4197e065a152a58e810da5318043729520106fd8013e0f70fd0a8842c3907ccc2aab0feda48043e83fb6a2010a4a40372908100dca52040372a08106ba01bf606ea01bf006ba82b700adb829bc0a6901a2873a063e42bef0af8818c2074c828760a0a01ee4064e82e96ac1bf2064fc1a3e004e029e7064bc1a380c20a4c56bc2bf90afdc2bf00a084283b067d579c192c0e3004dc192e4a707f981ee2075d92e018fd4f5001ba90a6c56b01a39069cc00ee0b40a6c018829e67c206ea01a385ab069c801371340a795e6c19330a78c28f30af9019a60f30a7ddd0ad9763a5d68107ee81eb61cde818f606e9363b2568112c076d7fa5cca41062e83067ec19e9fe97429053b93f92c400a2c01d6ee97f64b05cc8012e130))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x1069a81a65066e56841ab100ba213042c590e886c1006b46a82a3b066a41bff08543080419b60a9b02ca407df81c3e1680a7a02a380b1a82bc2c610a1c85dbb69d8a41072d7fb1d8a410a2a81a645b652b3b80a1b36bb1d681076a419b206ad57b419e20da5438041beefca7629041bf30f90fca538050dd8428153a961a041db400680297d06b94ab41a780b1842c3f0b0e028690a28c1a3d62f066b1eac017f0a8b8293e067c4207bd81e76078981d6a0a7c829e076b1f307cc01fe60a7b0017e13d0a9842c7b0e1069a02c7907dcc29bd0a8b42bfb70906cb4296b077fc20aee41f2f06ce42abf0aaac1d796770a3842a2b067d96ac18b5068881e6d0a5c4017d06cb0296a077f8187d00a9757041fbb0a6f429e113b0a8fc2c790bf0699829e907f9c1fe357d081a3136c065f41af506b8428af0a2cc380017e06ca8296616e0a5a029ba1680a7802a3e0b1d81faa0a6e050b4066981af60788023ee0a2b83cc3d02a7c0a5b8187e0acfc007394f881cfb06ebf67add2815a10d94218041cb957b5260759c1cb10a2fdefc07e37ed0a5a82b3b0140a6ec1a6053c4c2a77491068d050a78ca065dc28b10a2a41d61101d3f00a97440419f200a9540041aa358036356106ae01a2c005c82bad07f841f2306cb41b2b075ec2ab30a9fc29ff56066b0a2c428b566a062a429e506adf6bae5e81 (cond (Nat.blt j 44) 0x41cb773107f942a6506f941fb30b1ac297b0a5a429630aadc1dbd07cd42aab078e42af90075321041a3143121dd5d4ed0ac133907cbc1f2d07bf41c6507bec1f210a79c3f41eebecfb98a05be01efe0a7803d4365cc60107c8c1a383fd06bec30749c1aeba8db75a042c02a81a364c3007a828fd0a2cc1aee064a019f6002caa07480c57f007a02c3c0a4ec28a306ef429730aabc1f2d0aa8c1e310abc41a2a62307f941caf72907ef42a3d06eec1fab0a9ad7f97f41b770a6cc01e81e70aaa82a760a8982ce207fe01fbc1a61a00aa0b30ad803fb612011a400eda870429f80a7a8c880372108100dc85204c982be5071e03c81ca2070d81c7c0afa41942a760a9d019f00bb070e03b419019e268cc570aba828f2548c1d4f58ac14c029951413c1a7957414cc3b69d82411b100da756057b8fc1b06bb81a36070b95d54ea58a81006f47802aa00a4f85f02a6c077e81dfc0a9f95d002e5d1c1d9eb75a041e829340d954280436948601070a81cf0155a6e5fd92c15e712b06ff43b294e0153a942a0401b55605610ec95380401b31b61b20aae82a6607be02bf4060b15c41cfa3fa06de03b150e010a5ffb3e9968106dc028e65b5060a41e620add429a4001fe70a4dc1b29069a169c1cf75b5006c81c240a8f82d03b1d4e0107f8c29001ad066e82a3e0a8f02aa60b19428e00a1d828b04ed 0x41dae07be829f046d7342b5007f02a6f5828b76370b1c01ff90738dcf41ff1102ae70a0bc29f906bcc1f232670a7fc1cb1067e41cb50aeac1b39686e878c7902ab10c361c8601074c0292e06adc1af5072c81cb606d817c86d86e07842a260a9c02ca6071c81c3807ce01ef807ec91ac29ee2b3732007e828b56350b1b81ff707385cec1fef0a9bc2c75078d41e3d2e3070dc28b3007e530a2d18d01bee07ef02c741c2ba80a9b029f60a7c860a69029720ab81c909f01f3e0b2a42ab4069ac1a6607c801b3e326081e62074d82b22007e1207eec60a9ac28b36330ae9c29f10b1cc50a5c5c8c2ca8069a81a6507bfc1bed0a68c2abf07cf42a7d0a7d49ec2af927706ad82b2d0b0fc2a750a9ec1be50a59c1beb0a5b42c6c0a5ac1ff5072fdce41fed0a9b42cb50b2c0292b0a38428fb6a7073f41b7d0bd6b40acd41ab46ac0a807bd4369d4e010a7a98b9cb9fac36a596013a8da9e42b0401f40a7c428af62f0b1a01ff1072edcd41fe90a9a41fb70b1bc1afa6f30b1ec1efb07ce48fc2a790a7ddbd41c310abd41fab2772a8007ccd0a2b98b82c6707fc01cba73407fa02a6807ed828640b1b81e7a101af96f30b1e81f3407cc82afa07ce0019504c10a7ac1b2f1210a9dc015084010a7d81f226f20abe81c2e0abc8307ea10cc1d782a519bf08007c07cc1e772828ab62b0b1901fed)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x10abc829ec07288ce8406ef01ea2071c97ed9d41c7808b941a2a0ae06c941d91cc1b3a00a2fca96cb0b041ea2079911c42cfa06c8d1e41a280080a7dc1bbf06cd6ea7d92c1fba9609041aa10798402271052600b09c1ea60b3c01cee0b4802aea0a3881bfc06fd198829b20a5d9da02aee074c01f6c0ab881e700acc0ac4cd1eb41a2406cb830a7d01bbc06ccbeea59241003079e8bb59b4af0022408dbc1f6507cac29e706d841eff0a8a41c610088dd0b1dc28be0a0818f81cea76407fe02a782c1a2006bf41cbc072e8607aa8207d901c7a06d801f200a8a06b429f6072e01c601be07ce81a7507ee87811945101bb400888507aa5c07f9428bd0b1d81e65662666082a277b806cfc1da700885b0a2f18f02c7507ff81ce876207fd8906bec1cb823906fb81fe406c9c29700b3a01cac1bc1be0c1bb206fd02976661665079904067f81cba0a9d81eba072d98fc1a73463081bb00a7f198dca5e941efe0a7d00220202aeb6828bb63b0b1d01ffd0739dd841ff50d7881ea7067f41a6c5a906cbd9a001ff081ea6642a2a5771e5007f980a2e58e42c7207fec1ce573f07fcc606be01cb5067ec1cb70aba41cb90a9cc2ca906fc41fe10a0c42bad0aacc2a710a7ec1af507c941b6326906ced7d42a21706e41cb31bc1bb1e51e41e60a8a45101d330a4c41aba0d8f81b246620a5cea1ed0ac1 0x50d41b2242f6720adc41ff526c27b07b2a9072b5aac193600a0610a8c01bf806dbbeea58a4100521e109842a7e0aad01b670a0908801b2b0b5b9e882836073d82af0078a90c81af60769829740a4a81afd06bf81aff01d2600c1b660a08c7fc1b2a07edc1ee70abd42a7d0097421041e2822243006bd02ae60769088c2972004701ebd004141cea00307bd40082c3b01823a0b1b42af10a8fcdd42bb306dac1b6707bbc28e507c8c1e770a8cc1b7722a07ec41f6107b8450a9dc1ffd0788c7e48980088f028260020b48c0548dc30b1a82aee0a8f0dc82bb206da01b6407cc828e207c809c01e740a8c01b7422707cf8a8616590a810122354c2cfe073f01dbc0b0d41eb4081e7676e079e81e780a3a029700a3e028f00a9902ce00b2b42af80ab907d028ac07aa018b926e0a6d85e029f4079802a2827f302afa079d01be407aa81c7a072a82d28060d988cd881be6072819f4a2ed068c81b2d0b647b07e06d8802344820a8b429f7181ea707cbc2a2753d26d7ad27e06f94e011233076e82cfc0af882bb607bf01db806d8003eea5417ab60da4d9c1b3d06f8c1bbb98b421a056ac02e615410a7f41f2b06efca07fcc5cd1d42d2d008bcd0acd002dd0981076e42c2e07ab42cf70a89c29f10a2941ea107ca42a21062c94dc99de9c1bbf202d2907fc402d908410a6b85c01db60aaf02cee) (cond (Nat.blt j 48) 0x10710b681ed02868074a01b790a0d88c82b220a981a881b7e07c900581bc1c09c82b774fd0aaa42c780a9fd306de028350aac41fe10b5fdecc28670b3f56c08c41c2107b9d5e18f9ae82ce3202b736a81770ac8c20b4cc29ad2260b4a9180297512e72138006e549c5806f482d7e7b20a1981d2606b8c1b770a0d08c01b3b078e04b440658002a588810a68c186f1b40768dbec1e6b4b10ade41b7d0a6e6e5fd96c1001ad226e541b01bfd0b5edebc28630748c1ae006dd028310aab41f3b33ea96cb5b041ee40829a0061b01da04ae001a41a9326c06dc8282f0aaac1fbb075e48ac1b361e473e63a072dc026c3c1a1226b381a41bfa06dc4282e0aaa81fba075e02d787ac0a1801d2006af42afa0a1f02d21074998b41fb8a65b63b050c42ab70798c58840cce81ee14b0072d65cf2cac1075f17b97c82f40065268241b6e0a0ac2ce5064dcf80297b06c802d802c19099c194e06db4282a0aa981fb6075d02d747a80a0f02cf20b3902d281fb3bf2ff0bb00a063349981902a731c1b6c0a0a42aa507ed41d730b5cde9c283b0b3c48942ce30afd42a630a9fc60b49c2d250a6842cfe0a5a5bd4407aec7e9ab826323be06bed0d01a731e40a2ac2b671230090620633099480b3f429680a4b81b6b0a0a02aa407ed01d7222406cbc1f320b5c9e98283a073e82af40b3881a3d06c8a10e486c1 0x400c20a307be000c2a670030a9d80082c25001ac9fc1a050a7c83081e0027e2a006306706a07e0a7cc2cf423f0aafc28f707aac1ebf062841c310ad8c78c2b65073d4eb42d7b73d0a68c2d38077e42d610acbc2a3f0a7c403ed91c17210b6a81c2e07bd01ce45a3073a9b9c1d0cdc1a7c12006ddee5fed2c14e406eac007a06107b06427d081882daa06e8c37be0a1801c2e0739028720aaf08f02ae806db01b6b074c81fec069981daa079d97f82d3e077801e645fc001e82ab53b207d941ba901f07806227b781e5c06e84283e0aae81fea076a028f207a982da87bc0a1c01d3006bb48e81b650b19d6241c2a07bc01ce029b8c2a50860107aedecc1ea70a694292d0a6b4031d0941009742704025cc9410ab901c3c077880371d1015fb0dc4308041b2d633543760b0428bb63a181c3f06e852d400705da273))))))

theorem ok : empty (outer blk 49 700 50 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 49 700 50 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1726 : CC8.value h 1726 = h 6 11 14 := CC8.value_turn h 6 11 14
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2476 : CC8.value h 2476 = h 9 10 12 := CC8.value_turn h 9 10 12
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
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1726]
      cases h 6 11 14 <;> decide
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
