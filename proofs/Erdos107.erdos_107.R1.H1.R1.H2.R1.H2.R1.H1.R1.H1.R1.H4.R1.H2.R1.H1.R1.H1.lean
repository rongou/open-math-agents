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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,true)],[(1400,true)],[(18,true)],[(2476,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400ff00cba670400fd00cba6504012000eb9650400fe00db9650400fc00db9630400fa00db9610400f800ba9670400f600ba9620400f400ba9600400c3b4032e194100f0f000b98610400c3a4032dd94100d0ec00b97610402c02a5d941001e40321d8c1001dc0321d841001d402a1d841001cc40098765040071000001f040261d8c1003d0032e5581001ec03e1d501001e40361d501001dc0321d501001d40321d481001cc0321d401002b0032d9501002bc02e594c1002d802dd9401002d0029d9401002c8025d9401002c019c021d940100280032d9181001f8032d91010028402e591c1001fc02e59141001f402e590c101b008754604064021d51010028001d95181001f801d95081001b8032d8d0100000003c1008763504038021d4d8100c0087534040073007653204006800b962304018021d4981004008752404000000af04021d4881001a001d949010019801d94881001c402d0c941001bc02d0c8c1001b40250c8c1001ac0210c841001a401d0c8c10019c01d0c841001940190c8c10018c0190c841001840150c8c101f0054321040000009f04032d858100400b9617040000006f0402e5854101500432170404c010c85410110043213040000002f0401d9408100a00621020402001484081006004210404010010840010000002fc10032102040000008f0400001fc1 0x4321d4e01008e832d94e01009d032e50e01004ac32a50e01005b032dd0e01008c832d90e01007d421d50e01006b421950e01008e81d950e01004903fc32a60a010099032e5ca01003ec32a5ca01003e432a58a01008f832e54a01003d432a54a01003c032a14a01004d032dd4a01006fc321d4a01007e032d94a01007d832d90a01006e421d50a01004a832dcca01007c032d8ca01006cc21d4ca01005ac2194ca01007e01d94ca010089032e5c601002ec32a5c601006a421d506010069c21d4c601002d432a5c201002cc32a5820100684321d4201005fc21d50201005f421d4c201006d832d88201005e421d48201006c832d84201005d421d44201006f01d944201007942e8842010078c21c842010078429884201006fc25884201006f41d884201006ec25484201006e421484201006dc1d484201006d419484201006cc25084201006c421084201006bc1d084201006b419084201006ac15084201006a420c842010069c1cc842010069418c842010068c14c8420101400fedc50404803fb704101000edcb70403803b72d4100c00edcb30402803b7294100800edca304017600dcb9404034032ea4c100000017c100edc870401c0372610100b00da98004024400ca9840401c000033c100ca9820401002ea60810000000fc100ba98004074032e5c01001a803261c41001a002e61d41) (cond (Nat.blt j 3) 0x100eb3f90c864100eabed0c864100ea3ad0c864100e9be90c864100e93a90c864100e8ae90c864100e83a50c864100dfae50c864100df2a50c864100de82ea610c864100de2dd0c864100dda5d0c864100dd3d90c864100dcb990c864100dc2d90c864100dba990c864100db2590c864100dabd50c864100da3950c864100d9ad50c864100d92950c864100d8a550c864100d81950c8641007bfb72e8241007b7b725824100c93b6e5824100c8bae5942410079fb72d024100cd2d50c82410131e3edca1090401e1edc61090402f8eb961090401e50fec9880401e30fdc9880403290dcb9880401e50fea9880401e30fda9880400c6a80086ac01bf1ba0dca9880401bd0eba9880401bb0cba9880402bf0fecb680402bd0fdcb680401b51b00ca98580402f50cb97580401ac0ca975804027a0dc87580402781e70cb87580402761a30ca87580402af0dcb6580401a20ca965804022a0dc8658040087ac022717a0ca86580401a017b0ca98480402e00cb97480401770ca97480401750ca96480402ba0cb95480401710ca95480401b20cb754804023d0f8754804023b0d875480402390c875480402720cb654804016a1650ca98380402aa0cb97380401610ca97380402a60cb953804013d0ca953804017a0cb85380401360ca853804017a0cb75380402250f875380402230d87538040221 0x100dbfb72552410129bae59524100dafb72e8a41006e4da7b7298a4100d9fb7258a41011fbfae58a41011f3b6e58a4100d87b71d8a4100ee7b65d8a4100edfb25d8a4100ed7ae5d8a4100eceea5d8a41010846e7ae1d8a4100ffc6e6ea1d8a4100ff4ebae61d8a4100684cc7b7290a4100cbfb7250a410119bae590a4100fd4e9a61d90a410118bae58ca4100fc4e8a61d8ca41005fee614ca41010f2e594ca41011c3fad0ca41011bbae50ca41011b3aa50ca41011aaea50ca41011a06a2e610ca410119ae5d0ca4101193f990ca410118bad90ca4101183a990ca41010fae990ca41010f3f950ca41010ebad50ca41010e3e950ca41010dba950ca41010d04fe6150ca41010ca9d50ca41010c25d50ca41010bbd950ca41010b39950ca41010aad950ca41010a29950ca4100adfb72e864100494ad7b729864100acfb725864100fabfae5864100fa3b6e58641003efb6a5864100aafb71d864100c8fb25d864100c86ea5d864100dbfb21d864100db449eea1d864100dacbf2e61d8641009ffb72d4641003b49f7b729464100ed3ae594641009e7b72d064100ec3ae59064100ebbae58c64100eb2e590c641009c7b72c8641002fc9bfb7288641002efb698864100e93ae58864100cccb9261d8864100e82e5908641004aae60c864100afa61cc864100deae58c8641002e6614c8641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1014cd7bd0e194a81017b550dd8ac1016f97ad0dd94a81016b9cb2d868101588bea1dae86c1016be596e86c1016b6592e86c1016ae58ae86c1016fd0cae86c1016f50cad86c1016965ae9068100b9214a586c100cb60ca586c1016d50ca586c1016cd0c9d86c1016910dd946810168909d9468101680c9d94681016ad0c9946c1016a50c98c6c10169d0c9486c1015be592e82c10168d0cae82c1015ae586e82c1015f65ec8428100bce0e50828100bc60e584281015ddd6484281015d5d2484281015cd0e484281015c50dc84281015c50c9842c1015b551884281015ad4d884281015a50d884281015a50c9442c1015950d48428100fdbfb72ea4100990fd3fb729a41009f8988fcbb729da41011a8fc3b725da41011a3fae5da410119bb6e5da4101193faa5da41011888dbb6a5da4101183eea5da41010fbaea5da41012b0f8bb721da41012a898bb6e1da410023e20129c9848afb6a1da41012948ffaea1da410128c8f76ea1da4100edfb72e964100894ed7b729964100ecfb7259641013abfae59641007f7b6a5964100eb7b72e9241007eceafb729924100ea7b725924101383fae59241012fbb6e59241007c7b6a5924100e87b71d924100fe7b25d924100fdfae5d924100fd6ea5d92410118fb21d9241011847eeea1d9241010fcfc2e61d924100dcfb72d524100784dc7b7295241 0x61f2a528101ba25f2d928101b9a1f2d928101b92572d928101b8a172d928101b81d72d9281019d10b21dae92c101b86596e92c1010aaa1ee52c1019b909a1dae52c10109aa1ed92c1017ee61ed92c100fe2616d92c100ffa1eea528100ff21ee9928101ac65ae95281015db72390ec1018fa1db24ec101a9a1f2d8e8101a92172d8e8101a89d72d8e8100fc2a1ed0ec100f92616d0ec101a86596d0ec100fa21ee90e81018b96fe1da50ec1016f61e594e8100eea165d0e81016e61e590e8100eda16590e81018921db2cac10188a1db28ac101a9590f28ac1014f6132a4a810199a172d8a8101991d72d8a810198a132d8a81019820f2d8a81018f99e50f2d8a81019dd0f258a81017c0ea21dae8ac1018f6596e8ac1019c5d0ee8ac100e92a1ed8ac1015e661ed8ac100dda616d8ac100efe60ed8ac10199e50ed8ac10199550ed8ac100dda1ee98a81019850ee98a81018fe50e98ac1018f550e98ac1016d8dc21da90ac1015961d258ac100d8a15258ac100d8214e58ac1018ccdce10e58ac1018c5d0e58ac1018bd50e58ac1016a14e61da50ac100cda14e50ac1016914d61da4cac100df60e5d4a81014c61e594a8100de60e594a81018850e594a8100caa165d0a8100dce0e5d0a8100c9a16590a8100dbe0e590a8100db60e550a8100c82165cca81013fe1e58ca8100bf21658ca81) (cond (Nat.blt j 7) 0x46f97999f19816d0cccb0f0352cd6e003a06652ed5e36f0426330edb621906a0ed8ac11b367763d26d216c4a0ed5b54b000ba9780036ea5c16ee6ec4e642236e32c00da967058998f918fb6ea5a410cba97805b960ee98a811b9671637267729641a042ea50e01edb6419043916b129c04f86a8edcfbab0404f6dcfebaa0406a4dceba8a0402e56a2dced98a0406a0dceb98a0406ac67edcea98a04067cdceba7a04067adceb97a040678dcea97a0404f8b8ea97a0407addb9fe6b04073c87fdc6a04073a87feb6a04073887fdb6a0404bc66cdcaeb6b04066adc9eb6b0404b6da9eb6b040666dc8eb6b040664dc7eb6b0406bcd97eb6b0406bac97eb6b0406b8a97eb6b040726d87eb6b040724c87eb6b0407224bca87eb6b040636dc9ea6b04076ddb9ea6b040632dc7ea6b0406aad97ea6b0406a8c97ea6b0406a6b97ea6b0406f4d87ea6b0406f2c87ea6b0406f04a8b87ea6b040624dc7e96b0407366ec87dcb6a0406ea87dc96a0406e887cba6a0406256e687ca96a0406e4675987ba6b040731b96ea5b0405f6dceb65a0404645f4dcaeb4b040460da9eb4b0405f0dc8eb4b0405eedc6eb4b0405ecdcbea4b040723b96ea4b0405e8dc9e64b040434da9e64b0405e4dc7e64b0405e2dcea94a0405e0dceb64a0406a8876cb4b0406a6876ca4b04072a87cb94a04072885cb94a0405bf 0x402150901752961b05bc00363543960b07ad9486415efc9db65a07ae54864183c952a040743961b05793ae5c86416bd32f060a02150c201eb975290550dc86c10c975480405734e33e76be3323ed0874308043f71d20174c963a0407e45be1a60feb94805f84d9c2adead8857a50b001d95001152f5ae0ca0fccfc4321502012c3fae160127aea58a4101df4025d88c123d24a957cd7c568041461ccfc076f6e66ec00b762305fc87d48eda5f15ef33f0a37a35f95e14241ca8d5f832150e01a85b64b0616ea52810feba8804ce4073746d3b93300a86aa5770690d7e0ad9b99b81d4e58ac11ef5f350ce4032e5e03753d551ad3f99086416bf739642a04033761700fdba404cf4195c88036ea4c1655a1cc0ec9ca9a8c1887ac3f710e01103814f44c81dbfa988641223320f298a815ee6b63002ff3ae3255a122f0ca743805cad9f9d461117b0aa8fcdad05d002a5d1c11e30c874380461c07283aa67b68c855a16cfb6e50a4119ad9ac9ac1d4e50ac1ea97329046f978b236a5e810fdc838040db9e64b076e7952c12f95603607204ec4e25ed5e7759643a07b6d95241698a56f54c9906c100c90c843f6e0e0152b0fda83804bdd4f0e0fdba8804ea59b8a0fdb988043f6e5e010fdb94804406d5af975b43b06e5d4ca416a34aa4a05b70e700bc1681799bdc5ed96219065ced8ac11b8))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x15a40c9f56e96d88feea7992c17ef62b01583aea5924162942922c27018501acd7e98b17d9489c6287ec4fe42833d22b3710c76108045060e81c513f21361a20e700ea945048e55f93889b470c87328054ecc9d9068100899ab018eeeb9421904bc5cfd591bd617258a817621432590e015361e3527641a055ddb91d6e90e810002590c413a785c963a048017b17f8f57836157a57606184183f07f5e84f400e9640058e8184e90da94ac325952015b46a91f90fdc758047806082a0b5f72284ed32c3600c2dc43e21418405201fd33f532761b042d4214c82013bf85c743a05d00eb418396330ca7538059c29d6e52c175ba94a043fae9e01eba96190405be3a906391d8dd85cf51c9347a2a10feb978043fae62017a37a147e4644723bc47c5dc9c214c420100feba4043896f870076430051f54858998a04d89eb64319047d443b10ac46ea5c86416fc36e0619c187aa5d4a4106206301fc99a18c01b4037d4745b40a00a15ecb97531905999988eb05c86e03f829eea58ca41ea962190418002590c012bad90c24157d3b7975b64b04add9b4dc50458852ba9521905301cadcbdcc418b25ac37706085ffdf0096432043fad920143c064717b97901f83f7216017b71aa83c972a046ad66f127f83c962a042bc210c42015744ae3ae2af35985500b9747056ec66641b4754962b060f1d4a81 0x15b6182e02f00466065d818fc73473667d46877e0656a913c0e40beba94219056d1a80fcc5a01bc029d50414e52019606356330f2a97b64b04ace9d6d92c126ceb6321905ac05993975b63b051c02ec3be17250a8185c943a05f902c03d50b99c402d2e1de59d10fc31d90e01242e036b52322e6062c97d42ae597ad2c1229010e9cb9dc850a85328043e14ca01062a06e803ad91415f020b2402be2ec5efa96eb4b0404347280ca5328052b9dac196366a435060f803ae51414b7eb64219057a9aa8ade9d6d0ec10ca752804300ca85005cd82f4dd10f96a41bc1c002b34a8076430805c815ecee9676400a853706a16d0ec1ba8321905707b7af070ba9641907ad9042411360043101059d421cc4201ba9741906ea5cc64159701bf8186d060edce81932062e1bc1bc98e50919ad0e4182007e0664a70098421059e9f28ebdbccb00b754104025d504147e619e82b8186400cb8520530998d0b1b66d12d01bc5cd599818266204620ba64380440645b9b95ea4b0488c02e5d4011290018642616303fb009761304e98325d0e013a100cb75005c801946d803a991415b285ba43a040214c981065779682a9906e82c1fea6419059818f98b3aa5d064197ba43a04c9d042810c973280405bf5bd5bb2301ee5f992c10085426058bd8dddc1fcc285d6e992816f300fe04f0183c0ed203214ca01) (cond (Nat.blt j 11) 0x46061c818786f34be0639d8e4f35cadca40325d4815722a153012a060f50bd4dd90a81661009642504f95dedde485f8084e1eb438c2a46061a40061d15bc183a63f3e477877a27e0638c49019f5094310804186d6ee4b91375b8146a8192b4e71e237d1671f6175c7db64a043820f1d0a81eb974290401a70c6a418bc4e16f8003e058c4c96cc6f538819261a51a685ba64a0469c18ba4bf6f601df86e06a15cc3d18dd4ec3250c201061852943d55d00065914cc18b96e54b07fc7785d2f86e43093dc18c4fd2898d403f52407764bc1b7372063bc01d50d417f9005430205b852b1377e2f02ea4a000c7532045b87a03f714e0113cc5db64a060f150a81016901d43ac183953013900cc9dc9dd1aed299bb419b47d8dc19617448dde02b8298b1018af0e85ff074694e590a8131cfd0eb9541905ce9300193719be9dd58d0193e4a30feb958043ec3f2e54c8641061ed7c1cf41e03c2ea5506410e41c898a07873842e5cc8641400063f94865d4c86410f7765061dc9c45018b4193720193047c1ab007653005d8c325d4e0126e0ccba96549053f018730f301dd9dd2ea5d5241eb975490418700f00001cc84c17ee0087324040061ed7ac1a85acc9504281087320804017e1b40c96538052d40173532741b05adfae5d0641018ed8e58dc20a36ad061c568c280f89cb02e4046713d0bf 0x173100f6545041825ea9f65b04dd25d6992c12a717c01f88197776352e775178009843105fe4ee419019bf066f4186d06085ef5ee47bc021d0d81294e8c80aa8ab1fa1f988d5300b964105ff486685b4568132062a431e014187b06495db86955907946062fdca92ddef6e79952811321e258000542110548018b20785e900197012e7f95271bc1b0061dc2062edc992ed2cdee5d12f1bf4fd0e30b87bf7003ea1e14622631bfeb65209040009543105ef5efc032591010724fa4f6185b803259501720543610b0418b472f1bb0688a54ae86c11a800cba1505d8400d8d9d816ba96519046ad2c018b0011e51d46a92bc18af01cbd3e9d857dc03ad90c12401950cc11750eb7e200e6544043fd3bc6bc6063c5ce85c54c030c96528044e8bb8db97fc00678419ba061bd4c8abc03a995c15fd97ba54a05fbdea472090a44e90019be066dc186c006543105eec03ad95415f5a96b54b06a5ed52c11327ec7a652b729651a05ce594a81eb65109041f138401343766ff0650689418a4061f923058c59018e6063918e569d3fd50dd86c1061a4595c8832211717b17ad4f72bd2691f2ba9621905a17752f0158818e16fc4e706e73400c975404b4ee2780c95438045163337a95b64b0428068c6d7236a56810eb1ec4af171ea9721904013e7b30e90afba9742904186e004a4dada067e81d8c4201)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x418b8062c868988c3254ca01a95b43b0418a4529631a054a590681181a1080187013a1eb7697ebeb9f64b044f0bcc057a7f3feba96905ec15ec79c4b83258c6011e3779feb631904186d147997a1af8bb54946844062bc7a69d6d8ec11681bd062061a84d1599f96ea58424122c015d0794a947a41804cc03b93f77c18ab2a401280d7eb7a92fa12700c9652048890ec3f719601064989bce89d846d85a4a8418a81dfadf8419b587c962a04bf418eb0fdc728046f5cb19068175c963a04dc2a5ad0ec163c00f98db1bfc03fad14101f85dfdec4196400dba9005eb1ea9a8939d3851d403210d011418ec091065c4bb8ae06ac7d407ae42b425063ec0214c8411f34f22b6c8da94a045f007ab7a767d4e25a7065ac193e20d310a02ea54e010ba9548072f6a5681063d402594c8173d060d021760dcc41876060c89bca01dd14fde999e12dd3ac59d688e9419661680619c6b06909060c5cc0d7aa2b51f467e005d0691cbdbdc18302407727a406598b8cab41a1d1ec7b6652ba1b0419a8063c0197f3364bc2e80b31a953c962a04590187175cb43a04680cf9bd407a077c57c37f76e539feb621904ff018ec13fad90641eb6fa4b045d85edbbc5a019fb060f85f059818b0061b018320e801da94d5df1de19b92b53844f5dd803fae941064ec18267256ff4e897ba64a07fad9464177d7e4 0x546a53bc338060dc06260c19fa3bb00eba95041a3a060d4cc88cd8fcd01fe9888182c10bb82003a08a020609dbf589d7f55890b10f09cc18bc065e1efc016b0fc0f5062ec9c9ef01977017c0cd0192aea96509041af1002cdfd41827060dcc7673cba57b8cc81a34068c818a8061c099403aa594122c5312b04e7065c41ae90c182200eba900419e56fd6275e0060f8182927b2eb2e16bd43400cbc9897ac1a2f764061b54bcab9394196f06b9c18e7063329636184067998996fc183d060a09e8b81d6590a8142afeb64290405e8068b1d84186a52c2ab0628818e432c32a33042c08db0d98182717d2f27a9065d000a20a34ad1fe064f4078c91c9579818e2068a9bdc188ca149d842811f40c8520804d892a81fc006ba01935064cd9c91fd8f9980c958e8325842010608dfdea5ac86c14697320019fb060a4295f9d6c81a43ad2f81adf07b4760659819c182b060848fc19f5470064d8c06a881aa053400b63200402d8c9c100b64200402d909c1feb610905cf002d90c0142a006421704fa55e4019040c13c4ec21d042016e6732961b046bc18605341a31b00019f007a7fe0e0501c12cc1811ac193b708d1194192b0608019ea7bc5a76cc6e45ee1ae531533061cc6bc67381f6532961b041a6112d061884070eb6f54b04ad1de8186f061f7fad95241003801f468c187701edc1aa2) (cond (Nat.blt j 15) 0x1063a50a41aeb064cc1e818aa699d81a627746e0674710c56d549549ffaa59641066c019ba06c9819e25ae06bfc192a066d0ad10c9d8d6752c98ae9468174ba51a05d2e94a81066942bc5067b419eb4fb5790641653ffc8ea97a0418ecfea6209065ce98ac10179c182806494c22bea6f54b04ddcfd8192e001942064a41c018a006aac18646707553e13e769e0c04781b8068a818730619d9cc006306e061f8e66a06ab5cf018bd3fd3ffec9651907b2594a41c96ea5b0725bad6c1066841af706bd419b300feb5505106bbc19aa72d0669325b952c136e1819bd5bd063ec32990e01a64b51b04fe5980864ba51a07fa944241001a3b00cb832057062061c802a594c163d321a62b51b04fcd8eb72ffaac183ba52a07fa94864100186c060c0f07a0ec12eeb6fe5b041ae806b995b018f4065c9bfc1ae1065f037210e01feb51090419740e34bc066996a85066b92f94f07c97e54b0490dc9728065cad46c1016a9fac18e8072018d14061901a6f066fd7d58c818520fec838043720ca0100c873504ea323ae5e810087322042e7fad94a4106c120eb6fa5b04ca558818e66f36f5062987d84843f0183162700187106190f841a770699c1935062d4183c06bf41aac066f8cfdfd1ae91d773fae68106699e87fad942417ac3a3062e773faa281ea9fb4b040060bdff4b88af42ec9627081968 (cond (Nat.blt j 16) 0x1001ae96e106aa018e3063bdf95cc55d81a2c62a6ef4f2062b41ab332606ad402dd91c106ccc02e990817a757800ba942049f165b306d90196748dfc196b281a3f068f57947065f4cec1a3b2775ef4af63fa90864175ba42a060ee90a81067d83fae0e012300065203051b8ff8193a0700710150ee82c167a00b654604ce404e606aa41bae22c26e0764208047065ec19351b3157ecab48b87ecde1d52e86c1064e08bc19ae065cae7a99681a654209059c8192e1b201384b3aa06594f8196e906814a02c043d224068065b4186e0018e343c0673762a685ba62a0419fb2bc5af068ac186c3a6065bc2e994e01fea65490404ba6a9069c018ab068b819aa2ab0638c2062fd0e0a889f8ad0182f2ba2a4065f16f8ae419f8012e4e817bd1e7faa59241076410804182cfea410904ada5d690ec162ba41a057c8197664c8c3fb21601067c54ac03b66a1069a0b981a750a03382a7678062e4a06580025d50c12fdeba95490419fc0649827672383771e606680007d3b3335675062d8bec19fb2e0065dc193b4ad181a2333f064c4192b0dc7538041aa9dcfeb7a0771ff9ac1b75e64b04cf405ee060c4193227d00193d66f0658419a1573063afaea54a41eba951906ea7996c1009852104025d444177106c8419b2063c019b8174172001c4d0ce9c18a0eba965904006f301aef0639cb3bb 0x101cc43fb662010658c1abe1370e213272e46873306be819353780b3065841b25060dde8c3fd7a01a7e67c62a07306e9019f0458b99c019a6066b019a8341c3906ac8eb98e8019485c12cfec1a8e5fb5f975ba62a05181fdcc0cb4308041a7563300db8320403995141f654319047e6e5f996c10fed8380479d2067cb63aa5e81972a61b040623065e5ff81ba106bf12dc1dc1973060a988419a53b73ab6eb001afb6a60638c18f16aa066902e9952013a9fea6519058bae7a99281066ec06ec1220b24380a372306ba81925064c43bc18c19fc06fa819e07735b8069b81827666063bc1af306bd4da019e60678802d9514153106d9432d50e01481be006a801a78678062dc18b9062f4fb419bcea7f64b05584c85d0ae86c13ed067c819ac0feb75804ce2dfa99281ea6321904bb7ea94a0472fa626576069a8cd9ad3fa98424174ba61a05d4a986c1529741a06e7a9d6810678c006580192b975a63b042a81ce17298e812f132e67c6ac007ea9f64b059990880064b18e58cd095bc01ab73350ef1c1a7500853220599818a7832ba1b059855a402e1cd4153faa586412eb0e8431065b6a5cc864100ffdba81ab132f5bf065cc70648819206bb4793b300fea650552e98a813f77ae5fb3ee57992c1b8ea95a04196b953a62b0403a5361065dc1971068069841af02e5dc7fa6b07e9908641))))) (cond (Nat.blt j 25) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x106bfd0bc306e9018ba26472363906cd437214e016a4001bb006da819e813d346b41801a6d194975b42b046a04b06958da172d0a81175260063b95ed3ee17298a81a62b41b0559dee05d83c03b800669f25bad2c16b90849d4a468c6e4fec05b433a642ba1b053d418aa85ca64a0558ae9908641006884c95069884901b3f066f4372596016a906680032a540100cb95007257a92c1c95eb4b040325d4415a8feb954907fad0864100b642305aafb2590641101aea06b99892a56d0ac122c06699a7a616465ba42a042ec0068ec19744848c025d48c10708c1ab000873200549904281973b42b07fad0424116c652b41b045a125ff224019d8196d070e0186506fa1a341bee00965420419eb3a5067a419e716b4bf5274bd4e90dc9738043725d2013c32995201ec9532904025d4c4106a8036623f872cba65219047e1494186c00183d06f80025949811bb2548641722728749653a04fcc00658418630668c40c1aae17a6fe069e0183d7e10dc97580406aa26506194196f001b7406180193e3f906aa58ed9f419bb107d138727ad96811370dc954804ee12bc006dc418333f667a066e1cd83721520163312d066c4192606af4183e060f17ad8857944d01aab137c8eb54a05187fad48641066f402dd48c163c97ba65a06a5ed96c106ca41965001b2a7ac133631066cc19a7060cbae7d96c1 0x1068a40068d188c1af306ae52d9bb41b7706c6efea64219041b7e77076c328741a04fac361d0e010648763ae5e814692af068b81be83bc0689007ee53006aa018ff7e2768068ac1b7a4b6001be8575070c41a2e4b052f198c4006cf1a891b4a9d590006adc4068b061c1b3b060d16955cc7b47bc92a622306a9d8ed8f48c1c8c7b8491d0a1322ea65329041a743630ba0bbfeba6490419fc001b387e852c52a06b901aa2060d4888196556c06dd01a274b0001ab30098321040258c8016e306cd47ac5ec1f81aab067a81ba806b068986f4d06ed818fe060a159fb25d52417b8feb6329049f9bb58cd9e59dc7987881b61542761b05bf0227e3f93f406ce01b6e6726be6c006e919dc3720c2016be1b867406cfb23ae52816a90dc943807b2508641771063d97bd7ac76f1427610a07b258424173506d9dade54ed8ac14cb01ea41b7c067e85bdf06ca46fc1c81a7f066f81d003725d0107e07443c6b806cf12ac1a7a3653a9060a418277437254e013ce0dc8528040214c80147d06bcc5814e5882815ea28306150db9bb14a9675ca64a0418be5d5dc006eec1b75067cc5a181b8066de54ed0ac17f23ae56816e81af00a96430725ba92c117e83cb42a05f9019a847ea62b40b055c1f845fc3e43dc006e99f9878db8c006cb81c634307221018bb006bc4fc1881a6f42d06cb41b6c06be41b21) (cond (Nat.blt j 20) 0x43a86f86f40441be006fa04b81a3f5ee5bcfea631904bb8406ccc07c183c741828181b6006f984b498c8f8b0ff074073f1ad81d2606ce01b3e12c068f41c31069b44069dc3f802ea5d415b92b13f1063e0af4fe1ddcfe41bad527631a040060e5a070b81a6a0748c0195084106cd80194c84106cec1cff06f844a08f87a42e48e449c1a3807053222e0a50b30e2061a818f40ca632804ae1dc1d658ca8106df41b73729631a0439698ed06c10e60018324d5141bb406ef048c8e48d04881a3306e809b0018c84c173506fc001d8c901ec93219041a6c67900182e3d106ee03fc8d47808c03f81a2f7380e306bc0d00a9623043c018a2074b81b7b26700652130432984201062a9bf5b8c18ac06fa82b41d2e00a96170403725d81062d8187c0eb069981b6b62b5e96af6ad0076424041977065d7b2590a4100a921105d65906817b9a64b21b04371d420106d0018220c57ee06eb03cc8a48906d03c82dc1ae472c06db984c7f522b96e6447064bc18397f2074778736068ed8d01baa4e61624631a906fdceb41a335642760027ff00306ec00081bb1001a2b00dcba4041a2206edc1be501bd87c01a3906da01abe7ea347dc7e41bb8301935061856c87ec03fad9412b200fea6105aa81b7455cc0206e881890a1a98ac8401bcc7b5aa41b736f106e2c1981af5704ec1aa395ba64a04c8c1bed 0x112413313b326410a0400a9073c01a75066b594ae82c1632ba1b04cdc1be200b653704014c84c175b532a0400628028428c4dc9dc1c2a1712a723206a840194c9c13de9c0194c8013a115be8f06f98ff4e80363e069b419a5062bc9b571f3061881b6406d81952e86c12213fb1221fc001c2616c069f4414186006d881b3e18880fe84884bc007e061ec1f01ab8070945b0a889f41a84f88b45ac1a7c0b3074edbd585c1b752de8cc06f8c928727237d3385ed0ca652806996d06c1ba6510904183c06cf81b3aba65419047ec3f4193412aa65b43b04fd01b7c00306ffc5941a76071897cffae5d641266001bfd163069d01aac1350618d7c49940061c81cc1af4075069cc1bfc16327922406abce00965220437254a0106306fc85809c9f1330a8381d306ea358c01a3f7fa40bd019f1c95e43b0402614c41073dc3c0f23d061fc1975074e01b6a1b377606ed81d2806d901b6806dc0025d4cc106dc54cae86c11bbc9eb53a048f57a43725c6012615cdb0c00b651305946e82c10669c1baa060b05ac7e7fad50641009541404f903ac7940061941981a01bef13626c267504a01f41d256bf0763208043724ca0106d941d2b074b47d4395606f944cc1a6434c06d9c1b612188c02e98c81068c418732317ec676c9eb43a04b9419e2c96e43b05de9df01ba806ec83237122354ed8ee906810ae)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x6175d0a813b2071a01b2f5790018e1072bd2cc32e9d601d9ea75a05d4a506c1a73b61b0436550e0106cacfeea5ed8ec106f854a5cc681003b818ed365fba9619058886f6a5ad46c1073a819ba5302f2623151481c2d4018fe06a5801d4844106e88188e9c02a595c11a5665181da30d97528041bb44402a63ba06eb41c2b06ab8af0f9f65bad6c10d964380400738c025945810d9653806ea544241062941ba706b43fba64109045cd7cf65bad2c10018be0bf0e1072f41c6806afc6b82c42b46bc19eb076801c602e5070e0b809c002a584c1a96b41b04cd05fc02594501067901a200065103041bfcec9751906ea5d464106cf86008532305657b075801b6d062cdadc427e1370d0d94c9842c106db90dcdcc19e131c0138d5f11e80069cc18704334243b75f817023b16d0fe06a841b760018b30b4070f4690ae8ad42981c35075fc2073cc1af05724b95f35f16f346a069c00062c82cc2d42841c3c1a32b92b41750a5070d06881ab3062b832340f96362b00759cda65d6d8ac1001bb4072bc2075e0186c1d3b878400b2067d1abc1cbe072b81b6f5aa00ba647051cc1a3922c16167812a46475ca43a052f989c371d4a0106ff92fc0062ac2b18bc8b57f41c3517c2b223d12d07e070b45ec1aac30666bba63219046ed2901bfc13e1661630ca6538046aed94c8641069941bac4e65a3 0x65f290e8173000193d37ee990641070c19dc01660739dafc365cca01a97b43b041c2d06df04b97902d8552646106ce81c27320006541305188307191d7298e813f412d06a9004bc63b0b607d0e60a01f100c901ce167063807e325071841dd2ed0fdd52586c14406fd064dc1cad0ba008532404186c061dbeea592410b066f26a06100dc85204006ee44e9be4b077880261cc417a287ca63a047c0487cb43a041a79726632b41b041abc7ab065901b646f33a23b512107094186f3a3072940135062801ab7068e5bf21f2e928187ca43a041abb004c01cb306db14f19bd9ad9b41db83364e633101a801d25077c81bee062c031018ea4ad008743405ce5dac1b6a66b004bc1abf076a81bee06ea8fbc1af94ab06eb079418f00e50b506bedbb00063dc192b06fac1ae4076941b7d077c4329d0a01077b81e261c032e9cc1ba7f64b052cc1b3963e4e63a01f906281a9367ad928106f8d1a9eb64a052b92c19981b6106d8d6a5cc81c7813385d942a05a9cd004941b6500edb6305d76d928173406f881ae106aec1d7c06dd01cf9077981de800ba875041ceb63f06da01b3e074c9cb59ec4b8021d08810756a214de002ea5dc1061dc1b3806eed68aea7d92c1071c18d1484685db64a0400ff063f01b2d06cac1cf106bac18e400eba670418a71ec0fed758043fb616016a7d7ea64a04365d0a01) (cond (Nat.blt j 24) 0x100b941305af81ae506ef5e800076a8688680197f075d81c3f077d41b2e070ec02a59041066c41e7a06bd5498187e073b19d8b881b33075f41c0197a760068261066ba9653904361cca016b23ab2ff6fe26d0a40650c1cee06285d962a04ff42f41b20001da5070e8af81b2f075c41b01913e53d01da96f473c075e41e740c02d0c5410be3fb5c017b079d01c38077b81b27070d1480187807399ce88ec1d770eb06c8c1abd0ea77800ec97404bd56a83b1d4a012290ea76000197506ec01bfb066a01d74061dc3d139d9c81dfe070ac1c270ed4ef7376e3231451d5aac1b3c266070eccd16477478613d00075fc1974175076adcd81ba573433b070d0ae01b29793b906aa26537b079c07d002a591c14fb061cc01d9080125fd02590c201142cbae9906415376a85384286ec07a081c3c06fd81bab0bc66b4ef071d140a4001aa65385393b5381ded56e4e75ad0d97538056ac0075e0196d16e07690193972d079a4cd07b4187f072fc472f06df81c2d2b106c8974e725a8c8f8dd1a8001d9050157f070e14a84c819666a409488ed81a2906cbd4a41c32070b81c703b73e5070900076881d76065ac5b1cb41b7c72b332070acabc1b205539476a123c37267e070dc19656a30097643055e13a402590501079947a4187b072ec32590a010096434042e81af2075d9b85b8daec518cf81aec 0x16245f90053211054b049c0066e46e81c2506fa81de6067f019b1066cdbbcaa8f81bc485e757e0098641043071e032190e0146f72972f06406fd000668819b61b7064d819b0066b9bb0a9cef5bb85f01eb206bb419306a5241c7406dcc1b6f5602818e40e0060d01d28732473071b81c3606e8c1c7842f0075320057cc19713f7a74b61b04b2e1d9eb75a041ca50e44be0019b21b306f8c02ea5cc1066ac19a96e72a23b86e9066841ae8064ac20768028d69c1b6e53b0019b01b1065f0329cca0106f8019a90669db94a80ed9b9c5d41eab06b98192967eba74219059f81c6c06d84706dac1b67064c019320a17ba538eb7f64b051a908d1c018bb0097434041c2c52b073f81b79065a01c6e3ee5370bca94b61b055a42f82ddd4ad86c1071f0abaa7add68106ec00066a06a41bb90668819a06be2793af6e0076d41c68095b518156fa0019a70719c1bb8065fdaf49e01abe0648419ea076d036f9723501c529c4301b6e729071a42bd3fe1765ca810bf073e16e40066946981971065fc197d6bb2763ac6bd16b067a14ecfbc1b2a06da01941c6b062f4fc01cf7070f56e1a8958c1ca9562001daf071901dfa06ccc1c601c19b72e806ce41d7b0819e75f15b24fe07606e00196f1a6075e81c63077e41b32070fc6079fd4ac032a5c01070a01bbd381caa0729844f25b0732941b041d72))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x1062ac1d61064fc19bb2e400ecba1052b41a2307bb81e216e90a81d96ea4b04cdc01f214206880182306bd819395fd077881935065a41de47b306899cb41c2c0b9074067d8183506ee01cb1072d41a620629c1d3d066dd2a12990e81b760729dbb01cf34a0073958881d610649c187b5ed0b81fd0f70042860c1a250e009ec00067b43245081a240bf07ac41cad0798c1b7c072a41c01a200b707256c56707ba41b64541c28072e41bfe077b16c93b41a82d41bb45a3723072cc1caf06dc8af82b8eb10e11bc6e93bc1ca54630b0073bd19c1cf11676f22a07311fb1321620b3670002101cac501cb820186c5665f96ff0794a473e007b47b0e00fedb504ae801ea06fe81baa065ac1c3b4bc092a8db0006ea41c3a06e950070e01b7f06fe50f0207095ae5c88182400f070881ba40c2e819694a40719c1bb4072a58f5fe41eaf57306ea01c3906e801c3706df81bf87f3060cc7d158559819a342943f064ac193f0728c1ca10ea4396fd72b1f513c0ef66a85dc72a041d38001bf11e71e8341c3506df01c20071ac1cb106fd81de407b841b600659401cc854106442b0097321041e690076312041eb7125ba932190402e50441075b003fb294100fecb5041b233e02f606bad2c41aef0f31224366fe6f406b9c018c40c106fe9ef57ac4a56888f41aa1f299281065e07a4ad8392176a4e81 0x13418a5064dd5fc1d77201bae182738638073bc1cfb6236390e4074a5ecde85c88f881cbd06fa11c01ce9001a24070c1a2273018a41568c1f205d34bf1cdad8d81ce4067b0bd41b2b065c81a2b06fcc02d904c14bb5fe3ec06da1dfdddc38892e56fe0749c1cb35a1374074841ce500a54230419e600ea54404fac00688088d6218c818a207bf1306c9c1ce027e06598197a072f8c9419e82f1068c418340689c1bef62e6e74b85fb3e907291df1dd01b6112a2b797ca54a04306fa17f81ce163d214c82c80067f88846062801efa441b25072f89f01df35ef065901978072f0c8c19e62ef068bc183206fb57d9eb04a0362c6e55f90728a5d2e86c14635fc079ed8ec65300b0001c28487fc19fc118b8f077c57b57d1e9019e42ed7aa7ee061f15d84e01cbc06c8c196a2d2dc1a2306fac1def57b0bb97cb43a04fc8af5cb9bd97d8f901cff072ad5e4db01cbd0f0066fd3f4f9765ba96c10019f93c7f0c068a8182d5aa072e41b20064fc197306784ba81967077b9ef41dfc068801be8077b01a30066841963060fdcdd89cddc1be2070d81cf9072fc1cbb0e33b857307e2ddd5dcddec4846075ad8b01cef13216e975ba4b041ce24fa0897ea1374ad6f5073f001fa0708cd2864b2068a01ba037662b36c73ba41a041d26072b96f94c5902c1001c202819f41f71f400db85204606be81a66) (cond (Nat.blt j 28) 0x5cb49a8df41977001a601898c9807301cae00ba965041c7006ac818f7076b41a2733006d98cd1dc5cadfb4365d0e0183d972a0419f7972ba1b0400d0f40101c6607c0030779400c856900322a00406bb40181db7005076e00101db9003076e80081f3a001c3c233068c01981f2c06307895f06cdc19f84eb065d8c8419aa073b8cd4c06fb41be906fbc19b20a4093b0193e62613a062b81da2067f9ef8cbccb81bfd073c98d01ce007e66d16166e060f819ec1e133a33d33b001c3b06523206206cd8197d2c02d90c4107ac85732ba1b04032dcc01065c819a6078841beb061c08e419ae065d01e2f07799b4e706f94cf81be907bd019f406fec1cb007194d951cd4bddc8c9819b81a7134067a01cac85dc73a059a41bf857d073b4ec8183d008b41801bbd741dff181be9061b93b56901b31065c019a4237066b01be306f9c1f26073a0cbc19f206fe41dfd5a90fd0ff067998b91b019b607480196e066881ce447c084d13981c6376e2386ad132075f01940070d5f068a48b1c077f8506fa01a7c0638419ab077f03f81969067c4be81b30065bc19a30739c1be207d62d07713a232073e41ef106f983f08bff98c864106eec186c4eb5a7067901be35d38dedb65f98ec1d97e64b04cc0193e331075e0ccc0070c48a01a256d8067b4bd81a36060e544e006cb01dfa07c841ce55f62a3 0x4dcd583d962a04184f98ab850c1cb613033f974ba2b056bc18a6077e0be80069ec9f81a81881ba206bb81933077a419e70698cdb1cfdbec1d2b422077edd4ae86c1062b0f841dec2f80ab066b0027c069e41941801981a6136a06aa81ba0007542705be4025d4901077cc18a90a03be2f5073ec2a1cf80069d9c2790667580729c1b7d06ba4192e0779019e2065c1bd01a3e36707390620b0dd88182464e067ca5d6e86c11bc076dc0060689dc1a74581ca5068f0d94418906b9c1dba06f8c18fc07b9819a406dec19ba06581d2e98a81367074c50dd84281001ea875c0a700976470419a4074c1aed29137ec01f79b0a5549c91072801ae20649c19af060cc1b76076f419bb27e0659cb9019696ed068dd90ee86c1061f8b31befa990c24107aace06084d980069b19489bc9b0289360e071f41abf072ea5cee8ac1060bc1b720648c1db9066dc9e81db106ee81a3333c14d90d8003720c8177c27b7363217f838365d52013a5d728ac1076c01efb00d26a07d393072fc1ce3065dc1cb5241c7806db81aba063fc1db5066cc1961060ac9d90edfa5fed3f9cccdc418f733a75ba61a041de0065b01da806790ccba99442410132899c1e81e6d2d0060a06071d41b6b06adc18fc076c819b0273064f0ae41874072c81a34068b019a4061d836150e016f000cb756041ea03650ccedfdb63ae5681)) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x41e367ec2b343d3a70708dd532cac1075dd6b01a7b36e37f3711f0066fc014adc7078c90900190808163b062cc32988201066c81bf707880cb000839c1dd4940081ce100207a9000742b107d0752ae0e407a070061c81cbf06ed41b21069d81966077f019fa06698af4c8d9066a81d6c30977a7e070e8ce9c8075c001d508c10caec42ff08542080418bc001c4ab81e81c81dc6141d7142506d072f01bb206bf81963077e419f70668c1d37777423077f5606af018bf5673776a7066c5af800712aa0702ad0790e0076101d6c06c072ec1a7206bf41962077e057767bc37f3a300fea6304706ec019f507388adddb41ae0074e419bd6adfa6420904006e2a706d2aa0bd073069072e01a6f06be8193f077d427737b937c3a015206ab819775a32b506ad0dd419b1001aa606c2a92a60bc06d072101a01cb706eb41af9064f81df4067c9106688186a2b5069b8ddc1aad060e8dfcdedd289476064e01f24075a14f5ce019a4069b01cfa4775760ad83d952a0419afd9eb65a054dc006f0b90692a6072065072d01baa06bd8193b077c419ef38197f0619cac81ce0065ec1de906fc81ab4062dc1c7207b841d372b00d85308056d418ae874ca2b054dd08281642ba0b040069f8190a849f82d01a81b41862060072bc1ba506bc41936077b019ea2ad073941eaf060a81a6636f060b0906abc18b2 0x17a7001e403eea541001dc8a00076175003a93c4007606b003a06c000e736f00398bd00075a0029d88c1001f347b900388980007590029d84c1002fc4bc1eea081e730c1b6e061acbb41e635b0067cc19a94ed00390bec4b82f81eb7060e0c9d4c9dac00680be0bd2fa06a0e0792f81e7707ff859c1d65074d04f14f4025d04c1481db22073b9fea9629041ff60798c1ab7078d419797a707fa01c6200b92110698ec86c106aa4183974ca63a04371d0201001d29074f819ec7707a2076c81ab6002d4bc82fc4941881801aef079a41e6f074a01d3d1cea032994601275006521104ec019e7067a5db5dad384be81daf065f4f067aed950c6413ba5a3fba6219041d612f906085d88e3bc84d952a0419c00b8702d42bcbb1a0ff06ba6e994ca413a407dd41fa0068a81a26067c81d7c078d9de92f01af55bbfba965904bd4ea81a7f065c41e2b7fd28ba92b51b052ecedc88400759c1ae50ab2e80ac0fb582c58078f41e3f079941cfe075a402ea50c106e9ea52d4ac1fba942907fae506415a3009743105fd92d1dc8bb4ec613298a8106a84bb4e89eac3b610e013b773e84d962a041d7f0095433041aa2074c8e99ccc7dd80679b67a9968137700b0a006ae8af43c0d0a607f841cf307aac5a002e990c106bb01ba832b7f77fd073d8606db2ea590a41338fba642906992d4ac14346777b11f2) (cond (Nat.blt j 32) 0x15819260e34e91a706206416d0b4001e42b01e81f33064943893a0181d32a0740e00039428f3261742a10b04f077a0371d0e01742ca1b04007eec3cc1e270788c1e380a3c44c4299082010f1006421304806406b910f42fc522d4671c187a0854108044f1d0a586c106d91ab65d5086410b50a207a9c195ad02b51f80073b41936742a61b041e021d08201067b803e41a74a4007d92b8012f06484012ed8eba7a0401a2064c8012cba9f65b04012a4a6004a6a56dd2c10049dd8001266e000495ad4017f83da92a04017d175005f04d0017b12b005e8182a005e41a3f005e01879005dcfec0176069b80176062c80175973b52b040173438005d01a7d005cc1868005c81877005b81aa8005b41aab005b01ab0005ac1ab3005a81ab4005b1ac000ed0b7003b8fd4016106db800ea06dc401ae06e94013d06e98013c0e70b0004f04ed3c800e513a23c003901bb60038dba8013713807d003841bf500382ea5d4a41002f99f001a25a0004e3ee5cca41004e0186f005f81c25002e81c36002dc1c7d002d8ab800b512a63700d981ca8005e17e80364072b80127fea92190400af7ab005cd7d00123060a00171425002adec400ac3f5005b8f8400aa3b70029eea5082410029ee9908241005a15d000f70a25a90059949400a22b8001b2e3ff001af90ca754804006bdddb0006bd9fe400f9 (cond (Nat.blt j 33) 0x548ae55086411bf681e7e07d0a80ef0ed0f007a16e00c1c2fc1ebd26c0708c1ebb5ee0af06f0b60e30b9064f41f2507da428ba07ded807dbd3803a83bc3e41b6906e9418b90a807297ca64a04187b079066a06f53fc01490a1441e600a40ac065951e9290307ccc3e5bb2e9d48641002ac19390f60aa0658c2f81f6f12706d8d0f878429818a50a2d01f6b0e6093f06e81cc1dc197f0e70028600669050e106e006074a81c76070d01c2a06fac197312712612312207dac4843f83941afb07d0a30a10780751c02d949410781291b743d07a997d11d53e41bb20a706b06806ac01aac068c03bc2841fc1f7a07dc9d0ad86c1276079dc1b3f43a1bd0a2d8ea95a0419c0083e0007fb41e351250c1c71070bc1c2506f98196e0fd07d983f03e43801e41f81f01c002d9094107abc3c46c93d10a5e71e981ebd0110a3fc1feb1230f6078cc20f90e70e507c06be81e029c2981f6807ab819304f4683b53cc6c41ac1bccf028038c2e01c004028fe07fa84881e600a0a81e3207f983e450ca6428045601d43b8246257f690f419727a3760001fe8120078d08f01e653828fc0c45c1af342407ae424250a0601dc007f9c3fcd0a3ec329906010064211054070469473078c48e41e6206bc072f57f707d981eb606bc81e6a0bb07bc81efe0087424041f3b00972110440720ba4abf65420906d9508641 0x400c2515ac00c9067cc00d10e100364182500220e3b00092c4071504984d802d50cc1a75b42b041f2d0ea0fa00316000207bf400ce0ec0020e9002444c00081fe10032c3e0008a0b00022c7c800c4d000c28000c197500307eb001039400c3b40083a407c1f6c079d41be80f20fa07bc01abe07ea01e8207ee81fb607ed01b2e2c078407dac1be70f9079d03c41eef06af41fa707907afc3bc4c8196f07bb42c43f419bb5320aa12c0b41231220bb37b0030f20021350166d7f420760e607e901bf8065d839c1e7307a989ec1cfd063a00544e41fa106cbca07ed41fb107ebc1b2b06ca460bd0bc0e9065ac197512862906b9613258a811760f8066a03e4029884c1066bd3ac1da21f60c3da1365ca8117506798287007ab87c01b72001f7906fac28e4062f87a81b711e9015401b2a12807df01eb607a801e6b0a90a80e6b97431906e5d50a410f2127063fd0ec18e007bc019b2066c0196406fd01b2c0ec8438045c04814983cc1ea316f1710f40f236807f0ad1730f500c441f78203901ee207b809c4607ce01eb2079f029038830f012568196207dd1b081c419ae5250ed07a0102c7141f370e307b849c01e7bb97421905807dc990a6070991fd2a4cac182d07df01eb00e0123065803f41ebe00b9755041f75523065bd6c11cc1f27))))))

theorem ok : empty (outer blk 34 700 35 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 34 700 35 CC8.ok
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
        exists_eq_left, v18]
      cases h 0 1 2 <;> cases h 9 10 12 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2476]
      cases h 0 1 2 <;> cases h 9 10 12 <;> decide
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
