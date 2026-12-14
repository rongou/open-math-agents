import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,true)],[(564,true)],[(1724,true)],[(1400,true)],[(1111,false)],[(292,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x404c0325d8410110e800b97610403c02a5d841002dc0361d841002d40321d8c1002cc0321d841002c402a1d8c1002bc02a1d841002b42dc0261d941002ac2d40261d8c10000000fc100a985204006200f875404006000e8754040780361d50101c00d8752040680361d40101800c8754040580321d40101400a87540404802a1d48101000a875004006900cb65404007d00b9653040240321950100700a865404007a00c765204007800c765004007600000af04021d9401001a8032e518101800cb64604006c00b964504006a00b964304007200c7543040070009754504006e008754104014025951410030086541040068061007654204018032d8d8100400cb634040000009f04032d8c8101500b96370404c02e58d4101100b9633040000000f04021d8d4101600754350405001d50cc10000001fc100cb926040000001f040261c8c10000001bc100b9623040000002f0401d9488100600754270401001d509410000002fc1007542304006800c432404006600b432004006400a432404006200843240400600064324040780190c88101c0054324040680150c8010170064314040540190c4810130054314040440150c40101300742120404401d0840100f0064212040340190840100b00542140402401508481007005421004014000023c1004321604000000cf0401084081 0x10ca421804027b0c942180402790a942180402770c842180402750a7421804027308742180402710a6421804026f096421804026d086421804026b07642180402690c542180402670b542180402650a542180402630954218040261085421804023c0a4321804023a08432180402380743218040236064321804023405432180402320643208040230054320804016a087510804022b054310804022d0c4210804022b0a42108040229084210804022706421080402250542108040220043210804006200fedc504006000fedc10407803b72dc101c00edcb50406803b72cc101800edca70405803b7294101400edca30404803b725c101000edc950403803b724c1005bc0372e501005b40372e401005ac032ea5c1005a4032ea5410059c032ea40100000017c100edc8504007100ecb8204006f00cba8504006d00cba800400ae00da9840400ac00da9800400aa00ca9840400a800ba9840400a600ba9820400a400ba98004006700cba7504006500cb97004012f00c987104012d00b987504012b00a98710400f600ecb620400f400cba6504012800fb96504012600eb96504012400eb96304012200eb96104012000db9650400fe00ba9670400fc00ba9620400fa00ba96004014388032e194101d00d98610406c3d002e6184100b00db765040242e8032dd94100700ba767040540325d941) (cond (Nat.blt j 3) 0x402a6b98630904033033a98763090401f2edcb209040339eb96209040337b964209040335b9632090401eaedcb109040331b96310904032fb9621090403270ecb9880403250dcb9880402750fea9880402730eca9880402710dca98804026f0fba98804026d0cba9880402f90ecb9780402f70dcb9780402e50fecb680402e30fdcb680402f10cb98580402610da985804023f0ca985804023d0ba98580402e90cb975804027c0fe875804027a0fd87580402780ed87580402760fc87580402740ec87580402720dc87580402701ea0cb875804026e0da875804026c0ca875804026a0ba87580402a30dcb6580402650ed86580402630dc86580402610ca86580402ab0cb98480401fb0ca98480401f90ba98480402a50cb97480402730dcb6480402a10cb95480401ae0cb85480401ef0a9854804026b0ecb6380402690dcb63804022c0a875380402750cb95280401aa0cb75280402260c875280402240a8752804026d0cb93280401a20cb73280402390cb63280401fc087532804026e076532804017a0cb75180401f60d875180401f40c875180401f20a8751804022b0cb63180402b10cb43180402af0c843180402ad08743180402ab09643180402a907643180402a70c543180402a50a543180402a308543180401f90cb62180401bc087521804022e076521804027f0cb421804027d (cond (Nat.blt j 4) 0x1011cfee590e41011c7ae590e4100edae6190e41011811aa61d90e41011d6e9d50e41011cee5d50e41010abf9950e41010a3ed950e410109bad950e4101091186e5950e4100bdbfb72ca4100bd3b72e8a4100bcbfb724a4100bc3b7258a41010dffae58a41010d7b6e58a4100babb71d8a4100debee5d8a4100de3ae5d8a4100ddaea5d8a4100ffbb21d8a4100ff2ea1d8a4100fe9092e61d8a4100af3b72d0a4101082e61d0a4100ae3b7190a4100fffee590a4100ff7ae590a4100d8ae6190a4100fb0fda61d90a4101087add50a4100ffee9d50a4100ff6e5d50a4100ed3ad950a4100ecae9950a4100ec0fb6e5950a4100a8bb72cca4100a83b724ca4100f92e61cca41009f3b718ca4100f8fee58ca4100f87ae58ca4100c9ae618ca4100ec0eea61d8ca41009cbfb72c641009c3b72e864100edfb6e5864100bfbae5d864100bf2ea5d864100e93b61d864100e8bb21d864100e80eaae61d86410098bb72cc64100df0e9a61d8c641008fbb72c864100e97ae58864100baae618864100e86e58c8641008dbfb72c241008d3b72e8241008cbb725824100de7fae5824100ddfb6e58241008b3b71d824100ab3fadd824100aebae5d824100ae2ea5d824100d83b21d824100cf82afae1d824100cf0d9ae61d824100d9fae590241007f3b72cc24100d8fee58c24100d87ae58c241 0x1016bd51cc4281016b551c84281015915058c2c1010dbfb72ea41010d3fb72a641010cbfb729a41010c3fb725a41010bbb72a5a41010b3fb721a41010abfb71da41010a3b729da41012e3fb25da41012d9093b725da41012d3fae5da41012cbb6e5da41012c3faa5da41012bbeea5da41012b3aea5da41014d3fb21da41014c8fdbb721da41014c09f7fae1da41014b89efb6e1da41014b3b6a1da41014ab72a1da41014a3eea1da410149baea1da41014914bbfa61da41014894b3b661da41014814abee61da41013f94a3ae61da4100f83b72a164100efbfb72d24100ef3fb72924100eebb72e924100ee3b729924100edbb7259241013f7b6e5924101193ae5d9241013b3b61d9241013aaea1d9241013a13cae61d924100eabb729524100ea3b725524100e9bb7215241013dfb65d5241012bbfad95241012b3b2595241012a939fee595241012a1397ae59524100debfb72ce4100de3b72e8e4100ddbfb724e4100dd3b72a4e4100dcbb7298e4100dc3b7258e41012dffae58e41012d7b6e58e4100dabb71d8e4100fabfadd8e4100fe3b65d8e4100fdbb25d8e4100fd3ae5d8e4100fcaea5d8e41011ebf21d8e41011e3b21d8e41011d878fae1d8e41011d2ea1d8e41011c91f3a61d8e41011c11eb661d8e41011b91e2e61d8e4100cc3b72d0e4100cbbb7250e41011cae61d0e41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x5d5298ec101ada1d258ec101b85d5258ec101aa1aca1da50ec1015ab7278cac1015a371f8cac100fbee1f8cac101c819390ca81017d25db2cac1019f21db2cac1019ea1db24ac1019fd532e4a81019b6a72d8a81019ae9f2d8a81019a61f2d8a810199e972d8a8101996172d8a810198e932d8a8101985532d8a81019a0ed61dae8ac1019ce58ee8ac1019ba61eccac101988ebe1daccac1019b6596ccac1019ae592ccac1019cdd52ccac1018a9952ccac100e961ceccac100e8e1ee8ca8101ad29ed0ca8101ac8dfe1ed0ca8101ac29ad0ca8101ab98ee5ad0ca8101ab256d0ca8101aaa16d0ca81018fdd52a4ac1018f5d528cac101a91d690ca81018e5d5258ac1018aa1ce58ac1017f98a21da4cac10189a1d24cac1015ba1924cac1018bdd524cac1018821e58ca81019d21650ca81019c9d650ca810189d51d8ca81019b989551d0ca81017b21db2c6c1017a8cde1dae86c1017d658acc6c1017ce58ec86c10198e62d0c6810199662d08681017ddd52586c1017d5d524c6c1017cdd52486c1018f5d6508681017bd51d8c681017b551d88681017ad51cc868101689518c86810149a5db2c2c1016ba1db2c2c1016b0be61dae82c1016de58ee82c1016d658acc2c1016ce58ec82c1016ed50dd82c1016e5509d82c1016dd51d8c281016d551d88281016cd51cc8281016c551d84281 (cond (Nat.blt j 7) 0x406a8dc8e65b0406a6dce985a0406a4dceb75a04077adae875a0407b3a9cb65a0407b1a8cb65a0407e5b96eb4b04067adc5eb4b0407a4965eb4b040676dc5e64b040674dce984a0407e575da94a0407ac876cb4b0407aa876ca4b0407a8876c94b0407ada5cb94a0407ab85cb94a0407a97b975cb94a040777a8cb64a040775a7cb64a04077387cb64a040771a5cb64a04076f95cb64a04076d85cb64a04076b7ab75cb64a0407a975ca64a0407a775c964a04076e4bb876ba4b0407a3a75b64b0407a1975b64b040768876a94b04077d75a964a040771b96fe3b040626edcfb3b040624dcaeb3b040622dc9eb3b040620dc8eb3b0405fedc5eb3b04076f754eb3b0404a3b87e63b0405f8dc4e63b040732876cb3b040767754cb3b0406fe654cb3b04072c876ca3b04072a876c93b04073f754c93b04073d754c63b04072b54cb93a04066084cb73a0406f7a9cb63a0406f5a7cb63a0406f397cb63a0406f187cb63a0406efa5cb63a0406ed85cb63a0406eb75cb63a0406e9a4cb63a0406e784cb63a0406e564cb63a0406e354cb63a0406ea437876ba3b0406ff754ba3b0406b6654ba3b0406e4431876b93b0406ec987b63b0406ed965b63b0406eb964b63b0406f3754b63b0406ba427876b43b04042587ba93a04042387ba63a0406b4876a93b0406e9754a93b0406b0876a63b0406e5 0x17fa4e53fd2eb72172fedb6429045d803ab0fc9738043f25d6015234ad00b97350419627667346e8b932109065d6ccac10fc932807acc842411a601e9bb73eeac101e9372fb6ac101e8bb73ee6c101e8372bb26c101dfb72bae6c10018bfdaecb9a0400e9edfc98a040778dcaeb8b040776dcae98b0400e3774dcec98a0400e1daec98a040770dceb98a0400608ddbb73aa628101db372badec101dab73ae5e810018b1db9fe6b0407e8eb7fe6b0407f6b97fe6b040061fb61ff9ac101d83b73edac101f83adfedac101fbba5fedac101fb325fedac1001874e87fb6b040061ca1ffada8100187087fdb6a040732dcaeb6b040730dc9eb6b04072edc8eb6b04072cdc7eb6b0407bcd97eb6b0407bac97eb6b0407b8a97eb6b0400618361fadac100183ec87eb6b040060f2a1fadac100183a0619261fadac101bf3727a9ac101beb71fa9ac101eab65fa9ac101ea2e5fa9ac1001830d87ea6b040060bb21fa9ac101bc3723a5ac100182ad87e96b0407ffd7ecb6a0407fd0609a1fb2da8100182487ec96a0400608aa1f6dac1001820060aa61f6dac101fd6a772da8101fce9f72da8101fc5fea1f72da8101fe21f729a8101fda1f725a8101fd21f6a5a8101fa5da2a5f2dac101f9dfc2a1f2dac101f95fb9fe261f2dac101fb21f2e9a8101faa1f2a5a8101fa1fca61ee9ac101aab723a56c1)) (cond (Nat.blt j 9) 0x1431061f832a5ca016a6464006ad17f1066d42a90e5f00c97540419bc065e520feb95804186a5f757d52900eba95054c9d86c13a500feba4043254ca016771bad8c8641954b63b06a56d8ec127e0ca95480460b5006801fd0b80325d4810fdc758044904aa931d8a81283f7292010b0005ecf6a707a42900321030490feb988058ad3e59377301ac3b632109040060e2a5ed8ec12a20a873180432a5d6011720a80fdca880405fc4e248dc0506eb97e63b0400770feb93804325cca015f8380065fd5d4d8cac43fae5e01eb93219041933005a987ea43666a7be0680633fc5165fc4ea0fd9818043f6612010fd985804dcd00fd9758043b88065e15c0d903f6d9601edb6329049da612d8ec10fdb75804196e7767aa321760b05d6ebdb7e63b04060fc494657237655ad7ab76fb98543906616d92c177700b642705fb64eb3b07ad8842410b8065007621004c2e3004e18e1eb113ea0fdb988050f5cf43f6e4e0100fdb9404fd403f6e1016640fec98805ecd1854ec6dd3943f65ca010fd973804197977d51dcddbddadbfee5c842410aeb973109057603e1c86010f8731807b6cc82415f61facec1c9fdb3a05eea1f24ca81661018d0a5ac56c4ee46e3362f426c065c9dd1d89bd8c86582c1759632a05abb98c84241db9e63b0401230fdc98804ec003f261011d8d4ef43f721601103f6e5e01 (cond (Nat.blt j 10) 0x1071218c9080fd8db818f50bf63c5f05ec067c99918a0032e4c410c9641807ae4c8241076321805189058c8281329454fd06ff341c5d8d5fccfc1e7aea4ca41001a81835060dc187172f542ac18e46b55f75a307c46f07e6f51020020e02fe76e0a713601684ffc2f85008803fd2b828828c698286931d8e810ca42080401fd57d3fb543f12ac1fc19a30fdc658058c819bb067fd7d17c018bd068b989950e343426e6150a41854c63b05c883ec4b92d81fc3f729601a4c873a04321d0601a54cb3b058a8295042014401f40f34a20a854180533489f236d96810a074499007fba9742906ea5cca4118c007bd28560608c183d3ef067c01a210ee47d063912fd9e403ae5d415ba53eeb97439046a5bc5485d82c15f03ea0c974180589615258ec12402d8c9410a6eb63209042bc18f14202021504201c8db75a0505cc828143ae5cca4184c973a0407384b2062ddfd1fd818302e02be3419d1f8e064d0f40321506010c85218050c0fe1a8829fa988424185a962a06a16d8ac185ba62a051810062b432a5d2016b54730019ec066a41b9b991b018018220608019e6067910062bd2a98816994a85d9af94076210804edd8bd8cfa98c86415615258ac12b52b372d0fdc84805b472cadb98a0419270ca854804321502010c85328050aaa16d8ec185a963a0616e98e81eb97219043faea201 0x402d8c841001aba060d1f063c818b66c190197d06bb818745621ea06600ea9670403aa4d413bcea32109043b10ec5f9f73d0600018b2063b802e50d41060a4bacb17b1a2354f4edc184000eb4350403adcd4100eb935043facca01ba5eb3b04ac43fadd60106088c86e82c100ba75006a4c842411716f52ff0cba93807aea58241009d018a4062801aa806088d17306af018624705f8789065a418e00feba780439d5dd9941879060dd9c4b13a2401d884810ca751805863385c964a045c54b0ca87b32b04018c8441179060a003ad8d41014f1dc018a60670a36a6001ab3060e418b75fb2eda75b32b0418a4130175015b4186f069f5fdc025d4d4106ac01836061e018b400b642506a1ed8ac12be1675220c872180485d8c2816fe3a813f061f81f25cc84241a87b63b04321cca0101d9018ac06aa14c94905f02b02a1486017f7985e62b058906a05fe6210904023c13b06a90182a4385e00679c182e064c41868062a080ea06423a2b02a47f4121eb9430904489d65886815fc1dbb98e00190c001060fc29d8c201200237060b55b44d8025d8c415b2360578202a96c1dd05c83f729e01769725928127c6e86325beeb942090401908001060e0186ea76c94b04b0a762080508007313335697295a700eba8507aea58e4106391db432a596010ba36656a008ac19e812a72d068f4019508c1)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1063dc6c4689bbdbac6901d41a7e1a11fc0638c7b5062b7eb20594754e0b3a85cb4b06a16dd2c117d00b7427055cbadc8424117a42a5eccac100bad6ec18f7063ec19371ea7a562d0a80b807c0f31ec1375a7060a429c1f402ea7e4064f9fd95f1fb818f6063e87a403b2e9c100edba7056805d436a5d6010d8a7b6a58e410b3483b8f1325ae060900063d41b2d242a58ca010a6568eca8549045c40063c98c81dc192e76c1a2175b97ea3b05f1711bd5e10639d6c5f941b2997ba32a0592e8ca810c9721804cd81ec3fdde21658ca8100af16b02c81af0061a81b2206be01b24062a818e8063b019281bb7be4b80756600699c18780a60a15e40ca5318041f018237f9067e95941c01e418650ca73280419d689b1e52470659baea50e410cba8580432e9d60133dba7e63b0418bc1b26b41b185a964a042a402b406ba0186206d0648018e406907206bf018a24b01b37b6066cdeb93066957b96b002ea4c8138ccc6d018b931ac402b20638819c6c41afa062812b98d818a8063f91f0606985ac2e538cac1062dff8c84241336330ba4fe3b07aea50a417a600ab41ae1060ec19818f9062f41881ac1af5061ed2a46b1ebccd4c1b575a932a0451ad5681f006c24a0869dd982801a5e981a17991900a63210904698f8aea798ec1065e9e8c006bc018764a462c068cc187a062e193205ea16d1a3 0x116114327e061d0213734fe1db007710d08cb846f8033a065d08e57a01a256ba6ec1351bcfeb6329046f0afc0069cc0372190127972b6b70c76218049060880258c941019e01afc06bf86ec00c8414123b1bc7fd13facc82410818b6061a9027431ac803312303e1069a8fd4f52f063fc1b7900cc19d08bd9c826b04762726b4061d81868376069ac19366784e01b33ae00cbd9cc8b99c41af9060c54b431d8ca01064f8306a888bc6c57a89c0ad12e3fad8c2410e90ea001a7e0bd4bc064c81b6e36e0c9621805ab53ac032a229065f84801b72065d8193a064e01936063e18d032548601606c46ec68419ea6a962f32f4eb1a2064bc691fece06bcd9ac913123d060c4032a59811eb065a819627f22300c76318045232985b32b06992ccac116685ca64a0403232220b73b32a975c932a046940321064b4196d2200608c3b92c5f95cc40150808112b064e88a08ac288ec297fad281a5c932a043e94820100bf1ff99f818ee62206381bc07ed6a802590d41188bc6a448cbe4dbe9725d2810e71bf6bc27c1e01e10a9749621a042a1c86010a87418052859f4888192d01ba9ea019b75a47fe1b91ba064c06ec02d90dc11b517e1a81f00c96328046849daa5facec11ba1fe0a221600bc87c419660e8064817f01922064f81b3a5a07f46285e200c965005fd43d967fd5a377b1246615f10a6) (cond (Nat.blt j 14) 0x418a90032a54a0184a952a04b806001b6806ef401950d4100b6535041a6c267a84b63b0418f42bc0dca84804e94eed52a1ca810a8532804747d203721520120006db539c18af06dc98fcb941af57f14af2611fd163063bc7cae5cc864137e2b6985b63b0552a5ce810dca5480418f7caeb85a06152d8ec100df0187c067c09ec8cc1ccc067a819e80679819e406789df81ba806e9860c247a4781e72212be2b023a063a00184001bac6281fc460570dc9321904006ea81afe1fb17d6e0795d8073b6275630628c006be81ab106a9c371d920117a7c4069a9ae7fad8c6410c963180402b62ba2b477a7666f21f357068006ad154d21421fa648066ac19a306bd41aac4b51731766c19652b52b31f276501444406e801b33470243f718e0106aa81aa864032191812b0064b0182047a22c12e062e88b8a8819a01f346a01fbd7f418794b10669fd8c84241266eb9f63b0418f300b061b07cc02d8c8c12419a377916e42900da0906de099d7d802d90d413e11ea2ed2af7ed3eb182f8c85842c1226feb6109047e25ced86c197ba63a047b41a342a5060f4187b1ee4371f01ef2773611f100197c065d81974464460065a86b4584a900087a87065ec036006a8c40097633048f818eb53706c53d63b2e1065bc19614ffad90a410fb3b60fa23f5fa00cf48f0183f06c9d9fda84a065ddbdc03259481 (cond (Nat.blt j 15) 0x54a81fcc2af0b2066c802e5cdc138cbd0d4f5037150601487063f0accdb05b43064801af70e4078549732a0419790002ea5dc12a22aeba7310904a89525cc68100cd13b828952a4ca8100ff81bbb38a9c2a0d064d93c81c305300b3075653210904bac1a7d06b801abe062bcaf419a70a8732805521cca81eb7f63b04fe01972065c367add6810feca880402e6154100ba857043654ca01caeb75a049ca952d8ec127207527332701ab8cd018a44fe2b21b200fc41d8afc1a3f068f41a39068dc1c2307b06ff58201abc7e57717f92395ef061a4186b26efb6321904d3a437a064a373fa628134cccdccd94dc4dee93218a8127b5cc88032a58c1cae975a0552a58e8106d00fa81a3206fd81a3606ff01a382b8064d018ba32c0648875e8849632a05cdd2952b5cfc18397f92d15755bf84c972a048c018f41a5cacc6c15ed7290872108061f258a8100f90ac8183e26152836e3740dc975804b36584c963a0404a54a3eca763905ccbb24c8641eca3219056d16989ac3729d6012f101ff9bd98cae86c14bf5b9001a2606fb01ba9068801be4068881be6064068a19e01ba4065d019664b84b616d0fec848043fb292015818f00dc8408041823377367231220feb6219054c8c0648018bacaeb98a047b002150081458a14d323ae568106f08521080654ad86c1121254ca8195ba63a048b81aa0 0x50bcc105011f81cb056800b932304f67b3b1479062acdac196d3bf062b419b542d0fec858061532cec12018a36675bf0659fb258ca410dc96580418ab00ca933056d02f32bae5e810a0a8c965a04a91aa1abb724842415e9011d10902f0d88ff8b0b20b83f60b37419600ca882a1502016ab6e15e56bb064cc04723603fc06fd2a325d68106ec01eb29fadac101fbc193f3b1061fc19a752b011b83e0e891a8f07280cf02a4c8601759321a058f002a5cd0100a975204025cc8c10ad6a310990018c84817e8188064e17f29db2cec1061dc05680096323044b553258e813ee3e60a2018cc18b57e300632100419660a762180450a226f06a475011801bfd06e8c3a81c630065425048d81bc390cb51067ad8f41c25121063f5efd58deb5ea4d9d4858c2c106588192e3a077862e634854932b0419a3065d41937065a4afc1ec1b784f97b37af77f7a5063cc186ddcbfe3b04290ba535ee974b32b046b0dbc371486012705a200ca9230445bd54c962a04667e670417620a049c40291c5eb92a05abd9b6486cc2c1621b30b061324868154a921a047ac2a1042010b247e759010bc1bec07184299f4c1bfe0b92fd06abe58c842412b71a50e35720a65305280fec54805c065cc1b684019312640aa5250a94615862edb7321090418b2062d317adce8100dc754043714ca01001be5064d01c3a53a))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x106ee019e10029c1af806be85c01ce7073e03d85adc072c17917884b84bd9dc7fb6b0771ff9ac146a47c065a818ac061e0be48068c019ec3a22fb42612e0dc8418045804c2125486810085412044bdcc5be4cfffad8824132236095ba62a06a56d8ac106ebc19b8001cbe073bc59c1af14019632f2062941aef5b95ef42577b4b93f100dca7404372906015ab0a73218049eca962905a9c6066f4fec494c8c4d84cf23add68184a973a07fadcca4100b973304006ddc4b44b92c8654a873a049d44d441366eb137281a2b200071f212a58e810e712b13300a5412043f32a3996c11326e7271133181a27100071ac1c7812512676c06fa41bbf070b819f43f00658018a236c2e3179067e8bbcf883883904c04c72bad96811310f806896616d8ac1004d4fcc18b306c06af41cbd0bb130141be606ef019f13ef3ed061fc182b1766a92ad065dcb8c5cc3d05dfed88424143e4360bc3374203be0be0bf0e012c001cbb5ab101a3f068f41a3b06f891f58ec18b90d59c371d4601010b5fbc5bda9404a65fc067130062d0dd0727b10a8418265aa7f46019767e054c972a0402e4c841065f86e59331001cb55a5062c45ad0b422c384a5e7001b284247eea58ca41629065ec183f012801cb256a5a206106ad04a82c0db91f0ed1311267e16842a0c1b6b062f018a854c863a042f508c1b25066dc18af (cond (Nat.blt j 18) 0x1004d1506cd01b2c481868074e01ab41c1b30152d01a3c4684664a800eba90041bee0628c18af3e6a5c864a04481529d8e81068a46062c50d42c85940441b30ec85439044bc1b27341863074cc1aaf00654310418ac06c9018b806ca8182e1e62b2eb6fa3b047c47801a3f072b95c43fb2960106dd88190c01a242f13bf23743e068d037214601061c723ae5e812f52b7062b07fa3210906165c868123223922d060c819f20019ed1fb2a58e41262013cc58418752f02b2feb3219047f59f80070d93cc6d58dc2c0ca819ff070e019fb0dc985805e890991d0372a16011b91e54ef6e92ae1fa013c0480ef81d2217a0b106c901b220680728cb0e70eb0dc540805cac192d73d18c9c6dd1e4206ee818e3063ddc9c4b419bb4711bb12e13747f0689d0cd1ecdf108c4013b8ef11e019be430068991f84d821ba736066e819ae726660018c44b04ad1bc04ec3ba4764a0073f85c41bb70638018f472412a066e018d1b86e04804ae93258e8112113313416d47b1200688d1843f400ab062071f450e10e572406bf01afe174073ac1cfc0fa7a8072d17f17a17984c84cc34e63fe40206eb4197c062f97d858cbfc5913a1816c0f743e4365c187e018b419f5067b50ac4d4c8059858d24d45405e6072c81a34067c0e98bfd0a81a201859418b84a8478065d84d9c8003fad8c12fc36532978636724a 0x14f94721b5012eb73faa281ea9fb3b04006d84ff11074e51ec1a69eca954904810abc1a3c0c1cec0a21b61be123063c829d8c601001a66ca9eb6b041cf107394aec1cae1201b300a975004b8ddab2a7acec1eca9439048ed7c9bf01b72001a613f407190187b2ffeb6fe3b048f81aac2bb255a00372a10107906a8402a61401101cc1ca5938cac1076a41b6d0a96218056a1c9818e800aa4a88e9bb2a592415bc06d9889c00629dfcd0f81a6f001cb806a80c901b818a6060c8a981a66001d27171441b7b46973107206db41983fb29e011695b453e0c187022306a881da206d98bbc4829db2d2c126806385bec016753c06306f06da81c33093b81a764a04e206191d06d90193e014f41b81da5072ccbfc1a7906bd41cb50748c5b4d06ddd195cb4f981b2b06da41b6d42b0e2dafec8a04f85c932a043f69d60127e1217258a81068943e54ae9f725a8122d5e8065013841c2c06dc41b75061e725bacec11743c8950fdda8a9f6bae5e81c94e32b043fb69601a5dc94a040531062075941ae106ce41b3b06d8458403fb2d813fe068c13fcb54390418bd06cd5d301a650b400c985204032e14010b35a55773f0854ba3b0403b2ccc100b642304b907b402e509c1067e4186300feb35052c819be064e14a83d8295ae07f4890186a2251664a80c4c54981ae00bd2ef279c96e32b04000eca8504f)) (cond (Nat.blt j 20) 0x14b50c1b7336c0feb638051fcfe481018a806af00061cf73fae281069999b91d8dd80075c81b6f077b401950dc11b842313906aa9a88d9c1aa026e075f81aec2316a806988ff91d01be01b96285b20b90e442585a932a07b2a582414ac016c50e773fae6811250bf006fc3801df70778c1bbf06edc1b3d241d7906da41b3b6b10779c98c1be92694ab1be32662700e6435041ae61333efc87e64b05a841a3b0b406db51b65d6d8ec1974b63b046c16a435a74bf85a974a042e8006ac50da165cca8143326606a881c79002e01def06dd41bb506edc6dc1d6d07706fa41be506f850c019c19554bb06abc533b0ab27b2760af093a418b32a23e80018b606ba12e81aae0b706ed86d81abe089a57f84ac2b018fc0ad36362a0af4332e72bb063801aa0001de706eac1ba56255e7061fc187d0649c329886015a67620168c18614bd06b846cd2ac2d01deb06dc41852dc32a4ca0106ec91c14b14894d09069c93901aba5325a612727f181daa0af32a00b3213041977067fffac842415e2069e81ba6ba9642906993acac132f5340691bc479017d549c9c93fc6ed1e1de725ba8ec100b943104be418fd5bd06e849dcaf55f418b5001aa20ab06ea81de2062816801ba0089d49d8eec9dc0579061fc1b3d070e919d48c2a81de106d9c1ba91a91fe0a6fb3210904306ac14a15f03f6ea590e41328062 (cond (Nat.blt j 21) 0x100fe9350403fa8d411eeb64fe3b04edf717f92c116406964cb32a061f2cca8175cb32a041afe62632d0d87218045f0bfd8855cc8b080c8520804037214010fd851804d9216588681129a96b32b0772bfa6c13f200784bc7727f9ac185cb32a065b2cca810d8521806177192813be2f4dc6fe3b048d372bedac197c632a041aea0a97218057bc0063881ae2634063c8197406bf81e1fb80151e83070849d819717256ad0659c1ae14791b6176065cc1ce6362669633b64e32b041bf60128dfb41afb065bc193f477001dab078d86c1fb06c41aac009c81ba706de41e254e92a75c1b2563f06fac3077b25d48424142106be01a7e069d91d00076a01ba50788ca949c01b774e7541b2363d06ead81ef362076d4f24a06ca418b3072b81aef4732198c5c10b10e81a794ab06447b06cee5d298ec1c8ea97a04206b8ccc8d850e973754e3001b7427d06d901cb9071d0a073a7faa58241ea9f63b053802ea4ca010373faea8106dbd2fcd00dca85041b20062a81ca546a06ca81d21061b0ce49dc1b3e06fc81bac47672206bb91c41a6c47200ca970052846f4187932806cd41abbb9ea75a0772ffaac1ea7f63b040075e81b77077d4a1e1181b694b9b65e63b049d8dbd28c9841ab25b873411ad18d08e01bec074f97c11c1e881cfb1e506ba0883b29d824147b0a9732805ab11a87e0b008f81b65 0x16711bf0032cc860132b078d00072a93e819fc06d881a20071e0bdc258c860146c0a63218041e38067a1dd019e00bb066a81b7c06ea19c9cb019e606a807d47d0db01866225072801c2836d66e066c09e45e8066f2f40a34f80a2101de106e9d2c0037261010b90bf06798193e06dcb73ee62813b16f706c94ef90a9ee50a4066c0a04f507e071f01fc1e32574060f0bc54e934f40bd241972205ec3fa4ca01071c41c2f061d4187752f181d03e148601076d81db285feb4a05985794faed398ca81065ebb2590a41572618ec0075b5998bacd4ee0749d2fc2901b3c0b70dc981804186f17400feb94041e13b41d029d8ca01078a55ac02e18dc15303a633d56d3e400eb835044b07a44a837258a0163867a06cb01b70d8fe96a04361886010d8f01db606de84976bfae281001ba426586a932a043bc006a063d81b938c1b01c66071a81b41c2807881588182a2bf074bc1970064a803ae4cc13bd00eb633041b3c06ca158c19c1c3e06ff01a3625aa9ac1ab01c361bd47913e13d5f837c00ea637041af13b53f41601cea321f8cac1b97e32b04cf81ba5633974a32b044f81b01c818fc081d353a007494df40427fea9639041b2c074008247d81ccd06cacce98bc4ec1bd5425426001d69070e01c6006306ff8ad403ad90c10603e9eb6420905df2d93a8ec137e4f432e00fe4350403f98d41))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x54bc3e4cd0cd4007b9819a21002ea5c8184a972a041d645c0065bc1bb1076a03e612e98e81328fea6109041969301c35952a61b05101acc2073ec1ebf074841cff0e507b94ce14ec490198306fad5c4bc006b23375a0064073b01ce8073985075f41d7306a981a32066881a38069914ad2b448c1cb00f00dc984804780bbc1ba756f57463bec9742905ab13a53a01a68495dc18e84be4ea6e44ec73b25cca41001801ce833306eb81d2206fe01b7e536741aec06ba118dfc81cbe070901bba07abc1a7a06ce138c3078801be64ef4ee0f9062b85e62b0418e55fb471001aea461072f01ead073981ae67f006ee01b364e1073893819a01a78070881da1069901e7b07380196832931ea9e81e9141ea54214c86010feb848047a87a539c18e25714ec060a9d4e98ac146bb8ea75a041dfe6bc503981970181d79075b43a87a802ea5c01fea7329041bfa064ea5529cec1b8ea95a04006df432ea1201064e87b0006eb58f41a6d06aec1d764ba4b953e568062e52bc7852edad46fc032a10811f0141b7a0c1b76319f12f42a5d06014bb002f32a76dac1064d54a80075b42f802e98c81fea6329040064d4bd81ca9079e81b234ae635069941cb3075b81a31072b5ddddb41c731b70873218046e12d418b053f4ba7f884ba62a050e41d68077b5aac1b710c2d4192f064fc78402ea1081001b6b2ef 0x58d08c216a5ce811764bd1750c400cb41c367f2071e840d873280763ae5e81171174016ed2e4193d0ca9738041b7806e981bf4001eb66f9181bfd5a26972ec3ad3281c8070c419b307ca4598bf4dc41c754703ae7fb060f54c01d210ec854805fc0dd1cb0824206fb1694bc56e0193a06e901b7606fc8007ad0ba8183b0708d681fe41cff46e060dc182907c9c590beceaceb1bcd8accedf9c25b737606dfcde0937929fb4007281529cca812fc3771dfac8001eb16f457d5522e73a832300dc980043fb66201070a9f981f2213f2f607280eb11a4e9c1dbd06e9059d6c81c7c2f72f92ec6f05fa00dca80043fb6a201101d20072e8ba4182206f936badd6812f00da532805f900076c2a16d92c15b01fc06fd188000758c1c6506f9c1bb96bf076b81abf069ac1e39076803fb5d60100ecba405abc1bbd11b9430feda48057f90881af0069e81d34074895c400d7632806935d8a81a4d763a041d2a073d95b4000fecb5041d756aa00feb84041bef00d944c8f074b81d2c07bc95d03c81eaf06fb053819b006c981b3606f914e94a81c3610197c12b074078c98b94bff98c8641b85e63b040074ac1d290ef0063213041b32066b01be0526070c81d24070981eee07aad5c01be806c894d8cb41ee8076c54e5ee99e14941bac069d0c98ce4ca5ed01934064c0ce00214c90152e078c5bbcca82) (cond (Nat.blt j 25) 0x57063b81a01968064c89f802a50d4175dac1d657af072a41d73074c427e50d0c00067073e01f32674064f02882b41d7c57a065a819a4060a0ce9201dac18eb066073dc1f3167323123e07a064ec2842b0cbc1d772dbe41eb9071ec28803f6610120500964270418f9070d5a1f20d7621805a6f5fb25a810029d3de97659281fec9639048c9a9000638d0c41e42902846d96fe3b050c52cc5a49207f4cc0042f0770a207f00fed84041801c6e213c61765928106a8765bacec185dc94a048d90b2532cca814adfecb3090765b8cac13281f5001bc1e818e928788b31c8c0071c13073901efe66016b06e0790764fa1610e85218041eb907ab41ea307a841e76735061d5cac19c19350680759d28debcbda7eb6b061769d28174a932a041f720da72180418eda7c932a07fb2d0e41773074dc1cf506387fb2cca411b9964cb3b07b27ecec16f80053f0073c41f6f76f1e806abc18ed001e6f06d06a13f073e87a9981ca0fb989d1a4192a466074f054ee56d07a89e91ca9c77b6a59241da9eb6b041cecfeb6439040079adca019204353ea072d11b21698ca812362376a97253fb4304e4001ee306706407cd96bcbe58891f45ccf80ee85e4ca8cd41cb4070f819e07fa778073993381cf0073b81cec77e77a7620ec85380437214a0100dc85204037294010fed858047bf6bae6281070f1bf836fc (cond (Nat.blt j 26) 0x43c03b42901cb7072953cdcbd7c029c1827001ef10a90ca6328041d390ee0eb091bc2895a81ca34a172d003b438829c1d3800ba63007fb2e8e411bd075e1c4f4073883a09a01f706b26c8a5af995eb0a42ba7a8073982ac1b2a2559d1f800a40b9079981f991bc075ddb073841d3507dbdac419790ea0e72675383692641a751a8419a7076d422770aa6e9064cc1f08c807a8073803a42f819680787ea075b01dae0a3074d01f6e6b06a00b60b7077e80369d501a5dcb4a04207736b064d93dc1881b401a16b0068060d41849b81dc07a40b47a20b20b3072f01fc1d3007da9ab11c82e83943881fe6071c14f802590941371069060fc19a1076bc227145f065d41981fe14721a117f003806d41d702600a36e215f18ef81c3e4ab53f003882fc03fb6d0100edb63041cbb07a1b2075b48f41cf1101c6b36d070d4183b065f41dab149b4281aff6a3adac16c2a18ca013b9070e52994e80077074a01f626a4065b02f42e86bc1d6a23a52b33c17a1d9d0197a076a2976d928126907c6bb064941b88900072d81d41d2607d81a88196a0bb0b81ad075a08e3adbecec123046d0712ba3e42224ea7eb0076202055a419b04a20a8720804029d8cc1417630a0418ffd87e32b056801d69761d28126101dc81e7500a96330402a58c4106b1a3074f9d698ca813b307d0729c2942c02b4988032e1481 0x1ba9630907fb2e82410738005ba5316f92f5001f277e40f20f30bf1f7075c04944892993c419e2077d030a08968444b876c76685d974a04bc87b149c007c942f529019e0077c93fc19ba1f5076c1af41cfa1231202a04eb7e00f20f30def9bd93f0bc82e42e08e41de4749632a052901dbf060cc007bcdf801f230bb066e06f9ed128819be077c07cc1dae6bb073b13b4a0ee0ef073e01d6c00b7637043d44803f41ce7072d548c8ec1aff620060dd2f1289d9dd84365c86013fc10ef01cb8070f01af85664ff97cb32a04b97b2fe8ec1001ee800ba737052dae8c842416e497ca32a041866001cef0b20758c1f7d6bf0669c3566377062066d41de70819af0ac246d41cad07f95eac8cc0081da20f70ec0b107588c347a41da4068520073b83d09d01f7c6be0670662352716ea065d81942997dc2d1fe02c02d81d7a2e67b4073c9d39d9007b50f60eb0b007584b307a01da30674ff073b41a6f101ff7072846073cc1e726f1142a8190a8d0c8037215010b3095b81828077817f819b2072e01b3401ecc2b84073c41e700a80f40e9074fc9287981da10654fd073ac1a6d00ec98005bb81842c02c81cee0f03fd7603d2002073b41c7d073a42b03c844ba6f13ed066a41b8007fc81c7c381ff407f983c43b82ac78c1d7e26e074f01f766b87ae063b819ae07780206106022f4fc6e42e00031e2))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x5ec9ee01b44a8025d484153e85da94a05ea95b32b05586a52ccac10da9518041a3907994df946508281221642b30b043a40060881abe7db1301310fd076b81fe872a067c858c5808d41df02e0138073b81a3a301e320819b22255800fc076b44dc5896a5cb1c5b50e4073edebca8c48438c0060816f07f9fd01abc7500a0b94a5ff84c04c43ec8cc014c84c1077bc0194c9010096531044ac4b019c1f3a0e87218041da807f89c9019ec13d13a077a8ae84c818207f6730eda953905fc4cacad070739c1a33141e2b3159dea419ab0e30fb726a64c93b0617699281da6eb3b0400679c1ffa067b4eec19f50748d8c41b633a9062ccef42f4365d0601068f0f8001332280778cacdfe5ca41de5009652504abc1c9d6a58a813d0dc1e23067c418afeda7639042e0380f80196c002833077dc183306dcc19b10cab004f97ee5ac06ab0480484d1ee7e413112e0eb223076f8ab81d7c1260782790c3c03b818684b30e4077daa5ad0ec1060c42fc006bf81f6c06bc03cc1df46f74b1065f8186612228bd01cf25292f752852301fb41def07edc1eae073dc1ce7072f41cbb67572f071ac1bab06c9c1a690798c8fc1d250fb065d418f10fc5e8067ac1e395755aa147ac22f14b02f5061943acbcc3b4bd83c94b80077b81b9de83b2176d92810ad52dd96ea3b055a0006684794bc4e003f84a41a2c (cond (Nat.blt j 29) 0x106cd418b3061cc1f32079d41d3f06bac1d69061c7eea58e4106c93eea58241fba642905ac9d9a1f2992812ea079a6ea7d8ec10aa4ff001f7006c94aa01db107ea01af31aa17f1640b30a61a7077d4029d8dc10a0c01bac227a73210905dec186b0a00db0ca7218045300622065a419210bc12b074fc02e4c0c106ed9c864c2c16b8001ee04c1afe07f2310ac06e881eb4074c8af81d300a0e0021cc901066f40321c8c1101e08f02dc499094186242e5b153c062f01d3a066a8ee498d5d589c3aa5d601001c89849814ecd9005e5768078063ae1f2e8e8114290006bdc9e81d7907c981efe07bf01bbb43900ba837041b20068e18d5d981ea6ba7210904284d87ca32a0419e206399d8c007cf84c81de307ff5cfc5e05d49a81e252f516d2c19f3127281e3d068ac7dae0c84241075b81d6c77a77800fec85041bb5066fc1a331f37602be079841e3d5b75e90639c186d7b93340c86328044cfa1becec1321da7e86b044829f20ca810c1eaf76500feca504abcaf402e7473060b41fa7001b34061c1dc01d66017a48ac1ae9060841a820caa5d0748c1ebb001f2b340534060a579c1ae713b13c0682297ff126076dc1ff1733566081e3b068841a29470565074941b7d00182a5e622806b9819d4cc182813a13b565074c090a806313813907d8c5ac5a04948f41df82e8160079f8a79b7b00ac 0x5ccc28e5066dc19b152a583614ca01582824061d8a72152a001db107de01da706ccc7e07d41b6706fc419bd078e419bf0a0cc1def06dc47801d3506be41b217e507dd81df706de41f721e607d941dab0a8071d41a3d07ea01dad0696ec07bac706bbc32d506013f66f054ba63a04fcce23c0668419b3061bdcc6e82c1632ba0b042f8d6ef973ba2b040077a41f3f0769c18c1ee5076ac1f72076841b2d1f206dac1da50a2074bc1fa2077fd886e82c16e8068c019ae2b930d07ff0fbce061bb63ae5681fea621904fc0007af428ae07cac7b81f81b611b61eb07b84bb01df507fb01b374ab6bd074e5b885feca62904182c00a9623055cc19a91c83ea849621a0484f53ed068a892b30018a907ae428aa074d5af81ee306bcc1c7707e986c87a879c6dc6e01ebd40c6ba24406b84fa5b8cf9c010c40010669925704a7060c0365cc601001ff207e8c79c791548f0ec841804037210813e30fed848041831d8ea95a053b4f9402aa0d854180617298a8106adce0025cc860106addca002a5cd416b6564ba9320905adc18230a6001eae849321a04edc197784ca63a061329ce8153fba63209040298c94100a632304029cc9c17fbba6210905a0b507d06aa8025cc8416ab6ad001b2c2af076b9df01aee06cd8187407ccc1d6006bb01d6a0c1b26066d1bf4006cacab81dad1ddec1b6506bbc1aed)) (cond (Nat.blt j 31) 0x428e1060841ee3741c3d00feda507b7f2ea8110b9aa5b2cec10b8070bbf2cc8641077cdff800c28ad0da9648044bc5063c41be1078bc7d000c1cee063c04078b81fab001ef712106fdc1de1001aa0073b0de7b6bee6c1063a436a4ca01078832a7ecec1edfca8a04007c9430bf22c281e2307ca41db107ace1ea58a81168078986985a4ee00063a41f2b076ccde41f23201e2107b076fc1f771f70a2c5fc41ab90a48c293307adc1eb907ac41eb3341c2d0a49da999e06123076d43d859c3dc49418e7078945471ec963090658f2c2c10609c3b69d601062e01d621f53b41068800a3fc292f07ad428ad07bfdfb41ab5674076c43c81eaf241c29101dfd077076ec1f736a20ff0a48c01d90801162120063881e20075f01f22076a81eac07d99fd3b658c24122417f1623b10018e207c901dac07bf060709828ac27506df81824071881bb07f20ac67f075f96d83218c60106194010307be82079b13bd5d00062fc28225a106dec9c837685ec06adc186167b5b367c001ee607bb8206780fb001fb22c001f7d076d81dac06ce07f47e8206de1ff81e6056637a07ca15c0007da41db1077cc20a3b41ef507c9c1b4007ff41db407dec1daa06cd87ec1df206dd07e01cfc06af81c7807eac1de4078a15f028ab0a2a419fe6f1067f01de607ba878c1eb806daa5d2e8ac106adc307c9c1f214fe (cond (Nat.blt j 32) 0x1731175063fd5969765d28137853c0a851080545d082810019730ec9858040065c52800065c03b26120100196e2be00196d1bc00196c2ff00196b00dc982040065a49dc007a8802ea1c0100196643900287000cb7520400a298025d8dc10028a46230028fd3ad0028fc5b60028fb00654330400a1f4026188c100287d00976230400a3d4019509c100287900976130400a1dd700192f099b460648c28f4071ac1d45c00069d8296c08297c07c800069d42963072079a41efb0a3981bb506cb4182c00974370402590c0122a7b86ed07aac19fd5e9076ac19a70688c622c534060a4df4192d43f015881bb2064a828636684e5063f95c832297b706ec01daa56ca76cb0b0419ff7ed37400286f064b01928666063f0036a58c15ed53f0a0f01baf07adccf81b2906d07cec1b81e6316806eb41bb30769c1d6b0739c1bff43a569a96cb0b04c872c2c1a96cb4b059b0a07ca9ba87c8ec4dfc19b400fb635065d32cac164dc32a07b67edac10a58a17b592810ed975804cc3b5becec197d632a040063fc28620a4e4296907bb41ee9077d418fb009760305ef8d950b4be8bed1dc353c067c0589e9ccb1988293e6e0974cb1b04dd000a4d8296607ba81ee67f6077c8025d49417f606cbdc86582c17a31bf623067a06f818f832342a368018078c41f330ab077bc1fa72418f507e8c29330a58c1ee7 0x41d6807f801ee66f40626f575b321a04ba929c1d6a371d6810617e606257c07f9005eb2019c283f066cc28650a5f41efd0a3c81eef07fbc1d6507ef41ce767f67a07be419e97b206fcd5c0d9c1a31569069cc1cff0a95418041fa252f06d894e8ee41cee068b13dddf6164c86810dc95180545d882816ed95b321a05e6eda8db95a04b880073c8193236067800a07fa43c83d01af307aed6b41db50f34e00a6c0cfd98c1fe107f8c1901c6b063cc18ed063c403fb2541079801c787e3099d8193a064c0183b5e20028ff7ee071ec18bd076841ab906aa4186b07be419eb070c5784037290015f00dca40804192d2e400ca871053e18b00295008106fe53a93f81b27dae985a0436948601003a83079f04e01ebe083a039d6d58c00081e7b13707af418e9079e43a4296f0e437447517600182b0a0c96e01c8296c2c2bc02a58d410739418ab3b626ea4c42415d207dc0e941eba0b21c2a0025d48c106ddc18aa06ec45ec1fb10a1a01e7f072e41e3713e13f17506bf55bce8dda129c1fe107ce419f9067ac01504081a8dc97a045f6506cc2c12af6b90da9418045e45e05e8006a0a0a96c01cbe441eb40ac0a7cb3210904df8b472a58ca413ad06ff8197607a99ad02a5d46016b4065a41cb1078bcae8aa0aa919c1c332a900dca520419760a3b9ce8207e91f88a848b41af8002ec19eb63a)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x12f95b2001d2d0a5ec1bed5e10a994286907fac20c1d616b14bb005801d2c07cf9afcbd0bc02a3e0a0d0799eac00a6b018bf1400a791b8829b50a0a8183a07ff81bf80a5b1af41d78201a7432900ec7540440ec54180407ec064ac28270a08c8cc1a6b067d42801f334e52f80029e06be074e828e522006de82a588201536004e029be6bc074e029bc0a38c1bc282e0a0b1fbd390bb01d7406be3fb1d8e415a5069b4193526a0ec7518055d9c07bb169c187f0759000a10a70a1e5894292206c0a0a41d7f07fdc2e828e6065dc30a6e72a58c241516cc1fbe0188c2920065d42901f27065fc1fc2941c73067ac1a828230a09428290a4902bcdfc1b3306098df01efb7290a97528056958b0bdc39019be2e56320a3cc1dfe12906ab25d32cec136f2c1e69076a41c2da76cb2b041821142962067a8de01abe341c26533060981828fb63209058cb2c2c1064f29f718e8101fd9ea81c2006da14fd8872c2c1064e7b63edac185dc62a043b61520100283926507fd4bc8bd0bf0196b329365ce81a4db63a05fbd5bc1bf706fee5cf2cac107a801e34631b20b065cec86c1070d000718419b90a1ad807fd41d6b07f8c1903a1ee01bf90a6a41d3d56f06dcc1ead5613e00073212041cf4079c8fa8bac6d06d83571063941ffc07dd14d6a36e5e81701a350689cbb06e5e2b27c6dc6d86e00541ff2 0x1068c81f70001b59c419bf0258f2cac1079cd78c196b001dba06bd81f2a075c800a2a4ddc28a70a29428a10a9ac2a650a8a080a49028fa07a9c1db90749d30798418b3070dc03eea541065a1ec81eb2065903ac3a037258e01675564061b81f2d063d4296806bb41a336685b1771066a419af169065bc1f7b07da41d0296e068afb5fedac1075b81e7600ed756041af31953718e81243b5502016af072ac1f0928df000a1f82a640a884287a0a8f828a23706bc0a2801f3607c881974075a81e72072b81f7807da81af0068d0296d06bb81c341e3072e81c30062b01f2807ab2e98c8641632cb1b041a2c06dd0186706dc01f3c76a6ad674219842923066881960edfb98a0458613718e8166c06b0ed84080617718e816796a8072901d65cb2c6c10eda84804dcc00a1d42a3b0eb0a1c42a350a1dda841af906c85a941a3d6a33b584a732a05a9c0073d6612d8ac1064d82e40074d429a37fa06fd490a0d41fef6af0a7d019391028730a1b4286b061b59c029fe06e9c584a962a040372908107967d33c07b068841a3707cfcc901e710768c187d071c59fdbdda8c01829bd0a099b941a7c074c829a07f70a0c9ab0193636307d901bf21029ec5be435070801da2065901f6807ce99fc293d06af8957c401eb8070e81eee5f054a962a041ba16a37e306dfc1a81ecccb6bb1d68101cf002a58d01) (cond (Nat.blt j 36) 0x16828e23b0074c02066b01cf0065f81fb0074e0293507d881cee07db01d286c18ff076981eaa06ed818670a2b03b400aa844c990a384ebc1f67069b480a8ec1fed6e906dfc1ba172b72507bb41e2d06bac5073cc19a16a5074fc1af907dd419b36b507edc1fa906b8429ac06f8c1cb187c963a04286c073e02a6f66706294306dc81bb40629d9ac1f7c6ed072a01f3c538060c81aa46ea5e00a291c941930b97f63b052d800a2a02838064b8aa99cc1a6c001fe907ba42a3754489707e94297e072b41b61073d4371d4a010628420a29828360e7064b0aa19c41a6a001fe707b9c4801fa3072ac1e2706ef43ec2a3507d841a674c1baf06289aa5ba01b3d4b2064ac287f3f7069fc182d0a406fac1faf1019a3001f600699920a2e8ea018f37320628828a40a1f8287c381e24181bae1ad6a007dd81f4814407b9820ff0fa6a80c18a1072a01bba06689b9c187f07eb828c04419eb065e55fc293c078cd6bd7816e81ca1001bac0f86a6061fc1bb80678018765bf0728000a3b41fa9068eda941dfd07de419bf065fc00a8e41e22078981fa8068e9a901dfc07de019be065f80079f4a065d41e215ed068e7f258ca4107dd8197c001f390a3c42960079bc37299601079c0a0a2c8e8029e40a6e0032a1841068fc1ce76bb00dca82041f781c1c3e7281036a596015af079dc4171077ec03b6a101 (cond (Nat.blt j 37) 0x143b074070d9dd8dfc61ffb2e8a4137837f072d41cf507e9c1ce362d062881b352e906785bc418e7a74cb3b04ce0369d060100f20e34d9c4fc1fe2075904f828e00a39028f80a880286207fa01fe60679819ea5781331418a543707037bfcb210907fb2c8241874cb3b0418b2072bc1cef7b1072f4ccc18b30072892c1dea0a9b84ec1fbe13c3b51360a2f81e340a2b028f407b918e01b62073881c3262a070d8db018b40f263b66a5ac13207ec828b23610f4130ed96209040141d620061c03fb2cc10040a3d4010ef800c28f10033b40023be0028ec3ba0642d2bc286a53a081877077f018c19be07ed002428eb3b92818d2b828695390a09c2a610f6104f81e35084c04ad88c1fb3062071e428ab064f81f6b076cc1ef736d1731b52b7060e01a797a44775240c1b2706d1c1fad003078d04f41883d480a3a8ee094ad0a1a14e028260a9802920066a81db2075a01e2200fb935041f31066ed4881fb1475060071dc18360a2a5e88ad41a770018070a0902a3e0668061b71a007ec1f436141a760a7c06cc2561066a01db407cc01970060d5e8407c6146d81faf790d45fc4069d429ef1b2069a41ef316f076bc6c418347a047352006c8f25becec187dc32a0419ad07e9c009c0ef0a5cc6cc1fac1a40aa885f028f00a0f969157e05c1c24079c01fa60fa06690d981a6c0026dec108c3b80 0x41fe87663fd07dda97258a8113c063e04f400640660630670a3d028fa0a3f02930242966075c01e2407a90513307d884d51c81c262251a777c06f901bbe1af076b1dd84063dc3064b01fea07f981aee067d81bee3f66bd0e006b81521886813fa62f63813a76313b070fc00620610a4b87075b828fa078881c240c97528041f3f1ac063d08882ae207fad1bddcc28f313006ef7727edac1079d13901e7207a8069488c1a60079e02836081ff606ec919c3067c8282a062ccb0019ff12f06b9d5e018fe63463201d726739729074b17f41c3c973b62b04187d46706bbc075e6df0a7ac28ec0a3d0292817016f16a07fc81d7416e205e91a81bfe1fd063c519c1fe66f83ab075981b780c1ab8067d81ff6067e8fcc2e29372ce8106ed5e858cc3dc00a49828f21fb0aaec1bfc6f6168063bd1a07f45ac5b428ec1036a58e0162700dca9705cc005828e90a48c2074e41e5185df41ba7018641fe007fb01d6e0a4881faa065848a005185d616807fac58c29e40a3ac1e610a2e428ed079b429210a9ec1df72829f006ac4f8cf90607dc41f2507bc41bb766506fc59c81cef32a6370718c1fad06ad41e257af0c380ea840da9748041fa8101df227501651516607fa459cf805855b0bb4aec28e1002f41d000a99828bf0a2b41ca567507eec03cc491077c82a780a3a01e680a39028e60a3f018a9))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x1074f81d2e071e3fb2c864100293e07af850c1f62062e41a380a0b018f9064ec20029829da8c1cab07ff41dc007f0a30a50a6068f028600a680184293c07af018fd6bb4b2070981c3c7f807998de7fb2a4e416b307fec18f652400284293a07ae9f6a80a698296e6c1ee407fb1a0aba110678c1a620a0e03063edac81e746a47f50fc8518045ac007f0a20a10a31029380a5b1907fa983c19e107b881ff407ae1d6a64ab009632104fb81f2f064a1a9869a152a4ec15ea62c3fd06be82838001f02801fd607afc29350a5a41fe754c066f81a3d0a0cc2ae307ad5a5d80ec965805a88292c0a4c0292677c00a854305af4032a150167c07ca81af66aa874c93b0615324ec10a0c81820063c4fd0fdc1fbc24fd90bc1aba3050648a152486c1074bffb248641873c92b04007607537e064b81d3a873cb2b041a800740750a4a81eaa3cc341dba6780a5c81dbc0a48829260a8d46ac1ff400d9852041afb5ff07b8c1e6f079d4fbc1aed0749c18ea0a0adfe5ba81fb5fe96329041f2a06ac99c01ab00a0981da81436950601063e76bb21681064a10941f20a4d873a04006f37854a863a056df6a3a5ac1002935081fb3181fbd6fb0a3e429215fd063f9bf58b41feb63807aec1cff001a81ac507ef1be8292007a803f25960100fec97041dae0a7cc28f60a4c9ee99f5ec01c285fa063edbe860e2 (cond (Nat.blt j 40) 0x4ed8296c1b613c07a7be002f82fc3802f020ac8c1a63074ad7cc287366b0aa80283176f07bd5b8c29bd1fe07ba4296107ed41e7f060c41d73063a8d94cbc296b068ccddc1beb073ad9a000bb0bd0be0a5d01ef40796e20a6f170a5a828b27e40828e6064d41d766f30ac81bb0197a060c1af82aac364002e82f82f560a5a5f8c2b3a0a2c4297307bcc1e01d41d81e230a5ac296d0a69ce77866f201d731c28250749c206cdc1a756e40a1d5a9c4ddeed1c81dd0e81feb065b818fb1b36ae62106e06da5ac0c941ab3002972341c7c27d542aef0a4d81dc40ddb020029028a3002dd30a599f80296a0da981a6a7b0002d920a595efc29a31a75ed0ca9638041a680029670727720829656691c1d6b1800b63c296c07bb01c41b81bc032595016710c9541804197066efe95439041b37009cc29ba0a5a01c7206d0a5881efc07c8019bb4ad76267e002c42b82c8a0a4f5edc296707b9c1b01a41a81df70aa8c286b0a1a4193b069a41d6512b07c851990b800ad0af0b00ac4b93fd07da890a4f1ed8296607b981ac1a01a5ad029620a5e82af67f807fc9f6e82819e907fe01f3e064841a606b5071a1dc028420aa88193a07590707c802864069b800b00af0ae20296507b94293f0a9a01af71a243cda7e96b0428052ab0659363a596813b506594a9c1d7184da73a042869cf2cac1002a82a41d3c 0x10f00ef07f981eb00acd0a07ab90a488428a4081a7e2fe0a6e01d6a071c1bf8f8dbc02866075881ebe067e400ec483c01b69241ead22047b47c0a28c1fe507abc2b330a185f941b670829b70a6cc1d6907badbf41c270a0ec1cf76ef07eec19b3075841d71062945a018a60110eb0ef0ee0ed2003258d410a0fc032a4dc106d999e0522b07bd8296e07aa87f51e11e428a01f80aa941fe207ab02b301e3069c15ef28c842411634320c2977075941d2f6f90708cf841cf742d1e108283373516707395fa400e7341d360c1f20101ea806d901fe007aa81d7e0b600c07bfc78049c8a01ef30a5ace841a81cf51c1a7000b081ea61f90a1f01b620add8292e0a6c06fcbd82a63674274062c02b72073d10d87a802839c3a01b610acac60add4292d0a6bc6f81a6b2a20a9881d330a1ed1ccbd49cc1b674746730adc418af009643104f801cf20a0b81a6d1e85eb3fb063c6a532cec1335068e61ea4ca81433da9eb3b04fe41b7f476002fc38850a9ec1fb807a882b2807be1b9819429e40829bc069c8cbc19331b952d0a6a81aa2074f1e8c28760a0e1df800be101ef76e50a78c1b3b07edc1ea10a0cd7d5edddc428750829a90a6941d3b13a6ef06fe41ce907eb419a50758c00c2f43841b3a0fd46d66c0aa8428327701ff07ba829620a9e41fb60ac901a6456f1380a4a909c20a0a0ee8da818a8)) (cond (Nat.blt j 42) 0x11fb064f81aa85b37a50658920a6c029ac201e3c2b000c87330482370aeb4031d4c4111cc01aa92246274ad76a536cec14b8064c51801c310a5d50cd5f42aed4b408dc41a7547043706af51bd9ad0e400fd0631201210ad98f10506a9c193007b81cbb6cc842413429a70ad8c1aa3075ad00a2dc1ff5064a8acc2867a54db3b04fe59a000fa0fe0600fd301ff307af428b136306adc1abb1ec07be419360a0d4536606cec07c3f03e43f4d0a3f82b7407498a0a6902aee07fc8b5ab064e82b6006a801d681f30a9948c480a2d02b62078d01e322a823022c074a129c7141873074888a02a83fa61601062801eb947706498193487c964a0428620a0c8ad3fa58c241061a4aac2b01b39003d5b0f91c7bc02a591010a5ac8ad2882ba114297f0a68c80aba41fed5a6064d42b3b069ec28af07adc287747417d16f66142942f47143647366c06c8418e43f043a62e003cc3d83d43dd9078b88a928470a8fc8ac02ea5d012a10c297d107b028ad07ad41ef1070b51c85efb2ff8ec143663e064a818e142c73e43762b003c03d16102ae507fa425a2064c42b37069dc1eb3075b41eef0a1cc1ab17330a29d091fb01cef003bd50f30c28aa0ab901fe807ac82b360a6e829b4075b01eee07bb1c8028720a0f81ab046f47d6f20a29929c1eba732075901c2aa4d972a05bec287907ef41de57a7003b53 (cond (Nat.blt j 43) 0x136e36f01f06507106310182e06dc8c06fb81b2406090186a76001e06606e0b67c1c03060b41b710a3dc1a7c06898283706dec1a6906cccce0186c85c963a04016d17106406e701b02d1d641805c91bc906ee53f81beb06eed3f01b7500d9754042ab5079e81e7807aa09f01a23061a474e3064981be80a0d028e2069981b6c7f897ca63a0617298e8195ca63a061365ce81331366d8ec95a040067644c1cd84c4186000594589a705a9e0620665d00ac51916916846706ecd3d01b6d0acec29230a4841aff1028e94e6067f13f9dcc78c8948901e41e3d6fb061901b67078dc1823632b10b046ebfb2c424100589079245c6418c59c5942a546df00a874405ec828fd0acdd18c1baf4f006da4282f068ec727226f06c843b25d601984b32b06612d86c1067d53dfb2cc864176b125071078d41e311b300b61030428a4004e04fcd16070a4828f906bd42aa8069a01e6722e7f906cf5fbdbc5fc46e4183d4f4a5c963a053b76ba5d681daeb65a041b2e07db800ce073dc01428e20094c1f06940201ed3e40254073d40253073d80202ba00080aed80202bb90080aee8020d076ac01c4b41836006076ac0142bbc0060a7b401429ee0040a7bc00c29f20020afd0012906b147fd1fc18e10020aa8000cb9c008984012106712412523e0ada82b6807b901ffa542af60a9b48e428fe0a2f100a8e53 0x400c5384a5c973a040113576005060063900144a02b018e000608188ae40181f290060b50deb00142061880181a01d680052419c18bb0051be2ad00554ac00141ee60060ac06de40141b7400407bc400cba400ca37c003140082843e01aab00d0a5482c428ce2fb0a1fbb6a5864153077f0a5ac18a9070b401b21570f507e282ac6bdd401e470a935a300372158173f0a5941ee706a9c1ea1225063a458a5cad86c153f54a972a041d21062b4050b0f107a588181d429c2b76d85e63b04287306a8c8841a780030a50a721080400910768000c1bc1869003073064f800c1e01b3700206ff800700a21a517e0740780760e807107b3428020a5b429290a3d41aae068e0fc8187f0a1a41eb5061f81a7b073e4187236a06a80e8000c694df80106914e0010600dc84004008327100506c072d40181b01cf600506c073dc0101bc1cfa0040be06b539005063177061840101a45d818bd00317500feb65040182005d81801a01901c9c942069f8306df42b3d06cd41b7f))))))

theorem ok : empty (outer blk 44 700 45 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 44 700 45 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1111 : CC8.value h 1111 = h 4 5 7 := CC8.value_turn h 4 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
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
        exists_eq_left, v1724]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1111]
      cases h 4 5 7 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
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
