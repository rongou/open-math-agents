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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,true)],[(564,true)],[(1724,true)],[(1400,true)],[(1111,false)],[(292,false)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x101500a97650404c02a5d841001fc0361d8c1001f40361d841001ec0321d941001e40321d8c1001dc0321d841001d402a1d8c1001cc02a1d841001c41a00261d941001bc1980261d8c10000000fc100a98520400fc00f87540400fa00d87540400f800d87520400f600d87500400f400c87540400f200c87520400f000a87540400ee00a87520400ec009875004010032d958100000027c100cb6540401402a1950100398025d940100390384021d94010040098747040000001f040261d141002ac02e591c1002a402e591410029c02e590c100000003c1008764504006b00975450400690097543040067009754104006500875410402402d9514100700b6541040140259514100300865410406c29001d950810000001fc100cb93604006d00b963704006b00b963504006900b96330404001d50dc100e00754330400720087524040070008752204007100765220401801d509c1004007542504000000bf0401d508c1001ac0250c881001a40250c8010019c01d0c8810019401d0c8010018c0190c901001840190c88101f0064320040740150c80100600b96170401002e585410000001bc100b96130405c01d0854101500642130404c0190844100500b32150400c018c854100d28010c84810000002bc10087502040000002f0401d9408100000023c1004320204000000cf0401084141 0x1009d03250ca01009c82a50ca01009c03610ca01009b83210ca01009b02a10ca01009a835d0ca01009a031d0ca010099829d0ca010099021d0ca01009882990ca01009802590ca01008f82190ca01008f01d90ca01008e82950ca01008e02150ca01008c0361d4601005a032d906010059832d8c601008a821d48601008a03e1d420100898361d42010089c1d94c2010088821d4820100898290c820100890210c8201008881d0c820100880150c8201007e021d44201001c003fb7041001b803b72dc1001b003b72d41001a803b72cc1001a003b729c10019803b729410019003b728c10018803b725c10018003b7254101e00edc9304016500dcb9404016300cba9704016100cba9504013f00cba900405003b72141001d00372e101001c8032ea141002dc036a6101002d4036a6081002cc036a6001002c4032a6101002bc02ea6081002b402ea600100000017c100edc7504006b00cba7504006900cb9700400e600d98710400e400c98710400e200b98750400b500ecb620400b300dcb640400b100cba670400af00cba6504016400fb96504016200eb96504016000eb96304013e00db96504013c00ba96704013a00ba96204013800ba9600400c1fc032e1941001844d002e6184101f00a98610402403edd94100700eb765040141d4032dd94101900c97650405c4a002e5d841) (cond (Nat.blt j 3) 0x100883b72c4241007fbb7284241007f3b724424100dc7ee58424100dbfae584241009eae618424100ba0afe61d8424100da6e58c424100dfff908424100df7ad08424100deee908424100de6e508424100dded908424100da7f8c8424100d9fecc8424100d97acc8424100d8fa8c8424100d86e4c8424100b94372e62010098c3faa6201009843f6a6201008fc3b6a6201008f43f2a6201008ec3b2a6201008e4372a6201008dc3aea6201008d432ea620100acc372e5e01009a03fb2da01009983f72da0100ab432e61601008ac36a61601008a432a616010089c2ea6160100a9432e5d60100c803f61d60100bf83b61d60100bf03f21d60100be83721d60100be06d032e1d60100bd83ea1d60100bd036a1d60100bc832a1d601008a8372d9601008b83b619601008b037219601008a836a19601009ac32e61201007a436a612010079c32a612010099432e5d201007e83b2d9201007e0372d9201006fc2a615201006f436a60e01008ec32e5ce0100ad8361d4e0100ad0321d4e01007b032d94e01008cc32e5ca01005a832e14a01006bc2a614a01005c032dd4a0100aa03e1d4a0100a98361d4a0100a90321d4a0100a882a1d4a010088c32e50a01004e832e10a01005fc2a610a010058032dd0a01006c832d90a01006c032d8ca01009d021d4ca01009d41d94ca01009d83690ca01 (cond (Nat.blt j 4) 0x7fae58641012a7b6e5864100cc3b71d864100dfbfadd864100ecbb65d864100ec3ae5d864100ebaea5d864100febb61d864100fe3b21d864100fd86c7ae1d864100fd2ea1d864100fc8fa6e61d864100bf3b72d064100bebb72cc64100be3b724c64100697ae1cc64100efee61cc64100bcbb718c6410119fee58c64101197ae58c64100dc2e618c64100ef8ed661d8c641010fee590c6410109a5d50c641010efae58864100ed8eb661d88641011bffad08641011b7ae508641011af2a508641011a6ea5086410119fa610864101196e61086410118fa9d0864101186e9d08641010fee5d08641010f6a5d08641010ecdde61d08641010e7f9908641010dfed908641010d7ad908641010cfa9908641010c6e9908641010bcfdee5908641010b4c8a61908641010ae61508641010a4eeb1d5086410109cee2dd50864101094eda5d5086410108cdead950864100fd7facc864100fcfb6cc864100fc7f2cc864100fbfb2cc864100fb7fa8c864100fafadcc864100fa6e9cc864100f9ee5cc864100f97f98c864100f8fed8c864100f87ad8c864100effa98c864100ef6e98c864100eecebee58c864100ee4aea618c8641008d3fb72c241008cbb72e824100e9ffae58241008bbb72d0241008b3b72cc24100e87ee58c24100dffae58c24100be8bc661d8c24100deee590c24100de6e5908241 0x4053afba8769040538eba876904053652ded9876904053452bfb98769040532529eb9876904043cfedcb4904043aedcba49040438edca949040436edca749040434edca649040432edc96490405a7feb96490405a5edb964904042cedc864904042aedc76490404aeeb976490404acba976490404f8ed876490404f62b1eb876490404f4da876490404f2ca876490404f0ba876490404ee4e5e9876490404ec4e3b9876490403f6edcb5490403f4edc9549040532edb7549040530ec9754904052eeb9754904052cba975490404f0ec965490404ee53ffb965490404ec53deb965490403e4fedcb390403e2edcba390403e0edca9390403beedca7390403bcedca6390403baedc963904052ffeb963904052dedb96390403b4edc7639040438eb97639040436ba976390404a2ed876390404a0ec8763904047e239eb8763904047cba8763904047a471b9876390403a4edc95390403a2edcb4390403a0edca43904037eedc943904037cedc843904037aedc7439040227eb87439040461b987439040374edc64390404e9fb964390404e7eb964390403f2b98643904046043798764390404aaed754390404a8eb754390404a6b97543904046aec654390404684b9b96543904043442bb98762904033eedcb32904033cfedcb1904033aedcba19040338fedc919040336edc96190404ab))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x590b2c6c101bf5ccb2c6c101bed8cb2c6c1019aa1db286c1019a21db246c1018ca1f2d868101bfd0b1d868101988ff61dae86c101b8e58ee86c101b8658ae86c101bdd90ae86c101ba58cae86c1018be61ed86c101bc650ad86c101bbe10ad86c100fb61ced06c101ace58ed06c10189661ecc6c1018b0f9e1dacc6c100f961d2cc6c101aae592cc6c100f861cacc6c101a9e58acc6c101af650acc6c101aedd0acc6c101ae590acc6c101aad8cacc6c101ad650a986c101acd0aa1c68101ac50aa5868101abd0aa1868101ab50a9d868101aad0a9cc68101aa610a586c101a9dd0a586c1019e5cca586c1016fe1ca4c6c101a8610a4c6c1019fdd0a4c6c1019f50a58c681018b150dd86c1019e58a9509d86c1019dd09d8c681019d57b15098c6c1019cd0872c2c1018e658ee82c1018de586e82c1019b5086e82c1018ce596d02c1018c658ed02c1018be592cc2c1018b6586cc2c10198d086cc2c101698d861dac42c10189e58ec42c1017b951cc8281018ed0858c2c1012abfb72ea41012a3fb72a6410129bfb725a4101293b72a5a410128bb72a1a4101283fb71da41011fbb729da41014891f3b725da4101483fae5da41013fbb6e5da41013f3faa5da41013ebb6a5da41013e3eea5da41013dbaea5da41015891bbb721da4101580beffae1da41014f8be7b6e1da41014f3b6a1da41 (cond (Nat.blt j 7) 0x407a4876cb4b0407eea75cb4b0407ec975cb4b04077e876c94b0407b185cb94a0407e675ca94a040764a8cb64a040762a7cb64a04076097cb64a04073e87cb64a04073ca5cb64a04073a95cb64a04073885cb64a0407367b675cb64a0407b475ca64a0407b275c964a0407644ff876ba4b0407aea75b94b040737987b64b0407aaa75b64b0407a8975b64b04076c7bd965b64b0404f387ba64a0407a275ba64a040734876a94b04077e75a964a04063cdc9eb3b04063adc4eb3b040638dcbe43b04072a876cb3b040774754cb3b040726876c93b04067c54cb73a0406eea7cb63a0406ec97cb63a0406ea87cb63a0406e8a5cb63a0406e685cb63a0406e4a4cb63a0406e284cb63a0406e074cb63a0406be54cb63a0406f04ab876ba3b0404a9874ba3b04076f964ba3b040736754ba3b0406bf987b63b0404a1874b63b0406e447f876b43b040765965b43b04047b87ba63a0406be876a93b0406b3874963b040726754963b0406b86af876943b04076ea7c432a04076c97c432a0406a9987b32b0406b046b876b32b040731965b32b04076497b432a04076246587b432a04076072b96b432a0406a667d876942b04067b879642a040679879632a040632769632a040736675879432a040734859432a040732759432a0406e4547632a040676876cb1b04072f942cb1b04072d742cb1b04072b 0x7b7f2e281003afb7f2628101efb72ba62c101ef373aea281003976bb2628101ee373ae628100183f7b6dcea98a0407b4dcaeb7b0407b2dcae97b0407b0dceba7a0407aedceb97a0407acdcea97a0407f6a9dcb7a040063ffae7f9ac10018fddb9fe6b040060aae5ff9ac101e8bb73edac1001826e97fb6b0400609325fedac100187087fec6a040061ba1ffada8100186c87fdb6a040776dcaeb6b040774dc9eb6b040772dc8eb6b040770dc7eb6b0407f4d97eb6b0407f2c97eb6b0407f0a97eb6b040060f361fadac100183ac87eb6b040060e2a1fadac1001836060b661fadac10018b7db9ea6b04073edc7ea6b0407e2d97ea6b0407e0b97ea6b040060b361fa9ac101fdb67b2da8101fd363b2da8101fcb5fb2da81001824a87dc6b0407b4a97db6b04006082a1f6dac101ff9fd661f6dac101fa2a772da8101f9aa372da8101f929f72da8101f89fda1f72da8101fd21f729a8101fca1f725a8101fc21f6a5a8101ee9e82a5f2dac101ee1fb2a1f2dac101ed9fa9f8661f2dac101fa21f2e9a8101f9a1f2a5a8101f91eee61ee9ac101bbb727ad6c101bb373ae568101bab73ae168101ba373a6168101b9b73ad968101e92a72d968101e8aa32d968101ed21dbf92c101afb727992c101af371f992c1015a6e1f992c101ae373a5d28101adb73ad928101fd1d76a528101fc9d7719281)) (cond (Nat.blt j 9) 0x5ca58c681005e51ddefd485a4310a9060a418690740648ddc5be582e9759642a053c003259141ba9643904032a5981c7da96a0432990a01dafeb9a07b6990e41c8fda6a0406bd7f73fb75ffdacafdb8a05be100720fdb9780403f6e481cafdb9a04183b46900fba9505ec003f6e9814f16a73eb0ca97480432a5d6015ad1f506c0e573b0f8742804ad939bb6a50e4177f1b587ca94a04031d91010fdc75805b883a323f6da815b10c864280403eb0fdb85804186d52247e4263bc0f47a07226f86b806333e33c26e7627a85b01bc85ba64a05d06190f95a9c321cca010c87428061ea58e81a87b64b07b6ea5a410fdba880406783a80663ee693e91d8ff8ed07b9bc03f29d6013333f53ad771062a898c2a1d0a0101a85eec3f7296010fdca88044bc18bd6b72c25418604713f93af7736ab589846adde401300fec98805f8cf8d9f5edc036e60c152642c00fdb9404ce5dcc3f6616012d2d2616d92c1b98543904f772c9fdb6a04fa5c964a05057e0049dab5c8418b30fdc98804e8003f261010fc9848043f25d6016a35a32733ab0a85428051e83f7216010fc9408045b2a3f2528117d16dedb940905d903f6e6201edb6439052914f2a3f6da810a84208042a190a015ed5690fc9648041e807ecedcfebb0407eaedcfbab0407e8edcfb9b0407e6dcaeb9b040063b76bb2e681001824 (cond (Nat.blt j 10) 0x100c9650042f03f71960157e1ad93acec107c07d66b5a97190a810e757a0700a5210805cb41c4cc42a1c8601013d46ac5f43fa61601a5c764a043b0183d007d17b10803bd1b8b0fdca7804032a5c410e21f00668002a5d5810a9542804197c0ef0bf0fdca480529c753f2790feb648049a09b02ec18360a54208043b4fecfdcd4750720a43108050a4c873a057b401ea4a2062e9a6dc983fae56015e13f553957f0e4463061e43e5cfd0066d0325d0a010a100c97540401d908013f44681720c95428058d42eea56d92c1060b832150a01085420804fb2552d8ec1c8da95a041943f72120108431080509cc428184c973a06ea5cc641006e91c83a9dc97e9bf12e018201e0062a818b90b5434620067dc325cca0121fdc1fc1d0021d0981b97430906e5d0c641974b63b06ea5d0e41064946e04c1206e7c989590f5dd0c96428058060953bda5d9006c91a8389bd1ca018a2bafeb9a0403fae9816ec4ae7f61b60ab42a53023a7ea06e2cd065a4325d4a010690ca9658044eaa5facec160e3e16590a81527431a04214842016be217430a06a5eccac10c972180405f65fa12ccafeb6a0489c19001a443c0b4061d12b832a5ca014a15237bd0617e922d00b643505be0197307907d290a8698288d85c964a04a2e74bd1237f3eb6431907ad90c2410543108048550c281eb631090421c84201 0x437eb7bae5cc6410a90b447e0f5009bc5a93a4b2ef12e062b57ac0325d181061c819da068e5d658ca81009742305ce99d04c92d949d8c6814f30e216b85c942a0404efeba94390432a5ce01121009743104ed818a4060f8af807915757b5244d04062ac18a75612eb17d5217ef7af2fb53f5230feba88042dfaea5924100988613113d4bc6ce065b5ac81a2467a3a607d07b06a94186800eb63505ecdec579c38838ed93a8ec1282d42b92c95f037ba0b20fa342d82dddd1dd82e02e82e65ee8ca817a957300e901aa10619019695660e736e060a818b00e10e20e30e40e5001a3823d58956d138065a1ab4019508c106a8418644b6067f99d0e801a7f00763200428c025d4c415ac780329958100ca9560434fa4aa061e02a590a015bd008d84c52c0f0feb9880419606a5067dd9b4de41c01b9e9c18c4948cc19e1060bc57af523eb9743904187a5ba0b60a9527430a042a148201001a3f067cd9a4dd4193c6a13a10ba5a9eb9430907ae50c6415b5a5c942a041d90c201526431a054a76c94b048590c2810a762180402281234a20649d8814993810d0186e00feb94041a6c5af783d950f75889419b506085eb570a95328055e13216da5d6d0ac1b97521904186c0c69aa3fada810fc12b679019c803ad9141129729a8fdc6a0485a21c05f742b066ac3f9fe53f418655b5066e00325d401)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x45ec2d42a019e906a9c6007542005c8d2e53a4897aa5842416e200ea9670509d842813e806c0f7064e9dc8cd993e21b817d5600019fc0609d7ac1cc02dd90c1062e8cd85d419bd08ec98c8ec02bc2885f01a2753e26e1b672833420da81920062a0f99e91af94801b04b40063cc18ef36717372726d002b428179049c1c0cd05cc18b87d16ec141c54ebaea58e41eba9619045ac5b0f892c018fc3301b253a1783e0063b31f6e52812eb2216fd00ac018340a907c6cd6e8065f8183a1ab52a06c330281e578048dc16f062d019bb11a997f95885e0ce12f0c063b9e2d8b09069ec376806477e6b84fa4be06617612753885c742a046bc0060c85d818ec6a400ba87704ca87b63b069d2d8ec1064b418f50ca742804ca12a06aaea584241531285b802a81a352206432800c9756041c01975060c59f52cc32950a0116e063914e03fae960107e0714032a50a016bc00dca940419337f5060ddff44f41c14942f08a54b63b06a5ed8ec10648c18eb0e92ff327610a04681dfb236a528147b062cc32a10a01a84b63b040060997a92a9a9003ae5d416714a70669802dd8c017320ff728859632a0438432a14a0126a16e52c10bb0b6009d81964060805c53c0032a5d814418e306b9daa4bd44d01b818419a06b1343fae9e0144c817884f0329d4a01062c57bc60628432508201a94b63b05ca570b9 0x4187e0b47e4067a018e057e85a962a04f10021509810ca854805d9c9840061e818bc06b066a8326036617992c12777730018b031bf07b40321d1011ea064e42982a418230a852100c9195ac06ab019e0065c81b76736064a01aea634061d818b81ff0096536041b257f166363f72b0096327040254c8c156b00ca963054c03214ca0113d85a964a0432ea16011019653771eccadb98a0418a687a964a059a47854a405a206a894a84e018e2063c8196806db1cb0de86e418fe007543107a6150e410085431059cd9c4563b665061c418a122f1e6371a5c962a044a83f9098c4281752931b0450018eb5210763108042a0031d09011b7eb93109043e031c842011b74f34f1a5c842a0432a1ca011bc22500db06ac18f006ac81abf061f07b01a3f36a6b262e064d93e07ac0215090106a88bfc1a621bb56353d00ca75604e881941e152a58e817b76f153307f160001a2d2e81e35620a43680621a706aec1a7c063b130e10b45f8060e8187c060e04ed5060c819ef6a45fc4703e24f40cb54280448d36633018611a15652a30b473912095ba64a053d1bb861281e6364064c04953c152e98e81ea6310907fa98c6411271267ffea973190449c04ed569c8db95a040321d1810fd063ce15258ec11a20658018ac0667783e884ba63a0468818bb792e5eec0060b19e11913a17c0ed819e307833c) (cond (Nat.blt j 14) 0x15880f85428041af02ea72206c882abfad50e413771ab0c22f52f122e3f300db86541abf142901b67066c819b8749a57a1e604065c8fb96e08b4794ad9ac1bf849078004651ad6cddc05bfad8c2411215b51e201f995d88a5cc00369417c46ac526906ae98264062e463e766b0d906ea819af066ad8d4ed58b48a1b843258ca0116b4b828196236c66027823800d9d7bc99c032614817e006eac196e2611a800c984204026150416663b206acc1ab5062d0ba8b9888c79059dd7258e817b914d9c9cc8ccd84193d063a5d7190a814b26ba3ae75c942a0419a75296e373d162864cb3b049a000c19a53e53a55fb6b3062a6a5ad0ec1010ec7a19c418a701ec818ac06c9019a20076422050e48a19bcce418a522b1e626b33f00906b901ae2062f07e49e89e0a89cc98e159819a01780ca2e02e61f80c76428052fc19737a711ae47fddfc7c8ddc9a4abc8a058c006b807062e89d9cc15905d9aa01ae21f75e222e3e2062b87f89a159889cec819a013fad8c6413772bd0fdc428052f00854b63b050b0d8037150a01001a3d6f46705f85ae2a0065d018ec062b3fad90e4152f461064d4ec4197b77d1f03af36b231065ad6e50fc7dc0129062883f01a3b0ec06bd8197e064d01ba27620690655b806ae0d10197a065e0ea87fd68850a963280520ba852805f987001c10f45ac18a75396f9001a37 (cond (Nat.blt j 15) 0x43cd91700643b006190638580ab0f4a073040006ff418bb7ed72300b6303041898e8eb89d8186210c2c3cea16d92c185a972a044f06acd72c3003ab06c80193706bd372ffaac197ba64a07fa988641fea9639041963975a62b0763aa5e8100f901941aa4a97b64b043a59df73faea81722d8eb97a04bce5cacc6c1260001a7b3630c96318043259060122d87c964a041c30117b018ae72e47e4a2628064c1ee877bc852931b0568c037294011e40e700cf452a83693b93420690be629680069d189819240bbfba9639044dcb94006b8c1a7206ed5ba9ed8a70d98361d0a015e55bd7274b145bac193f06485c95bf42ee16a5d281018f4037214810dc852804acc1b2273d069b41b7906ddc182973973707707642080773fae6812bf3b500a9652042803fb616012bf00ca94304cf8cf0372996010fec8580403fb2541fe96439046061d1e997a250acc2c156d85a942a04b1cc3a6064c0adaeb98a042a19020172e0019a9932cec12ac85a642a04372a16013a0a86cb3b041929728631a076a3a5ac1a5d872a043fb69601001a363e83e26f46f04ec4ea4ae063d84c92e87cc2a5c8601217630a04006a90adcbf59dc8e819bf721001aa3063e8ad8bf1ba1be03218ca0123d7a15a501482ea58c641731062fc00ca9648050aca8c3729d60100dc418bf067e49b088c188181806b88906d8819bb 0x1776974ba3b0419bb7fd5e906dd88759610a04784b8ffaa586410d8732806a5d0c641077001b63462065d9fe17919a05c819b206dc5be13881aa21202b15ea4ba7705366a8064816a819a2067d019f6859742a04bd19a439878c5f97ac1abd2819bd527199c4018c40c11bb087310806165cca81973ba1b0400dc8508040261d0416301216584281001b39438065b01abc6b03363723706b26ae067123010dc196b33107e0dc8428042894901a6200d87440433edd8eb94a0418e81000679c1ab76a93e900fedb5041a418e607e6be14b95ac8197606ccc18652e98e816abfea6109041a26d8ea94a057e4006b910904b01cc006a47f3a9061dc0527640a047cd98c4063bc006af018f67ae07022c27c217640a061d32cec1660063b0006df01a77071f819f726f071902e850668c025d8dc16fe4a6466065c8193a6bc063a1fe9dd0196a63c63a5baa97b43b04372596010a3001a210a50c1a636fb6f133b73b1b9dcfeb8a0403fb00dc98405e803a8ce01a87cc0267067f4fc4206aec285bac1a3f77f0e93370691f200fb0197a2f8081a8e99ba81a3e77e0e806801ac4c950f5dec1a3d001b3922f06ef8af0180b8c1a3c67e3ee2f600dc8540418c2067e498ddedde4194c8c39419ce8c007080fc8fb189036150a015018694c1863081b280a10f606be81c83dcc8da95cc50001c623ea3e6))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x13c59c80feda880769fadac1104f5490369d0a016bd427630a0466f4066900139ba9630904989bd8c8c0069a41aaf065b41865963cb0b0658f2c6c16f323f320003e03fae5e010dc9758054d0052506aa5f8c1973062b5bbcbf08ec1a770dc7528041832dcfeb7a0403bcfeba9690773eea281ba9fe6b0429018eb4bb001c2c068a04b5bc80070e81c6c06e901b3b0c1bb24a3067d577253bd3bb1018ef52f1b836300c8742046f19e81860011ec1ba206ec128419b573752106b844fdebd5d4183706ce419f36256a90d50a27233bb7b736100ea96504ba14b018ec0019fd06ec11e41ba047f066cdcd53fc1abf064f5ab40190c0c17ac572060d188869c0190c4c15ff6a3072f01a7f06eb04edb8c1b6e00ba870041b32066f01b2672406d883fb6620106ccc19ed06de8032e14812f44f285ca64a06152e8ec17ae62036d0d9642804b9829b65ba8ec1fea64390418fbfea3109050a192e8c681165d6e8ec1308b8365d4a012e10d9721804b84b8805af068d419e3729641a04bc4bb81aba2ec0019e906db81b7c46d06685c8d3b41aad12b77b5616b30608c1b250b53674c2d01c732bc07c073842e41cb75f55f34bf087bd7c59d42c50941ec18b9001aa406db51b019a006088192a072f00258c9415f51a8531119ed98dd0e586c1069982b8b9dd2e98e814211a0001ae406da51a0197c (cond (Nat.blt j 18) 0x1074815f1714eec31e61a55743e906a901ba6196b040ff3f2074176067c818b61a0762a5db64a041b8cbc04fa2e616a3f00dc9858040071cc1ab606e881cfcedb6319043f6d9201063f83dc547c063e878003258c411e600c9735041b40066c4e701cf706abc1ab106bdc1cb9440371d9414781469cc385f418fa063d86885fc58803258cc100dca71069f725a81001c6906bc819ac24c4a6065801be20ef06ab01b7806b981ae07767f25a213c06fd55b01a3806ce0187a0fd75280403f6dd01090d0182a0681bd015e402ea5dc10a97528055d539402a5ccc1276068b818200139c19a50c7632804446c073a81aa206ba81cac17b27c00fecb504cf0edc5d5cbfb258c241066c8e1340019a1301ce756306a841ae7072a4e8818046f12790d85218042a1486013380718cc07591cac19af066b5bd419a5068ad5070a05b885355374da3c5d8fbd244056006ac26371d68170df8197d218c41ce3069f41ae3072945a818e7070985b14cc7066d4187972506b527630a07b658c6410d8520804aae1765928118be8b382a5d0a01314c0b4c5bc0063841c7f069dc5905994b41af5062fc19bd53958de019770a76328058a81b26074a818ec27e072f01abc401bfb0dc96480503e516c16073f1255353b62f6a8dc75a0461c369cca011e9cf2c6c12f8001cb7533069c41ab7071e52ac03725d01 0x436a5d601764759210a049a869ea4acc6c13b306292176a4a811ad001abc3c1d201e85f210032a1c011e8665061bc047613d061d805ab06cecc0689de8567675b706bd41ae706ae49072a97dd6d41879068841933061a50d8dd89b40371d4816f4073b4284eb41cad0a6fca763907b69d8e4100da7560429436950a0127b5ac7720fca528054aa58681001ab15a710187f06b8c1d3106bb57bc192b00b931305cc8ddc1860061e18a0186206a801b32067f9de01aea073d03721520117b17a1a223017117f069231335061d4186b061ec6c01ab51b11a7014b0b73c074c01b7a075f81aea06cc01cf269ce89896a897b45a442c1793f91760087424044d94a418674c3c56842c44ec2981a755b9086e48b851aa009e05caa5b2cec1069bc5990d4186717b167006d97800372a5411b6009d3b2a58e41162069ac00dcd1223a73206b881bae061901b28073a81c2106a98fa8cf56b82a90a11881a6e061887d44a418a206d815e0222a3ec0a3001cb106ab46c88a0006dc01d74064d819e02e8074981ae006eb16881ce8064b86b4c064a81a26064a076747501b01af4302c8e10c95d8f848946841b3e254807b01aaa0a87328046a95e4fb843351c6976a3adac117a0a86328041929001c4d89d921cf2c6c1067cc04fc0738819ba66e288c81aba1a71ff064906a90b05ed3e86a55c01b38)) (cond (Nat.blt j 20) 0x41b3b06be5394d27b6c6b1507388c12a5a500dca8405fe078c1838127103168fba9619046e81aef01390182c1430168de060ad38495c6a11065dc1af5741d2b27706fb46a9ff41b61070b41ba73bc469127701aed0019e47a000ea975050e8077c06df80329d0812f62e17ad77d06ecc1b39843961b04f4f0421fe6310904057c5c18244badcfb98a04f1a0241ce406bb550748c9bc1be35f506cdc2dc3fb2960106cb8685fd0c99fc97b8032a1c4127aeca96190437294a010748c02a1d181dc9fe6b05dc402a1488106ea81b722fc141a2800e06b94d073ec99c1bbd06fd41c7c06c9c1b31201b77074e41ca862b2650a96318049d41c79fb63209049d49b09a978c8801ba75e563906eb59d50dc3069bddb5dbc1b6f06caee1398ec14e20689000658c4d8bc029cc4201433065b80201ce806afc77f5073d52ac9841bb706eec1dbf065fc1b6506cac03f72d4106fd81b70074c81a32064b9fa0025d84c106c941ae50ef769752960b041ab44300c85208059dc1ba55bd087dd8848f87e000c267606e916f01b6c0728c39c3ad0c0009c0c18b7062cd0001bec1f6001b23698fc187906abc18b506adc1b69068d5ebc191dd41d675e506bd41ae7072e16f589418a7065841877300371d5010dc750804381613b6a58e410b21e60ad1a74615bc5e000a5424046bcda469400629836a5d201 (cond (Nat.blt j 21) 0x434f6060e06e9d2a58e817e333c00a06d998f01c226ba076a89c8306cb8590d911f5f884d8371d0a0133952900866023006e801c6c06f9859869c0078b01dfe7e17bf0097535041ba4060f03071c13c11e8694186206ca8dc018640da9428053addcc8c46c8006c908f56ea16a5ce81001866081b3e6a8070998e87a01c24636221070f81cae066d01874061c92c87b93a81b322604ec23b5ba62e0bc06fc8cf5ac041ad7607727ae15106fa1ab80074d96ec1d81d551e20618c1d635019b3061cc18716657e722b4e94a12b73f906195fa41bef4b106cc53ad65b9181c3d0708d8d40372948123e10a90c6bc06ee91fcceffad8424176b76f7abdaeb84a04d06f91aa805b7086f94e43001d2f0715b6074c41c10060f8f66047c7e41bd061b88981860074f819ae7e23f41c1da92a22a05e653a2a434006ce56d46f0e061ad38c5071ac186906ff697661281238070d81ca6328660061b0183c074f019ac7e03f24aa06ca939098c1ba9f258e8100dca86042cca06ef881dea9ea048c1ab20fe333001d2a5b106b26a281869060e41d39066a5ef4fbd29c1b274e13188d8ecab41be51b80619d2fc02618cc106db81c3a0768c19f0984b63b0402a108810699bb6d8ca410dca428056f14c293258e8127954c863a041bb606fcb6bad92810af22d001d23063060c01d304e80620097633041b65 0x140828ac81b6806da9ad089c4b01a81ba66f0071b9a889c49c99f01c62078a81e6f0679a5b2a468106b0c7b0799bb45f83725d201446f09801b6c27407e52e001c6b67f0728c19c1ba306efce8819f37a97a1276066f41af9281b6b00a91030403b2a5c1067b4c0ea97380405fd0719c91254f30dc9848041881b7e6e867a228071919d89841c7e06ee97e99b81ba40fc070c9bc07b5fe01e67066f81909d8df4a81dc019b6003d57ddaac7f81841b7d673070e5bc5b9c1c65679268381c7d06ee41de127a78bf8999b945a997f907990292a5b2c6c10feca88041aef066cffb25864100b9103049a44d8ec97a046e40075c1b06dddb841c3f673221070f59bc8e89881c7706ecc1dbb6830ab77d777066dc19b5066c419b306bbc1b3f2672790678c19e526f1b806df5cca442c15f23ae100601b6506e9c1bf7141a3f62b07084186d641b756bf070f59c49806fc1c7566b070c41df9076e441e1374066d419b343b0f31b65f10c1b392a1481b3d37306f4ad4ff975b63b049908c005212f22702f4001d2906fd803fad94106a8d506dc599c1c2d6e566d23c0dc8538048f01df400b8643055078e1fa46f9b841c2306ffc02a1910163e00a8744041d622d0cc406cc49a979e169cca812356b27e800dca740470028c1bee399988d41b6a660070982881ba6071e018600ca73280769f98ec1))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x16aa06ed8eb64a05d07a2a900ca972041d55881ba0062e806352d1075801ec1bb7721071fdacc9841c7d6af27a072ddab5b941bf3141bbd06b135071ac3688e029cabcae41af7067be5872c2c17a83b50093c1d7207906ed430fb5756ff13306eec1d3e071f5ac48fc1c7b6ad278072d423b406cbd584adcab44d02ac1b33060a41c3f0a8725001a2a7b42ac067c0ad801cd074f01c7b077dd8bc206ddc18575b3001da518c074ec1c7a077d818a85602bd081b323a806f06de8014b074e94fc1ba5077d41da40629caf01d41c796ad27d072c424e81f406de419fd3af3b01f8001d01c786ac27c10a074e54f81ba477c00a9615041cbf06ebdbe49e81caf077cc025d0dc11e606dd82a14e09f96e87bceb4c65eb85d81b26003981c41bad6f7071ec1c756a9279071cda941cad06f9c1df11671322a00b20638c19fd06df4306ca47c8eb07cc4ac7d18a4ef01be51e506dd42268062f4de8cbccb8006dc0aa42cccb400e406f071cda9c9dc4c018e106dedddc1bbd070bc9d87d41bab6a106f9c7dc18251fa6fd070fc1c3b67b7c21fd06dbcaa08888ec00e306e06ea9a801c666fe071e01bb8075ec18261e5070a81992ac69b71ff9ac10abb74e63b040625076801ac1c6f6a32721f1609cc1ba767d0718c1e2b44a12d773241baf082ec7cc182106d587d9bbdbe47b81c37065018901dea 0x1061c0fb0066f16d0dca84804bc612a58e812bc078061bc06705c2d81cba6ee2be12a385e0fe01b26075e41c2e060801a2c06ee949c1cf2401b667ee06fc9f901c200778c1b285f65667202730756e8072b81e3606cc9793b7ee628157b74dc63a041bfc06fb01bb4076ee1f718e81669ed7fb6b043b5d0a017e323b6bee6c1081c5736d3eb105a98c000619c18652b40ed8428043b6a160184dc63a06a371d281071ec066063e12606b061880283f465e52fc06be41d6c095c400a806f901c20241ce40fc15790bed8cac42c106cdded5fc419fd06eac1cf9072adafd7c4ad8adc1af75b787c963a041d6b26c072a1ae8a94ab41e262b22e45ee0b8141c6c2312230b63e1096915c0bb41bf83b8060f00075a81ba50b406f63d06f9cae45801b3f060d40076e43e450a4072a1af0ab01ce006f81ad83e02e3ad8c82413e532f076e81bb306ebc18af063d4af0ab58ecc9d4a8186b003d96f8684c963a041c6d002801ca46b826607289ad09fca9c1bbc6b2071e01bea076b5cc10581d655e00781818380789435bc08ab0af840b2071b01c6672e72c22b060d81bf256a33b0af060b8007f06fdc1dff0629559c1ba3063bc1bed060d48a9cb41c6f6ab06906dfd3cd59418bd001db363807e06ee9ac01c7672e06fa01dab3945be0761018360ee07289ad8a941add5c183472222972c071b81c6a) (cond (Nat.blt j 25) 0x402ea5541001e2a16a16965efc1c2906fd55a4706fe419352ec064ac1d3f72f079d4cf41df80649cf981c6d5818bb42aeda543904795ce80369d4010f3070bdabc49ce062ec1ebd0708cfc0f8d3b01cb107a80928d84d89af58b4ded5329ce8154ca63a041b3bba6310904a4ee4f0001e241644c58c1bff3ec0719dee558d0062d53a0a00742030448818b607ae01f28079ec1e3c3e2070883b81c38077edca01daf06db01a642bd3e4972ba0b04f94c75d972a058f99880365d5811620d9542804dc8ce1da98c6e82c1732ba0b05398365cca0126b001dfb6a013b284e81bf63e3070f9ec14e87062b0ed81bfa0e607089be01cbe183e81ca407288306fa81da7066d018ec2b523e2607a022c101c7263a17fa98c241435063a53d80077e59f84e41be407990cb01de7063d8fd4813806fd0f841c3c7ae5381418aa3b406fe03901c206f6072f040f8072886d53ac192206491ca8fd0365d0a015a92ba42b229332625019f04dc38803726001070e418e72b02273b9635001822069a01a3606f90006294f892e00062b8fc01b3c06f8806770bd06fe5bbc4c5c9c1c35078f41cf9073841cbf6f56f12e52e42a32bc79507c17f27a3ff06cbc1b2d0609d7627068cc1b6d2ec06f859e5fafb27edac106cc872e82fa6240605b22e0072a01bfe674101bbc3245f687ca63a0613298e812372653f5 (cond (Nat.blt j 26) 0x1001e6f07dd06072c81d7e1ae16e064881807f81f818240636f01b713a071d81ee75f321ca2a36d96814762630c6a41867eda9619041be83e40b2001e6c1ac1ab07b060841c6b5354a216b063fcd0606ed1b4072bc18fb43a5344c2841be7da9eb6b0473ba269001e6a6ef07b89e72152076b6ca1a9169063f41e5ffc4d41c7f079881c7176f072b4196506aa57e46b018633b93bd063e553258e81064f87d89a50c59e0bf14b402150881d8ec95a04294452f53084d973a065cf2c6c1001ca706ead507307af0e3fb7ed968163c2153718e8101b981e611a0160063d01eb955be1b881c04b01c76078e41b01ca4075c11063c93dd200b6315047be576d9281309c03b66160100ed95404193806e901a7c4250ed5428054801a55371ce8100b610304183bfedb109047973db1b05487ed8c4241631cb0b058be5f718e81001e341741018e5145cc4cc18e721ad418c1d2707cac1aed6613a353e06dc51fc2a5cca01ed97319053ed3d8fe86f81c29065bc06b60fc701c38071d0182a06a801a70262005c1f7ad072ec1ea811b9c5bdf941c2f0fb071941e28079a5cd4fbd398e8cda45c819310afdcfeb5a041b68b54e63b040078b5ac85b45b1c7e2070b03e1812c732071c01e7806fe0d815b01dfb064a8fa59062f90b5306380a06ff01936064e16f8bbc8f8192e118e8df0d990c402a55081 0x40081f26001eab1eb074d07a86a85d81cb27a8075b82e81860072a81fdcb09a002a5d481141f635fc27607b07a91cb5e953f3ee5d0e4100dca8004aa0a998f58ecef0eb09f5e86169d0a8127e3e127d001ea61e50b5060ec1e9c9c7b81ca507bf81cf5341ba9064dc7841c2d06c8c1af74f763b06bcc918e976badd681641cb24627280dca548042e1fdc2e43694ca01076994c9842c1005b02c07808064c81afe071e11a47e847f6073901ca8061e81bfc065a81ae0072d81e7906bb1df81d6407cb1e989d86271532760b042a14ca01001e7e073845a41ca514192f061dc1bf91bd0ad060cc1c7d06bbc1afb17d061d41c9bfc7981dbf06eec38c1da10cdf54072ac2cc1af90cba848040075f42ac6ec3064b41af9071cd1901cbf1670728c187506aec1cb1079d01ae7701831071ede849c4b26c302a15020106ec81968001e7a6ff1b9179064b42a4182f06e6fb1e2072f41da907bc81ac8a510845a472f3ed49a8489d1897f8d26f4084371ee01bf86e41a82a06e14f431508201460401c6f225066d4db59fcf9c007984e06800b763705606a6f70a5161071f41d6907db41b2f072e41eee07dec754a973a041e87a5381ccac42c106ec41befdaeb65a04186c0feda48041921a4d973a054ac0079c06c1bd54e41846bc5bc192307f060941c6f13b4a609dcd0e07f0c847f4efcf8d9dc8))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x4c1c4b8d801b205f7620621072d188a5f290a81360001e41feb00963220554d7d5ca4025908811e8063b01eb7077a002d90cc106be5fbd562e062d41dff077dc406466e990c24100b4303055631071b4c723073a4007307f941eb300b6313041b7d1d892ea50c641ba64319058b5bfc1ce5211529430a051643b10b06a4f2c6c1071c8006cb643109043c43298ca016f9072fea572cec1a94cb3b049529431a04007bb87981beb3002590dc107edc1dba076e01fab3fe069c9fe81a3e0da9328041cad068bc1cf5072f5ee41a63070ec1b6d06b9c8daa4ed06c1009753305496a56d0ec1077a81de20da9528054a4c4281529631a058c6d02c1001a230729430096435041a30076c1fc01a640689949c1cb452800891a068841ca3079d01bb9076ad0e57a97ad4b01ce322c725765072bce9819ef072cc1e7037e00ba64204be8007b898222749631a041bb6073ba1e990a810769d79d0d55946fd7d0ed43f6a16013e2111b037ae27c4fa5bb5bc071b0faa5f2d0a8100af455eb5e9076d17a17980481da35e306ec4186fec974390421d042012ba0dc972807ad9042415e6061b4bd81daf5e35e1001f7007e841d660096535041ced07ac81ce30da9658050b19b01f7d06fc802d8c8c106ebc1e642aaecb3209050f8f94aa81d76a74cb3b0401c1ef8006079b802e191c1004079e002dd91c1 (cond (Nat.blt j 29) 0x42ac007d942f41c360a0802831077d01e01d6e42f34e063e81e6c1c1eb4075d1fa81eaa20abc6074e1f80907db81e62077881d6a074c91ae5d6c42c1674064ee5d6ccac1b97520905eace070dc2c8cb87c41cd1885d3fb2c424158193e002e01c31075a432aa07be01ffb0a0b01def07342a063d41e670da9638041eae075b9f901d2607ac01fb719b07ae01c34070e81a76604074b08a0d2d31ee171001ea307bd81eaf7e1069a58074ac1c3900dcba40590018f3078b41ef407fdc2828077ac1bc1e25601c37495074a400b342c0788089087419ea070c81c301397704341772c5e0e001f3a0b207bc81ff50a0981de906d0098643040361910107cb01e210759c2901d41d337bd07aadbf56ac1d614af501c2d070cc03ee994144a8418ee078a1007490372992014beca9eb6b0479059cb1fe85da94a04876987da94a050b03b614201077dc1c7b16eedafb6b061658c281a63cb0b045b1d3698e81001daa074c95a363b25281173064a41ca90028c197e06eb81ff7076e8189b064073801d2606fb1c07fac1920064881818a41e2c74015080816190ac42c1063072995001d316bb72f0ccf4fe4ff1cf508407aa073d1ae9cb8cea1f299281735077ac4c57e8007700ba947041ebc07efc1ff0076cd7077b41cff07fb97e5881cb4426e3267a7068bc1cf16b772b3374d8e5ccc02990c41 0x1081fae2c000b310305fa8aecb310905e065ec2bc99c02bf764dcfea8a07aa7edac1003c86071bc1f2a066bc1ff207ba41da9702dc1c6b0a0d42866078a42b41de338a30192f078e41ea17ff07bac1d3b73f06ef41da3075ac182346459dba9fb6b041c7400d85450492e207107e941df5075f5d075956cc6c49841906fc3fb5d601226073d06a41974d7ec94a0400ed0e807fb41ee40769170b20719828300a1841e240a8076f89147078f81e01d7053f064a81ee666a065899c5df8407bb01d66075901d36073801a6806ee003ae99c106dbce3a7843ba1b05ed19f45e02e418643b0670671672068c8ec42e0007fa81ee10768540af0718c282d0a0f81e210a5076ec600984310434a0075e8283b35400d874504ae81ded5ab0039cac41e3807af81d7e7f4075a81ef7071993981c59accc97888e041fe07ba3b2a50e41101d3b43200395fd0abc1c3e0a0a02839077f02801e3607af01d7c3c2a81fe5075a14dc407bd41c644e4675676064e99a4cc17811918dc36a14a016e507b959e3aea152410b142f06be01d382b57ee001f6a0e2070ec28250a0d81df907d481e2500c8644041e22078c81b018fe079c01fe1075914cc1eba774075c90cddc8507b801d3a074a81cb4068f01bac06d918cae82c1643ba0b04de8197c643ba1b04193557577563016b0ac060dce8d98d9919941a253a4)) (cond (Nat.blt j 31) 0x400ab16d006a190ecc2c100682506cc2c10069029001a3136005fdd0ac42c10068048000a126e005f41bad005f55f0017c7b0005efed90c641005e5ca40178073d40177073d80078074ec0077074f00174fb64309040172723001cc7940072724005bc4940168076a4016d076a8006d076cc0061e9db00061e4e840061e11fc01620ed0059c03ad90c1005944b4007fb81a0006500fb635040063630004e802e50cc101f00b943104054d004ec398013a00b64230400a1898b0060ce406068405c39003402dcc0c101447200283b12b4ca07698183c32207c8189428a5079a028b4068a0a88e106503b01e7e00b743104025d0cc1183a00065dc4901837065e41e33007652004007c8c1de3060e4ad81dbd076841efb3334fe0d3f72a590e41075d01ea006ce0012a060d4bf028263e96e27f907acc1eab17fb2cc241143a881c900a07df04f40127060c8be41fba061e0182a060c01ee232e4f84f9fecb439041cff070c5afaa572d2c1a94b31b041ead07a943954a504281529641a05906cc2c10020a0bc00ff6ad078d0286f001fa80fe07bd41db50680e3064ec1e6507ff81da1570060ac1def071dc28610a1c81e3507fb02e4025d90c100d76440585167bd4019f7071e4b07bf41efb060c41c6bb984319041aba071f9ab47076b1f07c46d3078c1d7006fca9fb6b048c7b7f2a2811b3 (cond (Nat.blt j 32) 0x107ad840c1ee40688801d8c90177c2e54e707aac5f97b588dbdded928000e9564071f1eb80100372a4c10658836a5920107afd58400a0901ee4064e81ea23b700dca96041eeb6c907aa4388d8d0dc888193500da96204f0fe071a81c6607ad8037259813c1de35390dc6428041f7e5f95b55363f29a81d8fec6a072bfae681c64eb3b041db8001e794c192f00da972041ffc1029a60f30f60fed9780403b6610142807ab81c62064900079d4192b3f20a3f01fef07fdc1eb7064b4ea81eb13c3e81e6f00dba930403b6e9010e70a5c81f370a5c0c1f40649c036a59010f0070e81a3407aa836990a01076c7b2bee6c1141e642bc00dcb33041c7d12c067a4196f0d76328041f6ed7eca6a056900070901f6c072b836190a01d8eca6a0418e65a1fecb31904007f88fe81cfe078f018f6070801ef807da1eadeb40063f4f8cf901fe10bb0a5981f290a5901fe907aa41feb13c0c6068c5d258ca811b607cf95a81f6a0e3063d04ac4003c83cc00f113c003c05c800ef1a800ed8fd803b552f00ed14d803b3dcafb9b0403b156600ec13e803afdcfe98a0403addcafb7b0403ab37c00eab727edac100ea373fada8100e9b72ff92c100e93727f92c100e8b72ff8ec1006cdd0ee86c1006d01a71006cd90ecc6c1006ac1aa8006b41aa9006bc1aaa002c01aab006b43bc00ae239002b24c6d02c1 0x1017065c5a0620a19c50cc85390207b9c1c230a10a50f20028a306fa028c4a54a14b8193600307d07ee4286307c8d5065d48c4196f63f06b85fa44f820a1ac1ee5767078fc1caf074dc3c03814ec2dc18fd0a1d01ef506aadff88e83840094065d0196e63e1f53bc5df0a191ccc1f82883bc04c1973065b58f47d0eec1abf5297e759e0a0ac4cc29be07e8428636989140096431041cb407be81cb206098a068e1a9c82fc00dc97604607b8419795bf07dba943090418a2522d96eb3b041df9feb310904c201fe652a4f1975cb3b041a352367f752b5b27f9001ca64f824296307d901fb07fb53207bb00081ebb06ef41e13f548c192b0028225b8076061f03953f018f8014241969281ca97fd0658c28210a0e41ca14fb0818f7064a43914841d41d81eb9004948065881e381ec074981d6a4c1968241ca87fc3c1ef06327bc072a81ab407388b2f20a4f4607fa01fe007d8149019b8231141eb8065c0aa64b31b054a5902815251fe7f2ba9543905fbc04f0071f81fb4069a8018bb43064f419635f407af5ef9fc81ee342c081eb34ef071f4293a52907e9c0072b9ed5f85bf93fdefdf80010c12107aec28e90a1881f3d57514920600a9633041ee807281fd0ba93b068c1968628078c03d1eee992cc2c14aa561001dae62a0a4b000a6981941aad5ad77e003f028e457007ce0283d1c29a5)))) (cond (Nat.blt j 39) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x107cf028ff064c81f2e0ef0ea07cf829230a1d81d68076a01ef6066b81a6c1ad38b06ee8307fd81a6e06af11a41f2646f4e3066a0ccc1ef207090192c062e14e01934081bb8001ff57ea679320321078ecc88cadfbdfc40341e2006e1240a1c81f32125064f069c1f2c0ed076981a6a241bb80a6e8c0ac07fa01efe6ed0a0b050d1b51b1cf81ba80fd33307a815c41afe060b5cac01d0c4c156c4ad00a0aa0d5e81fba07bf1bac282a1cb077f81b0488287007cc048c193a1a507ca83981d64066a81ef207ce828ff07cf819a432f101eee077b01c20064a21729d2815f572f0798cccccd15a95e1ca01ba36ff005241dfc06a1200e4075881ef01a707b98286e07ce028fd1214f7064d040668802ea5d4107bac1de9062c61769d2815f60060fe064c4507bddb9828250829b3077e419c3f43841d3f07bb4691199195cddce03d81dbf079e47a4d817d41ee9062bc0102901fe0141df80660fc0a1a81f2a0fd064d05fc1f240e0074f819a4077d81eec1a307cc828f5064a01ee20a1b0f807d57b021d082014640a3b03cc1ab10a4079dc1feb743cb1b046fc1823002077d418c3e4286707c9c3e8193117c07c842f41d3b066841df307ba46803881d7b068fc1f2f0a3c81925078f51dd8a9a06bc41ee506eb41cb91f106885ad53f13cc01380a78c1fa6601972065e0207f8028d6899801f20 (cond (Nat.blt j 35) 0x113f6303e4065bc193d664063ec19e366907db4192101807bf81ce20a0a819b807ee82966071f0287e16c064c019b262e0759028203419b610297d53f2b65e73d0063d81873139065b8192007db1ba81eb6964cb3b05ec41e6d528985b32b0405429fe07bec1cbf066d58ac1d6107ff4a066cd4b429654af5a407cfc1fa707edc28a507d8c19af07cb47e080d0250bcb6b3062a0c344f84f41f69065c76bfb2281063f0dac04c1ef9072f428250759c19b307cec1f3d067941c75071dc28793c0372a4010a2881f6e0a384032a1801221a8dca6a041e3000fda84042902dc186a0b8078fc2c82a02980381e640798818ec063b98f80341f25066b41faf1f020293b1f14fe07bcc1cb7074e41ff500a76440419aa07ff81f7e071c019a60a1c98d69d72cec10eda758043f69d601061901e390c1e2b6bb4ff07cf725bacec1063c001c1eed072c41ff9074ec286d0c18bb6310668d8c81f3b066c40181eec072c01ff8066981f3007ea0286c00dca9704287507ccc197f479a8dca7a058fd2a403b6a1010789418e175a642a041e3862b00287507cd419ab401e231280f01270a6901c420a19c1ef907b9c19a15b00a1fc287d073f4293107e8c1f2b0a1cc7a81ef3066a47c86951c11bced46981afd077ccce06c17dc2bc1d2d079ad8e41fe50a66bc1a700f127078881c0498287407cd0193e1a9 0x12419f30a6d47185b1bc45cc1fa3074ec1de107dec6c41ce106f941b61076a41db10728c4d02a1c4201060c4193017d971b30b04187f528066b5cb25c681060b9aaa9771ca8100187a668076901f7601fc958d49d04281545c00701d41f7b077f45885901eeb1e1074cc1fa9571067fc1ca3539062ecbcc30a19c6e04075d4292c332064c42a58c2017ea67f6af0a906f8818bc4d9e41877071895500073681ca1077ec6f01ee91bf073f41ab5073b41f71064f418bb07e841b3106db41a657b5075cc187606cf5a99a9405c1c99074c15b81ca007e9819fc381f78071f0036ea4015340a4b8036ea5c100dcba3041df713e076cc1ee51b216513a170075bc5243072b7ae990e416fe67800485ed99e2a16ccac10002a1d0c1ba8743907ae9d0e417b100e52b07db44b41ebd061a4186a061ac1c3507c8d9e6e5f8cac12b00fd56d00a30194b07dac1ded13213307aec6bc1d230a6e4282f062dc18be0a0dc69c1c79067bc59c1d652e5066e55854a418ab0a97308054dcb89eae5d2cc6c12e27bc062acac43e04f59b99f949d90681667061941c30a7cb42a0421625290f81745682ae007060077a04bc29d90a0107ad4bf14f1ed4369c8601070a17a00104f400c28720020a1cc06828a007dc81f3207c8019ba064c85b96079a01ce40a5a01f645f4062f4282e0c1e306ac078b29761d281160)) (cond (Nat.blt j 37) 0x11b73735b30699818c182c0da75280419710ea0708c1aa9063f41d9042010dca728046adcaa506810639018e2521630b041df13000750770b0187cc1db01b207798d078e05f45fc7dc1d6e077d01f260a9a81bac273769063941b780a4ec1de2141de0060a018af1651b10c1a26116b018b3063e01c7e07175a942a041bdba80073075078d85f45f8b7ee0fb07ef01f240638c1c78101d6c1b006899798d077801df22710a4e47d5d9c7c41dae077901fe26b46be3c1c7c638381863001c81d02b41df10a99c1b750ca078d45f018e2da964390418ab076f05841ba81ae179075a81a3606889add6a1ac418f4001c88078cc5e85ec287d081ba77eb1e90f8076ac1fb9069f4006e0710aa0a1e0287c00cb534041eff00b53030428ac078c07c41d6606bc828a60a0b8282c0a0a01d2a069e81a6a5a4076a3b6a5924106ce41b3b0a9652805d841827fe4310904006b07be87c01faa4020a1d81d2e074981cfe07e88196e0a6f0282a07ec81a76076907901b3606df95cdffc006806a0a33c1e2b7c1bef1721731ea075841de707be41db91e61a516e0768c19fb067dc19f95bb5670a6ecd3077b7062901b83c01db5ed96439041c6c6a807ec1ac83071c18b21f2d0a81060d80067077901b66078a01d884201060cc1bf1a5d962a04006207d06407894791916817f067c55841ef306fa41db3 (cond (Nat.blt j 38) 0x1003c53074d46a01d7b0a38cd06633413e07ffc1aa1066b41e25066955f82825069edbf02cd7b89179074cc297c009752504acc187907c836a7acec106cd43063c9be4192b6f800dca66041a7016307fe01ff6167177165171007fee5c8424175a932a042b9c9a9f24ca81003a4b074b41d730a2ec578cb04d81ff7069e419a50b30a6e01ea307d9c02590cc1073d84c56ec2a632c1dfc065f02a82a2d5ac3665ef00a965005c885f81deb6e71e86f05e45745e507feccf41a71063a5bc9bc418ea1f7063ae9f250a810a9002b02ac70e5073cc4b96e01d6f0a2dc8a01de5079a41c7d0aad82879074a4183b53000da96504e8419201e51e95ac17b1f71f80639455a85eb974cb3b042a77063941d0c42010a2e16b87c3b6a15241327002074901d6a0a2c87845dc7b07941bb2079901c780aac428740a5ac3e81dfc063bccac7b800a40a60bf07cd41e67075f46b9c0a8e029fb541df52221e11b50a1076fc1ab5402a750a39428bd0a1941a355bbeda954904824296900b9855065d6cc6c1077e254acc2c10a3ac18eb0ca952806546cc2c1063ac197572a951a05a8c632706ab05bc41b95b5001f01f82dc1d75346e480a0f41a2d5b3078fc6881f2d1ad506981de9060b41826522001ec1f42d81d74306e070a0f01a2c5b20a0e828b40a9b07e41db6078f86941dec07807cb06b0888182e 0x107aac1cbf0a8fc19b20a7c078b6ba5d681dae974a0568028bd54a863a054982932525472072a8183107ac96c001230ea241f250759c8a8f81cf08a431e1a7c964a041b660aa94192107a981cba077f829ad074c02a2306ab17fd2f836200a3e018ed57d072f1f98ed47f81fb207d801fa4063c97e97ec01210630e81c1f23075948a0ef9ce889c29ea1bc06d942aa407a941cb9077f48d9ac0282f068f440f900da754055ec20a0d01aaa7b272b0a3a9ebcdd828f6063ad7f9f907f01cba62407e8800679c3b10d8010988307b808941dfa0a6a57ef69fad2c10a88029fe5f20a394283b07d9c1bb7067941976068cc1eef4a8003883f0207bf888cee41b60075801da60a69d790193722f0f4068c97e529c29fd0f107bb819750a3901e2801d0fb0769428ed078bc1d3f066bd70e50c7f019361b2a8dc96a041a7e0ec0a08806c3e41da30a3ad507acc29a4441e35064a01d3d06e33c1660a09c1aa9066d438c03b6a541077078b068019ac074e9694282c06a89c8c3069f05b02a260a3c0287a0a088282016d74af363fada811305e817072116e17a17e003d98076802e17cc28e848ce41eb00a684e078c8192507e981d3a06b1630a0901aa6066c81f74079e81cae0ab9c28aa0749002ea5c011ac142aab0a3cc2877061064941a770eb0649dbf818dca98c681176a72b31b0769bacec112b))) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x4fd8286706e95cfc28770a8f18d81ae9067d4286d06b8dd911d0f341f3b0a1d42a38069ac6898dcc281fa3070dc2b2a0a3bc31029fa062c5dd050828bb0a18c28616e5070d44e0292b06684d9c19757a6079a5d882ac196806c1e11e22261ae1bc1721b01b2001e83fc4e0fd500a7bc1a2273e0a1d82a3b6350a1981ae8067d0286c06b891cdd8ce06e901fa2070d82b290a3b802594c41eda953905dc402a5d4010a3241f370a1c42a340699c5f98cc8181ab906adc40a49c1b2d06c9c7e41e3907ea41ebb078d41c2d070c41cfd071ec1be90a4cdfc02c02948a018b60659dcaa4c6810b0da9e43b04007407cd0a7380a19818aa07ec01eec73b065846d0de84c41fe20a4c0196206591ca990681781c7f06016a001c85e4283e0ab921532cec16ba7286e3725001c05dc2ab30aaac29240a3f828f872406df0e901ab063776973712d003d01f770076322058901c2a7657bb2c18f762a228073981fae07ef189418fc003c828397a985a963a051982af94e90a4d01f2c064d88a41b6e0a4801fac2dfb81c2a5a5073880129078941d6d3c1f2b23022f069a4f99d8891e72028f1078d470a0f558019a25b60a3ac1ce307afd6dc1f7347b0c1a2b0fe9848047841ef46a50049cd22d1c7941f29075ac8b8f91d8050a0ed6d01e231828ef078cc19a0073841ebd5b507dc548429b207be42a7e (cond (Nat.blt j 41) 0x428fe0a48018828682c1e321340e51660a4f3b69d924106cec1fbd07bbc1e6922b241d31072bcaa41c37070d418240718c8f0c7a40b72c29670b9063a8197b0e5597005a02a81d76149bc6c58ec9c4a949fc18028667e67ad061f0388293626926d2740638018b70a1b98b018e1065a8196b065b0282877a97cb32a06e5f90ac166d07fe088c03f99141005902984adc0a7ed0841a2e76a0a1c828a20a1e01bb006bd02a6706bb81a2066147f76f203062e81ba877d7f67f30650a4b8293a3ba662073f827e24a0060a0296e5bf263073f01fe607190012a07eb599c1c6107f94192e261004a429058866829f97680a2802a6563f3ff068b0287006bc819fe06eb828760a1801f6412c0acc4aa029347e00accc1b3406e9028f80a3d81fb607ba01e6222400cb43704dde5972cec1074a01ca6070b81c2c070e82edfec8cc377b0ae75a962a04293d0af0638019710bb30d002804d01bfe0aa12106281dc41961004f41fc49029f43fa541a270a1ac1aed067e5d8c287106b9dda11e0287b0a9818e81ba90a0ec1d6b4c1fa7070ec2b2e0a3c5107cfc6998ec513300ca76504ec82a029260c1ae008292e06cb81fb007b881d2407289db4007d07cf46918e4ec45c01fb907bd5d901e3f064f5d94193e26b064fc1d83f8007c12107cf02a686e60a4b01fb87636e176462b004e41ed10a7c01a23 0x110e9c1abf4620a2c41ca907fa4aa949cc82810110eb405c1a301bf50ab859d418eb2f10adf01924076f5e8cae121dcd01a2256b7fb0a5ac40a0ac1eef53f2a743f6e1752910b04e900150800106aec28ad07294a9829af075ed0f81fe5001ca6843cb1b041d3d00c8545041a2f00b16a0ada818fd62f27e6330a094034e0e4285a57d82aba0a4f81c7a0bb00a974606a725928174a872a04fd41aad0ada0acd8ac1c79063e99ac18f9066849e8ab82821218bc00c1af6003164079f40105849f800caf80081eb0002ec580a0ad90296b1e20788c2b620a1dc30698c28a706f941b6b07fb41eff079e41dbf2b9675071cc1dfb0aac428ff625063d19941cbd527310a0418ba26d00413e0a5a41df70a5941df1077a4287d063808bc1dfd0a29428fd06da41c73079dcadc0081afe0050a19c0144e403b6e9c10030a6b000829ad005c04dc1d7e0680a1b8d2772b60ad842926246f56ec287e1c30a5881b6207f901ef6079c01d38072d81c3e070903ac1c3c0dc962805e80296d0c2fc19a1005b8b2751d6e418e406626f07a8018e6004c84d02bc5b428ed0a3cca276274186e8287b06ee59896e01afd078e43f4a8cacc2b3e0a484506cfc1baf06cbc2e41fe107bcc1e6d076dc58c1cb300ba433042e8182772a431a048f839d86401310ac16a1c9cc9c431b70a1e01bb663f5b506380ac02b3b)) (cond (Nat.blt j 43) 0x41b250c29310a38cbe40366148106df81f68078981af27b0069f9f881d7c7b37f406bf8183e068f46b029b80669128d5004946a81d019950620abec2ae006bd41c2f06790ac870a1941f2936a2e17f34796fb061f81af70819a3141fef073841fe90669028e92e247047a076dc2821001c84916d69532cec1a5d964a0429ee6b02bf063d000a6cc197f9854319041f7a072f11ac28e42bd0a7981db247507ff0006e1a4066f8b8c2a720ad802af5072f41d75069a0b1650f2c6c1075c829ea0a6c030aed81fb20738001d0c44157d3d9ac297d7eb6675ea069d42829063a1da94d0006b0abd06c56901a331e77600a6883003ec1a9c066e81cbf2bf2a82ea0acf02af31b0181a3276473f0a68419bb0f8a7dc94a069f719281065ac7c01cb906addf9dbbe97650a81d94eb3b0400f67c1942aec072d01d6c068fc026151410a9a01bff075b41cb70818a20639c29a70c1cbd1c1d3d7e30aca81a6d06acdae93dc1ab7069d400f4063072d81bfe075b01cb2075a9ad83761065c81a6c19f8800621780a69419e015c91f841a6b07ffdd814a800f217706ff01ffa0a1818fc2958f00060583c42ae70aab01ae106fec1de37a95e8064a99ec3b694a01063c0bd82ba11819b07390689c18200c1cae072c81d66a5dc74a041a380a6841fc017374f67b2f80a0b81ef200b310105584aa5185b8c196c (cond (Nat.blt j 44) 0x106cdc1af106cd41b610a0ac282907eac1e69062d02b35076fc1ae106181f8418371265fa0a7be97219281060ec29fa0a1c81aa962906f8018a0002a82d02d82b2206cdd706ebc1b6306dec3b2a160100eda8605bfc293d0a4b42afc50206cc41abd067f42ab8329007a42b859130ae941f68074881dba0a1c01c6e7b12029ec1c2bfe333328074a258b2c6c106c855881bf100ed754053b030addc256253f074a819606a47240628819620688c00ab076a56c95e018ae5330079458078c2a4c901afe07d90286c72513c6f17f5076e029f4067a42f13913ad53658e812f94ef07494a4ec067b53c8b4ed0029c4f89941a316ef72313a007882ac4f428cc06df4182407d85e9a1f6592810c5067f0bf590f2c6c106be49b801bf07cf8bf81cfe06be21f719281006f42844e02864060801a2b067e5bf41db41419fa060a02c01cb80a09828b4070f8cc65f710a81ed9fb6b043b65d601006e41e828602fc643cb0b041af1266001e04c86dc6e9e981b74002801d84c41dc6d82aea060f01e230aea42b290ac9c29211e606e0612c1ff14320a1b41fa91b93352381b106a8dab41a7a069a1e941ef30e077aa8fed6a0419fd067c0287e101ffe87cb32a041cb585cb32a0419a1775001f01cdfef593acec1070c217590a81a5d642a05f98197c06c88be819ec87c932a04361c8601001a01d97 0x10020cb0678c00d32419e10035060699c00c6073fc044296237807aa0bec0086943bdb9c0090066e001a30e92c6388ac1f736ff2f80042c1ab90030a7940082b7600406f9c0103b43fb69e010030e95ee0061fe7ba0051fe7200050be1f900427f0040bd3610030bc33500233a005d02e87e07dc38438c7e42ae9302b2d061fc439be9ecc3fad960106ce4bc419a92e87373645e506184283f0acf42a3136506d9c1bbb061b81ab47380a58c2a253f3066ee977192810a2c81ae4074d800ba0b40b30e01f60bb1710b7242b2c06d841e630ab982bed0af9c2be50a8d429b50a6c5bcdce0182942b06ee41ba506da41c25071f4032a148172a0ed8528042a230a1ec1f737818bc5e96b106cec4711e0206cb4cc0ce81a3c002d02bfb2a10dc63280534fd068e801f10a1e0cc190b2c2c106ca617719281002cc2e02dc1b670aaf8293533c0a9d4183b))))))

theorem ok : empty (outer blk 45 700 46 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 45 700 46 CC8.ok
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
