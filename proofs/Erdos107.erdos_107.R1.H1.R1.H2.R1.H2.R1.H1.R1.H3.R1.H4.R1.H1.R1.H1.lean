import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,true)],[(18,true)],[(2748,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10058029884201004f81d884201004f029484201004e825484201004e021484201004d81d484201004d019484201004c829084201004c021084201004b81d084201004b019084201004a82cc84201004a028c842010049824c842010049020c84201004881cc842010048018c84201003f814c8420101000fedb40406ce00edcb50403003b6e901002b80372e80100800edb960401803b6e501002a0032ea5010000002fc100edb84040300372e1c100284032ea181001fc032ea101001f4032ea08100400dcb77040000009f040372dd41001d8032e9d81001d0032e9d01001c8032e9c81001d403261cc1001cc02a61d41001c402a61cc1001bc02a61c41001a0032e998100198032e990101500a98650404c02a618c101300b97650404402a5d841001980321d8c10019002e1d8c10018802e1d8410018002a1d94101e00a87630407002a1d84101a540261d9410184c0261d8c1016008765504050021d94c100d00987470402c0261d14100e008764504000000df04032e8c810040098737040000001f040261cd410040087637040000000f04021d8d4101a00d4325040600290c94101600a4323040500250c8c10120084323040400210c84100e00743230403001d0c84100a0064323040200190c841006005432104010010c85410000002bc1004321304000000cf0400c84081 0x46b83b6ea201008c03f2ea201008b83b2ea201005ec3b726201006983b6e6201008a032ea6201005d43fb71e01006803fb6de01005c43b729e01005f03b6e9e01007f83f2e9e01007f03b2e9e01007e832ea5e010059c3b721e01005c83b6e1e01007d032ea1e01005b83fb6da01005b03b6e9a01007b83f2e9a01007b03b2e9a01005983b6e1a01007a032ea1a01004d43b71da01005803b6dda010078832e9da01004f03fb6d601006f832ea5601004ac3b721601006e832ea1601004d03b6dd601006d832e9d601006d032e99601006c83f2e9201006c032ea5201004a83b6e1201006b032ea1201003e43b71d201004903b6dd2010069832e9d201004803b6d92010068832e992010068032e95201003e83fb6ce01003ac3b728e01003d83b6e8e01005e03f2e8e01005d83b2e8e010038c3b724e01005c832ea4e01002fc3b720e01003a83b6e0e01005b032ea0e01002e43b71ce01003903b6dce010059832e9ce010059032e98e010058832e94e010058032e90e01004f832ea4a01004f032ea0a01002d83b6dca01004e032e9ca01002c83b6d8a01004d032e98a01004c832e94a01004c032e90a01004b832e8ca01004b032ea0601004a832e98601004a032e946010049832e90201005b02a484201005a82a084201005a0260842010059831c842010059029c842010058821c84201) (cond (Nat.blt j 3) 0x403ab33798643290403a936e87643290403a7fe543290403a5d9543290403a3a9543290403a1985432904037fa65432904036233dd98761904036033ba9876190402bddcb951904033c33798765190402b9dcb941904033833398764190402b5dcb541904032f98754190402b1dcb92190402f7a98621904032e32998762190402abdcb5219040325987521904032398742190402ed98642190402ff98732190402e998632190403208763219040339fd43219040337ed43219040335db43219040333fa43219040331ea4321904032fda4321904032dca4321904032bba43219040329f943219040327e943219040325d943219040323b943219040321a9432190402ff98432190402fda7432190402fbf6432190402f9e6432190402f7d6432190402f5a6432190402f3f5432190402f1e5432190402efd5432190402ed95432190402eb65432190402ae2a9d9876090402ac2a7a987609040229dcb95090402a82a39876509040225dcb73090402a427f98762090402bdfe432090402bbfd432090402b9ed432090402b7db432090402b5da432090402b3a6432090402b1e5432090402af65432090401f1dcb91090401b50fedca80401e00fedba80402620fecba80401bc0fedb980401ad0edca980401b80edba9804023a0fcba980402380ecba980401a50fedc880401b00fedb88040 (cond (Nat.blt j 4) 0x1012e50ca442c1011de1e548281011d61e544281012d9ce484281012d18e084281012c90e084281012c10dc84281012ad0c9942c1012a50c9842c1012a90d884281012950c9442c1012990d484281010bffb65da41010b76ea5da410118b72a1da41011836ea1da41010f90e7b661da41010f10dfb261da41010e90d77261da41010e10cf6e61da41010d90c76a61da41010d10bf2a61da41010c90b6ea61da4100ebff72e564100eb772e5964100eaf72e1964100ea772dd964100fc7b65d964100fbf725d964100fb76e5d964100faeea5d964101083b61d964100ffb721d964100ff36e1d964100feb2a1d964100fe2ea1d964100fd8fc7e61d964100fd0fbfa61d964100fc8fb7661d964100fc0faf261d964100fb8fa6e61d964100daf72e5924100fa8f97661d924100fa0f8ea61d924100d9772e5524100efea61d524100ea6a619524100f80eee61d9524100ef8ee6a61d8e4100ef0ede61d94e4100eeb721d8a4100ee0ecf661d8a4100ed8ec6a61d8a4100ebea61d4a4100ec8eb661d94a4100eaea61d0a4100eb8ea661d90a4100caf72e0ca4100e97e61cca4100e8f661cca4100e87261cca4100dfee61cca4100df6a61cca4100e80dee61d8ca4100ee7fb50ca4100edf6e90ca4100ed7b650ca4100ecf6e50ca4100ec4dc661d0ca4100ebf6d90ca4100eb6e990ca41 0x1016ca1dad52c1016ae61ea52c1016ba1daa52c10169e61e992c1016a96961da612c1016a168e1da552c1015f2172e8e81015fe61e98ec1015f661e90ec1016815ee1da60ec1015f95e61da54ec1015f15de1da50ec1015d61e590e81015ce1e550e81015d9da150e81013cf2e364ac1016b5d0f24ac10159a4f2e8a81015920f2e8a8101589cf2e8a810169610ee4ac10168d90ee4ac101685d0ee0ac1015fdd0ed4ac1015f590ed4ac1015ed0edd4a81015e590ea4ac1015dd90ea0ac1014d661e98ac1015ce50e98ac1015c610e98ac1015bdd0e98ac1015b550e98ac1015ad0e9d8a81015a50e9d4a810159d0e994a81014a94961da54ac10148e1d254ac1014861ce54ac1014fe10e54ac1014f5d0e54ac1014ed90e54ac1013f93e61da50ac1013de1ce50ac1013d61e550a8101385da60ca81013c61e58ca81013be1e54ca81013c9da1cca81014ad50dd8ac1014a50cb586c10149d0ca986c1013a93961da546c10138e1d6546c1013861d2546c1012ae192546c1012f61ce546c10129e18e546c1012e61ca546c10128e18a546c1013d50ca546c1012e12ce1da506c1011f618e506c1012be1ca506c1011e618a506c1011de18a4c6c1013a50c9d86c10139d0c9d46c1013950c9946c1013994e884281013910e884281012fd0ca542c1012891f61da442c10119e18e442c1))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x106541080505eced94109042a1cca01732941b04067a46e000006f04afc3fb662012fe5ba4662780fcb98804025d94c12a03724f252c4604b222433a5e40fcb648068ee58a81a3b652a042afb65486411aa1a0bad964a056a7b658864100be56e43fccb7b65086410095433044a46a429950e010a76328056fee9b656c1326541a07b6550641017f772fe62c1017bb2bb6e281017b32bb6de81017ab27b6de81017a2e7b6de810179b23b6de81019a2a32e9e81019999ae632e9e81018dfa5ff5ac1018d725fb5ac1019ab21fb5ac1019a198e61fb5ac1018bf25fadac1016db23b6da81016d31fb6da81016ca9fb6da81018fa1fb65a8101896e5f69ac1018eae1f69ac1018e18ce61f69ac1018dae1f65ac1018d18be61f2dac1018a18ca1f2e9a81018c21f2e5a81018ba1f2a5a81018b189e61ee9ac1018a989661e9dac1018a21dbb56c1015e29bb6d6810168f2e3656c1016872df656c1015ff2db656c1017fa1db656c1017f21db2d6c1017ea1db256c1017ba632e9681017b1db2e9681017d21dae96c1017ca1dae56c1017c21daa56c1017a661e996c1017b179e1da616c1015a72e3652c10159f2db652c10179a1db652c10158f2d7652c1015872df592c1014ff2e7552c1014f72e3552c1014ef2db552c1014e72f61d281016b9972e9281016c661ee92c1016d21dae52c1 0x1ba6d43b05ba57ec49c32d94a01eda621904321cca010fc1b41bc0cb8758052ece86e5b692c163c0cb965806a59486410138d48c00001fc1072075ba9d95b05ac44fc19432dd92015303ae1b21a466c46446aba8d94b05daa10e81012f54fc485f6f53796354210d2447f6eb6552815e0003fdd3ed241b49fd8f5995bac029d910100a874604dd58c53a4cacba41992e55fc1f87f488491f7298856f4bcbfd98a06eb661281325221282a10c201266436510a07f6544241003dd536f62b4e33250620604b35791791c1e02881a87dc1b0e9c1b4029d888100a76240468d7857e41f41e49ac1fc32e1ce01632cbfed8a06cf61ca812fc003c4f6e53696253f1714bda4ad4ed4ffba7d95b04029d49013119c1d82d950e010a75438041d83dcf8d78d6e56a4188029d848100a762004029d8c8123c4701780600cb62080509edd7652c1b6d752a0432dd4a01d75e94b0470138000000fc149adcced7dcf8d2bcbc4be4e311fd5958ad884db58e9d4a810cb7638055f4032e1d01cbfed7a0439c1a32ffa6281a6b752a0429950a01fe954290578f5dba56c13b6b3d762a0404782aa4744b45604ea4ba4a847e5002ea60412a144000013c16aa32e2eedba7659057a503b52b7bad973a04d0a76438044d4bdc5b76d95b05b0fcb7680580b9429a3b752a057c0013141a00d9545068ee54a81) (cond (Nat.blt j 8) 0x5bf14c821d50e0198a653a05281da14c9906c1532761b041d6e35d4e81975a64b041d2e365d6814fd00ed975075d7992c1015e81ad1e15b8e8002ea60c172569e6f13295695a900a743005388baae9f50ec1b75da4b041b5cd97d032dd4e01067753a62b0403790f172807107d0b41e342f22f46d6ed4bd239b95da4b0400a556537756156f5715b35e53c1fc38c3fc1bdd84de43bdbf579c1cdc98e0cb954805199a74180c07a0b10cb874804fa46fd0ac8acff48841d50c201dba654905b9fb690c2414b46ba4f073ab65da4b06e17692c1a954219048b41c032150a01d96ea4b041d323659681015941e41cc2dcdb419d4e4dac38dbe83cdbc432e61601396e0036e54410cb95380432e54a010cb983804fa19f96d97905a05900365954100d9657041981a802e59401983a62b0498a54e98ac16b30cb832806e3650e8100ed945051e846403bf67567d67b3e1985a62b04181e13a014a4cec2cdba8cf57525535a9852190654a906c1952a61b0432e14a01b85d43b04214c82011988c7af6e90424106f326410a044c7b69906411e62990e812fb013f8cc02a1afccc8c52a4ee00da4310541802e1d50112c00da63507b698424100a643004bd40000005f045cee1f596c100a65450418939c79404f432607e6b53280feda9804e9d8f4dfdbbd3bd3fddb801d8c8010763208065698ca81 (cond (Nat.blt j 9) 0x49360778060d06a41b58e87a15987a432e18e0136d2ef3d6c50d96e54b04db7d963a041918ca546c1666dba9519049cc00661765260b44b076c1b962446616533c77e3b84d8c11817d04e0691ac802a5d08133f0b8743804ce1dc0cd9d80182c1a106519f662270dba9509076ea552413ba36487a943a045ba9d54b0400600a864380453602e2ed5421904fbee1b552c1ed9510905837b03b65502411b617e326540a045fd61a0b86d43b04e8540029161664a073c1a95f443613532c76e0cb870804ed432e1ca013267304744f47fc5fe16f5e25e606194cf00254c8010053202040194c801333ed95319076ea54e4100d95350765790ec1060c3657b52c1006531004194c42012365a42aa52a0c7631807b64c42416264ddb2e5681373dba8659072e7f92c10cb8628042a18ca0186b943a04006f00ed95504ef8036615015b13e35ab5ad5bd5ed0bb0654bb4654333e513b7696fb0bf7720cb9828041f42982a45c42b01f01a879078003b659411726038c32e58a0163a98a652a048a41fbb594864173007f566368b8d543a05598a743a0403b551414f7b95d43b05b6a800ba74104f09532080421d4ca01b75d43b0480a6dba6409076e990641327640a0549d9068198a732a043eb29f50ec1768014acde6e9f592c1224dba6109058943d9d4a986c10028fb69952411f442c6e20ac069 0x43f4bb9df99f8613b1687fe22c0feba98053c5ab432dd0e010ee9bb52c11705bd0f00fb1ea0eb0ec0034c8a53987b19b92807dc413b5762a05207b84a217c1a213f7f242a0e51780f72ea6280f81467e677a67a00cb984044d858c60be6696a9385bd00f14404489d3907a85d89f92805e83d4ba19b11f87d72ffb66811384fd7b517f13c7ef6250f50cb98480661298ac17e100eda65044c42e432e602014e756f6636a398a320a040298c9c132b985a63b0421cc8201161327641a043bc58e629d4e8198a642a076e9d5241ed6421904182ab75d64b043d401e563867667846817c0f800ed953042a46e47999cc18715694f34b14a31e77af0609dd8dcd5bd47f0194dec18737a50cb762804e8157fb4781a817f1bd00ba8750403fa554100a87220402a1cc8137a7bc64fdadf610e810b864380403b611415a1b76d43b0441620c73208047ed5e71f618e811fb24c894b801cc841947eb657a52c1d95fe4b0419078bfa5042415f40b8632804f8cf8761b90ec111db005fd429d86e54b05c3b63b4c7d862a05da400e20741a44be77a1e76221661b27f263247407566217336a7ac25fd95321907b54c86412f0104d0d00d5430057bd08c3e17b7d943a04ec80060cd7f41bd8e45fc6fb6ea5964152e0bc4b87741e162c46e16d3647a63e00a96438044fc6adfac32dcca0165199ae08366)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x402a0c441098310804010c40c1541760b07fb50424182a541a06ebb50e81ba5d64b0663ae96817fc0985318040294c441001a4f4f96e5062b55d4182b6e93217b2dfb5ac1fed621906e9f58ac11e8fed65490402e9d94117c338062c1399f81cf94f8193f0064215041e8035908016819257ec170bad653a044ee569cca811647f8060984d04e54dd9068100a7520060a94c6817e3ba5d43b0406c187f23123e0639d7855ad4ad3cd1cc1827062ec18b9409857cdca48d1794dd4dcc187066b6394ff22618becbfcbf513d7a5c8c9f48dc9ec32d8ca017fa3a05ee62e00b7622043b2d8a017ba4edb610e8144058bfed9549049832fb6628162c6aa37a274a7b763a049d7f6550641d95410907b3f662811a80ec87380429cc82015ec00d230061c488d39402e9d8c15b246423236663c26b36462a062e14f1fe17902dd50e01a7b752a056e09b09a818ea3705e86225fe00a7320048d0c95ecc9aaeb610e816f4ed8f94b072fb61e81005060b7fb69da41062a0af2eb6a1e811f9edaf98b053b806a56796756734ab222788d0f6355a152b4f94f12ab4c3a8598588d7e31f798a760a046892b069911ac16e1211690ec7fc0ed4340ef1c18640618ae9f596c100ba743040329d94198a752a047dca6419043d005c8b55e93a87c19c92907ec813f2a45247bc4a61a01a61637f642e17c0fb 0x17aa77c231064e99b8e895b96060e07aa0ca986c1003a82a60ca014b30b9832805d06e780260c901269064cd7855dc18a937d339361735061fdd8c7fc28428d5a4eeee9758ac10e806189fc87a018aa82a751a04506300ed645041d9042011bc0742b6b75d41b0400fd07598cb75a0402a1504109854380400bd066e019210a323f064a5bcd8fd5b4dd5bbd3c5cf5ce41e82c94fc7d41d818293b11bf542761b041d1a1b91ab00a743204183360a1c1bcca95068183a542a041a4f32a410a04c9d84281ba4d61b0418400b507b06485595cc54ddecd8dd3a418f973536d0aa06e06d4c6c941a4066b95597060ac029d4c011b9400214c88137d2000b23c1e018fe56272e5347b06344e6063d9cc8da829c1ac1a901af446848d1b901bc7a8e986d3fb2dda4153f72b5310feca8804182c060a9b9819a900a932104183900a8321040260c9815150c9832804260c82010618dab53ffb5fd92c155ccb586c1572bb5ce810ca31080565d96c182d37100a5321042614ca01002901a818f05347205267a26264b8063a1c90cf01e5d73fb5906411a085a743a045c4197b006431107fb58c641ba7d63b05cdba631904ef16a818606192206b01b63721a07fa060ab6e9886414256b30750087320042c85d818260e98328041833bad643a06eb5d0e8182a741a053b0035d04c1fed6109051aae8f586c1) (cond (Nat.blt j 13) 0x16fc06b007643404ddcc9a9db656c1a76b95b04036dd941fdb7659041e1bc418818c5e61f2e4e810cb963804032e59014b400dc8740432d90e015e0776db6421904bbdc9f658c86411e20cb28ddb86419047b807e03766345fb3f6ea810ca8638043fb21e01a86d54b0723b65a810c864280406e7363543b2a1e010feca7806a32e5a81ecfdb8a047883b218e01dc86419040136832951b05ec4d9d8a5f8d7cdaed5b5eed7fd8958ddfb41e41a306f3db7321906e9cc8641067cc2a1cc2010ca8738043b2dce01328007632204cd8dc5a0fccaed98a04bcc3b29ce013fd6b1db95419076e5442410cb973805190cc05869f2e5a81db964190402590c81839642a0432e50e01426510a076e508641739420a040121065066f118cbe585801cc84c10ddf0cc819ae6a65f45f032753800b9832050061a43aca5e54395231b21365b54fd1640019b9062553067e4a20192e7f87bc7ae263065b0a81a817e0ed1681cc04d48d8186a1f53f283a642a047fc18889020650b1003f019f772207a37695a643a043fa60e011edfd64219047f8db43a5d4e01003ddb4392ef066c0ca55d579cbf86209061a7fb65464106280be93b8900197d0098635040218c8815d0d4bac19ac1cc955c59e578cbe802a5cc81326510a043b660e01bad983a04186117b061e4bcd39cca9d86810019a800873220418fc (cond (Nat.blt j 14) 0x42f8fd81c97e4dc4186f6b36a96b9069dc2b83b2a5e010aedca86590772a552412aa5f2076310804014c40c10a9531804ad0182500fd94507b2ff52c11b286cb43a043b218a0100183a3f06ae061901f02c41f832a18a01c86ed4b06a1ad0ec10c863280401b90fd060d4fac1a656e906695dc4eb1cfd7c419818a1067d81a91f4f831db656c13be3f800db8760491f6069ad3c41a774fd5f776b7237e77757af7ab065dc78148c8c8ea0da6b842a04f1fa3a2392b9032a1b0441d124d4556006d43e418313e706985b9419a176d3a86a90618da94186d061f40260c8c1832941b041ff6e4c864107d06a8c8b432dd0a01b7d984a05eb87d11068c069432dd82011ee3a736400cb76204187c5ee7620076321053cd39c196d7a57a17bd00a632404edcdf76dfe52c11a54f7a6b843a04dd831d50e01b85d94b052829f2e16812fb0eca768041903fb1da01c7ed95a071fb61681fed91090614b646c10018267fc3b266a3af31c996e1a8818383a711ca1c9123a64bab76d94b05ddd3969ee50e813be1713e02f616e0070cac88f4ea031d8ca017744e2019bc182967d07100b9535052f8c897c802550c014e307506edb9410904e94066b060959e5a9c8b4ee47acae81b01b52c4015040c10b4005d5fc4e9dbed6b52f4036e9d817fa63e00da8740599c1821675060ac19b00b7069b801950481 0x162b323067f42a1c82010ea872805ca58c681729510a06a1bb56c1316540a057729310a06e4f546c101ca818e47bc66e7207384782b53036dca8b963a055f55fcd0618c006af9ee99b1cd91d8a56e43a0e6009765504025d44c16680a87438058b5c9418bf6ef46616119cca546c1267327410a04499b8c18670b9643805906542c1001ab622c7b266472e46e0095415055950c4aa9bfc18b96fb46016f43a2a657357562b2a9060e7fb659641b96d54b069ee58e8187b963a043a9cc60100a7324069dbb56c106783fb544241627b72d51b04ad43b2dca011ee001aeb06bb4187c4327a66387227300629818b816421f88ad9188fe109c9d030b2a8b953a0509447a95393771ef001aeb06ba461627e03f60b1db6321904187942f4246f1062ade8d8d418a36e77a10f30a712d0a832080402a1cd015630a70f400b9636040061d50adbb418a777f631061fdb8c18b1061094cc2a4ffc3ace842ad0a03bd58d9c401f812313c061d10a81aa472806791ec0fac036dd5416eb06295ad5be5df41aa50a4062bc036550c142100db54705fb5ef54ecfb439cc4350a9066dc29dde6e57506c10ea3002e550c10e80ecb97804019504013fe1a207a2e1cb5ed4b058812da9db2d6c100dca720440ac442b832190601c86ed5b0400bd00763260419ac06198ff1af81878062890a81f002e551416eb))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x53d459c036e54c17a406e9c6b05eccf402a18901069a441791a64f927f37a33e829541a07fb55064101ae17d93c05886892d0193677a4bf0855001f300cb870055821ee50e8174006cd1ad17c90d13b1ab1e80193a7bc069e11664069b9ac818326e45f4009864704186977b06ce47bc1ba4fec8659049ec3c5ab03988e471a60e212d36f0638bfb2e56415f30ca7318042929f2e1a81841950b0429818b406989cae106815a900193200db9430530e22af06394d98ccc5aff6e55241db9f54b057ac18ab0002e50c8106394036e514100193d6a55e3425771064adeb41a69db95219058d01a3e6a206cdc5a0183a06089ad03b20ca012323650e8106380036e51c10003b26101268fec95490765bd52c15bf061fc067c5ba3fc0ec8728042d59dc1a2f06f0f60c4e8cdc4c86d43b0418b401db55cd6ec187f00be4cd321b552c10b0061f42bd6e43b2e620176a001af726d063a51fdfcda9418f373777d068e4025485416243f347b5b4064919d16c92b03f8fd01a2e672760063e9ca9cf1db92841afa76200db961076e5886410621630790cb9728041800258c801061d832e4ca015b1075db95409047b96d43b0418a90629ccd41d82914ac1dc1e0212a12b07f2360a53290a70a60018e047606bc848829c4901e01e40063a418bf47572d7332a50ca8728043b29ca011340098002618c41 0x41b60066c019b206be9c899814e8806ea01981abc7201ec56a1345290c1a7e114ec1aa41422e65d9901924001af97212c19b163f06506aedbfc1b3f066bc1ba713300a8622040298c80106a86eb650e813ba1e856652506cc4036ea14100dca850419b047c7e8066881d54d0029d94c17e306f98798b806e43b298a013b53b73a2fecb949041933a6cb95a044bc284b844c807e3065f41aef6f76351e106f8857b74fe6370df96e5b652c13c02ed06bb5bd58cc6fc37b54fc52d17f7bd2313687980658dfa41f58dc1845c018f70e906aa5bc4e8002e1c8812b9069a89363001b752eb06ef9bcd8c46f54ad3bc19717b54fa63306bcc3b6a1e0117c4727be065e01ad3fc1b78581aac6f0301bbf1af0ca870804032a1c810a70ca8328044adcbdacea3650e81a8b943a044ac1d44b053b00d8bc18f3063bc197b67d52c11a21a11a40c3e438802e37b7065c5006dc4abc18868468c3e069438658b546c100b845182e46e81f42e019253b107e001b6a2e07b4065b9df83bc1bb36e86261b25204e406599ea93bd8a01ae8172468061301aa26e600863200400000bc11f67ae4f306db0900db96307f6e5964100db965042cc2c81bc18e91ae0eda728043b69ce01a7b543a04be9a901d018fc063e83a55f83aaa1b2d6c1065dc5f41a0c0f900ad9af97f001d8c901069ddaedea4b84de0df81963) (cond (Nat.blt j 18) 0x5296169cca8100dd4182506e952f92e9ffc19f162dfdba769041be07f606a81c801ae00c98438043b260e0100c983204e85106d843fb20e01db742190579e0e9d0a812ec46b00187906cbdff419e92f1101b6f47edb753290402e9d4814007fa5c1bb40679b6e98ca41975a63b0494e806b801b780cb975805a94186107188192bdba4219050ecb00db975041a675b730e43c37c43e4f206cb56ce61690ac100c9852043b26160163b3f6e6810019bc00dba650419bf5001d4c94106d80a88192216253175b643a050c8036e9d415a6068f96b83fb2620175a643a07fb2d9241fdba64905d72d8e81ecfdb7a043b1d4a01001ba07e4066c1ed81ab0061801af62b8068b8182e06df81dc1b34789e018f806fed2fa5d690ec1312f01aeb06be432f542c2f752620be0b00ba7570569003317e1066b4183d06bccad5b06aecae018e30734282af4ab5ab2b70003b2a5015abecfba9a0729bb52c10c97528043fb2160185ca62a0508c1af2014ec19a54ff4b33fe98a632a055c83b260a01001bb032606c99cb99b01c81ae872c0681f84ae06fe52e41bb453b7e6601aa6066f802a5c88137e37f305a4f9819e95f73aa2c021cc9814b10e87328041ae15b35bd729541a04a981c8c3a9ba6d54b041aab72a941a05ca9906812aeb550e81fed941905dd56843ee593546c100e85994e88192900be8c (cond (Nat.blt j 19) 0x106e80d894b41ba6061b81b24062e2629d528193a752a05eb92d432150e014b2985a64b0400770c9853805ab81ab45ae063801c2406de8183a33c06ada14e98ac100ed818e206de01866068c8ce9cf81b74241be6062c01cb12fa5a94c1b3606ae18a053743ed4af0b800a6420041b7d07efeda649041c790716f40724f5073561060f81d02a98b0d36ea75d62b0403b23d8901ab406ac8186206f881bfc062f81b74068b8cd8bd96965d698ac106b00db97104182c0cb7548052fc19317e33b806fec183106bec036e98c14a56e40753419b4066c29d7592c1db7f64b04206a4ed06b0c183606c3210a22e214600806ab4bbd2ec183b0689d2881c81ca432b32e06af4192d4b07bf3b4062dc1b6d32f4fa3e006dcd48529c03aa0684eb0690ed985804183306907fc8eda7a07fb698641edaf64b05df263690e8100ba15dc19267b83ad06a9018b006d98183406880ca1cb01b62dba72190480d1e9ae4321d0e0138bdd3f11c419a847f00e8419237b52e53aa00ba7470419726e0060c019fc638341c7906fb01822069f81bb0061e80190c5413b647852c3fa37706d9edf590e81985a32b0486d2f9c4ab0609dd063841ccae97d40063f8b812b12855bdec01be8060b019f87fe069e819fa061d98a8af4be0bed1e419a285a643a0402e990c1470471cb6fd4b0549d902813af064f026148201 0x10169df527781a37b97d65b041c20070c95b4cd4042306c94192f06f94e9c3070941bff53456c0d9753804ccc187e010846064b56a02e41b2306dcc1be33a5062b419a30744974ff07b36b00eda94053078710d54c55d80063e41d90c201087430804196d7330019285a30b406ef8e801c68061f81b287a866e0aa42c06fb01b6e57e5346f0062b01a7c063d8197e0be0e20ab0bb56543106fe01a2e067490cd3f9300ba613053e53cbfb2d864136473a642a055cd5bcacc19ff4fe75cb64a050d03b1d4e010e200fd818a6070981c606a6064881bb837a973a62b04bb01b6757752d6e906810187f0b153653a56453e06ef41bf10689c18062d3df6dd4864106edb97549043a0600fc81b7200a73210598c1af306d8da8418fd06eccdd55cd4a5b9418eb065cc1c3b064142854e81bed0688f69cc86411909f6e8c86414f1193b41a53982bcce727b69e810674f50e429ca93fd59003ed06cfc18f906ebd9f418020b6682b41f9994198e9cf019f15b9491b8018f806eb8dc01c38061b81af877863e07a06cf894ee06bb81b6c77406ea81c360ee1d3f42cc1bee067c97732a61b0509ff6e986416380aa07b00fad08f5950864108754280403e6070a81b384f60d3a13b4325d4e0162f63b42136300f93d950c24177306bee63695281dbaf65b07b6bd96c10a007163864dea9cf58ac10018ea))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x12448c2f11e04b51e8dd41a644765b81220f25350e66ec1380be46301bb56fd5d5cc41c3b069bd4fc2a01d2e070bc196906ffcf85f94f881d2c063b41c6d0729c2c018e33b252c5600ddcd5916dd30698c1a3f47347953a062c4036e9dc16a606cf94e84c4183253b06ed01c240f7403e42cc043b6eb0a60659c1bfd3bf5bd57372f0729c18bd063a418eb064d41ca5066ad3503894c81a2953f52f1290ef00fed43054ba6fd4b0518dac44a83faea201eb6fd4b0406e65b856e6a8065881bf83ba7be44eecead4e41c340a106b881b687e406ce1ca818e606ad81930072c83f03d56941bfe1819a63ae9b6d2c152c067f54e54b94a43a403f59141274ec7fd6b05d72d0e810fe016cd5a5c941c2f0698d4cc1f01c7b7675385ab1c3b25d601068d81a3246600dc975051ac18a3c75d64b054b0182452d06e983eb6ebd92c10f8016b95914bdc801c2a068f94b81dc193806fb8ec018bc070f01c760dd894cd698021d0d010e5068c518519c187f677675529070dc48028d4a95e81bf3010a81d4193606fb0eb96b1589bf818b6064901c7407d065eae9b592c1ba6da4b053fc1d419f652c253f02803d82f15dfb5bf52c106fbd9f54803f006b6064c81be83aa06ce1ed08071c818a806cc9ec99e02d10d81bf65a853e6fa062d81c36064801c7048bf4b44409452d070d13f4cdd0f55bc1c22 0x1073bc192506ebc182f06e841bef6255bb77773b00ba76104193206c881cac06488197c068901da0072901c7e071f03b17ad0c04c4192a73006f9a4f29ca817f354b1c02990941127577071d01d908201cb6ed4b042dbfb50824162e9750ac157507180047b064ac1afb73337f83a641a04fe1bd329fb5ac114fa92a7b2ff5ac1071a0e80047713c0738c18f906e8c1be30649c1af70668c19f95f900d6545051e1142a3be1d5e02e83a610e01098430805bb950d842c1063b4ff8b752d61b0418aebad754a041be9011c10901c3206188ec002950c814283b406f9d0a41c3dba4d62b04046d06f8dcdcee83a614e010985308054dd842816e406290fd6e8b586c1011a0806300dba730518dbfc3d1bdc1973070a4fac1cb3063a41b737f306ecd7a55fdcec18f7071dc1961067a418ed0f5477070dc1fc2aceb06071a41c63071842bd6c20e9d4a813ae5b50a95ab0f6070b818f053f12653d0f736a6bec8eda5a07fb590a413fea53d62b04fdc1bb901bc8196e07090f981cae063901b6e7ee0f05e457a73609d472070c81e829849c193c06790e9818760ad47946b13147e5390ee379069a16f004616f1065b41c233e57e9072ac1d30070fcf982b040639c53b6071bc18e5062f5600db973043d802ea5c4101bb97815d9cc81c3c069c15802a4e88196a07080f89f98f8c1bfc063b81abc) (cond (Nat.blt j 23) 0x10639818ea061a1ce550a81074a41cef6f20c7643804015085c12e2067c4f3f121eec19ef7bf4af071cf2a7b56c183ca62a07fb548641278ca6d54b072bb65a81964d52b044b405240c87308040321cc81739510a043fb1ce01c76ed5b071fb65a812fc23d009d4f95ebd3bc0060194f1fdba8429054f81ceb06195ce150a81d954219040067a36e9cca4106ecd3901d3b07487729cca416a900dba930403b6a541068901ce07ea06780026150c15787e573a952a0402ea1c0106ed54d0032a1c01341bb2dbaf98b06ebb66281dba8549041aab062cc3fae9e01441cec0094217076e148641068b1db2e16816e15c3b1d8e0100eca740403b21d01086c52ddbb460019f5072c4025484c10679831950e01066cd3171bae1681fd9521907aff662810019ef072ac19afba8d95b042a150e0173a852a04021484c1dba82190443adc6ed95a058f2a0a812004b70679d5b419f97adfed9219046e87ba5d94b041c2b7a1a53d92b04031d8c81c6eda5a043fb18e0100189ce950a810709e61508641ba4d92b041c7b012b0dac337f07080eddbb404ab06d9c1cf16a1065edab81a6b6ed36a00a8632041bfe6eb3b547937decbfd9b04dbc06301a306480df80737066cc1c6942b060bc1c650670073217042876e9cc64116a7833e90f037206417498cb73a04e9004a3066bc1c65427060ac1c61121 (cond (Nat.blt j 24) 0x128ecc1d3e078a01aac075a01b340ca752804029d9441061c01a6a078a01b7206db819a25fa061b01c3e63b7300ef06600a8432041b3946c073c4ff9b7214a40619419bd0bc7327ba0e53f806ea41cfd62a541a06e93646c10bb985410906153646c14be76ed85a041cfe56e56d0108c18b906dbc1b6b0629ee9f652c1070d81c68728729015c41d6f724068c41e62381e2106dbd2d57b01af7066a41a61eca765905ee01df47765b400ca8740418a946253b060cdddb2bb61e81766568062d01b62001af3075ac19a5069bd0cc3fb29a010feca3807729d964177006bd018a406de9ea72b550e81ca6d95b04036551c106cfc18ad7a700a763405ea14e54d9af80060dc1c290758dbe01a25078d82a5d0a01077d01b62068d10dd06fadba841906ea3552c106ce818a837907490206dc00077bc1833070958881a314343a5065c418a70746f4441a71074b4b98bd81a637a00a95438042d41b207a03e50e7632805b9dd8ddb2a168176eb95a05dbb65681071070feb9419058a15068127652a274328410a040068f801950c010699c1d236ea1c1a27075841841881bf30600085432041e84060a01941bfa2bb0796c1d832a10e01a8cb95a0509c2b0fe80076f54cc1a23741bef520074f5e6e67685ac73a962a0419f24615ac069881cfe00dba950402ea54c15b0dba9529056d3f6ea56412ff 0x155130ad9fed181d8defc1c770ca0649402550d8106fa04cc1a326fd07977b0a61324ad06e001c7d2e507895ebc1b3f0065210041aa8076d9f9deec1e66679496943c03bd9f01aac07198d801ba006ec01de2500372a1c1067bdf9044aa06b099dd2cd18019e767a66706decfd8da16a0fe4012e2e6fd94109059e819e567800fe032a14a0107a0e7001dbc077f9ea01aa6071801db007a84e881e6406ec01aa2071d8025504415a05a14a667112906ce4194bb5290bac1f41e41bc0181c742bc077f1e981e3e671076b81b36067a1ecdefdfc827b47b606b06ce818ea5a35a072801e941a7f06dbd1b92884983b298e017b17f006cd019e663706a881c3c072c01c6a555ee9b2e1681629db85419058dc1bba063d83c0e892841e44880071bcadc1db5077dde841a77078e41df9071a41da94ef7a373f0ed952806e1b656c106e7b006506b26e741b6907197b2fe62c16240169cb90aac1bb1066ddf9818f12b0573074adfa005a6071a8036ea0c1077c5dec1e33666077cc1c63069e41c3300dba9104187a06ca9ecc1e3f3bb075981da24e85ff00da94304c843b650e015f92ad2bd00a9432051f49981d2b073e4ca99468100a8322051ad2a8389ce1f801baf0f50748c38d091c9c186b832910b043a8ff472094e7015f41d7b06c8c19b5730068f41e6e681e2d06dec1e6c34329d0e01))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x41db1523071e4fc5fdcbccbe01d732f5021ea58e813eb5da901ca9067d4fa81dad3ed001e7a06b901825079f81dee072f01c7a3a300ba861041ab906a8c1b7306a95ff8ba99b83b2e1e013e8001e77077ac1b7306895fc41c7306addff0193506af41abf06b841822064cd0901daf5316761c3fb2de0137f06a801b7006ba0df0032e54c133d2e666a064d51b81cab0ed9638041bf80ea732804decdca9fb21a810179c1c6d06ac41981abb071d4dbc1baf06adc1ae9064b56d022e216006dad2f4fd019314e34bc3f57f4470578067dcfe10acfe52e81c7d3fd001b6c067f99bc192e06ae81c7433306ad81ae806e9818284a56624bb4b9064c01bf406fc0ef99c4ce01ca807298ce8f8018e83666654704aa001e3b7bb06ad56c81de306dac19fd66e0799dfd0192d06ae41c7306efc1bbd067b402e5914118406c981ba45528d9801c7c4b7b86d94b051d41b67330fdb9519051b018744a6072880076fc1e377b706ad41c6f07aa90c019e907ae80250c54107989fbc547206d9119807e50ea76280418f806fb9fa5eaa9fb65681001dba067901bb4078c9ec81ab0071a81b62067d01eab078f8eb01e6e06ee9fac1e22073b81c74071c81a920604617647e7070064984d41a3467c77d134001e277b1079a41c7f67c077941aaf071a41db907aa8eac1e6d06ee41aab7be7ea3f2075f41bb3 0x10709c1975060ac3941b290738c1b7f065ec329d8e01060e19165072e9398e841f25078994c819f8077d8edc1bfc06ee81a6c065f01869060dd4a58801861061d81a0fc8cbc1a207bc47aba86219051811e8dcd79323ae5a81b95ed4b04063007bfc8981e2e073a018a240182606189ec81ea406cf01b2a1aa065c0196606588032a6041078fc1b2f077c41bff06ff41bf906dd41c37070ac1e6606f8403299141064e0193a065d848d4a81e7e072f1ef4eb36e7e92c17bded9fa4b06597692c112e153ac3fb1d6014ec0c8652805d7218a817b9077c80079edea447b8077c41b350ec875805ed13bae1f692c1003b194a017aeecfdb6a05cf006210799c1cb7072e41cbd074cc1dff07bc07dc1eb306ffc1eaf06e9c1aed068e42bc20739419db88cb41f1eddaa9f068a42942a42d44ec1d7907a13a67d13906f851e81994b0591ee85941c31001eaa060d5ecd9e50063c9a80bed9fc007aa41dfd060b82e1cca01008732405ea8bec1ea1076ec21770dfcc183206e8c4001ca2071e01ae6060b807ff1757f1017e81a32062a81d7a072c802ea1dc172a651a045c802ea600172f7ed0729c1ca5060e418b16703676713ef001ea05f6077d01af8060e01ae61d78c1e7c52706df01a2e060adea41d4193c06aa81b7acb9ed5b0402ea58c13e76734e036400a963204a0759c206088bc18a41abd) (cond (Nat.blt j 28) 0x41d33072841ce70659c1eff061d019b74f4062c59901c31062cdfa43f1987a55042410b854380439f2e3a56c16ea001e6b07cf16c59d9e2ee070fc19ad0618c1bf306a9419b5202a81b61073ec1f280669c19b74fd061cd3fc18711e6073cc256506fc41a755393e14f0438469077ac1e293a2069c4007bd99b1d079a81f3b5b06752ed070f819ac061881bf206a9019a6061c81870071073c81b60073e93f019b64fe1e53b907cf401d9098143900975430419b21429c1ce007d8c329cca0117a4ec46252907cc82a81a715244b806fb55d14ad3b429432190e01ba86419040079901f355aa66f5cb9c1c3806698183c06ce81cf406ec019ac083d8d4cf993e01c703e5066c000798c1f345a966e58b981c3706694183b06ce41cf306ebc19ab06cdc1cf106c843fb25e0106fa81a7c0619d4a803fb2901201c7300b95410418a11018680628818310fd06fb018a40fea638058d1ee418fddb5410904063f06ccc1ced4f1a76c95b054cf257b52c1061a8187f5ee33846a0019a4065d819a600b9544041861071a4fad0cd4cc063a078e01f2957e6632caec1c2c065e8183006f801a72066881b2e073a01f2b078b14e0025908c106e8c197f3b70e9193afee9d9641060f0fa003f6e981703f6a1e011674f60819a0071901c601af42e37306fd93b13cd3c4007afd8d41e3307c915e58f862b6 (cond (Nat.blt j 29) 0x41ae506de41ba107ceca8c1f3f072ac02e1d1415094a86b806d884941e684ac3e106ac01c3053e062c818ec00b7641041c6b0669402e18c810ecb638040241ea65ec07dddac41e4ca41c7a067a0187e07cd01bb8079d01c60061ec1c2e06b801b7427e07ce81ca6538067b819e2072881ca0071f01cb8066da9dae52c1067cc1d695200c480197f0ecb768053001f3106ed41e71070f432e10e011bcdb8f94b041d750d3f4186f061d31d7652c136d36e004993f04c14fc06a0079f81f6f5e46a9071321071c819e0061d81f2c06ec01e6c070e01c2606ae01b6c074c018a327607cc81c7e073d9b501cb0a95b94b052dc18be065c4196f5310758c1d6107c94036ea04172767d0eda76804d071d41c71071cc18a80bb24b062f419e94f62329ba56c112c00ca7600531210ca7608053da9ee10e81a7d843a069d6e52c106adc196f6714ef7eb4f44f54f74f6001e7407d956e99fc19cbdc1c68066d8186c44a4ae065981d38181c6e072994a01cec06ff01aae07bf1bfc2d01c6c00e9545043062d419e14ee069f41878062d09ac1f27071cc1f3012912a079fc3a4196d76b843a041d684e0475001e71061a41bf906aac187906ff41969061d96dc1bb5070cc18b5061ac4b9bbd99867eb76b854a043f40079bc1f605b567a0622f20718c19b10619c1bf706aa4c152a548c187706fec1961 0x15f132d431065cd2fc1e693e10ecba4d51b04f892dd2d2eb658e81628079a4007eb41ebc6226e72b407dc01cbc0af33f072c019fe062d01bb2095c081c64714be06607188fcd2e81ae2079e802d607aec1fac6216e60ae33e072bc19fd062cc1c6306bd41f690638018e3063f43e9d8e011770719819f6063f9abc1cec071a8025504c1060cc18a71276aba7fd95a04007adc1fa85fd6e20aa33a072ac19f9062bc1bad56b0c246c0ec06ed419bd0688c1ce701ae02a41eb607e9d7f1b84ce41caa067e018ae062f02f41bac075995a90946072c1907d990c16d05068881dd0dda9045760ec57d42201adc2a01eb507e997edb80ce01ca9067dc18ad062ec2f01bab075955a50905072bd806dd41f6542b4674e6101a2187b543a050d5a8bfb2d52415730e957a3ff01ad02941eb207e8d7e1af4cd41ca6067d018aa062e02e55982072b1506ea01d62070e81aec07d881ce4072f81e50d0fc41d6a5720e84ee57900c501eb107e897ddaf0290cd01ca5067cc18a9070e41aeb067ec1ba7075841f614313e61c19ab1959418b7420b95d94b042dc19fc072f08ac1c7272e0d2b01b78009632305cc14801c350f053b56656f075c55d400b5066a01d720e30eedb8f54b0509dce15b55d95d00062d018ee067a019bc071b818b9075c1ca8498018e07aac1f7c5f16b607e32e071fc19ed0628c1c33)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x10669d48ad8b546c152203faa19641eafdc8a05ea92cc0720079c96c91c3f55086414fccb9fd5b04beafcb8a04007e99b6fc079b819201215eb06d996b81bf0076a81c2c07ba12841ab407af83aa1ce015eb06fb41da706edc1bb906ff41ca1064c0f07bcc1fbb5ed52a7270cb97480418bf06ae81be04ea007430204193f06acd7b41eeb5f11b052bdb96329052bd0f41e34eafdb8a068f258a81a3cb92a043fa9ce01b92d41b06e4b546c14ef4f0062c87c8900b9513057b7fb2d46415ee0ad5ef5ed739642a0539f25bb52c143e67f063ec031bb41fad5bf07fa08078fc7071cc1bef06f841bbd063c55fe9dae96c106c90192e075e83c57850e53c96ed6f01a26723101fa54bd071c17897dd7f16fd3c5781792e58c86415e400964300579579979d7a17a4006ef41d7706e9c1d6f5e000b9732041c6c078e12cd7a14d0019a9018bd063e41c6906f841d6306bedbf83b5ef8d9819fd00507e996e1ca56d03ac1df8073984062f018f807cc01be026007bdaa5cc86416fc3645bc067edef01e39065ef698c8641075c8196a0020e8061d81ba3066d57c9d8d2d0007db1b881fb307b801eb41418f10e50e66f8061bcf801ab207d981f640e707a80197223c07a903a199818b8075c81e62063dc1cfc071a01ba2066d019b2065f1cecef81b3476276676773c3bd06ba9d8590a546c13e00e3 0x1007653206a5d4ca41061d8ffdba41e69067ef6994ca41077c819ea001dc1f3d07d941eb5720141939065d418e507ebc1c6f076fc187b06f941f251696e7068dc1e6f079841fab3ad00c875404321d4a0106bb4eab6e9d4a413ee3a301cfc1fe907ac5cd01cc1f3707cec1fff07fb41feb065d01c6f070cc19635f106fdc1f2b077b41e7d077945913901bfd62f06506bdc1f2134025d8dc163507706fc81ce2381c3a62f07ab8197506d901b38069e12d85a8025884c1629541a0552354ac073b01ce806fc81a3ea3b542a041920a3b942a041c2007a901e64066801ab21f034600976470402590d4106be0f761429510a06dd354ac12b807ca01d8073524a525063d01ba5437510a054cd4c8007ef5ccc1ea55e50709c1de10718c1eff4b806bac1ef5064dc4e19623622076e41e7172806fac196807f8419c28310873108041f2a07cb81ff207fac1b7c5c1be6072d8032e5541070b41ce106cdc8c41ce7739541a060e550a81201be5063d01bf5079e41e39065d41aa76231e6079ae8f2dca81141af087b964a06a2e592814fc063ac1aaa06df03b2dd201078ec4dd4a94a4007ed1ca81e7c5bc06ff81db8070e81ef64af06b881eec072b81b30a3c862a041fb7064b41e67a3b862a041bbe06ee8193d06ef04b401d90c014fa4f706b841ef906783b642a047068b28f2d8a810d2) (cond (Nat.blt j 33) 0x10a5061841ba31212af065841faf32c07ce4cd40874a52b061ea5928107ec03f800a19def43f01ec18201e2070fc1e6720197006abcac01ff6066881ca306ab4ab419f2060d8ab0abc1b7507dfd5d0b842843c428bb0ac339068bc1e69dc96219041c7c6eb061842b41af62e8feda95904196f0a1edab4032e59810cb9648041a6b06decae0ab99c8a9cae8c9018a0068e57b64d92b054a298f64ac13bf07cad2dc00f57b60ea0a2d01fb80747f91bb0a533207ae01bc021d4dc1085310804021d4d41070d41fec065e01a2507ebc28736a5066a419e5064d4282707ff41c3f32d073841cb106a9c1fe3072cde940321cd010fc873804abcac01f7b063a41d2f53b0c8310804282207c901a6600754300589c1e3d063d10b8031d9501983a42b0660e906c1072f81f7e467a654219041f3d07d0606a2973a10b054068c81fbc0ed873804b87b965a061f65968157e9948641db9fa6b07b67e9ac166c2a5c7eda6a05883fb690241feda1090418b4953da1b0418e302a594ca41a9654190432194e010cb6538041d504201067e323f69a81062cff6904241002d9ddff69952413698f50ac1ecfda9a045b1ce594a81063fbfb508641273965ba4b06d97b52c1c7eb96a0723fada81ebfda9a04007f9019f2db965490769948641839652a04007fd0193e065e81fb2071d0b881f7807ca8321d4e01 (cond (Nat.blt j 34) 0x101106ac019ee073a81ea4074a01fe4dc95219041abf7e9073ac1ea557c06b9cb081f350a28c1daf0739c1e6d6e87e873b33707fbc1ab70688003c1aae067b01d2607f881ce60a2d0287c6b507b982820522523072f01cba066edfa090df8c03b66101079ac1b5f981ab933501fd0d06ab019ea074901fe01ccc41eea4b906ba828b40678c1f68067dccfc1a2dba6d92b041ab7067e81a3407ecc1ac19f0068c81ba90769c1d6f07dae92dd8a81bad854a0419aa07effb63e56c1f9542190400a1e04b5fb8706a9819e40a1d01ebe4fa072d002e1cc81066c828ad6bf073f418a3072f41a22066f01f61067c01ba50095325041b7e07d9037b95e3068981bae067c81b26009543505edc1a2a068b0007cb1aedcb81ca207f8a8edd8a810028721277e80a2a1ae83f028e607f902dc298182b1ed071a8d902821079c81efa066b53065ec19fd073e01ca806ae81ab8072b81ab62f42b8061841fb46f7061a8ae8aec186d3b6e9486412b606e9c1b7f06c842e01fa957e0ab2ebdba921904a1f22bf5360d1fa98f54ac107bec1a7506da4b90ae8b9818c00a1b848df901cf407ec0af69cf54ac11e8065d81ab52b506dec1fa5067e0183c2b22ef241863075a41f374e33eb11188f9d0f11d01b370c183d0668d786e8b546c152106ff819fc07ce800a1ac481f8419f6065d0183a2b02b306de41fa3 0x100b9742041bf46243c8068069a41ce8074c04a01b6e06fd81a3a005c8183306c06bac1a290749c1ee1073c4e16c6c759890282b070ad806fac19f707fbc1c370a3c428b96f2067073e41a790758c1fff0a2dccb73d61b0477bd32b06bb03fa1ce0110b9c03fb2101a3c872a041aa700182e16d0670a2c9606b981a24074881ebc073b0973b952a041d3d07fe6dcf54ac132523813306fb17f1ced94a81cb6ed5b041be273b762a05af02a1cc601fdb731905b073b5bbdfe41aed105cc1d7506cdc1a2d01f381bbe067a81fe2441f6406af819fc073e81eb4073901d3607fc828aa07dd8c07ff81a32068f9e6ba241c2a141cec11bb9fe01aec57efecb659041dbb17112c06cd41be5068ad7d41ba587cb64a0400608c28e17028a96e206aec19f9381f6107dcc907fecb06eec19e707efc1a2f181c27a3b872a041ce8069a01e3c06fe870065100059072e4032dcc813212b6a3c762a043c8c857f97f4019706ad819f4073c81eac072f01da40688428a26ed07689bd0182a12500651020419e206ef429d842011240709819bc068881b3606ca9bc5a941a29004e860a2ed4067a81ab3067c41d2100a6530041f700a2801eea07bc1bb1be99997957ec0101f37481ab1067bc28a5074a41fe5076c41ced07a9c1ce90a2e55f81ae9066f8d07da427e6068c81a20067c5cf41ab907fc41a22))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x106dbdbe003b2dd013e701c07040e7c18095c1b01b81fef2e00758c6999801e3d06b941f23077fc1c270748c3b2d9201dc86219041b6d0ec864804fa8187b002069062a418a8005188ac015932a1ae56c100507d940141f6600507d9c015d3b80056c1b69005681b70007641b7100874eec01dc4c29c01936d884015a6300042c1e320060d8da9521904018286300a076e002cf074c402cc2f100d06da40301da200b077dc02828fc0090a3f4030286600b0a1b4028296a00d07bdc0341ef800d07be40301a6b00b068f402c6941c2c00a1a40087323040206881e210071a106ff80186801d7900517f075e80105f81d7b00317d075f00085f01d7d0028e617b0750a38028b606bd1cac1a32069c41d3006406fd019ff181ff00d7bc1cc1cf0077b01e780704002e54801131074dc1bb906dd58ac1a6112f06ff400a3905e41881cc1af2068c01d2e07ba01a6f0a3e028e06f9541b8e074801aa018300ca83704bbc1fa1073f4182b72157e5b80a106dcc1bfb068fc00a3885dc1838101c428bc06006bc01a2e074b01ee6073d8607da0506fe18a1317131b6290a0c1c9cce01bf0067f01ff4070f01b01d683828b2067ec02a5898107fac1ff9074a41a6c2458c1afd06ba45997b95f58d4588ec96ed5b0534fc076906881a3c06d9800a2fc5d01b828b9741aed068ac1d2907b8c1cf30c1f65 0x69ee5528100bc41d28005928f2e0a8100bb9cf2a0a8100bb1cf2d8a81004f8a8c013d1ac004f28f2d4a81004ea8f214a81004b04e28f1d4a81004d86ec0135a3b852a04013312706ea4012607484012d13106ed80130a3b842a0402ba73b842a04012c23f00add2f402b64e900ad44ed1f400f2b82d91b0400fdb52d91b0400efa82b91b0400ff06cbc0120065bbfb6196410049c196cfed942904012607a8000f707b9400e7065a19b000ea0659d2c800e907bd800e2db862190400ed0658d0f000ec121fe952190400ff0ea4a0003f83a41b78002e83a372148641003982e51cc0064ec7a800f5fd942190400f30eedc942190400e44a90019357b4003ddb9c00b37f3002ccd9400f20ed98480400af0ec87480400ae0698c00a60ca86480400af0eb95480400ad068f400b20fe76380400b043e002bc1afc002b83a9d8e01002b0bb800b943e002e01b3e002dc1afb002a039d8c2010029829d8c201002c819508201002b01d0c4201002e01921001d10bc007406bb0007400ea8740400723a2001b0036e15410029c02dd94c1002957e4007600c974204006800c874204006000a864204007d00a654404006000ba83304006b06abc0078006543204007300dc92304007300ba9230405c02ea08c1001d803654941001d0036548c1001b8036508410170095103040062581a5a07fc41ab8) (cond (Nat.blt j 38) 0x10e30f612c502d555776f607012700a07cf829fe075901f7e06d13016b12a0a5f81baa0a688611d073a01d22081c724bd06c127073a82ac2968071ac4b43d48f08e8180007cf429fd075852fcf9c2abf3e90aa0ad073a4498ee03843d04ac4c42c41ce5842910b041d260f40a00b60019c4d41aa3124079a41e73069071bd2f428c1dc2cc3cc19418a412100fec74040144944d85981f390a7e41d3f4121334781220670c4a03c08dced1c11bc1db215281120003381f370a7dc1d3d4bc4770a4fc3a01b41f42bbb23e56c12340029630a2f43b83c02882901a82f0d1620ff141cbf073841ce31730fe176eafdc7a041d7a3e0070981f343af0a7d02e03ac4882a29bb2d681a6ed95a041cfc0b70028b90660a1cc2f8d0ef07da430708c1bb81710a743080400a2dc1904f03e44a82f0c3bb0a1c4b0ea0a4f41f2f074d429ef07dcd48c3903f429a9bb21681b85c94b042f01e003371b24e100cd85e85bc6ac5d86c558401b646f006d41c39006d3b2be62c1005c06c949001b20678801b1eafd98a0401af066ec01ae0638001ad16a4ff0019eb1fc0059f6e3e56c1005e9ff401a1c76e95b04017fa76e75b04017d4a800581494017313e439005e81829005e41be6005e01ca2005dc584e800176072a001606ec005d04fc1a7a005cd3c4013d172061a80134060c0013b134a8b954a040139 (cond (Nat.blt j 39) 0x4008296a00b11007338f282f02dc29e50a4ad6a01f36550c641076b02f45ac5a57a803fae541064dc4c02945994f41fe35666740ab5c1ebf5720a38448438c0085e80081fbb0041620061bb00612a00706b07e00613a00507e0051b20041b3003127002127010385c03fc6a860a5539077a0297a085e82b41ca50a3f000633c50a453807ed4d06e0a616306ff8307ae41ff7077d42e829bb4f9072ad3d82943d8386eb6192810a68000612c1d03ec1daf0a406607eb41dbd075a429710cb4308042883884f41d2001f241c83e468c5ac3e8b0a9f829ad0a5b44f01daf173074842cc3071941bfa076e419029730f107ad6d8b646c11ae12a01d0a5ac5d02aed0a6ac2b070700f7076ac6943d05f091730a60a3d41c7e0a5cc1de3660102a2b5b10a6d402a10c01079e210e442c11049c0685c028c28f2071ec29701750a7a029681710aba8406d0ef074c82a770a6a83805cc29a80a9181ff407fd8fc16f029fc4c02988441125ba2d91b0400c1dc32e1920107ea01c3c52b07f07e0a6a028ee0fb0bf07501507da41d6f0a8a4612316200ecb85044c01ec1f16b05983ec1f82fc99b6d508641ecbf95b05db2d528101007d902a24143943dc18c1b81804a84d0ae7fd95a044bc1ac1e003fa9d010a68028e67c1b570ea854804394007d802a200c1d42a700a5f828e41296c1ac1b9daa15281 0x100a10216700d081f2000e6c2b800830fe0037038000cf53c0021730027c2917f000c5f000d806d0037924000c1ff20021e1002301ca4011693141f58181fb1076dc2a7107fd458d6945fc4a038d3c57d45885ad4cc40f700a252101f1741914029d9181070d83a06e01faf0e14ef0a9bd7cc58058568c5a54c44983d7217b52c1002153b000940ac0021a80041760031b6))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 0 1 2 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 11 13 14 <;> cases h 0 1 2 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 10 11 12 <;> decide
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
