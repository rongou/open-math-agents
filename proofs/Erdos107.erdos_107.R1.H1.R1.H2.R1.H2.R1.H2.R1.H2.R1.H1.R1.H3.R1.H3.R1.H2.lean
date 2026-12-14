import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,false)],[(564,true)],[(567,false),(1931,false)],[(567,false)],[(1690,true)],[(3038,false)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4007d00edb7704007b00edb7504007900edb6704007700edb630400b100da9600405402e618010130ad00a98600404c2ac02a5d801003ac0361d901003a40361d8810039c0321d901003940321d8810038c02e1d9010038402e1d881002fc02e1d801002f41e00261d901002ec1d80261d88100000017c100ba95704007400a965604007200a965404007000a965204006b0098746040069009874404006a00a964604006800a964404006b009654504006900965410400670086545040065007654104000000cf0403b6cd4101b00a963204006c00e743504006a00d743504006800c743504006600b743504006400a7435040062009743504006000874350407801d50dc100e00654370403001950d4100000007c1009872404000000bf0402a589810150087425040000004f04019509c1001e4039cc8c1001dc021cc8c1001d4021cc84101300a4324040440250c80100f0084320040341b401d0c88100206400a06a0074320040200190c8810060064320040100150c90100000023c10054322040000000f04021d858101900e73130405c031cc4c101500c73110404c02dcc54101100b73130403c02dcc44100d00873150402c021cc44100b008721504024021c844100700742170402c02cc84c10091001cc854100700000af0401cc84c10040063211040000007f0400c840c1 0x4027226db73210904027026b873210904026e07e76321090401e80fda9680401e60dca96804013a0dca7680401380dba7680401680db97680401660cb97680401640ca97680401fc0fe87680401fa0fd87680401f80ed87680401f60dc87680401f40eb87680401f20db87680401f00cb87680401ee1a90d987680401ec1a70c98768040083b801e91a40a987680401a50fa96580401a30ea96580401a10da965804017f0ca96580401bf17a098765804017b0ca9648040105bc00c6b401d505c1002137006dc5c8261d9201005cc3ea58e01005c436a58e01005bc32a58e01006bc5a8261d8e01005ac2a594e01005a42a594a010059c2a590a01003ac26190a010058c2a58ca010039c2618ca01005f83710ca01005f03690ca01005e83290ca01005e02e50ca01005d82a50ca01005d02e10ca01005c82610ca01005c03590ca01005b83190ca01005b02d90ca01005a82990ca01005a03150ca01005982950ca01005902550ca010048c2a594601001d42a190601003fc2a58c601003f42a588601003ec2a594201003d8261cc201003dc2a588201004d0310c8201004c8290c8201004c0150c8201003b0261c4201002c403fb6d41002bc03b72d01002b403b72c41002ac03b6e5c1002a403b6e541001b8032ea4410029403b6e1c10028c03b6e1410028403b6e0c10019802ea60c1) (cond (Nat.blt j 3) 0x100ddbb21c864100dd3721c864100dcbae1c864100dc36e1c8641005d39d948641005cb1d94864100c8bf9d0864100c83add0864100bfb2dd0864100bf3a1d08641005c39d90864100b9c599d950864100d93fa0c864100d8b720c864100d83ae0c864100cf8ce7f9cc864100cf0cdfb5cc864100ce8cd7f1cc864100ce0ccfb1cc864100cd8cc771cc864100cd0cbfedcc864100cc8cb7adcc864100cc0caf6dcc864100cb8ca72dcc864100cb0c9ee9cc864100ca8c96e5cc864100ca0c8fe1cc864100c98c87a1cc864100c90bff61cc864100c88bf721cc864100c80beee1cc864100bfb718c864100bf3ad8c864100beb2d8c864100be3218c864100bdae18c864100bd0493dd8c864100bc848b9d8c864100bc04835d8c864100bb83fadd8c864100bb03b1d94c8641008abfb6e0241002efb7260241002ec89bb6e60241002e87af2ea602410088bfb6dc24100883b6e1c241008fc2fb9d950241008f42f1d950c241008ec2e9d950824100acff9cc824100ac7f1cc8241003931d8c8241002c9d94c8241007c3fb6c4241007bbb6e04241002886ceea604241007abb6dc4241008a42a1d9504241009fbadcc4241008ce1d0c424100289d9484241008cb9d084241009fb2cc84241009f2e0c84241009e89d7dcc84241009e09cf9cc84241009d89c75cc84241009d09bf1cc84241 0x52b52a1ccae06c1012ad8cae06c1012a60cadc6c10129d8cadc6c10108592a58681010d5d0a606c1012851f1cca606c1011fd8ca606c100fd98e61c68100fd14e61c68100fc90e61c68100fc18a61c68100fb94a61c68100fb10a61c68100fa91c4ca61c681011bd8ca1c6c1011b51a1cca086c1011acc86dc2c101191ccac42c101189cca602c100ef98e61c28100ef10e61c28100ee98a61c28100ee0ca61c28100ed8c661c28100ed08661c28100ee99521c2c1010c9cca1c2c1010d4c861c2c1010b9cca042c100ec88c5951c82c100ec08bd951c42c1008f58c9c42c100eb151884281007f3fb726241007f0d9ffb6e6241007ebfb2e6241007e3f72e6241007dbb72e6241007d7fb6a6241007cff72a6241007c7b72a62410023650020ed0021b2007b0bf4cdbb6ea6241007a8bef72ea624100ccbfb6e1e4100dc47c3f9d9524100cbbfb6d8e4100cb3fb6d0e4100cabb6e50e4100ca3b6e10e4100d9c79bdd950e4100d947939d950e4100d8c78b1d950e4100d84782dd950e4100cff71950a4100cf46f39d950a4100bebfb6e0641006b4be3b6e60641006b372a6064100bd3fb6dc64100bcbb6e1c64100698adeea61064100cffb61d064100cf76e1d064100babfb6cc64100ca46a1d950c64100b9bfb6c864100b93b6e08641005e0aa6ea60864100debb71c864100de3b61c8641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x40521db8e74b0404ffdb6e74b0403b3a98d74b04053cc65d74b0401e4c5dba4a04053865db94a04053665db74a0405343b3765c84b0404b8ba9c74b040530a65c74b04052e65cb74a0401b352c65ca74a0404b0a95b84b040528a65b84b040526965b84b0405243a3765b84b0403774a8a98b74b040520a65b74b0404fe965b74b0404fc65b974a0404a0a9b874a0404f865a974a0404f665a874a0404ec4f4659874a0404b1edbf73b0404afdb4e83b0404fcc74e83b0404fab74e83b0404a9db9e73b0404a7db8e73b0404a5db6e73b0404a3db5e73b0404f0c74e73b0404eeb74e73b04033d765cb3b0404bc654c83b0404ba654c73b0404b8654b83b04032b43ca98b73b04043aa94b73b0404b2654b73b040436a9b873a0401364ae654a73b0404a764a963a0404a554a963a0404a8654983b04047e649873a04047c549873a040423549863a0404a0654873b0404f873e842a04047c654cb2b0402efa98c72b040478654b82b0403fca9b832a0404aea5b432a0404ac65b432a0404aa65a432a04046e654982b040464649872a040462549872a040460639872a0404a0659432a040464654872b0404e132ec71a0404bf4ba732dc1b0404bd4b8732db1b0404bb832cb1b0404b9632cb1b0404b74b2732c81b0404b5832c71b040434654b81b0403b8a93b81b0404a9972b81b040 0x122153fa5b874a0564293372a6389d82a508201253f478c2990c201526430a0729b5d2c10ca5208043f299601a5b942a072bf6e6812f70190a1c2c1377a5b864a042e4046543b2a81761460015084201005421205188a9432948601172a5b832a0405fc0feca58043fb29201ca5d74b072935cec152863b1b41b0cad865a042a550a0136b0a42108051890e13af61b9cec101283727fa2c1012836e7fa2c1011ff6a7fa2c1011f72a7fa2c101797b6ff22c1011d3b67f22c1011db6e7f22c1011c3b67ee2c1011cfaa7ee2c1011c6a7fb6281011bea7fb2281011b6a7f72281011aea7fae281011a6a7f6e281011996c76e7b22c1011976a7b22c101183727ae2c1011876a7ae2c1010ff2a7ae2c1010f6a7b72281010eea7b2e281010e72a7722c1010df2a76e2c1010d6a772e281015f7b6ff1ec1015efb6fe1ec1015e76e3b1ec1015df6e7a1ec1014f2ea7a1ec1014eaea721ec1015c7b6fddac1017b7b7e1da81017afb3e1da81017a7afe1da810179f2fe1da810159f6e79dac1015976e39dac10158f6fb1da81016ff73a1da81016f54ff6fa1da81016ef2fa1da81016e76ba1da81016deeba1da81016d767a1da81016cee7a1da81016c72f61da81016bf2b61da81016b6eb21da81016aee721da8100faddbf29681014a76fa19681013baa6e1d681014976e7a12c10148f6e79d2c1) (cond (Nat.blt j 7) 0x52f8fb0cecc94290c42013602432e94a01454aa4c681ba6e74b057ac9d717659281d96e73b056c54a83a431484201324c5d942a040a5b964a0696e4c68126e0ca5108054590c2810168e92e1ce81071ba4e73b052b8ef0bfc3fae8a010feba58042c0bed696e5b9cec12ee0cb9658041fa96e4ca8100ca5240429432884201526310a068ae4c681328014a83a51814edacc7c401109c03b61d410fed768058d8036a00fdba4053cc3f6e9a0107506c483fb71a016a21a01a25a6414845b00361cd8100fdb840403299581b84d83b04036e1cc11b51b10feb768041d432994a010ca65380508d1a43294ca01a5b873a05add0b53d44d0fbc3f6d96012212615bd1e32ffcafdb4a052955c8ac292e5ce810f90700fdb968054b06a80338673703fb72a015be4293af37f1ba63963753e52a4610ec0630a953280418599002a550010a95408042a5506015a007946b2fa4a122a46f3e3124ed871090432e196012b62accb8d73b05300ca654072975cec10730a53108048081c5aac1d12d52ad4f81d400fca4180558a92e0c681a4b863a07b60c424100d86350403262b2bfb6681cafdb5a072bf9da813bb1b6d95e73b0692d4c681cad954a043290420100bf83f6e92010fca548040329510144329082010e9a4b932a0432e59201cb9d73b0402f61794e9ca9d74b054c02a93f97dc3f6e96011e7 0x1c54d73b041bc4c97c4032951811fa06643d6340691fe3720e40db9658046ec07600098730071361ce8127cc5d874a059d57fd7ad9854f06b72a761ec10ba0b654a973a042e819000a80a90bf0fedc48042a53990f12b89ddcbdbd17ed79d3f86a44802fc036e1dc162e4b9243984d80294c90163d4242b72e92e51e3cadb65a044d82f84dcf3b84a14a90e013962294b863a055e03fae52010a52108043108420167836e0ecc4d952a0400b507e0a04a572643326e5be0f71a05f24f56ed4634bd07f6723ed4c2b910ff1f60f00fddb8f76b042d98c4af4bdcaed9ad8cd7d489cc0c2b848d4810b849590a1c6c100fa1d990c09adba9900ba65705b883fad96010feb95804556352312c473eb64219076ff9da81c5db64a0405e666c07647b6fc4292645b40ed5fc00e763504b3c01230670fca428053d108b6e3f9ec100a942204cfd1d03dc19419c006e42323e5e24e507e0a50704756f65ae0e75f61704ad00ed87305984ef03fb716010b5128cafeb9a0403fa1d4146f3bdb94e73b0469c5743fae92011f2ba5e73b057f432e952012a607f00ec8ec419d1b1bb4fe88d56942f97b4b5b94bc075ca9d73b04599acc36e996015ff4a272e00a54310402950d8162d5e55f7cadb94a045f08e8500ba871041c29ae1d281197c89f09296e94ccdd03c81e8cb94aa1c6812ca01c9f6539cec16e1))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x11633f73f50f50f401af0ac03b0673400d9647043c4036990c1a4b963a04032991016a6011b9addbbcbc5dc02fd9dc3b0cfdad43916912c9085094fae9ae4ca814c329882010ca6218050808590c281c5d962a043a40630468654a1bbd1a84c84882c01d5ccda26d0fe6d489c7a32a312506e7e253e53862c62023f753e8f4a81740723bd6a37ab2e70b912a17c57216412b267d94e83b044226a5b973a041942d1ab41c592e5ce816ae0a400ee4fb52e14e98997a81825186801e1fc4db713658a8106e0680ca5408050a50b4021c40c1962b81b056a003b47a22be1205356215e54ef0ca5428041a5afda9d0842f195a6642981b0650ee06c11540bd642f14990c68100f8d2b94c17f14a9781ba58c58b57b9da0af4d8cca47e4a9c5d9aeda8d50ca952804ff1684e8a50ae06c17b80ca94280432a4ca012f937b3670c652080431948601529310a054a50c6815a4017e43fb71e014f06b74320fa0ea07875c6fb00dc871048d03940321cd814e800c983305da09a03a937a75b35234fd7205f15ef5e52240edcb8d74b052f8adce7bb7b96ad6750c653280459cfb81a95d55cce80df990ae06c10ca64280456b85fc5bf5bd2a21ea1e80feb968043fae9a01c5db94a049d460e7337010948a84c4f66064a973a0596a5ce81666074137a6b974a041ac786e53a0ec1c6db94a0403ff2e82ee 0x12a436a46c37c7e76ee6ba6b45f14e22661b20fdca48043f729601dc8e73b0478ca155d08a8eddcbe972e12813003f72d01347bee971d2c1007f089cfb69324ca810fd9548077279cec100fdc940404bb47c4763bc0cb83280402a48481edcb8790436e886010fdcba806eb20ca810059dcec3843f03fb7260117d4b50a306c0fa1685a552b4fb56d7b93367ee6f27b57b36bc6ba6a66a41f35bd2681bf26017e4e10e16ee00feb85072575cec10fb5694b73602a2640372e4c10b500cb9560432d4ca0136145afdaf47da5ae1ce815e34f146073042a5f9244984b161ce80ee9bd82a04acdf81cc41e90a94218051b652e0ca81010b44ac4a90861c2c106096b842a05bf401731741ed0f55371e10bb472065962b71b0401b123a00eda95043fb6560117f0feda58046d8036e94011b36e83726ac085b45b86990f879803733ad95d864a05ba82dc7886e804e63210a377e6a55a81695705a0eb9f76b04242416c46446616a6fe370002b656e18e810760eb954805b8cdb404e12fc7796a05a316412e5337b466c1a522e6a256b72626832617814db05945986fc39d1814a45a0ff849c3cad965a043dda9d8802b02ac2b4fe4013a13ba5b963a056b03d46c11842a8fd54004a94bdec12f4be19a0685ac03b88a9dd559c18226f66e06be0c69daf0d983cc3e03d03c1a9002a548815fc43d1b0) (cond (Nat.blt j 11) 0x11800629cf94186276966c22d5645370ab00cba5205e26f7deb10d0006294f8c1860a4cb82a041f4a99ea97bd0c8a9400628c186477dedc8439040321d00107c7a756e433dc8e76b06eb21968101c8c29818723e836e00b983305dd4b061f4eec183873f7256622b722307500c87300491c1c5f9003b725410b40fdc95804695cb83a06e571cec107c0fdcb98040061d8ed0183173863b1fc07e40e7be0af00db95204066524052e6225fe7fd32300e87460510fdc768056dc7e84b057a4dd8fa372ba1ec1062e5ead74ed37167217b0a65328051c8cc1972dce8107360052672052717c061b0021d4d413a93a733572d6f96f31776305212a51f1062edc87090656e1ce8132b581bc32e552014f8014854885dcd06089de5ca5bd5bbd8b13f47b4884a2a17c36aa4e321a870a05cc01ac1d41b46b81b13d806db9003210d410fdc83804d843fb1da013b20d5e7b721c6414a141d0161e9321ce815aa061e098405ed5e965c870a04bb43f71960100de4f94183b7774b5013d510fdca6804cedfc85948e8bedfedcb819050f055e300873050772fa1ec10cb7308040060d0f8a9721d28173901bc93b018736e74ed57d16212e062b8021d05410087515051c11b8ec8da0db0be82d9c984f08c5398590584ef870fd942805cc5cd4f3bbdc9e76b06972592810139c18202fc3765fd5bd56753152b 0x14720bd6777a67e2062e418bf7f8303ac3dc1902f8194f470060f0d90d88ce819c4e03725960147f72dc241a5dc64a0725b9cec1522843b70b059320ca810fec958065720ca817bc0a95208065931cec12e001ecc3ec199dc1a9018f3062d10c5fb5edde85ded6a4cb43a80372e18107100dcb8104fbc2c19a921ed0e907221fe5fdc2f83a818970b162e139cec1008643704182d33332b5310fdc93807fadc42417b74f500c9631059720ca81142c007aa063a90a1dc8c907981adde168038438018a5462a54c73b051ed1dc2b802a551812732e9dc6e73b05af98c8ac452e972a7b394c632a06e1b9cec10fdc94804ca00063f29318ca81a4c863a059f0006380ff9db95d82dc2d9da0be8187b6f9633156c56b50e11c91b81842949ac9a0b8773adda8156562a1cb84bee93218a81eb8621904062f6f5062f0187d7b66cfe9d91e8019247e47e22b30a90b5dc8eb7b0402e10d4100feb75057f0bd6972dd281eb8421907ae10c641edcb7090697210a810543108060c6dc2c11a05ef652831b044c9223ca5c864a07ae190e41002d910805680818e263c638060ddc80cf41b17e81c9898fc4ecd095f063ddfa41d54acebdac06e41812c4dbc1842cc1e005676e5062b003a1cc81061b0fa5e95ce5ccd5d1584b8cb9428428803b21dc16230fdc738056e9184260842015b51020a20ae270)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x159726f06601fb5c95f9dbe419684a60648c182a72d2ee0604fa4f62f31217230c414eb0195601fb0182716f2630e87e66f80659d2941922060a5cb0bb5f07559c9054f94f52f2120722b95e73b0657218e810dc954804ea0185200182348037219c116a23e0e37e16f30658928018ff0707f05f66c186a292b060db86280436e18e01008632105685ac03ff2bae1a8112b33a01f8818795e17a006694cd018637bc6ee066853a41922060cdbe819a3064f51edfa556f8b8642190653218e81a5d864a045d0e804215e061c981701ef818755bd77c06684cc0183f7b86ea065f539418fe060bdbd819394777e7063e8183344282532e0e811313343a0eb87109055e55d432e18e010cb94280437250a01eb8f76b048e5001fc9ec5b8c1932470063bc181f81798b22e064984e9ff03065e9424cb91f0ef9c8d8c4d1340cb86480418335ad4bd3287f722401fe9ff04a1ebdb84193046e7b8063ad3892f8aec02a551012b733006b00b8635056c1c94dc8da8be1296c873a0540730fec948041825320ca8153301ebc032e61417a86ba064a519c9c5fcc9c1fd418e65dedd6f437299601063f0197028032a55c13234729b9d2c136e341828062292c836e19201dcfeb9a05fabfae1c241feb8719047d4be5ce55fbae3dcec10db83280400609418271270f777e6b0063fd0f5f85eacdc772f9cec1 0x438018643f606199098186842e00dcb8704187f065f018b5a5db84a069761d281069a5d964a04e964cb3b0418f554b068b610edc6c1744902ec2f841c032cc5016402cc40c100261086013a984cb32a057dc049127e421b70b048865b2d0a81062f80060b1cf819ad4eb060dcfe418393ff065b818a7dcb71090511887eb3a327a38d001a330639c182a73c066ad3a418373fd58be418353f7065b018a500b871304cd3b72dc641007310306132dce810f55ef843cb1b07fb2c424100182373506691388182e3f0060c0fd81868064fc18e2652871b042a54860195cb32a04737826fa5d842a0610b2c6c1842b71b07b72c424100b71030407ba5e196cb73a07fb2dc24101fedfddca419784b600dc985041ec186107e0618c18233e906084f8400000fc17fe064dc18703ae0a0c84e73b0721b9cec10dc865805494187b061e6572e1281a5dc84a042886acedc07f50687ef721065c12b8ae0196407e178282a86061b93f018360c183c060e8184adc03258cc1066dc1ccecc1b02ac1b41b9f2623667a65eb06f17100182e205d89a83bdfb41f07062a965f24b80cfdceb86a056bd701fc4182c17407a2680ed1418a85f07af066d0d8c187219cbc2b9badca5fadbf4196c4aa064a5fe98801941960dc6e74b04032990c1064b41860061a0188ae1c94e864b73b04f063b42e8bccd9569cec55) (cond (Nat.blt j 15) 0x1066fc2610820100dba5204f954e818a40638018f6063a5b842a05fb11ccfb4ba403fb1d41063810c969bb210c64127a0018b8061ec18717a7067e14d818a0066e418f2066cdd8cfe569818fe0a80a44301b506000dc8460418e5062851842843ecbcc032d0dc12e9772d28100cb840041a81ff72f9dac1064c4d86132d8e81217a01d01cc30dc8628041fc2cc18bb201b80063d8280186977f067c019b1063a81ad4b8187807c428061e90e981ad14198192e43c4045e8068d1ecd7ea19318ec11230b6d8eb76a040061c0186677c067b54ac1877066b818e7063cc1f46a8032e0dc1438061d01e10901d83c018b00669c18b8062d833ef0b3289b41acae81b01c8006191de819eb529061d50d419ac06395706f601c04e5600196a061b418f0068c81cc186977b067a94a01d03b818b40f1061d90f01874434075338062d8fb419a700a86560418ab7ae0a85328076179cec100dc8560419a7063808066e890e9061b9080c0ec952804037254011fd2fe0cdbc1c84810a87f8b302ac1d21932cec16419215ff5c1a39381a84c43a03ad150f067400061941a2a06185dcc19e2520061b10b81ac03fb2d4106b0e5062ae5b2e0e810668418ba061b10c90a81accbb6139cec1066cf72f9d2c10e1066a431f84240ef0bd0be96cb84a05fd018a33b42b000183f063881a24060eddb419bc4fa066 (cond (Nat.blt j 16) 0x13642250b006d43106ac070af5b2060e5d9d3813d019a6fec7109050ed98e10b1c6c10086427065ae0ca8143b621870b0419730018e5062edfc41a625a0063a81a23064f03b91e81aaa063b12b03b059818ee067f4243943a06294187f0e1064b1f4b44ae0791650e80e20018ba7f0069855fc18e906888193b0ed479063ad2ac18ed0e3112cc2dc590197f07701bec19660f0062e5fbc1a600a806542906aa15f818ea4aa063a018ec061e5ecd0dc4ec84219043851dc1992dc29b2e1086410e14b00b40e2065f038c006a9418764347b00658c3b41979062d9fb01a3d57b063951dc18e74a7063a419fe064dc1803cb84319042dd2b9b0e00b66a40018b47ea068ed5e418e3067f01935065843ac18747ae06a8d0c9e7244797d1d418e54a50639c18ff1a928ca5de0af373f9da813335e6160a5db64a0418ffcb642190590b2c6c100864230590ac42c100b8642042e0032e19414a50018ab7e10659801cc4041061a81a31067c8026109011a95e47a30698c1aa056e062e91e818b8064a82c494685cc7b1c2815ff00c7101041aa2fec310907613b0ec146200fed7507fb70424184ed73a057ec0a5dc82a0418a07b60689d59418e97ec2f1062bd18418b3067a0192100ec87507213acec177eb84c73b069771ce81475dcbfe7b060b2dc68107b069ec182cfeb31090773fade8101ae419fe 0x1060bd4b004e916e3f1da8123f060b40cb8f76b041a6f065d8187943a060b4f23d754d3b7f2e681065fc3b655201061a6576d8e810175fa52820076a5402e550814eeec8f76b044eb6ffb2681065e03f6d5201063b97e52b51aa92d4ca8100182206990196b061b90bc19312322ea0dcb948044d403218d412b84bf6a306101ffc1a614a77f142e726728065a0186b42c064c81a32068932e39dac15313b2e1c824152e065c01aac2818e722d4a61fd0fecb98076bb2e681707b82c71b06936e0a8100fb4182e069fd6f41a3a4a07ea42706584186442507adaec76a0763b1da814bd0feda480436e552012334f30db8658042003062f018b606596e1b1cec1011e5bf693618a81cb8621904072f079063b41823069d16c81920064e01a35065b819a8066c0197a43d54d0e31c64e600cb875041c187b800ec7330418af061b4782976dd2814e53bf0b30f233f7b02f24ff5fd641937061061e190adc6c10018e87fe069bc1a30202f905ad063e52e419690fa1723bd0780b101ca418e77fd069b81a2f1c2f41c81aab5ac065a019740fe3c3e92b8cb818f64a6073437063f12f003729481063dd2dc1931068a09982d09c56dc183e76c4e543f066ad6f47064ce10f1c6c15f8b96c74b04bb0372e56010e995b832a040723064a018e17f7069a16981a2906588196e0f8243d12a0ca018f04a0))))) (cond (Nat.blt j 25) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x117477f2690679c48fb218c64100c8645040190c4410689007b2065c018a606bdd8d41ab2066e418bc47d065fc19a306ad1b0fc0a47e87e67e46a96a51a51e947f4f8779063b818624e1381930061a93e5df723f9da812d5a1b00fcb8504187800eb732041a680ea076061b41bc3ed4b3b21c4241ec862190696e18a81a4b862a0652e18a813bd4ae0fcb94805ca93f89dc36e54a0100196f0c183f17606594187b07967a1a967e17a7bd06bb18a81aa7066b818b1472065d1498a0eb0f331490186bc8eb76a040065b41963061e41aea62806a941dd9e13ac18351741a747267c1787b57b77bb06a9ce066b018af470065d14d01976066b8d70a88c2ee1751ed0f847543895cb63a044245848d5bcc19b51764ec52b06e0818f872f168169013a9db81ce18adc6c1005c50d1da01b3c00eb73304192416a0f8daeb76a05399da85a01a41bc5001966064f0187206b8d884196d52d16e4310689c1a7e0706714e4060b91add945b46819d45c5ec81aa01c19a5062a11a419803b2dd4106606795cb73a041b370648059938dd9c5941b218b2c6c1001962064e0186e06afd7f41a7a0668418a446506c7aa66d67116d4e0060a85a45f32579cec1409d86c018b54a84667607ab7ad7af069ec036995010659d49c196952f0dcb76804032e19c1060f8c20700edc7305c10995dc73a06576dce81 0x41b5be81bb406aa07064941a3637b060ac50638c03f21d415bf57996db73a043b659601021971cec10f00ee0018f506d981b27069809e01a3200986400419a8065881922063f1fa41b2a53c5e5068ee536d8e810de8818c3b650a0142f5750b00ae0b1062e9f0018f1cb8710907f21c42410db8738055ac010203fb218e410b0068a018f90019be7f6066d04d818b4063a81b3b6790679d6b419fd064801956067956941af606bf01a351e500fedc504dd0806294d53b0da54280418ac7fa061e9b9f21b9d2c1da9e74b05d068b4195dd48932539cec1081aec4fe0ed0ab4950055290fecba8042c007ee1419ac12e062b01868063881b33671066fd69419f5063e1d381aee52a535060a1bed44bb0ae0dba54805ee2e971cec10600dcba48041840065c81968067ec6f007e90669c18bd06cb81aef068a19b01ae96019ba00ec873050c94d43f69520135ae92683f694a0157d126062904a01b23769143b436e10a011300dcba58053c58a54bd0a019ff2252e1ce8101d9419a0062d81b27665066cd5e419e9063b110da532804b3819fc067b8186f4460c1aa40a25b00a416e531cec101efe96e18e813ef4eb0db9428054c807bc06af002a55081066b15c9d882a419ea4f495b864a0539c2d94bee5b1cec13be001976062b01afd63b066a41abe067dc495cd6a7721281067c8006e8c1a37) (cond (Nat.blt j 20) 0x12310b7651870b04369486012ff0da51080418241169d28dfb81a7673c06acae9b1d2c10a71b557f171b9dc84a040068c0186823706898193c06eb5bacac419e60679018292b46f5213b07575122001a2f0619c1a25064ec1bac6ea068e02d883e65ee0a07c8e9cf81bf46c1a6e065c429c1b694b82362b04bd52b3bb06ab95d11b1ce16c81a7200fe8730403fa1dc1063f4ac43fffb21c241fec8719051ed5fc19bf06093b23dcec10dc8328040067f81934608cdcdc1ae11c1ba56e3068c57dc182f465441a6f08ed004419fd064cc1ba46e2060b91901a305f65c623273606b810069b829c1b65069f86841b61060d9206fb130618e9b6e128106a95cbc1a69291d95e819ba11b0f1fcb8709072e3dcec17fd2a20019b76e0067e4192f06e81af81a2c5f24c37218e0122d73106aecb069a4c1af068a57a4a96dcb3a07fb71c241066c00321c0c196db32a044e41aab0019f3064a41b7a6b8060910e81f41a245e4fcb8719040321c4c10e6fedc71904f96dc73a0407f97b7500067b4192306dd1ac81b310688018260eda65804622172506abc1bbb0dc8648057906063d41b6c067f16f01be4066bc18e9fedc319055a075e557d57fa6db74a0419ed201a72964dc3b046068d41a394627f33c00679c18fd06db9ab019fa5e000cb8770418f0077068bc1b280b3416bd6b4e9c3b69520142c 0x48c4263763542b2f52b80c6b400689cbb8bc0186c3f20042e3275fdc8709065b2cca811ab06bf40069bc9d81a65065ec1bec72a069e01a76069d0bc18d98983d8036a55c12c6276069a90950918c58b47065a8206adc1ab52721ea064f89e14949e48a9df40069b4a141a690698c197906fa9ca01a760f4069d18d09d50918c0192306e941aac066bd5c09d01c30068b419a97b01f806ebc1ae010182c2b500eb86504197e94cb63a04480ad4a9418267b05bf00700dcb85041a65068fc197506f99c901a720f0069c18c09c50818b003ae1d410659189c1a7363300dca56043c88ec1866061a08f03715020106bfd532dce81003ac1a3a065c01be16ff069b41d018c9bddcc1afd74fed88c206aac18650608c3bc0068e4196f06f81bf81a6c0ea70fe98886ec193907326e772070a18c81aa406ded53528038c5dc4fc5ecb8709048f48f835b6067e0183bcb8e73b045d80069801a36065b01bbd06df81ab76fb069a58bc39d93f75ff1b8064d86e8a47d0e017406de01c09ac1aa1484f3b2e1c64123a23b95b842a07fb2e1e410692642be06ddd2b45f01aa076606af29b7212810fda658057836bfb2681fe842190725ba12c100186f068e49068b4196306ed01b7506ab9bc81a606260be40fb97d86bc192d1b106eb019c989d981bfc06306dc53801a7806af8036e6141062c819a4)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x106fc01bf406cb49072ac19b0061ec193a00fb87507b63edec1068cb2136cec16640fea658069bb61281842db1b0610f6c6c13794ad4fa001c6c0603fb76906bbc1bec06c941b692b20e22a006e84ab89d819a04acc84d73b053e0ddc006eec1c6a78fe5d9c1ab506adc1aed06f901bea06c8c1ca55c18bf5818b92b457143842d30197462a7b706cbc732d2fd26a36f066a0ac0a84dd41831118b1085dcc696c832a059b81b384621bc26f2efa5c832a049c8cbd3e81aed7b34a84794f501b00dc8750419a0065e0d98f001c653f406f941afe3603352f42684f706ba800719109cfcdd841be006ac418b92fc06f901afd071fd99c03ae1cc10ccf8cccbca9b2e12814f406c8c1ae77ad01500edc8304dd81978065c8d8149188c006ec01c3f071e8fb9cf018ae56642d42206ab018b406ee41c7e30a063cdf99fb16996a4962006290183814c8a93258a816613f333900eb86305880196fe8fe76a04006eb01c3b3cfa9ce01bb5071e867e25a2201c76062a95890a4ff9fa16945062817f0a97b7218e4106a9c18af06a94bb4cfc19782a027113333c00dca4204fb85f7723f9ec163d065a8ccc02cba41aba06ec41a2f068941a2b3ee33227532163a2b3001ba7070d8a3e506ed89901c71733062954f5090fe4a8003b7214106a801b38009863204295086015e9068ad7d4bd4a8c03fb7181 0x4406b8c18eaa4cb73a041a7200dcb73040073891c5efc1c3c074859e01869061bc183762962c3c1927062ec606edc0073851c1ef81c3b0748019a77e006add9dc1868061b98a18ac1926862b31b0400b3c86d73b04191b071b00862b70b0618ac42c1069a41a7b4a18b6c6c1067d83b619601068001c29072e02b01afa06f4677b506c941be76e70635fc06eec1901b21070c81c34070e01b71062ac29418b906ed41cf3067899e0182546406df41951c100ec9658040325948146900ec985043b7196017ff2ff06dd48195841aaab84f73b0426a412a001ab000b8433041935127068fcde0b8938a5b6d0a8106dfc0072bd0f9eb01b32070a41c2f06da018aa4ef37ab843109056e403b9a5c632a04bbbee108641069c4bbd9fb1b6dce81069a9b06799d65c001ca90604387a636f00edc96043fc60edc9580725b5cec1c96db3b0403b5cc41070c8006fd01ae70728c1dda4327a006bc01bb26b25e700eb985043ae5960100b963304192200dcb6304a072e81bf9066a58fdfb01b64a5cb64a041ba1290d81ac521fa41b23530642b31b06572192810658b21b6cec1001b9ddc1afd06fd01bfa06ccc1a74069a2e10842413cade57210a81001c7706b06ce0e42677406b901ba66a60edca58041b7900ecb83041cb006fbc197f6357e206ce90b508403721cc106dbd6e01aae06af41af7) (cond (Nat.blt j 24) 0x1dc8710907ee1c42414b3723074a86a5bcc6a01b3000494187e4bd070b01bf6c87db1b050e01af0073a41937001d2f06dcd6065e01b3b069d41c2e50021d0441067b81be7075bc19fc074e81c39feb861904faffb61c641071ec1b687a900cb7600419e10edc7680402e604c1063b018fa07388d06ca41a7173e76a7c5fdf9003b595017eb0ed6538041d1cc6db74a041be364db73a043b590a011c1ca006dbc5ec1975ed9f87b045c29b65ce810ca632805e8190ac3ff4296e206f981a2b54db73a043b550a01001ca4062854f1ad00072f037fa001cfc074dd2ac1c7c7f906ed42cc80801020003fb71014e0001c690ec06d943941bf706587fae18e41feb8439055d539019747253e523c0a10619d2b81bbb001cf50ac4a47f206cf01b62074c01be806fc81c246f0724639141a272aa3fc00ed73205cfadc2810629802dc404106ac80071881cf10a84a07ee06cf81c2072007c63506fd01f41b74071ac2f818f2074b01d3069321ac81aef06bac1ae706afdfc0cbcb11b885a059c1a7f063da576cca8132f13506efc7f81a801908481060f01a8187406ed12880073b91f41c6e06e9c1d29b86f73b05b6374a5060f81bb2000372dc4106243e600073a82f91e5f9c1b3706fe5be43b72920162d06fb01d41d28073869321ca813e63ea075200372ccc1a4cb32a041d2b066c00372c8c1 0x117d501caa16a23c419d0182a2602397fa176170452073e0ab41aeb2c1d623836e5ce01061f696e5d2816e806cc4372d960100db654041c6a075f41c7e632980b0552e5ce810db63280436d50a01b6c873a041aaa06e81d840074e0400b973304196d0db9748041a35001d3900b974304196a06e9c1a33005b81ceb1459c1c7b16100dcb8404032e18c10739c9f01aba074c418bb061a41c730dcba68041b237b4066801870074d0006ee81ec1db70699018c19e53e006e901abc074cdf06dd81ae606b801abe06ed1f95483b72e0e414fd06d064e01966074b8eec18380dc6528053e0037194810fed65804f063d418fd075728062be532dce810dc642805932dce81070c01c2aa6cb74a075bb25281101b73425201866063bbb27e1ec1ca9e87b042a1c9c0066fc1b7a5ae7a55addcfebaa075bae5281eb9f87b04006db8ff8032a5c41060f807b30649c1cfd0609c0371950100dc960041b700648c1aa8073fc1cbe06ebd9a509419b7dc9e87b04fe69b25ca81a6c973a069b25d2810a62108043698ca0106ff55ddec6592e0ec153427f363a4d962a041bff6fb1380699037150a01004b1d152dce8819a7073dcfac18353fb0fc9658058f9ce803f2e5015244f90f43f40f600fecb704e94012865b181c6306db81aa436a073cc19f0060c41c81cae06e85d8c1b02fc467b6f4065d41a3e))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x41bf1cb9421904aac1dea065ec36e4ca0106521080429948201b93c81b058d58d01bb800aa418a41c1e81fc0074ec1dea069906f8183b541ce5075073ac6ac1c971a827d0716b5061aca841caf772076a41a2706eb819bb0697019a34b806eb01df106fa9e801bfc076dc1de006bd95e41e2b06ae01b32077cd4f018818231b71b1073074e4bb960758ad971cec1060f2d8f206c118036d948127307c301d84061a99983a819720db642804a8472a40728650b206c10790036d94a01065f01da206f8cce402e59441070b4c816eceb4da6d0b206c1b64c73b04366d620952b81b041bab4aa6ea00193ba5db42a0418be001d2d076f01a361b0067072f45f4190917a26f0636a7060f49cc707285d901d7b06c901823072dc19f906e815ac1df9edc8319041dfc06aa41bbb4dfd06a06881901d2a2bf06bf41d747f0edfcbaa048c0ca489c3b694a01229071ead9320ec1a5b642a042e98d88b8183a2e4001a300749c6a81841cb71a317d79f07494ae8e00cb971041d5fb85d89a1c6a0060d89b01d2d06bdc03b2e04117200b8736041824063b81d78063f2952dcec1063ac02594c4106ff18c0c57f060d01824077b01bb106be4c9cbbdfe2552dcec12246f777042c067c419f506ae97a9dc7b7204241b62c81b06976d8a81a4db62a058e4bc254b206c17e02b80ed952804ac80073e81a23 0x41def064b41dac6fb0096536041da90ba0b700dcba6041d2f1fb00cb8730538018ae4f02bd2e45f206ed5cbddaded5fc01e250dca538041cf15b806bd0197d54b873a05fadbfc372d520106cd14c6602c1b5c873a05fa436d4c60106ff418aee86f73b0401f90c1b6f0779019220b0074981a6cfedc8790539d2dc0075d01a7d1f70ae4f11f0074907a82ac2b01d7232706d941dbc063c81cbc06aac7901c0784ad82a9bb818a42ba07b06e078a81cfe073a1eac1de20708c1b6b06981ee41d41be5066f1a359d05060e3b73e1ec10618c3fd9371ce81073889c49b81a72068071b32e7e1ec1063ac4001d70069e47cc1a81e260aa0748078029c1b06f4ac8299ba818a02b607391e9c1dbe06ffded53b41cfa068f01be1589670072901e87b07982a01d6e32306d841db8063b81cb8070c41dec077d41b2b00e8435041c01b6607606a0be06c06a9870dcb9680418e80e3072801c684e0072f994ae06c12276a90c187133a224ecbf87b0489002675f3a6dcb4a05c640075a41a721ec063077fc28c1cf91b90a00651b62ab07f6e3061e4abc1cbd7a0076dc1bf87ae4e6073cc1a3506ee8f0dcb648059a01a41b3f072f81bc18301e41be0a007598bec18c1b39076c018e6072c14d4187ab95c84b072e7a1ec16742e82a10aa16976e5281297b41caf061a6992dcec10da6428040066a81db0) (cond (Nat.blt j 28) 0x4193d0749d6b01ebc070f19801aa9431870b052ae5b210a813e31f5074ecf894d59f4cb803fb2141069e3fa10c2416e90b943180418f4001db923c0f3075a595be06606ec81e2706595a077888d48bc3c03c41db736c06ea81e21064dc1d215a63523103913c38c906dc81828066d41d2d0cbfdd948066cc1c3863a0749c18f5b6c842a0418f8073e93069d19e00076dc8e81ae01c3c41d673975e5068e41901bb007894196307789cc48cc8b43b83bc1db536a06ea01dff064d41cff5a45a522757c06dfae9b1cec127642a631a041d250dba4280419aebac964a0402357c1bab07880193e076ec206dac1821066b81d260ec07588918a2d25e0069801ce457e73e626066b08a81b7306d841968063b9da41cf46ee068e1a84006ae88d03ac1d612052515bf06cd9e06ea81dff064f41dba0dfd818210679cc81e9cbb81aa557d068e4bc292e58a81001daf23206ae03a48ac1d3f2250e60e7076b4d881ba0077dc192d46c701ba8077f4193b43b7254e4100dcb9404032e54c100b9650042d7b7258e4100cb963040372e581216b41cba525070bc1c2d070941a6c069c81dea064f97b81960066cadb20ca815f85fa5fc2ed5fb7f94432247e97333b106684ecc1cf50db62180418e6008a02fc1d35156cc1a3306ca952e4ca8106780a062ead720ca810db5218040076848901aaa381b7a 0x1073b09b89a04a44a81df03a506f8c1e3a065c01d3a5bf26256f5be060d1999ccc9a81d2606ecc1ba1067b019aa0758019320db630805349bfcb3f61c1d35a9dcb4a04ca2d0b1c6c16770cca94081a793f572b06ea83840077b89c44a01d7e06e5fc069c17cc1ec1be7078f0197a074801df726a264125126077b0e841bbf078d8196c074d95a12edea1af51001e81be6078ec1979073fc49f2db9cec1103d819fa001deb26e125075ec1ad7e41a7707806f916dd8fc98c1b7a267261122123078e41977077d01ba4060e819e7074fc182d72c073fc19e534c338074ed353d06eb15801ce5077d802e50cc10cc94a8b2d39cec12a00a0001de826b122075e01d41be1078d81974077c41ba1060dc19e40685f6069b96915956d18f09801ba9066809908f83fc4801d3c060a9ca41cfc07798dec1bb9078c01966074c16d41b7706788a25bdae5b212c10dcb928041a72066c802a509010a92108064ae0c68100831030438c1cf46b16fe074c9fe41b41cbc077b48c89dc73affe83109041dc02630600fa075c01b41bb95ac63423806e857b81a6e078b8196c073c81976063f1ddc1d226fc06999abc0076fc9881b01bb8078b4196b1d4c5f0f9075bd6ad8cc8dc1ba053453c065dd7b48ec8d43d83dc1de806de0182e066ec1d3306085c801cf3066e57901cf122f5a406e981dbd37206ec01e27)) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x590096435040241ead00907ae00301e6600f0718c0381c6400d071940301c6600b073940281ee500907b980241f2c00906ce436e98e01008079e80241d35008074d801c1d37006075880141da5004079a000c1d3500976310402a813f076d42c81bfe079cc19b10a562a06d5773cc67927d06f999ac406ba41aef209b1a8c1da30096216041e350064210041a7d00a944f01db20a2259d89e81be3668361309b18c01dae441ab006e9c1a3a079e02b42bc1bfb079c019ae073f01e2b57f5e90619c187206df41a2a068e01833a4b632a044adfdc19b7066ed606bd5cbed8b1c6c1b96c83b0448cfb0fc802a113857b07e159c89d81bbf066d81dae6643640ab06fdc1e6c066a81995c188c1d300789c1ca3071ec1ae8c96f73b053a818655765610fc954804ae819f8a5dc94a041d6f009f41b23104d01daa07a5ff06ad01b7f068c829c1bf3079a019a607895dd09a96fc1be10655e633754a632a04183e072801ae321a630a058f99b59ac0077dc9e81b200a406fc01e650668df5691310769c1dc9858941da3181e2277127326d12e12f077d4ea81be8078fc1975074fd79179499d6f01bbe079072b01aa353200ca9470690b1c6c10620ccecad6eb21928107591cd55bc1d28001df32760a006fb01e61065fc1dfc06eb01862067bc1d6712d0768c1cc8f58841d7fedc7109057dc1aac07d 0x41aae0610629c1b2663a0748f236dda810169403fb7041627002981dc2841db80a006b07f078f001084081063b81f3f069fc29504201063e01f2f06be81afc06bd08079c003b2d8c100eb63205a64039d8c410dba41ba97be23b061c41ba5a5db63a04e9c007f06c32607907a069e7723ddac106e909a5a57b5a966a601c7b001c41c81e6f06e06d07706b3240787298ae06c100a8626042a08420100b8215041af13018e207ccc18ed00eb764044075a599c1c7b00b87150403ae1c41069e81b2a061cc1974064e0985af99a5685690ba56940598064070501e2b00ecb67041e3e1802e59501061b41b6700dcb83072e35dac1078c5c901b25dcb871904186c67a066801c6d071acfe8197e065a01964065995fd7c16fc0078959e919c1b6f06db41b6b5ef01f06306e063881ef9062dc1f28069b81c71071bc1c6b071a41b24074fc1d3d065e01bed10c08306599eddf9c197c72c001bb66a8227001b1d0670654418b507c981a6c071ac18e007bdc1c6d071bc1d3b06c881beb954b82b049065ec1a77071a0196f071981a6506b841ae3a4cb63a06936d8e810d5981b6d064c48d0dc1e9a976dce81060e00061308850f81b6f6a4daeb65a04372952013b2a5cb73a0406018c19773a646c721065e400c7060e800c1da9003079b401c1e760087802594d41006071cc01c1da700c681a3200b) (cond (Nat.blt j 32) 0x14f2778066936ba1d28162b62726a06ded7b98a8cf80503942b160e40e337106bb01e7806f801e62499f10060f01b7a101db9066b18989b0ad69772928106687b73ee2c1774001df90e2442a42d4381334183906ddc1ae900a5430041e7406ef0ea5c863a059dc021d8c4107a9019e2063818869361ce8119cb0ab81be3dcbfe8b07f72e02415be0768bfa1c42414b7176a7a1ec10c00a00b828183006db81e7e062e81be67f527842a971a041bb9073d81d7c971b80b040142d81be80b50a906af41e6906ec4366d12c0dca4280418bf065f019b80029c2a4d8050b20a60b407b07acdab1123a273070a01b6906ef419ab06cd4182b0eda428041c00081e0192a002071cc00a60b033c063f85071d80218c8c100c863404600dc86504706fdc00a20720ac3380700aa064062ac1ba5064941f3c063e81f6b069e461ec63200cb833041a7c1be072e4306d901c2123106eb95c83b05ae41cac072a819b3066d419a90674714a04704a646f001fc2b81bbb33507c07807989a847a47a818f707da01aa83ef064881f3900865350418b26a13f0001f41e4ccc2981ac29df064801f37063d41f661c33ff72e064106ec41d7c072b81aaf062a01cb863d5b92765ba5b66732fe001ec1ac1dc290294cc41e857418a406df818fe07cd418f307d91b841caf0c9901bf3065f01d7962c065b0afc1cad275 (cond (Nat.blt j 33) 0x107000ec84ac4981dc3ac3b95501b2507ae41c212e528291cf418eb00edc810402e95141101d2606a0738a5321ce81171065f8196366f67e664c9eb86a04012644484eb43e43fd00ed0722e006c801eb4632810b048a8506fec40689dd899f5ec419bd068b598403699101077d41df3079982e01b7aa42b81b04bcc1a80303dc3c81b0384ea41b83d43f43ecaf1cd01a3623d6a34b946c1a9073dc452b22672c07ac01e7a073fc1bf20689089c1d77642c81b041b796790dcb63805eb01a264f10030e20e70690ff06a1bd068d45e5edc18af1a7079ddcf952e58e81073ec8c41a2222d0040693a4dc842190400ce881cbc00207ea40103d019800c3cc1d250020f206eac00bc0600f10e40ea0eb37d0708c1899e81af807a901e6e06fb0407aa88c5ba48c8193c460068ab2e98864112627607dc85981ba500a94200400b90ed0e0677281e37141eb3101bfbcad864a04ab3b63ddac1001dfa0eb0b006ff42f82d9a701bff06bc81e686740819ee064d9af559c182e62d1c1e32079f81be615ce4cb81bf03d7b58b9df01ba0191002d590ea0e90bc6c388dd82fc1af1079f41be50799d9cc19b1097b019e132d3243256b24f2067075a00078802d01df8603a43a03982f02b839c2eda375065f803f72c41620066bd9bc1dbc101e2f06bbc1e7b06f8c1e6567100876410492a66bf6246af 0x100308e0b60034900af00324b1230031650718000c1ead00407bd80107372b6d928100416506cfc0182c04dc186800513e06eec014e00412e068cc00c4e41c64003081ca80032f8003137067fc0084d81c64004ec4d8194294f88d1c1b3507ba41c312bc081d3e2bd77a0743790049c1944e84d4190f844bc4b42983fcc181b3407ba01c302bb069b96068b01e29076bc183e5744a7092903064ac1d3500498b141a2b63636e37736f00188efc4e04884cc3e04942901a2a06ec119c02d94d41070cc36e58e01081b3007b901c2c2b7069b1484990182c068c11993d8007f1261200a007ab42950820100a5424041d7a06ccc010c8001061c81d35074c41d2d070881e21077ec19fa0689bfb6042410769994b606c106e98af0b90b940079541e8ba4e081ea706cbc1af7074c81d2c078801dfe068c5db038ca801ba52aa3e000ed448c4b84a41c3b6049c1e8ba0d070c01def0a7760069881b2807af01c2411695ee819e666a077ffb72e024106c07206e201bc32e90a01))))))

theorem ok : empty (outer blk 34 700 35 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 34 700 35 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v567 : CC8.value h 567 = h 2 3 7 := CC8.value_turn h 2 3 7
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v567, v1931]
      cases h 2 3 7 <;> cases h 7 8 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v567]
      cases h 2 3 7 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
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
