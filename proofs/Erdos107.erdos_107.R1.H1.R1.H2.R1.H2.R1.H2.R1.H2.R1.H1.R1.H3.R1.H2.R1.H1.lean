import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,false)],[(564,true)],[(567,false),(1931,false)],[(567,true)],[(2476,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013509643280401330c5432804013109543280400bd0fca9180400f70e409876180400b409865180400e009874180400b50ca92180400bc09872180400ac09862180400af0ca95080400a809865080400b409874080400fb05432080401c0372e901002940372a5010028c0372a401001b8284032ea4c1001b01fc032ea44100b00fba850402403aea14100700dba8504014032ea04101700db9850405418002ea61c10157802ea5dc1003a003ee1d410039803ae1d410039003ae1cc100388036e1d4100380036e1cc1002f8036e1c41002f0032e1d41002e8032e1c41001a02e002e61c81001982d802e61c0101b00ca96404064032a588100400ba967040000005f0402ea594100d00b9860040340365d90100b00c976404006800d876404006600c876404006400b87600400623c0261d90100180d009876204000000bf04032a5481008009875604007600b874504007400b8743040000001f040261d101012008764604054025950c10130096541040440219514100f007654104006500b873504006300b873304010021d8d8100000003c100876340401001950cc100000013c100654270406001d8c8c100e00b43220403002d0c80100a0074324040200150c80100b00b321504024010c844100000023c100432020401000c841410000001fc1003210304000000af04000027c1 0x1009bbf8c84241009b3f4c84241009abb4c84241009a3ecc842410099bacc84241009936cc842410098b2cc8424100980382e8c84241008f8382e4c84241008f038ee0c842410058c3b72ea010058c3fb2e601005843f72e601004fc3b72e601006ec3fb2a601006e43f72a601006dc3b72a601006d43f2a5a01006cc3b2a5a01006c4372a5a01006b03b65da01006a83f25da01006a03725da01006986a432a5da010078c3f61da01007843b61da01006fc3b21da01006f43721da01006ec36a1da01006e432a1da01006dc6903a61da01006d46883661da01006cc6803261da01006c45f82a61da01005cc3f2a5601005c43b2a5601005bc372a5601005b432a596010069c5d0261d960100217c006905c4261d9201005983f2a4a01005903b2a4a0100588372a4a010058032a58a01005e859c261d8a01004f032a54a010058c261d4a01004cc26194a01004d832a50a01004f4261d0a01004b426190a01006a8369cca01006a0329cca0100698325cca010090ba00ba7370401c3b002e5cdc10071402dd8c4100516700513800413900313a00213b005e44a0261cca01005bc36d0ca01005b43690ca01005ac3290ca01005a43210ca010059c2a10ca01005942610ca010058c35d0ca010058431d0ca01004fc29d0ca01004f425d0ca01004ec21d0ca01004e43190ca01004dc2990ca01) (cond (Nat.blt j 3) 0x100bd2ea550e4100aceea150e41006ecdf2e1d50e4100d8b71950e4100d83ad950e4100cfb6d950e4100cf32d950e4100ceae9950e4100ce3a1950e4100cdb61950e4100cd2e1950e4100cc869f5d950e4100cc0696dd950e410068f2dd94a4100ae2ea590a4100584adaea5d0641005ccad2ea60c64100793fadcc6410078bf6dcc64100783b6dcc641006fbf2dcc641004d4aaaea5cc641006f7b61cc641006efb21cc641006e7721cc641006dccbbee1cc641006d4cb3ae1cc641006cccab6e1cc641006c4ca32e1cc641006bc8eeea1cc641009e2ea58c641008deea10c64100c82e1d0c64100b984edd950c64100bf3ae1c8641008beea1c8641008bee9d48641008aeea108641008aee9d0864100bcae1d08641004c2dd90864100bb3fb4c864100babb70c864100ba3facc864100b9bf6cc864100b93b6cc864100b8bf2cc864100b8372cc864100af8597ae0c8641003eff9d94241002ec8c2ea5d024100583fadcc241004fbf6dcc241004f3b6dcc241004ebf2dcc241004efb61cc241004e7b21cc241004dcabbee1cc241004d4ab3ae1cc241004ccaab6e1cc241004c4aa32e1cc241004bc6eeea1cc241006e6ea10c24100a8ae1d0c241009a02f5d950c241006d6e9d08241009f2e1d08241009eae1d04241004849e2e1cc4241009dae1c84241002c5d9484241002c9d9084241 0x1012ae1d2cc2c100cc92a61cec42c100b9194dd02c100bbd885d02c100b81949cc2c100b85909cc2c100af1945cc2c100b9d885cc2c100aed909c42c1011e8ad995cc828100ad195cc4281009d0fa7b6ea5e4100a93b7261241009c0f97eea5d241009b8f8faea5d241009b0f876ea5d24100eff6ea5524100aa3b6dd52410023f000a94994eeaea5d524100a8fb61d524100a87b21d5241009fd183ae1d5241009f50fb6e1d5241009ed0f32e1d5241009e4dbeea1d524101083fb59524100ffb7259524100ff0ea2ea59524100febee19524100fe3ae19524100fd8d8eea19524100fd09a7f9d9524100fc899fedd9524100fc0997add9524100fb898ccf6e9d9524100aabfb6dce4100aa3fb2dce4100a9bf72dce4100a9ffb61ce4100a97b721ce4100a8cfebfae1ce4100a84fe3f6e1ce41009fcfdbb6e1ce41009f4fd3f2e1ce41009ecfcbb2e1ce41009e4fc372e1ce41009dffaa1ce41009d7b6a1ce41009cfb2a1ce41009c772a1ce41009bcbefeea1ce41009b4be7aea1ce41009acbdf6ea1ce410099f72a18e4100efbee1d4e4100ef3ae1d4e4100eeb2e1d4e4100bb6ea194e41007cfb5d94e41007c7add94e4100794c9aea610e41006bcc92ea5d0e4100ebbee1d0e4100eb3ae1d0e4100eab6e1d0e4100ea32e1d0e4100aeeea1d0e4100be2ea590e4100adeea190e41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x5d976cec1016919536cec100ee6a5f50ec1011856e2e1f50ec1010fe1f72ce81010f6a1f2cec1002ce9d72cec100fb5d972cec1015d99531cec100ead482a5ed0ec1010cd2fea1ed0ec1013f2a5ad0ec1013eaa56d0ec1002956921d6d0ec1015a995260ec1015a19525cec1015fae1f4cac1015f5975cca81015cea750ca81013b2a56dcac1013aaa5ad0ac100dcd3a2a5eccac10129ea1eccac101392a5accac10128ea1accac101382a56ccac1011fea16ccac1015a21d6ccac100e8dd96ccac1012e2a52ccac1011dea12ccac1011de9d2ccac1014fa1d2ccac1012c2a6d94a81012baa6dd0a81014c52b2a6d0ca81014bd4da1ed0ca81014b69ad0ca81014acdf1dad0ca81014a616d0ca810149dd6d0ca8100cae5ea0ca81014ad965cca8101485d610ca81013fd9610ca810053aa00b75310401c2f02614ca010050bb0975328040102e026150a010024ee013f138cce1951ccac1013c8cd995d0ca8100e821cf706c1013ceccb706c100df21cf6c6c1013beccb4c6c100de21cf1c6c100dda1cf106c100dd21cf0c6c100dc93a61ced06c100ff2a16cc6c1013961d2cc6c1010dea4acc6c1013861cacc6c100ca5d8acc6c1010c6a6dd46810128cbe1951cc6c100bd9949cc6c100bdd909cc6c100bc995d0c68100bf589d0c68100cea1cf0c2c100ce12be1ced02c100ba9d96cc2c1 0x40666ba9e86b040664ba9e76b0402e9d9ea76a0402e7c9ea76a0406addae876a0406abcae876a0406a9c9e876a040638ba9d86b040636ba9d76b0402bbc9da76a0406a1cad876a04067fc9d876a04067da9d876a0404e9c98ed4b0404e5d98eb4b04067c4f1765eb4b0404f1875dc4b040678865dc4b0404bfc98db4b0404aba97db4b0404e9a75db4b0404e7875db4b04066ec65db4b04066ca65db4b04066a965db4b040668865db4b0406664bb765db4b04066465dc74a04066265db74a04066065da74a04063e65d874a0404b3a75cb4b0404b1875cb4b040638a65cb4b040636965cb4b040634865cb4b0406324a7765cb4b04056f63065cba4a0405ed62e65ca94a04062c65cb84a04062a65ca84a04062865cb74a04016185ca74a04062465ca74a0405aea95b84b0405aca96b74b04056ba86b74b0405a8a95b74b040135567a85b74b0405f8a65b74b0405f6865b74b0405f465a874a0405ba5f2659874a0404aedb7fe3b0404aceb7fd3b0404ad624b87fd3b0404abd87fb3b0404a9620b87ed3b0404a5b86ed3b0404a5d87eb3b0404a3c87eb3b0404a1a87eb3b04047fd87e43b04047d5f4b87e43b04047ba87dc3b0400f1875dc3b0405b6654dc3b0403fdc98db3b0403e9a97db3b040471c87db3b04046fa87db3b040466cb6db3b040469a86db3b0400e1a75db3b0403fb) (cond (Nat.blt j 7) 0x403ab6360753bb3d6c4cf003f6e9013c2b03fb726010fedc88057bd7896803f29da012753790fc965805b0feda980543bf00eda85053e070666f29f6cec10fdb76806569cc28143f0fc9508059bb2576d2c100aa0eb803f6e1015a333f5f046f4f136f06c0fdb868052f08d88c880965208041897c149cc4281521730b07b6194e41781843f618a01862b31b0402a04674e92a22e2ed8743904f5ed95a874a04d30033100dca81043f6a160157e0fda86804032a1d814ee3661ac5e34ae2f122a09852080405f75b02775a65b333276dda8100db735052e90d92a889060097541058dc2550860162a422156f48d0ad5085cc2c109521080406353222ae53d3375ac23357f184dc827b6dd0e41517430a04ad025944201014e4ccd6a08bd5ecffd8bea576d2c100db43507b6d0c641edb4309051f4150c42011fc1f2edb310904259486012a1215430a0425884201009843fb6de010fedb88043fb6ea0167c2fc3782ed0ca8758057d4ebc4bd5cc2594ca010763ee3a262000ed87504bb32bfb628156a018efb7f2ea81018e773f2ea8101587727fa2c1014f7b67ee2c1014f727fb6281014e767fae281014e727fae281014cfa7f6e281014d727f6e281014bfa7f2e281014cd9d2ea7b62c1014bf727ae2c1014b7727aa2c1014af27b6e2810149f67b2e2810149f27b6a2810148f67b2a281 0x4025948010f167f0c96528059e90845cf276e1a814e2fb8653904ff6196d0ec16f473612400feba6043f254a010690fea8680429518580e60e70b10b80eb07f0ec00eda8704dd42bc032b4313f33f11fd7737b12e93432994a013803f259010fd4f93e547900eb845059c5b80ed43fae9a011818507c3194ca010c6520806996d0ec10a1eb431090403b73be66b5723a10a00ca62180470c6521804ba05d8a1c85ac00c89965d0a8146a00ec8f957ac7bd08c3f194a0117218558261486012e7db4fe3b042d169ae178cac1117fca8d1bdba5200eb4ffb1b6e168116d1e977f3bf5e5217f72bfae28172c4e63b21fe466eb85219058f8d07feb75219041c71b6dd681fe43109076dff92c100ec89891998e42a4801d782bcfd5bf4dd839c1a81a5c0fdb96805acafdb8a057ccebc8fd8d8d0feda88048894889d9af071be965b32b05186a1f6d2c10a30a4527431a0485d0c28106521080402e64fc5ec3a862f4bc53c5fc0ab5c9c830620a363106306442a0a20a50ca86280419802e55ea4ba53a2e7865b32b049e432a1960106e2700756b41a836163334c9c03b76655ef3762e24b753700a8733043f69da013efda7eb3b04036a61410640650620fda96804ea8e91ac9a9989c3f61960130d80ce0af8cd026144201eda74390418cbba5b29d28126a07467856c864db3b04150842016272fb))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x147b4792a532d22d6f60fec96805dd03fb65a0108363557716c7285ad06976900ecce893f0718072f771060d402e10c4100eb43504031949010a80ad193e189b1765d281169d97eb3b0431884201629731a04043d73fc97eb4b04325d4a011220bdb8431090400b50f10601637cacc846b469079671061a84ec7e47c5ccc51770ae67907b6a9c97db3b043f194601577659731a0406ff2710609465bb43b4efeb84319058c99660ca816e60b50b701bf5bf1becdf44a43a83fb7160113b4a16b141ec403ae0d415ea56a46e1260c963280419cbb4df0ef04c53a479dba0528930abc3925aa1d28162c631765928196db32a04037600c542404315086010c52108044880372c5db74a07176a1281eb74219042e42610860162132701bb4db04c42eca803e42e84b05819882f46b06a03e14812d0cd9cc363fade81dafeb7a0448b25f6d2c1721874db3b04207366e27e0a807d010f59dc2dc3ac032a1c4100fe81dc2cc3fb71a0112446a57a699e8bc103672fa3ce9c706a2f611db04e0e3403fae9010b407e6730ee0fea858046891d8bc82d03917016c4f81ccc325886013c3b2e1b8cac12335eb00cfd9d15d11902a4e8c3bdabcbb9cc99b8025940813e2fdb31090454ac6ab742b31b047fdbec32590a01eb86439048004b03fae1a01062072014993e04a838829c03350f556b66b2e10fa43b 0x10fec92804b3e106e203a860b207b0909829d1997fdce5a9c1b15ec07a2062a01d43f83c13a8df1d958a60c68100b83130521bb5fcfeb431905edc1e41e9795dd8077e062901c418f66a2103e83fc3b0de06f3fad0c24167707700187123c0b40b57b401dedd80ee419802e0c8c13fd07e3b06747301a63a60bb0e1715c8077a3fa62b1a616707f7682eb72f3a51c18f167d08ebc6945a82e87a51e19bd98c28940e00a743e00fe418ba1b50e60cb642804015084811a200b764706dd08424101dd0b942c18971b6cca81078c5db32a045f84fc2801a4473c0bf26d061988c45f5e07042e5b9097310807facc424101db4fbcb81c904f01d0e910c45e99c97901d84fc1dd7986f82d56d8624501db5db0fb81806949ac3fb5da0113b32013a0a907269c8983efd74eb3b048101cc4f051bb2eb1978c70780c5420805e981e55890b42c59b9098c428101da5db05d48a08905d0ba15f1eb02886bdbb84a4bf84ac3f403e86fd0a406d1381b72e7c5d874a071b61d2810737a166f53d0ac01eb0f9dbe8187107d53a63e5e02246ea0c96508072a36cec14652599909476a096a832a0428801d88441216430a059949008742704294021908c100ef449c1ad79b175d0a8100eedbfc00c8404106431080448e592a0ec15e107e00764210407200a32311f50fed86804ad00733070185ac8a4484b8d9) (cond (Nat.blt j 11) 0x44fc047900c9644044f92f049432508601c5da94a050b407f84753667aa0f21e20fa234008731305bdd9a58d58c4196b7790fc1ff06a122dca8319044e47903fd92a0ca81daeb76a0717699281008b82852c58c0046e33f7bc5737b80096522047a08a44e9ecc0150808107613a5fb339060bc4c47bc89d98509cc428101fa48a59fcfc42f109df7018f853152f7ac7370b8256d56fdb8d99425d0820176e22f1eb1c45c322312d47f4a3629741a0590bf0018f55e63e25e25e87af62c7ad1621e3104ad1f40004210105b988894a5d06815bf7aa013e051633f61807e14f74f60639c884d00feb35059d803b6cd410b229bbdbac70975218045904fcfc8fc0ad31b61d681c6da85a047d85d4182ca87d32b0761f8cac176022101ee50d419316bd0075431042ac014841411f50b16c07b61f600edb33042a05bc30ad47e0084313047b57c0aa93010bc5b47cd9a4eec25c842010a72a81631eb7380743108045a47e03d9de91b3b61d4e41c6d872a0407795340096524047a83ec18a20fc5bd09f9439479879d1d87ac7b00062d1a998a06fc7a879c6e07ac3c51a407706613e9076062cd0b8f844b5a9589c6f86ddd843c8edd68ea76dda8100c9624043a94990c68107106a0ed0b70c9210805183176a4a8101e99e95da81e1bbc28c5cc3882adba46c8cf4cd46f49ed963731553276cca81 0x10018705e26e252f060dd6e9ed88b4029d8d81edca6390478403b729415f97ad1cde43f721a015e8158f8ee9ff86d81936c9da86a059c43f725601062aa5721d2810018687a8edcb43904dd43f71da015a4060adae1494021d0d01061d47e402a1d141dc7eb4b046f5ae48f0186f23b56836d0fdc9680405f1dcaeb8b07b72a12416ab577061a53f818240609969f2b6e1a811b13aa065818a84f47c804b3060f5e8c9e45d889c7ac4dd2008543104f0087436041867061bd2e8c95bdc03b6d0c100feb4504b1e67bb24226d26e0a84fe57d12d7a30a3012d0186c66e4b727447842c4247f17fd27b1ec1c1e32761d6811af0c953280549d04281427edb410905fdd38d4a5cc681019d8ed02fc6f4026b521740b04999fd50900060bd585580021d0c414ad26a5b01e406d1b02671ab47e5721b406e778476262db4ed3b046c098dafdce5cd47890ec187906e06f0707af2700018287721261ba1f616512e2685ae0a40746be0690af06006189fdcde9ef90d1c43e6d53dbbbf6dd0e4113336b0619cd1761e41e55e3061f54b05b087f8096420804259086010074203048d3b6dc82412622341324272247b3c5d862a049a7b6190e4101285396192ccac11ea22ec5d864a0656a192817294fc7ad061bc99361b8cac1011f04f05893e938079807b04262260710b813b4ff13f0d8c8cf801908481)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x10dca7680418f91a4ca6eb4b05ef837298a0162a731a0698acc6c1ca7eb3b045a003426ab6a5060ec1e80534062dd7a8b061a819a22f930d060b001d90c41063ad4d818f15e0061f89b43a049fb7299241358801d8025d49812f000ca8600489c183697ca84a043f95e03fb21a0122b730728130062eb21fad2c1dc8eb4b043721ca01014ac9d403fb70010818215f13fb065cdfedccc5e08ac98c1b4182f6615eb47b67f101872063849846904ac006498c98bd0196062a00fe8750773faea815f65b3332062f8183c6763f80018335262e562b7ef06d60c060ac1a80372a141edca839041a5dcdcfdbcd88c02a60cc14f2062c03149b48f03c559d494699c881873672060e25aa1ca811aa0a7063847c07a405bc7706c18e5b21d6812bc52266f061b9b400064d17c9ce93b9db82061b4fc0f060d06e04f88c86f800668d9b45062d48dbb725d2410c97218040061f97c1880d7be7e423b46c1181590c19a0670062b93f5c2342b716e7ae3a84a47418ea5a32f8233062abae10c241016b4187c5ee4f97e2239edca739040329d88154e6266ec76c5fc247f018653e8060b070d12f62f43fa064b0226153b1a90619cee8ef06f5000192b5e957c5fb7a94a74a127c1b52620018784f50618d095ca74a040321ccc16fa4aedc7eb3b048f1e9404f10095424049f8a809fc07b849fd0200243f 0x41a63063bc1a270b10b20dc965804df4187a6e2062808b12062f9eb9bc17f403ae9181064a003a9d10100eca7707b1d0864125ad9a00eb84405a00b8423054e11f91e02610820137000ca86404bbc59ca9d1f87897cf27ae1a810793600fec9580657298a810018b27a25f1063f5b9029c372a1601711d5c948f8196b0678773fade8137c96dc74a043f659601016a13063d8bc9ae5e4772300659d15ec063e3b2190e412c9066f1fd89b88e432e196010dcb86805a81180407fdcafe8b04eb7fa194e410018f00638818b5325065942c979158437194a01724dcfeb6a0400e3609a018b20dc865804c85cb41961015f4b9d9fbfad086410e000b74230402dd0981062b5b4fdcaeb86a04ca51996ec18e301aa519ce7fb7677613320bc0dc874805ca984147340018f6064bc02dd0c4106581dc801d0c441175064ddda5d8cbdc187927e0628c0668069062a0183a7818b3614d85064a15d729fad2c1062f0594bb58fccc0372a1a015b91c5c89b82061c8a76062c2ed062e40629739062e0bb0056f664062bd4c942b9778067d819bc6e46be76aeca743904187396a742a04029d088100eca8504ca437290a01ec8743904186adcfeb8a07fadd0e410c6ea1d3acec128de45003caeb76a04b0cd1ac17501bd95fcbf45d00063803298ca01203729960100a64310486e8ca4eb3b04be05bc0632) (cond (Nat.blt j 15) 0x16bb06588ddd5adcc43c43c818f1066c57f019643b66e76e10aa0698c3d09a09d09b47f4182b3325a3067a400f0063802bcf144066c17ec183809a9419610f316d063a8ed5b8005f3737ec87539042c018f801d942b82bc18f701ba81978069e9bd84e41935063982e96e01a626bc20616b760061b87eca84390425d086010b4b8421090596a10a8177a3ad3ae017ac6e019a55f207f3ac1f33ad010881a76061a02a42a82b018207a25a43ac3ab017b818bf6b5062ac1ab8061b56ac68c18a1369ca8eb3b042a196a0ca813ff0ad017ac18b26fc0e2064e52e826ec12f063f82b0db819ae37977e37a0a8060b000648c3843892ed2063fc021d5141064c41937062c01fdbe823660f936c069a419bc063f1b2ac0e30663fe3f40e2060980060dc183306a0698005e70be062a1bc018ae3310bd063f01d419a0064d4e00ecb43050b51dcfc43fb1da014436f60818347b46e62bd0bf47c06401791bd52cc4a018f70a536706c0669c3d5f85dccdd01b4192e6260019667ea063e01a300ba0bb2c18aa063a173237b86e462700743130419321ca9c273b066848a8ca87cc2b000659018e67b63210710ea4a03290fec65804197f13a1761f14e3c64eb3b0773aa1a810dc642804006385ec418314a74a54a144c2fa066dcac92a5add7f8d0ec3a572dd281016e4193a5ba324064a1f841973066 0x1063cc1a2d7fd06675e162069a4eed676324f10fe49d818aba6cb74a047e436990a010019a0068b81a2a7fa18fd019fe06bdc1a2606cf818ea6a70954108041899684f81a653b7066d032dd0a01063983fc51f518721aecd6b501ce41a2b72b06ac41817604f01a633b55819690659d40669019771296273e752b7bf621390819997e6996ccac17ae062f1ed84907ec1c4e1ff3dcf10063903f4372dda010076411047c43699060114369886016b52a06afa64cb3b07fb2cc241029b2cca81a6cb42a07b72cc241421b30b0406324ca2c4bc1a363a83f4062c019ee067b018761ab065fdde36bb2e28100fecb507fb2d0e412374bbda7eb4b04369d4a0100d1053fa17500fecb705cc405ba6f62c03fb718100fedc4044941a2c37e06289bb9cf1aac1975067f8365886013a95b93e80da8658058b5881e81dd019793ba2be5e495da84a043fb656010d952180767aa1a815b6734064e003fb29410019a83e472a1200fc0fd7cd064a8187a73c6e66a3065b419f63a2305edde9db819734f63b413506d3e12b80d6f8a0dca84805c943f8006699be0a17976c2c1928061e1de019713b22b66e4065ace804ccd8c18bc0fa063a818b6062d149850ed5240e80fec8480772bacec184ca32a0400f60f74f00670a913adcfea8a041c3a9fecec142c016d56a6572a128133906d33806c002063fc186f)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x1062a4a9a569d0a8143d001a2c7a10a807f0a01a406aacff41969741b720658c193f00eb73504b066c019ae07bda8eb3b0419bd065ec5be56a0ca81770207954a83b041c8285191aa82f458e1d32cec1064805a12e019a895da64a07723acec1068a6c832a04b9419806a3065d01af006ccc1a66431069881836060b0192c2331647019806a2065cc19b557132a425163069841a65430065060d4192b2326c0068841a2477648193200fb735041933064dc1f01cc1d05e01a7f3f13e0063d5d8579cf8819e83fd35d9d0f1a89fd419ee1b014597b2bedec1a74cb3b052965769d2810750019ff730078070341b62064bcbbc18f173d06790fe4976343867e7f1067a8c9f717ad2c11ab06e1730e33a06f93bb064b01934069e8fb003b7284107a07585ca32a065b28ca8107c00dc850041b12903fb6160106e57595d874a040141b3a0649cb9c192d07006706816c065ac1a73066a41965195941d0b8dfa46d25f28ca814b8068a81a22d97eb4b0418e90d9721804ea4006c063064168069bc306694196100da962055810e1f2be060065d17817e1f906bc1a3e3a7272063992d019fe0019a766e66506a061062166069b4efc1abb2cfec1a313fc0689402d50c417f609969db8412e1b1065c818e27e23fc066ec066c06694fe41a233fa08fec19ba7e17bf065bd70018e0062f8196e58066a3f8 0x1065c99f9cc51fc06ee069b81a6c066fc1b3b0630ea0e10e21e606bb50fc1b7e06ac47fc506ab418a1061dd1f86bdcc002dcc4c1065c018e00b80b97e6fecb3190418a90ab0af27c0a510c8dd98573e180069adbac1a69066f01b380600e70be0bf1e306ba90f0184606dec1aae1fc0954208041aa9061f4187347a27a1ab743698ca0172b065b018be062f019ec0b47e2142a02b0288c81d8e98f2c6c173aedcb1090407bb069a46ac3882e42e86f81ae54371003b2ccc12c19ea1754257b2427feca739041a2e4eb6e60bc06706801b8819f65a4066d1ea929d288ab9880bdc1a236a6336602fc2d82dc6ec1ae2434181a746e5d7ecb4a050f4ad5281cab2d0c42410c19e40ac272e10c641069b40062d1e810ec1a2701af81a615a54d0a02e82c42c86d81abd42f0cff81833420068b32dd0864106bf138018e40b50610019bf43f0a7060bc06bb7b0068e819ee060d95f019fb67e32e1a0066b104250b70ae0af1b306ae90b0032e0d41623621066f50f42976a3ad2c1063881a6620a1a00dc062d05b4369d0a014724763fa064ec68007ac066a1df85f0c0b30aa0ab1af06ad90a01a6c6b90a53f0432068a4298fb949d0c281332843b10b050c7fb2c4241a73cb1b0407a700da764053881fc5b01a6601e95ac019f4067c19cc032d0d4153a3f9062e0be45d019e20da65280419dac01c51) (cond (Nat.blt j 19) 0x50dd0f8ca01920dcaeb4b041ab506abd5aee90c424137406757e4a0001aa772407946e103d01a29063e5da01a741200f70f81fc06c8d1d42ad1901843fc1831726766061e52d01a725f5235064ac5b08c51b00372548106b8836590a010fa061ec3f0072107646b0fd0f40f51f906c811c81a34067c81b6e5cb063d81830257a02723763061d92c41a6f6b0064a0194193206d803b549070f90a5001aa37f50fc1e529181d067c5f9c1a606e3075069a91ecbcdfb41892f840c1a6e061d6a1f2d2c17677c06fe06a85fcc80fa1e343e6c1a687eb0eca8680599019ee7e40d96528041b6e068bc1c41b69063c43bc3c07d01afb46d060ac45e34660648cf841811daecb7a0767b2de8107e0f201be518dcf41a6906ea41abc22a06ae018a24a9061c9cec036a190106b0019e806d901a370f30ea0eb1ef06bd91a0906985ad8406ae818a006298187e06adaeb86a076bb2da817f60e1001a419e57bb18b9d2c91bc19f7068d1adc1a270f00e70e81ec06bcd1956d43642fdcf018e77b300cb84505346f068ec07e7068951d4186d5b35b90670678dee442e54b0067d48068c9ad46dc3b83943987a81af14630be0bf57908c8d2b018ed2f371a069fc0067881b3e068c5ad002d0c4c172c1b97381b71aa57b2a00630019f2141a220640eb0e20e31e706bb9181bc42061a91c94063a82ed2a41920 0x4006bcc1b81a63111061ad0fedb41904f95ba9b89e941b2006aecb90876006ae59a9db75a04006b069801bba06ca1ffc1874060b9ad01881ab93bf4a8db843190418c1aff5b300b88b8cc06adc182c001a13069c41a7306fcd29d4a8183506edc1a3d3c706bef2a3b52c1feda849052101b3b4a461bb5abdab41b3924865cc281fedb40905ed8006372e15b1896e6067d8006b9c188036e104106bf9fd4ee403610cc1fedb439053f32bb6e281067e41867db8430905ba9447b3b106cc89a1b8325fb52c1067bfb53f4ec101a06ea41af77ea068c4e3c19fd5af3f75ad181aefedafb8b07fb6a0e41fb8430905cb11d4988006aed6061c5ff418b127c06a901af3251cd1d53e019f50608c1ba5068b41a2b28b196acfcd6a43b6a5a0106ba819b247306ca8981b9019ec00fb83507b6becec152697da32a041a2b0116a8061c13b89067b1b801b2646ffdb43090419adfed430904606b915e0e8c0389d1a941869061b41a7e06084192d06b8c80764af7fb06df41a250688fb73eeac10edc968055fff6d0c641ecfdbaa04df8036d0cc1572fed431904006cf8767e06ed002e9d1c1fb43109047db43109041ab1460edafb4b043b6a1a0101c9c1aaa4e61230fb0fa1ff06c991e01f11c470ae4f00f71220f8068b018344677e8678064069bc4069c5181fd05a869d6e9781798192e069d4187c)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x10bd0a806b981ae8071a0eacac01b7a06de01ba606e88197c07678506da152c406ad01aae062a9b53e0e800dcb86065b72d28106b88485106853d7e5066d01abe5407bb062d42e81cc2941ae306ddc1b753a806e8db4880678d8bc1c6500db845041ae45b2a36d2c106cc83b29d60106da81e90e7ee10c64107e3c28818a3537127538128a73db1b07fb6c424100186e7b4062b82cc1b3e0ea0097522041b200d97528043a5d4a01063dc18f3629fed9749065fb6d28107606ac43b654a01fedb31904519bb7f2d0c6411a5772d2811c8069ec07aa062902a41b665fe06cd01b643777f74e606bdc18f0063b18881c41aac0eda768041d3b7f2e2815fe0ca7528065a9d4a81ca7db4b055a01a75567000003f07f2d0c241a7dcb4a0407a17a50a0641b3d064fc19e536e06b06aa41aab070ad3061b55a9484de5fe9106b901a6d76906207840506a8c47ee4bd56406bb958d7bc1c81c403b711411c1a6a06a9372d0c24162d00183807d7c03b6e101069fc1e6d0f706c1071005310007b3f6e2810975108041a7d141ae66a9627875c31b07fb70c641dcb4319041a3a001d13d8ba419657a827600c4103041a64fedc109040065a0183406afd2b93cc1b8077177507006fedb069ec1a79243060f4da54e81be306cb419b533e214d1ef826b91c1a41b2328006f06afd245ce11951c41ab52bb46b 0x106cc02ccea93d43b6dda01061b001290a7063b4dcb3a0419c032d0c415adfedc439056ad9dc0125069068981aa4065f81978072c81b756a608ff979cd06bd828de6ca9c1b2c06dcc19ba1a567e5e55e806ca17a41fc1a01847a81867001bad124068065d4025d088106dd48dc3b81b2c065d83ac1a2406a88dfc1cae072dc18f00ef5bf06dbca19385ceaa536cec106c94de7fb610e41560236219430a06a7610a8106fc800fe072c83a41b27062065c439818eb0ea5ba06da8197506ca41af30e1065bc1cffb6cc241060e418733e053c1ec219740a06a76d0a8106fb8006a8c19e55ba77b001ca615d067e81b34071b025b90c1aa20019b10669c94f4003dc1b32071a96e4fc03a594a013b006d999dc1ca300db745043801afe6419680bd069d01bbe5b85b91c1af84b3fd8743907a7f61a810fe95280657b6d281066060ccb832b6dda810d3b19b40063a83bc2e81af84c19620b7068065981d018f26324eb66c0eda62804af4af018e9d36cec15660ca742804006dc43acf064f96f819ec069a8196427d0b606bd81c7806cec1a7fb72a24100fedc507b73ee2c126a06afc1aef065f418b516806ec56a0e895a4f856a9c5ab7d6b06ec5fedc309061d370ec106ba41809fcb3109046a8182700390032cc0c1b31c30b05d4acc2c15670ecb758043b618a01fcb743905801ef81b65) (cond (Nat.blt j 23) 0x6a3b6de81665563079eafdb7a0657a9d28100186d1670d873e5e842206e881cba06eec1bb7067d819fa067f158d65dbc9de8196a101b34ecfb86a045067b5ee4606cdc280721bac0061ac595673c5e64203ff06ec41ba0072e01bb906ed41c7e064d0f736732561070b819f82156f06ec778065a01962caed86a05906ea01b31065b41829067bfb3f6da810ec65280419e97b500dca65041b3207bfedc73905d0b0c2c16e400186413e06eb8f7353f806ea81bb25bf3f9071dc872b0709c19ef067d41b79072c5cbd4e8192d00ed86604196007281a80036dd98106cb450ba067a4af87065a40061841bbd06f841be013b31cc96f0fd8fd41ba706dd81cae06ebc1bab00db635057b0036e0d410db6528044071c41927fb7420905ca1c91af94cc1c201ce8c19e4edfcb6a041b270658c2d0ae00060ec1bbe135181ba972c5b63f006ae0fbc1ba106e9419286280a90c1bfe5be1bf57b770feda739044cc013306e8c19e8778edfb86a043b594a01004c018360fb06ce41d019a306abc3e0406ad41a3f7f33eb5a006b9d6c54c41af306bac18fd6eb4ee0fc06cccfed8fb3b050a9d832a041c21001bb606ecc4b41c41a2e06ab019a4065f8afcea43e01b38072e01cba06df4fac90ed0ef5ea343c03b6e1a0106cbc1b2106be419e16419c18f906fd57b10957b8fb57c0406bf4cbb721d0e41 0x100da65204667c865db3b06a5b6d2c107a0728832990a01a64db3b04006fc41d60073a4306bcdb846c4cc8006a068d15dc1be4edb3209045ec01b7066c81a018bd06b074cc1cf806ee9d89513c068cae19486415f906efc1af117e12f0ea0d8999b01ae55bd23006fc43b6a56016fc001a06d01b7706dad9760ca810a500180b988b0b9d9a000630620651b1071e81ba806e88197e12f0ea0d106ee02074b41bb42633c1a2a5f412b06bb800627c1846c0191e06e841ba7065f403659401071e04b4498032d0cc10a965dc42a04197600edc6504037194812c1be4072a94183983941ae0136b32c30b061d30cac1652c31b04183d2bc63e421c30b040606981ca106ddc490606df4197306efddcc1ca306fe98bc30e00e4b74c30b0418f926a01660193e062a86901aff064898cc1c7f069fc192e00d8652040361940112065dcb3a059770c2817af00c310104036a148112d060d41b3b06aed7b87a018e8742dc1b041ce2edfcb7a041bf267b864dc3b043fa59601070fe5bb5d28100c178241c61071dc196b5bb06ad4032cc8c1b32c10b0598fb70c82411241740b006285ec17f801019e30040679000c1bf832400206fe8fb40101878003061d00194c90100187316d06ef41960781be17644275ee62f06ee50a11f41af04c7070d97d9ce86d5d0acc2c1db74209054d81bc1caa535))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x41be184da32a047dc689cd04f769fecec143b7eb3a013b3f6a281061801c2c008981c7a06ccc18c19707af7e9071f019003721481674730060f81cea0ec9658065b21d2810019280b3073adfbc19b80748c1b61074841ac1b3b06ef59c867296fd0a9141bef1aa0709ca881c766ab6f71d086416c1afcecfdb7a04196a96ec74a041c75073901a7e001924073f419c1bb966e09c941b370739c7d41981c7237606cad84316400ae074f01a745c1c710019b6070bc19220ad141c3700a9857041da1070c9c07e0c1bb606266b074e81af2069c81965071bc1c71576e190e417e3072fc0066cc1c7f0a80ab071f47e418ff0098650041c336aa6b5060ecb060dd3d1c5a563c072f7b2bee2c166636f071b727b5da8106c9fb5fecec166506eb00063e82a07d02942981c78067dc1cf5072f419e763706cce1972cec10edc86804866206ec41ba906eb59768ca811bf7f05af50182a1f07e85b0432060b01c2c063cafd86a041bfb7e5679443b299601a96db3b07b2bf62c157a365c9ed86a04007f07c073b18b81b2adb86529041cf97bd066f41da2072cc1ce9b86421904815206c89bc02269441bee06ed85c40070f19c41af5db74219041a201f1caedb7a046f4fe4cf800761e55a3070e59bbedd0864106bc5ffddb478fb6bedec1007881c41d019e506fe4a7b906ff5400a965004036a5481 0x4007288196b2650f90f6073a519c1a7e29ad4035d94c10699c36a700d8653041bfa06ff81862621061f05060e9bb12906071f81c7a07606d5f03bb078001968073ac98819fc0f3069940361ccc1463069e866b106a0ed8658041c7b101bf706fec183f5fe061e403f6a1416e84a00fda958041c750660019630eb0f123d00dca83048901a753706ac063b418f73c18ff077881c730a85ea0665383b4068e5d8c1bb30678139c1d330671403b5cd4106fc00067d03b88e81960075942a88b829019c18c1c750ac3c18eb063d48077801c71071bc1ed4d81a371c5078c1aa9be81be3101a731fd0645e806ec4ec939419bec9eb76a041d30b86d32b041bed06fac183b060cd9a00071899ec1bb2063a819bb074b80067c08d81a330c1caa7c1c710707ff073ec21f9071859e81b310608419a0072b0006cb1c065fc1cab003941aab06abc7dc1c3f0039c391976cca81063b41cfb7ff0639c5584072981aad06ccc1c3d6f243406eec4a0197a070ddba021291f54b106ffc6e800e02310e51f313565db42a04bfc022f0695fa1261a40019340bc0bb0638d4f8d8979c32548601063c018ec6b63390699800e006798192f0be072d419320b922c0689c2f41f01d37220076642ac03615141501f42a41d2c062c01cf4074a81b6a061f03b71da013dfdc95e86b367006c9418656a3159e978c1be9) (cond (Nat.blt j 27) 0x1375068aa1b6d0a81075f0013506bec1e3117b071523071c48b002a3069f84dc4d0806826b1fc00dca77051076841e76181e34078b41af9070841ba306ec42e9d89aa41c2b072f419ea1426600a1001a7c1312a11321351fa07291f906848983987d86d4bed969d0a810ef736629b610a810e56a45e6004bc1af5072d43a8399f94027d07484206226506ad8c075981d7c061d1c981cb80788c1cb40e962b0a77e407588fd41aa00697a40e4069e82c15e58a81bae0b2073cdbb00074941a7727c2c1d65075ec1cb5071cc1c6d061a41a691fa1b50728d2c0e1bf2cc824112512676812722a1f4101cef7242e50ff06ddaa372de81076fc3ff6bf2de810678dc99de01cef06be04801d3e121004a49e01af11b31f2071ec012b12827700c7431045c47d01d3f0618c19316b9064accef2dd0c6412bf1b8735073a41bfe06bb819bd1ef72b071e161b01af00c7303043b819f886dc42a041d6a001978120272126641d3b079a1b88e99cc81bfb181cab0718c183f1f01ab00b7425041c780c1c2e064b019343366facb721090418ff075940120062f0bbdbe00064c4192332036d003e8197326d1217606bd070b83b64ca016250778912342026a77c1ca70b87b3009ac3fdeb81c6e06ab01c2e070881c2613d5af00d983104e957cc3b699601072929b60ca817af66d0b4b862109053c0021909c1 0x5df81b39062d41d327240769c1dbd063e5fa4af4323ca7dcb3a047e41c7a1687bc16272d26c1640689c5841d3316506cf01da2005b419e2062cc2e47c01cad7354ef061fdca90d080768418f506cec3b21d201074c42d41bec0b472b071c800758c5b81a74067801d602ba06ad45acd073941c35068e1da41b35062c5c80772a071e41c77071c41c75068f8032dcd4176b063d0df88dc1caa732088c9f907b42d93b1da8800ae01ca91a52a600dca33065b68ca8136467c0edc85805fd818ee113d80074f4594ad01cbf06cbc18ab074a01baf6fa067f81be1074a846f846a00ca8620418a62a70e20a5063b018ee4f42b20edc958045fd3c4767e00584ac41bbe061f002a1914106cbc2883b4beaa136cec1075d0dd0422d0ed07281ee9ca02b1bf40074dc1a6813f162066d0ab81cb906ca418a5073a41c29068b1cf41d2206ea419f66f4065a5bc41e0196f06595bc9bf9d903b2a1601067dc19620780748d6a41b2c0f9075c85ea5b69d28100aac4fc1e21075d1a401c01ae44ad2732419666ee6e6073982734073883dc1d969c0076fc4ec4f8aa81e206e50739402ea19c136d0616ec065901e3b06ea85fc385da41cae070c819f1181aa65a51ba0ee083d5cfc193e004e44e0aa01c27078ccef42072ac6a0a6ad068917bc19fe0ee1ac004d84e0a9c1d2d26906aa99941a06ac02dcc0c1)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1074cc9c5606bec1d6c06fcc1a602f7064cc1b37071cc1e78081a7c7687ae069883a819ad063841e7e1646e4101b212ef47046f12d063e45070ac006bc81e2c1a81a41ab2f706dc818ee074c819a800ba863041b2f32026f501af9075a81b35071c5ee9af1eadabc3a41e7c162a9db86a041afe2ec46d42012a063da1974cac10709c0075f0690bcc19f91c1dbc077c9f981dfe00feda305efcae803f6e84106bf81cfa211cc032e1881736071ac1beb06dac9b83fc6f41d640639c1ce1074ac50cb760069d02139066c419a15236b67c183100bbc19f50758c6f01ce000dca7304973e069c818e5074a480649c197f52f6b474182f001d2a075d85f85f01ae82ed067cc1db67e0077e02d02a818c1cf8733071a01be806cb01b68063903b6596017d300db76304700edba405edc1c250709cd8842682be064d48c12d52801ced076bfb7f2a28106da329fecec1074f81c7f06fe5ce0017b06a84b9c19ed1b406995dd81d3b072e1d802737072981c7e069ad0001a3006fcdb4f96b2541827005d81d25067ac1ae01722e50789002dd9141073bc1b3f062ec1d3806c8c1bbf077d48f4036a1c41181bfc071f819ef0e67be733072c03b29da012ec0eca848045a01a2b06fb03881d3743606d801da60e30e1742c10b0403729d4126e072c000759c5bc5c81ab906790af88dc1b7907ac81bb9423 0x1329001de000db831040076fdfac0076f8032dccc1001dbf77c001d7f6a5001a3a56b001db936d001dbb5e5001db70ac001db9008730304032e2ac006ec7841d6807488be41a247350fa0659019f0071a0032c1ba1e01bd7ff078ac1df50600c4690074dcf073f4206106be41923734079e41ba335eb00076c06fccadf0fb8658043ee18a015cd074d0407abc1d601751334a10c192007591add5061c07c41ca0070801b2c092804f8192a581c3c001a2e6f45b3069c819b97780738c01b83271b606df83d132e90758818a6006dc6d41d701b41ba326076b01def241cf7074c41e25063b5ebc1b7d072941c27078e47ede995c9f98036e58812e7072b81e76069b4667543916a14fa419ba0bd7bb0c8a4280fd01aa9a6db42a05ca40a6db32a045a1c9d9a40075ac6c99c41ca006de01ef520285afc0068986c41ded1b4320070bc19e3008742505dbc6072a81ce2072d998daf59950e81d227240b71f10b800bf86bc1d2927c2354a0074dc1b777a7001e321ae2fd20bf01e7d077981b78064b01d710c1d36073b818ea27b070cadd30cac13e1001af6078c06b01a212fb06dd818f2074d81bf64607bb18be81936274641b3a077901dfa06cd01e8c944fdb3209043e41cb5068a83f4bc41ea076afed31090418e24710698c18fa6e5470001af31a9078b419fe1ac2f80c1b3132206dcc18ef) (cond (Nat.blt j 31) 0x400b7071ec1fa706c077ad30b607cd41c7117a442b81f070840aa2282f3227001a81f6e071e81dfa076c81a760b45634a6071d82a99066062505a86881c81b45b8031cc4c16c187606d908e81eb716e002cc1a41dea07da97841881941de413c6c1841b01c5aecbc02b610acc6c10ae22a6656a10a81061cd2b01b610ba7e200b07807ed01981de707da41c7510894036cc8c12b213806b3c1de000edc35041801dab5bc001cbc201d41fb10ad13c070e82985061bd407588290c42010a407cac1c67170070061071c41f7d0a03ce1fe076ed5cc7f4b0eda42804ba01cf4a4dcb3a041da70a900407107eb42a44e01fa307ea41bc285d07d801f62071b81d3606ccb42109041d6f00cb74504a4781330a60769000a6073841a7507006d07eb41c3313500ec4e9403b037800ebc18a200eb8ca0023eb74dc3b04023c2bf008edda0023ab74c43b04023b0b4008e81aee00e941ba200e909c403a306e980234fd865390403a027b008b8dfcd84022edca843904022d2bf008b09c4022b06fb4022a06fc0022906fc4022806fc80069e41bf900dd4c8003742e900dcffb60c64100dc41ca400dc0aa8036f27300dbbfb60c24100db0bec036b2b8007f81cf7001b642e2001dec52e007d51ec0069b1fe801f3623001a6a3a1001a697b300d8803fb60c1001d6f00ed985040075bc032615c1001de1 (cond (Nat.blt j 32) 0x10070a3006067e00141ced004075b000c2f40081f30001f210680eb07eed5079a819ed078c44ac1c730819c1dff0e1075c41cf107307162c071dc1f7c078bc2e41985885944a019370ef003a81cae07ee8e0bb0c39038c1cf0073b028c2881e20077e0bb0ba8ee01aff072e81caa078b01de21b6071d8df42c81dfa073981b2b06c9d7dc1de60aa0a100c7103049e81b7a079a80302e52067a81e2e0799c1b830b20710a600fdb860419390e3074ac8f98a069400e607c2ca0b7243901de200dca87041ac1fb53c19e7078ac1c6d0729c192f0799030e70728c2626071c41e2723c0fc06fe43a41f763e7225568002fc1d660a12e4001df10b4183841dbf069341e620e30729c1fb30728c6bc51e006ce06e81e64066e772190e4186db74a0418300ec8658046d81c24078881db8061d0dcd8841d34002fc1c7f709067843fc1ca10728c1ef50a51a9131001908078f42f81ca207eb81eea076d12b81e2207cc01c6a0a45ff06ccc2e81d6206ce41e3f07c56b07a26f1aa071f800bd1c19bf0788c1f3b071dc6801cc3b6a1601078ec1ca007eb02bc1a2222d2be6e3233061c029028842f8076e02e92b03078f41836081897f41d60074d15a5a071f06a00071fd2ac1cbf072bd5a19071ec69c006cbc1b65072f81cae06cf5807b077a01af3001f48a41b2e06d901d6d06cf1c841ea98f6c6c1 0x1003081b41dfb00312100306106bcc00c1a01bab00306806715bac0084060ac009d072ec00c1efe0031c19a100210181df00082e0069874d18181e6418450fa16e38485cd4a9418b1079884905ac01470edc6580400c91a50021868400849c0141f340054c032594010030f3003079a00081fb401234f597067e818b61bd26a0eb07790306af01f2201638c443067e418b51bc2690ea0779fedc8424106ae81f2000e3c94911c1fb00798c1e6127607cadc981c3b0a6141e357b83ed07bbc48c1c331030803d11f50e706eb41dbc07c807c805a90a70a223c0b85a0068a55fc018196423c3fe57f00718a14e3432727220a2078fc1f27070dc1e3d07eb039c4ec1c65071841c3f16d0cb862805698be84a41cb8070b81fea3fc072895f43f88e801460c42cc0e513906494187c00edba6041e2c074f83b81c3e06b901ab40a04ad1786ae377065901ab807ea41e3c172073003078f40103258dc01419f7004079cc0141e401c1bf4))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v567 : CC8.value h 567 = h 2 3 7 := CC8.value_turn h 2 3 7
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2476 : CC8.value h 2476 = h 9 10 12 := CC8.value_turn h 9 10 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v2476]
      cases h 9 10 12 <;> decide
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
