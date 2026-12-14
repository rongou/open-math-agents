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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,false)],[(564,true)],[(567,false),(1931,false)],[(567,true)],[(2476,false)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x42a50ca01004cc2610ca01004c431d0ca01004bc25d0ca01004b421d0ca01004ac2990ca01004a42590ca010049c2950ca01004942550ca010048c2150ca01003c83dc261d8601003d4261d46010029c26194601003c4261d0601003bc261c86010028426188601001fc26194201003a4261d0201003c4150c8201001f803b2a4c1001f00372a4c100f00dba8504034032ea1410018403ae614101f00db98504074032e6141001c0032a6141001b8032a60c101706f00ba9870405c1b402ea5dc10038003ee1d41002f803ae1d41002f003ae1c41002e8036e1d41002e0036e1cc1002d8032e1d41002d0032e1cc1002c8032e1c41001fc03261c01001f42b802e61c81001ec2b002e61c0101200ca9650404c02ea59c100900b98600402402a5d901001b002e1d801001a802a1d901001a01b40261d901001981ac0261d8810000002fc100ca957040000005f0402ea55c1001d002e1d541001840261d58101f009875404006e00b874504006c00b8743040640261d10101a00b654104060025950c1016008654504050021950c101200765410407802e1cd4101c00b873304010021d8d8100000003c100876340401c01950cc100000007c10098724040000004f04019509c100e0076323040100190c90100000023c100543200401000c841410000001fc1003210304000000af04000027c1 (cond (Nat.blt j 2) 0x1009bae1d08641003db5d908641003d31d908641003cadd90864100993fb4c86410098bfb0c864100983b70c8641008fbfacc8641008f3f6cc8641008ebb6cc8641008e3f2cc8641008dbb2cc8641008d372cc8641002e46feea610241002dc6f6ea60c241003bbf2dcc241003b3b2dcc241003ab72dcc241003af721cc241003a48a3ee1cc2410039c89bae1cc241003948936e1cc2410038c88b2e1cc241003844f6ea1cc241007fae1d0c2410028edd948241007eae1d04241002d72e0c4241002dc7dae1cc4241007d2e1c84241001e5d9484241001e9d9084241007b3f8c84241007abf4c84241007a3b4c842410079bf0c8424100793b0c842410078b70c8424100783ecc84241006fbacc84241006f36cc84241006eb2cc84241006e01dee0c84241004f43b65da01004ec3b25da01004e43725da01004dc3ea5da01004d43aa5da01004cc36a5da01005d83b61da01005d03b21da01005c83721da01005c03aa1da01005b836a1da01005b05c43a61da01005a85bc3661da010030b70020b8005985ac2a61da01005905a4261d960100213900584598261d9201004fc590261d8a0100588261d4a01003d026194a01004f8261d0a01003c026190a01005b02a5cca010070be00b97370401c500b7631040144e401449c0104a000c4a40084a8016112f09873280401370cb4328040135 0x100db888fadd9524100db08876dd9524100da87ff2dd9524100da07f4ad6e9d95241008b3fb6e4e41008abb72e4e41007c7fb660e41007cbb7260e41008abfb6dce41008a3fb2dce410089bf72dce4100893b72dce4100897fb61ce410088ffb21ce4100887b721ce41007fccfbfae1ce41007f4cf3f6e1ce41007eccebb6e1ce41007e4ce3f2e1ce41007dccdbb2e1ce41007d4cd372e1ce41007cc9bf2ea1ce41007abfb2d8e41007a3b72d8e41006c4adeea614e4100cabae1d4e4100996ea1d4e4100ac6ea594e41006afb5d94e410069cab6ea610e4100aaeea5d0e4100bfbee1d0e4100bf3ae1d0e4100beb6e1d0e4100be32e1d0e41008ceea1d0e41008c6ea190e41005f3f1d90e41005eb6dd90e41005dcbbae1d50e4100afb2d950e4100af2e9950e4100aeae5950e4100ae321950e4100adae1950e4100ad05a71d950e4100ac859edd950e4100597b1d94a4100af3ae1d0a41005e3fadcc641005dbf2dcc641005d3b2dcc641005cb72dcc641005cfb61cc641005c7b21cc641005bf721cc641005b4ab3ee1cc641005acaabae1cc641005a4aa36e1cc6410059ca9b2e1cc64100594786ea1cc64100a8ae1d0c641004aadd90c641009c0495d950c641009f36e1c8641009eb2e1c86410049371d886410048b2dd88641003eedd948641006beea108641006bee9d08641)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x5d6d0ca81012a9965cca8101281d610ca8100247d012951d8cad951ccac1011ecca595d0ca8100d861cf706c100cf2dcf0c6c100ca1d8b0c6c100ced1ea1ced06c100bfdd96cc6c1011da1d2cc6c1011d21cacc6c100bf9d8acc6c101188bdd951cc6c100bd5949cc6c100bd9909cc6c100bd989d4c68100bd189d0c68100bb595d0868100c961cf0c2c100c8e1cf042c100c851821ced02c100bee0c6d02c100b8dd96cc2c1010ea1d2cc2c100be50e21cec42c100b89885d02c100af9909cc2c100ae5945cc2c100af1885cc2c100ae989d4c28100acd95d08281010acac595cc828100abd95cc428100ab595c8428100aa3fb72624100a9ffb6a624100a94ea3fb2a624100a8ce9bb72a624100a84e9fb2ea6241009effb661241009f3fb261241009ebb7261241009e4df3b2a61241009dcdeb72a61241009d4def2ea6124100ddbb2a5d24100ddf6ea5d24100dd72ea5d24100dcf6ea5924100dc72ea5924100dbf2ea552410099cdb6ea615241009a7b71d52410099fb25d524100994d9eea5d52410098ceebae1d524100984ee36e1d5241008fcedb2e1d5241008f4bc6ea1d524100e936e59524100e8b2e59524100e80cdb2a59524100df8cdeea59524100df3ee19524100debae19524100de36e19524100ddb2e19524100dd0afeea19524100dc889fb5d9524100dc0897edd95241 0x1659874a040479cb7fe3b04047a5b9b87fe3b040475cb7fd3b0404765b5b87fd3b040471eb7fc3b04046fdb7fc3b04046dcb7ed3b04046ec87ed3b04046c5abb87ed3b040468b86ed3b040465db7ec3b040466d87ec3b0404645a3b87ec3b04043fcb7eb3b040460d87eb3b04043ec87eb3b04043c57bb87dc3b04043aa87dc3b040569654dc3b0403faa98db3b040434c87db3b04042fcb7d43b040430c87d43b04042e56db87d43b0403f04f3a98cb3b0404f1a97cb3b0404283eaa87cb3b0404eda96cb3b0404223e6a86cb3b0404e9a95cb3b0404e7a94cb3b04052f654cb3b0403fc53bb87c73b0403fa539b87c43b0403bc4e2a98b43b0404e0a97b43b040533875b43b040523654983b04052fb87e32b04052db87d32b0403b2765d32b040522c9d432a040527b87c32b0403a8a87c32b0403a6a86c32b0403a8765c32b0404a7a9cb42a0404a5a9cb32a0404a3a9c832a0404faa5c732a0404f895c732a04037a4a0a98b72b04047ea96b72b04037647ca98b32b04047aa97b32b04042aa87b32b040476a96b32b040426a86b32b040472a95b32b040422a85b32b0404e3875b32b040368765b32b0403fca84b32b0404bd874b32b040365764b32b040464a9b652a0404b0462a9b432a0404ae4b587b432a0404aca6b432a0404aa96b432a0404a833b76b432a0404a685b432a0404a4) (cond (Nat.blt j 6) 0x40574677ca9fb8b040572a9fed8a040570a9fec8a04056ea9fdc8a04056ca9feb8a04056aa9fdb8a040562e9fcb8a040566a9fcb8a040564667ca9ed8b040562668ba9ed8b040560da9ec8b04053ddc9eb8b04053cda9eb8b04053a63dca9eb8b040538a9edc8a040534caedb8a040534a9edb8a04052ed9ecb8a040530a9ecb8a04052e634ba9dc8b04052c62fca9db8b04052aa9dcb8a04062bca9eb7b040629ca9d76b04062aba9d76b040667a9d876a040626ba9c86b040624ba9c76b0405ffa9cb86a0405fda9cb76a04063d5fba9c876a0404f65f9a98cb5b0404f45f7a98c75b0405f5a9cb75a0405f3a9cb65a0404eea98ed4b0404e8d98ec4b040665b87e84b0404e8a98dc4b0404ea875dc4b040631a65dc4b04062f965dc4b04062d865dc4b0404e2975db4b040629965db4b04062765dcb4a04062565da94a04062365db84a04062165dc74a0404b25b5a98cb4b0405b3a97cb4b040629b87cb4b0404aaa87cb4b0405ada96cb4b0405aba95cb4b0404aa975cb4b0404a8875cb4b0405efa65cb4b0405ed965cb4b0405eb865cb4b0405e947e765cb4b0405e7965c84b0405e5a65c74b0405e3965c74b0405e165cb84a040578a96b84b0405bd472765b84b040574a96b74b040524a86b74b040570a95b74b0405b5a65b74b0405b3965b74b0405b1865b74b0405ac5af 0x10c75328051804c4ea03f729a013fb71d024132236e07215485d02c163096c752a051e03f725a010e8011b0261486010a65218046869b2e1681edcb43904bbc02f77775a537d341fc2a594a0100a9654042c0bdccac2a550a01438edc7439042a5486011c5b74210904ca5c874a04add2e16d02ef71facec1249f0062395c742a051d470b800bb0dc83f7296010cb742806572dd281a5cb74a043f7256010a54218042c5085cc2c156300b919f003f72d010fdcb78043f72e2010fdcb98043f72ea0107e0fdb868043f6e5a013e93bd3b10fdb768057bc1906e4de839d8c08ff2e190e415795f20654f501a91090f9003b72d4168372dda010b36aa3fc00adc3fb72a010fedcb804d9c2c90957fda854d52c4ffd9bc3fb2e20100fedb4043fb6e6014d6481bc1a46ac03b61d413b50b4157985e032e5960129a32456a0a9621806e5b4cac100de56f9b8d0df6e10c241db843190549d0c6812ac06521080558c85d0c2811ff62c00affb5d086410a9642806e5b5d2c10148cbdd4ed8a6e1b4cac100a80fac3fb6ea0166a3aa5723385ee42a167202594ca010a40ae3ffcbfed7a04027d6673a76370600fcb768043f2e1a010fcb968045bcde0db16b43ea5960133507e5ed1f2db86439054c96bc150842014af015f7727fa2c1015e3b67f22c1015dbb67ee2c1015dfb27ee2c1015d7727ee2c1))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x4dfce81b844e40194c901009653104b842ace803a0394b685a45ac4ed935d6003adcd4138a916074954cb3b055f9bc8150c42012d8a513b10aa00accdf098488cdd4bb5488d0fec96805c945919d59a4bc97eb3b05701ad9ae0384de419c2808903fb1da010a96328042f03fb6e201414e11f17f0cddc81bb1ba9ceb72cc82411f44491c5803fb69601a5dc74a071d3acec15b4dcfeb8a044b19ac3de1d32cec12350198c36a596012a736701cc44d98ef73fade81241f0bdc0325ccc10fec95804d8f25bacec10dc96580400a20802d4a11b0ce5bc1af1ca81b44bc7c47941f81a01887b440ec06f1215ec3270a9520807facc82412ef07401a94d84833606a1ee7c5c87800321ccc14a46b40720fdc868047a9b9d9c8e9cc8bb72cc241622864cb3b0439d9d15e4067f007643104cf5abc1986e803394784b05c5a583fe65524cf01942c841257878c8edcb41904189d4ad06c12a9669019ec021d0d0176c6fc4206670adeb7521907ae10c64196cb75a059f573e1019cccc8d0bc4a83d04701613b806800b743105f6856f752b4b96661f8eb7421905b06936600a5424042948420100cb44f0eccd1be00a96560590f7066401906d42d170e70e9470feb7439065721d281dceb76a054fc3f71960165c742a04047c0c4464135407b426721b94ae283c4032447b00cb760043f71da013e7138 (cond (Nat.blt j 9) 0x137227a12a01d85081bc1ccc18624e22e70f06225a86a64c4a47bc3fb29a012a61240a6520804029949010054212058c82a5d0a010cd88cd828496a91d8a5cc68100b8018370bc7d18d09d4a5d0281629741a0437254a010a6210807b2550e41215430a04073373213c3f40e20fb06a00b83230452b827a659832a04edc1e1499965d0a816bfec974390407313ed6fc0650773ef3c4dc4d01e82a43e42885d419c3e8699b1bc1b81ba1aa0feca580429c1ecd0609018225eeec8743904ec8385b9c01d9084146237b7210e411650a2143e257210a8195cb32a0610acc2c10a901ca4fed4990c68100873130659320ec1edc83190407243e03e20087431055853f5bd071690c2c8fd56cd6a42db27adda8107700ef53ec2be972cca810f5edcb31905d0acc6c101bb8266d0e91355c03b80f30984218043a13ecafa9772128100feb35072138cac166a00ecd0e4c393944913c5de58c56b53e54edba0706e184f509c4965b2dca8196cb32a07adc84241dcbfe3b05ccd994c9003e607f12a3006b43ad00dc985044fcc4f0277a6c874a05bf4a1273e31353ff6610fdb96e32b0406e86ea6e93a90f33ab0790b22365154e74bb0f0581950bd7ddd4002a594810f91300a9650804372996014201ddb003ae0d4157f4eb52d6696ba12f0763bda6cb74a04481bda5b2dd281eb9643905ddcfeb9a040 0x5b009651204026148813079c032dcd41ecb743905bc99a8dfdba0d8437219601108dafcb8a04d3631447b1b85e32b052c5cbc88c04786284337af7fe4b04ec222011dfb2190e417ad4ae2204ea7347fc3f7c86e32b0436a1960172a30380063757b43667747f060e5afc3e4ec1dcc62cdebfacc424101ed51c46ed6bce061c4a88a804c96d58d55e5199fa4183727217a00feca404bf4bc4bbc3faa56017e3210c9af4eb1dbc41337a66ab1f97333761a1dafec8a06a771da8110027d22a7b21a810fda95804dc76bfae2816ad01581dec025948812f20da952806a7721a810118c6b96896d16e86ac3c44801cdddc5bc18a632b526098532804724032a580100cb96004ba84be5b2e1681165704a05a614ed02c11284327700a9620804ebd2d00061cd3ac8a07c07a1e9d49d7949f0ca3fa10c64121db46cc6d1bc86d4ec5f80077b0e3166322061c5db8187d4fd72b00dc9640437258a014ff0dc65280597a6c97eb4b07b25d02415051ae13b613988953b1e802cbae10c2416f91ae7b90a9721804ea65f2cca816e90a5004f4be418681a9104d141c9140210c4c1009843404df4a9c4e404bf1fe7790fc01215a629831a04056a2b3a6cb75a044d109001352f106180d0fa65280403ea59010ddb89fffad0c6417711e40f403b72d02410ed46b42f527310a040422097532805ccc2a5d4a01)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x492c4b469425884201ecb3109054e54bc28899804fb2eb0fe7f25e40fb5f43e30fda96804036a59010da96280436994a014eb37fecb4309072d3acec106aecb43190440c9b49b01826671ec8753905fd029c07b126c0c187701a804a1fc829404707f10a90a413dc87e32b05e98006088a0fecb68048edc5bc5ee5a27ff00db864043fae1a01060d836d94a013ec6a30618d6ac43b2064859df2e10c641cb8430904980985e9c989198186d007cc28980a300182b4e74df8c187f4e944e00fecb40532330fecb98057c5d9db8d9c43fadda017f93ab062b036e5960126b00e8735049ec03b20dc1404b96c74b048f13e09a94d1df88cae5b0cac1012f8031d0941ec7421904999debb1c84241438060fc0628061d0ae4372e5a0116e16d965b32b05c9007f84b91a70cc282060ad5d4dc8571c8c8811e804b600dcb8605ec470fecb78048843fb2ea015bf6252be7b367967543600ec87504182a065572069a9db86a06a76dda811f63ad7e776e6ea23a01fc12bd2c45fc400cb4350569b2d3b0ec16f9291c11a87d9272367b06394db138df887247a407f04ac5a44ae7a816d0dcb428043fb2d2013373291357fe00ec73504632a06084025509010954218059ac7c0c6fd67500b7422047892f0254842010128df99f952917c8372e16010dcb86804a8449002194c415f94a377d6036a54601 0x48f019a763f4bc06288ba02a04062eceb80062cd5bc1866062f8fa48d818e2572701bd22b7064a02b8bc88941c025948201065acdf01c9db58f52e96ac18a0fec4319045af69bb12c1cb43109041d6996d0ec1015a81a5ab162f430ac4b065b07243b2e1a01383b2dda01766061f50bd25a01fd423064115f8390384f062d9eb86a041891a21970cac17a60018fd0a30658509836e1960106d07ddaec86a05089c8418bb0158818a3060e1b988c8bb1ac1a36f1f7066810a4f8dde07d43f45d1f2ba570529741a040560062848c1f00fedc405a8c1835627065c4ba4a00986500418710e41f3099e1636d3bd52177a062c9ea81875222014f492e70818720c2d82e55cdcf5cec183d3006e86ea2c183c007095332064a5ce453f6573062bc18722a101db9395da74a04fe36bb2de81cb74219040536061e85e1ae03fb6a6012bf065d58dd8d402e195413f96f4b8642190418ab28cab6bb2e28130183295da84a04036a18816be7620fed86804186495d874a0426108201cb742090763b2de81014a8186b06081ab87e8966c5f2064f0ad3fb2d0e413aa3b400da9520438c3fb656010aad9ec86a0436590a013a41ba3ec73b1b8137fecb319049f214acc6c1014849b09a46bc2c81b9ff9c060d54670062f0c842841a97f8f9db88187a1ca90025949010965218042ea196d0ec10ba3a0072) (cond (Nat.blt j 13) 0x1a5d872a0406ee5e0063bcda9fd87dc18667e20bf0a27263ab27b6666ceb49bc03729481062bd98c3b29da01a74cb3b0542700a742080478818b83ed004320004cdcd8c7dea7fb5e812ada5d742a047fb5d3acec12770018fb1f973947e659842a0419ec7ec842b31b0479c7ecc016d018f8063d42cc1d98e8f3b31876fa3a10feda6804037298812a22bb4391f473437d33c063946d46d90f46f836f643716e00dc8640418e22bc17a47843a4662641792741f71c95bf280063d018f10af07200edcb30403fb2d416f4379061f89f8add0c47c1cc003fb7181062a4efbf7210e412b743b47317317406789f89eb85d58a610681165d32cec11a826d1f0841b30b056dd49d04281006b46c56d47b53b93888b46b818350169818e73300a5068061f0727672a74197606288edf73b2e28100dcb84048e41f019e246b4257ba7a613f1b6009742204bec36a50a01062529431a056bd39879c007f5a2062ccbe036a0411259e0036a5881015f41f418018ec3168018b1061d0fdd9985f41a819380fd0e6085281d81b4187e66e062bcbd4401df569c187dfecb419041ac057a57d062b99f41871063a4fd198c5e819c1e801d4c4c1181c8f3710691770653108043fb65a0100da8640496f500da96004056807707d0965318059a80061a4fb18edac49f05c48ed5b13895f4ea94a5cc68112d0018b5 0x120186e130cac1fec3209054a549cf845ecec80065b58a44a03acdc0ad8ecc290e067e419f70609ddacfc8ae0c26b7b57ab066ac193e4f00074211043c81832069e426084201258f4be8be6976e0a81a5db84a06976dd281b82c31b072e1086414ff0f6fec31090509cc428100193232a6ff16f0036ec064bd5a41e43f4380d9588019313766fe0ae37516e0a7edc431904ca119000770fb0be363066b9a88fec1b81bdd88f9cfa41a8036e988106a397f4dcc23241d5a00064f8b941a305fc065a03e42f01b01b5d80f9418ea47147d4a1473065907e07f41933371527430a06e10c4241843b10b047d12973cb1b040064857d076ed007543304196e6b61b25f67322fd1f02bcdcbeb4b057907fd8bc41e70819241e81ea001a22563853b41b058ac06e81b81b32be1b15e91b20648599958405f172d2b42fa2f83fe5e400192f5ee0ed0b06740693ed0600617343bb27d41c3b9062f9cb0de0af8bdd1edb60b0648ca08b84b815e48c83060c8c813cc688e94dd80064b17b43b02bc181cccee0aa1ff588cff0187b2793753a47bfa5d874a069b61d2810a5420804193c964cb3b04d958e5098c4281634963cb1b07fb2c42410179419265cdbc183122b2290cae17ec05e40649438c298db965dca8ebc18b439f3b127372214183022a5a700b731304fc97e4dac8f4ad8de9987b61d0e415f2)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x5298ea58e818bb005d44e03a03a41b95ec18ba2e284cb32a04192b338d87e32b05c86cc2c1067dc0672141a81af2064805c44d0ee41aa80dcb848043b2e12015295377ae0e347f7b632543b43d32b2ff96cb84a041acfacea9a9c0066b99b81985b44c0ed41a3e5c18f07b0064d9b8819f47966707fa0668d4d4ea8c8c7a189ca25494709642180459c5a05b86c32b061930cac10db8648040669066a418418eb6bd48193165166b7f55302fe622141a3777516812b3b0065f8e9478c495db84a04588d06b99f064915a54e43fae12010199819aa06699e063a1ae8f064b96399a1fc94b4bed7fc365886012a77e7065e8e84abce806fc4c5ccc1a79065d9636b624067ad8801a337715b006b8c5932e10824169b0648003b10d41564da5ec4b04036a14010fed858054fc4ce5b61d2811390d952180425908201d9eb76a043d97e6192ccac152c1f20da8648047c80065e5100cb83504192020192e5ed062e9c9819692568c4dc3e8dfc4e43594860172f4fe4aa0b97e30e013b13f0ec1fec43090418f13ae5b2066e400668b65fb12c14700d9721804197c3ab16a01bfc1a652418b306589485cc2c133612f06881dc95ec3c8ddcfe41f85632337475a6db85a0403710d41b85c32b04186f00197062c12b067f1db8fd4aec19fa738062b8406aa83b8dccae49b9ee1eb819614f3368367276 (cond (Nat.blt j 16) 0x112652e30021d504177800873030402dcc0c1064c01926377465190c020ff6273b90bb2e2064e8020552a067f42ac6c849cde03b259601064e0d943a819ae216430a0449908e5b210a8101e9d380dd0d8800611ad1703f533b00edcb1045f12b05e407c2906ac19e15733c5e0d84918522252b0603e83bc421b70b04192f0dcb74807fb2dc241066a45e00067a5aa0b174067e0de019bd06b89b0a01a71a01fb47f177065c068819a8064b0f90888bc85e19b40067a1a9ca173067dcddc1ae1681fc1b27064d4699afc884bc4217f1fa47e176065bc6859b05dc00688819ea6a607e06c9819346be2200d5b4933b4b73676441a553395dcb4a045fd1f1efd2d19b818f10659d7905187001a200679419e8066c55ac73394b5365067d0dd019b907c06c9019320076311046885943d5f84eb12c94c148802dd914106198ec819fa5948d9ac5ec18ee065905f1787b1fecec10d963180767b1da810019bf67e067b8db959419b306ae1107617d16072447d0f07bc3a70f17e446946b33932d0e01024262e63fa43518bf073ae3b92e80b32e9240067854a81d45f04fd2b88c53f0cfbb71cc24140ee00066f19ec19bf17a13d721391e83b43b9f851a0ca82f419eb36b3a45287b9562066c01ab507306bec1929006542005ac8ed4b90b8ceacecc2bc03b720c133a00b742504b8c342f09080022b 0x5be85ec5e87e5fb8006c0ef1f6574067dc1a85a8183d3939019ed570141963fecb30905af5d8025d08601219740a05b119e401f2068570067cc1985981839293808142f559019e956c0698419790eb066f46d4e998e019ef219430a0436a4860167a678dc8eb3b0419b4007b81915b019ef062162060d464bc0ce901b2d5702aa067955a039c1b6f065f5c8c855042811ae065e0006256a067b41807b05801833112e820688019e3566068ec19730a00e57e54fa1ee062b4bec0067895941b243c24fb79abc193800e80dfcbf419376b20019f6069987a46b1f567067a9d13d060c12d419ba56d06c88d56157755eb01e41f43881b6a065e1bf819b47701381b61394e957130015084013333ee097521804021d09c16e92c19770076211050e042f75ff064c8ea5ab5a9cc85c901a64517420a0429944201007886944d818294ae602ec19ad37e0a96518065b20ca816ff6a8064b419a3374ec8fb3b0419ba0019eb0721ab4be1be1a176512d12e514f019bf484c818254aa066bc1af700cb745055ac97a00b61dcc863e36e0128061911bc30800688419d3b8df801bb17e454e419bc3c4bc18224a73770b406b18197043842e96cb42a049421b30b04df4006c1a54b81b817b73f127128382c43802a8193f067a8b9c186f0019e4067f019f90b0067b84210904196b06a1a34b61b617973d125)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x10edb8580485780678772dd0e414a485b742a040067992e92881a7b002470118b14e818ef001a77060f15c49941924372001a6f1707654bc37106b9c991ae8183b5385360fea96804bcc0069f81aa206a841aa57607c7210c5273072e06ec10b1d8c1aab06b941abb066c5fcdfc4182300874030532f12fe00cba62043faa4a0172f52f5790cda92dd96756735331c2069bc1b6e6af32006301ce90fc8464001a7d069e5cec1a7c68d06a995dc00000fc152c00b6431041ba906ad1ff0be1fb0d7e442a73c6a772f776fed4319059c19b19b94b95a01871fedb40907fb6d0641462761166069a29b21d68172f33996db75a04cc83b658a0177a328001a74069cdcc818a7061b48ada1b800cb64404032dd10142100b843105c95bfd9f5173a06db1cc81a7a53f06ad3fb2d52417e17bb43a5620edca6804bb0032e98016fe0cce44f01a3e7263fb3230ec962804cbcc80ca5dc802419f976f7794a4721b40b051f03a98860137800ea964043b725a01562fed430905a8725f50ec10ec921804c008882001a63068a9c841a2e1e47a80fa0b50b107706ce81b5f90b80c20036a614152007442a2fd1743f16f000b74030402e100c106195c841aa34ec16d16e424421521840b041a2f0cb8528059b8afc85d4c2810050f31fa067c441f3fecb40905b9d9a5cf8a219730a0401e406d0ab4ef1bd1a1 0x41932063e036e10a0132518ca000e46ada5b842a04438c5696e50a81063e10a60c68100381aa41af700c8740045fc8421904556d6e9425b6e1281001bb40bc245742c31b07b70c42412065b106c9018f4a9db74a0400b8b9dc74a065b71d2812f620be49001bad0b500b984706e1370ec1b94dc3b056a4bc818ec96db74a069b6dd2810ed9658041b23edfcb9a072e590e41001af2061f01abf4797b006f91498b9549400ab061857b851000aa063f01aa0299cc193806beaa5f712c106197fb710e410edcba80407a72fb301b625a700ecb84056803b2e5a01fdcb4390772d0c641067c81a7e069e03aa59601062061acbb1998193f3a24fb42958406ad13e9d4acc6c16c3b2dd6010018fcdc87539041a7deafdc8a04007b063ac182500cb844055ec1880372d0c100db841041a1afedb43904bb0a8f2d3b4ec12a40679019b672bcb4d32b0402e108c1285c0756b06d881862062d81aa753b3ab1827784ed4ee001ab9073065c4edc18ff063dc1aaa63c2691764a0fed310905eaae0b4c6c1466a5cb82a0407714fb065b5ea41aa806cec187b57e72a5a04fa27406b95eb58b0a001afe3213cc895f5ca5cb49ccbb1eb0257f0658097a663506a8c0064cde84fd772cc4241001a7906ac41ac19ab06fb419fb2c01d50dc13ae00875310418edfed84390418e23b452f2fb19e81cb51c0553f) (cond (Nat.blt j 20) 0x41b6b378dc72109055c419cde55c01beb065065ec198013206afedc309065b71ca81721c30b0403a33c1af80b462f2e80aa6290b60acdcb4309041b291c1b620ec53a064b43b9bd8206cb419bd7e65a806ecc0eafdb8a042c36d3f4ec1dc87439041ae35a4c87d32b041bae00182962206bf418f1070ec3b2e16012e0072a01ab637b06bc0182a060f9fae196ccac152d2e006e9c1a7f0e0061e4187b0e10985108041bac5627e13a085b421a0466e40af3b706af7abf2e281cb4fd3b04006d8c18223755cc0a65ac2c46212ba07c5fb07e07f069c1eecc94183e0b42bb067c82ec183a6bd6e706ce41b7606cd43b2196016be060dc70ea865804df028def4ec807ff0fd5a906fb419fd065bc183707306cd81b69072066ac1b342e96ba06dcc025909011e25643211ff36e7270d4fedc31904ec4182501adc1b7006ff01d0196e62762506be81a28066f81824dc8643906a7b71e8106dcbf70c424107c6b83ab01fe03d9688032d0cc136a061e41c01be706f9419f50659c1963060bd5cc1b01ac1b6106a0668c1b2c6be2e1522470471060b43b699601061c93a41aa24e8243b72e60106d5e600dc8750403721cc1dc74219041932ba5c74b04cc96e03fae96010eb965804193506e94006cbc1b2e0ec6b506c8c032e0c4100cb73107fb71ce41fedc83905794d141bf70edba5804372e5601 0x1001bbb56a454bc4e4376142b33f372005dc1c77070b50061ec1bac065cc53a10eda96804186bedafb8b07b7f2ea813e906dd84181ae006598182d06e9c1bfa5ed5ef5ee001874173061dc1ba8065b57dcdd8dd4c9cddc1fcb0edcb88043ac3062c17acddc1ba51316b7fcb4309041b6b140061c45c0906da0193a471fcb431904c9ad0f0c6c1edfcb8a041cc1b67875dc3b041b7f27646bb43c10b041871fedc109040061b4196336b743a04a018a736e00186906ea81bab0ee114e84ec186c06ed01b7d0c1c243226630e536c060f57b03aa58a01064fc0066e1ecc2f0006ea01ba70619c594ee81c41f01ec1981b2f601c3506ba419b7064d41973062ec1b7806fb48e0182214193f3b8368061a419f306df168cf84277006c9dfa99c8fec2fc1f40164065f81ae8062e81bec63b0edb8680419651fa06606c941b21238738a95dc4b0583f60058419b30b706eb41ae5062dc19af070c42e16d4b06fed8e003b72d01065e82e467293a0101afe7bf3a406f982cf2dc842410b196db72a04013d1055ec96db32a042b8013b071cc19e937506ead6d82cc1be142a7ba06be403f20d41edbfc3b057a25f6cca8106c98076206be5ed81bbd09c801c6f06794dc56c8006cf04d8183876106be1ed41bbc0709019785ff00ed985041ab9062ad6a419a75620a7060e5ee840678c18c2bc3b71da01))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x41b3300cb323041b3663507a06ca01d41be000edc33041a81bfc3b17a27ac070ed75801e4071e81c760e00918818a347d209071281ac1a207a33b54730078c18fb52206ad418eb06ac41c83a41dd45401e2063901c7806fec18fc06b901ab406ac01ce807107606f06ef06063a256a192810780954208041924064c80063841bb7069941cbf071d419a9073cc1d6106ea41b7306dbc18a442a0bb5e757606281bc0a181d3a063e4a9d0ec21de8001be071d01c704770eda9580403f7290106900fedc7041b31067dd198eb0a90006fcc9006e418bb06fc0180e96dd30cac106543406de83b6a16016df9001b6073c0187f745c47901a81941bb0204bdb0a600c7303050870c2c1064aa1b710a81070ec06e506fa4276f348f4186b074070e001b10709c99d7bc1b2b063cc1b270600a1065864dc3b043b619601001bf406fc46b818b06168108c032e11814f100c8433041941d2206f841be5773066a019aa63d67d00eda9005406694eb919ceb51a034b2085a96f41b3306f8803af180007431306e190c64106aac1aa906ff65aa1d2810018a71a56310699c1bff76c066a41c3b52d2d9481b7f0eda8680456b513f3704c1bbb0fd25bbc1d03b618a01b31c30b0618acc6c1001ab0062d04d2a372de8100cb31304d95a874a043921d370ec1001ae7fcb743907f2cc4241060d1aa8df818ad (cond (Nat.blt j 23) 0x41ca84a906f4aa06cd81af473f4b4273081bf866c06f901bb273d0757f5001c70249c92cd2ac273c7f4071881965741aff72e00822c06ec01b2c069f81a7a065f819644a477d00b642204900cb645047002071d4011e8400ded80081c6e0019272250be3c1ba906c941a77069cc18702c9285fc4f4806acc1c3c141c7f4a00664a16634a3064f418f206affb7f2da810ed652805de81832742c30b043c800718c1c672210648cb101aaf070e01cad56506a941a73185ec2e870652ec073c5f88296dd30c2c13ec0f06ac56c060b41bea0639c3b6a1201002dc40eda9280418ec1819f71c19ed070c01afd06485080ec59d93f0ed000b5081805729066f81ae0071d801fb105069a41ced0a8069bc19bb72806ff41c7106abfb6bf22c100fc8750401f8081a660b106fc16bc28df842941aa6066d01c68007dc2c01ca90dc991e02886fc03b72901001c38070ec18f71f5069072ac2b81bed07f5395e7069ec1a803210d4146900c873104199567f096a8306c06bec1af70a506bd41c6d0a00775c07bb52606ca80063cc7c41a2167d0729c19eb2dc881ab7062d81b2f06c8c1c7f071ac1b3d06d841c2a46fb32c10b06ccb0c2c16b20a307cedfcb7a041f42942f83fa5960106f9c3b69da01401c69d370ec195a742a041b9d0b706c106b96ed74a041941c3e069e80063a479dbe99cc6101b35 0x16a32fb169320073d80065c41a01bf16ad6ac5bba5cb84a06e134cac1009b01cae065b81835547b1d9dbd81ca35c60619c306fb9cf41c346aa06789aa5b8047275a3061959fc026b072b4196d060d141eb7666f507288e356061a1cf0500db835041bec070c9aa019e06a76be09c95684186367d00183aecbfd3b05bed6e8ae40072a099c1969060c018386f81b96802a594016fd0fca65804e1e55fc76622d7385f367476473c27b6ff4ec1061dd8f56f19dc3b725601072dda8325b6cec1964db3b041bf70c9642804064196123f0cb86580418271c6f97d5cfc899cc44ac1c756be06fe1cf5cd43b729601069dc267067a67b66f06fcc1bbb6bb6ee1ad1af008f01a7600dc871041bb7061b84d01a7d066c7fb6cc241073802b01ce22ea86db72a040501c7e23806084a43b076e81be82c1caa76b7b97675fb072b8031d0c41206070841e418fc7387607684aa1ff069e41bb1069d41a716fe066b53881cbf13a1434eb73272e060b9adc03fb4cc1013a04d01a79060904dc1befc86d32b0407261b84e7001c78071d4c2327610dd957d52e018757634e1135068e818f7073e01bfa06fd82f818650767334e81fadc7fb3b05c906d93940308c1d8def44b01a2c06fe81bf8061bc1863070c93b82f01d00064c5fe01c6653606f8d9841c6463c7f673e001930071c4a7f7071941ca063c7b1)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x5f8140748c1ab906edc1d770e113d063c01cb30019b20ac072fc1ae02b0060c41d267e3076b01db24dcf028c1ce727829f84cc41b7606d981bb606fb97e58e01ce9265676a64cb3b043b721a010ea64280418e000ea76407f6cc4241fedb31907abf6de81a9edb7a054f00066a4a9c1cea0a326f060a01cfd15ed81d2b29ccce881e94b4bb01c2106b9772dc864106de01bf6061b54c4193900743110419bf074bc1cba1a84aa237072f81a23066f41cde906b48e99e81a449697218a810019a507f2a319cbc186c076781d7306e8c1af506bc418f0063b8032dd1c1066f0b4fa078068a81a241ba0795ff63f00cb96704032e99c10dcb948044b07a038dbf468c0073801e89f81c41867241d6e18da41aec063ac18e900cb845041aab0719c40edb848041ab6098cc4f0007527b7a84ee1280bf001d81cbc27a07414032e0cc106bac3b72d2011b17750638c6c01ac186106b9058c03b6e90152d0bb009d8183f074c9ba5f62d77723e2c1c30101da2694775075901bf806b801ab8067b1cf5ba96b5baf25b4cac1ecfdb9a04b940072d01cb6065d49cc183c707cd8a9dd08edd99884199a881caa0c036dcd41062959ada9506af45ac1a901c284c1bf01e27231e4001ac9c41cb4065cc1ca8181c2b0c7060e9a1f162877223976413e063474070e45b44bc1aab600372dc412bf6ae6ad6ab 0x1061a4790026194810ea6528041d3c1e8874db3b041c33001d2c30a0e22ea0e6076e02841ab806dd9d85d881b2c073f41d3a067b8fd1d8dec418655ef764061cc1cb27655ee075c16e419630729018bb0a377d5ba072e80143943800181ce8005073a401c388cac0181cf400b7641040142fc18620040be060fc00c1df9002077e8006784afc1d63062a02c81e8189dacee9d075edcc8e6ec23f1c47b6076b41bbd06ca41be906c8419f9067dde99cf5ad0996c874a069721ca8163532e5f4074c41a89001cfd066f81cff2bc11a06294b6737bd2a46e966a7c2bc1dc1b287bb6390a06346ef074c1ac0fd5ac419f43fc071b01bb64ddb48b81f1ce81a2e3f7068aa58f6c6c1fedb109040066ecae460628882395d9c1ee8a85eb1b99c765073c01bb1063b019f16ae6ad09ee1ec01f506f4622002c8ae019ba6c18a11db948e1666f7b92a07ab06ec019f06ad6ac0ab0731a507e06be9dfc3b299601763067c5cd44075cdca81cee0768c1b21db74219058d5bc58d81d2a5ed327db96439041880066d82b8ad12061f4366b7b527c1a12347af6306e1074e177603af076a00372dcc1381ba506bbc18aa07906bb41964067ac1a3126206bd5ea8ebdaa1de898d7a89900066d02b81cf541573e0a507491f95f8434317b356d09f8d4e03c43884a800ad2b10a43c27b20f543056c060c81d27) (cond (Nat.blt j 27) 0x41bb3070bf25f6cec17bb6b22f9072e98cc006812506b3290749d2a0bc41d252a5060060a0bf818b2318bc183c7361341b4064e8197e1d8dc206ec4d7ba073dc01230671240681203280628c1d630749929cbc0183b2dcd418b332468acb25f6d2c10748ca8de06098bf018b062c06997ee10c6414317b7073d018730c97528050bd8910c65cf6c6c106b001883fc1943ec18c3f8c8c183607485288bac1cff27f6818222f8062b0660bf9cb152ad00fedb5041ea463242d072abee10c241feb4309041d707797b1a97eb4b041ced621061b000f874bf83d81801d2f781831073f11f4b981cfa27a55ff44a46a43887ac1a2206e981c2207299ebc1cec2c192f525d36cec1c74db3b041cf62b5209b84070d18d6971d0a817790bb63a6f036736d96d842a05db80067edb2f9075dde94c9c1ce506788021d0941072f01caaed8fb3b04cd25b60ca8176a0019f71246287a10738404c3c01d252f4074dd60ed5019f806df1e9401d94841141cf14722bb073bc9bca7f22e8061f01a82e81c3d433066d819bc068ac1d73091811858c01a33331332003b4bc94068f8427c06094ccd9b89901a320c1a6233b76696db42a0403cbc01cee46f2b8073b09b077ef0b4069c1b941a2250038bbc3ac8077dd1073b51b8adc1ceb26b19fb8b90187806089f9803b6e1011ac07390ba4abc9b81ce8 0x4008416836d2f70040ae7721f6d2c10031c186100318183c00307f00336732f0030a5061840102901866005403aa5d6010033836a5d60100213c062ec0081daf002100139075063801878079f41db700b9652043078e80301f41d41e8cec4d41d0806f8c8cc79c5fc183c32322812910010b07c07533a1340731c01d50c4106ffc1bf5231061a9e91cc0c8489849ff71d0e41006075f4021d4d01005131062e80141d80321d0c100312e062e40081e27001bc4ac1c8cc04a44b01c01d2e074b018634af2ac2f8067060bcc9418b90622ba4dcf58d58d8187f1429c3dc02d0c4c1068fc263d069b41bb77e0073f4bf8187c63b4a7062a92a58c52a8006d12a12932e075c418030f537d00b4303041d2b4ac2f5074a4aa4190182c322062d9073663d42006f941d600049c1ac4a01a2e06e32c074a92acbd01d282a8063060acc8418b53dcd58cc1c64060fdce418b732878ad8187b6321371b7064f419a1298e84075f0325d0a01)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 28 700 29 CC8.ok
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
