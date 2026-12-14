import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,false)],[(564,true)],[(567,true)],[(1931,true)],[(3038,false)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004a4365cca010049c325cca01004942e5cca010048c2a5cca010031200030f50020f6003f83e4261cca010049436d0ca010048c32d0ca01004843250ca01003fc2e50ca01003f42a50ca01003ec2e10ca01003e42610ca01003dc31d0ca01003d42dd0ca01003cc29d0ca01003c425d0ca01003bc3190ca01003b42990ca01003ac3150ca01003a42d50ca010039c2950ca01002d02dc261d8601002d4261c8601002cc261c8201002fc150c820101200edcb60404003b72d0100e00edcb10403003b6e5c100a00edb9504006e00cba9504006c00cba910401003b6e1410000002fc100edb8304006500ba98504006300ba98304050032e1c0101200ba8730403402ea18c100d00cb7600404802e5d901001ac0361d881001a40321d8810019c0321d80100194400b876404006300000af0402e1d8810018002a1d80101e061009876404071f0098762040740261d58101b0098752040000005f0402ea50c1013008764604030029950c100a009654504020025950c1006009654104010021950c100000013c1007654104010021d8d8100000003c10087634040000001f040261c9810040097322040000009f0401d8c8c100800b4320040180290c8010040074324040000008f040150c80100c008321504028020c84c100800732110401800c841c10040032105040000007f0400c840c1 0x400f3dcb84090400fe1ffba984090401fdba974090400eb1b5edb83090400ebdcb83090400f61f7ba983090401afedb73090401f3ba97309040130fe8730904012e0bded8730904012cfc8730904012aec873090401a3edb43090401e7ba943090400b3ed843090400b1ed832090400b3cb832090400af179edb81090400afdcb81090400a9ed871090400a7ed831090400a9cb831090400b4a9831090400f2f8731090400f0e8731090400eec8731090400b176421090401fdfe321090401fbed321090401f9ec321090401f7eb321090401f5cb321090401f3f8321090401f1e8321090401efc83210904016d0feb76804016b0fdb7680401690ecb7680401670dcb76804006d0eda76804006b0fca7680400690eca7680400670dca7680400650dba7680401620dc97680401600db976804013e0cb976804013c0fa976804013a0da97680401380ca97680401710fe876804016f0fd876804016d0fc876804016b0ec87680401690dc87680400c3a80083ac01651240db87680401631220cb87680401612032a1da01004fc5883e61da01004f45803261da010030fc0030e80020e90030e00020e1004d84e42a61da01004d04dc261d960100212c004c44d0261d9201004bc4c8261d8a01004c0261d4a01003b826194a01004b0261d0a01004bc36dcca01004b432dcca01004ac329cca01) (cond (Nat.blt j 3) 0x4baffb6e0e4100887fb2e0e41007ffb72e0e41007ffb72a0e410089cb8fb6e60e4100897b2e60e4100893b6a60e410088b72a60e4100880c87aea60e41007f8bff2ea60e4100adffb6dce4100ad7b6e5ce4100be7aea5ce4100bdf2ea5ce41008d078ffb61ce41008cbfb21ce41008c3b721ce4100aa7fb6d8e4100a9fb6e58e41008a3b7218e4100a8ffb6d0e4100a87b6e50e4100b97aea50e4100b8f2ea50e41006bffb610e41006bc9e7b6e10e41006bf72e10e41006e8aeeea610e41009cfb6dd0e4100adeea5d0e410068fb61d0e4100aceea550e41006849affb6e0a4100687b72e0a41005f499ffb6e0641005f7fb2e0641005efb72e064100694987b6e606410068fb2e606410068b72a6064100680a87aea60641005bc8e7b6e10641005bf72e10641005ac8d7b6e0c641005af72e0c641005d89deea60c641008bfb6dcc641009ceea5cc641006c3fa1cc641006b84f7b61cc641006b3f21cc641006abb21cc6410088fb6d0c6410099eea50c641004cfb610c641009c8591d950c64100986ea5c8641005831d948641004afb610864100ab7fb0c864100aac7cfb6cc864100aa7fa0c864100a9c48fb60c864100a97f20c8641004847affb6e024100487fb2e0241003ffb72e0241004a4797b6e602410049fb2e602410049b72a6024100490897aea60241003cc6f7b6e10241 0x404a6658432a0400928c047a46d33f654732b0404a133d657432a040379873c41b040438a93b81b0400a7a73b81b040434a93b41b040432a94b31b04043f331654731b04032f652731b040330642731b040330627531a040329657431a04032c627431a040325657421a040474321b80b040472321980b04033d731840b04046e321840b040339731810b0402f9652730b0402fa642730b0402f5651730b0402f6641730b0402f6621730b0402ef652710b0402f2627430a04036b617430a0402e9657420a0404222e7657320a0402ea627410a0402e3657310a0402e6627310a0402bf657210a0402ba376fedb9890402b8fecb9890402b6edcb9890402b5feda9890402b3feca9890402b1edca9890400899802ae3af369edba9890402ac3adecba9890402aa3abdcba989040279363fedb849040279edcb8490402a333fedb98490402a1ecb98490402a0dca984904027e37feba984904027c37dcba9849040335edb9749040379cba9749040267331edb8549040274375ba9854904027632dedb7549040274ecb7549040272ec97549040270cb9754904026e36bba9754904026cfe8754904026a235ed87549040268fc87549040266ec87549040370edc654904036e2f9edb654904036cecb654904036adca6549040368cba6549040366ec96549040364cb96549040362fe86549040221)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1015dea56e12c1011e079a9d6e12c1011da5d6e12c101682996e12c1015fa596e12c1015f2596dd2c1015e996e5d281014f29ae1d281014ea5ae1d281014e296e1d281014da56e1d281015c196a5d281010e95b996a1d281015d15b19661d281011eba1ff8ec1011e361ff8ec1011db21ff8ec1013bfb6fe0ec1010a663fb4e81010853af6e3b0ec1010baa63b0ec1011b321fb0ec1013976e7a0ec10138f6dfa0ec1005e2e9fa0ec100fd52ff6e390ec1012f76df90ec101180fbf61f90ec1010fa1fb20e8100fd72636cec1005b2e9f20ec100fe2a6310ec1013dea5ee0ec1013d6a56e0ec1013cea52e0ec10058a9d2e0ec1013f9952e0ec1013b6a5ed0ec1013aea56d0ec1013e195260ec1013d99525cec100ed51ff6e38cac1011f76df8cac100ebf61f8cac100eb76138cac1004bf1b6e8a81014831b50ca81004aae9f20ac1012deea70cac1013eae710ca81013e2a710ca810048a9d2e0ac1012bea5eccac1012b6a52ccac1011fa5ae1ca81011f296e1ca81011ea56e1ca81011e292e1ca810128ea6e14a81003ca9ee10a81011fea6e0ca81003ba9ee0ca81012de5adcca81012d696dcca81012ce56dcca81012c596dcca81012e11cea6d0ca81012da9ad0ca81012d25ad0ca81012ca56d0ca810129d969cca81012819661ca810128d965cca81012a99650ca81012a1d610ca81 0x45a0029509010a542180429484201421730b040579dcbfe8b04057ddc9fe8b0405a1db9fe8b04057fcb9fe8b04057eca9fe8b04056d637edbfc8b04056bdbfec8a040578a9fec8a040576a9fdc8a040567dcbec8b04057162ddb9ec8b040570da9ec8b04056e66fba9ec8b040627edbf87b040625db9e87b040669ba9e87b040667ba9c87b040679edf876a040677caf876a040675dce876a0406735f9dbe876a040671cbe876a04066fdae876a04066dcae876a04066bbae876a040669d9e876a040667c9e876a040665b9e876a040621cbdb76a040661cbd876a04063fcad876a04063dc9d876a0405f9b9cb76a040639bac876a040637b9c876a0400d4f42a58ca01018cd7c97fea6e1da81009bf1b6e9681017b97eea6e1d681017b29ae1d681017aa5ae1d6810139f2e3f92c1016b7b6fe12c10138f2e3b52c1012fd6a76e3b12c101397263ad2c1012e761fad2c10168f6e7a12c1016876dfa12c1008dae9fa12c1012ef2636d2c1017c3197612c1017ba997612c1017b31975d2c1017aa9975d2c1008af176e928101799976a528101791976dd281017899769d281016c6ea7212c100882e9f212c1012c2dd7212c1016ead97212c1016e2997212c1016da597212c1016d1972e5281016c9972a5281016c1972dd281016b99729d281016b19725d281016a99721d281015e6a5ee12c1) (cond (Nat.blt j 7) 0x41d948c04a2eb97439057e72bfae68100be01a41a81a0eacc2fa5bb06652b42d0b30c3fae96011f0241b0bc01c03a91b81c8f6002f60fd5634e306b1f93241eb00ca64404329906014cd80c9831504201054210804329086011765a4ba4e32b04012e12c2ef66b4600cb965804185c0a94235217c181e3a10cba65804bbc1fe96e59281ca9d87b072e761ec1661a5b974a04025d0c41743980b050f88062005420204cb14990c281642980b04021cc0c10ca642805496992e0ec10296e50a81285b74e83b05394ba5b832a04ccd4890a60c28100aec36dd0a01c5db74a05d0a602c10c5420804027b43b1eba5b742a052f1d260ca8100d88acc3c83c0d99b6403f2e9014c394f0ca650805300ca65404ca0ac832950a011c6a032a5960106dcafdb9a07fa1d0e413fd0ab00b9652043f6d960100ce15b8aad0b912a017a212f0ef8fb194a602c1659832a056803294820106326bfe83209046e803330e356936f2c5c43a50958b89fcd84cf432a58a010fdb968065add4a8100cbc2fc61c846f37749794394c34e0ca652804e1a000ca964041e509ccec03e1d1413989fe10c424100ca97dc2e83f6e9a010fdba58043f2a5a013356223f71650fca658042a80361cd4146536d5bb20299482010a65218042a594a01527310a045cd3dcfec0210c4c1527431a04026f43e4be27127f3f85b8 0x107d06d217430a05981d660ca810a972180765f8cac1c6d975a0403a73e00a7532807ae94864113706b00a7526042a5d4a0106406bed9753904190194000c6524041c41a019800cba51804780029d44810c651080545d0c28101bdc6e90a44a4bc1ef09f1f801c13e89a89a09881cc32e98a0107176600a9622056c94dbae9d0e410610ed16d2750b2743981b07b65d0e410612032e94a011b600a9522043194820106352a430a054a60c681ba4e83b045013b88e13cae97a12c100e8435055d3fa0c42410b9749831a058a60c6810a7420804029d09010a7410807fa108241fe84109057232b65d681759842a0429d486011c29c8420121ca60c681c6d972a0403c03294901215430a04328842010c62108068ae106812ba01ad05dc399df4d4b71ff2394e16390f5e874319058c0150c42017578c8cc1b11ec32a54a0100ca954054a5cc681065210804319486010ca5218046b45c696e10a81d84fe3b04ab578406a916c32f0087431052ac500a9652047e0bf8c887e83fae9a0126146f0feb968051988989f828d06ed0a56220e600ca0ca8eedc0b20780790ca6518041e500914644830e600ca17f4c0b81ff1020e5241ec01646240782fc659830a049ad59c016232356a4ea26443e5286220762b2659742a05965c8681742831b04f2f5721830b0405f519412b6750db965806e5fa0ec1))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x142b0f81ba622fe4310907fad0c6417b109731080538cdddc9407a12644fc26876a6741b0062cd485cc2c14726b76a90a952180513a07e57e33ba007210105a9421b876b5ab710901d83c99ec18deb12ec077d42126037e3b47e11ac62a67000742100401d084812c021d05412a32ff2fd3b717112213212e5397ec2f334ecad964a04801ca5de0ff08ec5a994af5c5fc032e98814fe22e5364b800a9656046959a57a4bfde902a550a0162245689d88be8bd0bb82a5942011a60feb958051cd09df8d9f07429649832a04494315086014636a8c5d964a042a588601d96e32b0402307a70a96428042990860100a642407b6590e411a30c521080429884201c5d962a0428404e072e008743204fa80361d1411736602407621344790ba72d168060bd2b425230bd2b35670bb2c06f222472c060b92b05cc182a16700fdb8504ce5df09a41a9dd9dd095634caccaacaa46845fc2f1b8daf468cabdac403f29901060ca7d84b043f194a010b463a5bac6db95a0549d0c2811700a95208042b6e578cac1670007eceedd997ed1ed1e48dc2cdaec4e88852bcedc25d4ca01097520804025d4881753840b04290362d3a532b158a54c281010a14a10c2810ca6208069ae14a81007c5d89d90580c9d4c49eca849fc9dc2a82a5df88affa10c241fe8431904193a13f8ec1074310804f98f916d418cf347 0x42a0014c40813fd3f30975108059c001d484416a71c32a54201175009750204025d4801758310a048d71b61d68113301ec18bcdac5bc03ae114107d01eb8b85285ff9e855d43a0187477b23000feb850419295d9b99b19f99989d018f77f43f8063d032a4ca01060e05aca060c8d9725fad2c166000b843704416a2e13e7753841b04254c4201000261480146b0bb128214a1042814a3feb41090402b67f3776225062f05b3b5d0c6415f52f92f733d0feda680448c5876a7a1ec1529310a07176a52814786696f3529430a05d0e042c101fad1bcab91c51fc61641e400c9656057b432550a0133409db07818e119007e846c47c0087313058c09fb7194864100ca656053f18905fd94a606c17bf00a9650045ec7c72bfb668126fed973190466e66041a50ca64080468d926042814ab0701ad01191fd8cc6d974a043ac07b94ef0065213051bd184e525cee06c1a62b81b05498c42811b7a52b81b04036e94810feda58048f04178a6b974a045e03894990c681010d802990941271769928117e01eb09c90cc9983298ca01333331c5d874a046fc6905940315090117a6675eb1663250657a716f460478731980b05ce604281426310a05ab298ee06c101e9d0ac9a86d99e97e8cc0713a43d70277432c32a322506e45f84bc4fd29d0ed599fe4c81ac1b01485dbcd9d7e761ff92c15b227c063) (cond (Nat.blt j 11) 0x1c5d974a04aac8882f06db65fa0ec100cf94848d5a989c87f93d8881199e980060a93f8182b5ac33d061e96c49b04ec3d03b08b4cc4cbc1f81b1f00ba971048cd42700659080b3a97310905ba54f1581e8d1ccbbdcdddec18b43e13e3c5db94a0418ad1e7942b81b061d0c4241529431a0432a50a0146200cd5694182534193d5e95245262783096753e33bb3bd00dba620418a71e10a126a1e3529741a042850ef1b6a568100cb83505cdc68372cc4241741830b054a5042811fd4fb07e0001d484c1061dd3a0b33e330eb43109046e10f46e8032a0ca96480419312681320c9752804025d49011b4097210804eb99a0cd0cc050e0ed431090725f90ec1468629731a046ac0060fc6e13edca10c6811a9c6d872a0404e02ff4bf1ef2f3060ddefdbdd7ed5f59ec2c8186a4f063f26e0cb652804984ea0eb8eb16f8ef04e4036e5801165742981b043fb65a011068c4f10fcce5800d843705af1d811e1d4a0c6c117a13717b13817c00be05855d818636383a25f46f062a731a045bdcfdcf403610d41ca7d83b04518329d0a01060ed0890c6602c126501efdf80bc95988843c02a4b993065261235157b95c19b87a50a0183d3b017e6326ac13d37cca9d84b04cbc1862060e05803c418210ca7528049803cd2e50e60428173100bb92b88f418f4062d83fb5da017ad5a10f43401d4c4c1 0x1ca9d83b05f9803a9627063d1ba50cda94be02b0bb12fd0e59a519c2b42bc223a2293e70b423d7e37737fd1bf1e21f51e11be1e00189818f36e84327a0067dc8b8a8df8818f90b81a8063bc2e42d8be803a7567061dc19f60619c1fd8ec19af066806b80261508162e2dbb9ea10b001d50c4156800cb84505e89b996947521740b05486102c13c8a018a84fe22fdcb4309046ac32a486014b4219530a0400975218048b94e42e8037c062e54f4ac10f81d019a4064bc1836060f019eb37000987410418ee06398ac4191aeccbd08c8a032a546012019bf0f11c6748e8ad459de891991f08e5d0a0c2c17ef73f234c65d32b069974cac11bc0e4519420a043913a039805e52b82264230640620e30e2018a05f44c888de80037353406b065edaccfec880a9c183306789ef5eedee52a51ec1f818ec52b3b168890015084811f872e50842417a9700060f4183e531062b4dc17909fc5b849cd902c49803fd42200952108045954c8025509011202246ae3f62422656b62a252622e4762306f40178418a5060b59a5ba4260c42016f2090a8d27d2b75a90e80e900196252e4790097646041bc6d590a606c165a742a04190c420126723c2680149cd983e14a48d8192e07a33a2418266626e2141af175d0a81d74e83b05cb06e89fc2fc4b8abd6943807986c31765ca81001822061e90802a5d0a01)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x100cb324043f714a0137300cb52005486e02c1001a71532062f12b8196b65b832a065ae0ca8136e00cb96204a949943b80b041961dc9e84b048bba10c4241062f89065bcdb92888e8066b063e0fec18e9064e018e800dcba605bb999cca5bb19c802a60cc1062e4032a588133c0f032c1f6354811f83f725a01067fd2e54b529c192b5af065a91ff727a1ec13392a300e873507a1d0c24127f32a4a22a01352ac06188ab49f8a8c3f7196012a346f061cdcb55cc8650c2810730018bf062f96c8197a065e03fb716010fedc68043fb726010fedca805984bf07ac03f72d811b212d1a33be3e23e00fec968041f01a3a068e0195f8db9d9a4b897a8192317e0635ae2e5dca943905f2bf2a533500ca652045943fb1960134c323096ec6d06d45e46d8bf8ec80062d16a029c18ff1282e747d1712fd0087425061d084241feb973904eb86c4319086010a94218071bae52810fd96580428652e0ca81d97fe3b05f9018322a11f61f5015f81a2a7fb2fa07f07e13e1aa064c8182f2be2bd0019b357d0649dbf16ec1cc0261d0012b62f137b1090cb642807176d92812b72e40019af063d41bcb986916ccae047be2b7421830b0579a9ae10a81240a6b832a04ad4720006881fc5fbe5d2e0ec1061b32e760ec1a6b932a0592e4ca810ca621804ab88590c2812ae00eb1aa098d96a4ca812e6 0x1674480254848195c742a040065f01970661066912816710f9166332b0ad0767b4069b01901b9b9c193a7720ef55fd8299f0aa402a594601373289ba97258a810cdb8fd0d229007642104626f0019fb47c0076211041a7be872109043b8021d09c1964b83b04021908c12690019b36370a2962b81b041d801948441063d0fa8d92971d0a81e8742190405a7629067b8191d00196047019ba1adc192a4fc0760656e42374fe066066e53310b9cb9f99d88f3bf3be3bd5324e852000e8745041e432e58a010819e15c19a21671f23e03be073011b4196900b983304eed6894b970792ac01aed1ac03f72d010fdcba804ec8ec5cbd18dddc03f721013f0064b003ea59013ba0fa6528040065fc19356256264650730fdc628043718ca01069603f72960161cd1ae9ad9aa40372d94176f066a88a018fb06894032d888100cb6520538fb7210e414ec0fdc768055b42994ca0100c653104f32b20ea8ea4029949013a74b223106400c9622044066b019a6edc97490771fa12c1065ac90019b30a5a5c974a0480601332e00628cb8407aa5f75beedc743907b72dce4165c742a052bdd0ae06c101a9d9d818e94bb065e1e95c87b725ce411b24b012707d37e3a04c0063f50b5a9530fdca6805a807cd2e80372e1417394af6724a56fd7fd628621b80b047e49062ab72fa0ec1dc5e83b05972cca81) (cond (Nat.blt j 15) 0x5da9d2e7066fd38d2fc185373a1419a75fb2dd0e416a665b742a072dfa0ec13bc370013dd3e584683b042d7666402ea5801651f9aed6ec87439053c43fb2ea014bc68c6e92e861b9cad419b806b803fb1da0100b9633042a594e0100b6531041ab87e4061a3f72d4e415c5801e81a68a6c974a0470fb0e10dc9658052ec3fb2560106906e95b832a071d3a0ec1062d00068a13ad2b5ab8988186f1018bd0618511c19f92bd481d01a621a5a6cb74a05d0ee06c10019720dcb65807b2dcc6416700019e94e36a6069062dc183b2d80b6067ce972dd2812d62790138da91384de803fb70013f672f0dca658043ea5960146600a965404aa15ed5dcac4700ec873052912e83fb29601329721d281062b81832dcbe87b04d4303819e92706ae731b80b040067d99e92e403b21dc100e87330438c03b1cdc111aa4e981936064b8215ea10b82dc18e42a56e5012d52c6e5b0cac1063a0a8db8c00619c18614af42b0dcb9580400e10804b04ae6710b606f0667246f7060981b0546e115c95a8e9029508201424963b81b05598a81a8498c18fc00197d4ab4ad66e06306976b0b306c72100cba5205d3ff47e00cb65604285efc1a7706f66e0797230a027253927327446906085df42e0cd8c00cb96007b7258e4100c9653043f72560124032e540146552e0ec100a9624049cccc09063c8dd02a484201 0x108546f2819e40c006ba1ce17ed38cecd39c000ecb9504183b4c1a29061adaa41af0635ec97439045fd1ac772a2704e01393f83690018696a706ddfb2e55241632068a036e54a01ecb9749072e7a1ec1ecb9739041abf3f77243f84ba066e8fec0569068ec1b3972b56b0bb0aa061f555fb060d402e594c157200cb843041965063a418a97e10fecb9804182a724067c9a0dcb6280403b2e1417f400b86220418210b753280529402dd4881068b4aa0db42a5882013310dc962804372d4a0100dc84507723f92c162b530a058a10c681cb5e43b07f710c6412f4965c43b04194c4201014d5be01b27537061a41801afd0a70763ee0790b94a646b0786fa7a44bd077075061068854c54cc18961e64274ac7322f6413f41ec7064a418a7060a41f5cd25d2e0ac107312200b742505d2e0ca8113f00b76260419b306512a12b32296cb32a0406f25314f3067cc1cc780bc129908436a596010b23e7066e80372e58107e0690616b765b421a053e95dafec9a0403fa0d410fda65804197f4efcb4e32b04ace9772d281001a65134874eb3b050f61d38cac10669819a047e065e8372cca01074dc8fe3b05800cb83104006899488b0634a84716e5060313f0d4fe06418eb50e02c51e829819ac0710dcb94804bcc600b964104695b742a0592beecb643904aa404fd19e4a346c6e06c74f720ed1c431)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x196c874a04006af018367a75e65357a947d6418f40f0129067e8197a00dc985041aef67b7b60f706cf0567f52e561dbfec9a05aa3b2590e413b57b64b37f2068dcecb25b8cac101e894d54d94dd4e006456a25c3ac03fb2d010fecb6804186006ca4f2070e8ec8431905e803015a15813f00060ac183d06c9818fb06cb81861069dd58418776adec84309041bb506b801994b018a046a5223ef068c94d8fc41a72b97c32b04000c87450403fb218100fec8404186f67dfc8743907f210c241fc84319041ab87755244623e7068981b33c87e32b04006080183206bec18b0069e96a95a0036e99010dba658053d919bf7210e4166b621b97c84b0436d94a010698d399cfd49c19736a3019b037fc060984141af5063a98e10524084f138018603bc581ba501da41ae30dcb96805fe8372e9a010608c1af20639d8d5716c061fdaf41b2206c90372e960106eb1706480197c068c15994e95a036d8ca0106aed1f82fdf0b400b96220484303371d3c85ac4065cb5e84b072d7a0ec13b33f84283fa3790002e5488152b731a04fc0298fd404b97280659829403af3e8cb7e84b041aeb01fdc1ae6062ed8a4b063d4963d06dfc1a311990e606c106bc43068f14b8eb0c9325fa12c1001828062e04a908c5f41aeb73b5fe4e506ac0ed93a3b25cc641004068b018267f206b8418b6061b9ab01af3422 0x15a4067b11909dcbe84b041b7806dcb6a7a12c1431b80b04df15fd9bd5f007ee06ca81afe17e16d0e45c89019200629818755a60669078c1b776b806ba08c148878402e604c17630a1468975b83b049881c326ee6b428e98606dfdac802e5d14146957d32043d943b81b065cae06c10b106db03725ca0122c01fa189cad8186e06b84197d063e419f973527653d5e516d0dc6528041b346a46a613e743b80b047d874b14ab2e5245b1cb484b4323191ccff19ec02994981001aff1b873906e801ba86e52837e653e7bb272067adcaf25fa0ec106b89b807b8186f1621665e8018852c52c95bd9dc3fb29a0115cb89bda81afb72ba1ec1ca9e87b04372a5a01001b6506dbc1b6d6a206af0186906abb29fa12c147042c5384300d0c8006cdc1b632265301ac53706db5ef50ae5ee0ca8167f4a943042e00186806cd5ee57e1d13706a881c594af17a56752f4bd06b7bb1324ae4c1ae25f206c1230730a60fd5ba2243d4b88955c84a8e005421604857b259064111399fc401908401069d43c0f901a6996c832a043c405f31a51a2520569267e84210904f865b210a81017c01b6f0a964180539401d904410a5410807a1d0424101eb01aef5eb7ae47627a37617a245bcef407ab5e85ea5396a413c0deec1978068e15903f04ec9631904eecdf807a95e853d53c06bc8853e067d81a3a5623ba0fa) (cond (Nat.blt j 19) 0x4183b5d8061acfc419fe7a4463060f5e06c90ca4ba58b8706ec81b3833a00b9733072e5cc641cb74219046c81a210ecb958076bb2e6811f13fe06fc89001bb1060d01835674063919c98d114818653eb067e1df90f4021cc541060d9777b060ac5914e0f84ff0fec806acc020c40c100871030418a24750d3f4b1edcb96319046fc0062fcfdc1af9068af2dd0c64106fae976dd281727067dc67f56691bc00182c06ea418bc66a3f4060f4f8c19f0060bc906bd994ae06c11be1a500653130461b966606ae8400543130721d0c64106f95c880060a199d3ccc86952e0ec11ef1b84383fb001ba20609598c18266651b800653240402594c41060d0ee819e776d42c06099bfc6fe54ae06c106efd19a976d928153d3e7cb6420904ca72dcc42414313ea964b73b0407fe06ce41b3863d062b4bb1030b06fa018a45b5066cc1af74402ea04c114ed8182d652a81b04ef95bc4b14bc19e93bf0ae3e0062a01b730dca62804ea05c0f8c0372948101fe41b346382c6061fc1af2064a87b419ae1d6c018b0068a8b9c1b605a7064901c3e6fa6e876edcbe86b05afc7a8ce818f710a995b57d45f5206d95ad45bd32284e34bd2f717e73f4e63350da9528050b4e907f4e8db90036e980101fd0700fedc40418ab6bd46e06494187a06bb4806df019a900fedc6056a81a2406e95ae0806da81af04703b6 0x41bfb17b0db932805a813c458990da6528058d1aad0d91c2e4f106c1b93c81b06976e5281edc810906e5320ec1433434070d540d95c006ff9b8418a10b40a5647069bda858c10e01a697f706995e8c18a606cc55b41e81c34184e8f941a819734cf9c1bf906fcd3a01967767d97ec4b044e90914543a65b43b05562c06f95600187e2a31a7c87531905b8c06bc77e76c068f1bb1080644186c063dc5ec006fe01ba8061edaed8a90c81a637f1068fc1be3073941965098532805df0fed306df01ba27ba66a06ca0187f00c8531055c55955901c2c1c9f8689d9dafffb14c641068e1ba0ff0ff4021d04c13018f2538410a045d418660975308055bae5fb16c101acc1bef622007653106596e0ec1a65b83b044a55a57f72e5d0641b97ec4b07fb10c641fec4109061d710ec1527410a041bb00018696a7061a81b7606f981f0198186c069a4187a067420068c41a2d7b34721c1a3706bdcfa803fb214106dc18e18d00321ccc1572fec73190420708d4c9d814c407bb22156a470b9ec76a0400618c1be006ef5a8c18f30619018743fa0689c18660600670766630ff281c6906ee41b3d06cec18e8069dc19fb62f4363fd066bffb20c6415395b90f51bc67c0ecba58047006543105bb64c83b047c436d90a010629d0cd0cad8f206c1fec810904006ccc19f306fe149d5d1398006edc183a678)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x101ca01bf63c3b03ec19674e41e714036e11410699dcdc1c7208431080419a007a06af01bbe062dae5f10ec117e01c9018e4065d0b4e007c673074a83a03dc1c6d7ae7b453f17d43943a0a75108050ec606eef2e5c8641b97c83b04267166e7af3ee17b46e068841a293b606efc281abc006ee019b243b53e1b2060a32e550e4106a8d6ad9c006fe062f9ea14e41c670a73108059b01ba7067cdaa418333b207607c5a906086dd720ec10074313054b45d41c6a7a9733668119ac06fa070dc1c99a42f81ba40ed0e847106a881830141aee069c819746a6071941a26073068ebfb210e4106f8c1aa776b6b96ad16f070bdeb52b16954ad591cbc1c6a071a01c3e7697311730709436dd4a017a6b73c81b0599154fa429001c336f606e66546d069f8182c071cdee01cfc0ba0e90e406eb9c06a91606f80d1418f7b973109041af1edc8409041c2c7a477a6ac16d0719c5bae57212c13bc7a11a53bd3526b7411f006f2062c83942d81a99841baa06fe81cfc065f190e1481bbcfdc85390434f81cad86e8216a07a070a5aa45adbdddfd0d81a7101e81be01a70435001c2c06de4032e5c41465069c819a2b97c85b041c25166973c41b05101bac1c280709dba42f82e51881ba32c1bb5edc8319042b81890069e1aa98e41a72060801c67069b9eb190a8682fc58cfb81cee5720ec13ef074801c21 0x1068841a230e00a00725818291f2075fc18210738818274661f34e609c9c1c3716406a858a0006a90281cc07b418360019377770679c3bdb981d7d16a13b071fc1da1067fc1a210be07e07051ffc1ce0069b5c8c18ad0f007f073d17f55b83588420133d00d65240418234621ef4e23df94e7e15e352a731a0769fa0ec15e45e900193377206788de45d819bd00eca4405083fb10864100ca423041dad0dca32804183006fe003210cc100ca43104187200cb43104c4403b2110152a431a04187f0e20dba528041ce5ba5c84b0478418f553e5ed3a35782f90c1b3b6fb0b97428059841cb56b877e06f001bfd1f70615f4001c32072841924781b6006b901aa4774531840b0402150c415f8072b4e3419e4066f06f0c071e97c419f61f4569186ed646009a6b4571071a14e55b17a19062b0310f9003d0062aee5710ec1063b836e486010a95318054d5d88f815a00066b5cf4d905841be77650689ce2959c372e4a01293d8b062a2dd710ec1063ae596d0ec1063529216530a0418352b792b731a0400669dcdc1ca2066c41bef00fec450403fb10c133c13921cf5d4a106c117f10c42414eddb4310906a5f10ec1060ac18e156f520126064980071b5cc17988064a65ae14a814fe001d23071e419a806f9819b01a81a70db9628049009862207b10c4241fec4309054a10c6811ee5af538520) (cond (Nat.blt j 23) 0x17221a4475009742206a5fb0ec1062ed3401bb75514a5071f529889c9943840065cc1c6a65184fb91c90fc9902d03818e0dd721d0c241071ec0065c419707b0104a1bfc68c5d01cb8076e81a38068e83dc2dc2a41b41860073e41872070e90fc1ba406ca01aa673c0b800ec84704182136176f7632250618c18234b426922c0996aa073f9c85f9c2e001270669c562612d6241018a46b600196d7ad1256fc1a0171072d41db7068d41a370f40b40a606a060f41cf6061bd006698222a0a12677391260b56e306085db488c0065b4196c7ac17f1701246fb072d01db6068d01a360f30b30a5069073d4186e070d90ed2a8406c901aa273806ac18904942d04adb8988add320ec176b221060fdffd2c0995acd8adcc681062800065a5ea4196a0b04a717c438685b4485be01cb1076cc1a31068cc3c02881981839222073c8186b076bc1c33178177071842f029510a943fb25ce4100ec43505bd18a5d068100ec94407fb0c4241874c31b04032508c1071b036e50a011f5edc830906e530c6c10ad47123147200193f064f9df85885c45b43d9bb41ca6076a01a26068a03942941ddb060b87d403b2d10142c38032d08c1076e09e01da2060902a54ca011f4060956d81ce4060f4a072141c330609c3362227572cb9743905880ed90e81f109c8b00064e5de419e913d0f16e816c072841da3 0x1fe8421904fc0a0728a5d320ec10019ab77606b801b623c6f5ae9d813bdbddbb41810a60c68116801f9819a97e807494d1f206af86eddd01af430a16106be85a402550c41063f41aff5b13696fe321201e2c53e0c1beb6e60818a16bd6fd5b37a777b6e06f5067f819e26ed11ba9cf400669c6e5dc84fcb73a33873b22673c067bc1cf00dbf1e980066981abb063ec6e1dc44f81af1286d0681ba9ce9cec19b809e95bec7f80074841a3e074bddc03b059c59bfb20c2416e242d067cadb210a810db6218040073f419a11b3139141b6413f63617b1623ec7347357a0736163070c807bf068bd1d19ac010c408106d8818f41f26751792312397b8001a2c068b46c1da44d81ae9068dc1d2806cd41bb1086ac1b795ef7f3074893ac1e2c66d066818a038c1b6b7714a2071dc58c187b068908e08c1edc07bc065f06bc6804d01ce472b07798187e069981a641230e30b507907494186c2350f210c42413e04a4074b88c01c7306ebdfc53a41d2000197a7ba065ec5f84c9ca46b41ce2077901a62069904843842cc1dc186a2330748c187c077811a46a0b071c82b818660623a17272666b6256c52e02e8467cc87420907f20c4241071f80065ddedc5ec4bdc986a81cbf077841a3f069843f82f82c01d01867230201c6f0618df263782acdf86941dbd061e41d20196b924b50ea65280403aa5901))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x41a26642b81b05e996dbfadcc6411f1075a76a7adec15b90019f0060bc8886a021fe1fd06b95d941833063c57e1bd018eb3770639d8840060b08841b607ba1a7081ce87227e206ac818f0764076840067b81aa7075e01b6d2207b913506ce41ba50721fb069d15062eca9df94187d063ac26fd6bd5324e6001a7c06a981d771ff7b81341fa069cc1b6c5018ba2a6061f01d7d070801b387e4063a9c9c187a075cc1b2206e90c53178029d08810dba428045068749830a051cc869d0281bac842a04d001a7672e9320ec1072ec8690c281edc9439049bac942a040067881a7106fd41a20069ec1d6c1f47ad1291ef069a01b612418af27b061c41d7206cb5ee418bf061bc1988ac1af7065063079b01ceb17a46038025d09c172e721980b041e66dc83209041be6fec82190530658c1cb300a721204a0dba21806eb24ca8101fdc19ba069a419b97f97888c1aef1ec7a506c95d1e706981b0728c1a3e17206cac1bed5e126c3be76707f7f3066f05e52075d818b36ef72f7b97ad074bdbc96b1bcc1b31077d90067e0a438009642705886602c15c2071e5cc9c94de419f20019b9076a41a63072a01a3d06bb29d320ec12c29d08601072a9c881bbc063a3727a0ec165b932a06db24ca8132b0019b306f91bac1a6a074ec78ddf03e05a46f819e3421980b0596e50a813282d188e36db250a81437 0x42069bd398d859840068c82d9d85f9d18a975d0a815305f95be00186f7be068c81e2d074dc184182f262073dc03fb2d4123c073e01be4061733061981d7c33f66009c00186d075c41a2e2601e67d063f3f10b23af62c33e508ec182b4a97e2081cf7070fc1b3f341a6a3a1076941c355bb4655f638f001deb061b01d70068b58f8fc08fc795e4d2a1f842c4eb98acf067d18d402e551414a627d27e00a964404cec8e01828060a81b76074d08e7fb2dce411f55f22292cf060cce1d92e0ca8164c832a041c6b064d4d914e5ca81c2b072ec2a50420194b721a06dd30cac1066803001a240618d8b41a7c3a562c066070ac2e4193995db74a04006185be08d08bddd41aae3a10a63a36207ff501cf9070cc1b33068f8c375069c01c2943939932cca8132977192810608d7a000758819ff060f98c0f89bd48c48b1dc81aab37e45c8c182c32f15ff81cf600db952047a0eb18a03fb65601070b01b2c06ec0e881826075a8a068e51e1ec6976592815e47ff5a9075cc6069a98a8743c201c23433001d26074ec19fb060e9fe803b61cc1301cf122c22700875450418fa063e0183c76c3296fd62106a9418f00609818f437862a6231e33a7070a01b2806eb0df81d66181a35072a9eb69761d2815e07fb5a5075be5cee02c10699589436988601436a6cb32a041bfc42c0019f4181ceb0787237a9) (cond (Nat.blt j 27) 0x4fd88cc1a2f7c0062981a674527f5069a43acfa19941e5dacddd9c09e5dd9ff01ae7101bfa098bc8c81834062881bb2001a6606bd41ce57f962d064fc500b8314048fc8cdcc01ae1236001af30699018a10628c3a1fe5fdd9b41ae477338f7f2069981abc3e566273a2f60767683742763f6281d650618c606ebc1d6d061fc187d3f206a2fe068adb22f62c5f02630726750dea10b02981c6b077e83e41979a6db74a040076f81c25065bd7e1d8c1abe7ae0fe06f9edcb0c6c1a5db72a040076ec187e068fc1d6a06bb85066079996c838dfd1fc99a01abf76e7ed06985cd01bbe07176336f27107598182c627626068a5d872a05cc321d08641235141ab3375d3b0ec10f8235141bff001db7061e81a3b06ba82fdfc1fb99901abb76a7e9068f5cc01bba06d73f36b26d06c075881828623622064d019f072d725429874ec3b061cb0c6c106abc3d48c90a0c428106fec0061d827e5068e49a499018203bc06800187572c2682637a906b88ed5f901a3806873a3663a3074b42e89901e33073fc1d3d0719c1b677ed06fac19d39018351cff87d81dec3ac2713ad721101c3d6eb4763626645354e962b831a05789faa976d8a815fc001d3e061c8994981f841a35078c01d3a0647297a606afcec81941d2a073f01b644e173710fec1de93a347d3a407190ea49b9a078e96981be836352f46a 0x10a96108041a2696b821a0400bd076884bc806df15b83078f41aad33f060e02070a81e3506a981b6c063c0d90006ce4c07bbcaf01e32065c419771f1156d81877636001e2506ce02ec62c1eee076804b4aeddf81c28065c04081836065d96d4d898d45c41876001e240ba281bb100db962057b01eec77c07098196e00da9540403b6a4411296a3075f05ac0372e4c106694ad81a7b069e5e8c78f2e5cc24107590c89ff4c1ff073a81be2066c836e546017a456933b07294196f329b94c32b05e855ac29944201001b2e062f018be0b11232b1420060b4ebde8d9f41aa106a0696586676662ae5b20ec1074fc26ac42a4be074d419ab001df9078ec18bc062e1dc81c20462c872109043074b5ab41973cb96439044a94b80069e8182e098421804197246002e570cac13ea074b819a4001a76062d41df2401801824069e1dac1bf50fa3f767467e4372a8424065c47141d7d00c873504bf81d36c84210904f9c1aae066861d30cac1071d80069c81dee062c4c743d8fcd9c1c420068e4032dcd41074b01a287ff069cdd981bf095b842a059e0196b2a23a00a2774258e10c49f41bbb228063075e6592ccac1093a93e0ec03b04900069b818ad060881aa80064212059ec326006912207493723b0ec10019a0072d01d2a37f06ad52ac1cfe0a95108041cad06795db256dc868100183506ecc18a3)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x419333a7001f21064b01bc0261948117007cd41bb5098521804021949c10c1d256d886102c16f7001e2345ac01f7406a067a43e81dbf16c2fa2f62f5079c019b73a0073e41bf9061fd2f0cb91b4306188cbc1aa77b81418750668419a5081de506795cf95d9cf1ce14a8be01e6e0019ac674079e4196e1cc881a32535001e21064943e01a019b51f92f82f337e073dc02e600c112e39ab419e606fd81dbc07dc45a4bcc187c32b063a03c11a81b21079b41da407689de53f03c4d7b50d65218041871065f419a1181e3b066a59c41e76065ac1a312ffb74f83b041a2e0668b72bedec15303250da921806a72cca8100bc4bb01cf006bec1bf021a9c3c41db60689ae5fe0ec1076f41dbb066efb2bee6c12ed56b076b01e63079b69f2cca814feda7e84b05cbc369c860101b0eb076c0bacb981abb06ac159c1a20076e019b606d950e00077cda0ea076bcba8b94e101aba0096525041aae2019a644dbd7f01be84ab565068b01831079cc1d76a5d974a056dc0063d01b642c1f615c19b607be839c1dac1392e72e32e200652120418616e207bd45078f019a3065ec19a136c0ecb96805ac4e5bf06f90186a0a563f2f9da5e84b058fdd981e29075c54b90976bae5681001dbd078b018ef2e22bd1e9073ac1c2f06d9c18ff06bc9e94da06e93c01a7f067a41d2500fe435041b23218430a041d61 0x107880700dcb3304aa5cb32a04059939c065cd8741b70060a91901bbc1c18380629c03729881061a41eaa13d06e85d857955cc9077c01a3c01540c59406cc9a49b06cd17801f75068841aa707c06ca418ac060c4fa95cc1ef607bb8be41a79076b400000fc1071c81e2e068b83b725a0106ee325f60ec10eda658054e43b729601cadb96a043060ec1b68175077a56f81a35a6db32a04025162153a061a43a000cc067d000d1072940241dfe00907ab80201e6000b98430401c1e3e4f7009078f4cd40241e3c7402418e100806e8401c1bb3006070a80141c65004072a000c1cab00207498032a080078c81af707cacc90c945ec4a41dee07907ce8c141826062b1f9818aa06be41aee06bd0af81c760679843af070a018e0062b81cacfdcb739053a9e5a4127329061c1fd57b41cfd526068ad1b0ba436990a016bd063e0006bd01d85e027e306bac1af60608c19f5126077acc986e88cdfcdfd42e0ac81dfb001932075125077a9c6bb1c1c06071c8506ba81ae8b97cb3b048c41dad076cc186c074e41c31070adfd0eac1def00da9640419be06a80369946017f0001e6b0c2071b84841b186b7071067c01de617332130187c066f0ea06dc1df6062f01ec1dec065d81db0066d01c6a07a845f94f4f069d81aae0769819fc001f22172120077941bbf5b106b0700c1e7806bac1ae906ebc187b) (cond (Nat.blt j 31) 0x106f061d818f34b0062901c28073590069dd5a1467f062d9339da8307384197106d941b63f8743090419347ad632002801e028c29819bd0a20a707be818f162c67d062d0365d0a0107ccc18734ad070941c1e981bf5062843aa5960107b9c4e802dd0c413b6073c02064c18b847a90615bb601e385c007407e07b0a3628679062f9422f0798c1aaa7b71e8106d1400a0066dd086e02c162a96db42a05e900079062e55881df0c74d83b04007a07cf874319053a41963062e40066b819b006b0780760755233e27a20064311041ba273307b9c206298da43001e01dc1dfa4f5065801eba001dd0a1489e062001d01c41d95f41a64535f874219041f22064f44a8006da81b419a806dac1c019aa07406f68186f4b7072e8d9cda01ab4639061e818ff76960197e3c1ebc116ad2f9de53e43fdb00dcb6304589ea5cb64a04006a066941b6806d06906307b9019a7070071061dd5065ec1ba4063f18d8186c4b4072dddc41be0fc83209041e240f300f84350403e1cd41069b81e6e066c01936ed9f87b0436d0860107ab8921dc41bb157900b642704d84c101f2a078affb720241b73c80b0400683c196e4e972d8a8101f06cf41897065065f0184198c061b0a065c01b79063c58ac186106cfd7acc9059c1bab76b57d077e81a6696db32a043b659601fed973907b7f2e6810a4cb7f83b0436948601 (cond (Nat.blt j 32) 0x1069c981a5d2ccac106da41ab90699c18f2069dc1b6d0094212059ec1b7a079e01dc1ae46ea76cca810eda9680400e006ee01ee7067dc2ec2c42f03859065981aa74700a85ed4446a6065941a6d4c18e706fd025d086012237b9069f1fd8707ad01b78070fc1e7407a881ae0a7db32a040067d01ee40b50b70ad0b80ae0bd0be58196306a911b57a8e0a52060a18df06fcc898d1ccb432e50a0107d981f6447f069e41a6907acc1eb13c1c3c7f3723079fc1f3a00b9431057d41d280609e9f6d0a810ca72180400b9067bc1ebf0b30a80aa0b70a944193e069fd1a179490a0061fc507d88f941a7507c9c1eaf060b5dcc19613e607cd9bfcb06994193c064fc2002e02a82dcf80193407cb419fa0019ed0b50b7064f01aaf5be0630669c197f0ed6528041a36002a82b82bc2d419eb0a50a60b00b134187b63a064e81ff1069ed1901f17b41f7257612c12be069c81b2006ab1aa9906bc8187675ba018797e1061de9b254a810638050029c2ac2c819e80ac07ae028828c2c42a42b82b58dc1af6281937069e11856f8037210c10782bb07fb41a6f06bf41aa94988c7c5a9c369d0a01103061b01826064d01a3c0edca680418bc069859981af15f4002b42b873e0065d818ec002a01f200ad06dbc1b63073e41e61a9db42a05f0eda95807b6be1ec1001e82882902942a419bf07dc01ba262e 0x10030819c00d600311c0020c1c340031c1c01a019dd384bc1843c01c6e06b002182b8007207e8c1a428a110f07fb0b983a02d9e06807d8cc068c41bdc065064392401a99650c681519430a046e4007eb8191cd8e29a79d060070e52067a018ad0649818ab00308007f060dc82818ab06b41c0019d406d38207eac1b314cb067841ca26d20657d00028b20664c1be2301c9006d09e14f6c1901ca1001901941ac1b33070a57e45bfe1c8424106ae82004e41a21001cc1a6a001c84a1388007137a004bc1af1004b81af8004901b8da4006d3a7004b01b6f004841b0012012a46d004a5994012853000484197d004a83f08b00129070f40129072a007c4a1c003e0188b9000fe4a9003f41ded003f03d92a400fb0789400fa079a800f30f94a501a4b0003e018fa001a34525003b01871003d4ac80068c41823003cc5c00068bdff800eb177001bee063f40068b018e30039419400e600c843504007cb16b0006fa1ad8007e941a260eb2c3a43c070e85ac009721205fd0b9d89ae720ca81063a7fb720e4106b941eedfc8742904006f8838c307cf83ac1f33063c4286e6b007c079fc1ec9dc1f81bb9066cc3fc1a6b00407ea40102e8032e5d410020e013b003801eec0b606ef43942dc38c3883841f390e6067f1e065ac1aac4750ad5f25896ab063b018ad0fa065a81bf9))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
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
        exists_eq_left, v567]
      cases h 2 3 7 <;> cases h 7 8 11 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 2 3 7 <;> cases h 7 8 11 <;> decide
    · revert c5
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
