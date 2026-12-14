import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,false),(3567,false)],[(566,false)],[(18,false)],[(3567,false)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1003f80372dcc1001e803661c41001e003261cc1001d802e61d41001d002e61cc1001c802e61c41001c002a61d41001b802a61cc1003b80372d9c1003b00372d8c101b00d98610406402e6184101700a98650405402a618c101500d97610404c02e5d841001c40361d8c1001bc0361d841001b40321d8c1001ac02e1d8c1001a402e1d8410019c02a1d8c10019402a1d8410018ce0098765040061300261d8c1002b00372d4c100800987530406c021d95410190087653040000001f040261d141014008764704007f00dcb3304007800d643504007600b643504007400a64350400720076435040070006543704006e006543004007100dcb23040000000f04021d89c1001a4035909410019c0299094100194025909410018c019509c10018401950881001ac0358c941001a402d8c9410019c02d8c8c10019402d8c8410018c0298c941001840298c8c101f00a6321040740258c94101b0096321040640218c9410170086323040540218c8410130065322040580290c8810143c0190c881012340190c80100000027c100dcb1304020018c84c100b004321404024010c848100000033c1006320304010010c81810000002bc10043204040480288414101000921030403801c8414100c006210504028014840c100800421030401801084041004003210304000000df0400c84041 (cond (Nat.blt j 2) 0x40276235dcb2109040274fea2109040272fda2109040270eda210904026efba210904026cfe9210904026afd92109040268ed92109040266db92109040264ba92109040262da7210904026017d987210904023efd6210904023ced6210904023adc62109040238fb62109040236db62109040234fa62109040232da62109040230ba6210904022ea96210904022c13c986210904022afd52109040228ed52109040226db52109040224da52109040222f952109040220e9521090401fed9521090401fcc9521090401fab9521090401f8a9521090401f6a8521090401f498521090401f2f6521090401f0d6521090401eeb6521090401eca6521090401ea65421090401e81b0f6321090401e61aed6321090401e41acb6321090401e21aaa6321090401e065321090401ab09843280401a908743280401a70a543280401a509543280401a308543280401a1075432804017f0b4321804017d0a4321804017b0943218040179084321804017707432180401750543218040173084320804017105432080403003fb6d4100a00fedb304013d00fdcb104013b00edcb504013900edcb104000000ef0403fb6941004d00372e9c1004c80372e941004c00372e8c1004b80372e5c1004b00372e541004a80372e4c1004a00372e1c1004980372e141004900372e0c1004880372ddc1004800372dd41 0x772e98a41008cffb658a4100d9b72e58a4100bdcb8aa61d8a41008b7fb6d4a41008affb694a4100cfb72e94a410089ffb654a4100ceb72e54a4100ce372e14a4100ad2a61d4a41007fffb594a4100b94ac261d94a4100cb76e990a4100caf6e190a41007dffb6cca41007d7fb68ca4100ca372e8ca41007c7fb64ca4100c9372e4ca4100a82a61cca4100ca47affb58ca4100c9fb6d8ca4100c94bf372d8ca4100c8ffa98ca4100c87f698ca4100bffb698ca4100bf7f298ca4100bef7298ca4100be7ee98ca4100bdf6e98ca4100bd72e98ca4100bcf7258ca4100bc76e58ca4100bbf6e18ca4100bb48d6a618ca4100226c00ba89d08fe61d8ca41006abfb54ca4100af772d4ca410069bfb6d4641009b08de61d946410068bfb64c64100ad4683fb72c241005fbfb6e8241005f3fb6e424100abf72ea4241005e3fb6d8241005dbfb69824100aa772e9824100a9f72e58241008e088ea61d8241005bbfb6d4241005b3fb654241009ff72e54241008c07ee61d942410059bfb68c24100593fb64c2410058bfb5cc241007cea61cc241004fbfb6c8241004f3fb688241004ebfb648241004e3fb588241006f2a6188241004d3fb548241009c3e98c8241009bb698c8241009b2e98c8241009aaa58c8241004abfb6c4241004a3fb644241006b2618c4241009e8493fb484241009e3b6c84241)) (cond (Nat.blt j 4) 0x147a365fedcb69040363fedba69040476fdcba69040474dcba86904033dfedc76904033bfedb769040339feda76904046cdcba7690403bd335fed97690403bbfeb97690403b9466dcb97690403f732ffed87690403f5462dcb87690403f3fea87690403f1fda87690403efdca87690403edfba87690403ebdba87690403e93b4fd987690403e73b2dc987690403e53b0db987690403e33aecb987690403e13acfa987690403bf3aaea987690403bd3a8da987690403bb3a6ca987690403b93a4ba987690404242effedcb590402edfedba590402ebfedb9590403fefdcb9590402e7feda9590403fadcba9590402e3fedb6590402e1feda6590402bffed96590403f2dcb96590402bbfed86590403eedcb86590402b7fed76590403eadcb765904033bdc97659040339db97659040337ba97659040375dc87659040373eb87659040371db8765904036fda8765904036dca8765904036bba87659040369334f987659040367332d987659040365330c98765904036332eb98765904032ca987549040277fedba390403aadcba939040273feda739040271fed9539040322a98753904026dfed65390403a0dcba43904037edcb843904037cdcb74390402f8a987439040378dcb5439040376261fedcb2904023ffedba2904023dfedb929040370dcba929040239fedb629040237feda62904036a (cond (Nat.blt j 5) 0x1a64b92b0405b7a63b92b04052a987b62b0405b3a63b62b04053b876b52b0405afa63b52b0405ad963b52b0405aba63b32b0405a9863a92b0404fc987a62b0405a563a952a0405a363a852a0405a163a752a0405294f4876952b0404f2874952b0404f0873952b0405794e1863952b0404ec874921b0404bd864921b0404e8873921b0404b9863921b04056f632cb0b04056d632ba0b0405a3621ba0b0405a1521ba0b04057f521b90b04057d721b60b04057b521b60b040579321b60b04053f632b50b040575621b50b040573521a90b040571921a60b04056f821a60b04056d721a60b04056b521a60b040569321a60b04056721a760a04056521a650a04056321a730a04056121a430a04053f721960b04053d321960b0404ad478876950b040521632950b040537721950b040535621950b040533521930b04046e874920b04043f863920b04052d521920b04043b863910b040529219730a040527219530a040525219420a040523219320a040521421860b0404ff218750a0404fd218730a0404fb218530a0404f9218430a0404f7521760b0404f5421760b0404f3321760b0404f1421730b0401ee417630a0404ed4a9421650b0404eb4b3321650b0404e9521640b0404e74af321610b0404e5215430a0404a236dfedcba90404a036bfedcb99040369fedba9904047c367fedcb89040 0x406e8cb8d95b0406e6cb6d95b040637976d95b040675876d95b0406e0cbad65b0406becb9d65b0406bccb7d65b0406bacbda85a0406b8cbda75a0406b6cbd975a0406b4cbda65a0406b2cbd965a040663876cb5b040661876c95b04063f876ba5b04063d876b95b040626987b65b040639876a95b040622987a65b040635876a65b0406335fe876985b04067ecbda74a0403bb95b764a0405f8987a64b040563edbf63b040561edaf63b04053fed7f63b0403b2a4e763a04066ba64db3b04066ecb7da3b04066ccb5da3b04066acb4da3b040668cb4d93b040666cbad63b040664cb9d63b040662cb7d63b040660cb4d63b040639b64d53b040637a64d53b04063564cba3a04063364ca83a040376b4c763a040374a4c763a0405b0987ba3b04062ba64b93b0405ac987b63b04062764ba83a04036aa4b763a0405a6987a63b04036684a763a0405a2874963b0405a0874953b0405fb571864953b04062763ed92a040625a63db2b040623963db2b040621863db2b0405f6cb6da2b0405fdb63da2b0405fba63da2b0405f9963da2b0405eecb5d92b0405eccb3d92b0405f3b63d92b0405f1a63d92b0405ef963d92b0405ed863d92b0405e2cb7d62b0405e0cb6d52b0405e7b63d52b0405e5a63d52b0405e3963d52b0405e1a63cb2b0405bfa63ba2b0405bd963ba2b040565876b92b0405ad))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x7b73eeac101b9fb73ee6c101b97b6bee6c101b8fb73ea6c101b87b6fea6c101affb7eea68101fcb2eb6e6c101aefb73e62c101ae7b6fe62c101fb372fe62c101ad7b6be62c101acfb7eea28101ac7b7ee628101f932eb662c101ab7b7ee9e8101aafb7ee5e8101cf263b6de8101cea63b69e8101ce2636e9e8101ee32f6a1e8101cd2632e9e81019ffb6ff5ac101c97a5ff5ac101c8f25ff5ac101d85cb261ff5ac1019dfb73edac1019d7b5fedac1019cfb6fe9ac1019c7b67e9ac1019bfb5fe9ac101bd765fe9ac101bcee5fe9ac101cc5bf261fe9ac101bbf25fb5ac101cb721fb5ac101cadbda61fb5ac101ca721fa9ac101c9e1fb6da8101c961fb69a8101c8e1fb65a8101b8725f6dac101bff21f6dac101bf5ba261f6dac101da32eb69ac101d9b2e769ac101d932e369ac101d8b2df69ac101acf25f69ac101ac6e5f69ac101bbf21f69ac101bb6e1f69ac101badada61f69ac101ba61f729a8101a9e5f6e9a8101b961f6e9a8101b8e1f6e5a8101b85ab261f2dac101afdaaa61f29ac1019ee632e9a81019ee5f2e9a8101ae61f2e9a8101ade1f2e5a8101ad5a8261ee9ac101ace1eea1a8101ac59f261e9dac10179fb6fe56c101797b63e56c10178fb6fd96c101787b6bd96c1016ffb67d96c1016f7b7ed968101a8e1dbb56c101a861db6d6c101bb32e7696c101bab2eb656c1 (cond (Nat.blt j 8) 0x10ab0a90aa5b57ab46f7a54a147d0feb988043fb262010a60a2064402b41c1ef55ac1fdda1d99cf94dd4d49bc2e1d06015ae132b4c973a04a16b07822907a116aca9551cc86816672105cc82810018ad0873218042e1cc6011ea5cc42416b60043102041d42d5042010178dccd581ec890b7621804c5a1973a62b06d321ce816b0165016fde801d1fe988c01d94d414bd4b507100eba9104fd018740fec8780402dd8d010b763080510ca87380510e200fea9505cc1ca02dcc86010065300049d7fa54c241260324c76e95b0721ba56c149db2a16816b60fec74806d3218e81da8532904ca18e14868174c853a0598f217a4ac1016adce9db0c06a7e65ef5b34a2791f8f882dd8c6010ca8748043faa1e0100b863605bfdbdc0194c4012650b83218048c2d32a0e81a83ed2b071db656c162a953d21b04072a3ff000005f053f10d1000fea940418646f86f66f46ee4e54e11ff0b84218054f83983fa612010fe98580403fa6101984a63b0661298ac1a985439043fa1d2015650e5da65439059946cae32996810b87548042e150601547621a0405ac6b037f2290b873280400c6a50d402cc000007f056c11e528ce8f2bb662810a9321805ae949478c05690fecb9805bf4fd43fb2ea016f60fecb8804f943fb29e010feca8804032a6041000003f051bf729d9641782e9d8e0100ba8760406e9 0x1dba9659076ea54241749521a047edd2a58a814787a533074a621a06e9b54ac10cba648040062e9a99a9c18275b80edb98805ba92f5fe83a4193d5a700feb8405ff4af36e54ca4136312f2756a6b94d53b0402e5d001087410805d24c8681076410806dd354ec100db95504036d4cc11e957f0edb84805fb5fc42b58a8025d94c100ba7420402e9d001baedb7a043faea20157fa84b53b042a1d02010ec0a84108072bb6e2810feca4804aa4b963a05d258c68153ea4cb93a06e4f54ac1b93ed2b05b91bd0c5948281b93d21b05d24c428100036e54c16601803b549416be6ee749520a057b17a832e592011b5964d21b040063bcda4d946ce932d8e816a136242e84b621a04056c0f213c00ba87404008754280662dd52817730984218040541760b05d5298ec109854180662e9d68100010c4001415320a06a54c4241a9753290421d4c6010212dc868184a621a04cadbc00062d0029cc8c12e3063007b13812a1fd861d1f0566f5e000da73404029cc0c1062c02e1cc2012bf007a12f1291fc83f2e5e01cbeda9a051d9ded5a802e1d0810fcb74805ff028ddeea5950e4127306a5bf54b873a043f2d520122d2272730b5321804422a1a6fa65439072fb66281136001f01866a65da3b055b88d9d4e98ac10b8753804076626d2395ad74a321a0400fecb48043fb2d6010fecb68043fb2de01)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x14edfb69a814eb4ce8c1d42e81dddd81d80064c1bf58b81e028458019b42ee6ff0a226a761534061d41e8ef028c02e610810b65f7061b818726ab0a36250a81740aa0ab849321a042ac45ea6a284b963a06125486810b87f301bdd0242ac2c42b02b42a9dc1e802b82bc2c00064a9bddbd8f73b52e061bd8a01c84e819ae32e0743b65fa07d5f2061a5a981f8e76f2402ea1c8116e00ba84704290296932dce81b73d52b044a83735102981d36e4c8241012e900a20cb9748056fc01a45ec063f17e0688ca90dba76590418832e9d2013002a5d08101badba8186b5ec06772f5220618d7f01984b819a23220683aa1762382bc6ed36e5ee060f419af67a5849c8763416520a0428001d904810cb64180460c8741805ab17c05e8a8a9ad8c6811c0299040120a01b917d5f7284fb060e049c197b2b56e6062063060f0184e8c1836102a1d060113b741950b0418c1c5c901d81c81d40063d1b85c953e019a50fd124065e0ac9b8c18390641765f270e060cc1a17a85d0bf03b6ea2015a500dba75052ba4d53b05222d06674a963a0432e906014a5631950b04f81068c828100a631206e8f54ac10cba318040063a5ad818365e745be93b4182a0f9065b56dd2060b8bb533751612a76b851569b4eb0874218045a8036ea4416d43802a1d081a74b53b05d2a54e811640edba78076ea54a41574 0x10ff7b40065210042a588601068e40364c9417ed5e0064859a01a3200a763005dec1ac1a6e9f64ec100cba640431d8c6010cb631805d32e8e810b747a74a521a071fb6da810ec741804077f6aa064f0032ea10100dba81049d0032e9d810787e05b3063c9afc02ea10c16a400cba8604329d8e0100a7653056f43b729e016a417decbf98b049a418e8063b86e419e4068b4eddc940219480100985230418a26fddca8529041869009532105bdc31948601a76b85b05cac1a329b656c10e00a306c0ca621806e9364ec1642edd2a14e81067dc2c5d2e98e810e4066a002a1048100a864004728fc03fb19201c6eda5a0695364ec1a53d92b0432e952011007627fd7b54b8841920b043900761ba3d92b06e9764ac10a963a521a040294c481076310806614c424101afdde929548429d886014f452622eb658a8101cdfb29d96411f70f877a33532fba6d95b072bb61e810b85218053c032e88601bad852a06eb654a812f7060c001a276a852a06ea3656c10cba87805cf8c8d2edd2e94a8101ca85b419e1062a8722ddb656c1b76ed5b0403654cc17290019397260cb7638046e818a56360a007276953c061ec187d137168066f18882b18a1898cf02ac284288f906c0bd9c9db0edb748043fadd2010cb74180432dd02012c50622e23002ea1081073064bc6cccee12a58e81481c57901cc19ac) (cond (Nat.blt j 12) 0x158fe4fd500b844f67d061a032ea5e010cba988041d4ae9ed5dfc32e61601654ba3b048ec3721d2012bf37836e326c8db65a043b71d2010c852180432150601c7db65a04185eedfa97542904afd85ae37085db62a04ca43b61520100182c0720e9065b01af2066981ab50ed54cba3a0431508601a54d92b04029d8c817fb00ba76504032e9d01122065f82912b4ef4f84f9432e996014fe65a1a006600b9520041c092b97b372f76cba5a050e2ddb696c100ba955042c43b1d8e010edb878050e83d028f6ebe62c12f5ecfdb7a042dc2d8037f2bb589f819f7067acae9d8d9654b92b047f08802883b21d2010cb96580432e5d6010edb658076e7e9ac10cb874804036e5841a97543904de8cb8321d5201ecfdb8a05df098431d48601c7ed95a0407ee50032e95010cb5218042a432e94e01068cc02994c014c0299500122c632000004f0400001bc100a985506616992c100cba94041930954a63b0432e5520100b952704036e48c100edb94043b6552010ed92180490095212040067b99e81f4c0aa350399c8f27a1627ff7e376a12e5f24429948601064c91069a4036589414490cba63804292e9b64ac100d9535040365494100d9527051cd3fc1f07cee9f65ac16aa0e712a1211330e87418042c43c8006791ec41cc0294848107f00dba2304036a484100ba92404036a498166326b133 0x727b6de810ed0fec92804077e13c13907436906d8819fd0e35f206ccc1a2900a5321041a3c1a736e84cba3a0504429400c87528041ab476c0cba84805df432ea52010740fe36306cb6952d8ec15e4a9506813002e9d5010cba72804029d4cc1065f021d4ca010a0067f40354c941068c01a2ec94d53b04d84032610010cb9848043b2612010fec84805d901d40063c0cd87d8a36129d4a8194a752a06629d4a8135ab832e60a0127406eb09e4012212173c3ba98cba5a0403b725010edc938047bae9f596c1ba5d63b043ba4f2e8a8192a751a064a94c6816a60093212076dd4424106e9419e70b75328054c5d82c1003a614a012826150a0100ed98705cb019b70e30edc948040250848194cba2a0404e20678401d50c010679819e20b6ba5d64b0432614a010cba52804e88029d4881dba753904006a9418740ba0aa1316c1abc0ab0bd0a70ac2b700dba6504036e98c16bb009865704261486010a90aa567067d82ea596010698018ab7265284b60ac0cba92804036a58416f60e2066cd700d96270432ea16010bd6fa06baa172e8a810ac0edb958042b43b6616015f90ad6f3061fbf6e982410b395cba2a043f6552010edc95806552d8ec16f0066f43b261601671ecfdb9a06169cca810c87328043fb21601ba7d63b0723b69e81170a74d63b04006b8c197a060b43ec1b20066d019b2)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x17365665a2066bc8f07ec8ec3b2e92016ad1fb1af27a2322a872323e235262236cbed87a054b000659018508c4b4d060fc6943c56941a72066a1dece00cb974041c3523fdba910904a952a91b06e5764ac11ac57b76cb95a048dc8d0031d8d010edb738049fc8c431cc860100ba73205cea14a81001b6c58fe0197d76e77006ac4488036ea5411790cb9218042cae4f64ac174cb93a0431d0860106ae8aec182100db963053c03b721e0106aa0024c8401064ef21364ec106a8879032e58a01060a8980186000cb98404036ea4c10ba070959e162d9eb6e5442412e6138133266065b07cc182f26b6f923f2b20c841080431d8860123e00ba8400612a5468127ffdba95905fb09fc4de12e98e813765ffc7eda6a0400b13a67bf06dfc584c068d01a2e0cb95280421654f02bd001aa80af06fe9ef42d4193e3a406db81b7d068d01afd00652130419f500d9620041b7f7b717517206bc5ea42d81a2c72b068d94f4361d4a0177c0fb62a738dba6409041b730a4854a63b041f01bc3b72620100dc923041aea562069865d298ec1068b84917c580a90cba958041a2300d9520044d43b65d20113b00d97250403725dc16a6009721204192a0ae44032e948107d067c41f80329d54100da755045d82d832dd4a01096068c8a06999dfcde1a025d698ec1c75d63b06dd758ec10c97528043b1d4a01 (cond (Nat.blt j 15) 0x1dbed92a0403b6e54174a863a072fb64a816a676db95a065532cac10ed8648041ae2fb9541905db725681648521a0499c03eea54100edc9506a1764ac1c6ed95a048f72b6e628163b42126b1b3ecfba7a040066c04f5746f17906fa419f4062ed7c41e56062f5f9c1abe1f406c884ac8a09901aced832e14a0100b875104a06f06ac07e81a17972dfa56c1b8ed95a05dbb656815e62a70feb87804039d8d0127e2a1ebaf98b0439cc860127b2e90eba738041b4006ee019a5311905b8b062c819e97bc06bdc7a44807f48e4180eadee81afb84ed93a043a10860106bedd3b64e810e7421804f901c383282f47e46ec0aa31bb86b418a432707963c84a953a04a8a12a58a812b20792f367a76876c2b34f00760e87408047b71fb65a8174a320a04bcc8f4bd07e94dcfb068c6b004c30049cff01dc1bf57e306ac05d8006eb019790a26e406c986cdef01b6ea764ac12ff066f0eed500a952004ba818647ae7ac070b84841aef06ba40254c9410bd00dba53058d0ae0b8502c19b523c4352a81fa2a9a74d53b04ba9d2a54a812e100da87505cfc02ea54c1060db2fb6a281067fecb959045ec9a81872feba95904337a2e522f2e61ecc7eba6a04ef402ec1bb26b2a900036a544123b6af2391b37272360019690f65aa069dceb01c2000853250419ac77f06ae81ae0069a06d2ea548641 0x4196b071e42bdc84a881b0a841d81c293b64e8106bec1b01b81d81c03a90860106906c076070071068181b6a06cf01b6406d882859cce0a507e2e40a80edba48048f4e6f2a4b852a04f332633db8f95b05d32e0e8140898fa12dc8f08e40068d81a37069ec186e6fa071c8a8c1bc1c01c41b41c81cc2b41d01d439d902010065402058c819c1a18d01962063064478073b0b90ab41bad0b427806e9c1ca30658019e4068f4aac9f02d9486012e40e76218069bb6568162d0a00cb6218041cb6726954cb3b041e41f0b075667a76b95b041c4add5228231caed97a043fa98e01b83d92b043b298e012bd0edca4805ade932e0e81c76d92b053f7abf71e81001a2506899c469072f4ad49f89c819370e706eb95410906552c42c137fdafb98a0439d0420106a91d2148681073801b8900a7640043b69d2010fea648069db656c1eafb98a043a9d8e0100ea874040067e41a3d060c01b71064aa9d32c6c1a74d93b04a84199a81198ac07e3b3f69e810019f4067d49848bc1c30068e4182c06db50e01cac2a423906acc02a4c9415f30648403b661010ed8748061d2a4ec1070fc8d2ea550e415ed00ed974043b5d8e0176da95a0403b6a5410eda87806a1b656c16ad86ed95a0403a18d810e8321806a0f64ac1007654505b0e7641804019504810718018f4065c9433400cba7204bd83b2e9e01)) (cond (Nat.blt j 17) 0x125ba0006ac018f32ea2fc6af06bd018e7070a13cc1d670661402ea1c0100ba87705ba7eea54a411d699db02f0006ab01aab2e6066dd5fc1a3b33cc6db85a04031d9081063b41aee063841c224ed0758436e1d2010db873805d9eea54ca416e2c6da95a053286fb95329071b6e56812e5853b92b06a16e4ac1337001aa106b9418b806fe53901d38066c95f15a3b3ee62810b63390edc6ed85a04cd214f64ac1001a7d06a94be53e05801ae1062d01bf5072e13c1ce1486810bf0c7310804ab953109040069e4acc1c2cc95d92b05aac59f20f64ac11276b26ae2e306aec18ae06fa41bef4ba074b818ac6b8066881cb206e941b7713000c8530043b714e013c18b856863a06a9436ea1e0100dcb5105fdaa1ae56c100b532505d36d4e81a4cb53a05d32d4e810d74218041908ef2b6e1e814eb2f47836e9d20174a862a04bfc1b60ba8f95b045815a1db6d4a8107b001a672a14aa073f9aa01b7512006d9c3dda899f81aab061f81bb72f62bf6e02b306efc1972065d09a5c1d906b3b80b8069e55918f9fd82ea14a0100a532505d2e94e813610708ccf138cd809955b54ef6a3e56c1cbeda7a041b51c00069841aa5061e01bb306ee5488ba508c2c876f8a4b853a04ce18e48caedb7a0485c8b4fbd2f898c9800068f89e12841cf52ed2b62aa63b63d06a88187506ec01bb6072b0187367f (cond (Nat.blt j 18) 0x10a86218041db74a9db2d6c1a76db5b0448858cd006531204dec6c76db5b04ea0bb05b4a56d20932ea14ca41648531a041b6a47e841b20b04006be94f41db1069956fd8163001b3d064c01c71068a803b729411672e60ca86480432a1060174ca83a04ecc4c0006bd14dc1dab070068943c97bc1aa317f06ff0e901c7606306ce0192b071b0e07b06e801b7e3b94aa0f6cac156613ca85db2b056dce9cdf1116107477b5613ab2f30fd001af1068894d01da872806d5ec4c1b35064a01c69874b53b07b6d4ca416e200ed874044841af26ff069f45e41bf6335071c1d0087435041c3f06bd4dd43ccb98029d8d010a7630805200ca874043c54d55944e43be54ec42c1953b20b0654ec86c106e0bb06da41b3506dcc29cc4201a6ed85a0654f6c6c1953cb2b04183a068853db2b042c44ac1b7c5a70b91b1a4c853a0721764ac1001abf06af94881d7616a067a819ec067c02ea1d20142c5bb0bf3f24370d6c566f500b9523059068f16e1ac03b0006af13fc1d7316706c8018f3070b819e9067b41a6b06b910dd0e5bcc2b8ba03ae1d2014ba0a7631804edd4d447711750a04e012b068fc1b2c3a6009520304299482010019e43ae3afebfd98a07f654c641001af8063ac1c26070b019e106795dcd4b048c407aa4b953a041a3afdb9529051b06941a372be568066d5188b880066f16901972 0x59c81a3e069e0361c86010d8640807eea596410da9648040321d08187a962a06592d42c1360064ff1f6e5a81268001da33aa06ed019a50669c1ce8060bd2f01a6d4a5009742306a52d4ac1237060bc1ce406bf53d41a291b517d075cdbfdbf41a63062ac18a94b2493a96b51b0432a50601009641004b063e14849621a053a92903b5d06010ed8418051fc1a6774db63a05d3698e8100dc842041bbd063c01a3045064c82810eda98806a4f54ac1001d3606e941978072dc1de232132d8e8134e068fc0075c81b3f27e3e737973206e8c1976072d41a3c4e64730ca7418051c51fc2b81a2706df01abd6ef061ed18372a59641a96b52b06a5ad42c10ca97280432a5d201749621a0418fb4b906396a4ed4ac187db62a06132a4e810c87218043b721201068c8006cc81b3136c069845f57d48dc1a630fb9848058b01b75065a01ca7072a55d01de806ce41d6c1bc0ab4ae953b92b0654ed4ac12f7254ca41070d9da52a45f41aad06b8dd84e903eea1e010647201fc3b5060c86db5b04d13f0c86218044fc1de05f216112d20916e59560d3a70e7631804d57948e1a03e54f6cac14ab06ddcfa002e480c1001b2706c981ca976206956a076f86c81b6b064f81c7d071fc1a3806cbc1d6273e6002e1d141070b81d654eccac10a106ca5737b06ae9881be181381395ec13ba84db3b06a1b6d6c1))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x10c985480661698ac106db19fc1ce17ae072fdde01dea0738c1cbd56a7723f876a85b962a0552e58a810cb8548043b6d5201069a99f01d3b62106ea98b045f10ed9758057e1ca7b3f66281001a3f7237f3b5d962a04ff0053d07aa01d600768c3b6e16013e756b00cb8760556a33fe66606d843b6ea601db6543904036ea14100ba85204577f7f906ecf6e98824128fb8b8c32150201547620a04006ce4acd8f81e7e074d802e614815364e06650d9acfa9fe199e995042412b62b0180007541204ea0021d50c100c8754040076c01e77074bd8dd6d81b32984a21b041ac021504810719598ee5b68ac13e187b965a04066506ab41ab97eb4ab4e54f1263522063ed5b0a9c9931dbb56c15270709c006eb8ed5b076ccfa01abf52906fc819e5074997c41e6500edb6204036e19c100db76704036e180100eb86504eac03b2e1817bf525093d93e01ab14e94fa2a2063ccee09fd7e10a0006e98ea5ef83b6d920100b7640041ab652000db96504ead106fa019bb073d94b13993941aad5fc5330eca7480425335f3060c108c02343b2a7cb96a043c11a418ec001db33ba06f9019b5066dc1cf8060fd3b01a7d74a972a041a3a63206aa0af802a610814213aa7b906a8c183f52500b9651041aae076e13e01a6600edb55041bba06e881afb00b95030418b406598c00eda840403b72101067d81a6a (cond (Nat.blt j 21) 0x429552e14e81853a92b05daea16817692bd0edba68056f0197e23d2614f322d0003f2e4c1764a6cb95a04abc6901d702b21a71a91a8001f29076f41eb7064b819707f272a36c135c95db2b0613254e8184c963a058c725b6cac15e312c005975db2b05952c86c1073a8033f075cc1d3197db65a065d298ac1367001e730ed8758041af606bb9c99dd1ec81901a81c777ea06ea01c6906dc05076d41db3076c476e506e8843710dc975804325d520106991c899bdf35eb94127001e2d7eb7ab7f133d069dc0078b1fa81d77069992825ee98e81069d5933b7a9001e6c0875418041e297e707be81dae076b01daa005421005af41b7a974ba3b0580a0085410805e99fb03a837210601069be136d8e81334066b1e88325d0601259965cee8ac1001c2b072a81e217bf564417620a06e990424100b6203041c77079e419326600dca648065cf6cac16ea84c973a04cadde4007091df001d951c143e6f10ed9848041df87b6290f01ba0070fc015085816b2073d01ea9754a62b05aa41d77074fc1a3097db63a043e9cca010c97328069f2d8e817700dca75804c85afc006fe801d950014330ec87580419053e80036e616013b07b66e400fba63040070c4321d0a01068854b81aa706dc41dbb08542180446c56a3073841ce57b20daf9cb036e5d6017336ed2213e67a13e5070801971001db8 0x48c09d0ac559c0072f818f13ad074881af5078d87a9cc87fdcc42a1486012247e9db256c1566001cbb071a948818f2073fc1af2078b41e336fe07dc81be60738c1ef64bd07162c2a1b86d95b0419eb2ac065c692e18e815612bf1ee1ef2205b106ac01d3f27b1f473472c37d5b6074f43b29920173b521a06e1764ac1568066a69b2e168174b853a04aadea614f646c1065809971db616c1b53d92b04aae9bb6d6812b301d90cfc18ea073cc1ae6078841e2706ef0196e1fd1ff1f22757ac320001cae07985bc41f65073c81ae507ba5d8cce468654f64ac1235063801f600c8321804dec03218d0118007af41bbb2f972206ecd8c44b9cfdde4187d16c12b001ca9070e14e4300db927041e3f22536a34e001ca76ea07cf85fc1ee207bdc79418ba376c86d95b041c350065212045ec1ef70759c9c818a027500db625041f394eb536534073a01abb077f1ce4cd018bf1e61b8062ec1bb33a906ebcea8b07891ddc1ae723923152c2fd2760eba7480460c032e48c14e33641ff207001ca1073941ab8077e5b901f38a83b92b047f94d72a3656c11fe1ab22346d6fe001c7e078ec7d1db2e16810edc63804031d8c81001c7a062c5af41ee807cc41ba706eadcbd7d43b6c860147b0edb63805794036e494100b52120402dc848100db8250402dd8c8100da92304036d494100b852704036dc941)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x418f1660073cc1d22075e00298c50166263663b664001cfe075881b35079d9ecdd841fb5064e49e019bd072b41e85069a4fd443ae7b1070941f2b06d849b81c7d53306eec3b72a20117e7bd2b31bffba765904cadfd40070981f301fe064b139c6a1fb13a40073e81d3e06cc41e727af73d07ec49d019b966ca95b52b049b58e81c787f2063b0ca00073e01d3c06cbc1e7073b07ebc1ca707ccdeb588c8ed7b419b707a9c032ea4c13a2070cbf654ca41077eb2ebb66c10717260ecb878043b2dd201ecafd9b041be5383b2a1e010b862180772a0ca4107e900073b9e8d8ec1f54bc1ea1074c81b2507999cc41fa506fe41c7d07ca4192537e060064a4de478418818419212bb06a3bd063a41a47901fa32dac578c9edebc1e7d06cc4bc93c150d79828d7ac1c0289d2e18e81101a2e1f7001cec5e807a7f50ecb63805f88aa80073a8afddfc9dc1b2d5bf073f01d2e06c841e620ba85380443247f25e55e15e659406389cf032e0c6015ad831a90b04007399dec9cc1b29071d4acc18e1074a81afd078f8197b74ba83a057f9788cbd6f4cc9785fb80073901c7306007bfc18f73b37c6e81f79574074a01afb078f1c9c1f7b06fbc1bf17797e10653352a729edc19c988374c863a046001ce1073881bed7b5063e41d2606be41e3477700c7640052bc3b71920173f4e1065b403b21d012b6 0x10d8901aa7069af6e5482412a8077ddbc4306ac89d8007db5bd01d7e06dc41eac073a5b842d81e3e06aa69321ce816e9569fdb965907f6e5424183b962a041b230040659878948c1c62141832070f9a8d9a5eb41c663275e623500cb8550403729d011b153f3a2070d81bf46e2001c3d06fbc18230658d3f807e627407cf8a06dd042e758182a0c1bee00edc850419614fc001f6227207cf1f90806dc822e550182833e6b6065a8efc6cdf881c364dfbc7c40074b8727e7e377107f949c419692a83be065b41c35081f35064fd406fad21af001f60074b4627d270065a14069e1f89dc01fe42a73bd065b01c32070d01c386b44f91ba00ca87105ff40372a1014f90a21ac33a22e1b2060910881bf0fba9509046d41af70da962804007cec9adeec1c2f5af534070ad19c196307cd41f68075b01b3f079f9abdef59a403b6e10167a63a42167b36e62963b07ed01af4106d00321d10152d0c87408058fc5e14d4581dd4007cdc1c3567f2677b7463075a01b3b079e9aadee59959dd8981cfd07cc58dd8e01eaa0658c193f3b41a8070ad6ad4c01f2d06fec40709c3b2ea2010708818e01f13b5cb9ed5b050f81dfc66b3b772e001f3407484193c201d6506ce01e797b676407ee09ec19e07b446007cb81e73079dc1bfe072c1aa04662674634623635639521a058d59d5a818e95bd7fc18bb) (cond (Nat.blt j 25) 0x41ca61fabf72281001fb807f801cb207506288032e9081077a01bbb07bd81af50ec071dd6c01ca7072d466ff071fc1cad0ea874805b85bc5ca81c7206c6b4736eafdb8a05c8dbdc3fa9d201735a76ed5b041e7a001d7e075fcf07ed01cae06e4a4071e01bc1ca86ed072a818418763a17e207fb4b8402550d417f600a874405aec5e8021d5001077801bb307bb81cad07edc186f2ec221076e81cfb0db854804bcc1f320db98480436e552013e81ff2bd06ac802e1944136f071869325ce8107db1cdc1ff806c881b2463fa7db96a041ab3a4c963a0437237ac6b4973b52b05a94067b22a079b725b54ac1001d71060061071e9fa41db506ea01ee37b40a0a01ca208b84f80da019fe3230772a3001d70075e1c2b77eb076d01ba72a5441c7f066855dc03b2610179f071e0ac41ee107281ba856f330d997a4c953a04c801abdc95ed2b06d4f486c1077d0007df81d6a075ac1c7c6e65d7cc1c786c1868071d1ae4db1b90ab41daf06e881ebd7ae07ee41c76073e9bc819a20bd54b953a0402e54c812b757500d9824043b2d52012f932d5f276d6f7070d01db962e0098203058c98c0021480c12ae001d64071d5afc1da806dec1f7f501c6d7bca86cb5b04f53c00a8636042a0c86012760a7321804a9c19715672a20da8748041eb1073b802e615812d5a81c6100dba8705bb03b6e0e01 0x1073b818be078941bf807ccdda0bd9aa42881b300dd9c1ce45eda4b873a04e991ed1d9f981cad6a7001ff20c1e2306fd02bc1ce806328c841bf607cd5d9a12e54e8134007fc01cec0ad073981fc2b053b400dca87041cbb5e306e073b5e73706c078801bf10601c18342fe72a7634af00cb9560579c1cbe07f76a76132823976b06c98187b5ebfec950905a8828c1ba7280076e41cea6dcd01cb40690a907388bedd99bddc9c1ce6062d81dfd06fc01f2b075a0e58c9c307f2fd0758056ea76ccb5ed2b041e6076f77076e2ff76a238076c4007fa829c1ce02f9077ec1bee07ca41ce4062d14325073a19732072c819c1bec6c2a1086016f407595cf41ff106c9c80fe072a57881cb973c1c4c850ecb98805b99da1cd9da41eaf07ab419a623b2ff56c1060fc03fb2101001ca1077d212e58a8106df80077d01be707c881b21a4c863a041afa07f072e0bc41cbc062b0c2fd6fd10d07fa99dcb22f071c834321bb56c1396d49072b40076b01fed3c1fe8072e81f418aa281df106f901eff06bf83d41ca05b9072c029cfd01af8675072d8bbcbedbec0329d101208b01c6f141cbd7326b16ea6e4401d3b0c207a981e246b46e373a001aae06ab1dac0301cad730077b81be107bf01a61072841e81cb32ec2f839ba1d2d8868176a6a60b77376b343b00a078072c466f6060f47ee9fb6da81))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x14ef441e60070cc1f74601abb060fc28b3074ac1fa25212ef074a52dc1d6d063e46067d4300b7644045a06c06bc0077e41dfa078f81c3107dc9606ae4183d0a2c41d2907e813fcbb41a2d074addd5ddc4b52941f6a0749c1da96f727607ee43b2d9201061e019f45fa06a90f984ec18270095213048c01eb0001df6077dc18ac060e828ae078ec1c2e07dbd306ad8dc41a32352881ab432b0a1941d24076981dff07bec488480f90e074f01cee060909cc183d060f8186e22f1260feb648040258c0c1061c0496dbb25681b6ec85a07fb24c241d9531090615324ec10b73108042ea1520137367c001ded062881cfe4e000cba9105d9c1f72060bc28a3078c01c2307d90806aadda43fdce4d981a27073e5dd5ba447f24214a73ee063a5eb83aea1e01062b0fbc18ab0f6269ebafd9b043e5fdc0077a41de8060b028a0078b41c2007d84506aa11d01d78ed95329041e3a07a89b80cc01b3b0b7641805bf82dd04201001de4078a41bfc07cdc1cf2073d81d740b5063881cee7330a73273e673e0b406776034ef0a073917b09081d6c332067f04dcccd7c5281fac1d6a078ddac4cb4cb800b330eec1981cf10b4063841ced7326f8060f01e2806fec1f3607ffc1b3509bdc18a43aa26212c773072dc1ce75f0001ff6077881de306cb81947802cc1cec73100a7540041ced0a4062e43b695201 (cond (Nat.blt j 28) 0x5eb9ec01a6a6350a1b85e832e18a0107ca032e18e01075801fb7536324069909b9cb5ca44f859018e63ab069b01fa3071981a72074f81de06b943736737800a764205be0fc90dc1c2306ea41ea207ba32fb656814a500fdb9504d069f50c4fccff59d41f3c18036e154107ca5db2d4a81a4cb52a058b1eed8bc0078a81fb0079b81c6107e881981ae9061b428e1074e54bcbf41a3d4f9074ede95e9c4f418bf3a40699454b507df01a6b074dc2865073f53f41de7101fbb1e077b3f006aecff01ae11724303603710a2ed0c41bfd06e8c1f20079f01ee26f2060c09063910b4988307ce01f2e76b852a041a22001e280a18c1cfb079b01c3f07de85c0186b0a2fc1db766f061ec8076c493e9001e270a1881cfa079ac1c3e07df41d6a07eb41f7f06306b98186a0a2f81d3652c2fa068e93d81d387a27a4062f0e841a620095323052c41f78074cc1db507ecc800ba846041d6606af05b5ae4032ea041076fc18ba060a818bc4640ecba6804fd5d941db442936a6fb42a07c9c4bbabf66281669061d48e90941daba6ec85a04f8b7214ca41001dff077f81d3077a07e9418620a2d81e63070d81f776c1abe77c132062d0de41a3a4aa074a81d2c076b9300a764407729d0e41081823581e6f067d90841bee06fc8fa9bac19f867f132075b818fa073d06c9bf46c45a80077f01dfb062c41d2d 0x1381f706b3177077c418c5e41d7b07fc95c4cfc1a7f06484f981aa707ef81d79079d1c0dbd0ecdd3a30639c18bf0648818ec1b507bd08949062c5ff3217b4ac13ab001e6a062b4292107ab81ca107f882981b29075edf95f9c1aa166c236e14ca410a2901d7807fbd5b8cf01a7c0602a6063f8f8c1aa42c5c8fe01df84f407db4794da028fe077b81d76205d85d45d0df50ee9f2e1a817b977c276ea0ca416fc3b2dba852904fa94a31fae1a81ecbfd9b0418b406480dc018fa001e620798c18a60a3e81ea7071e81fbb07f06c893b85077a01d70075c81fe9568336069d9a2a0063e0ef41a7e16cbaed98a041df107d99bc9aa45b41d737bd7bf1ae1e66633b91a427a0feca6805be818f728de0eb1ba43fae9e01432001e3e078fc1ea3071d81fb707b06bf818a20a3d81d6e07f95590cc81a72589f1cec1d707ba7bc069d85b19845c818f43b9069e81c7406a801d6a075b01dee0799c287a1a67373832e192013803b6dc8173a07cccb42f7ae7e5205a52cdcc83f9d8e0133300e7644050a58f9cbc03fadd01062d41bb34ba72c6ef07bc81f68db8531904e91ba46f71bae16816391be63c0fec638040078d8d061e428ed079e81c6d07eb81c81af50759dec5ecc1a6d63807ef05a510a1cc1fac077c5bd2e1364ec10cb8418040078c81e332818760a3a81e77071a81fab06f06bc81d64)) (cond (Nat.blt j 30) 0x4dfc29357306e72c2e41dab065cced01daf5a52233730d1c87950d9ca938c7e08801eee077bcde53941c730d76308040079f81ee2072d41ff60ba06cf418e10a4d490b70a2e41da93c19710a0ec19333f806ae41ce142b378115b47e4307fc1c999dced10cc37298e014742360ef0a0d01c701b007bbc0079f01e7b07b801cb307fd02e01b3b062fc29331c2d41da734196f0a0e419313f606adc1cbf42937600cb87204286807ff41fff52607fb41dac078a828b63f700b953304036e544107e84da0197a079f5b812b0e815a1c8d1c03b729a0136d3780ea47e6713ae0a76418047063881c6a46b3b007ba41ee506dd08b80079d81eba072b41fee0b206cd47064ac18b90a4b4fc01ab1072e508cdc0286307684196900db87404036e5c010a0953fc1e234374b64a600db9220529802e548414b7077c4fb81f7a0a29cd84de5ae5bf0dc91e19acea3abee5e81062f1194ea91801ebf369001e700649418b30a49c1eb40729c1fe80ac06cbcfa81aab4fb07f882934075f41d7f076841dff079e028ab07fd9fad5d5fb4d8c1aa706a8d9c819cab45f5207dd01df517b1796b73ff388141e23079ac02a190813790a86318052c41924063a46dc1f818ee227062a81ef62c29d04201062c9ff51b433ad001e6c079ac18af0a48c1eb00728c1fe40a806cac1d7d7e77e906a8d9b8a101dfb4f7 (cond (Nat.blt j 31) 0x1072a0006c06a078941b2f3620a180197e069b4006b06689bf42869078e000620630e00a3ec1a6f0a5a4297d08752180432e1d60175b962a041a740cb753804032dd501327061c616e592817f10a0d828660a18152e58e81532760b0428282fe0cb532806d7698e8101841b7d2073c17941ffb07ee41b220a5c8293e1870a3b81d6453721c801fef2978c19b0141a64069817da1ee59281b7da65a0428297e074b963a04038c6d42d0541cec07fdc1afe0087522042e1d4a01074f94c402e614016f907fa16f01d390b975280436e54a010669c1fec5bc07eb029635ef62207ff959c28320ff061883b2e1201062e41ef106a9a5d6982c1071c6e3694a81072f032e0860100f0a48c038293100f069e00381d6700d075a00301d6900b075a80281e2d00907ab00201eea0070a1f0018287d0050a29801028a7003064ac00db880081966001ea6064ec1eea063a41db7076c41ae7072f4293d07ff81ff80e206d954c50801ae15c1979073a428634333a03112c45751c1fb4071ec1fa653f07be06e53af236e56814b83e547c43a4f472d0ca8528051d90f019a3001ea3201dae5019760a1801ee7072e81ffb0bf06d88193806398293a3fd06af81ce643037d241ce4065d159403721d010dc763804007a8019350638c293707b901cb707fe02f01b3f3fa06aed10738d0b428bb150bc1e2f1fc 0x107bd01f243633ab32d07ef6dd368ec106a9c3b210601060ea132dce81075b41971b73da2b0658e882c107ea000a90a61270a58828ec07ab03b6a5601064d1dd019f107c0ecb758041efe060f01e7aebfda9a05707cac1832b7ec96a04007f0a807d0a60620a3a419fd076b428261818419050630a08829b91cb0828ac6c18fc002a81f41f82941f029029c1dac0610a09450600630a3a019fc10188282118a0a6e029be87b963a0429a976d0769428e50a1b0286a074fd454a0672c287c3018fa1d100a960304e07d9400a40790a80a2782822009652505c7c1da806aa01f6707ff429b40a6925d698ac106f941b730a1c98cc30a29828784216e5d2810028c1d81dc2901f81f41da50a6c429a106dc428706310b97428041d360b97548041be10a2fc19f3765075f428bd063c910a1902862074dc1ced06e8c1ba5342e9cca01c97d63b043b25d60126152e8ec133254b932a04ce4406cb03b69d60173707ce01b6d072eed768ca81001bc1e39da7f63b0418fdecfda9a0419b9001a81c01b01c41d78074b02e5cca010a0d828b30679cce03b2e1601063e41f3106d981cb4973a60b06e368ca81073f8188006507206c0670640a5fc1bb1070ec28af0678c1d73076a4286e064c419a0064e1ff552e5ce81061f5d32d063d41d6a07cb41b20b8da75a05cac32d5060132ab5da72a05521c8681))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x106788ad02e58860106c841ff807becde2df659681066f85068c400ed0f20fa0f60f40f80a4dc1a6b077841dfb0bc1700a6ac2c01bc2a620a3e828f80a3d819a107b9c02e594010ae7a90b15120743deb419647ae0e8754804dacf0a9a4d2c1afd06c941b2306bb432dd52010648d1ac18a41e007ff4196a063f460c9654a21b0470ba061e400a4942a3d0a3c428290a0b41c68b75da2b050ec1877cb6ea2b047c400ec0ecb65804a9402e5d0811ee974a21b041c600a09c00ed0e37b107bac292907ba41972068bc2e8187b66f07dac1f3d0ec9658041d800ec0eb0e80ea0e60e10ae0a20610a8d028ec065cc2842907a97520905dfc19360054203042a3b33d7ad06507b9c2925dc975290402a5d5410a3981eb50a3901ae907ba41ee3065b01a290b46691b107fa81f37064ec1c418ee0ec9748050d800e50bd0bb0a86c2a2e0a38828e40a3981de70a485ea402e5d401064067ec2e550601201ae507e90032e594106007cb81ee007af802e98d814c19667a60688c2b81b81fe407cc612e5ce8106406a337063dc9743907725cca410b9741804197b002d42f42ec2c02d02f02c82c42e52076f9c067cc28fa068b83b6dd6010eb9758041c42a230a2ec19620700a2e41ea80a2dc4c4296c77e00ba966042e9886010a7a81ef8241abe06b98b0fcb75804de818e4064f32ffaa681681864638 (cond (Nat.blt j 34) 0x41b29067dc013d069b5ffc29610a8ac283f0029ad0f56b5004b84e44c04bc4b44d84ec3f429780a5d81aac079b81881e60069c8293b301a6d06ff85069bc18af2c4066e419bf0a5078d01f3607eb01ff7079881d24071e9b972faa16810b872180419e17f4075d0fd43b0013613812f12d0a5cc1e6b7c1e3d069bc29380fa241a6a06fec02e1d501069ac18ab1c1a6777c079b8293507c9148c03ae61010828ac07cc41a6c0a70737fa07e942a42fc19e9004d44c04a81a6c0a4d41a6577a0a4ac2a62071d1afc19bd00b8734049d01a3606f8660e98ac1078f2d3260e810bb0679801311283e806998fa41a670a29c012f12d12e12312212812713112c1300a5b41aa1078d41a670a4b81efd066d418b30a4c019b70a5c4296b0798dfcc1e2306cfc1b3300da765041b3006ce802e18d0139eec02ea0d813e92650ba321804b066e03b65960176a2bf26b068ec1b300b762080419ef1402dd95010a28f27b69a81242a3bb5c963a041f38066c419b7068ececc5004904981a3d0a4901ef3066acae9ecc19e00a4981f63066dd95368ec1066e41bb03e3070806066bc1f36fd962090419b4068e0ec1d4e58ac1004803e83f84883f01a390a48952e18e810a3fc1eee066ec19a8077f850a1ec40b75218041f31068d1ed0efc1bb10a1d1eeed7698a81003e83f019a5103881abf066a400fd0f4 0x106f802f821d5020142752806ea6552882c1549321a06132e4e810a29ee4f68ac1006ac6b46bc6b81d485418746477ff6018700a68c1a3606b841873060f41c720aaf02975073e81d2406c07ff818644220a49429ab07fda552886c1549621a041b7a00da2130428ba00edb25051bc19ac0a090282a060b41b81a6477dc96ed2b04fb401a91a217c1a806f00cb95204e061b45a82e54860107af01bec00b985505f901e7500c98500436ea56012c1ce3061a029a40a5901e39071ce569cca817eb0dc9858041af10edc85807236e9e8106deee9fd8ec10a0e41af2076ba9ced82c17bd98db32a041e280c9821804007ab81bb47be079a0016f07fac02e98cc1201fe27b806dd8017617216d16f178177781f31741e7d060f43b2e560113900cb98005f9832e60601060d990a59c021d518106a9801d50cc10609c183706088ffc2aa00a4e42875072f9007f901fe20a3a4296f07ee803b6a50106aa01b3f42f3e84660be3a629906812dbf03435065c9207fa81a2e7f3db973290533f1068a41b3b0059829350a5ac297700edba50428623403b6d94100fdba70436e99601641b20b076fad8a8106d88f925f6d92813e1001f384f6073d837299601001fea00da633041fab07ecc1c3bda641090419211003b6d9c107df76fad8e810a9a8013f424065841fb9db9743905f84ee3b2ff6ac1)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x41af2009a8287b008e8287c009a028ad009841abe00998293800996a610c241008f6a5d0c241008ec5dc023aa973209040238a97410904023ad654109040238527008a829ef008a429f0008a029f3008d029f40089429fd008a83b72a601008c53d802300ecba9804022e7bd008b43eea5201008adfc802227a8008a418ed007ec18a90089c02ea55810089402ea54810089018e5007f402a5d4c1008881a801fe00a65430401f800a97330400a289d9401eb00f65350401e900d65350401e700b65350401e500a65350401e400b65250401e200b65210401e000a65210401be773006f00194c0c1007a86f41b3b0a6c029e807edc29e60abdc2c018787018c18af1ac2d606fd46883cc361d5201590f01bbe5dc0a2fc9549630a0457030a1e81eada63cb0b041c2806fe0283e06cc00060a54eb25b68ac1428002a6d0a4f0293806fe41ba306e9c28780ed7548041de875db62a0401e0074e01d740b70a3ec1b34007806cc29990661a2060c93cc187500dc984041ff006cb81876060cf1f6e5681006e46dc6f46ec6f829bb07ea828c1a64061ad606300cb986045c8e06fa432e54e0117d0a79dfe41be472f061a81972061bc64ee061a0cf41870974a20b041feb07df41c7d061c41d4c860106990031d9501061a41b79061b81aae73a061c028ae953da2b0400a6c8807c061ee1f2e5681 0x15ad5aa0b3003a42af917716a0a11291f91ac0e000c9750044aca0edc7580419bf0c1ea807b9089da0a6a01a29c7dba6a0401f51a81280e50abd45cc5982f07065c85ac19bd00b96230429270b7582b2c0b90aca82c781a0074f4bc05a41d290c963180553258e815b80c54108042dc1bed2fe98c42410028fa07fb9007ae15d81d6800ba65504297f1e3071c4032156700c915ac02f62ff56d00c915bc032357500be55f403205b000c80192c00bf41b6900bdc1b6c00bdc1b7000bf01b7800bec1c3200bb41c6900bb01c6a00bdc1c6b00bdbb3eea68100ba81b7900b9ae9ff5ac100b92e9fedac100bc01db300bbc1dbc00bb819b000bb6629d528100ba4193c00baa6129cec100ba01e2700b9e61698ec100afc187e00b901bf200af4187000b81952e8ac100b801ea900afd5dc02b823900adc1ba300af018b200aee629cca8100acc7ac02b61e300ade629d068100ad6629cc68100aa81be900aa54dd8868100aa88f402a90f600ab1952882c100ab2629cc28100a8d50dd82c100a8499c02a006bd8027f07cdc027e07ce0027d07ce4027a56d009e53f8027f541620b04027107de00270fdba76904026e07ddc027607e98027507e9c027407ea002780a0c402670a0f002760a18c027506e94026e064a00271fd6543904026ffb6543904026d06be8026c06e80026bba65439040267269) (cond (Nat.blt j 38) 0x42b3b0b18c29c2b610ad9c2a02b652c1ec287a0acd42b370aeb03e81e760a8cc286495ba74a041fb306781d0e982c195ba32a0428350e952180419a800e98540616e8ca81073e98c41e60b84d63b04bf01ffd33d00283a074076987b00202b3e0adb02b320b0e81fc2b3c95ba64a042903a019b30087322042b2e0b0d81d79075d4e0d98328042be498cb63a06172d92811e61e706e002161008ac2006f47a86d820ad902b360aca83842c3207d066b01dc1d6f1e01e31e406b002229068a030689c01b422813f134066c81d610769c0227084f84cc19b10a6f01da6002b260b1b43d88986905dc3b419ef082ab80aad01da50749dd0738400f50ac9468c5d83b06c48946e04e17066881d662e10e80acf43a82b3b0b1b81d6e3210ad18325886012370a5ec300dba610429b407be81997e8197c283a56d97a56cc1d6871ac400f20ac886805cc2a84c86b88886d44d43a54065fc1d632cc0ad8819eb0a0ec3942ca80ace839c1b2e0ace0bf81da13419ac0a4bc3a25d2e8ac15e75b10d6d01d6611abd85bc0a8ed6d41bf8003c02b2017e1710a81302201b30e7244cd2282b60067a42839067a0d0a4cc8101d7f2c19aa0a4b429ee0a3d439980d854180763ae5681006a47f46c04c0f065e81d3e0abf42b350b1902c660759900a6b83b6996017c29730a8b17cc197500a6203065d368ec10e0 0x106c488e01db30ade069c8e41ea70a9c8f23a07f9c28630e123d067dc8f000720730aedc4d02ba70ade42ca148f0aeac5802ba90adf42ca50ea0a3a819e637e132408d419fc443a42ba30f5301b43c019ff00b9545042b760688018c1a221c1a2130a067fc325d0a0100c974404286b067e832508601dbaf63b0419f294ba32a041ff0001942bb00adc02a6c07a841fef00dba330432e8ca01001a01a42bad0adbc2b730b1ec2fc2b790adf44a82c772050ae844d82b7f0e00a38019bc374128188ac19f76819f9067c87b95d64b0418839419f4067df27b69e81067d18d019f10fc067ac00660650aea849c2b7a0adb02c7417257592c10adf44c82b7b0adbc2c770bc0a2f019b83701240c952180489838419f0700326148122707689d0a1d82a6122822a001882b780ae982b6c0b1d02e5a1730b80adc82fc48c361cca010a2a02ac28aa0ad9c2c6f0add41e700ada4197f064c019e8067906076891074d872329f58ec11019eb066ec3b614a010fe0a1982905c8287a0a8f6176dd2812c0742b730ae842b670b1bc2d1516e067902b710ad942cc2b6d064b029c28a695cb84a04c074c69d2d8ec195ca74a0403729cc10ff065dc19bc075e848e572a12810799c2b3c066e03b6a1601123a84b63b045a42b640a1c41e690a8d2636dd28107ea1d0ed82c1a8db32a0428260ca8218040442b75)))) (cond (Nat.blt j 46) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x1381cba3c00685c7b02be622c131067b02be207c846941e65071c82abe071c0283f65c684881da9066ec00bb0aefc1ef00af8489c1ea80af942ced1310afac4f41bb622bb9da65a06e5f58ec10aae4287c0a0f0196db9da32a040063c9da75a04183f071a8c9000b506122107a882c251e607607be85f82a03b68ca0100da731041eea19537f582e9d5201071a26329d681170754d63b053981b727b5d6812b6072b000ae687e81e7b0b3804902bbe13006ea44075f41c6230b4e406fcc183700db97504bec19ac002b180aed84a45b41a38077ec6f07f048419bc0f60a3d4efc2bb21f8079e42bb01720aab01ee198da75a04282ec8da32a066368ca8137b070f43b2086010678c1bf8c8edb7a047066983b400a50a6486d82bb01f60fb066d83c028ef3b90b2e03f02bb60aeb07c81e7307bac1aae1231670aea82bae16f068e802615181078b82aa70a0a262e8ca810e98218044075c81eb83756a906fce152d8ec184ba32a0419ec070c86c00a75d63b041a2f0ba7528042e9d0a0113c13d067e025508601072548732a059e800c2c3d0020b19000c1e002e59501002170001d42bb90aeb42bab0aea42b7f0adec5882ca70b28c1bc3b140a3b11067a0e804d1208307ae82a7706807fe000730aee04d42ba80ade82ca24d00aeb05842baa0adf82ca60eb0a3ac19e737f133448d83c41a20 (cond (Nat.blt j 41) 0x10a9ec68000b1bc2da01ac1b0074c81a631b70a5d02e5cc201007d81b81ac5d82ab00b1b49807e42ce207ad81fa63029760a9b81d301b51440b5d82ab8079832ebb5ac1075ec3a61060143b078901bf60aee41cea004a82d81eb30a9ac1a07cc1ac5cc2aad07e8c1d2d1b20e9730804325cc20100732070401cc814100a7327042b270a2906a8021cc0810a4e42ae30a5f43b6e52010b2e0296c0b18e612e8ec117c07c941af60b2fe552e8ec10b0fc9b41eec94ba53a040294c9c10a280fed7067b5bf8f341cbb53a621a0652dd4e810800aebadd718ac10cb73080460e98308041d68077cba7f71e810ae9b1d758ac13a631d4e81067e01a2b001e28077882ba5b75d62b040007530304d001f419bf2241bd0b1845be14e98ac107295bac3e6152010e9854806e1758ec1072982964077a81e20076e81c3d0984108041a3906edc1cab072a42b7c94cb73a06dcf58ac1007f06d5399bd0f85bbc255042010bf418720a051f80098530804214c8601071e81cb7006b041f30afb42be90af9c5808cc1f280a2c84e019f37830a4f01e6c201aef0ab9402e610c1070c828656aa0b194e5c00e106d0af9c8b41eae0afac2cf31370afc458c1bbc1f1231136067c44ac292a1a20af946a82e9cc2010b0c0abd3d81c25066bc8b95d63b0531428a20c953280419bd065c88b9d732a05f3a907bd0c2e4 0x184a732a041b2500aa42ce6072881a78079ac1d73069941b64069b03b1d5201069cc00b1e049c1af812b0a3dc02a60acc062ae0b38ca901cb80cb9808041aa60e622b1f30b2c8a882c780a5dc1aa213306c836e984241069c01be00cba75805d52986c13bd005b83e82cbe27f2370af0ac0b2c02cae0b2b06dc8f401d0c0c10abc01b41841cb20b3a829e47c2aae401d7009732180419fb1e92b50ac95b5a20c1eb90b40aec898c2aff0abde5ee99681372370075a01d6c079e8291bf41d6b005a83cc3d879c2ce70a7842b2d0abb41a81b3d071948ec7072d030b09098500abf46fcdc41b630759e1f258e814401681f40b8882bcab49d81ca7b95da2b042ba10af841ea0068b4db81dbca5e874a04ecc1da057ec87ea5b05ef00164070fc1b3726b06df440ab079f49bc2ae5009541204e0cb94180400ed1602321be0ae9c8e06d8021d4d016f700975310469c00e713e0ea13d2b40b2ec29b50ac842ae1789bc8ed90748c321cc2010e873080429a5346f42af52d5c851b10a30afd80369894133c0abb82ae6362079b01d38069c41e6a6e250cc01b2e070d88b1bc830729468c991b8727b5968100795fb0bc8bd02bab003908bc1ea7079c41ea57f00aae432e5ca012ebb94da3b04025cc8410cb940804ba4025500810adb47a800bb1320be079dee7299681228004c01a6406ffc1eef460)) (cond (Nat.blt j 44) (cond (Nat.blt j 43) 0x41841eb8073841ab2141af806dcf25f596c10bb26a142b2106db01b7106be000adf88f8294ab41aea07bd01ef20e984080418c1801eb500c9842041af406bd41eee06da42e3f6e98a41266006f05a4ad01ba30ade81be50f623a2a906b981d7126f06e082e260b38c2c6b0b3f41de007ae88f9d063060005a0acc1ba20ade41d7006d073a02ea00acdc8c81cf20075427049e88e029aa2a706b901b3b12c06da4c882964782d01c74101dbe26506d9aeb5cca810b2f84e01b3507fc663b5d681006dc590abc1b7e0add41be00f12a406ce01aa62790b3e02cf423946e9358ec10c9840804261502010cba408041af100a5402076e950641004f42a2a0af2e40642a806ddc2b6e22e2262e5097540805d883a5d5201602cef076c88c0390234807a901ab106b9000b7dc2b3907b841ebd077f403a6110106b881ea600fec94043a50420107ca02c39fecb6290652d88681004d09fc1b6e0ad948a42f42b231fe0b2e0b846079f41b6d072983f26120100c9844041abb0ad06cd81ea10c94108044fc2f02c330ab925298868100bbc9bc1aac07d0b986129c8681dba7329041ae1ba7d62b05529cc28184a730a06129cc68184a753a041c230f984080401cc414106aec1e770a53108042c2722c00aac2b350abcc7b82ca81fa0a7c41ba4069b09901aa12a80b1f88e41aa8143069dcf986f81b3d 0x4c1a82c7eccbca1c2d790a9cc2bbf20bb42daf24bec2d6c632073dc32e5ce0127d2fd0b9b02d250b4ec1dfe32008bc82cb50e10aeb8ff09c10882ba606fd1ec81df807cb01b317a20e30759498cc91e843880287e8927c0b4902d3a0b9b4025d0cc1160327082c82dea33d06fc81bf42f4006907e07db95439041cfb070c038001f61a21802e5d5012e6330181cf00068043270a718cbc1be7073bc3b6e5e012e410008b8400b4cc2d210b3ec99c2e23005f05e47c0af01c3d4ea2bf2720aeb41bb607dd4bf8b9cb98186706f85ad81cf406fa41d2f07d841be506fa8a98bac2a81e2a06fac2c2a33406ad8017b0a232230b981bb50aeb09b0b0a9a020b3d42b7a0b4bc1df23c9c0017a2cc3210a12e506ed02bab26b418730a0440b4b42d29077c09b970c98418041cfb07b85069cc28106b005d861c82fd07d2e106ec02b652600b3e81f81da20712b606da82ba706ae08fcbe81afa26a088c41cddf001752f906be4aa82ced2b506bc832ea0601073d01b7606b9c297181a730a049dc1c41ca00e98108048b0d2a413707ff41d7b3801712f807808af01bab0ae888e8c801d01af907327e26677c0b4941d790b3ac1d81b7300bdc1b3d07cc41f6d074a4016f1e20762f60b4ccae88e01ba90ae802b3e26006fac8e429c3f02cf30710a8f073744c98c1af32f30b48c1de62640f80c2b6e2b1) (cond (Nat.blt j 45) 0x5d4e982c174ba32a041d2006ce01b34181d7e0fcb988045eb2ff69e810a7f3697d8ec106baae7694a81007802d3a0a1f4bd4d91707132b2a90b7ac2a7d0b6906c49e83b660a0184b732a0613294a810768558418e9165066e82614ca010a8846940481b0e9c2ce90ba80cf01ffa0a9d02d6f0b5b4014c84812af06d882aa707edc4b02c3012f0a6bc19b4006e5006a3242a20a9c8d8038c2bea2ad06cf4cf42d6d0b5acab81b610aa984acb28ad14a420b0bc1ff80a6b84b819b3006e0f0693232a124acd4a0ce1932b33f0e20afa4ab01b3c33c078bcad0db8a06db02a710b5b0ab41b600aa94b070942d7c07c841d2a06bec1b81b6106b00c973404324c860110306d801bb406ebb6ebd96c10a6a81b7d01807ce41bb70aecc1bb8006cca0642fe27c10ab948cccc2a6c33a0bd0af90a9c1b373370b59caa01b3b0aa803b6e4e010b0981fbb0a69c1a7c93ba52a0401b050d98cdc206d9070a9a4184bec2e82be12792a406cd0cd02d642a506ce02a7d0c1bfd0ad942b6306707be41d2206606ce41bae06ce81f3506ecc2baf06ed001af182a683360602fa0b90af809e0a8c1b333330b58ca901b370a9f2e5d50e4106fecd90036e99c12fd32e2f307cc93f403f6d9412a7dba7529042b6007bd01841b3406cd41ba9007f869c6a8a0c2b6f07fac1f63009752304ca8bd13e49c801fc1a5 0x10b7b0be81e321b9078c01e6f060b83b825d4c60117f17e1a707ba86901f740b4a46a06941b7d94c753a041baf06f9c2af1008949e1536207c0b63702ee3ac0790a60bd842f253a90b68c2d7f0b5f4ce8014c84410b4b81ba80728028bd53c3ccb429fb731a60b04365cca010aadc91f306412616d8ac10085212046e47807a41de40b7dc01ff0760b8a82abc0a03720985318041bed00854310499c1877061c09a07dc32e10a011f5428731a04026d26e1fa282d740a2cc50a7c49848ac1c42ab33ba0a0e42e94860100a95270429e706c80180475ba32a041e0cd0cb14bc1e2f0a83622e037b06dec2d6f0b5d41db06a1282de81af1b40b1fc2c7b1b51ed5371ba4721bc079a06f4026a1f633332b52e06d0a73612bf37a06de82ef60b4902d6e0b5c02d747860975218042aae0760b1ac2c6907fc9d6e98a8195ba63a041dac67d186a82de41b11e953300da733046d51b42c7a1b70798c6e001f11ed32e641a0288cf0ae82aaa3243bd3721e806d942cff0a0c02eb65cdd42d6b06dd42e94ca010a2a479850b1982c6407fb5d6e98e811fd67900cb982041b3d078fffb2dda41001c07b09802db03710b59b29758ec106207c3362b436f06dbc7842d633727cedc2cf50baaa5d2d8ec1482cf80babc1df2097542804db025d086012fb0d97528042a7c0b7c82aa4566069dc2aa00a6f829bc))) (cond (Nat.blt j 49) (cond (Nat.blt j 47) 0x1009a49943b0fc0ea49070f43803e8ed01ca30b1e81bab06f98fc42c4cc82f42f260b78c2c680b7f41ff0cb7ed6b04cf47bc1f2b1b233a1f91818e8079ec2d720b5a81fb50e97528043a5d4e0112c37907ab5d4ed8ac1062a45aa632dd68107fa4ca43e81bed32606fb802630ba0abf0fa83d0eb83071f42c740b6f42df733806fac2b301b53a3070dc1ba50b1881fea1ad063bc3e0021500813ea0aa37837a061a04a04a402b52610a90b80f20abe9d0b7d43077e9bac1d01be90bf3360bc982c684b60b5bd2f02c6007ac81fe400c97540418661cd98023f0b60b9a82afc0a0f0032e99410b1854082c3d07f9469c7956888c402b00e023d4d90a0e82cb30afc8cd8de82def0aca86bd40be73a620a04ebc1eb3502a2f0a406c068542bfd1b125f732a60b04f882c6c072dc2def0b20b9982af80b7fc4062b95fdbf969c6902ced0798c32550601a73d62b0431f8341bfa002dec32d0b93ab07abc2dea3bf378062dc6f000ae0b9882af4062c418aa2a2b83d62b0568998478d060c8281002d4e9c1eab0b7982ac2e3f0abc42df8538721a054c6982c10e985380402614d010c98538041fb607dc0260c42010abe42ce01b906fbe532e0e811b783b721a042969008ac2af817d1c2dbd0736d70ac37e07a88da252e9ce8100a732504029d48410afa45f42dbc3af0a0942c392fd0aac42bbd (cond (Nat.blt j 48) 0x41cf61686e1298828100a9c4ac3bc7142b3c1018e3062b5f46742e3e70670709032ea0a010fd1373f136f0b9a90ac5070e81d6907fbc1df856812f174070bc1caa07ae41ff506ff0ad02da80b3e889c2a775f64e34260a9ee63694a810a2b802a40ec062a8365d52016d18d0a83e84d0fb818c1cbd0b2d0db02e6742837836f0b8df29f596c14261a3075941c261a156406fd402f42a1650a03e04c8fb01841cbb0b2c81cfd1223b007aa4998698b0c9c4dc02e350aba0ed8dfd2f89ce632e928113c13e0b4a02a7f13b076b402f227f5d0983d84c0fa9f072e42cb0073ecefcb0b884c13d0788830becd069882813a422b004804849f49e464243bd741bfa0fe0f412e3e8072dc2cae07a946887215242dff284ecb30ec41ea217b3b20b8bc394d981c7106efc4dcec018e10f100db63305d52d8ec14230b8fcd0ad981c3c94cba3a06e8f58ac10b4ac2820488816003f09e0ffcee1806fd43e43bc4a4f8c1cb20b2a41ea017ddba7309076e9d0e413832ea0e010b7dc02a10c411320cba42804029d08813a6079dc5c0e9c1df50075435041c6506ece128c86811f9077d4e88e841e79221362009bc3982b2806fdc2b3c3f600dba7304ea0ea463ae381c620ff3b9072a02c7f06ec01beb062f43dc4901bf736884a521a041c6b071e81bf707fcb23b696810b3fa95358ec1ba5d62b041d65 0x42c7f0a6fc1cea074473072bc02e180c1070f02a90ad0801cbc2832a10a010dba848041a340acaaa16d8ac12e30ca854804b8cff82e7b94ca83a049caa0ed8ac1732b60b042c9520c86812720102892e43524290aebc28b50ada41c76064e42ee70adfc2ce706a070ccfdc2841cb3072951a51d14901c6c0a6d42ef70b1d4282f0b4d82e663ff3230dba858041c2507bb01cf53e93f585db72a042de426b0aa946d729f58ac10c2e390aaa0296885db32a0400b9c41f3694ca73a069ced8ac10050baf40142eb00071403fb2c410062b40ad9c014ddc0102e740030b9d40082e7a00acd0e8fcc4a8590ff81cc1ca7073b42ce406fd41ac70bdf019330bea82fb91710b9b45d0ea033e9072173175172071936e950e4100ac44d50e04a0588ff01c41ceb0b3885064c42fb70b9ace982c640694710f9062dc2071941ffa0788c1c3a072d4afc02b04371271613fb070073a82ce11019300bed82e6a3a50f8097541804f9c8e02dbf0673ef070b06a043b6076aa1294c6810718c02ad2a906512413e3f806d0739d0d0fb59070a90d43d4dd82b660b9c4d062cca0b8bc1c35686a85ac2e3f078c072701a600a7542041e2c0769c1bff071855b8294c86010643bc0c2b76071b12082d3d4dc078c08d000bef8d07af48cc02a94303e9069070983c490e142c181eae0c1c353bc26c12013a3f4372)) (cond (Nat.blt j 51) (cond (Nat.blt j 50) 0x51b91a829260a48802e61501065b11b000733271aa1ab0750a2f0422c07cbc2ea50e0ac1eb11e143a0baefe9d50e410a1bd1ad19cf9c03f6e8c1065e81cfc0a3c0193f4694710a9e82aa2065a41933066c42cf80a2e04064d0ef019360a2d81c680b2b828260a9b15e003241a70721a84694654b428e142fe70b2d490b3dc2f370a2e4fe42fa40a3d42fe90b4cc2aab0b8d0f950dd0a81979073ec3b660601974db3b051981966064c019ae0a2d419313b9424064ce9d32cec10a2c8196407190282200dd0c801941b81a464b042f0befc2a75073f0298fd4bc01c6f0bad02b670bd4330b9e10d54f429a73fe53a3e10768430b5c82ae795db32a04cc0e071882ba40a08019610658803722fe0bef41cfa3bf075fd3902f313c196032f06587276d968107ff81c60001a8bf02cad0bcbc28edba75439052ad0a91802eaf0ad882ffb0b9dd0c14e02e234bd54db63a04fe0fdcf869fed8e810a4990b0ee83b550601065b419320018dd06517a2f74324a743c438071fca0dc9848046b032610a013b406884021d08811ae427082ca50a2a428a7064c019383b54330b48d2070d803672f3701842fb20a9982a68073bc1e7276dd681c8db75a042e0c881cfe0f1065801c3363d073950c0ec81d7295db62a06576dca810b5842ab201a51c3622ee2e94c1c764290aee428bf0bc842cf10adcc2d60 0x51853c41cf1007c1d0a4f54c10d41db90bec51890ac2bf90770dc974804371d4a0143f97cb65a05d72d8e810bbf025d4ca014eb0170bde4293752a42f076cc2fab110942bf30710dc7548050e9d72d8a810bbe02e6c0e1900502f760a4d149d0b01db00a3d81ca6069bc28f41f9065a50e10dd2ec2efd0739c014c80c1002a02b42acd847911482bccf82b16b803f2e9c10baf82d6b0b59c2d6f0e1902ef40a4cc293d066b018254b4101d7a0a4e53892a81d6a068ac1eb8067981dad0a2dfae7e9ac1dceb98a041d6a43f4ad0b8c01dad435075b403b10ab33d382ebb0bbc438220e0902f2c0aee82d340b3a02da907280ac50ac30a2d129c2e690b7d509b276996815280659c31c01bf302f6e7c3b2552011210c1a3974cb63a041a650759428ec075a01da64a8422076a12ec01bb702f6b0bfdc2af35200abd42af70d29e1f2d9681076981a22075981d6300ccc70a03a91b90a3d4193c0aa841da36a60a3e65d6e8ac10698436e5d201064bc192e3f007bc89c01a3b52800407c0db7548040086d1fd0033007a0760750791b33a407e4714751c2eff0aeb42bb70b28c292d2a4754ba3b05fd05880261504100cb752041c7c071c0ed5181c065c4cf83d003721c4195ba62a050c42be60b8dcf80007832a1c8bc1f32095a82d390b4ac400df46b0ca4622e07cc42ea70e0b41eb31e343c) (cond (Nat.blt j 52) 0x175dc63a041d360152340ff0a2515d51e81fb453407cec3ee98e01073cc20b5841b82961720066d91900233482801cf24a5073dd5d420a58019b0066d4007e0fc07c341fc386d073c54cc19fd4a05724770b8817e82dad154c938c1d324a2753b60b0419b30afc81817aa9d6d8ec14aa0ca754804f80007a07834c243e019f947c56e4730bcf82f3c33b47f1660679a529d4e810a3ba9d6d82c1a75b62b042be86f75e45270adb029ae98db52a0400c2fba0020bf84018e898c40183b81f80143a003f2e8c100352a00243f008843ac1ac39dd56147306a0c2f6c0b090297a1af2a7061897849753a054802f300039c1b0dec3a43801a5b53f464066991b038215e84ba073e01f3206790700fda6705380e0b7b02d2b00ba6230434fe102c640a3881d3a1880bcb42f2b0bb07fc11b8c8c3e002dcc9410b32710acec4d01fa532107eac9ac2e7a0b800ddc3941a0b0b4a02d784bf53b460077902fbc0aff02c243135000670e40660645819e54680bff01f2d00fba650490b4982bfc4b4073c94e50f81de2072e0646a22b06a856b803ee9d410cc944c09b46fba7529053cdb8c00604f60bba81cf6b75f63b040061414d10e42f240bbc93d02ee843c073d14bae9fd96c1463c9dba7a04197400db5e4b5531436076e82fa00a480293e21af54e42e750e0b02072c01a790a3f81a6c065cc2f21 0x10040c9bc3f61d2010040690a6dc00c1941b763ee9a810023e75330024af00194f94c0b6068438063268069133341e32067c16d429be5316250ba842ef50b7a02de60e3c16c429b60a5e1cd46074a02976067ac423d478537074b421d4c2014765b10b9c298ec82c10093e20620b3204b0a435060265066130078bc29bb6220b78c2de50a6cd4b83074942973067a029750bbc96b82b3f0b6d42e7e0e3b42b2b5b2067b4507fbc1fa01843f30af4e247400ba213042ea90019080b5a428e10ac9d8cc01857c2c018874327498818c4b419ea078b029b80b9ec1fec07df4254c86010bbb96a9cb97f82dbf0a5c42de10a6bc2b3b0b6c438e95ae0a5bf2576cec10678cfb91c01d25974b21b051b82ea40030bce4008387f01d0aa6449cee42a43f9b0a74aa57d2928819e41c2ca40a6a829220bfb02c3e0b8ac29246250b5a94f81d7a4ff0b6e01853dc3c430bdb42f6b0a0c03ed2b8d8cfd44e01883d13cd10adf05d4da81fe6a85d63b04d84407facaac2eba0f80170a71250a50a85850a6a02c3c53c4f50ef0bfa988c2db60b8a42dba0a4815ed2801fba53a53b0bcbd3b02b7e074ec2a3e2cc0da754804c4a24f03eb07eecad03b03b6a1201a85b63b04fd82bf93f70100a457747c0c2dfd472742f829280a4992a16a42f6d0bd9c2b6c537))))))

theorem ok : empty (outer blk 53 700 54 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 53 700 54 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v566, v3567]
      cases h 2 3 6 <;> cases h 13 14 15 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566]
      cases h 2 3 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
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
