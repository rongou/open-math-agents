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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,false),(3567,false)],[(566,false)],[(18,false)],[(3567,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013705432180401350c43208040133084320804013105432080406803fb710101800fedb40400bd00fdcb50400bb00edcb50400b900edcb30404003fb6901002d40372e941002cc0372e8c100a00fed960402003fb6501002b40372e4c100400fed8404000000ef0403fb5d01002980372dd41001c003661d41001b803261cc1001b003261c41001a802e61cc1001a002e61c410019802a61d410019002a61cc10018802a61c4101500c98610404c02e6184101100a98650403c02a618c100f00b97630403402e5d84101700c87630405402e1d84101300a87630404402a1d84100f300261d94100d280261d8c101c00dcb5504024021d94c10040098747040000001f040261d14100000003c1008764704006e00e643504006c00d643504006a00b643504006800a6435040066007643504006400654370400620065430040000009f040372c8c101f006542704006400d632504006200d632304006000b63250407802d8c8c101c00a6325040680298c8c101800a6321040580258c9410140096323040480258c8410100086323040380218c84100c006532204044a00643220403c80064320040340150c88100b005432004000000cf04018c84c1006004321604010010c85010000002bc10043212040280288414100800921050401802084041004003210504000000df0400c84041 (cond (Nat.blt j 2) 0x1009e2e5884241009daa5884241009d06f261884241009cbf9484241009c3b5484241009bbad484241009b36d484241009abe5484241009a3a54842410099b6548424100992e54842410098aa54842410098261484241008fbd9484241008f399484241008ea99484241008e36d084241008daa1084241008d07ee99084241008c995084241008c2a4c84241008b87f3d8c84241008b07eb98c84241008a87e358c84241008a07dad8c84241008987d298c84241008907ca58c842410088994c84241004803fb72a01003f83fb6ea01003f03fb72601003e83fb6e601003e03fb6a601003d83fb72201003d03fb6e201003c83fb6a201003c03fb66201003b83fb71e01003b03fb6de01003a83fb69e01003a03fb65e01003983fb61e01003903fb71a01003883fb69a01003803fb71601002f83fb6d601002f03fb65601002e83fb61601002e03fb5d601002d83fb71201002d03fb6d201002c83fb69201002c03fb65201002b83fb61201002b03fb5d201002a83fb59201002a03fb64e01005ec3f10ca01005e432d0ca01005dc3250ca01005d43210ca01005cc2e10ca01005c42610ca01005bc2dd0ca01005b421d0ca01005ac3150ca01005a42550ca010059c2150ca01005941d50ca010058c310c8601005842d0c8601004fc290c8601004f4250c8601004ec210c8601004e41d0c8601 0x100ccbf72e8a4100cc3b72e8a4100cbbf72e4a4100cb3b72e4a4100cab72ea4a4100ca3b72d8a4100c9b72e98a4100c9372e18a4100bc4bbb661d8a4100bbcbb2a61d8a4100bfbb72d4a4100bf372e54a4100b9aa61d4a4100b9cb9261d94a4100cd8bdb72d90a4100cd3b6990a4100cc8acea6190a4100bc3b72cca4100bbb72e8ca4100ae2a61cca4100cc7fad8ca4100cbfb6d8ca4100cb4b9b72d8ca4100caffa98ca4100ca7b698ca4100c9fb298ca4100c97ae98ca4100c8f6e98ca4100c872e98ca4100bffb658ca4100bf7ae58ca4100beeea58ca4100be49cea618ca410022a900bd89f89ee61d8ca4100ab772d4ca41009e89dea61d8641009d6a61d4641009d89ce61d9464100a97f72e824100a8fb72e824100a87f72e4241009ffb72e4241009f772ea4241009efb72d8241009e772e982410099898f661d824100990986a61d8241009cfb72d4241009808f661d94241009bfb72c824100ad3b58c824100acba98c824100ac2e98c824100abaa58c824100997b72c4241008926190424100aebfac8424100ae3b6c8424100adbfa88424100ad3b688424100acbae88424100ac3fa48424100abbb648424100ab2a5c8424100aabf988424100aa3b588424100a9b7188424100a93ad88424100a8b6d88424100a83e9884241009fba9884241009f369884241009eae9884241)) (cond (Nat.blt j 4) 0x1012ad8ca542c1012ed886542c1010b21d2482c100ffe18e482c100ff618e442c1012cd486182c1012c5086182c1012bc861d4281012b4861cc281012ac8614c281012a48610c2810129d485d82c101295085d82c10128cc85d82c1012851a1085942c1011fd1b4c85942c1011f48550c2810108bb72ea64101083b72e9a4100ffbb72e1a4100ff372ea1a4100febb72dda4100fe372e9da4100ee7b725da4100edfb6e5da4100ed4fcb72e5da4100effb721da4100ef7b6e1da4100eecfb372e1da4100ee7b6a1da4100edf72a1da4100ed7aea1da4100ecf6ea1da4100ec4ebbb661da4100ebceb37261da4100eb4eabae61da4100eacea36e61da4100ea4e9baa61da4100e9ce936a61da4100e94e8b2a61da4100e8ce82ea61da4100ecbb72e564100ec372ea564100ebbb72d964100eb372e1964100eab72dd964100daffa5d964100da7b65d964100d9fae5d964100d976e5d964100d8eea5d964100db7b61d964100dafb21d964100da7721d964100d9fae1d964100d976e1d964100d8faa1d964100d876a1d964100cfeea1d964100cf4cebe61d964100cecce3a61d964100ce4cdb661d964100cdccd3261d964100cd4ccae61d964100d93b72e8e4100d8bb72e4e4100d83b72d4e4100cfb72e54e4100ca2a61d4e4100cebb72d0e4100ce372e10e4100c8b661d0e4100c82a61d0e41 (cond (Nat.blt j 5) 0x1015a261e996c1015a559a1da616c1015e32f661281015db2f69d281015d32f65d281015cb2f61d281014f261e992c1015bb72f98ec1015b32d364ec1015ab2e758ec1015a32d758ec10159b2d358ec1015932d354ec101681936a0e8100acb135d8e8100ac2d35d8e8100aba935d8e8100ab29f1d8e8100aaad31d8e8100aa2931d8e8100a9a131d8e81015c2592d4ec100a8a56dd8e8100a8292dd8e81009f952dd8e81013da61e98ec1009ea129d8e81013ca1d258ec1013c21d654ec1013ba1d254ec10159e98facac1013fb72fa8ac10158ed8f94ac1013eb2eb58ac1013e32f658a81014f658f2cac1014ee98ee8ac1014e658ee8ac1014de18ee4ac1012ea61ed8ac1012ee1dad4ac1014c698ed4ac1014be58ed4ac1014b698eccac1014ae18ea4ac1012ba61e98ac10149d8ea18a81014958ea14a81012ad2a21da54ac10129a1ce54ac1013fd1e618e54ac10128a61e886c1012821d2486c1011ce192486c1011f21ce486c1011be18e486c1013cd8cae82c10148d886e82c101485886e42c1013fd486e42c1013f6086d82c1013edc86d82c1013e5486d82c1013dcc86d82c10138d8cad42c1013cd886d42c1013c6886c82c1013bc86d08281013b5486a42c1012e58ca982c1013a6086982c10139dc86982c101395886982c10138d486982c101384c86982c1012fdc86582c1 0x101acb72faa6c101ac32f6ea6810189f2ffb6281018972bfb628101aab72fa62c101aa32eb662c101a9b2f6a6281017f72ffb5e81017ef2bfb5e81017e727fb5e81019fb72fa9ec1019f32eb65ec10199a636e9e8101992636a5e81019db2f6a1e8101982632e9e81019cb72ff9ac1018cf65ff9ac1018c725ff9ac1018ed8e261ff9ac1018e61ffa9a81018af65fadac1018a725fadac1018cf61fadac1018c721fadac10198372fa9ac10188765fa9ac1017fee5fa9ac1018a761fa9ac10189f21fa9ac101896e1fa9ac10188d88261fa9ac1017d65fae9a81017fe1fae9a81017f61fae5a81017ef21f6dac1017e57da61f6dac1018a32e769ac10189b2e369ac1018932df69ac1017c721f69ac1017bee1f69ac1017b57aa61f69ac1017af21f65ac1016f65f6e9a810179e1f6e9a81017961f6a5a810178d78261f2dac1017856fa61f29ac1016fe1f2e9a81016f61f2e5a81016ed6e261ee9ac1016e6a1ee5ac1016dd6d261e9dac10179b72ff96c1016ce1dbad6c10178b72fa56c10178372f996c1016b61db6d6c1016f32eb656c1016eb2e3656c1016e32db656c1016961db656c1016d32eb596c1016cb2e7596c1016c32f6a1681016bb2f661681016b32f69d681016ab2f65d681016a32f699681015d61db2d6c1015c261ee96c1015ba61ee56c1015be1dae56c1015b61daa56c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x167967742c4460fcb768043f2dd201b76d95b0402e1d001488f804af4b04ee33966c66e6743b91e546706237d00cb74504ed002dd9001541f88bc3f2d92010b73218041f83f2e92010770b23aa0be1bc07c0ba8738041e438dd27f237b4da73a041f46802d94860157056873a852a076a3a56c10129538ccb99859a401d94d4176e3ad1bfb4c873a047b07e87b8799cdd800d93270403b65541ed95329053e88b49fc02e1d0810b8741804032dd101749531a04e87b54c424100b7634042dcc4201011e1690d9d6c83fb2ca010fecb48043fb2d6010fecb68043fb2de010fecb88043fb2ea0142a33474933e07800ba8760418467400001fc14adeda765904dccdb4bdc69de63262a06074a953a047901871db656c100ce068920f6438426546a97d402e1d10100cb003b6a5415a007f0714a03f50f96a1000005f050d3b699524132b1eb17916500b8734042e1cca0100b8754042e1d52012e76285fe0b832180615298ec1b4c983a0660e98ac10b8540807b6988241547620a0403e96793271716a30b762180402e191814ea5e21ef984a63b0403b659415384b65f26e817f010d55cd5ad594cb000000fc14723793713392bd56c6c02ea1d010ba8748042dd8c2015f50ba7638046f40194c001a76d95b07b654c24101aeb72ffaac1018c72ffb6a8101adb72ffa6c1018b72ffb6681 (cond (Nat.blt j 8) 0x4066642b0763f569a919c15c13951f47a449400001bc10f176e42e00ba97605f99998036a5481eda652905484fe499cae4a3f700b8752043c42e1d4a010f10ef00b975604ec8ed82e1486016f62952e1ce810b9540805e0f422d0f30ef985a62b042e615201001a4fa1d80e6bb07200b9744050858e8391ecc1a43f2e160106985b974a043c9af9baa55298ec162d6233ac00b95400421d4ca010ba7328054975a63b0769f98ec12250b9754805d5298ec1001a83b0909abc370047923d6e27a3620013f0fa88d0fd18b54dc2e1d0a0107e0b337f0a006f0b84218042c6a610824100cb425043f2c860133100390fb989c2c5e9d299cb0f91894fa9562b66b67b0fcb418043f2d0a0100cb94505791fad80666a24402e1d18167d19eb57d5381ae45f802dd95012750ba0fcb548055ec7e05896fc7d82dd48601a975439052902b80662b4d983a0429ddd8f911f149d8dc02994d41271b4da63a042d47f829c2a03f661201b5d984a042a0db803f6a50100b54120429c03f698c1547621a042a15b403bb5f44fe6f95f23b70fcb98804e817dce985c83f2e12014af00b9842042ac86a3b8d974a056f0d9765f98ec10b973280403b45ed6f20fcb73804a00b974004416a4a8476974a63b047e421d0c6010002e1cc81648f10c96e59ec04b65ea5f262a5e85f04f44cfbcfaccfde803f2e1e01 0x10fb2c1b080aa0ab1a8586981a1060c8281618902e5d4e010e1532760b05505d82c10b532180432d50601324005d9e892cdbb003b698c100fea6507f9950e417235a677b1a34a60f15fb5950e416e64ab0cb984804ad11d0cf021cc86017720619828cba4183f5657eb72ab4d981a043bd2548321a042a402a61541985a63b04214c860109e2d88c05ea7e598a621a065ce98ac1953a62b058ad2b4d953a0765f996c1d95e62b042e5d4a010b95218050a4057400a6521058c85ac029484c10e11c29428c824a2cc3406f84710b847b6b457132913e060d01c4adc03b69941060b14c9ee1adee0f58ac1b83da2b045918857d4598019484c10bc0875218041fc1f7b65d4a41087531806d365ce81531620b065ce886c1087310804046f6a80cb83180432e0ca01983a21b044e179f69ba8ac1015cd1a9a8d4c04b402195141060881d519d5bda81195ab9b9832e1d2010f30f400cb984045c43fadd20116acbfea9a050ed467053b53973472a1f71e30a200b86540402e18d0154b863a06d361ce812a712a52da983209042dcc8201417320a043b82d504201347c551cc8681b4d871a0432dd520133cb7d985a06dfa9968175b863a056c98b81d4c820142a614ca41d85ea2b06d3614e8101e0f26e50be43266b4ea5756af2e01250f70f82723e06bf0fb06f06e0710fe0cb4108043fd05d88281)) (cond (Nat.blt j 10) 0x43f6e9e010fdba88069d2d4ec13220fca7480432a1d20123e019e138dfd0ea55fddc97c4036dd9c1edb76590418a14c036e1901c4d873a0403b6e14156601ea1dc1da1d89cf949c3f5c2211e6062a59c95dd5b55852f5fe1fc0e9595c8d54df2ffa62815640ea4cf802a0742a4280a73218069ee18e81114c0032ea101193ec02a1d081019b12ddfc8eed5cccfc7887f44235018b59ad2d9fc4ee95c9d957906ff6ea54a415bf24a33d1e06a61fb42b2330cba748076e9d9641a7b953a0429d8c6010a73108046018986b42dd8c60117a3faed952090403654941316520a059f06a9084062156673917e063ac68bfa54ca4116fd76e95b04622a017f98f129df8958dcd85ec18e80ae00cb87404ea8417e16c017f18e9295f81585cd05e418e60ad00cb974042ac32dd8e013a716917b01c9d3b1cb5cd5d8c6cc182e6334f00fc062a418a27297a90a74bc2a80e65e65b432c37e16051bfdbddbd51f83d4021cc881b75d63b043d4288b0cb98280418032e6160198a732a046f818e616992c10f20cb853805ea2e369d6810f20af1fc00b843406e35d5281d75e63b0404aa1e80b97428044bd1bc4bae365d681b5d974a0432e152010b5421805521cca81012f5bd96ccdac190c0e94bb5756207fb1a06f44b973073a7ac7a87a2446c04982e6106013c032e11010087412052806f81d92c0a0f7 (cond (Nat.blt j 11) 0x41d43f6e16014286bc00ba8220402ea10815320c98218056062e018b4095321806152d8ec1984b63b04326152010c98408043f26120100984260662e9d68184a620a047a9d4e98ac1edb62090612dd4e810c4b9ec8c9c5a08975b62b040dbae65b076df996c194ba52a0727f6de815250c97548045865d698ac100e83b6e982417b8523dbae63b0662e8ca81009cc1962062065a46f1ad975a678187f061e41873009543507b6e50e411b25313660e810680fdb548047c4d863a055dbea65a04ca1e7a106f204b363fa9a81653a21b07657a8ac17220002614c41268064dd3061c018741b1060f8193e63d40f84021d4d810f81c1942e54c6013c188bedb7329055b002e1cd810b87538049a54dd8868126b7320158802e5d50106034025d48c1771127008f8192d241866061a803b6e54157057a7b306f7fd0fdb8480403661081276e7a9ac1ea654390612e54e81268b9da65a059a807a27782403994d41db9e65b04000965330402594c4100b96540612e58e810b9532804183677a0018e467377b7a57e5225009765305ac07bd6ed69d3ec193c0fdb988041835060afb6e596413fdc4d953a04321d0a0100db95707b6d4ca414c3f6dd2011ed74b962a05d2e54e815a2edb950907b6e54a4100fdb84052cd0e43f61d2010a76218055d7729d964110036ea141edba959048c0dc80 0x163c0c1b18f989039cd98f0ae1c186b736064acfc03d4076863f061e18ec02ea60c106a26a63c6220e50db8748047d8ba04c87dc3f0d8c18b8302ac406880186873306480fbc2e1886017efdb7ea6b04ee4bac4bcae5c9c0630061d418b50c19290649418fd064c4da63a04c9dfb96001976264063c4aa032e5d2012fa067a49d51cd395de81866060f8183c5e523c4a52fd2a323e62100a973504a846df2365d68106a060d96fc3214860185b932a04023e063addd419700628c30649c1921063b55e018375e02a227ec5d974a049f0023c6e8736065b803b6e941061a90067d81800298814100a6207055e55f41a34063e14bca72300a630504f882e18c20100c874404321d06010c8710804ee87e65c6882c11e00c84108057c212e5c6810ad008c018bd2e7066d9af0196226227454ba63a0612e98e8143e0b97418042a47c97ac794ba4998022c062e4b8c19b2066e5d8c193e5f6061c4187b0678c0299494126f43b13d00b9742056a82f48060b418250608d6b088f15358ec1db7e63b049a088c3150860154b732a049950a01bc32d4ca01db5e63b040066e929418e2062e8ba81ac980b8c1fcb81784af00060ad7b818710ad2ec1e92b90658019343e60fdba980419aeedba86907b6e9da410640fdb978042ac3f6e5201064b4ef56edf6ededba62907b6e9964100dba65043f6e0a01)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x10cb863805be07caddba56c1db8e95b0432e14a0176cb85a0418b50dc763804031d8c810c7631804299486010c65218057a69b2e1681dc6e95b04183e0fdc638076e3a4ac1dcfeb7a0432e08201ebaf98b041ae3dceba7a07fae0424100ba76704ba63b81b04b0dca6380772ba5ec101ee8a91bf599ccdc1aa47f8663065f8efc9a959eea54ca414ea0cba878076eba62c11ba065d41a2c066a5516d179edb865905d2e18e81a76b95b041a7a0ca763807b6e0ca4100ca87406932e0e81dcae98b043f72920101eb5eb0d883f1d8e0176300fcb74040372dc412fc00edb7504bf06acbf418694a03220198d9ec49819e97e273767f67d2ab062e046692382ad32a06123962b13e00b974604183b7323a4069f8dbc02ea18410630647717732394312ea019f018b56787c2a19e9cd019e433f1230fdb818043f6e1e011220af00b981205700b9852041a751f30659c19630a922a6150e4107676d18df58427062c9dde1ee5968142cc8d965a04321d52010c8541804ae00066e8cd43e90069bc1961a965439059b43f6e0e0100b9832049ec19ad6333d90cb975807b6e58a410f72a8749621a04025884810e60f608741080432e48601edb953905293b6e482410cb95480421d50601541920b04026f063f0c9819fc0668419ab6277fe068b0025949410c32e596012c3acac5fd01a24019801879 (cond (Nat.blt j 14) 0x52edc743907b71d96410a000c76400431d906015ef0fdc648043a039dc0ca86280432a192010e10649c18bf0e00c762180431d042010b2182a81eb1b6e1681eba852907ae14ca410ca8538040064d0192c76a852a06ea3a56c1001869068f418a76f2068b5eb11b8be57d89b49c0fedbd8f981b330b157a0b2069e818dbdceb98a07ae54ca410ae07406af3b72196417ad0fdc988077254ca410fdc76805706274c863a040372e4417e406c9d882a0ee4ac115d32a0e81a76c95b042c03f729e0100183b060f0029d8c810a9cadb87a041fc186223300653100429d9060100a76440429d8c2010da76380418736be067e5de10e8b95788394ec81aff70f067cc36e18a010db86380436e1920106399a958cc187e1efedb91090429d04201243f721e010a25a8edc7629041883f71d20139d3214e81edc852907723a56c1638521a0418e900182876b42d00cb872044dcfe98a04ffc03721d0111a00182476742922700db87004196522722a06185ab019e72b35b006784e801aed224061ed44f025876cb95a05676cb52a04182f853b91b058a49b85e92b07617a4ac1daeb87a0693614e81065c807fb37806b9418396a4066fdcf9080aad6a00254c94152f7b1dceb87a057111748521a052feb8529040062f818b427ae3e56c101fd1cdcfe4dc41abe5297357ab069a403b6e0c17b6ffa6281 0x17f033d06bf0be802dd94c17f3064c1dec1ab206ad018212a10dc8748056c17e96c8192d0628818606b86b6a94b53b0612a58e81eda965906a5ad4ac1a96b50b0436a5ca010da97480436a5060173233b72996410dca9480477f806986136a4e81a9cb63a06a4ed4ac16f7419320a05d24c868117000361d0601245b21f2d8a816f40018fc76706a8213298e8100dc8420437210201068d6125882817eba62b50b04361c860187ca62a04027c2a81280dca748040062d01b2906aa02801e42e3fae196410018b2062c418f073b069c01a767f54b742f06df1b06be58ad50ae2b929fc5212007807c1221240f71250dca418042b0029d048108d802d98f4384ac4006c8018af063b5ce01a6d618a1fc877ee3c3f43fc484489fe01af60ab06823e7e65bedcfeb8a07fae542417aafeb965907fae54a410cb9628059f5bdd9001afa0639dcc1cc81a6b498903210860106bbc2910e9cd48df73aea2810f00cba84807aea596415b684a962a07aea54241eba952905bbd9d510018a17e4280329d8c100dca74043c5fa01ae607b61290032e1d812a5062f031d8c20146f72606984fe81b677be7bc26362aeb95309056ac3a420bd0770bc27d0ba0ad00187a061ed0b5ca0fe01b65062e5c901a3f7be4a032b6280e35ac0e40a227f2a2075068e56c0183206bc01aac069bc1b5456a1ae56c10e10a7)) (cond (Nat.blt j 16) 0x418a7da7eb6b041a7f00196806ee4bdc18ab56d3f8677061941bc1e18a59c418f900b9523042d81b7036e076061a019a57f006cadd32d8e81062b5cb5d3258e81edc9659044818b5c9c19a07eb087421805d32d8a817772ff06a06c00cba7007ae9d9641182d4031d08c106bec18b400cb7400418ad061dd3c1fadd2d486814419f3dc4e52b040062903fae62010feba8804186400eb9650418771f96eb0a87418047067b4006e9fb29d9641065cdef81af32e40dc7418040371d1011c183e0a81f400fecb5041c5d25486810feca480419e6a4cb93a06e4f94ac1001b7e6f4061d8ddc196b7b606bbd2fc183c2bc3050a800dba8005e06989f0614bf0620637750da7218046de9f2d8a8173f001872373061b81a61060c819677b206b9c1aeb061a2a12d4ec12cc069f803729001a4d973a06932d8e8106eedce1cea125886811b014794efa5ced4ac101ba419607ab06b801ae40619c1a3a061ad2d258ad42c154fa5307c0a8410804183f849521a0436a1d201066d36bae6281d96e52b041a72a4d963a04006dac183d4ff3aa6297f7060c41a418632a9060bc2cc50ee06d06f07006e0716ed7672b700a7653069f2e5a81080060e93f0e9c182e0664a9062060d98a04060b01c40321d081feba959043a41a0006d9418f44a67a1060ddf060cc1bc18c03729c01068c4183c4f83a3622 (cond (Nat.blt j 17) 0x47b07ac1be03be06dd418f8070b01bab06eb46ace06ea41b3335b986d84f87901bb90679419385b0853b92b04edda8f1dba56c13b76c035d8d010d7631805c9828835cc860106ca07c83fc7fc3ae9ce013a773a862a05d2a18e8174a853a041a62a85b92b0435d886011a41ac7b50019ab066a818f006b8d80fa0787a6068940371d08100d7640041b2706c94371d02017f71bd53a525071c819e6060c41b6c7351f076ca95a05ae06b81b65063c0193e06dec587ee54ca4123600b9533041a6906cdcaeb9b04036e49810d65218046affad4ca410dca878041c2dc76eb5b075dbad6c1953cb2b06a172cac10fec74805bbb5bb25681ecfb98a07fb24824106bbb5bb21681853c92b041e836a14e01001be5065d038c1b7d37b0a3061d419b27fd06cd818b75797fb32306da81bf04240cb864805a88187007a0a3062999f18d019af0649018e27361c180184606f81be8cc002ea18810a84218041a217a606984cb62a043943fb21201780065b81d41f99dc2f42162637062c55ccff818ff73167d2018bd066a8186b62f0629c1b7737507d061bd481fec1b64076641e0006ef8196d062c15c8ff41d01f59d818fe73067c061a98b9cd074ea070dc1be0edc53290419a8066a9fcca0bb06dd4dcc1ec186d7f506cc018b32fb2072c97a1128329635074076329d314ec1311064c0454369d0601 0x10d86218041ce75b126773007907c0a0caeb98a041a20a86cb5b041c2642412c063f819c2e01cb5066f01bbfa84cb3b041ee54ee4ac1076062a09901c740729836a18e010da864804036a1d010da84180478dc441fca00b9203041a36a83cb2b05c76206dcc407f0da8548061532cec10019f21f906adaea14ca410761e90085312059b953109040067b41cee841920b05fa81d9042010019eb13a06fd0fc83e818ec068a4187406ebd50a6072855f41878568072d41e1de08cdbf08d0192e5f02201ff071801bbf06f841bed067ec196e064e018e87f258b2321721f8385c41cb35e41ac3ec1ad1ca0ba0feb87806e1ba56c11aea7cb86a04e0feca7805aca8e95b04006794192a06bf55881caf0688c186e06ea41c9dc9599af81b27070e81932145ad6f8f9b61ba56c106ee04cc1bed3eb576061c48b1bd48b418e122b1f10659c1be606e881b3a06c8a93618e815b67a21a80019e2067c94fc1cac301a20061ac1ba606f76f064be1d2e4ec11675ba3e26ae74cb53a0402d4c9417e8065895c4186c2276f0228070d018bc16612e06fa0f983b818e007a071d5f982a188601072985fc1bb22251eb0648578c7cc7c8906f81d32e0e8112aa76cb5b040329d08134e5363c36a0c6011b2831b90b041d8c42010019b7569061914d01ca1067d4186006dec191d907fdba088018fa5bc126))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x106de01c34288b1398195c8c1baa5f3718f0c067c5b0698de0dc985804bc8c341a366b806bfe54eccac1068bc1d625730708019ff072947a975429056ac3725d6010854108065d32cec15340d9741804006353400ba952041d394bd636623073c81b6f070ae54ed8ac1067bdc8db6f906e808897a52632953ba2b0419e64002e98cc1068dc3faea601068a9ab01ca4a9653290500dc9658041d35ba6542905dd41c770d8754804365d52016aba975329041bb90875308053894e588281600194c4c1601aa606aaa58f2c6c1d96eb2b0613658e8101162553b6fb6f71f1168010624064b18d019e65f152100c984205280b6f9dceba9a07ae995241feba629041a24eba620905d9773fae68152b0fdc8480436550201063b97d4acc01d7ec192506cf97a01cbe066f41c634fb067ed7cc036989417605f752706a8437261201953a21b0418e4edc9539052b8325502015275ef36b001a28071f41a66068c169419bf065c4196d062c41cf206d801bec06f985dc8f42d5ed48bd6a5c841b6a7889c7882901aec0ef1e12600a824712c06df81b6e06d9819a9b7216815fa1f24205f91ef1ff953b10b0654ec86c1069bc1a73853cb1b07617acac1228001a22066e55fc1cec0698018ab06f982bdebc8a45c48dd822106b9801948481065981b395a26fa06d8c1c7607d065a86ec3a028761bad6c1 (cond (Nat.blt j 20) 0x106f8c1ab206dadf7a073006bb5d72d8e81063941d76002e1ab17881cea347bc2801c77679075bc19b8073d16a41cb5076cd581d068c96f5584dc90ec81ae07b0feca98041aaf06ab5e85df5dec6949e83fb26201eb9543906e57a8ac16b006206cb41aa6c9ea65a05952886c1002c5a941dac581a2b36b0e87548041dc1cec0785b552700dc97604371d52015b80087540041cbf00dc98604372152011e2073c59b01c6a33907006fc819a76af3690dbf41cb6070b03fa152011c0069d403fad8c106a85cb63a0403ee99016fc00feba7041a77002919e01ce0075fc95a94fb071b56b81ca100ecb630617ad8e81764075849941a68975cb3b043725d201101a7800feba505d941ab00688c18a90618c706e33420cc81af8d96ea2b04007d67163e074d14941d7807532180419f6525071956981cb8071e403b2e8c172175cba2a041ae7415320a04cba5d2886c132b062d802e884c106af81aec060dc1941980076567559a98dc1d26072f01d6f075b41ba368a908dd65d3c41c3f06d8c1a24067f1ce01c1cb81bb55fe067667066701b2b069b987b0641a53fc1a626cd007532105b8cbf4b00b6203041abb0ff060d03725520111a32d6e5549621a041bf3ed96209041800068981cac256cca0d8541805afe5cf2cac1d8ec95a061365ce8106fb40075881ad8fcb067e5cb54f18b01cfb 0x6a32cca811448c1c803726001187f01c6573aebd8ec1d9eba7a0401236f7068841c3a7f176565398ca75a06629d5281627edca76904784a732a04372a1201001d3b067ec1c34067a44c41b3e0085436055c936ed4360985218049f42610860173c06689084a752a0400f86ec7918419b809754180425d4ca01062881d34067d01c2d067898801a84a9f901cf1072fd5b55a1b9d5b002dcc8c100b7325043c03e61520106ae5ed5cd5cf4032d8d4106cb4ff81b7720906498b30369d5201079da7e62b04c84a721a040079345c41874066a96cc02dd4dc10ed6e1074ac19eb0709019b95f70611217bb073a01de8072d81c95901a673a728187995ba63a05589af54f819a24267ae72e06af01a7a06c9cfe29d6d8ec1a85b63b05d6d88681732b60b0436ea120184a751a041b82610420100391ae17b98068f8dbc19aa6819e206fec19e45b5073841ab877c0708dcf1ccbb65d4e4106ad5b42c1b90a60668cd06aec1ab97a97a76bf2a600389ad819be6e6074a1a8c1ca13703a05ec5819e006fe56cc1cbd0aa201da50768c1beb06ad819d4e47068f02d42a4db4df01aba7a07767a8edba3290570699e5d6e8ec106290ea217258e81edc962907727a9ac106ca01b6e065370372002f1ac02902075f41cee5e6072e51387ccf14306dc4189e88067c075ac1cf75f75e07f55be001d7b)) (cond (Nat.blt j 22) 0x42905f16c406720688032e9d60116973d5bf0769c1a67072801a3506bfc1baa075916c9ab02941bfe064f4617d0d98548052881d81a3c7f4075f0182a7b20739c1b3606fd41a2e06e8c1bed07fa73b62b042f4ba65369ce8185cb72a041d8197907700591ce01da263572c548721a0432ea1601068c84d43c04fa572dce810608c1b81b7c065d40160734075f10074b59e53883ad6dc1e62068f1d901af60788c1e2128510182a5733e820219a8c1bf17b67ba13032006dcc2d8196c0ba077f40eb9542904c12e06c98013d731075e41d2a67600d9754041dfd074941e3e666073cc1af262d06fc41b340fe06ea4192c67f0ff12f06cb01b220d95418041b270f57fd954cb3b043d83c43dcf88215086010f46285faa62b20b043a41b7f004ddcac1a35071b81b2b7ef071d81df8077e8706bb5be18a1ebde941b294e006fa19e8206cbc3e43e81b23004d9ca81a3273a074c418207f20cba65804032e6081074730954ba3b04bd832550601130002f01c02070e82d96a01b800630bb06f1b3062d819ec5f506413072463a0a4073bd8843bc1d6e068b81c67067f1bc41de006dc41d2d66c065631076061a819e66d1e425d50a013ba067bc1c2c067d42f4296572e8e815c1c35070c41c2f066ea572d8e81061d725798ec106d9e54ed82c10658e172cca813802614c81066b436a08601 (cond (Nat.blt j 23) 0x13170e007e0dc952805b0dca85806572dd28195da84a042d5d0ed82c106f0b30698006bfa73b60b065769d281068e41d2a0d98218041aaa001aa50b10741ac85a732a045ad07f6006cde9c1cbc064fc1bf4068fc6069e41a69072d01cba6a4061d44b45a83f7216011a51a9feba609042b419ff0cba328040076a9d072c81935069ac6bde8c1bf0068ed04b2072e0193b0c87328041a740e3069901cb507e06ec90069988c41b2467f16d6af6b6381988068d832d4860130015085815ed5eb12200b852704406f981fc3254860113895a732a045f05006a1df01be90768c1cab068d094ab0db7528041a2f063bd9e019bf066e41f82b6632dd681312f01ce55ba26e9f98ec10d95218045de572cca81131010072a41c9d52d8ec1072a86859c8581a881d7c072901927068f5dd41be2068b432dcca014a30b5068d818e806e9256e18e81076f41a7d072d81a6b06506ed95e63b0403254cc1071072f371798ec106ede636dd6810dc54180402e180c106f066c42614c20125532cca81008543105cf8255086015019f32836a10a010018c3f818f9068bc5cd9904c9d9c1db1069c41caa068fc1d6e075801d3c074e97a8014c84814c18fe0a76737635e85e4068a01e096025504201060098541806576a0e8100d985404e00c985405cd5fe4182f301b3b06bec1ba8a84b63b06a0ed8ac1 0x1065b81d27074b41f21079901b24074f41af27302eb74cb32a0430a03dd4ed82c10fe06aa03f40070f888dfdc19af076063a5c077f94981ae916912e0e86f40fe0dc9828047f8f941d6163698a532a0418650729850db75480767add681727eb7f63b042d87841e801fd7f1077e81f6dd798ec10fc1320f9ba5e63b043dc32e94a012f043f06998a9c5b425d48601c75e62b0401f77eb7b807a9c1d24074804f44881c3806a8c1cfa073f81c83d41dc07b707a981d23073fc4f04841cfd3826150a010f9073c801f47e8073f419a0070d41aa0073ec1e3206bc81d2b06b801af07f8009854305eed8d002150cc162507e062f01a7006aa01fc2c429c0068a47c5f941aed7f57b207a8475a20cb9638041e34078078f01aac070c41a7c071073cc1938079d81cf9065f01e7c073f43254ca01073c01cf66e01ae6f9076981dac076a989256e99281b95e64b0520a106a8d4060bc1a7f00ba737043c870e3007adaf06a9efdbd41da206fbc1c2c065c41b41aa7176079073d01cf2073b81cec069dc1e77065dc4801933b95e63b041aa0701da7076957fc2614ca015c1c2407100ba603041a20068d990e172dd2810be383b41a7901906ab0361cca01064b4795ee41e2306b8c1cfc06ac5bbc1d7c062cdad8037214810dc8528052074e01a3f3c6db63ae9e81179a74b63b06632cca8120329cca01))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x1060ac1efa0a05fb07b07ab81b2272107c844d8193023a5f3fa65439041d3e37b3a00c875380418e8eb9fa6b041c233e10c7521805184031d9501dc7ea6b040060dc182407bcc02994c41733225d9eba6a0767ae9681ba65329041979d9ea65a05ba419f4a53b21b041cb2001c85573078948f01830067b8025d4cc1753b62b0539568c8881be8064801afa063f08d8182b13a070cae9d4ca41136008e0182c06cd0183c7f907ba01b97a41a41ea406bd01c79729078cc1d65075841d3f074ec1d3906b901a89067905f81ee25e50ab0b9203f458c1afe53b1c18fa1a095cb64a044c963fa077c81d7666ba7cb63a044063f030b66c329d52011a816b47a1320a513106a8c298055673c5c3b07dc2c0006ba4182f18950873b001e2d074d48c8182606cb818367f307b881a178c18c1e7e06bb81c7306af82cd4d41d3f074ec5e04f56fc193727996c10d95328056f01d31079d1c847bc1c6b0b806073174706e881ae600ba7300418f975ba63a043ec036e608138fc01d6c735060a767a9d681ea7f63b040074b41972071941a6222a7fe074cc19b6071ac1ab607d06bc06804841e250ab52d7eb07ae9d981964074c5cd01de15450749c1ab408754280432dd0a010a8b74e63b042b490759802267fa074bd9f01c61066c81c6706ac81e418ec7c1a74077068f9f9c1eb6074cc5b04c429c1d29 (cond (Nat.blt j 26) 0x10065303041e81e7a101e32441df05e87a2076068073072a49cc19eb274278feb6309041922003941e01e782213654e81078bc1e7b5fe174079bd99c3f654e01341dec2ad77e4c1e7406284186e07cf5fa4187e0cba6380419e6081c49cd4dd306dc9e61cd5755627f070e8aa0196e003841d17881fa4079e0aac187f07185df04add52d8ac17ed071e81d35065b003ae99412a527c0080779c2f81c41e755f8079c4aa1de4187c31d5254ec1127eb7543904025d504175b974a045a403ae5d41063c49cc1c6f266d9feb7a041c7a7e0061cc02a17721c2dc1a96e01e68061d41b7f076e0186207ce01b75064e403b72541077fddd01c7400dc9820419b9068ac196106385bc41c2d066139184e89da7e65b05c9c1d71009f41871060f81f2d0b362d00d965405db432ea52010645b2079881e64076e8182529d4e8145c066d09854941b6040186b7b8621077ec037211812c572213ae9d4a41a75b62b049a81c25273064e40276061a81b72061e9b9c1b6e07ac818b80b527206cd89b56fc9ad78005fc077d89d4186906dc418796e606db4183607cb01d660c18b70b427126c0e5ebaf65b041ae007b009cc1867060d01f2a075981969764ba7e65b049949b81934072b41aa8a75b60b06632d4a8106bc02ec000fdc960499b27f7128100c9840040241c63013078dc9a8183e77406d98186e 0x41bf80648018bd07eb04c9ab44b41f6006ed1ecc1f6806ee019ea072c81d3d07ce81a402e1d4c17e07f2301ba3067066063b0182376c1b306fccb06fac61ba0638c506fbc366102011b30085402045d018e62f52eb2ef2f07f42f15e406efc0321d501003801ee42f7063ac1bf3063ec18b807e9c4b5aa04a01f6306ecc191ef1fb818c1881f351c1be71b6062fc1ef47ff1af06797fae9da413ec00eba75041ebe063998b07201ebc072ac1d803b725c12f00fec948045b902211a4b73e62b04193c060d41d77002e81ebe2f1063941bed063d418b207e8449da884881f3d06eb5e7b67e875c7f91a907ae818e2762074c832dd4a0106de189c32dd4e01007532305cd802e5d44107ad01f2b06fac1e2406ee5ef81eea2b02e00dc953804a98ba01f22066b859c1bb226a071e81d2700985360403fad94106ac802e988c11a3098320804e06ef01e6700dc94206536a0e8194dc83a04682532dce8117a83cb72a07fadcca411a106bdb6badd681853a62b0653694e810985318054e9c868153a621a047b41d610036614e0116d0d95318044d94e1c868195cb72a041aeb00ad818aa06ed01ded7a7072a8196e077d41cae27817a279064901ca200ad418a9061d8684a958f8192f003a81f41ea16242b4062a01c6a345e8607dd423d045fdd2075a4a90014acc18a7061d01f630e9303654c201)) (cond (Nat.blt j 28) 0x41fee1746ef16f07e881bf67f5066f818c1bf4068a08ac49c1f2700dc98407b7210e414fc2a000c87400432588601535feb9629052cc0741cbe16e12166f3dd4ee8ac1072a41f24754ba3b041eff336064a81c32064e81bec06881e9c192707fdc18f7654ba3b041d68060fc28373fa07f95b985981f7906fb5fb1b941f3007798029884c106d81af019aa066d01ff13fa6eb1c60691ab278101bfa4f40ed4b12a1073c12b81dad0ef52fdbfea6a071f6d9681011a11f61f25968107ac4bdc19ac003e01ef832f0648c1c2b064cd406f9419f97a0064801ff00778019a5075881b3b07fb2132d8e81063bc1fbe1646be00c965404707dbd0db723a9ac10dc841804007c94ca818fe060d01c26064b818eb07ee8581aec4ec1f6e06f89f841bf23c1be0067d07079a43cc1ef377b063ec7dc1d3d07dd81be6073801d6b71e00cb75205a06ec4400c9756041be84eb064901cfa06680197e1ed0701a56a895cb62a041b3300c9818fa0759c1c22064a818e707ed84f1adc4dc1f7206f89706eb98009753105ff03b81eee281bbb067bddd818f607f981f20060bc1f6906ef5ef01bed00db980041e6307bc59d002615041074d81cb90c95318045e5a8a54ae82c1076c81db006cb41979065dc197b2b64e13ef07a889dfadfe9ac1d8eb75a06172d8a810d852080400e507b941ee92fc063c01826 (cond (Nat.blt j 29) 0x419600a0bc18bb07aa01f6c62d63d07da018705002ea558100ba6550402a595c1241d38071e81eb37e9068d01ebb067c832e54e010075435044cc361d4e010f8753804d88182307f981a3e067d019e40e8375135076ac1ef9077c4bae58ee82c136675cb62a04be41ba2539621a040374065a01c7207aac1a62da7ea6b044061f419f5065fc182a067cc807ca81c6f065dc1fb9064d1ff04b81ced06ab41aa787cb95a044b801d50c011294a34a812e5ff53156c62f12b4eb00dc01964071b019741432e54a01076c01fab078f01bf700a975704369d4a0100db01960071a01970064b41ffc0a08c1876076b41f671a26fd17d07ec01c240608c1c3413507cd5a8c1c41c22073c81a367bd069064f41eab0a0b418d62c67f4079841bf4077f41aa697ba65a044bae7a996810d87528042f363ae5e8107ba400819bd140366064e81c62065a81ac1bfc068c1edc4bc1f2f073b05f19f5d405072e01f334419372330649dbbc1d3806a8019625f17ef529070b1ba7b7254a4133d84c953a04030d8c1937070fc196706806fe41a2d7b412c07cb01ce917967a68d849753a041cb407cbcd07cf4186c0648c1ff26f317307e981bfa7f9070a9f07a84e151e61f2d96813280f8754805fadfa419bc066b0cb1b8c1ee14ac0b34dae18ee88681076e0033e064c81cf44f40fb061a01c3a0658818ff 0x106484de4010c4081061f9cc6e82c1973ba2b04365cc60100032151c152423f07ce418fbd8ea65a041be3182e803b6066a818c1d72068b01a78072c819ba063801ff20629daad3b59841f6507a3a900eba63041a7f060995d419a6068bc1ebe66607e8818ee00ed019a8061075c018a50695c1cb0066e019750a19018be07fc018f0601ebd069f81fa1093ad8fd5d018ed068b999403b30669c19740a18c18ef07af01fa0072bc19b7062901a165c1a7d7e663b07df01cb107ba81aa1061064068a41fef0a0841c79069e45c0ca41de630c9818ec664068b4406efc28700b60a60d85218053fb63ae568107cc800653b0066901cac066d01fec065c42860063b01eb907df41ffe16d062853501a7624c8c18e9661068a90072b81ee77fd069a01eef068a018ba07d9c1d22974ba3b04db00371d50107fd18f19b01d3406dc81de100a6545041ea8069ddf818d49d41f760688c80758c18f00cb621804d9c8cc187b54c963a05532d8e81337feb620904bb41bb3077c0ce8186a00ea0197c0729019ac07fb819690a0e018e407ac41f75636666074b81b6c0a1ac1fa9edca329041dba24c501d63072941ebe7f4068fc1ee6067fc19fd70032e548163f07f880325d40175c963a05d5328ec138db0b9d8f41901baf954a21b0419ee2f2331077ec3fae5601b96ea2b04037f065cc1c7b0668c1fe5))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x1c8db95a04325d06013ed062da1325ce816803f30679c1cef067dc18e4061a11060981ca906af400cfc819e6073b819f60a706d6ab078cc28380638c28e907f941fbf07ebc1e61078f41ef907bd41ef3071f888c287e06df8283e0a0d81827072b8182522a00c9850041ce906aec1ca723f3c1e2c279070a48a88b01c3f26200fc019e4073b81f27078c4183d0cd07ef41fad07be41c7c0a1f01b7c85da64a048ac1f64069ac064283c1ab3ee067881cea067c828346c96ac0c1ec1daa073b01f25060ec1aa607cb41a640a36a7063e01fa50a0a8611aa0ed4d84193c141b41a6a07907bdc1e6707dbc1fb7081e21075d01bfa06ec8df4ef4dc40683fa996013ec067802828073a019f00a16a500975420402a5d54107707699a901a41e6306e8818f407e84025d5001064dc1ef207ec8ec01a6507da801d50981974a62b0520a0d4690ce8282d00a9653041ce407bf41833069f81f25062dcac8db52079ec03ae88413b83743b33aa3b406e9403e4066e01ce0067a01e59f418b50c1c7a0cba9580418e407bb04b803e2066d81cbe067981ffe063ed9cc1ded543761b04c0729cedcea65a041cbe07bdc1aae06e071060b41a7807bfc1a3800ea7650419f7068d41d19e018e907dd81d7506aa4aadfc81d31077c81d65060d199d106380cd4df01ee807ea0784cb73a042c4287b06fa01bea (cond (Nat.blt j 32) 0x1a63b91b0713694e81549cafe98a0403fae5c167447c0feba6805db6e1681eb85409057dc32a15201639a85d92b0405c1e3f076901f77066f02929067818941a3207df419f467606dd0186007adc19bada5e92b041c2f63a521a041f25014078f135c1e7a0739428b1076841f74066e42926066f721b656c1067c19c403218d810c83218041e6167062107fcc1ba80768803b6e4410feb968054eddb6e5681110c8507a900401e73072f81fef075fa58ec86c1078b54e13ef136a0e8107a86a0facac1009078c44201bacc84d63b04fec1f2e07fd026fe064cc1da906ef419fd07da019ad0679428fa066c40181d6406af019fc0749819f907cfc1dfc004073f40289066d80241f3400807cdc01c1f3c00607d8c0141f6c00407dbc00c1f7800207fcc03fd067c418ee066f81cf9068842c9ad8e31e98b063f81bb31c1b376b707c08ba41df506efcf80e9c1e7200ff019f0073e81f33281cf8068802c5ad419bd34b7a506cd866b607b079dc1926370009854206632e56816a50738018fb0a2ec1eab3a907c8c1fe3077b028606a86b80768019f606ef96f4fcb25b68ac184c963a0403f7067ac1cf3067ec2b1ac061418f807c801fe02028b807aa01de90798819b87a0064841fae076b4283307fc819306a8072e4588193a06b84b8cb90182a075a41d7d067cd9fc1a56e8ec9a8c1cb7 0x59bc1be463c00da864044062d7a54c424107dccd0c7310805ba8187f4e97bb6c007ac42b01eef074e8286b0708001d94dc1da6e95b0418b100a76510403b69d410da75380400a20a30a707aac1fc298280293007ba41d340a1a41df007f8c1a280a5d41a2c069801c2457c00c76340431cc86010a18c1bf8076f81bbe077c81e6007f9c1a7c6f72094ac281bb86701c287900fecb10403fae5410629c18a8c4db73a0418a86b806acdcee14a810fca648041f6c3daf0007b07a07a8c2801e01de807eec1a200a5b41a240a3e01fe1069d9bc41dec076e0032a1d81cadb98a076e54ca4106ebd99ee1b656c107fd41ebd074981d280a0f41a3406fe0329086016a506ecc1de1078d4186b6e800dba42041bfea4b862a041f3062b0dad07257cafeb7a04187c6ac001f3a07d89ab1dae14a81001cc1c01b41e7807a801a2d6af66007ad81d210a0c81be7076ec1e2f6b0738521a0729b656c1eda8529043f298e013db918a1b8bae14c6416e04418356a2001a81a41e7206d07ac01cfb0a39c1db707ea819ef0a4f019f3601a276a865a079e9aa58e97d9b9d9e4282c06f841ba7076d4029d8c0163706f981a6400cba760403f29d0107eb41876066f81fab6b976dba5a05a4d8a01b7d5f56bb6402a18c81070f0182f073801c6e0086313041f2000fdb93058ec1ee55faa53b91b06a0ee46c1)) (cond (Nat.blt j 34) 0x107b063b818237307bc070c020639c1882841d6e062e80dbafe9b04296a078f81c300c00f90a2e18d5a63d63b003e03d5306fa01fb707cec1da60a2dc29bf0a6f41ce463a06df99077eda9509057901d695bd6ab063cb1f6e9a81c7db96a05d2988681ba6e52b076e7f96c107eb400a59c1ef60f10ed0eb078e403fa61010fe8748041bbf0fe9848055078a1f88321d020107cc01d7b0a2b01e370a0a81dfbc4d973a041a6e0a6ec1e2007aa018a00e14f1481e30078b81c2266c0a09c65f3739521a05781f88321cc601281ce4dca96590772a542410669d7fc1d380038439c02ea54c1dca952907b6a54a41a95eb2b06ea5482416660ca974807136a4e815ad63b56507ccc1b660718aa4ec86c10ca964805d24c428107af418e1749631a0400b50bd078941ff80788c1e290629818b206007b0a906295a061f818ad061f5f881cb36ef061e9dec1bef001ebf0ba07af82d01efd075a02879070b81e2407fdc1a3c0a6a41e22079d9c9db981a6006fc01bb80629418b100d874204029d90010a0e418bf062f81f7d0786f5681a000b40b307af01ebb0b70b906aa41efa0759428760a2801e2107fd01a390a6981e7307b9029310cba98804000013c10087435041c6607189c85b801a3a06fa81a6e07f7220fea87805bb8f6ef0c76408041f99fc0195008107e0657752243028b6bae5a81 (cond (Nat.blt j 35) 0x4287507dec1de60a3dc18ef00ed9530403fa5541201ea4063a829b000dca81041e21202e803b6a141064ac18ea079a8192f064902074b84064a15f019311418f20a7e41da6004ccb07ce01f760778428f2063a81e7d0a1c01eefd95e92b041934063c41faf064bde901d36064c01931064d801310a3c01d2d074ac18a3181925229ee58e8107fac60029a51c4bc4a41f72076f428ee0a3c81e7d0638c29a90a2a8286a7fd079c42e018fa06498cdca8659042cc18ec063b418e4074a81d26a4b963a04187f0a863180429f1639521a041d7d07f9818ed573063bb61b94ac1063d01b32004ac28fe063ec00a5f81f2d12912212a12806be81e720a1941f6b076d828e707307206f062fc1aad0a3ac28f106aa829f7079c01e76062f07601fe52329354ec15fd1428a20a1a82862a74d53b041e68063c41b02ac3994b818f00a52818f8063e9fd018f2062f02bc299cee58a81a4b953a041d760638800a5e41f280ff1230fd06e06bd41e3707d981db1078f41b5fdc1e6b51506fcc3faa6201481fe1281aa40a7c41e6c0a0fc28e1069062e41aa707efc0354c94107fa028ea062d58e4663874a963a05a803faa12010798c03b6a1c1063a41e340be063b818e8073e329f54ec1063c400f80fc0fe0f607cfc1daa0a2ec18c18b307f8c1cf407990d381bec07eec1e367f0079a829e1073a01ba2 0x41aa6002906901c74063d418f6063801df0006a869c68c1b6a0a8e41ae50738c1aac06acc29603e80eba85804fa12fb1769d281c8da75a04293f0c85328041b6d067ec18bf0003b6d84106fd41c2f0a490192a006945e58eea12d8ac1436ba8320904282b0a29c5bc1bf400c873404017807817c1a0079f028b506cfc2a2e0a8d41fbf17500c98460402d9484100b65230402e9498100ba521042a3600ba6260402e994c1539072c41d2306da032610a010c9841804286e84a521a04325086010a1981dfb062e0321d4a0194a752a07236e9e814a62f3069cf1369ce810a1f10a419e1005a05b4f9403261581079ac28a406cb85905981b3e67600c8756041f6075c841a041864c7da65a0401d50401a6541090400a6fc1f6e16507db45a45ac1845984f81b3b0b4068063f41fac06bac1f2507acc1e7d07a8c1df7077d42a380a2982a670a4a1b9c1e7707e0b307d060f401d904810af063fd20614c186f69100cba86041932067f01eab07a9c1c7d071edb9c03faa10100a9842041dc1c3507f074f470c2824115ab1db6d6c16f8001ac1d2f67b67a002823fdb5209059a105948281060dc05c192413400ba963041be46756e009b85add8ac013a074d41daf076b5bc41a03060d05fc19fc731950b041d36073004ee1298868166107fe41ff50749369b94ac17fd0029ae134132138401ea2)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x10083102043064d8606a87f6d8824106a88006ef81ce207bd8283598a753a041931068ec1eb1068e4de4e94a621a0401ef0eb37b064c4029d48c10a1069efb6e94a4133498ba53a0401e71ef1eb0e7008321204192206eb429b9068ec1cb607ba829230a6b428770a1c44069d6629d4a8136e07d4a507c064dc1930078de62e94a810078c38c79c7ac1ee70a4801cb707bac282a0a6c87801b429aa079c75d798ac1c4d753a041927068bc1925068b41ea5063cc3250420136cc8dba5a0652948681a53b62b0769798ac11a3002ec6ec78c29a20a7f41d6d068cc1a3b0f80a6b81ba207afc28f80629c1a66068c41f770a08832e5ce010db9738043ee5ce0154b973a041ce106588183d00fdb97041eb007088192e068ac1ba6068e41ae3068ec1e64068f03063d802150481101afe065d02860068e400aaf019faa985429041a2d073841a24001a2d068b81a33068bc01b9fea620904286700ea62504019480c106a8c282d0875208043150420106bd41ab906adc1a3c068f43a41a3f069801a61002ac6c86ac6bdc00a84250402a611c100c9844041fef06ae0021d0881078ddb0a5801d3907aac28e406db82a3d0aae02aa80a2e828b40a2c01e390a0f8c4f342094a732a041b7006ac81e74110a1d0caa419fdc5d984a041e6f0a59018af06ac81a2a067b01ab3078cc18e5181876 (cond (Nat.blt j 38) 0x41a2a00adc1e2b00adb136d4e8100ad09cc02b3069a802b2c4d853a0402b00e80069f6eb98ac10069419b7006901f6c0068c1f71006881a6f00a8c78402a407f8802a4dc7543904017d066c8017c0698c027d1bf005e9780027bdca73290401770a1ac0176068e001750679c0174068e80173064c40172edb52090401700a3b402750a3f8027772d009b419af009d5bfc026b066ac00a1dc3f9d8e010028750db76380402660c985280402640f50098c3260ca01009843cc00a1b1fe0023f0c983180400a1a818a1008f01978008ec197c0028661b1008e43260c2010028647e8008d8198023e00feca6040133064a402335be004c419bc008cdff4022f00cb98604022d00ca98104012b00edb530402290e3008a138800aa9419e3008982c0022500c98340400a0c069c00a0bc186500282e1be00282d06ea800a0ac38000a0ac01d8c48100282800764020400fa2222211fa0a7842a3c0ab841dac069c81a7a1370ac06007b901a71073a81efe0a4dc18e606a9419f207d07b881cee07c882b2207bd003b65d41065c41b3d07506fa403f6e5010719019221419384b1069c93901b655298ac10698c8ec1ebb0a0ea62e9ce81732a60b0401f81f40aaec1da606f907a41f01ca40083214041a6b06ee82ab0063e41d330aaa429e21f007d069bc1a7000c853404c06a801a7106a8432604201 0x42aa10a0d82b20e9886810b0a861b2341bbf06f802c6b0acc8d8018e91c48c6a42ba30e10a916a133201e3313e1f70aba2536a0a810aa9c2aaf0f6074a42bff069a01ea20acd41aa6076901c7006aa36ebf9ac10ed0ba06ed829ec07eb570bb12617e83ba21a041fb20a7841bef975da2b045f81aae075ec00b0942b310a1882c660acb4cec18e4984a62b045902ab6070d81c6412d0db9848041e2c0a9e42b230aa06f9c1eee0a91bf07f07cd82ba00a0b82901c6c078c028f80f21356b6074a98c41ca506ed988029ed074b17e04e1884324c860107ffc297e93ba72a041fa800cf88e419ba008e019be008dcd841a66008d81aa7008d41ae7008d0cf01b2800cdc7a8023206b800332cb9ea6b040333076fc0332077a00331077b40331260008ac1a76008a81aa500cb87b8032c2fb00cb01ce900cab21f596c100ca0598032733400c9f1f6e568100c8f2769d68100c885fc0321067b403213f100bff2369968100bfb1f65968100beb257592c100bf3176e128100beb176a128100be05b402f4c8da74a0402f516e00bc72365d28100bbf236d528100bb72369528100baf235d5281007976d3a8ec100bab15368ec100b9721758ec100b9819e700b9b136e4e8100b9089402e3c4db83a0402e12b400b801a3000afc8fc02be16e00af47c802bc06ab002bb065fc02bac4d963a0402b8)) (cond (Nat.blt j 40) 0x1001d600b0d8287d0b2842b68376063fc5d02b6c0b1801a7f746801f2b07ae44e45a42afe0abc82abe78d071c81e2b072818adcd985429041bf41e71e406fd4188b13636d2200c1c261ab1ad0709c6e46b9505882c11a90091b113b36b1340b0f591e50600b1f82b65373063f1a17d1666c1e660a1e82ab30acf43901c2107ca038c7e44d86f01bee0aaec4a81d3d0b0cc1a7c07ad84a42b690a88c2a270b0d4506fac68c2af3076c803b69dc1754d63b0723a9ce8106b898cc1abc076d41c220ff06907f946c000b0e551e1702c7a0ad84dbc18f8585e42ab7078903f058970798849858c03f2e5011311b70af8428750aab82b380bf06ff01f230be1f40abd85074e02c2e069dc1eb10a1e42bb516c2250ad912b81dbf272ebf9ac141ce57f2536e8a81182865217d418f706af87e01ab80a8d81bfe002c35446f5806fa81beb0b1d82b3d36b063d1212e1b40aef828720aaac2b350bc06fe41f200bb1f11750abcc036a508106f942ab20abe81d340b0a81a7307ab42bb10a0fc2d41e610a1d42b3a074f45a44bc4d532c0214c0810a7e429fd6282428300e862c063d24f6e8a8198dba5a058ac7cc6b82fc64a7db7fe6b05cc91ec03ae95410a8bc1bf75f4eb75309069d758ac14f30028690aa8829ac074b02c6d0acd0d8818eb0ace01bba0a7c13b86a99cc7e01ff3002b2b0aea02868 (cond (Nat.blt j 41) 0x10a39c2b20073cc28eb0aea82bb20aed84c41dba0a9f01db51a3070b81cb80c1d2c0087542045e1b070f83070fc0677072a41ce806b8d0942977002ba71291f40ac942a270a1b81a028e40abf41cf00a3a0297c0aecddc829b012d1c1cb017607bb99e4036614017390ace81e610a9d81d28070c1aac2073981ae14230a5d400aec42ce41be0a6e029b60b10fea758055321ce812fbea73109048c109400aff002a5d4c107ab4029d95c10600a2f02af50a5d029e90b0902b7f0aeaca12f246e029b21600be5aa06aa4c0c854080551d8428106cf05a02a6d0a9c42a7500ca621042b01e336a785d962a04032e88c11260ffed96109054ee586813fd0a1069a000ae8c02150d415c28b30abb01ea30a2dc296b0adf8eb06a82b760fd076982a68076845d45bc1b35537620a052f120c85318050614c281075fcf0af1ed0ba754807b69cca410a1ba529cc681535002b7b068d900a2b02ae5072e028ae0a5902b773a51a30adbc2b750a2881e66078e85e02b2d0a6881d7a7a900da62305685b07ce41d7e0708c2a2800db627041e7606ff84e85b05981c23985a21b044d84a403f2a5014b206fbc1de6075dc1c791e5255da529d4681517620a0402144081fca7329045ae629cc68152c317620a041b2408531080400a4f828a00aae41d630b0c95abb69d4a41070b03981c2ea73b21b041c2f 0x4297d0adc08b02d223b0229125076e41fe50709c1ca333487a963a04c8c1e26070b41e3e002c381f90a3ccbd02ae8077a01e350b3d952e58a81078887d81def0a9bc292a0f10b2f8019501c1485082abe0af0ace828b9075dc29ff0acc1dcc1d7607ee44ac1c6e2a91bd0728c007d982a6d071e43f43e44f0036d510106ad82bba06ef8b0aeb01ea7082b340a2dc1fb767e002beb073b45c429f4001dea0b3c002e58d01654b93b0402e595810b2d82cbd074c02c62eda6509041bae075842afa654a32b05dcc3c41e7c0acb41ca40a9f42bed0af9c2be50b93218041b7b00ea325041bb516813800db84004025cc9c10ae842aa3079f0321c860116687b962a0429e8072d41ce107be9dc81aa9073d86b82978073a5e8c5bc1ce8001eb50acf028f9102c2607aac3836ffaa6810b96218042a7477e001ab8071ac38c18fe06ec5df53a02a730029af077a028f70acc01d230af98021d5141174074ec20a7b01eb00ca002be4301cff002cf643a0aedc2be30e313e07aa13fc032dd58106a841c60069f44081c2807afc0073f81aea0a986e98c4241072d07c029bd32c001cfc0bf06ba02c2e0b0e028b607a808d952e58e81a973109042a3f329072c429ba001c42cb40a3b42b260aee0f982bbc06ba08f849c3e40368c941984a21b042a680029a206e00a762004029d49010b0a002a1d4c1))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x1071d8f906e02c7a1b50a39c28e50a1d47f908fb6a442410abac03b6a04176ea85a0614ea46c11ab1ba068c41a731f1069a10ec2b34001e3c0aab428f80b0c429b207884ec5732222e0829ae070d50a8ccc0078ec70aab028f70b0a01e203b01b712e1ab0b0c163210b19878819791f612b06cf4df429b30ae9829771ad43e0b59c1ab7067a41c3f07dfcc941cfe00ba955046fce1ccacd90197f00eba5104f081f253713a432b006c0eb86ac2be70a1835faa5a81fea95290400aa9828f10b0886b48c418eb07ce42be43ab002c3f1bb06cd8dd82aa50a3c02c211ac0b0a48ec2d31077e429760a6c08d0c8030a9882a60064b821e50639c1f38063a8ea82be3006e81b3523b077e0ea048c2aa40a3bc2c284360b08029fd1ac07f8cc80e906fc00b0f42aa30a3b82bff0b09c29aa0adf41df70a5d029fc232065dc69c19e11b8065e365bad6c100feba404df85ec03ad4941feb520904e842aaf07180df8e800077c86c8dd82c382350a9f828e90b0890c02bfa2340b4a8296f0a7dc8b4ee08c44af1dba96c1063846f403fa954110bdc1fbb1e000db52504bdcbe47846d8dd41b2f37837b1750a8e0dea1258c68137b070ec01af0a9e428e400732120553b222b0a5fc2b720a58c2bf41790aff10a82d331220d61ba1b22f900297e077ac1e600a4e01e2807da80077a8bd82a760a3842bfc (cond (Nat.blt j 44) 0x11fc07a9402594dc10b2d42c7f1340b5dc2a6223307df15f850ad8c2b650ace41f2a0b5ac286e1f81ee06ed840bb22e077ac1fbe081d754f806d8c2901f6001c0b1f8c801cfc0bc0a0ec059b242c7d077a41d730a84f617a06d8403196880b1f0f94ab828c1ba506ce840a9ac2a2907fa59a818340a7061c05e06a002c76190b1ecf90ab42881ba40b606ce430a9a81fe86690aa070ddff4d9c6b41ba70b200d2955d806e8c31f61ec0b5e02b66060c02bac0b50ac981b38007541205fec1fe60064d5582d720aed82aa90ad902c78179074cc2cc1b3906cd86b42a676660034429760060b1800202bbf0110b4dc0402d3d01027300f076b80381f7100d0a5f8030297f00b0a6880282a350090a9880202aa10070aaf40182cb70050b2e00102cbf0030b3800081e38001e6a078bc2cf20aaec9c429e20a4982d670aed42c610b0e42c371e23c282a06a901dfe07dd85a82bbf26e23423107fd0fd44e07079d01ea40aabc2a22cbafe9b041f6f071f01c7d2281b9062e5daea168173ba52a046f81df5853a92b0428b40a190287a0628478d921486810abc01a7b001e640aad429200a6f02baf26b0b5842c3b242824077e05909a42cec16343e43f3be2313e20a9fc8b81a3f23407dc02bb90b0c46f01e2906afddb6a568100eda91041fa6069f01ffe0b0dcca01abe0b1b403faa541071d418b1 0x41ee4060e41df707adcaa90a1ba49acd9c297d102cfc0a6dc036e61c1077e47f02cab06fd81dfa074ce63a9d6812a1001e41a01d81b41d41c41eca9cd90297a0afe4287c0a5f01eb426807480aa01e3e0a6a82cf3075841bb807ee8d9c2b2d00cba6505184ba82a0660e982c1b6c830a04296e1f2973b60b041bef549732a041d2b0ba9548049e4c074fc296d001c41881941b41cc29a20b3ac2cef0a6f040b2dc2ca90b7d42bf10afa42bf50a5d0287407ae4182e27f071bc7c8025d4c8133b0b1a14c5d82c10a5c01bea0749c9d81d3b074f10452078c029aa074dc1fb033d0ac8c824296a002cec0a6e42cea4bc241af3101d65762482a3d778d95f63b046c12f41d350af949a2616d8ec1074e8006b0637419c1b41af00ba952804297b0b3902bb60a5a5dc01ffb0087522042be927507ac41826074d81d3f33c0a6908dc6e01d317f53370abf42ea08601953a60b0429620018c18830a5942baa0097522053cc0065518066061756542ce20a6bc2cbe4b2268206a01f394b40aabc1e7d2751e50a19c1ff507480213d0a9acc941fa50a5fc1d2c01751f0650b38429ae1e427132e0a5901bbe071842c3b0a1982bbb0af9c2966005321105ffc1cfa2690098527041d2e17d0d85318041d28d8e975a04297ae97f63b041dff01f6420aef429600a181c9c061e75065b1c1c6d0a4f4fa4ac89)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x1001fc2882a82802bc2c01f8a072d89b89d53f0be82cb21461e90a7e41ef7268075d41c7f0a09c443b06fec1cbf0793240a6bc3e5ec430acc8283f0a0dcef42bfa6bd061d0ef82b7e06ff81c7d0fd068bb6e7e9ac11e3002a02a42942b829f77b63b206eb98b1af029ab078f05c41bee7e80728c1dfe07dec2bb4002ac2802b01ec1fc2b41f070a7d89941c7c4f92f70b2bc02550c01072c89a81ef3075c49c5ed002550dc100c95400429bd0a6e42d222ac1ec07df53e07d02af32b90759031be07fa41c3d0aabc2b3c1a10b0b0dd81e22061753a60b0429a20028c1fc1e01dc2a029f1260071dc1c782741e336717f002902981d429c2881f81dc1d93ccaa552460b3a45f81baa0fe96580440b49029bf2e50a7bc03b659c1075a821e707de13cc7bc2aee0b5e089028a606fe0d9000a407e0740660afb829a10a0ccea000750a3085e82aa807f8854ef2e4075a41d2b076bd3c41d6d2705f50b0dc1942be55c00a007507107407c07d0780a24029b50a6c42cfa0b0802bf80b09029a30a28c1ee8060f41dfb07aecab90b1bb49bcdac29a10c1d6807f84db82b3464a0a5e47f65ce982c106fe8d074dce2a6641d6c0a5e800a007207a2ac3690a5fc28a107ae49b42cfe0a6e44077f07fc2cae06fe41dfd074d852a5001c81b81fc1c41e4d0a6c82cb500c8431042bfc0afd02c200a5fc287f 0x41db70a3b45d8bb01db81e0002fc2f43983ace00fea9405ccc7f81cf60b1f94e01f30070d42e200b1a02d2c0c1bea079e059c80fe9758042bf3068b01fe20638000e80b80e70b70b30b3f8a982d2a0ada82af90aadc28773f5063881ce60b0cae9950e41062ad8a9bddbf02bb923b653ba2b0400be0b10e50e40b70b4f4c8d20a8b910b0062f0c2a527c2a320553307cac2dfd0b7ec2c630acd8aec2d270a0918981a28073c4306f9428740738c1cb0628073f61f6d9681002f838c2d25079c458036e5d6010afa01fb1002d03802cc2ec38440a7d0bb597661281072f08fc1e731f43a90a0dc2cb6d9fea6a041ffe0a19829be0ab901c381b60c00be0b21f6138002b02dc2ac2e42f42c3b0b0d42c3f0a6f828be078d41e3676e075cc1e383a22e200a8747041da70fea74804eb0622d002b42a42e82a02d02b861c2a230a7b54982cfe0b3c02cb8742e3c0b0e02c320b0f029bb00fc8440428ba07bfc1874078c9e84286c060e41e34c8fea7a0403f2d101067a75e63b041de5226718a800b30a80af0a40b50a30829e80a7902d2d3c60b3ac2c330b0bc2c2d0b0dc29b61f007bedcf01870078b87a4bf01835078c01ff43a12642270ad9c1b0d0a6b800a20b40b20a78c2d2c5202fe2f30b2a02c6800db942041fe06fc0abf01ff207be42ab80ad94afc6a802a180c137e0a69652ea0a813b4) (cond (Nat.blt j 48) 0x100b10a8402cc8c0310135063c003448c03594d4100b0b8bc0303f84b01ef400b0b8c402c3f04a50c5d82c100a0ff071dc0283f81f3f00b1250a8b00283e42cac0090b2840202ca20070b28c0182ca40060ba9c0182d280050b4a40102d2a0030b4fc0082d66003c43f83fdb2d30618032e986010a0e41c690c18e200a62110439c5e800ea0f40ec0f20fc0fb0ed0ee610b41e282e92100a0ed9b82cb00b4c839cae9cc428374a737016535b982b6307fa4add5a02d3e241da406fe4032150010b9c81af0077841e7e08542080438c183b0b1901c6542200c8640040319514100cba6404032d95810acfc2be80af901ce32bb0bd1742e70bc0bb003ac39039c3bc38c3d43c516f000cba9405580cf82c720b1c02c6c0b1d829f50a3d41f3a062bdef0c801dba061d0ef429f33f73be079bc4071b41daa2f9076fcf94998187f00ba875048c032ea0a013be003c43ac2f42f829f20b1bc28f27b90b1b49b89ccedde98ef48b800e60bf0f00e20ea0be0bc0bd3168dbad4f0ce860a0bc40b1b82c6c0b1a02c720a7c428f107cd9ee0bf0bccee429ef3f33ba079ac20b3f89b49c8ed9e94ef08b400ef062a8186f0a3c01e657f007694bd01dba3e0261079b1a072b727fa9e81003b02f42ec3b42d2f0b48c79070afdcb819e8287c077a85a81deb06fb45ec8bc8b88a8bc82b3607cb8036d8941 0x1003081c92061a400c5c58b800c1c85a01ef500316c0aab001172fa0030761a62e9d281001bc5c41a440750c5881dc182a0a32b246137012c743a60b042a6f0020a2c8008d077e80082aaa00206607cbc009606707cb402458c4e81b8406406213c06606813b06b3ad0b4d836e6160107ad6576a0a81438060e4aa41ee706084bb00085060dc00dc06c528431a0400cdc800d62e00035c5981df00030b5d40082d7600270bd00281905844f0c0b5c040084210042a3c0b2cd50dd82c17ad004ad613f544b5969c7c55ca18032151810b5b0dc818ac7b30779f69798ec107ae0b90abe952d8ec107ae4aa0b950a01deb6ae3b30b3c001d2062ec02972bd00b6c0210c501))))))

theorem ok : empty (outer blk 49 700 50 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 49 700 50 CC8.ok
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
