import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,false),(3567,false)],[(566,true)],[(1435,false),(292,false)],[(1435,false)],[(2493,false)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10b943280401340a943280401320c843280401300b8432804012e0a8432804012c0a7432804012a0874328040128076432804012609543280401240854328040122075432804012006543280401260763218040124096320804012207632080400f804321080403003b72d4100a00dcba70400af200372e5c1002b4036ea501002ac036ea44100000027c100dcb870400a600db9750400ad00b98710400ab00a98750400a900a98730400a700a987104007c00db96504007a00db9630403c02a6194100d00a98610403402e5d941001f80321d941001f002e1d8c1001e802a1d941001e002a1d8c1001d81cc0261d941001d01c40261d8c1002c003fb5541002b803fb54c100700fdb550401c03f655410029803ae54c100291c00db9550400a268036e54c100280032e5541001f802ea55c1001f002e61581001e802e61501001e002e5d581001d802e5d501001d002e59501016008765504050021d94c100f0098747040340261d1410000003fc100db935040200261cdc10019402e54d410018c02e54cc100000007c10098725040000000f04021d894101e00b63220407002d8c80101a00a6322040600258c88101600963200405001d8c90101200763220404001d8c80100e00653230401001d0c9010000002bc100543240401002e544c10000003bc100b950304000000cf0400002fc1 (cond (Nat.blt j 2) 0x4026dfed6439040173dc964390401ffdb964390401b4a986439040265fed54390402611f9db95439040223220a98762904023dfeb952904023b16cdcb95290401fd1fa98765290401f8a9874290402351eddb95429040235feda329040233fed532904022f1e7db953290401ac22ffed951904022bfeb95190402291e1fdb9519040227138dcb95190401e91e69876519040225feda319040223fed63190401b7db963190401fffed53190401fb1b3db953190401fbfed431904016698643190401addb962190401f5fed52190401f11a9db952190401f1fed32190401a5db93219040168db532190401681ebfed95090401e7feb95090401e517dfdb95090401e30f4dcb95090401a51a298765090401e1feda3090401bffed63090400ecdcb6309040171db963090401b9fed53090400e6dcb53090401b316bdb953090401b3fed4309040167db962090401affed52090401adfed3209040161db93209040124db532090401a7fed51090401a313bdb951090401a3fed3109040137db9310904013e98731090400f8db5310904017bfed2109040177b9521090401780cb63280401760ca63280401740ba63280401720d963280401700c9632804016e0b9632804016c0a9632804016a0c863280401680b863280401660a863280401640c763280401620b763280401600a76328040136 0x12f7b52d31b040378330b95d21b04033a337876951b040335875951b040333873951b0402bf863951b04032f872951b0402bb862951b0402b9862931b040329879531a040327879621a040325879521a0402b1863950b040321872950b0402ff879530a0402fd879520a0402fb879510a040269dcba7690402a7feb97690402a5265dcb97690402f6fec87690402f4261dcb87690402f22ef238dc9876904010aac036614410032af0022b000bb0ba4b836e61da4100ba8b9f6a61da4100222a00c8caecc97fb6e564100c87fb2e564100bfc8c3f72e564100bfffb6a5641008b372ea5641008ab72e9964100be7fb65964100ab7f6e596410089372e596410088b72e196410088372dd9641008f8a976e5d9641008f2ea5d964100ab7fa1d964100aafb21d964100aa7721d964100a9fae1d964100a976e1d964100a8f2a1d964100a86ea1d9641009fc9f3e61d9641009f49eb661d9641009efae1d9241009e49daa61d924100acffae5524100ac49a7f6e5524100abc78372e55241009baa61d524100ab7fb595241007e2a6195241009ac9a261d9524100a9ffb698e4100a97fb658e410099498aa61d8e41007f8a87fb654e41009f7fae54e41009ec8cff6e54e41009e46ab72e54e41008bf6e5d4e41008e48da61d94e41009d7fb690e41009cffb650e410068372e50e41008976e5d0e41)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1b96da3b0404ac464b95da3b040462b94da3b0404a8460b95d63b04043eb94d63b0403b5cb9d53b0403b3cb8d53b0403b1cb6d53b0403a8c96d53b040434b96d53b040432b94d53b040478430b95d43b040437874963b040438435876953b040433875953b040431874953b0403bd864953b04046cb95ed2b04037bcb6d52b040420b94d52b040377cb9d32b0403fcb97d32b0403fab96d32b0404603f8b95d32b040135b85d32b0403f4b94d32b0403f2b9da42a0403f0b9d642a0403eeb9da32a0404373ecb9d632a0404353b195d632a04043394d632a0403e6b9d532a0403ab95d532a04042a95ba32a04042ba8b632a040429a7b632a04042787b632a04042584b632a04042374b632a0400f6985a62b0403bd987a32b0400f2985a32b0403fb98a632a0403f987a632a0403f784a632a0403f574a632a0403eb98a432a0403af874962b0403b03ad876952b0403ab874952b040337864952b0403aa3a7876932b0403a5874932b040331864932b0403a1879642a0400b6859642a04037d879542a040329869542a0400b0859542a0403b9377879632a0403b70ac859632a0403b5749632a040371879532a0403a936f879432a0403af748632a0403ad547632a040360b96d51b0402b7cb3d51b04033cb93d51b04033ab92d51b0403a0338b95d31b040336b94d31b040334b92d31b040 0x69ee192810fcba7804b81386a953a042ea1920100ab8cfc5911e4ca52b43fb2de010fecb8804b9c1c0a9800000fc100b875404000017c10bbda654390402a9ecfb98a0402accaedb8a0402aabaedb8a0402a3caeb98a0404b9cbad98b0405a8ed9fa6b04053cdb9fa6b0404f3c97ed6b0404f1b97ed6b040562c87ed6b040560b87ed6b0404ebc97ea6b04053cb87ea6b040274caedb6a040272c8edb6a040270a8edb6a04026ea7edb6a04026c53287edb6a04053087eda6a04052e87ed96a040479cb9da6b040477cb7da6b0404b54fcb97da6b040526b87da6b0404b197cba6a04052287cba6a04052087cb96a0404fe87ba96a0404fc87ba86a040536cb9fe5b040534eb9fd5b040532cb9fd5b040530cb9ed5b040225cb8ed5b0404f0876ed5b04052ab9eda5a040528b9ed65a040526b9ea65a040524435cb9d65b0405224bab9da65a0404e4876cb5b0404e2876c95b0404e0876ba5b0404be876a95b0404b9987a65b0404f6b95ed4b0404f44acb95da4b0404f24aab95d64b0401e7b85d64b0403ffcb9d54b0403fdcb8d54b0404a2b9da64a0404a9987a64b0401be985a64b0404a8876a54b0404a64a3876954b0404e2ed5fd3b0404beb95fd3b0404beed6fa3b0404bced5f93b0404baed9f53b04046edb9f53b0404b4b95ed3b0404b2b95e93b0404b0468b95db3b040466) (cond (Nat.blt j 6) 0x12a7a4cb62a0432a1d2010feca48043800141f828c1f003695a60a700ba9740402ea58c15a2595950a46a14f42d8ea4c4a92c9a0998280a721950b0455990e542c100974250485d0c2815d8002a590a0131085942c10a8421804033e00ba872048e15e02b0dfc3b6e120123d4f40edb82804210842010a82108060ad8c6810741a1ee59281a8b964a04a0a842080509cc4281015b8000013c15303f417352800976400590e546c1742951b041d0c42010a87428061d2d8ec100c996a81ad09ced4dfcbe84a86e948d6e13c53bc1dc3f8fac1b05801f01e8025d944133e33a0fcb718043f2dca014e000b97120402e5c8810650fcb8780403f2e08100feb860418003f2e8810fcba880403fae9813660fea87804900db5330460fcb648046817947f002d4c98151572b521a05ca54428142a47840000b96400450118cff5c654c2812b10a8710804037e3681354ea1a91a34f43bc3f0434173b64d53b042a02903fa1ca010fe8748042a190a0187b932a048a190a546c1321950b041d08420100b98b42b1a416e5b51ea0fcb328042a1c82010a8721804995cad8c68172b310a058c6542c10082af2ec00ba870043b002bd0fcb988043d8dac5c1294380035950c144f2f40fcb7480402e5d001573328571000007f04cc43f92cc5c8ff4ac03d0bbc02e1d0814aa47a16f843950b0429d0c201 0x162913d4300b30620bd5ec4b022f5e44ec76e7b54e81380254c58156c4e2570076310804326e06f2423384ef062063064065068160067018944e5080c12238613f33b0644ee062018902e179d2ac8a96fc4e139d0d9442813fe48a2c02e58d812e6964b63b04cdc3f801d08081729430a050994428126c00964220432e50a0101985f26f5e04f65fb12f3f62832e5d2010ae5bd4a12205b54215212002e58c412bd32f0f60f70ca8728042c43904c89c14ed75af33ca7cb94a05ca4c4281264431650b05ca50c68100ee18e57cc49cfb832e5ca01589995f5823a6c4388f8c903bc3c02f9ca58c681534b63d51b04000b964304398b0e834bc84a01a003b26333a95ed12166300d875104035d4cc13c8fda9001d4c981075210805381a81f5743cfc01cc02e1904107c5ab46f1ee5a30cb9328059f12e8032e59010cb9648069f2e5a8153734e964d53b043fb29e01b6ed53a043ec32a19201a8ed96a052f91e91017d8df8e8d89003654cc12316760a87328056856959cc3b6d92015bb0ef3e206500b984204025d94c10624be47a4661713ae1fd32f5888432d90a010cb6408049066067070443c5209e1c2c0d180842951b0509d8c681065db6310904194064984b932a04a329510a0484f3015d19996bc38ced8025909410a6649510a04025d88014ef201d8842010a4210804292d8b546c1))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x123f0fe5e65b456e17200d531704fa1d4eb304bc8803e60ad90681964d31b0474c291ca5042810a43e901ad978d9f86c91e42952953c54b4398198fe0906521080429c8420157337800a7624043c5156e1d6f95990994c6811740f13740a87408043cdd24842811b23be0f3a4cb92a0406ae5bb6761aa471341f53a42f8f32e5bb56c15b85a652c27d3b5410994c28143f4c842412fb2f93f5749621a0458dc6548281007410205c65082815aa416530a04bb8025904010cb941804043066b17f4660cb9718043d028c29429829c32d906010a82068c2a805f32bc57d5210095317048594c281065321804024c85410a7621804d9406621766baa86ed5b056904c2593546c14a90a200ffcfed091a943fad92010a463e1724650e80770f26214e52645f90e717a00feba40449118803fae1016b20710f700fecb2043fae620107007e2ae6f36235ff5e507f07d4885a524f57f1cdb0bf8dca1ed90a812a52a100db635041e0014c84c1f532109041c81cc28169c1d01d45c01dc1e14d49982a0036e4c4100fc19e81e18d05a1aa81a41a8aa1bb41e57f400c8404157e00753160470076316043957d12e08dd7b14e1d42c060616f04bda1250076210042c1d16a1ec52f27e06f5731ae541b658b546c10096420049e82d0d9001d0848100a817c4c85442c1217510a04d884a003ee66f06d27d5b4 (cond (Nat.blt j 9) 0x101c9dbbc68dac95d8bd5aa86d888d3a84ddd9c29823633691be67a0af07b13012c22912e01bb88893a43f55f41c9794fa8591ae4689ac55d4bd1aa46d5585dc56ed4dcc8819979d8d58dd0d90f11b041eb1ec1e21ba2682aa26c631b64d51b045729641a04356d010cc5851941c01c453f356c0cb96280449e58b4c6c112812b2230ca8628040241b88fc7843fa9d201a74b52b0404a46e41786a756b2ea1f84bf53717f0aa0ab241ec75f957d2fa2f807f0a0e932109056f0f94dac01d884810a01e03ee421530b041d9086013e0b64d32b05b8c8d43f04803f87e406be1f23321ad6a327ad532109046c4fd406bc1f073252b2743325ed573217530a04fcc6e4047f47a6ba1ee4e116500b9822057805d01fc1ec552827132d5ea5a45700065300060a54c6813ef506d459085d8c281011d41dc4f9ad47a52f07c41e45f12e81e92c14a1cac5c01ec1f02f03901b1118014840c10d0a1c65442810a81a456c2e743706f5ac33b000254850142132d620011d5ac07912dc4e83a548d4fd5cdb8002dd94c17274d69883f7149ac1bf2dbb56c11a30ef1a43ac1e80b10ed0a74208069f2d9281015d803b54d410653108057c006a81bc537315fd3ec5d1d25442814351a43c3fa1c20106e3a42621a057134046a6a51b94a0702d12b04c13e17a8fdc800a8724046846882b45e01d4025c84411bd 0x187ed94a041a80219430a0468018807b67b87aa5371b63e673723a0a07a47a627b1ba6796355b356f33e27457d360767735a54b53b0432ea12010edba88043faea201dba9509076ea54641dba9529054daea7b56c100d543504db76e9d9641ba9d54b076ea59641ba9d53b05c8032e9ca010cba74805bc9b8a192a4ec100a972204eb41948d0f1e123a06a74a932a04321c86012eb2e93a3a6b932a044641fc78db421950b045ec6f992075b426eb650a8101e84b945fcebdc808d078421d0860187cba4a047a151771ba649532a048690c281baed96a0448432e88601365bad932a0407796b237f1773a77ea1a94421c842012262ae499476e9886417e272a631a0509109832e8ca012301bb221ea592810b9642805b9821d0820100a7433044b8766e22e8f546c142a310a0401be22072a431a0402990801ba4d53b0432e90a0101da459cdddee85e51fdaa9bb03acfd4cba6d53b045cc92ac3699354ec124ec7eda6a04a1fa0fec74805d3218a8100036e994100dba67049d432e992012a40751ee1ef0fec8780529e1ea4ca813f6c8eda6a076e9442411ef1f00c864280590a946c101ce5bcc7d85f089c69d3e93e1ad88bc2e15e82dcbe46e9ab9a0c4dc798d9cdb5bdc9a59f802e590811331e422c12f131012d92c46e05f191ac0b70b839af035602a72a9fd53219056ed0a1a06d17d)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x106bfa32109050ecaae1254ca81016f56f1991f88ef4e6f64a56e41f87646307b87280064303040190c4c16783f1381f93ac02a609417f80a30854208041b14947f8863c37d3f7228152a41ec2990dc0368c4c1721972a31b064868c2c10e5001a990a8c2c10e36fd729531a050bc0060e16c662950a816387b63b100ed63505ba51e0026148c16b61ea7366fa6227aa66c3e57ac0098543040365944106184eaee7b69a8100da651069534c6c134ee8215042010875418050417630a04025d5041602e5d06011005a427862b7e2154891489c02ad4974a32b0541ea4ae7b69e81016856989d57d1df18a1e981912c432e612016ccc0cb0d9803a98cc15fc63c00da6430418988403698d4100ed63706e1f596c100da65304ec0eca62990a816a06e4b8eda7a05ac662994a8177446100da323066128cac11d3cd5098c6c198a754a048fe9d74cac1521630b0421d48601017d8215086010875428050858c2c1da75439042148420198a752a0549d8c6810159d5b0316c00edb82056acbc96dccb0ae9d84af035e318da8a251d807eb5651e950ae4aed6e1d8001950dc10618402594c4100d65330403594c414b943b43d6fa36500d6435049d032e486010cb982804dd11b9cec03698cc1363321fa65439069950c641a654309046846a4af1d254ca8118f9c5f80255080194d532a0699508241 0x166612312a12e12f13100a974004807e0f8244fcfe88aee9b4c6c100a6210044eaeb550a811ad1ae1341362fc0018b2062918c403654dc118e84dfcdd0acdaf99999d90e49e83f43fb6ea54e411211254be77b7357211e1060bdca54c2810775a17620c87208044dcfd088d3b82a588601018983a48b4be9a9c186e061919e54f818210e30648c2988adf6a300d654504eb403590cc1062d89cd63c76eba96543905837a0954218055b818b60776b776b727654a30b041ac4c086550281421a30b043853b405fd6a50608c183c0628003a614417fe7fa67843142f00e875405ac403690d4100ed43505ca5dc4ed9ccc9a65d32b04291e801d948601524061215430a0418449806697f167d7fb060d1098fe0280e0aa36a5d50e41975a64b051a3a990c64172c0543108052e9de4025d48c1652d31b04284066c37706284b8d989fa82b018ec6767f8060dc18f0a965429059534cac1654da3b0418a076900eda35050fc180025d4cc1361087532804fe405e8061b8af18edf8c2ad3e0036595813e76a43fd7e40c03658c414bc4ba0aa5380a83ec3aa2fa0ab0ac0ad22d23536853c0b346822b0af4be0b10b20fb01795790ae58e1f80f95a88fed80a266c7ea0a84f50666ec590c5cc00194c4c16fd2001950941070119528cac106e3f23e8008754605991e00ad18cdeec1f418bd6677e5) (cond (Nat.blt j 13) 0x558c187a00a765305bf419663f7063a97a819a90b9732804196e567061062c83fae1e010edb878046903fae9e0168e6b7cbaed9b050a5ae192a54e8172d3f80ba874804183e0ba642804fd57918ea54681061a1af053bf821950b04ef4abc32e086014f3b8d932a040428631a04ee032e10a01b8d964a040062885ec32ea1e0100a8742076ea19641ba8e53b06ebb662815b6060f4eb802a190816fc63d62f1be2b21b6831950b0443b03ae42a831a06eb6592811b100eb09f88698c2814e217e17f0018a652b1875a367e67c1b0206e032e192011b0b8eda6a0406bd06498eddced6a819690b8732805bf148418383da9081661402ea1cc187a953a04032ea101677002ea1ca0100a872204f9c590066b6f54fa19eac182962c1f17675fe6bf4ac0618548100edba7805100ba87104ec4bec183b2f14fc33d0018bb6684676bc061810edca0ea4ee4edcbad9e018206f24f7060b19f1ac818fb3ac4a9060f93f4182e7647a80a95328056e99bc2e1c860100b87220432e1ca0100cba86043b6dca01a8cb72a059cf2fb6628100a872005ff42e190a016be1365ff5f11621321e4b7d964a043b6e92010cb74280692e1ca812e22ec018cc18ac63932f23a1a2062a03b896e36ad43842c00985330418304797a473e72a1ea6f80853108056a8de11b1ee4ea0e98decae9b959bcdd19f402ea50c1 0x4a809fc00818f901dc158cfc5f90192001bdb86539076e19524138ac0bd818fd7bf00d3215040350c4c1932d31b059fdefae1b552c15be0864318058dd8e5b8d4ed985b841878061c027b65bb63d6b72bc2f042f00dc09ae59354ac13252743a927301bc9bdc032e61010b366366b0601b40660675a50095437056a19a002594d81063e018f4535067b8be4025950c1063a418254645a846207f066993b86ed5b04196710557757942000cb96604da0dd4da8b060adf9de4240a84260694252f72400658dbc01801841927060c1fb1ee1de9d913bd2f538d89d5fc18e85317b00679818f4063c018b4063990c5495f5a5461062e019ac43f490d019a3373060c9ce9c91c80ea818a80a9ed5320907f94c824156d07c066c1ac5a8c32dc82016803b6e8810b10a300eba8604756e5e82ab0633ff2f110307743300b8636042ace5354124406e969bed306257c063062ed4d080cd8803a91e70ab3a86fa361061b8ed96a06e3650a8177801b959e9aa15e961801d084c10087424055d818b542ba7b964a04036e19413f43ef36501b815bc18e4063dd7dc19b63c197c832950b055d018bf408b86d53b041a90994fc29d08601a4b832a05d2e0ca8136d0edb74804fb8b82df64ca8152407a0159c18b8061e018764696ea3e60cb8748055a97c018a93ec2673eb0ca7208069ee4ca8101ad01976)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x17755589019397a97bf4b9065d4197962a0e606a00fecb40419303418b0061b0183a5637352d2a0be84bc32dc8601068d5b983acde3f54c8241378fd52109042d3ae7d4ec10fc00ba933044c0acd6e82dc2d9d2e4ca810b24b6125276083b92e5dd92e004e8ba8d52b049cc02a0848101d95da81a1ed019fd4ae5f9068f83e41930065b81a3c3fb47f3fc7216a30b4201d54fddf048c3e01f292e18a8112e23d0f40be0ea4e426201da0199d8d7f4032191010c842180419225f5065982dc03ae61010eb9848043ae1d2010eb8648046817d42941a3c2e147701ce819e273c7dd841812c42c96067fcf8018b1061a418357eb7e55b85b47e706c0ab0fe00cb87205768a8f6e190e41452b928c19f27ed7a970cd818b967e3cc9cc8431d082012ed473334db3210905be8b0c86218069f219281b86d32b04ed018b2caed98a04ed61aa4ca81a86b32b072a7b4ec122312800c764405db2a56810321bb56c10d5d57ccbec03c9e19d323ae5a817ec01281ec5e954e9fed8d8192f064af68c842417f0463675a65421904072c725727066b4cb9088cb43d01f41f11f1d5c1d83a432e1c2010cb8718054067a0ea403654d41061e418317fd7ad5b45a05780c90087651051ddea98bc192c1ae0628001460b30cb862805f9018324753f5065431805ecdf9cae0194c820166b062a0187e6bd6616653b5 (cond (Nat.blt j 16) 0x10792048d9b019ab66e165668066f42b81992064d535284fd45c9aa5ad4ec10053205044a019e97f52fa541a6a0fadb863190419220653ec0a55a5005310104bf01ec19354e842f0ca9648054b72a7b56c142f4fd002c1eb5ec829c1c8c52129bfdf2d07fa7fc063d01a654f6067a59841aa6121069b819b66670bd5a77e4173063c818ae0e4065c02e190601174060c5d998c9d90019084414e34713703e6767a7b862a044d45984dc5cbeba8a043ae90a0100ba833044cc00a96604faebe62c14f44f501e905984dc2d007a36fb1611650b300295e813dd3e1ff56c8182123f0668c99c02e19501069fbae3e9ac16f80eb872804077c77e063632069dd3cd8d0fd41e103c23f64b8062d5a6bc061fc3b42b807a20a00f3066d1f80b941a35071067e41898c419a2066981dc51390c19607b40ec13f63506991bbdbd4197444ea18a41cc38418be3fb4b60fac8ed96a043e97b03ec07a062f0f1066cb7218c24114c94187113a6f201df83bc19b07bc2e1068c41b5389ed9fa1e62d065909c854f97e41200cba71804193d00a97120721b54ec14a5001e1de83ac19ac7b82bd068b41a419f14be698a41a6e129065f98bc1bc74e5104b03e84dc4ada9dbb7faea56412323ae9a812b201ddc1a2a4bb626065dc3a0032ea54177e0e9062d84bc4913812a8df01a38064d17843b9ea03c03bc0073 0x40321d08176053c3a653b2fe36b0049018266b5067b1aec18d2061a03ec19a60648818fe0095314051f57b0014c40c147e36743a5790f54a0067815baea18c6412f32f000481adc3dd4d4da423645e71763650aa0ab0048018210ff6b65343685324f14f34f235ac019e716f062bc01950c01062f01a6700ba973043d0c2860619418632ec60bcf6e990e4161358be729bb56c1062f41923065a49999254c28132621a640a04dd8c887a807fa7f55c183c4e037d06ab41a614ee6ad4ed08fb1785490cf43a406a8067f43b803fb2d810a55e93780a7fd5310905da8df0ebd2fc0069d43d03ac00001bc1163feba6590549eea590e41062b500a04f6a64b53b04700ca964044060dc24ff46f475121016855f53c803fb290101fb83b1484029908810610ca6428051952f402590cc121ef8ae12bc032ea001067d0af8c857ce1e990a810feca88043ae9ca012fcdca9509072bb65a812ef4a1061dcb90ba8b94bb00068dc389f902e41c44d419f60a4673679067a019aa794cd4a01a77467060884c8188c9dd06581c73973135312e170069effae196411232c197f0b20620f566a4f10b4062edde11a8e8c3ae10a01b84d53b0419b1066b4743a4f4061465a7b642a041872663177ba8d94b04400cba64044f802e98cc16ea002e9f91f984c04c80c8d964a04ba1295f984e84b407b90b7)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x13aa1382418ad0c032a18c1193ede94016413a063ac18ef62c3a8136065b419b50a20629c18f3104a8ee50ed6e93ed2fe93218a814bc4f60a7642805094016016106c8018f0064d84fc19bc77f065a8fd419e6063b019b2063064901fc18a47fb7ab4f343b3bd4ba3be4bc7a35b74be004feea190e413a742257543612412512a00183f06b32c523231668004f44f01b01ae306a074063e81ec4cc19c3adbb41a62068f81a2465d3ba3624ec28187a62562300fec8404197d62e630063c43b12d9af03bc44bb00ca87005593b29d964153d06d00183a13812f1a806700edba6050f81969064dc1d8187f061f4c98c941c8cb4de4dcee9b54ac1330331566067a0d841d15b1886542c143d00a621205a84cf4cf80134133060d418f14143b133911b9019fb068e41b2906106ba04a8de0321cca011251235e37e516608187a63d3210bc3280bd32d36e761765331463004c41a37165561128065bc1a334380659418ef0700e04eb4b16b64b84e00e4474439004c5b841a32437068d819ae3ae3419f478187a06f127069ec19ee7e50a8468097f4557c001831060b04bc19ed6e0067ddb981b818734f73b41260be061dea1ad4ec14ac5a50624aa4a80f662360e9819604ae5e3b64d52b040060b9a06b2fb5f94f22fd00a8633044c76ed5b071fae9a8113d365010bc193c0fec72804d980321c881 0x4b6b74cddcde072e672d060a43254ca01009532404ddf27b596810dcb13ce1f2e52813763e2378013e4de4eecdb9e81df9be0bb80062acdb9f8c196006ba588419f4066c019a02ab2f52ea7b73ba2aa2ac2ad36d779006b4d9c1ba72e2087540804025d4c412a8724067c401aa06298c881aa42fa5fd36406e90192e06ab01ab0065c01ae55fe6b72bf2e733ba97531904232a7fc18400eb0ee8cc9094c4281640066b325bb4ec132f067fcea4cb4c800068f019aa32e3a82ff74c962a045e019b353600763b87c965a043fa1d601001876061f0187b33f557c80259514106cbc1922069883fb262012cbb41a7721aa97c43c9eda6a04ee81a340763bb6f3077078170005ec18775ee069d418ff2eb19aa17bd8f139d2fccfccd41b7506a841ab60c5c4adfb68c82416f37ef33f3794ab00025508817e14ba26e972a30b052d819bd6f200321d520111fc032150a01005cde81ea018f7068dc1a75241963064dda901a71069bc1925276063adac80321d50130321d4a0128ebf6990c64127cda6310904c94321486017797b5163da642190415084201005ac2a8588192906bf065b16365bc5be063bc02595041265068b818e0062f01a68c7eb96a058c818e10fec758040321d4810059819240a507409bdcb068b96940073063d42904f01b25066dc196f064ec18f16ba063b45910f98b819e1) (cond (Nat.blt j 20) 0x110006c941b291f8fea32090725ba8ec1061c15b90b40063dc1b221f71af0a4066e019ae48325d46010c975280545d0c2813b30c951080432548601062801a7f077cbaed3b04186b7f53ae1ef0018f01f9063d98fd9a81ecee4182637766c3b306fcc197d06af41afb06bfc1b291f007d06bcc185c43766d3ba7263a032e4959419a71c18743a45f6e9d4e416a367b3727ae9e8100ea635041a3e067e8d90afea321904dfc1a6f37e3a15be097521804e840063a818ef1f363966472006bb4d8c182006c8c7a81dcd8032550a01060ff6e950e41c9eba5a040325d501c9ea65a0403fae941c9eda7a07fa990e41fea631907fa98c24136e378007a018e433863b06b898f1bd4c94e881be22fd0c1c4de4025d098133f0018bd0638c19ac06ef8025cc9016c19ef3a57f23a636606707b63806806dd8196906b9c1aeb06c801a41860787068fcccf25fb4ec166b0c97548043fb21201065c1498cf6a5d08641060d06d9d5745aa067c613258a8100d9de80ce948c01be062ec1ab837e7eb63137806ee0196206b8019a406ed8193e6e167f3a13a206db48bd4894a8025d50c14112ef73600c8753071fb59681060c0a3a035cd93f71fae52813a017f3a20018b01b9062d81ab36cde5f981bd8b1c06da8dcc1bb3064f41abb7403b25d410b23f707100ec875040325c88100c9742040325d48107a 0x1430066a58dd9f19ed69dfc1ca58c2816b706cd16f169d3c9fac1aaa5aa57a5a906b895ad68c006ed0196123f17e445b419a3626068fc1aa35e406f983d48d87b81aa1068f419eb734065c5fc12ad8ad1c0f5fb06c9d067e2af4a316e12911f816fce1f30669d0b802ea1081434438439061c43a1d0a01461065e58811a00064e41bb1064f88385a85ec19e87ed06c919ec1b620f25e1065b82e5906016272321ea730065fd88d38019eb068bc1a6306aa53bc18b0095310804e954a81ab4164466087410805fe019a1219530a0402ea48c142674a921a050b10c4006ea819371c58c5d019e17e606bf59d16e819675f10eb4664a122c1e472a065e57f0196d065bc19e5069e50ca12e5ca8142e42a2fb423a4b972a04197b5f45e75b34f7068ec006e9c19340e8105816dc1964a9b964a0402a5900116f066f1f841af866f47447c2271bf46c5b03ff065e000e52261be6756a06a20b206f803730cb9ed6b0419a80038d9cd9f9a802c01bbe2240c1b275418fceb9fa6b055e0fb8195cbc006488192822b67167c0ad3eb060e0186067e3e5070943842b819af06d981b3b2221ba0af067bdcf9cf01b2906c9c19e5066f4cb819a376a6ae6b23601300f10fec85805bc42a61725928185c974a0403b2e8c10b8da6430905a3320b81c1bb557210182f975a32b04ecccb10c4db15cbfa8c4241))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x11370635fa068c58984941841b3906bb4a081832063d81ba3522001bf3070841bf5065dc4d81897e44901c86b98941801b3800b963504c70036d4dc1275706f419e2068b81c33241af006aa01a7457627d5770c96218041af906bcc1860062f029d882010c76208041af5172c95ed3b052e5e869db256c14be1755f5269062e9bc04ed7dc0070fdacd3d14815c0182906ba8006fa81a46941c2c12d009864305aa418bb495cc3aa1ca0100196b065d8197106fa419868819bc449ad7e44a965ed481bb51b3066e18ed7e01a24069801be15230f853506aa018ad62706a901c664cf501b2c0c96428041a79314df6d908641069f0182306ce96a97f29dbb56c106bdc5f41afb6670ea74280610a4c6c1eb6fd5b061f259281a7c964a052c57a323ad92816e206ce432a10a01a84b53b04006ef4193f0ec685d97b43203f8a5e1068d14a41a7c062857ec1a78070e869c19ac67f5fc062a693258a815fe5ff6be003f085bf605d01a32527069e8187f5f9069d81c380c197e5aa1a5066a819f6069b93e4252a67d5fa0629d4ad7f54b1af418ef5fe52d017173067d424f806acc197d1d6c43ec18aa5a66a067f5a74b7063b14d54900064ec1bb9065989908ed61725e90fa196f7fae5964106e90197b5af5a71a20669c1aa70e77ec673070cc1b6706bfc1afb062c818b60eb9328050eb25bb56c1 (cond (Nat.blt j 23) 0x43b1d5201001be9da6fd3b07f698c2415b04724770f23e1b75d32b04193f0cb75480402e27479ff6990e410cba65804500afc19bc68b19cc91e76e994e41732fda6549041bbbecbfdab041a347a316b0019b82bb59cb91d51d81b7506ff01cb5064c070ecb988041bf5071a5898fbaa5c842413ee4b8068c5f981bb747bdb6543907b2fe9ac187cb65a0402b572846f072bc1a61068ac19a647006ebc1c6406dbcfa5dc8fa9ca5f8802b43dbe81c69101865061ac1b7c7210c19b81c19be6f37200ecb878041b730679c0066d1285be09083212ac186306ed019ea23f77b5fe3347bd4a36e866f4f84b10019b36f74a0068f4e948f9ef0ccc0066c8b6f647f06494db08a819bafdba9590419f30ecba8807b3f6e281066c43b21ca01775001aa152c060f01bad0019a5066b01bff2aa62f4796f04a206d9802ea1481070f802a194410678002ea59c1066e41a65060c01af3066cd7ad9a50e4ca5ec92dcded2ac183846c06ea54a0006fec19a81e5065ec4f01e06d18ac1a36066f81a17a818c247566c1bf16a47e7b14b61e16681f51f6069e81aae46b56a4aa001881dc6cc19bd0675795e913b5fe1e4067a41a3506ba419ed48f668141a7906bcdfc1fa95f95bd5f7e4c8424156f0619c19635706b20ca8718042a1d06015716f90638c186b5fe2e85e900197806fd8e0731af067a5e 0x13793ec321b86da3b0400a00ec87480419792fe06284017d0e8754805f840068902881cd39c193c06e06aac1c2d071891fc1a7f069ec183800b8752041ab84297e97bf07a0e875280441217ec1c1a80068841fc19fb07006b0688ddddde01a01c22401a41a7c00ec98405fa83b21d60100c8419fe07c06d665072c1384192e7744bb073ec1a01aa50709c1c3c060b818240604364a2060f90ac5e52c85e91f25d298ac1fda3209054b019018000688019fb0794ed06b76f771070e41aa2070801a81952f8192ba98210904b06c9c18762f2064a019260085216045072ad9819a11dc1913ec3a1c8601067b83b2146010818277fd6418374241734ab0019f60654b9064b9b7b206aac5b0182a00be01a7c06fe86061c4bb4192376b7b90c0299514176b643c86a8ff802f6067cc1c5edc1c2d101873069e81bf80621461d9b41cb12bc4b60648c1bbc7487694b0073c01bba067d4182347d550ac183547b06a901bf206ae90ecfda9a05a0ec975805ee484a14a61213f0065bd2456fc928b30d00bcc19f0067bc1b81a7706fd5f0cb98380402a60d41a9321090599c1cab2b64b0063f41bb65ffb2dda417624a9073a41bb33ba13d0c8532805407095ebd2bd07fb47542342212034182d47306fa81ab22137b3dba6309051e91fc3e8fa419682ca5b800fd63507b2ff4ec1ec7fd6b05d72cca81)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x41b3562a06df4ef0c88eaddf9bbdde4be8c48d38036849ee42e018ff7b5063e41c30073f5eb82ec1a727a77b40b6070a01a7c001a693670698838917b80b7063e01c6d063f81ab3073f1eb54dbfb2e164114fd0fa018710b813b3f662810b9fec8659041ce106aa01c222bf3a92f5001a650be36353235ed1ea7fb2ea6413e4061b54d01a660b2063cc1c2600c7653041c6706406cb58881ce8dba5219041c68201b7a19ae418290b55e1d294ac177677427957c2f0ec6fd5b0470ec642805932d4e81001cb0068f4cec57ac52a0ab063b01c235315363bd781d2f6ee6e07a153306fdc1af906dac18e456b74a962a041b2e0fe060cc0068ec1cae0b40dea81a71068f5a95af94a1dfd4c41bf50a9063a9c0aa066b81b3f063895942b99c5290183e265ecbfd5b040068e4cdc1a340b269499ea81afd06aec28d3c5ba81bfd07e4f74b5074c41a419642c1c6e7f828186407646c061d81ae5070cc788307c7fedba63190558c5064f5bfd3a93813b061c8002c01a320a14f5065881ab906fec1f019d2cc1afb6e87a8fda631907f6988641984a62b0419396fb4e64bc4e809754280432dd4a01db7543904032e7a14e80712c032d068a81a280a87a006aa4aa81e4ce81d01af30749539c1c72072f01cba37e671341c0a1c1c2b06bc50a13bc1cbe7ae077071b81d850781b30c2855d1fc01beb 0x12e9072810a01cba06af1c9018bda76cb5b041983b729e01306073f41c78734071c8feccf8182d064fd0a43b2192010eca648043b29d20172c127ca6d53b041bf206eb819e57e77e96ba76b06484041106ab173b1704b1506accf06e9c1968065881c79421072dc1c2f06c43f00ba86704b846072c9c32927a0eda878041ab36fb190cea1b54ec16f41dd941a27067f7b3f6ea81064d81bed06ea7f6e196417253ff7e17e36b4765063ec03c49897be2e2dca865907fb2996410eca878040101b6b00744182300906a81c00907290024e06bac0201aba00706bac0181aec00506cbc0101cf3723003074c800ddb4010aa40141a7700ba9810400c1a7500ba986040069c41a78069dcdd83c55941e4181f9def01d2b06d883981cfd072a0d6370649c192d5c1c7c3c1a7a4403fb2d4150d3d08cad4fdcb2403b6e181061fc1cb7060ec3b6192015650e50e46ec0edc87804037219c1181ab50e50684dea1e99bdc43227a1c64d53b07b3f6da814c0069c03a4db94f587bf7b41cd3f0061e55801a72072808101cb16e707106ce98bc1cf53c036e98c1060d02fc206ac4384190f7a47a2071d42f42f81ba7063f81c313505914800699c1a6e0e736c06f071d167bd0bc7b2071f8518036a59c1072b82f01ba5069bdb914e8a3ed061d94f4192218fe41d2000b865107fb2d9641063e81c2d241c6f) (cond (Nat.blt j 27) 0x42b8d076d41db3071941bfd06df48071bdaa018f8068c81c790a2181a34145a01a3c3ef107dc86439041a350ec8628059bc1aac66e7a4001ec1d05ac1b91d10064069001d7006ba85a81cc1c41e81d4fbcd3ee241daf071ac2a81b79076c44063d02068c01bf9071845c9ba058c2b01b332b13693eb0cecc007416943a0e506cc85880075b81cc1aee06f1681c1daffecb5390418f107b06dd81bf6070f85bca6e57ff6b00608cec9b902a188601097061804fc19323b46b6001b059486e386cb32a0721b4cac10fe6b3005881981941b41a8506badaec1978068f0d89fcc1caf72d47e17306cac5dc183e0fea728043b29ca01eafdb8a05cf81af400f8c1901b819c4f81841bb9065d0197a073a41c6110dd01d60074f82b01fcf86cb53a041ca4466a86cb5b05568006606aec1acf804ec1ae106ed81971073981c3e07b065dd1b912f1072a10c01ae427fb2d4241fecb51907fb2d4a41077801dbe0884cd14061b06adc1804dc1abe3bc681a01dc197346a2fc069065b41ca406b81c801d1cd81cfd06595fb01a2b068bd9b83b61ca017b1072be1d354ec10183b906aec1aba5c4d01baf065a81ca1072ec1970725074801c7b737071d4ff81830065890b1cc818a27337f97ee0681d8c9fc0d85b85dc85064a04b405c1ab30633b8781ab906ae84cd606eb81969072f81c36073065bd1989 0x1003092067fc0112071b40101b82929fb2da810020fc06c22600231bb400c1cc9eafdc8a040083e01bb20022c5a000c1f003b2e10100206d8c01dc062d00183a83aa1d2010040e84ed004601a6e003441a18b40081a01aa2001981ac3a9706906806406da1f0600720e4065466060f019fb074e818b006de86d003b2e0817ff0f20f300da86704a061dc5067a5a8403b2d901a8ecb6a0471260619babf71a810f200195e0626880e40be0600640674604c6061cc1836067d41d344a1060cc1835061b1cf43aa1c2010ea871804186206c941afb072b8da8dbfa9bf56c10ea64280406550600bf0676dd782482e41981831067c01d2f062941b6f1a947c661061c018721b17f4066f00142e418370060b8060d401c2dc02e5d0810080620ecb728040181803b2dc601004783b2dd201004481ae30040b506d940102d11f80142adebc01c1cf2006073cc0141d2c005078840142981e801d09c19be006066dc0181a3e00d06c98bb80382981b3500d06ca00301bad00b06fa80281bfd009071800201da20080770ecba78040181d43b2e9a0100407300ecba2040081af313d001d780731700754c3776681a6a73b4acecaf98b050001aee16e07507906bd01b4fccfd113f2)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 28 700 29 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1435 : CC8.value h 1435 = h 5 9 11 := CC8.value_turn h 5 9 11
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1435, v292]
      cases h 5 9 11 <;> cases h 1 2 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1435]
      cases h 5 9 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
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
