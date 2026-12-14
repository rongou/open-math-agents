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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,false),(3567,false)],[(566,true)],[(1435,false),(292,false)],[(1435,false)],[(2493,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4012f00dcb8704012d00dcb8304012b00dcb730400bf00c98730400bd00b98710400bb00a98750400b900a987304012f00fed630400ff00dcb670400fd00dcb6304000000ff04036e590101700c98610405402e6184101300a98650404402a618c101100d97650403c02e5d94100d00b97610400a500c87650400a300b87650400a100a876504007f00a876304007d078009876504007b07600987630400be00dcb530400e800fb9550400e600cb9510400e400ba9570400e200ba9520400e000b98540400be00b98510400bc00b97540400ba00b975104006200987550400b600b96540400b400b965104006100876550407c021d94c1002880372d0c1016009874504064021d90c1002a002e551c10029802e551410029002e550c1001d80372ccc100a009873304007e00b953704007c00b953504007a00b9533040000001f040261c9410040087627040000000f04021d8941001c002e54941001c40358c881001bc02d8c881001b402d8c801001ac0298c881001a40298c8010019c0258c801001940218c9010018c0218c881001840218c80101f00763240407401d8c80101b00653230404c0290c88101100743240403c0190c90100d0054324040000009f040372c4c100b00b95150402402e544c100a006321204000000af04010c84810000003bc100b950304000000cf0400002fc1 0x1009dffb58c241009cfee54c241009c6e550c241009c7fb6c8241009b6e5508241009b7fb4c8241009a6e54c8241009a7fb6c4241008e772e8424100997fb58424100986e550424100987fb4c4241008c772cc4241008eee54c4241005b261884241008dee5484241003d43fb2e601004b83b6e6201004b03b6e5e01004a83b6e5a01004a03b6e5201003ac32e61201003a432e5d2010039c32e592010039432e60a010038c32e5ca010038432e4ca01008883b58ca01008803718ca01007f836d8ca01007f032d8ca01007e83698ca01007e02e98ca01007d83258ca01007d02a58ca01007c83618ca01007c03218ca01007b82a18ca01007b035d8ca01007a831d8ca01007a02dd8ca010079829d8ca01006f82e90ca01006f03210ca01006e82610ca01006e031d0ca01006d829d0ca01006d021d0ca01006c82990ca01006c01d90ca01006b83150ca01006b02d50ca01006a82950ca01006a02550ca01006982150ca01006901d50ca01006881950ca010018c32e58601006901d8c8601005f0290c8601005e81d0c8601005e0190c8601005f0318c8201005e81d8c8201005c8190c8201005c010c84201005cc03fb7141005c403fb6d41005bc03fb6cc1004fc03b72d41004f40372e8c10018803b6e5010018003b6e48100300ecb94040704d40372e4c101a00dba9504060036ea401) (cond (Nat.blt j 3) 0x100ea7fb654e4100de772dd4e4100cb6a61d4e4100cc0cae61d94e4100e87fb6d0e4100dfffb690e4100dbf72e90e4100deffb650e4100daf72dd0e4100bfea61d0e4100dd7fb590e4100a92a6190e4100bf8be661d90e4100d8772d50e4100dafee550e4100bce61d50e4100cecda7fb72ca4100d9ffb6e8a4100d97fb6d8a4100bc0baee61d8a4100bb8ba6a61d8a4100b9ea61d4a4100ba8b9661d94a4100b8ea61d0a4100b98b8661d90a4100cdffb6cca4100cd7fb68ca4100ccffb54ca4100c8f72d4ca4100cb7ee54ca4100bfccb7fb72c64100caffb6e864100ca7fb6d864100be772e9864100ac8ab6e61d864100ac0aaea61d864100c87fb6d464100bfffb65464100bf7fb6cc64100beffb68c64100baf72e8c641009fea61cc64100bd7fb58c64100b9772d8c6410088aa618c641009f09de61d8c64100bb7fb54c64100af772d4c64100b9fee54c641007e26190c64100b8ee550c64100b8ffb6c864100acf72e88641009b099e61d886410099661d08641007b26190864100adee550864100adffb4c864100acee54c864100a94acffb72c24100ac7fb6e824100abffb6d8241009ff72e98241008e08cee61d8241008d88c6a61d824100a9ffb6d424100a97fb694241008aea61d4241008b88a661d94241009c772e90241009f7fb6cc241009effb68c24100886a61cc241 (cond (Nat.blt j 4) 0x61ca546c100fa218a546c1010f61ca4c6c100f9218a4c6c1010e61d2486c100f82192486c1010d61e58c681010ce1e54c681010c61e5486810129654ec82c1010b661e8c2c100ed21924c2c100eca192442c101281058c8281011bd1f7fb72ea41011b51effb72da41011e7fb6e9a41011dffb6e1a41011d7fb71da41011cffb6dda41011c7fb69da410118772e9da4100e83fb25da4100fe11affb61da4100fdbfb21da4100fd3fae1da4100fc90df72e1da4100fc372a1da4100fbbaea1da4100fb36ea1da4100fa8f97fa61da4100fa0f8fb261da4100f98f877261da4100f90effea61da4100f88ef76a61da4100f80eef2a61da4100ef8ee6ea61da41010850bffb72d641010b7fb725641010affb6a5641010a7fb6dd6410109ffb71964101097fb6d96410108ffb69964100cd2ea5d964100eb3721d964100eab6a1d964100ea2ea1d964100e98e87e61d964100e90dff661d964100e88df7261d964100e80deee61d964100fc7fb6e924100fbffb6d924100de8dd6e61d924100de0dcea61d924100f9ffae5524100dbea61d524100f97fb59524100bd2a619524100db8da661d9524100ec4efffb72ce4100ef7fb6e8e4100eeffb724e4100ee7fb6d8e4100edffb698e4100e9f72e98e4100d80ceee61d8e4100cf8ce6a61d8e4100ebffb6d4e4100eb7fb694e4100df772e94e41 0x404e686db93a040578876cb3b0404a786cb93a0404a576cb93a0405e3954ba3b0405e1954b93b040569987b63b0405bd954b63b04056a876b53b0405b995ba73a040561987a63b040564876a53b04056253d876953b04053b874953b0404e2864953b0404a886db92a04057fcbd642a0405acbad632a0405aac9d632a0405a8b8d632a0405a6a7d632a0405a4a4d632a04057f954b32b04057d95ba32a04057ea8b632a04057c57995b632a04057a85b632a04057875b632a04057684b632a04056e57195b432a0404f9987a62b0404f7987a32b04056e98a632a04056c97a632a04056a87a632a04056895a632a04056685a632a04056475a632a04056294a632a04056084a632a04053e74a632a04053c54a632a04053498a432a0404e44bf876952b0404bd874952b040464864952b0404be4b9876942b0404bc4b7876932b0404b5874932b04043c864932b0404b1879642a0404af879542a0405264ad879632a040524859632a040522759632a040520849632a0404fe749632a0404a3879532a04042a869532a0404f247f879432a0404a2768542a0404f4548632a0404ec47e768432a0404f0547632a0404bfcb3d61b0404e9953ba1b0404e7952ba1b0404e5953b61b0404e3952b31b0404e1953b21b0403f2986a61b040467987a31b0403ee864951b0403ec863951b040461))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x101c87b73e62c101bffb6be62c101bf7b7eea28101befb7ee6281017cb2b6e628101bdfb7ee5e81019f663b6de81019ee63b69e81019e6632e9e81019de632a1e8101883a5ff5ac1019e19ce61ff5ac101ba7b67edac101b9fb5fedac101b97b73e9ac101b8fb6fe9ac101b87b67e9ac101affb63e9ac101af7b5fe9ac1019a198e61fe9ac101ae7b7ee9a810199321fb5ac1019898f661fb5ac10198321fadac1018fa1fb69a81018f21fb65a810178325f6dac1018e321f6dac1018d98c661f6dac1016eb25f69ac1018cb21f69ac1018c21f729a81018ba1f6e9a81018b21f725a81015db236e5a81015d2a36e5a81015cb1f6e5a81015c18921f6e5a810188aa1f2dac1018817ee61f2dac1017fa1f2e9a81014b69f2e5a81014ad7ea1f2e5a81017e21f2a5a81017d97c661ee9ac1017d17be61e9dac101997b73ed6c10198fb6bed6c101987b5bed6c1017b21db6d6c1018bf2eb596c1017a21db2d6c10179a1db256c1017921daa56c1016f661e996c1017821da996c10188f2eb592c1018872d7592c10149aa36e5281014921f6e5281016c661f192c10189656e9d2810188e56e99281016ae61e992c1016b96a61da552c1017ffb73ecec1017f7b6becec1017efb67ecec1017e7b6fe8ec1017d6e57e8ec1017d7b6fd4ec1017972df58ec10178f2d758ec1017872d358ec1 (cond (Nat.blt j 7) 0x127d07d07e1bb5ab6a937900875400429419262dd52810cb85480401950941753a60b049d9d4e986c15f90623c407f65421090421d082014e10c81e3246105017d9689a80dc16810894a81a4184260842014e14bf1e11c3b6e0a013a0adcc68123d731a60b0426108201425310a0402ae1358ec1428531a0432e10a01015dd9d4d9570984218054521a60b0612e94a815300edb848047fee1758ec10cb8218048614c281018c58edd56d3af788d5f0ad1e90606be23b57300ba94204980ed17b018c01950dc176606113706316b0875328050f1d8cfb032dcca016032dd0a010076420048fc019509c1242e9d52010cb7548048dadd758ec10875218052894814858c2c1427631a0425084201005b15818f8cb94f8f811b93a0a90029d51410954208042550860198ba75a0509d84281421760b0426150a015276216e9d281b73d61b054a1cc6810cb85280405f662000feb94054c4dcc00000fc11f80fe9828041bcddd6bcfbc00001bc167f1fc0fa0feba9807ae990e4113e5a80edba9804000017c1dba6549044a4eac02e9d001b74d63b047fd19d39421d08601542631b0421d50a01b75d64b0432dd4a01527631a0425484201217630a050858c2c10cb721806df590a8101cbfb6ffaac101cb7b73eeac101cafb73ee6c101ca7b6bee6c101c9fb73ea6c1017fbb3f6e68101c8fb7eea681 0x1a75d32b044eb27b69e810fe985804325d5201985a64b066168cac1339085421804214842010f401ad17c10c83846f10e19c038c3903948899b039839c3a07c1d85c951c99811c0ed95e0d4fecbaed6b04d2bd4af43f1f31e70a34ab0663352c3c02b8b842d826148601082d03a47f0b9806b15ed43566d4ad42f0be72200a8603046e02fc3803847f99a17b9bb0ef15d9086182c10b407639a85b742a04c116a03b48618c281b8d642a041e80275070079218430a0406a95e54671b14656353ab56d00cba65053c90982d42ed0d06f10b19912907a01e1b32a5e66e43b46f900a863305ed832e0ca014b47bb688f8aa93c95b0e0ba7528042a1485d82c10e00aa062522520222282b83b6e16010ac064182e9d0a011ec98ba74a042898cc2941996b41a2e0f586c1428310a04067e5ba1a64e843a3fc0ab42263a0ad0ae0af1ec6365bc6ba3aa00a87400492af528431a0418c184067b5b74a97b03cfe42a068cffd8dc2a82ac2b07a58ccb0a2854b63b05918969b019e56d4ff58d51d4fdc2989f46842a02a42a879d8c42ac2b02b46d5ae4ea56ddad4e9402a1d401078754a63b04a8dd0e982c1743a61b042150c201215430a04150c420107c413b85d64b05000ba82205082a631a047b53ac066e5aa3f262a3ec07b0a10607a507d0a01760a21aa06143847c7a30ba7328049c56bde)) (cond (Nat.blt j 9) 0x4713409841080402a10841417630a04600a74120432e9060102632e928172e934cac13e5085420804295082010aa38261442010cba5180546908281005c05e4518720a0c4e45eeeb594a81350001b03e45cc917428029317600a752206129d4a8198a752a0432e94a010c98428041c6e97592c1320a950681547631a04016f00a721006129c868185a721a0432e886010c984180432614601bad642a06629d52810721683ab074005941d2569d0a81985a62b0448c3261520105421080615298ac101c898f92804bdd884c44c90c98f01bc32ea16010cba828048a1291af04c49b9ae04c84cc4d08f1e73e4be52e72a12cdba743904032e9d010cba7280432e9d60117c0fec988058401d884201eba62190418222f9087210804adba63190584b10763108044c989a9cb4c6c11736c3fa612010c97528066128cac1975a64b0421084201129128018ad1b43f0bccc8c3f4326082010e31aa16a82a630a0448d79c062846a0f91f44706a80fd23a0fb0fe0ff120228a8521090432614a014dac0230bf81d048448c29406254670f60f80fb1f10fc0fd2255af06600875240529839049a62994a810087212043260860101b918811883c43cc3d87b03dc3e0880036e98c146767f0f30f47214a16b16ed0ef0be2f175a642a0402e98d41ba6ed3b07ae98c241479dba3219055e25d68cac1 (cond (Nat.blt j 10) 0x11fd3251bcdba643904cd9e803a03a4bc98d9ac1f9890ea4e800a742204b00c9822042c83fb20a01984a63b0723b6928177301bf1f81f89fb1bf87b9aa18b9681599580ba9ee9db9df87bc7c47d41822061bc7c87d07d86d07cd3c8bf818f91b512f0e30cba838041b43843801d4036e9cc106b6d3816f01a818e73e43f23ec147b9a63c3a63ac0b439f78029d08013ad0e63b692810aa01b3a30b1062f818e40cba328053d01843b72560107895cba4a045f1df86fc6fa15298ec11776e53d0a8c4281531760b060a94c681ba5d63b0419a632e96813ea1ba00c85dac02a10c417640aa245c20a90c681543761b0497767720f907d0985208041e94a90c28152a310a050dd84281ba3d61b05adc02f87620032101049431760b04928b0f10750f70733003b33b93ab5a31ba179062f85e9bdba7539040190c4c11371630e1319fc18a636b079286f50a98c6811bd0cba42806e9358ec121a430a0550dd82c10854318042950c6010e706b0ed06952a431a04000a421204591960037e12c0b61380a539da08698c28106d33f00ed635058c9aa0b1801aa7232ee9fb5ac15227b64a60760cba848041d86a4ac5d8c1fc2d82dc2818bda96e9b4cac126e9f4c6c1697186c02948420106cba5d32b045b832e9520106d00a754004fc400cba74806e9f4cac12ba1aa75e7c18018c6ac68d09d8c281 0x4ab09d03b61d601221f6cca81016e5fbe99084241a7421090432d90a014784590ee82c10c87218058a085d0c281008fd6c9fa07f819635ec4ae654ba2b04bc7db65a057d831d4ca0100186642c690f03b260a01714ac076232e060d9e2335e67f42ee9b58ec10ae6bf0b212f1307352385b15ab7e16211651684271635bfdba6309047d8193b2383601f774dc9ef01864536281822204fcb262ba2d31b0451251272a312f79fc8eda7a04321d52010c87428052887f43f40060bd722c2325a57bb1f1064d87c8183f5310ff0ab1205bf062b02cc1e82d02b439838d4dc8f0196572e8a8100182d548a8daded4183d52f0fd0a90fe5bd1bb13927d0ff0780ab0b000182c508a5689ee1ce0c91536a7b4060f14b832ea060162b064c0ffcecc414300a8211043b84d8f809e8a0fc00182944898ff58a4192e3b10c87328042060e14a83e496746f21aa0a01b600accac489403a6088100fec8405100fec960727fa0a8100c98200400608491fe22422532d5777ad2818315230f107d0f25b16b966d06b0018f7541820207f418305220f03fc060b95d9eb1cb0be0933e7a8974a63b04fcc888784192622332b1e23c3c16bdf9d8f5adc03590d4173e081a45701b400f00a126d4210f30c974280478727b6de81221001a0ee1ce9fe800001fc11f6060a53ec1d4fecfb47f15bde946ec1920)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x41d02c42be1f2d968187c754a042c0bbe5d6e8ec17fd974a32b054a8280286e5be8ec142d2b132f2b00ed75480460018e1673062841cc18ab12b074060ed6bc1d4df58e4186f3ab06f06c060f56c418eb060e58f54d41901dc7f8198ab81e52c52a5295a8d9ac1a81af68c8424107c0db4218041acdf419d0a43b72160136475db32a06172d928185c964a06172dd2810ed751806d93e8ec100dc9610725b68ec100b742705d658c68132e721ba0b05a2e5f6cca8101ff58a4183f76b2b62a823e0b8394009754105542e3ee099c9d4a07f60683302301002b423c318adda4a982d9086e82c1626060f198018283787018be06f1c4fa64309041c4cb436d90a0100c07197db42a04325c8601025d2e8ec1a97430904192b32a5d50e4127222500aa4183e2af0c7542805952e8ec13b006bfa6543904c8405f8060b98c9fe8da8e0d9642804183f5fbc75da4b0401d50cc100c9756047f09a54759642a050fc3b65d60158bf003e98d41018a818620e2631ba0b05fc40371d94162000dcb61057b4182300b6431058d8cfa592e8ec17af68326206698a742a04ec9200187100dc874058881830321ba0b04032e60817e853c0edc98804cdc18ee2725e57fb231065d89841d5086010054212046a32576d2c15e60c9521807217692c10c95328050ac32148601fa3210905294ebcec658ee82c1 (cond (Nat.blt j 13) 0x141bacf8403b6d94107152857e36f23b289061f8187879f06c35eb9ea13e8032548010edc5280450ba0bec54da3b042e91af1f69968100c754604c801a0198bc006b2063a0196a063d0aec8f3e990c641001b920b8063c80066f08dc0325d50124d9032548201fa631090549cc4281001932734068e4187e6be42c0e56e4062b1880398fb8325cca016a9062fcfec2fc19b2062c5bd4cd8bd4187700b653105b9170ad0b30b50c95428052b47066d08be5cee86c10c01d0c4c10a72ae1340b72fc0018b21d02549d0c681859642a049a0006385a94186f6bb0628c2d02d4fcd7dc19390097545065d6e92c14c806194890306a3e50fa31bcc2b418ad131f6d9281001a81ad90ae86c153e1ff729631a065ca8c6c106deda3109040678062b819300aa963ba1b04a81586a5d0c641643ba1b04321d4a010629a1f2d928100bfd9c818a82be0688dab0192aa654219055b550ae86c1322426232c7db54a04284af0da97531904182e2aba9742190431d082010019f0060cda94186d5e1062f47887d87d14dfb68c8241fea32090402e58c416f6dba8ec184c962a042d43b7212013ab0018ec3e607f67e061996e8280ea01838062b018fc2f170c06298898436c06c0743fa97ba65a0429c021d51010608872f300bb818a306807e661076421804ac59e818a807a06188ec81cc18762ac067c418f8 0x41d01e29bee8e8100ba32604036e99014b200ba606053d4025d498100feba70403b6e941167fa64219041c859f27590a810edc728040325c80100193f0659d106785afdce418f767749abc18633b4727064f4dcc1ab87b106ad9d84192b67f0db7328041aa700a64350418f95a35374ed2e8677064dd76036e8ca0152cba1a0402e8c5c106d00b731307176dd281c5dba4a04e89600ba4170432a14a012ae32500b741306a16d8ec13f53330dba828069d2d8ec182a741a0403ff5019b16af7290639d99c3b72a60167e066e019bd66a0669819b46f6064b1f76c00dc64305594183100b860304e84d801aa572e063e19b019a66ae067ecda4eac4d15a036dd5201c9db75a057b84b8032e600198cb75a052c91c82614ca012b806485985300dcba1055d09a14f032a0860114192b95ca84a06572dd28119d0ed82c12bb0255298ec1008543104d8ea12d8ec12b20ca84280403716e847a064983b003706e3063e4cbc1a74065ec02994d41975a63b051dccb805a66e0063d8197836d00a64310402e98c4100ba6330402e90d413418a2061f16a82063f8b266442e0188b908fc03686bb063c4c9c1a6c065cc2fc38d1c4ca0db81e81b8db0bc4db4be1000196243c061e03d418ae6ee06389c98d9dae818f0326069adbd018bc764069a4197263042c0f63fe481dc8ee58ae86c1068f818a106f)) (cond (Nat.blt j 15) 0x14346a34392f9061f45ca7d63b040842a61b04f90aa82a80066bc2fcefc2f8f802a9cc6d82c182a731a040738065c1bc02ac2cd0b5e8019b63ec06cc4fb41a3a72806388ddd486182c14340a3065142cd7b436ea120162a0912f04313e12c0066fce9402dd51410b302086982c13e32f50a00028c182306ca1ecc197d6f1074426779066bcf941b2a4a10b63e64ded41a337317ab065a5ba4291c841a3b06763f062d41a2b4fd733062ec1981881afa065b57dd6adbac2b036ea52010756220770783fb07c23a45ca91ca632e868100edc94058643b6606010cdb10a9b20b9d0a10854c2c13b762027a5e207a0a83bd00bd8eacfac02dc8541428731a042b420a33f107766d0783e4196002866369d681754b63b05300b752705b9d0820a9d468100b5425043b6a0a01a8db54a0407f206bdc18c02dd4c4106ba019019802d4c4c17200dba928055dc7a178c19356b51fa00c982404be8bd43b720a01985a63b07236e9e810c85318069d6d8ec100ba71707236dd68100b751505d4ed82c192a751a04e8c324842010019e076a1559018819286a8067e867be06add1801874738065b819b207a07b07c07907d1c8252e8a009754604b305c81f9dac5cc3b71d20147a00c9742040066f1e76606491a91cd0196a07d7aa5a4067d802e58cc17b906ac90ec186f066b41aec065c45c4d075076077 (cond (Nat.blt j 16) 0x41ab756f5397f7068b418a106e99eadec4183106da019bb60366086010dc982804aa95dd2f4ea92e42cc03ee98c1fba6439054cc4c16ec9d89b89b5895bbfee98c641fba6309051a12a4da0047d7f0068990f01ba1061e81b7f060a819f47680eb06a89ea1ea81aaa06ac8192c062c8187606089fb13e04e41ab70fd00b86230419bf63f06de9cfc3e9ddc32a0ca0112b43b0f807600ba6160402e98441062b002e990c112f00ba603042981cd6c99a17f19d019fc066b89b4a76a243260ca0122527e0a637f983b61b042982a03c02a81a51802c1a92a631a043d43d82ac18bd6e313b0c853280432150a01442924a9cc681375063528310a040061b01b715f40d8732805d85dec1a99ad8fdde419b17310ec0f446e7e1067dd0b41b7242e069edda42f01a735657fb7734bb06c2a10e90a30ed982804184fe10e120db7528043b6636dd6814746ba43e062d0a0da732805cdc7852a61b050fccd83b6a16016aa0ed86c1083d83bced90d400f4a8db74a04edd0002ec7a8db75a049e0706d3963bf540429ced86c10ca7428050d9d0ad86c10ed852806176dd28101d9c197f6ff0ba0e243c7af06794fec1b603fc069a5cdc182553300b875005d4ad86c1753b61b057f8329d4a010da7528042b9c906110f5d3c19ea743b61b06a17592c13b17c73b420187e0c006985cfc19776f70b272f7e1 0x1060a4193706c9cf4bc5224d62f20af0e8732804021cc9015ad12b23882cb61a0403261481201a01941a401d8c401a9731090419370785310c1aa947242cba64319040063c41bf61bf064bc1aff06826b3a027606f973db1b04bd419e84e400b61030405e24f1061901a7a4b0075068c86f418a006d8c32d50a0106e901b5e3ba7dfdd49dbd4b5bd5ad57d062c419350648c197d064cc6e89e650ee86c14d4548d41980069cd3b818ed0629d7dc01d50801007543004aeae9950e412205b8265064c00069bc19311b9066bc01d0c0c106d0665cecd8063981beb57a1b47f05207f400dca94053a0183b069c529c1bec061d52a13b8025d4c41516f0036e9801067dea6108641008742604a3bc4ae6f728c424100a310504028c40c12af68361d0a0100a4300056c16b15b15f0197e066d8032e8cc106484196b1a82672240edc75805d725928101f893c9f067f0192800b6313041a29063ef2576cec11a6155db236e9a810ed87280403b72101001962060d88e98b90c40068e468d846a608424137d982a31b0558dee53a5a8d59c19f3060941a3b7bf060fc1abd00ba6370402e8c4c1063c464ae98c42414ea42b0ed985806a6150e4122433922f427310a0472ae001a3053c3a3475829631a07ee8c42412770e8742804aab25b6cec14e253a974db3b054d47908a25936cec11e61fc068e00))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x1063c01ab824400ba415042686a819ef22c003942f82c002e8c541064f41c625f122b560062cc1ae94ff071914801e8844021d5181282b41962501866576061a81e01b7206da86a828c0325c881140321d40175cba3a058b4788b946908cc0065b81a324d8a01fc0321d48100a674062b01ae212990c42410bc0b50a6064ecd21ca41b740aaa963109041f5dc00671063f42e818a906afc18e342e07431080419a20611f806a896d032ee5f2065a21f6d9281233014cc18aa63c06ba29950c6410018be5317a023426363a00192d0b40ad07e42407f5e1060dd59c183b069069c54c018a306ae53bc1c34062f41aa506db14a965429041bb5246065885dc19bc0649818b0061f14f87a819722f21e9c9db65a045b05b422e322b2b37a176f4be4b7014c82901d08420127274c962a0401b0c7dba6a057d859c0321d081002ad6e018b42ddd90f019240a40753fb076060b94f9be01a68527061e81ab04e6070ac183406cc81dc6078630065a139cbd0722d975db3b056e48d4407807ea31b10b054a81f158019fa42307f5b4962db1b048c80062c1dc948ee9950a4162b0e87548042941a6207107e6f206b98182e06cb0fe52c428d2a94f16c03b65d201761238963db1b068cac42c1067cc0063e81bff0a15ae1e806a88025d0c4107906b0608d4cdbb41b2f5e7068f53f0186f06a952ec1c20 (cond (Nat.blt j 19) 0x61f6d968133f2777fd0c574c952a0437fe26457147d3363602e86ee016b14c56b54e0cb4074ba32a041f1f9cac0bb00063e01b2e062b16f0193206be818b00be1291227764b207c066e07b41a32065f1ea88f56d08fc78c1f99d8cb81bb006ca98d8790beca8c3a4b06bf0187006ea87c0032dc88106706b941bb706ce41b35063edd72d92810e80ef10ba419ac06799dc992e8ca8172ba31a04bd51dc07b97bd2795684764fb002fc192c06ce8028c84411220fb7a323662f062956d418a90b706afc1bb157e063c41b2753d072881af306595ae419c506ccc1b3106cbc18f585cba4a04af418c0321d501222067e59b47901a295ab0e8325066fccec8d8af479c380b89f00c975205ed1ee09d158d1c53d8006eb401d50c412f35392aec8db65a04600187e5ae0fb0f4577063c83943981a0197a06c067062181bfb063b9a801b2c0ad0eb12600c86540426ef2f02630690018f6cba3109042f59843b721e01003d83bc38018c19750676ad0e1065bc1c7462323d061e56a41ab3572063941afb531071d8193d061fc1b7d5320ac683a4f0e20f3ba642190438b73eea6815ab0c86428043a190a01066bc3a032590a010e906eb57f323b65a812ee0fe8758043a1d4a010ec875807a3f71a81a975219057eb1936cec147f2a485c642a0400e80e10b354f0a40b20659d9982a41b04186a57a 0x4613eea54641642951b05ff83a8006f9db843ac3721d2016300029037190a01c8da96a0773ae9a8107d0036e9920100a86420402ea194106ef9ae17f18b01e4a13473c06ce80288e81cbe4f70dba65805af818ee5e9065d8193c063c01cdc581ba406dc9880020c84c10b33262419b35a7a653109044c3236e8e812c1b3500c8324061b6e8e810c82108043b6192013796257290018e606ef819f4229069b819b806588192e062997c0f99ad96ec1c3d5e106ff4196e064d018e816550e27b06df01b6a5f806c8819e40ac2ff00c9856043b71c2010edc718048a44895f4aa8d8d4c6e82c16700c95318040321c08100c8712040321c8810a0061c8186a7a8064c01a7c06db8bfea5950e4112c0c96528041c3d16636f0a70ac36436e5a06fc6fe36d5fa85db32a043b61520100707f065ec4e04c5e95385ee49b199418bb5eb0649c1b3d06bd4cf0197106f9d6d15cc1cb8065841b6f06efdb581b6906d9c1b6500a32150436e8c60163ba31a0402e8c5010649cbc0d89dbc02e8c9011f7068f16f9436e38d889a5a80b8d4a87e8ce0a981c8013212b77f4bb7b326663f062d579418b90e7064841b3706bbccd8196b070f16b95b41cb2064ec1b2306da41b73066ac1bb90a5067847d81a3b066956f49a07b003b71d010f11ec00cb74004295267d63f0f70ed87480473227243252e507e)) (cond (Nat.blt j 21) 0x1480254c94100b5323041b7206ca2ea14ca4106a941c67681ba30ca841804606df818f8004310207b6c8424122a176cac1648521a0400085312059214c6810ca8318041d904201418530a05060c8281064a6a0f6cac106cf80074c1e10e919214ca8106288c932b30b041b2f001d2f067f01d2d06bc0015084c10076424041d908201ba85219040214c8011ee294f018f300b93130402e4c54106a9ea136cec1a85db3b04bcd8a14c681842910b041b6300b9103056c01b36a83db1b040b54210906610842412682ec001cfc069ac1b2506ac4a2cc34186f061ac18e737053023c0019643c1bf2070e98dc19a0067d9ca0032e98810edca6804372a620166b066ed9d4196900ca933041a2806500ca95304c8ddce1ea5528106ef832ea1e01441a81cf40698c1afd06aa41a4194c8201065310807ee4c8241fb93109041863060fd8aa4c68136352322f001b81c2106fec9f81d3407488b994ec189bec1958a0000013c10cba98804197106f8c1ca400ba9450402ea51c100ba93705e8802e94d4100a9640041ce776400a532205ebc1baf06fac1b7964cba3a05ec992a54e8100532030402a19001feba95906ea54824119cc4193300eda8405e77006db85a02b403b72941064bddb72968100ca951040072ede901b7006ed81b3600ba965041bed6e700dca9604cfba950904c86542c1 (cond (Nat.blt j 22) 0x5f064f81de90720095435041967062b418af061841cbf078b01cad062c41a81a5f9c1bbb06d841ab3964b53b041e3d963b51b06a5ad4ec1a86b53b042a590a01187d3d4c84241321b50b06086542c13a306196a36cca810190ad46c1428631a06a36d92813a6001cf1641d7a075d01d236f06802e19441068b81c3647d06ac9d06b89e0750604fa0610e206ac01881da53c1db90e9076dc1db506a91f6803b69c8107195b6803aa1c010086431041b69503803194ca012aa176d2c10a10654218041938008542204df420aa001bae06cb802e4c0c10a6065dd781086cc2c1821930b06a36d0a81370001ce3073d5b893b540b50bc071fc1a332c1d6c541d780ca8728041dab00a985104cf4195706200985210586431d90a0106ad41db000ec8760418f672600b932107b3ee6281edb3209057495001cba7c1cec6b90ca875804021d9441075fc1a6ca86db5b0432a192010ca862804032a1d010ca7648069db6d6c10eda988052ec032ea5410a20a9071b01a20069c032a1d201075915581ba706cf6ea54ca4106b881aba071d81c7c3dbdb6bee628106e00c6534041bb654951076ca85a061536cec10ec764804031d9081c6ed85a07b3f69e810fec64804000854350432a14e014002150481064841ba131334e001ca46a17ac0759c1a600098541042a550a010ca85480419dadc3b6a1e01 0x106cbfed4c8641c86db5b041df2061e41ced7e186da53a046f00a64b53b041ec1f323699281073a41cf71abc86d95b06a12d4ec100eda95050981bb6842951b040076885a41d2c76f0b80b90af078e43d41c41e37078d42801b2400b5431041cfd0b906cc418b10bb078a81841bf90654208043070d029e50acc2c1065fc00b4075f85941d2806d903c41b41f01cfa062b9e06fd93a81bea0643108041c7176a06aec1b617b3070ec1e260b4078c81aff0b50b7074c41d37078c03b2a1e0100edca7041b6f0635c194842011998419f8628431a044aa4c6c42c11271280718083e20ec76280614b6c6c120076206acc4f01cff062941b390b77ab56d066d41977066c4492ea4c8241932b10b06152a4ec10b776ca84a041c3900ca854071fb616810edc768064cb6c6c10ca5428043fb1da0100dc7550715364ec1a54db3b07b3f696810ec54280400a5077a01c8197f07595cc88070ec3f2e508424106598f9839d886010f23d9e81af93bda8d942a0400b441f072f41871073d41cfb078f81df4075844a01ceb077076e1cb81981908420100954250418ef07086e4c84241070d81c802cc84c1fb321090401908081064f61524cac1954db3b042c829d882010e7620805daa1528176ed95a042bc186b008521206a364ca813ad001d20074c9bfd4a81c43c81a01da90768c1a51068f83e41cbc))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x40068b9d214ca81ba9321906176a4e810030728ad4c842410668cbb41f20017f01db8076d81be4066883b5d92011646000f50f6226075900068b41e6806f941931528301cc60c1a37065f4197f2c1daf07bf03d4ba41d630f7062d6e5bd4ec1001eb407ac81c21072ec1ba11e00751e20c86218041a22216530a04b9400798c1ee9a86b32b043bea1ae4ec100fb53504306fec6e8194c86011bb0bd067f0b800068b4197306c07694000864250440003eea54106706edc4b44b019230801aa075b81972001dbf077c5ef81b290700608c4b049c6e01d7b06eddc757a44c06c41b2f06dfc4a1f1310fe06007195b07a981b73595384ac306ed4abafb98a05fd0006df579c18ff067e401d909810d7642804695fd5db6a568100a953506ea54c24148ef46b1ac6ea4c42410699c05e0281bac07181fc14d00372a4c1c7da95a05db2a56810780002a195c1ba8643907eea19241ba85439041d3c7e4063c0986ea550e4106e8c1c377e7361c8da95a0403c98914df848f800065422050994c681070caea54c6410708436a552017e0001da507b841db77a40f20ed17e075841b7d0ca754804029d9441501ae306bb5f9d6b43d05d41e2006bcdfdc032e61810eb0f4078dc38419e00dca87804032a1c810a2067a018e2ba53219041d2d064c432e192010da86480402ea19c1fba865905ec48b85 (cond (Nat.blt j 25) 0x1ca7db6b059e41bb706ed4197b070bc1ac5dc19419bda5321090419fa07c06fc01e2a0e2066c01dfcca9db6b072a76d6c1ca9db3b0772a54241076e81d262791732cee4193616d963b50b061ea59281061e018710ca721805d2a4ca81a7db32a043b69d201019b41c23065bdf06eb400000bc1073c81b7626a06290196a2300dc87280551e1ea4ca8126f0036a5ca010da9748043b6a5e0106df01da6443073b018723c8a94a95cb0b049a805ee0edca88040372a441ca6d53b0482ea1002a540c1073d321b696c10be076a40721950b057e01a711380da9628049a1886542c1066001e301a1064a019221350bb069da1f299281060e0006d881864a9cb53a047ec023a0c8ec4008c8187106d8c8e6ea7d4ec12390da932804007c9c4c019765a1b6d4e8186db32a041ce212f001801de5178066cc0078901e360a517116317616c0a4061e018231fd16d62e06f901b7406db81de017506ff07d82842882d4186800da872041944e818818395b72b61fb54186b060f403b61d0106e1c5b85b43085751001ee60668419b30658c1daf001c2662a0b92fa0f3068b81c2aba9521904f066018a03cc1d26068c81a360c76218054d81ac193f071001bbc626068e81b01bc9b4d07afc1bb00a42570699052f60f1ba32109041a2f0ed7628041841b818c193c401da83c1ad223e0f186da32a04193f 0x1a95cb3b0418ef0dca9780406e106fe41e81c39079cc4ac19f9079941c21075e4b204071ac1f2e066fc2063e41dc1af306bfd2f0480007cb419be6e0070e01e7212a067e01d78287e31db6d6c10798d252536c3220699c1af10fe4ba001eb422507dec32d4ca010db5328044f41afc06f981d6e06690d941ff107f001eb16bb071c42b819bd0ad070cc1e6d125067cc1e3f07a8cad81eb3222067841bf3075cc1f200bf06440f14da0407606fc436990a0113b06688af0b90ff9932d4e8136206f8c007c8dae01c30079a82ac19ba122067c01e3c07bf41c6e0aa061341d7031085942c1364781f3a06fad8881bf506fcc6d428c19fb0bb077cd8e81c6f06f941ac1d4a075a41fec1b6643b50b05086542c14447f2a76d2c11b187a942a046b0fe019750032a50a013aa536cec1219430a04007cd41efb12c066b0cdc06ad0718c28019af07f070941e3f0f7067941e3107bc96864a53b041bea06fa06a81e0b981ec19f0d532109042bc19b106f8c1bef07cc818018c1bb97c1a510ca97280432a5d201081fbe074ec1ef60790669c1df3332127001f3d2ad06c0ca932806a76d4e81074e0696a76cca810ca92180402508481921b50b0402e50941141ab587cb32a045ecca432a58a0106500b9625042a4193a00f898e019ab065ac187ca96db3b041ab8001ee60097653041efd06eb81ee1)) (cond (Nat.blt j 27) 0x4280250c42010a001cb81c66071b81c3806a068b00120068bdcb41c65071b41cc2070dc1a41a2b001f770ff071a01a2e501c3a32907272c073883f800c840c10728c1ebd1750698c1eaf0b207eb81c3f0799c1c630778c3a4906da41aaf06dad0470067dc1a25076f41cb50a18115489065c56c8982882a08658c28100b6303041de50a2073429631a059cc1dc1cc02240b607106498007e078d02c25ed4ca81079ac2a5c86010b2064a80070c4c81c8c1c7b07ad45b41a3b072e41fe0fda953906a576cec1160072ac03f6a101076f01d2212c067e81841cc3f61c601698b84a81baf06c95486cc2c133886db52a04007d9c28c1f7f070c01e386fc070d01b3a06a81185adc19be067d81922076b82a82831631b50b042a58c6010be281c4007d91f6f9071c41eab0ec067ec58c1a31079f419ff070dc1c310a00b30b4070bc1e395a9072cd96280da421804a07ed5ca9b532a041b35649532a05d254ca8106ffc02a509c10da96480418f20074212042c372a5964187ca94a05aac06ef0719c1ea11390689d7f81ca50e107b9d3801c35077ec1f620709c1c2f07ea01c7900ba537046e41f3b067a03a81afc067b0a06100c8644043210860184a532a061254ca81071d87129064983d8c903b61c6010f486da52a0439ae94842410688c1b771b4a95b32b040070fc18fd07b06c8feea54e41 (cond (Nat.blt j 28) 0x1483d06068f01a36121e94ca811002e94c41074880068e4ee92f16f419b3068dc2d01ee706bec006ab81efa06ea01bb40b31e6066c8d80f9c6d81ba206ff119831e5328423105181e32001fe0775075c48905b500ef072b43b01a01b77061901ced07c9c6fc1aad07be43f01ff8072a41eb1072ec1d2b281a6f0e8181ba706ecc2c879419b133f3e61b506e841bfb4650ed86280478cc990861b6d5281864db3b0550acc2c1078b400a0c92d43218820136c066b419ab071f7ee588241fba9659044c80077f81da4073d963428290ee06ea899c183d0c87208058fdca4c4281070004a03cf72a54e410f3071d81eae06e981aec07f076801cf23654ad061841a2a262261064b43ddcc4007cf41fb2072ada6f17670758c7d84fc0254c801079f01b68060d41cbe07be06c01a7e07ba8025d954107f881c7507d943b01fe8071e41cab00cb984041c7c073e83e41fa500cb870041c7d068bc2d92a59b403b6d541077d01d7a073b0032e1081962b51b048e41abc87b532a0612d4ca81060bd28c18371c3f43a01c6c07a908ec8e0a1ad060c41923076aa4c6d42c14f9ca9d53b069f6d928172a931a043b69ca01001f2e07fd49fc1a20079d02bc2c02c81a26064a93b51b048c98ad1e5da63b51b041d72079d81c6c27c1592d4ca81a9db64a04ff029018b8429310a04067d00964200590ed46c1 0x14c1d3907dcc8ac1af907d942826136076f49c06e41be3062c01fb9073fd6c81cf90749c5a01951b80372a1012442b9fb9643906e5908641075a019fc4ae06ae01be242f001ff007c841f2707ff88285b01c3f070ec5a1e981bc03218901079b819a13f5962b50b040210848184a962a04007fac1efc07c88282b23006c2b3067d01d622353f2a96db5b048d85c81aad00adca951904a0ca96480418a7ba9631904007ea1ec82825075a01ab41a422a06cd01f2000d7653041f2100c7653041f700053205041cf506c0749c1f611f906b9c1f3307fd04908a01dab23e1a706ec4187e07ddcea81ced07afc1a7b069bcd1c1ef94d0f038d45e800c8740041bb247e3b5ba9510904ecc014c4041067a0187f3e6863db1b045ec1e7b532b10b04007fd9ea41da52381a1074fc5ec1d2107cec7cc1ae107cb41ce10a0c089c3f0ec81e2f072ec1bad532cb0b051e043af3b30f022506a801a7c0ed64280593714e81001db13aba95cb1b0419b00e3001f370096211041a6e07ac81dba074b028b0862b51b06a4ad46c10c1a3c4293a9072a81cb2874a92b0439d1bcea8e9800dc8648050ab73aea2813a35b546c74c862a04007f941b9de85b41a7c075d88a45c81b7c061a41cf207cb07901ab207bf84841ffd072b81ce007a981aa0072d81cb8072f81d3007f85507ac0db41b5c904e04894423))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x7ee595241001ab906add0e8000ca961041aad068cc03b661010ed9628041aa54ab7af962a31b052ad2b12b41ab006ad3a3f69a814ae06a9c1a254a5fda310904192c7314acc64da3b052b80067ac282d067c50e81fa6075a15d41f32075901f7a779076ba5976d2c100a965304287d965cb4b0419ea0d87508043a1d420106aac1a7b42c0689c1aa9fba65490400a0e878828361a47ef176077ac1da50759c1d350749c1d2d06bd41af10a1881fe70a1c81fa107c841efb5e02390748c1b2707cac1f731e10e327e1e706fc418be07626706dc41faf07cfc1f3d0607de1802ea59c138d2c2b41ea0078981d78077d060af101d2806bb01cf81ac5341760c1f342eb6c3f21ea58a8154b9c2c81cfb062f818e60638019b22f00b15a90b30b40b500286f074801f282e70fc070801c26163164166062f54c418e56e0070a02d94b83c82dc1e2807cb01d223320bb2ef0b94b413c065c02e8000b9637041faa932b50b0432e4101bfd073cc1fc0321c9011a64210f853a13f1620ee0b207f001f2d1763cb85ec018e0066b00a96cb5b04b804f04fc1bf90af062d81ec1f1ae43ac00a0bdf901cfc16b0a1ac283126213706b885e8fb41d3e06fe05cc1e2a5b2cec1067bc48807e2074e81f7422c06be81f662bb075b01dea681ae000282c1b40b506841f842834075dc1ae31b323906d8c1fa1 (cond (Nat.blt j 31) 0x41b34069a41a285e6070e81afe071b81a6500a6545069972d2c106956657dfba6539055c8193007fec1ff906a8419e24f6076f41c16e525b87ff06c841a777f506bdd3c03a0842014a30c1e241ca00c8524041ea77362000eda628041aefa62b31b0403a1c90107a841c755bc001db207fa01dec077f8407a88036e8c41964da3b05df9cbc1c725b7065d8193306999cd819380c4001de907fdc28674aa070ac1973064c81975736069943b65ca01064da5d7692c1001c01a335bd0a1b01b242310a28d1bc306bd81e6c6a107b981e30076e81da6069a11e5bcdfa003721c01073e41b25001b2c0a2cd4068c41de407fc81ffc068dc1db2068cc28262c03f6e8c1069c41abb069dc3b6596017ee57f1724ab076b01c6e070901cb4078e14801fea96dba3a0402e8c8c15365285a7078e81f28523654db3b0429605e100ed654068cb2c6c14bb0ed54280553728e814ba068fc05b10a1801af8076e81ff219ef0037261010dc9658041cec06be07981c6406fea5b2e8e81fba3209040076d41fe33fb4b2fba3219043608420106fd40361c9010019fe0788418f85a807d941d7707eb5eb01de10a2c81def0a0bc2860068901a2007fc4025d940146c00965430402595141513cd3481fb6075daa590c641063aa9976d2c1075d8197ba964219052c12c436190a0115306bc847b60698363ae5a81 0x162f628071f01fec077f828345f2757f41eeca64db3b05e001aa9077f02832069a029ad069a58b58981c7a0a2d019be7bb06abdebc1aaeb654219057ea5f6d96815a5001e330a1ad00668a98b6c6c15a807de800a1fc032ea40100287d16400287c060bc00a3c058400a3bc8ac00a1e4032e4d010028ea0098633040069d17f81b2b076841ab1069e81ded0a08c1a390a5f9206e8c1a3a07eed7a81dc1e77065b828ad06d957dc1c6b0789c283f0a2941a76078845066bdeb0186706a81e825f69968106cb15ddea17ac03261081069f41976984a62b041973072d8657a7a17bd06ac81f6c7a5063574001a70075fd1f97e97cc1c67077f4037298c14ff4b306c981d7c06ab01c81e72065a41de807ff81e220a2801a7107390193f00842130403210901101aae5f4fba6219057d0196f2f9065b5ec01a7b85ca62a0419aa001dfd072fc193a5f45ed071d41e2f071841df706c841fb15e006c941de307fe4287b5e37055b700b6315057841eb053a07fd0357b4ff067ac01d908817e5061c1fc17a4053807fc97c41b225e0077e81cbc0a1e0196a0668dfbc2820063e57a15e9788186f001df9072ec1936076fc1ff50a1dc1a3644186e07abcf4034fc065a65f6992817ed01cf13f81c7f0668d7901960069cdd8c1965411001a635ed07ea96e41981e66064f41dbc07fc9fc41e260a3dc287c)) (cond (Nat.blt j 33) 0x1487e00299094107eec2b59d418fc01813006bcc1ea60a2d19f4283a6692fa079b028a2062841eb6061ac80e992ccac106188182c07ee50b80584b81af1079a828a007a9028b207bf8fa41b81c38066003e2996ccac100a6525041ba13e62c1c350076210065f68ca81061940079f828ac6612f2073801e640a1e818a0441e70099c9c06cb01b220fb06eb18ec0079f42865076e41f7b0738428630a2ac1af00a998a642a041a2506fe019f6101ab7081d3e0689c1afb1d9c9806c8000dc7548047001f770065213041ab4ba621090698f2c2c166c0dca628041af9001f72321cb0b041e6575cb32a04edc03ed8d410708c1b3b75dc32a05ff400f906af199828f506eb58fc1cb3078d4286b079bc283707afc19b60aa07a06facf061c4372616010dc9848041ef1078fc1da92819f61c3066f81aa98b2c6c106e201af0002871079ac1abe5fa0085426041ae2067d81ae306b99d532cec10dc752804007bad8f298f2c6c106ba837299201001e36638a64cb3b041ae70dca65804006ab98e18c41b019bb06ef41ff562407ac419a806da41e270a0f41e610a1e41dbd0a2fc1b656c03b6a5010eda658058943b6612013019af247066a45201f7207bca8cacc2c1a31b30b041c7e0679819a5067a1ea41ab8652b31b041d019a9200078e81cfc0a2e019aa0678c19a80085424041ab5067940 (cond (Nat.blt j 34) 0x10a3e419790a3bc18e312912a07efc1df506eb41c210a1cc3721c6012ee631cb0b041de3074844a4ccc0181c05a01b2b07af828ec57152406fb8cc8361c8601073fc0105981b296b30a5881bfa07af028a4078d8256f06d98292262706ff19cd7d80062f448c1def0dc8758041bfa001ac58c1b266b00a4fc1bf76a9073f41be10a1b41e7f0a2d41eb90a39c1e330a4dc1b2c06ca19f0cb41cfb701b6306ef4c0c1b671626ad6af068cc1c67781af506cdc1b3806bd018ec06cc01a3d06efc1864066bc1a61061a81d7b85c974a0419b7005841b2429ab81b266a70a1ac1bbf0a4f41bf5069681bbb07adc28e567a32b07efc293567d1dc06980406bc81a3b062b01a3f075e41a62b642109041afb97db64a04192a004f81b216ab6a406c9c40e0068b81c621c1b230a1a01bbc0a4e81bf20665c1bb807ef02932069c5db652109041a21742801a2362707e974a62b041b29004ec1afe11aa01b206a10a1941bb90a4dc1bef063501bb5079dc28ad07ee4292f06c9080c1a6e069fc19ff63a061ec1a2b06ca9a006542305a28013906bf020c1aea001b21079e01c2a0a2d98dc013706be9f07ab428bb6a40a1859c0c841bb5673068dc3a1486010765218041e710a29ee990c24106be59e8293006fa0d06eb818a507ae81f380a4a01afd0087523041a2d00e875404187d183061b8906c9818bc 0x43fa98a01078c5ca14c681a6ed85a05583724c424107f9aa1724ec14f60a8542804006df15d82939072fc2a3a07dc41ca507bb41f7306f941f6f07fed0cc29630a5a42a3437d07e9c2a2c07dd41b41be70a0841db1472932b31b050f11bc2988420107f84287f0a1d428250aab918429d50a01077a16854d93b069fb61681585bd506ec15943b729e010edca58058a69b150a81a76cb5b069532cec1dcfb98a071536cec10fea768043a950a01eafdc5a040741c670f20f106edc032a618100ca98104032ea00100cba87043ac1b685625a43ee5355c6981f6f0a49568c29b60cb8628054d429af0cb8728041ff707df41f6107bad4302935420181f71072a50e81ff1481f3d0dc952805006eb81bb207790db41fac075e81db4932cb1b052f153724e8100ed854044e8007da0fec1f220a3c01cf418c00c95350654f2c6c1952cb1b054cc1d6b931cb0b041a37077b8036d3a306ea4ed4de8033c07bf02864141cea0d0c4292237707cba54f2cac107dbc506e9cdac00c1ce8075b81d720d76218043105071ec1d75061c9cf803380a3e028b042d76dc95a041d6f954cb3b041c78075c828e4061bdcec1ce8953cb0b0400cba6480432e98a0153f4fd005b41b3006cd81ee3078fdae828ab0a5a41c210752c807fc41ead070fdf9859828eb06ee69950c241095d54f45562063d81efc001ee1)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x1006543004fcc1cfd0a9b838c1f63070f429c1ebd0a7ac032ea08107ce81fe4070e81c2a0edca48041eda901f8296f0ea76480429d902010a764180429d90a010a18419c1eaf07ab41e7307a841a549c02e4c1410ac8802e484410fea6480428b000b91010428690a38c506900a6534042994c6010a631080428ec001df5077f4286d07e941feb150815f12eb2176cec147d0a421080693214a8147f00286f853db2b0429ae0a68a93214e810a3a72176cac156b001fb33fe077e400700ac76a07cc029f4072b01caa07206eed6d42a6d07df01f2c07c98297807098e0a5a8029d908146607dbc2a32072fea1b2d6c10675f40640dca728041d6b0a1a41fef07ecc1f3d06fec02a1c881864cb3b0437218a010c1beeedc9539041fab3f60629c00a5881d6607dd0207407a1169c1de814007c8c3725520107c07ea0f881bfa3b1001f710710770725a45a5932cb0b041cc1e6006aa41dc007f06373d07c8c29e7071fc1956a0296b06eb81eff073c42a6c07e94306fdc1cb33ae4ced820658c1e41f3307a001f8189cf01f220a7981c7e064481bad5a70a5a81cf00a9afb6d50e41072c41efd07e8c1bf56fc4af07dfc282b4630a2cc1fa10a1f42a643ad07edc1bf700a6544041c7a06f916643a9d8a014a600a762204029d89010a762180403aa1d0147f216430a07abee62810a1e429c84201 (cond (Nat.blt j 37) 0x4032d4d4100cb5370428f90a1fc2b245603b2338077b55901e7772ea96c53b0402a1c9010a8721804da9ed81a200a8210804012807ea01ca20ec07c882a3006707e801f429e40a0a82ab30818c2b240a14760a006c0e50049c2ae81429ad075841fa107fdc7101c79071bc1fbf2e566a076c61b254e810a1a829240a2c18a52bd8ac1e6c86c932a05cbd946b004902ae5a86c95b042a1906010a86428041fb3141d3b0aab01fa1071ec1ff10760a6f428230610bb6e40be0a6bc029d91010a2901dbe0abdc2af507f901d343ad0ec86480522588d2a02071dc286362562207afd8902a01e63001fee6220abd41fe2074c81fb000865400428336716a867e0778444680a4941ef1281ebf748531a0402e484c106c0a2ac00abbd30798002e4c8c10a0d428b7453f800c841c14324e14e80650a48819d39400abb81fbb074ac2aec06c0a6cc1a7507ddc1fe70a7e4292d0a2841ea739058c42810a43108041c6d0a294b0a74108059fd9d41e32078e830a2c97dd0b939214f6c6c10a3f400a7c10f4292cfeb210904189d2148681062c85eb2b0400ab8c1f6e07ef82a188601a4c862a042b36181c64677111d428a20a48829d08201426310a0400a74218056078b93b400a394287142d4705400e607d981c606c29a207ed8407d801fe80600da061434070e0a0a0a76c95b0406429a0076981fb4 0x107af96a41a81ac1820072d01b000e80a8bc8a82b3007f8429e9068c028650acd82abb17307fcc1ced0a18c296506c07ee42cc4b4032e90010623453f64fb3c1e300a8804bc2af90a3902bba5afa42b51b041f2ba7cb64a04029d09810fc00907af05b81fee073a019c1fb41280ae0e30a8a8412b075c930abd41842ba30a8f8d9c293a0a3802b655a107b9828ae5e9f2592810a8941e2d096996941deb4b0068f01ce56f8002e81b7558d9c016b07fac1ce506407ec42ac1fe96e100dc955040372144100dc953041fe40a0e0287e0bd0a890286a0a7d81a41e26077c02b3fdc953290440a0c5ca8282b4b266b2a606e075edbc8016607f981ce07c1fac120582984a81f600a9b82941fbe0a0d82b647401d884811429f30788c1deddc95319077254c241a4c872a053ad2a02c0016112507cec2a690a007ee42b3f0ade02a1cca010a872080401d8808107ef81cb85c1fa400edca4042d8cfc7c449d40f7341f47d02afa07eac29b30a68c3e81d61a76cb3b056ecf3350a4a028ae0acccaf02ba4873b51b04800a874404c142a10860107ab4ea90842879071e725b54ec10a6a4c962a040070d53d8dd82a1082017bf00021d0941874b53b04dec29ea56f332007a02aee07dfc29a707ec4297d13142000ca984043d01f2a0a8e01bc1fa80a50a7b028321f8066d41d02a1d0a010ec074cc2ab6)) (cond (Nat.blt j 39) 0x107ca01f780aaa8db8d8e18f2c6c1441bbc4fb0053103042b37076f25472c2c10749613714e8156c0ed84280400a1e83a028ac0a0a0ad01a6e07fb81de200dc8720449d1e4283d0a2cc28ef0a5a42aa917a154c860a91231260ec86280400a0ec28b10a59c2a633c2079941e3317717d1a36aa4f212807bb41eef7b13651f74ed0bb156b86077ec1cff1dbec00a8b01fea0a0e829660aa982aa00a9d870adec5dbfb254e411a112600ec984041eea07bb0299eb87d13a82e21b2cca815aa00fb935041df6073ea1b70ca816f5001e6207be01e6033e0aef61b2d4e817a94bd008d02b3507fa02ab82350acec1fec17e07ff81cf80a7905881f780aa982f41ff60f3308d82b6d0a0c803b6cd410a2e41dfb0bd0611370a5632241ee1185104e81da10ac9028ef0a1842b74282a770a9b429a3081941bb05bc5b53a3001ef03ed5b400d53230500640080a0b88c82b690a2d82883bc30a64218041ee1076481ff50a8d4287b0a89c1e81e370b20adc0286307afc283d2b8076b5c9002300ad9c28ee6670a1a03b42a340a1e830a8982f01e36521009531304022c0acb41fe00aac05d81ff6073c0282a13000cba70048b02b3207f8c29eb0ad9028eb7f10a5ace9c2abd0a7844e41f6f0a9f42d01fed06abc3a82a31132075e42afc0a39c28390adb16a29dad4ec1071cc1981e340a8b055b15ab (cond (Nat.blt j 40) 0x41d36075dc1eba0a8801cfd073f0006a0a2075d01d61073941d3e001e01eda0700a70670add028f6062fc1dba074dc1c3c06bdc1b6406cd4007706e078dc20688c28f5212001d81c419c1fc1ba01bfb2e9a410a0e4032e95410ecb5480402e9508107da81d6d074e81cbe074dc00680790605019c1e31301db33bfb2d8e41ecbfd6b04810196a074ac25d50a01fd63109041d67001bc1d27067941fb0074d0007841806b07a68e062069f8032a14810ad801caa0065313041c35241dab06cc0036e9d41db753190430ecba9804006d2c1e25fecb76907fb2d8641066f214ed86c1066f0070184406a1c28250a5b41cbd853a61b041d25066e800c2ab90043c1cf3005541e6d00840282c0080b0d0025a070e80212641b3400760036e994100528282a007062066a0028d073a0029f073980241841d260080ae8002102250070a0bc0182b2e0050acbc0102b3f0030748002c1cfb00a073e00282aa600a0a9c40242a740080aad401c2abe0070afe80241ff000a077ac02428600080a19401c287e0060a3b4014292a0040a68c0102af80040acc801c29f60060a7dc01429f80040a7e400c2aba0020aaf401b2081ce10abd0186b076c02afa004982a6d0a2cc6c42b720a28428310a0bc3bc29f7501a752bb0a5c428f707fd41de91284a1246d1bd01a720a8dc4bc371d92015f4287079b81e72 0x42a660a7b01b419c1d360680758c1dba542a61b0419b707398ba54a041d67075942b32002a82f43b02b002594c4133608631080510729c1ec1ba20039c2803882e82942a41f4a34e06cf81e7a0aed828a4243077066071f01dfc07ea01cc7082b6206f0640744000b10a10b20739074c2977078dc007b07e0e50af0b70a30b00a00b106cf01e781c2bb40a28882cc0730ecb828043b2e160100ba852041fa30750ec852804a5c2b3c072ff217592c1342971078c400b20a9068f8293006306d001d01dc2f81d82a41e43802a82802c42a00254c9010f95328043a54ca010097533041b31079b42ba3066cc1ae0074b8032a0881063062095310804e0acd42b330acc42b2f072d8026149811003e615010789c1de7077c42967070e01da52c2068d4292768190006d0700a00b70b00ab06a072cc03a61501077941e25781f75072e01bbb0c1901da406af949d8c281075f82a620019c2ac1be095ecb4a043b2d4a0152b431a0402e9488107b954a98c6815000670770ae06e07a07f07d0610ac9c1caa0ac94806cf01f6d0a18c2a25072c01cf507aac1d22073b01f75073bc1cff074841cf34c1d7707afc1d36002ac2b01d81b41e42b41f02841d01841f803b7240106c84706df803fb250100fecb604407d841ba506d881d6b0a0ff2ebf5ac1076e01cf0081fbe075d01cf7074d0e073e81f6a))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x1067dc01230bf0f40ec075d41d670a5c81fba0c2b26079c81de40e98218041e390759c29c00b50f81210ed0f20ea0eb0e80a5c01fb80a2d81da0075cc1bfe0afd829b007bd82b7400b8541041e41deb075b82941d7107cce0ad4c681003f02d439c2dc3a02f83a83bc3b42c43b83f82e81801841881b730afac1bf75840addc2b750adcc1cfa95cb84a041941a01981bba078b01e360a6b01bab071f4296c0a2c82a740a7e81d6407be81d3b074f01d3f075c4207ef01dba075801d6f075841c000b30ba0b00e60b80fc0ec0a6ac18fc0b1f9236778b301d2d076e01dec074942aa90748c1dee075f41d24003e42e43a82c82ec3b03902dc3ec3ad30a090021cc801074a10365701b6f0af9daf4c1c196e2018802614d81069b01e6606e9c29f60770a0f0540e0983108042a271c2ea15201074a02828075bc1d2b076ac1d710aad90a184281002cc2a42fc3983cc2b02d43843902c43d4394d5c1b6a1c032614c1702be10fec858041e6006e8428a8074e81c42a6a0a58829a259c078b019670699818f30b1d4933e601d67066f01d6d1002ea14010ba8528041d22076b41d69077842a7e0778c1cf8073e41d720029c3803c02dc196406fac1901d3a065941d62076ec1d70075003b429828c2943bc2bc2ec3802f82d83a42fc706f841990063bc2c714d406d901dc81018c1a41d6106e9c28a4 (cond (Nat.blt j 43) 0x107eb900a3e01fac0aae81db7068b01dbd06ae82a60070f82dc2f01db5076b8da54a04012d13112516012213212a13f13b1351381610f706ed840a6c01ab807ff82d82dc3fa54a0107eac1ff90fe97280500b0b01ff606ff0c0a3d01fa80aad81db3068a01db907cf01d72075c42bb60ae901db4072a01df70abb01e2f076dc1dfb076c41a7c0b3004f03c44f83f8b06ecc1eef079c43a01cf31020b806fd801250f90f10fe13b1361260f60f00fd12e06ec81eee281e700e7073c83071ac02a5d441073bc3a02ce40b0a590a3dc1f02dc3a81ffb0aed41e81d3806d907078941eab06ffc00fc1230f712f13513b13412a12412c0fb073b839c02a54cc1073e02a6b073dc1f7d06fc81ff908731080439c3a01de000ba613042875077cc214c4201068bc3a614a01070ec1ea506fe42af5070d54a984281072cc01320eb1231240f00e80fc06ea419340790780b2d83a5cca0158032e150106f0c1e419c2a6b0e300b7533042f42f800fc1210ff0e40f712a12000cb8560440afd81a02ba81c297e0a3902aa60a8b01d760a800a7531041da2077e418429a7067dc1881da80adcc3a610a01076941e7c0a8f0012c0f40ec0e00f6076aca0b8078fc032e9581070e40329d5010c29b907bfc2b7d2c2003a44a42a828c1be1003d04842f83dc2f329fb5ac1cb7ed6b043fb2a201076b3fb2d4e41 0x44e45a45845b05d85a01bed07ca45074d82aa90b4b9b0a79c1942a75953a61b041841a6f7829f00b3fc2cc3b2cca010a0841841c7b07b94507ea439439d4acc42810610a2b02b34004d45805945904c04f44b45b818570a4a41fbd0a78c1fbf6c29ed0abac1de8068f480f10b00b10a0cc207b8df068075c02a02bed0a0f43b4017113416312f16413c12c5829e21c3c02bc2c0283206ba828300606829ec0b3ec1be80b1a0207e983b82bec0afa81d6f781d750a4e838140058c4ec4f84945884b84f02a210ad076d957c292707eec029d0c410a7e029e00a0a02aa00abf81ca1076d802e90901077841e62072ac1fe700ba212043b2c8601005ac4cc4b84e44f84d84dc4804a45b44f500a6f01fb868292207ed82ae4077841a360779c28240a0a81d7a5029e606f882c3a070a829fc341dab081f01f41d7e078a41e3d075d82afa075d01e3f077b81d75004e05904c05ac4b44f44d45a84f04cc480c06f84f0a6ec1ae30a0a4384388d07edc282539d0ace48070f890a4a42c390a08c1c290a48594c70719c380a0e500cb822075bae0a810a78695358ac1078d01c3806fec029d51810eda75d63b04016413016512f1371361661222429b50a0941e2307ff42ec2f01e27079d41bbb0b0cc1c230a7d42b3300ecba3041c37ebafd6b042bbd0769c1db6076a02dc012f13412c1331631829b2)) (cond (Nat.blt j 45) 0x401a11a61761a417c1af16817e16e5029a02c2c74082a240a5a82b2c076d828720a1b02820077f01e290a7d01da4069f81f7c074d03a41ca5077a0287e077cc1dbf07a941e71075fc1db10b0b84b8017717b1a81761691a517817416717d16d00eca940520a5f87fdba639041d6f071881eb1079f41e62072901e7e0719bfae98e41075d04075981d69c9eba7a0723ae9e81075c02f41da1065f81ea13e9005dc5e86b85b81a3506ff82a01c3c006b45d85805b45e41c65070e41eac073d3f6e9da41005fc5f05d059c6ac5ac1d69075a02d650a1881c38075c44074fc1c630728e0a8c428107aa7f6e8c6410069c5f05a05d05e45c46806884ec1d6607594283f070d42c67068882abb0b5a819f90a4f41db40aa941da9076a02ab9983a61b042ab60a59030a0d81d26076e81de6984d63b04a005e45945d85905d41d63075882868077ff27ae1281076e432508201006805b85a059c5ac58c5d84fc5cc6885c85e01bf7071ec1f3306f95cb83a0419029f00a4d82a7e076b8283c07fb01fea2ce074fc1a42ab2dca7319049076842aaf18282b077a81db10a2c43077e01dfa0a40087420041e33078d81db40acf81db3004c42be30843108066329d281076ec016416b17b065069cc1e38077ec1dfa0a0a83078d002615101077c01def004bc5a44b01e3606ad81e33071d01db8076ec0 (cond (Nat.blt j 46) 0x41d800c7901bc00829e90042000c6e81db10021b9074f001e81ed1e21e51bb787ac7d87c07b06c07f0181d0a9ac29b10adcc1e2906dcc28bf0a38c1e630e94218041ff8078b83b803a6110107abc2a7307da4292f0a4ac1ea50799028bb0799825d48601079d001e01b41ab1ac1f6707a46ec7987907887b07846c46e06901dac074dc1dab2c1dad07498a0a78c1fa9073c440a4b41da8071bc1df607ab41d23077d25729d281077e428b606dd01ca7137183fb2a6010aeb42bb90f0074dc2aa5074f001bd1b11b71be647987a46f078c6d41d341a1087541804029d5081075f81d37079bc28b8075bc1b70076c01ca307b8b2dbb4ec1541630b042ba8074ec1d3484a521a0401a81b84c78d4541deb075e81ded0a49001b61ec1a11a71a61bf1ae1e21b2406dc7a121ee1b01bb1b917a07c841d350718c1da74d4071e81dea0778403698cc172e9b6cec1071f01dea07788292106fa81dae078d43b25d201076bc03725d41076d76cc84241079dc6fd321090403f58d41ecbfd3b07b1ff5ac114f9c0c75d32b06dd74cac10ec754804c0031a7079a800c5d01ea90021771f7005d86986b85f45dc6905fc6c46ddc0a6a09075d83b261601071a43b261201076dc28723b3066f42c343e5281d78071ac3ec1eaddb64219041ea5076e41ea607aa418fe98b752a043b1d4a01db7543907b3f6de81 0x10020cf22f07b0041c8841da900455eeb6fd3b0400c7482c0008607eb800d316a00319e07784011b068a400da0778800ce072f800c7c08801e3300322a3c1f27003079078cc0081e01de40022270a5a001f21e65c7ec8ad23532205841bc07581e770076f4032dd941ca7ed3b041daf07af02be7076b01bc0443187cd01f11f81c8070073073882802841e2a0fec848041e2547d07af01df007af41df2002307f81f400c1cfe0031f40a380010c07ca40187d87a41dff0071e81f9072e001879c7e01d80147c8029d8dc10031f5077dc0087d01ba00041c3))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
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
