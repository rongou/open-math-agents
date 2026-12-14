import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,false),(3567,false)],[(566,false)],[(18,true)],[(3567,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10028c0372e8c1002840372e5c1001fc0372e541001f40372e141001ec0372ddc1001f803661d41001f003261cc1001e803261c41001e002e61d41001d802e61cc1001d002a61d41001c802a61cc1001c002a61c41001a40372d94101300b98630404402e6184100f00a98650403402a6184100d00b9761040600321d8c101600c87610405002e1d84101200a876104041a00987650403980098763040440372d54100f00dcb53040480261d5c1010009875504010021d954100000003c10087653040100372d1c100000027c100dcb45040100261d1c100000007c1009874504007f00d643504007d00b643504007b00a64350400790096435040077008643504007500764350400730065437040071006543004007100b642504006f00a642504006d00a642104006b0065427040069006542204007400b632504007200b632304007000a632504006e00a632304006c00a632104006a0096323040068006532204006900c432404006700b432404006500a4324040063009432404006100943220407c0210c90101d00843220406c0210c80101900743240405c01d0c88101500743200404d0006432204044e00643200403c0150c90100d00543220402c0150c801006006321504010018c84c100000033c1006320304000000af04010c8081004005210204000000df0401084081 0x4012c0fed87804012a0feda680401280fedc580401260fedb580401240fed9580401220fed8580401200fed7580400fe0fed6580400fc0fedc480400fa0fedb480400f80feda480400f60fed9480400f40fed8480400f20fed7480400f00fed6380402350cb43280402330da43280402310ca432804022f0ba432804022d0d9432804022b0c943280402290b943280402270a943280402250e843280402230d843280402210c843280401ff0b843280401fd0a843280401fb09843280401f90c743280401f70b743280401f50a743280401f308743280401f10c543280401ef0b543280401ed09543280401eb08543280401e907543280401e70c432080401e50b432080401e30a432080401e109432080401bf08432080401bd07432080401bb05432080401be0c921080401bc0c821080401ba0b821080401b809821080401b60c721080401b40b721080401b20a721080401b008721080401ae0c521080401ac0b521080401aa09521080401a808521080401a607521080401a40c421080401a20b421080401a00a4210804017e094210804017c084210804017a0742108040178054210804010584019085c1003167002168005c85b410c8420100400fedc604000000ef0403fb7101002bc03f72cc1002b403f72c41002ac03b72d41002a403b72cc10029c03b72c41002940372e941) (cond (Nat.blt j 3) 0x7ae988641008d36e988641008cbb6588641008c3b6188641008b8afcba661d8864100b9e61d0864100d9fad90864100d97e990864100d8fa990864100d86e99086410088cae372cc864100887fa8c8641007ffb68c8641007f7728c8641007efae8c8641007e76e8c8641007deea4c8641007d6a60c8641007cee9cc8641007c6a5cc8641007bcaa661cc8641007b4cdbf98c8641007accd3b58c8641007a4ccbb18c86410079ccc3718c864100794cbbad8c86410078ccb36d8c864100784cab2d8c8641006fcca3e98c8641006f4c9ba98c8641006ecc93698c8641006e4c8b298c8641006dcc82e98c8641006d4bfaa58c8641002277006c8bec8ce618c8641002276006bcbe08fe1d8c8641006b7f94c8641006afad4c8641006a7a54c86410069f654c864100697254c86410068ee54c864100686a54c8641005fedd4c8641005f7994c8641005ee994c8641008bbb72e8241008b3b72e4241008abb72d82410088c8b6a61d82410089bb72d4241007fc8a661d942410089ea61c824100ad3698c8241007fb72e842410088661d44241007fe61cc424100587ad8c4241009ee990c4241005903fb72a01005883fb6ea01005803fb72601004f83fb6e601004f03fb6a601004e83fb72201004e03fb6e201004d83fb6a201004d03fb66201004c83fb71e01004c03fb6de01004b83fb69e01 (cond (Nat.blt j 4) 0x1431650b0404ae326510a0403f8edcba990403f6edcba690403f4edcb8690403f2edcb7690403f0dcba7690403bcedc97690403baedb97690403b83eadcb97690403e3fec87690403e1edc87690403bffeb87690403bdedb87690403bb3e0dcb87690403b9eda87690403b7eba87690403b53bfed987690403b33bdfc987690403b13bbec987690403af3b9dc987690403ad3b7eb987690403ab3b5db987690403a93b3cb987690403a73b1ea987690403a53afda987690403a33adca987690403a13abba987690403a4edcb9590403a2dcba9590403a0edcb65904037edcb965904037cdcb865904037adcb7659040366ed97659040364eb97659040362ba9765904036ded8765904036bec87659040369dc87659040367eb87659040365db87659040363da87659040361ba8765904033f369e98765904033d367d98765904033b365b987659040363a987549040361a98753904033fa98743904033da98752904033ba987429040334edcba19040332dcba919040330edcb61904032edcba619040327331d98761904032532fa987619040328edcb519040326dcb95190402ff3299876519040269edb6419040267320dcb6419040265eda6419040263cba64190402faedcb3190402fda9873190402fb98743190402f9a98721904023cedb621904023a2f0dcb6219040238eda6219040236 0x1a7c864a040535987b64b0402e7a7b864a040531987a64b04052f987a54b040528dcbe63b040526cb4da3b040524cbad63b040522cb7d63b040525987d63b0404fecb5d63b0404fccb4d63b04057fb64d63b0404f8cbda63a0404f6cbd963a0402aebad863a0402acc4d863a0402aab4d863a0402a874d863a0402a6a7b863a0402a4a4b863a0402a274b863a0402a054b863a0404e9987a63b04027c74a863a0404e5874963b0404e3874953b0404bccbda62a0401f7bad762a0401f5c4d762a0404bb987b62b0401f1a4b762a0401ef54b762a0404b5987a62b04056598a432a04056387a432a04056195a432a0404ad879542a0404ab879532a04053b4a9879432a040539859432a040527642ba1b0403e9532632ba1b0403e7732b61b0403e5532b61b0403e2a62b51b0404fd642b51b0403bf528632b51b0403bc62ba61a0403bb32b761a0403b8862a91b0403b7520632a91b04046f987a61b040434986a61b0403b1832a61b0403af732a61b0403ad532a61b0403ab4f4632a21b0403a9532961b040437461876951b04043f872951b0403a2424862951b0404bd642951b04037f832951b04037d732951b04037b4e4632951b040379328751a040377532761b0404be632b90b0404bc632b50b0404ba632a10b0403f0861950b0404be749210a0404bc548210a0404ba547210a0404a1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x405b6c9fed7a040664dcbea7b040662cbadb7b040660cbda87a04066398cba7a04063cdcbfe6b040628d97fe6b040626c97fe6b040631c87fe6b04062f639987fe6b040620d97eb6b04062bd87eb6b04062edcbea6b0405fad97ea6b0405f8b97ea6b040623d87ea6b040621c87ea6b0405ffb87ea6b0405fd627987ea6b0405fb87eba6a0405f9c87db6b0405f7621987db6b0405facb9da6b0405f8cb8da6b0405f6cb7da6b0405e2c97da6b0405edc87da6b0405ebb87da6b0405e95f3987da6b0405e75f1987cb6b0405e55ef987ca6b0405b697cba6a0405e187cba6a0405bf5e9987ba6b0405bda87b96b0405bb5e5987b76b0405b95e3987a76b04052ccbfed5a0405badcbe95b0405b8dcbe65b0405b6cb9db5b0405b4cb8da5b0405b2cb6d95b0405ab876d95b0405aecbad65b0405accb9d65b0405aacb8d65b0405a8cb7d65b0405ab987d65b0405a4cbda95a0405a2cbda85a0405a0cbd985a04057ecbd975a04057ccbd875a04057acbda65a040573876cb5b04057b987ba5b04056f876ba5b04056d876b95b04056b876a95b040573987a65b04056ccb9d64b04056acb8d64b040568cb7d64b040566cb5d64b040564cbad54b040562cbda84a040560cbd984a04053ecbd974a04053ccbd874a0402f353acbd864a0402f1cad864a0402efbad864a0402eda7d864a0402eb (cond (Nat.blt j 7) 0x4c06952f5376fdb74d63b06dd7592c17735b95e36370087544047aae1f592c10691a5eda543904406a13e069012b52a92a54a54c41adba801d94d413ae3a636e73c0a60fcb878045fc1c4dcc1a802e191010ae5a60fcb768043f2dd201b76d95b06df6a12814ae84a953a0404a10fecb28043fb2ce010fecb48043fb2d6010fecb78043fb2e2010fecba804c85e1c37db6ba37f33f0771710630a1fda865904047a6701088c79c3c43a5c9d1b53ec1810ac2cd5fc6e4684e95cbc2e1d0a015f8a97421904066f2fe17a3b2191b0ef90f07e06c0780721cb16b895745f62912cc00becc00eda95053d83f6a5e010fda98804eb03a99b403b699414673b92f94371f31ab1751bb0b873280402e1d1017255a7327610a055b17bbb69842412210a986c10b984280404692f617006613048938000017c166c6e14651b900ed965050b9ad003594d411b11631671236fd57f5655755e7984a63b06a6150e414ab0b85428044c2995086410000001fc16a0325eda8659044d83f6a1e01011810fd0f52f92e0be800000fc167c47f36133b3294bf642ea1d2010b763080402dd91010ba8638040194c00153ea86d95b046ffb654c241019eb72ffaac1017a32ffb6a81019db72ffa6c1017932ffb6681019cb72faa6c1019c32f6ea681016fb2ffb6281019b372fa62c1019ab2eb662c1016e32ffb5e81 0x4af005ab3e90a13af5b15e30f7000006f043a9cd5cadca51b802ea5d817a952d3b907b0794f777d0eb22b22f1ef63749bf8ef46a49dc7c65d358ec15e25264a80b9742804d7fd06306e1f3854a62b042e6152010642818c02e61001061984a62b059a5ac5865a0ba75480769f996c1975a63b06e369d28106a742a61b054c9842c10b900ea8781c74cf804f957b3b90710bb77b7264ff06b4e90bd1bd76f3bf43f5a16ad1cb954d63b0476643a80ad0b30690b542b871a042d4bf4006a7234fc0684e676c1fe62642c0b87780ba1be5783b606e1ba3bc6f737c57e5b05a2693d91a3b6995241974a63b047d91282e550a01143f2e16010b91f8985a64b057e47842d9ab5d984a040b85d64b06e36a5681629954a63b0404310ad542761b07995086410b97548042e1d5201d97e65b04ddae365d2811400a67660a842a56c57e6786747bc7acb54d63b06e1358ec12c3f2e12011b13711a7985a63b042e1d4e010b8532804c8806ea4e307f73f4236be13713b2bd0b7610804321d0a010fcb328048c88d12e3b65842410fd1df8d9b49dc3f2d52010b54108046b46a6a5d506414f60c87548042dd4ca013e8010add8681742961b043f2d0a011e2001a55fc4c403658c8153a07101ae92cd4f43f2dce01b7d963a04247b06e06553712d014b0da83f2e620132f0fcb7580402e5d4816ea)) (cond (Nat.blt j 9) 0x1da4e53b0405b57653e53ed061edcfdb84182006e0cb8628044bf2ff662816b3d96fe5b0610e546c184a963a056d81d0c4201069d84e53b04018c40c11abdba865906df610a81ed861090432e9ca016f972a861a040665101a589d2952adfa0cc432e1d2011a0472cbfe98a04300bf0ac99b805277344794a96270076525040194848162147f4e57e21635f763f06352306432bfe95219044acab19a87b4d953a0558c57f6ea546413ec27674a952a0429cc82011632f817a1c07b06392a7665b4d873a057c0a13c34e4a03b23a674a963a061ea58e8113f1760cba4280432e9d201dba7659069ee18a8142a761a05b95bd4e86d361ca8100a8c18132fb017997c145ec42e1367b14b446e0ea43c08ef9ac9ab0bc0bb83b5613501e915bd5c83a99bd7f559df857ad0b44d44c4025d94c1dba96590402a591816644725f05f61c18320097432059d5bd5ed0029d91012a427ea76d95b0502c942f1670e9842951b042ea10a01017890904b11b17a90d97a1198b9838d0d04ac3f2e8e012cae6eb65d2812f86e818bbaeb654e810a8742807b6544241742951b0405630b87f37a056b5691f7d86e95b057a805615b35bd5e535df82d90ec2d5fc42dc3f2e8a010fcba48043f2e9e010fcba8805094b9cadc036e9c4127200dba81059cc03b69d4166000eda85075dba56c142ae95320906eb61d281 (cond (Nat.blt j 10) 0x10b9540804313f2f60121432d5020147812600a98550661698ac10dea80060c98ad3adaa45dd7d4bc4dde54a986c100b532405e8c0063893a1a99690f89df988879018a40608c4944f4eb4d973a06d365ca815ea972a61b0421cc82011bc124001807adff9a949f57f4182a6234e36a116f5ed061cc5edcc44a86fd9fd2f421d082010f8c8d742a05509842c14a076a1b80cb98280660a986c1006e41879060917f52f59ec5a579c6eee1f596c10875328049d57d529432e60e010cb9848056e6629d4e811b70cb8328043cc02e10d017380f40f60f51ae01ff17d52d59cc5856fc18652f97277f24a12bd2a31b1061c46cd4d442f12e50cb8758057b83d615298ec112e0eb01e8818234b26701ae0065417041877eda651907a9950e4100a6525049889832ffa9a81061fc1a935a1521635d54ea3b05de032dc8201b7d542a046b0047900d98560418785e057cd8ea65a07657a8ec16200b953280407fb5ea5e96a406307763c66666e1a80609c1e44fc01d951415294eb4e34bf079061e41861061ad9a429c02550d417818ac062a9c99bc1bb9bb0321cca0176d431060b81e86b2df6552810a207b06e4b000ed95504fe432dcca01ed54219041a04b45e969c21b94ab2c00cb87280432e10a013ea0f372c6beba8d54b0432ea1e011aa4a0cbafd9b04af50aa546811daa2df690a815bd 0x11631b50002a611410618819aa062edad15d1cc88819f81924270064e95c95e17d018af0658819360e72733f23b07f67b67b47e20ba0875428049a46e86c14ed7739594ccaacab4ec5d95ccdeac02e55001c8d974a07236992811187e61ba2cc2e0678d97e63b04e0b9732804994998518c2c182600fadebc98d4d517336efedba609041c650e982c1942a61b0650e986c1514c5d82c1202150c2011b10b98528043f661601528431a04ad1ff19b317650a81d94e63b0400085431046bc2614c6010730018303bc7a023452600db98005c8c18a467d53d6fb1e9667063b4df4032e60013285bc07e0cb9858047b662950a8106e1a47b054ba63a0550dd86c1754a63b04698210c420100b95420432550a010d95428043a40365d5010b42aa662a54b63b0767ae9681eba6109041c9ee4e0cba75807b6e9da41feba76907276e96810feb988043f72620100eb95506d5398ec162fba7fe6b049d373ee968154cb63a0437150a01012db2ebf9ac16e1629c8d542a0755398ec10148818394be23854b972a07b6e986416004fb6b96bd2b55b7061898ec69c03b698416341f6062d98907e1fb87d63b05fe1ae43b1ad53cdbb5be53dd5e5f9df8def4192b1331710614b922fcbfea9a04bd93a003fa9941b4d982a057fbf9950e41382e5d4e01167472070d95e63b06d3654a81107a951d84281)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x10018f66ac73607600c985604c9ccada8c021d488106c0725221b82fe066f8196976200965350510cb965805881ef81a34068c818a6061c0150c420100853240418ec2f5067eda431905530186b066a91ed1dea610c641066c002e9904100ba64305ba0380183a57e87cba4a04036e9901db9ea6b053fc3721d601edba10907236e5281943ba1b04000cba9404bd4be4ef4192ca97431904a6a21703b472e26b0b607614199d0e986c10f4c8dba7a043b721601071006e71769d281eba731905ef01c8000da74504e060d001d0c4c10018b85e07a23b0065e919018345e67a4666768a98421904b9019eb060943260ca011c2bc2845e818a0061f0b4e4a42b61b05ac5da42a07236dd281da4e63b076dff9ac16e7016e1de801d0c441431760b07b69cc64113b6d84241a43b61b0454b9061d402af527610a06569cca8118037b00ba6130660ed86c10ea528310a043254820101bc8dd9fc89b41921063b56c1db95f0df16c95a15d159032ea56014cdb6632dd2812fa72e6e263862800b743505d0ed86c1a74b63b05d0ad86c107598ca74a04369d0a0198a742a06569d0a81731b60b07b729da41060c818600fdca9804180bc436a14a016aaa85b64b0769f98ec10cba828060a9cc68100d8d4c55d4032614810dc9858043f721601536dceba9a0773fae6810c97428041b3fae98641 0x50a975439046f32765d6810c954080407ec7e3061e402a18c817e600ba86505794eadcb402ea59416fe00a9632048b91a41a795ff4bf7a3eda951907aea54641ba95109058c81926063f21d2a4ec1c4da93a041d0187edceba8a040065c1ee10d01b019fb0098543048ccde41a39081dd0d4c8dbad2e41cdfdc1b41b80065b81a6c7b6061b1dc8de195368ec1061dde95bec31d8420106786a5950e41068d419b442f0677b743f22f341861060e71f6e9a81c85d63b050bf2369968106d00c875405fbe9950c6410634c01d4c8812f013e2275f71f3473c84d63b05b89c908bcbc909cc42811b687b965a0432108201060c4ffc1ec6dc43e1254ca8100193f066d1eb4da41a297a74236c19ea1a166b671429060cde95eac88ce943d590cb9548041a00325950106221f95efcaad29f67a99681b9ea65a065ee99681063a8361d520184d953a0763ae5e81061ac07a242a0c9532804214c8201953ba1b07ae54c6415e4feba109044d80064c0cf85c819a577e1f4a95431906552e8ec11271f06ac245b1d52e8ec100854020432150201c8db75a04372102017f784c963a07727a9ac100fa8196f0c97548048a97531906a614c6411770c85328061f2e5681c8db95a043721d2010018fe065cddb07881d4c42010853108059e0ac021d502013e1549610a05fa037215201edc96190617258e81) (cond (Nat.blt j 14) 0x1013add6e98e810bd26c26a849753a04d8c19a50019f42b807a42a3fe081c019702b63b90af53e0019f30622b706bc4183f060e41837079429060ed2f418e700edc9404183c4e01f800dc986041a663fb0a70dc9658046908c8ff83e11e832d8420100b631105eb120dc9548051e403725d81063a9fc028018f6060901ab677a068d5da83b92f9681dc1952e8ec162587cb65a06572d8e8174cb63a061f2d8e810953108040371d08100d974604192694cb63a04372502010095402047fc365d520197cb65a042f03725ce012327f032c2290119c9a82be5532cec1060f86d49f8310c42017390bd4ad46d3f973f7bd5f5dc4ea3b06132d8e8185cb63a04037210010fec848043614ca01063a7b27e9ac1d8ec95a040066c819b00608983e876033f06ac1fe818b07b63bc0660689c1a0021951416e1067e9fddff4019040c127447400dca9405ed5123c241d5042010aa068e402a5d541a985419041f8182e0af26e0a90aa72a2200ab33700c8654052e49d87f81a8187b4690e3301f0032e8cc100dba33051ef236e9a810aa00906a95fbc18a57ab34ef4ec5b062c5efdcd435d84201333067edfd019ef7ec470061e90c9fc91e8900754330401d50dc11e2754da3b052f58bc79018ab32954b963a075fae9a810628d0fc2e5ea76dfa9ac11740710053b572d067a1f95f9d1a4187342b (cond (Nat.blt j 15) 0x1001a6e0c94208050a14c681428310a048f0006100984340419e198b754a07235d52814314e1cb7fe6b075d798ec1062940069b8cc91ec99c1ab706cc11e095b806ce0ef0b88ee5989ff11ccbf01bb877277c064e81ae3062f10a018a65fa067a8f8edd758ec107800b753504196400b743107b6d0c6412419385241019f0166780150c4c17c183276e9e8127b00193f47100a6545056c17c819e27787f423d067a8efb2176d2c10c98528045bd2e9fb9d6e9d2811a3001b72068e97b819be7747f072c1f813eeba6209048e2dd50864100b75430419e31f93b71be001a3e068f11a16a07e8ab41aa976c064a9ce01b205ea00875400436a152012ba00651030421d4420106a8c19b63af2fe62e087310805f9cf9818e90076100041b22532069c419200dc97480432e5d2016fc0cb71080432dd520100b73110402dd444171fc1f89bd170cb532804a9402dd4dc1975cb3b041c13434300261510198a754a04ed84c8deb7531906e9d4c641753a61b05ec92908c003726081063f52bf67ae9e8106198785d72d8e81dcfeb7a04371d5201001a3b063b818ec30261082014ef47d06195eac8969ced86c1753b61b06129cca811250dba84806a16d8ec10018e55f1066b49a10a98e457a54e901cb832ea52010638d0941ae5061fcda419ab066a50a2529d4e810dc9848053951cde869d6d86c1 0x59332064c361f98ec152306f8c1b6206c17fa98424132b5ec36e7e653e4790689118fb65d464136b465069fcd8b1365ce81064a0006de01af545206ec01bae3bb6e9d6413ef2887f256252b5990674fe47406089976a52815fd06cf0d0b769e201811f01fb6df996c106075ba61a043a04c8ad1eccd94036e5dc1065067f019be7660db984805098ba53a05e239069d9f013b019ff10006e94519406c5403b6e9410dfa53a819fd00da94204006db01ba200a974004029d51410b406700cba7404e3c026191c100a9640041b7f5324fb193b9fc09f654219043faa5201464ea7f65b054d419ed066bc700dc9810404f50ba98480589bb6ea5641013998981dc006aec1b7607f0d985480436dd520164036e9d0100ba751040298c5415fa00b8753053ac806bfa616986c143d975a61b05e4340aa7a13295a798b753a049d713660e811fc181a39328510a04006a959428751a050a144281751a60b040063fc1b6606f0c9854805ee019765a400ba761055ac18732ec069d5dbc19b5063d50c81afe063dd18c18e163f00b7630041a2e4b2ed65439056dc3f2612017b600fca9405edc1833064d403261101067a01a200c9842804f95dac89c032e9c4100ba75305dbc29c029d5001ca7fe6b04298bd432e95201062d1caa94ad86c100853220479c7e0594a532a0498369798ec1069ab13694a81))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x106ed819af4fb065e55b59b4182f063bc1a352d15bf065dff9950a414e337b7ec3ea3a037c480061aced56941a2d068fc1a6b569070a4186d068ac1bb4066b53e4197756b66b061c49f569c182d567066ac7064b418e919aa5d9c1a6d0698518168c183d292e01abd10306cc4dccde002e1c9013af06be00063ac1ba60b04bc0ab4be012c832d50a014b866f00186c3b0278564cba654905a8c19a572d0638c186557f068e41c230619c1a2506eb819a74f3065c5595994182756106b0639c1ba200edb950418360fd9848071766128106ad055c2a65ce986c10a354b973a052d52cd2a8f4b1dbea95a040060c01864270062f01b7b57a06481ce81af637c53c06ff01860067f81ba7066813b0196a53e63e0608018e006cb81b22363c4d982a071365ca815ae06598da92ccdadef0ee8dc0db313654a8101100a7613041aab32f32e57b00a7655055891d5880036e604198ba75a04bb42840366148100db856044078273070b9de81af854ba83a0529836d50a01001b250706f9983a61b0662e9ce81777548732a041afe0c54208050a1cc6810ac731a60b040065bc1b7f5f8538534dbae98b04187101fe83068c07916b01962334064c8414cbc3897c038cdc9fa95891f41a2846718dc0746a064b8d9c006df913dfe403661081068b81bb34d459706ed473f556853171f1e25aa065801826 (cond (Nat.blt j 18) 0x1060c53ccff0fc0320c82014eec8da73a0419b37f72e43b6001ba05ac071b018b0069b81bf7067c14f019ba5ae420062b818b4064c01beb070ecfe02d1a5aa06eec18705ea6ae5e8062981ba806a881a7000c9842047b15c818c180187f1dbe41b01aff1830679c197d7750660e65215201419548948d99d69d3b018793f03f55290cb4208053b8edcf9c1b280a506ab8063162b0d3d4194025d51c16b800192b5a75ad4fc6e753100dc87ec19e20c07418a73f15e106e855b01bf0067a41b77072ec33711fa067872e7a9ac10018a53ef5bf06a941b69071fc2ac1a676018770e90669f1360ca81062981a6406fb419e6532c4d963a0403b6584106dc81cb607d06aa81816801c60066b9689a881c313419be066f068d8f18d18b189b67fa9a815250fe9848040361cd01c4d872a04fe003fa594187b963a041934c4d953a0419a543a7e967d4fad85e63b0713614a810c1bfa063b6a614864106ce804ff6a706094eb0006da01b3a071c018763e05b0069d81f01a382418680ba065e01b66574070d01878068d81bbf066e149019a2576676061f16c802e610813e7063dc1bb2070adcf713698e810ad064c8856e0c186037c4f037f06d3a63a73a9954a62b059ec000b87320402e1cd815670b83208055a002d69918c006cc4186d3b75a7069b5da41b2506ea8ead206cf55ac1c2b061bc1a2d 0x478d0e59a6a12d8ec11e4a75b63b0419f90dba82805094c42810da754804da8dbcdc401325e61e80dca848059369001aab7018e3063bc795d37313aebd96c1373001aa969abc18e1063b41b2f3360658da9c88c78c3f721201370371373001c740659d4e05f5d5e353961ab41a25071ec3f9eb418e106a8c18e706a941ca3062ad9fd9cc1ae506a84197f062f44dc4d04d84c04b01afd5621642018b706bac3b443ec5bf2fa4281633818655271e006d8509148e9ced8ac1c4da73a04006be81c21063901aa2062c2536a0e81069941bfe12212337a0609cac44fcc8189c4a42cbb5d4424113d94d753a0405818a4069e818b613045a9819fe071b4196053117612953b13d12f06bd81c740f712566c6785bc532062e81a7c063801a7e156e0c9c3fc3377086e53ec6c84a05fc01ba1232f23740018be069f146763d6e94c0193e52f062881a78062d04b41c6b17412712e6a4067f14e44ec35b606af01b240709419fe56a067a09b403215001062dc1a790638470b50a20018b6069e19a01974062801aba6a25b8071e0ff44e034fc06cd83fa60ed8ac12406a0067e14d41c6e0f1062d01a766a6064e90809e56c423ae3bf0a31a3001bf6062e41a77062940372a18106ffc19f85640678818bc0dba94804baa529cca8117eca7d63b04329d52010019f1779062cc1a715af071bc1933)) (cond (Nat.blt j 20) 0x106be0192295cb74a06577212815ab0dc9528043fb2560106cc01be03a5063f367b21281732b60b041b6c94cb73a0400a76fc069d01cea16d3cf91ff0193006bc81c73064d81af406489c88193a066d81ce10738c8c0698021d0881155fc642234b06ccc1b27101c3c066c58b95d3176a128195da84a044fc1b290f80648c0071bc19b2064d828dbe01a707f822c1a22c1ce60085422055ec032615013fd072edbf08181b2285c984a04021508011650719c192806ba818f63a057d06df83af176e12816bb842b61b04dccca40069a418bf063bceccdf52ac18f957a0cba848041bb06236213fc001ae93ad001e5bb81920064b18904e01881ae8062f0322207a78ec01845f4ec550a986c13b20019a65770776f006006b9818be1e5064a9bb018ba1fe6225786f80718c192606b9018f2072cc6f06f41a64072e84f41ce229bc8b6e46721bb0719c1aa606680e068d0c2437210a0116a64881d46d82c1a85c63b06a17186c117f1f40a75328047e8183106e86a32d4e811630da8328040064881bdb91806af818b21f65fa072e81a3c00a653504197d56e00dc985046c5ae81a7ca61b60b04ec80261098106ea01c3bedc610905b9418f306ad5994fb41973068b5b8c18b11b856b6eb072b44c01c36063e41ab7063941b3f84cb73a06132d4e81842c61b047b14cad82c10f984280436a10a01 (cond (Nat.blt j 21) 0x106bb41875066941b690658dbeddb41a29701c77066cca9c1d631e6076b5de41967074f01bfd073b01a2f066bc1b6d073a01c7d069a402e988c1062881c64a72b61b04d26c2818bb0f827e26706cb4a8c02e1cc0106d26206b80197e6a81681e52c03f72581985b62b05be01c6813d752b61b05dee529d4a8198cb53a042dd4c6d82c10875318040065e81b3e762067f88ac1ba632dce8127c249f81ba7063fc19730d98328040065dcfcc4b4a9c9e41cb406cec196573f067ec1a3b075fcbc1d52d8ac1063f960985328048854b62b056d45bd0062b0196c06895cb73a043faea60100dc942043654ca01065801b7ed9eb85a0403721b10f9854806172dce8106599bb018a406de81a7e0e194da72a04fd800e573a06ac81d281ab060e81cad064f9cf81cb7072c4197406cc81960760065e01d2106f881bba06d4227c1ca7065a8196873206cb81cb506bd01aa8067b81928064b019380ac00b8613049acf95afd0a8fa41e837250a0107080a0d98428041f81fc1b419616e70a0843a61b041e41b66069e0fc832ea16010c1be337195da74a04fa8fbcfc4072b06a85d52d8ec14ba98cb75a0426150a01001b23064b5513c65e6623e023a85cb74a04032e108100dc85405190906ee82550820154ca73a05532e0e8154cb73a041da1428610a04efa0cad82c13bc0680750621bea83c61b040 0x4071de81b20078801daa0fdba98044dd0801871369ca810dd81cf90b89803f214e013b40a03b913862862753106d8c0077a01af217d6262e3065a0988eec98f236e968126323f031361ce81077e419e106e8c2e08c17f86e215358ec1064b01bbe1b67604ba06bd870dba85807136d8e8117033b065b952184281a82b61b050a40067841b7f7a706bfc5b01a7d077cc19bb06df419e506985399ae436ea560116c082c48a4cdc9d93c00072c419bf06df5e941afd16a6b75750678c19b906ded3904a41dbd075cc7d818a56bb075ec1a3fb985439058e4e94c3b54ee76a3f1125069d8193c5fe06cd8add3ed7e83e43e8034adc1a81cab12e7a306bec1d711f4067841a3d073e81971465066ac03ae9941069e81b81aec5f32256372819a0083d0012c7a106be41d6f1f2073d8b2b5065dc19bf463069e41a01ca9065bc1cf8066a41b57c8891e9c19b312d068ed8d89065fc3d11912c0691d5298ac13a85f75832e9ce01feba60904187e073bdad01d74063f8325cca01175271531a60b07d94c424197ba53a043a8033f0c8753804e8c193001e071e41daf071fc489ddc1aef075947a0187777b073a819b106dbddf419b3066d41a31073b81d3e06ffc19a776f06dac1a6b068ac1965065a4406294aa5bf41c671512703818bf0fc0c19a106ed57765329ca8143142d06ae10b9bf80120775))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x4b301dba32b35ffc32a1d201dca865904811aa4d873a041b3a01d73b069f55ec1a79077801a39771061ad7c00076a41dbf7061c807181ce81a7a22b070e01a6a627069f15e81a3e23600dca46052073cc461606ad7b6e5424106cd819aa065f81a89072a9072742a861a0419b5001da506bd01b74076ed800a98420402a1d0010dba74804c073b5ccc1a73224070c41a63620069d55cc1a3706ac4329d8a013021019ba072917c41901b300019a3065de92e58e815f820045cbc1da806ed41a6f06fb41a7122b076a81db4edb9519058a0183eca7d95b0436e1d20142a751a06e1b656c10dba4280418e1001b6606b98a728069a07e41c26068e06f01aa6077e0685a062e01b266241a414029d8d0100a7624057941cb2065bbf6544241066b40075cc67245f1069995901a28dca7659069dae56c10ca7328041a7da7b963a041972001ce907691bcc1d3e074d01d32069dc19fb067e419f77e3076cc1b3706ed5a8c19e306c845a019f17e17bd06ecc1b35076ac18bd22e0a4073941cbf072e41e29077bc19c32610201263264681bf406edb136a0a811a0c4da83a041ab0063b81caa501936064e10c4d5d9bd4a4eec1881cb27a008743b5aa5243eb13b06db058807b906cc419ed06ebd39c6f1a752a61b07135d4a81094dd8b8efdd8dcd41af92750019ea06eb01b68064e36eb996c11f4 0x1edb531905a98181a81ebc1d61074ec19b1c7d842a06a52d4ec100da94404638036ea0810dba878041c6a87a962a07b6a59641001dfa06fa41a81be8073ac1eab075bc1a41b290749c1a3374a2c19b730d070e59f819f7073b5ebbb6dd964134e3c1cee073c1773d079e01aec6770739832a10a01cadb98a04f87b964a069ee5928100db870043f6e9e01071a8e63106f900077c81be106f801d31066841d2b0738c1ea30759c1841b21073fc1a2b571db6d6c1edb51090419adc7db64a0419aeedc7659041c370076547041ce000b75440402dd944106af01c3a72f079a81abe6691a3a8b964a041cb3edb9659051fc3f6e6201942b51b076dbf96c1c7d942a041bb6d94e53b04006ec81baf06ec523e407881c9c1e6206ac81af277000dba93049cc980a84984c06295ddcd5f40ba87280402e9910176c067ec1c7b00fda95041c301c1e70073b01cb0074d019f800c7644071f699281c76d95b0769bf96c106806eb019b45ef073d31f690a815f0001ba576606aa08238278061f17ac19f4071801de526a76e7677acedba91904197d76a23600a765307b6e996413b7064add2e98e816620cb74280713618a8106c901cfe001d3a5b806fec006476220206fe96dc0063761069fc1de6089b48bdd880076bc189d801aa0181beecad984a041c67070d48c01c3d069bd8b01aa157f0698c1de4) (cond (Nat.blt j 25) 0x107bc01b646ef079f4f24a065c81d3a84b963a042a1000eb965041c28181e01e43f729e01dcfb98a04eb96fe5b06e1394ec1070f00079a81c35079dbb721964100c8644041d316e67f52206a4473eba9659040079981b35072dc182d06ce5b919d43721ca0100c8722041bc1b2bdceb98a043f71ca01feb96590773fae281001c2d073074c81d01d41af207bc01db4074da1f2d9281063e419fb06da40078f41c2c076e01c2b069801d2e0a006db01d6a069d81eee076c81ef007b0ac7a16c1b306bb7eac7dba4a041bc1b01ca5071edb06d06c8690ad46c16641c1cf20a2c8da42a042f290ed46c1075c81d6c06bb81c41a32624063c7db94a060a50c681181c586ab0ca9428049001e350708c1d26078068071f81afa071d01ee6076a81a32068e01d2a073077942901b286b3441a2e0c87208040321c90107598406c8032a1ca0100a872205b674069740078c01bff076ac1bfe074841ee1076941fc1b3f074f41a69073060061067b41881ee3063071e41af563977438f071bc1901d2306506606e07abdef41aef070fdab931ea0fdba88053071f01a9a8c1c20dca9659054a96b51b0598c32a5ca01c7da94a060a90c681729610a04a069813e41eb2729310a0432a4ca01a93b61b040078941d41bf306fd01da006bd81c7407ad81d7a068881cf6c7d964a041b6f7680065312041c81993 (cond (Nat.blt j 26) 0x14e407c801bb6069329db2d6c106e0750da8638041bfae54424176cb95a04187c07398b06ba2146e42c1da8e95b0769ba56c142a851a04036991010dca428041d70280072981da90fb06ea41d2706f9c1de506bc477630fd074a41dad73a07af01eba064c4036e544100dc95107fa54424100cb954069db256c1061c0198007ac81ca01220e60769439c3a01f630789c1da7076a41dbf060fc1b7173007af81ab506abdcd81d81d2306d941d07074a41b41888ddf6c55d859a068e41cbfeca9659041abc474a4cb63a041d77d8eca4a04007ab81c7d071f03f81c79076941f3f0788c1aab6d8401c81cff0700768c1ab1732783f721e01232068068f003721c010748c380029d510100a7651041bb9076dc1ae34ab07b9dfb81f2972807ad81837edca6590773faea8184ca63a0403299101075b41d3f00d86440763ae9281126d86eb5b0418c1c76feb51090763ae5281dcaeb9b042842e81ac0079fc2f5bf41eab060b19eba86590460a2001e7d060a81b3c6fb0dca97804372a1e01a96cb5b061ea59281001c6300a864406a32d9281a86cb5b041a3206e800071883901f25077a5be01d69069dd80739441f906d8c183b6a40a80759c2a42a81b276f606e8c1da106ab438c1b67075848adabc54376b1072bc1a33182976bae6281a76db5b041ce7001e71071801c3c06d8018386a10e07b5 0x41db14baa4d862a04371d0a01079cc1c75001cf206fc860758818ea0619c1fa206fd81c3276906fa819e400b9513041c2d066f55fc38018ffae546416a306ce83881cf4078a03f729201a4cb53a040071b41ced544f01eae16d06fc41f2a441da5354173128069bc689dd019bf1ae17e1a914710021d0d41070e81a727aa067e01a3e076d81f7e4be069981e68074d86990a9cc681001cea071a85a81bee38a444945fc4e41eab481f27170069b1dc46ac5ec1bec075a81c2a0768869819bccadb87a0403b6e14106ee8706cc9e905f81f23074c3b6e1964106f9c0361d081cad874a041da7076bc1a3f17f0fdba48076ffa62810607ac17b069bc1e3f001df67631b6072880074ec1bb7075e494f3061fc1bb1070841bbd066d46074fd3e93e0321d020106ca836a5d201749320a041df2071d93e40153bc1bbd061ec7101bbb066c61d298ec14f4a95b51b053dc1bf75690669c0072e81cb7142129079ec182f07da81ef713f6fd069806073980072e01cb6128079e81bbb074e41bb906fe41ef6061dc1df7076ec1b2312d653c9dd419ad76ca95a044b9bec1d3a1772ba62c10690ca8638048a86b95b040072cc1cb0072c41ef10086547041bb3076d449c1bb5074cc1bf3077c41afd4ddbc4a41d35062ac32e15201076e1d95d981d380f7076d83e03e41964061c13ac19a665a07dd01e38))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x1064d9ed41a3006ff991a707dede7c1c2207bec1f65070c81a2a1a2075f01b7a52306c0c1c2c12f6803fb2d417fa53407b854c41ff9001f6d074f01d391bd074e01dac07d8c6801f79070f0193471d070802901a28075e81b7852106a522062c41fb456e6c02950d411aa0dba548041c7a06e92946d42c1071d41c2f5c1b6d07ea41abd7b0068ac1bf9501f6406d841c3b076e41c25063dc1c29070f5fa1babfadd964131fb5fd5d0ad46c1742a51b04bb01e03729d201529a7cb63a041e320efa8d974a041f60076c7b69d9641daeb74a045a0369cca01077e018e10b2961b50b042a10aa58681001d2a075f41f6a070b4192534e06fc41d4b06d841ab117c063ac1bfd070c41eb107ab41fe907f8d4842bc0372108100dca42041deb0779c1bfd0ea0d873280436a1d20106cec1c2784a973a052d8007ce1ed869c506cec1f77075dc1bc1aab0709c18ff77e067e41be70cb9648045bc1bfe06cc81c2a07d8c3d43bc1bf40f70db9748043ddf89707a9693218a81001d200748c1ca306b17207b914d4187800a6530041fb2070881f3f581d72063e832e18e0100b8653041be43d5874a53b041aa5072fc1981d297bd074ac1d25a86c95b041a74067c2e1ba56c1069fc1dbfdceb87a05e8df94371d8e011bc00d76340435d8820106c0da76280435cc8201074bf6bae1e8106cc218ae42c1 (cond (Nat.blt j 29) 0x418250609c39c6ec7a4ef447f707bb8197606ea81c723bb001fb0381f41ca1077fc1c6b101efb0a0c50d81bb17b906ecced41cfb7839c1b231ee07d807fc193d071bc1ca3060b802a5d0816018251a20608c3946e479ceee9ee58a817f407bac197306e9c1c6f3b8001fad1fd0e407a06ec01b202c0321d101079d418b5687a87ec1c7d077ec1c67064e41c6b071fc182a060c01838572b65d28117e07991f9c6d002a108811b42331e222c001d78181e30063b402d94c010bf07506eac1afb1818b10b81f7064d41c670b9060d01bb9749510a041ef20a0a3136a4a81c4db53a0511b6002ec1c41ba706bdc2621487881f34071cc2f44ec2e8c901c71001fa3075bd10ba07006e981af65a407f8078436e99201064bc1c61060801fac07eb81f780719c0321d541068f01f37077a80372a1c100cb852041caa00edca5046c42f819402e1944106cf01b3800a8653041a3f070bd4c54c03d3b72a564107887ca62a045bc32a5ce010ca97480432a58e0107ad8025c84c106ddc182217ca92b51b05b07ba2136a4a81070d41e23001d3f0aa06006dd81ae6064801c32071881c6607dfc1db2064e8189ee418c1a34070981c2276306dc84068b85071f81e7e0a83208041b31a8cb63a05498cbdcdd906dc800a7741b7306b8d7b41879640074ec1f6f7ed1be701b7207eb81dae0a606b881c3e 0x1071a81fad2e4072b01a7698ba54a041ae3984b62b0403f2e501077adec81d3b07ddc3f2616013a6063d91d5ce81f227760124c1a019818418c1fa8064f48ec1c6b06aa50f002e544810b95108041c790fcb5180428ea06bb01ab20095215041ef90669cb06c0fcb8280419200658a0ae5468184b952a061ee54a8107cb41f6d0fc84280723654a81ed954390418e8063c818f1063cc18f50fc8728061ee5528172e068d81eec063941db800614990e68406ca4187000dcb81041abc069f03ec1ebe065f4197b076d81db4068d01aac067f8fc81df606aa81f68073a9d2d4ca8106488193a069f400cb065e000828290030768801500718c010506488010282b0050d9d00201e3100c076c80301db35b300b0a0b00308d9bf002c1a3a00a071ac0241c6c008073ac01c1dec00607e900141fa500407eb800c1962003061e0008196c001fe61f807da83c429c1bbd06cb5810e07ca4283f0d7079842288061ac1c7106c8c007ee424419c183707f941fab1bf22e078983bc1ca4001fb807690c07c8c28390ef0a506eec1b2b583f21d2010e7634072a01e26072a818350a0b002e18c0100b9632041d6e06dd01d3000cb8350459803f2e101733171078e843b83765bad6c1131001fb13c1f81ca2078801c6c141efc0a0c90dc1bb27ba06ed0ed81cfc7c3a01b241ef07d848801ca4060bc1824)) (cond (Nat.blt j 31) 0x432e5d601972ba1b04007d0b107ba01eb606ab81861062c41d60075a01f6c07f80196c46a4ac002841f02906076bc02e61581101eb407ab81aacb8da65a06e5758ec1061d81e6a06fd0007d0782b60ac06dd41ff607abc02e98881076a81aa6070981ea807b801da623236d9681c9db65a04455ac4032151817b807cad18419ea07eb57a828e300a610304c9c1e7606fd800a60a3f428fb07dbc1f396ba07edf176d92810658c1bf2071b1bd000700a207806db41fee00b6535057b996e98e8106fc41f6b6f1071a400a006b07154607a907062dc1d7e075f0032e99410fcb65804036d958106a9c02e5940106ad01972001ec1cd0071cc19f706a94197100a941b01b41941ec1fbb07ac01e7e38197026e501d6246f0c1faa07ea01fa0074c818f80a2d81d7a43a069b81da074b962a04197c06afc193b001a01901e41c7c201df6069b0307cd1d6e59281065b81afd064e41f25074ac006306907207706607ed41fb0071e86077d01a720fec878050bc1df1069841a69077dc18ac07ef315358ec142f4aa4a547042cdbe985a06a5d08241066d81936688e01972001c5c27c741b41c81c01ac606ac42869066d01b3307bdc1ef507c8c1af5063f018fe76585b974a0402ea140107ca402a615c10648418fa0649019230649c1925001901b5827806e079ac1ca7079c418a40fcba98041aac (cond (Nat.blt j 32) 0x10f20e50fa0eb0f30e60f007be41eff07cc41823061ff21f592c1c87d65b041af300cb872041fa8079d01de6068e419b50669032e14e0107ebc19a5066c49060813c5f9c02550881067c41b260608818210cb9428072ff69681b8da75a06e5358ec1275da7fe6b041fbf078eee3550a81060d000be0ba0ec0e70ee07bec19e6060dc1ef3061e1cc8287c0668c19a20c1875061bcbd56d01a73078e75d398ec1002f02e1cc0287a5b55ae002d82ecbd43a43903ac2ddfd1cbc287907ba01d243c1eee411077a1200cb765043079ac28e106fcc1a2c066a15901bab065dc32e1ce010a4b8de81f7a07e881ff606ae01de407c801ef607bb819a406785390bc0197e065f418705eb5b2003982e42cc2dcd381de53dfc41ee507484c07bac1efd781c630a3f428ef0779c1ae706b8c1ef1601de32c32e98e0118293c07e801f7a07fe3217592c1c5d964a041806c5dba4a07ae908641003882d43801a256247020a3f41fe747b359b5967062d0788400b34a0361d9eba6a041c2f077f5cbf136e8e81002bc2a42f02b82f82e41ebb073dc032e618100dc6410403195141076e0032d9581401db907af41ab5281db506ae41ee37e3060c41ee507bbc28242de0cb953805ac41e70431f6d96814c31d4ca01067e81969075a032150a016e1078c4197fa95421906552842c1069d59b01ca307ee41ea34ba 0x1007dc1cb8007d81aa300ffc7d662a15281007ccff5bf001e3061d801bdca5d63b0401bb3f9984d63b0401b90738001be7fa006f5d3258e81006ed53258e81006e56b401b8331007941cee006fc1a640078cfb41b25006f41a6c006ce15258ec100fa46fc1a3c006f8187b006f418e7006f01cfb00f95ec401af062d401b9064fc01ad062c801b00638c01af069a801ae075d801ae062c001ad060ec01ab06bb001a5068d001a6063a001a50639801a4076ac01ad078f001ac078f401ab078f801aa06bb401a47610069818f70069c1e3c006981e3d00696a6150a41005faa5d50a41005c81e70006801e7500ea45fdf9c017c76e005f41e76005b41e7b005ed59403a417a7f9005d01aaa005d97ac0175068b00174b65421904017206ae4016e07ae8016607cbc016206ab00164a65310904016d436005b0f90016b0eba9580401697ff004e5eb4007bb837218e010059432ea4a010058dedc0134066cc0161066e4012f00edb6104013000eda6304012b0629c013400da95204012700da8520401380ea004dc18ae00498032594810049c0361950100495af4013200c76540400fa00dc6460400f8072003dc036990c1001eaf27d001eae068a4007ac0c94033162f004901b000f100da6330400f700e65350400f546800283300a64150400a0cd5f800a0cc02988541002830063d000e4324)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x4296b0a4bc2aa90a9ec18ed07ed41a67601e6b4234700aae402e98c41063c049018f24764264250ae86c107ee49128103d81bc293d0c75428044911069e018a9132066c81de6068fd0a60a54c6810a5b400c8752804186d527431a04321482010a1cd49cc428100297b0a5d41de5065ef653a8ec10019a10a2b41b3b2a70a3ec2d81ff3070e440a6a401d508810ff0ebc5d974a0418650a4a47843b400a1e0287207ab86e4712d07fc018e2468070d81ff61780aaa0197e0a2802aea243c5edc6d029a20a5e818ffdbfea6a059e81fab0c1b3d0618c3b0187f1e20798e5cad86c1003b039df0a5d44842e06f01a30c7db95a059e254ad86c10049c29f71ef0a1d05d8227e069bc28f2071b02b45ac00a1cc287b1ee1621690780611631be1b534026d626008f9898026b6e5011d09a9cc80269761008f1e9c02660629c047026606390046f264265063e402640659c0263065a40262067c40238dcfea9a040236066ac023506ee4023c064a0022d06aec0225071e80224071ec0223071f002221610089e1f259681008941829008d01cb30088b73a59281007f01cb2007ec1cb3007e84dc01f906ca401f8168010da636e9281010d2636dd281010ca6369d281010c018bc007d21f259281007ca17259281007c1d7259281010a6632d52810109e631d52810109662e9d281007a0ef804221ad 0x42ab60fd0a58819b316f0ac9029ec12a0e90a5c03f828bc07be049048c49c29ac309dc02614981085f01c656019ab06d80007398283e0f90fb0ac90021cc9810a2e41ef57ae0087520049cd7bc28be0aac8293e066bc5ac394ba81caa0ac8029e80a6801ef80a2e828f01428f40a39068030074215041b3c0e00b312c16e0af075002ab00e30a5a83e019a695d742a041c6d1ec0a08c00738028380f50abf029e40a2e82aae0a4e819ab167120c8d942a041ef30a2d4380b941ca50658029670f5066a428b307ba419b5071a428210e51ea066e10dc1a390a4bc193706ce3276e92810bb127001cbd0a0d43c82af90a7843fc2b2d0aaac2f829372e30728c3a0282907bc428b3985b63b06616d92c106398296b066fc19e56be52d124005a42a3f0a2b81eea1f50a2d01a36068ec19ba17b1e70aaf818cc3828c1e81ca0072b029620a0b84c44d83bc3c02f03cc29347b106690296a00c85440429bd07ac403b65d4106d8528b23655281069cc613e064e03d8297b08197f067c969819f3062e81ff9064cc0137069d150ad86c117236d52811bfdbfe65a041ff50039c296e1610a8dc28a60a2b06bc3e418019b7068c83cddac00f00a5d419ec068ac3cc1b2a0b6c8da74a041b000a2bda90036e60810028a70a2841ebd1e8586e82aa70aac419ad068a44f028af0a2e4d0ff0fa0ae0abcc29b3) (cond (Nat.blt j 36) 0x10738c28f3073ac5906b4292507cbc1ef30b70b20e00a5ac307ebc2a2b00fecb2042a200a7d02b6416d0aca82901d3e72f069945f41ebe06ac85cc4a5acc1a7f072d01c6e006b47c87c47bc4d44c04b03e019fc0a7ec29710a5fc4dc19e212d1b006d9c1a3b06dc028390681ec067c02cc19ef0fc0ba75380429e813813a067b41b780aa067ac29a60f80028ef701f29073d428eb0a1b42ae312a0a20f60acc4296f0a5f429f92fb067801cbb0a184217c0c3e819bd1766290b10f50665610669419620028ee073d0286c0ab883d44a4296e2fa072e83fc28e807c902b32065ac297c0a107ca028ea1f1063064c029a40bf69ef42944f81faa0f1065800073cc286b0ab843d0297b061f04a02b2f0a7dc4d428ed0a5b4be41cb90fe066f81f270a3a428e707c8c28e317a065d0c00c9824043f260a010a6cc55d50a6842e950a010ca5428044c02b03d819f41a192a531a044c800a39c1ced0a19450aaec3b829751230a3841efd1220acac19640a3e57e1ed83066c41c790a0bc7e3175d0a810a6f819e3131064e019720e917a136001ceb0a18c3f84802b291c28bf07beded080a5946f0032150415f50a3902ab80eb2f0072c02b260a7b829a607bf828e00a3d8806d8c39c193a1341331781751fe07c002ab70ea0a5c43fc3f82b250a7b4296317e0719da066b41b620028e2073a02860 (cond (Nat.blt j 37) 0x51dc1930069940347f05a02b3d0a2ac28a5dceba6a041ce80a198400dc8440418a584cba3a041e7607f800243a459028a7074bc1a2f1be0a9a028a1065cc1ce50a1fc2aae07bfc3d01f2d47edc8ea6b041ce800eb96707ae7e9ac11f23a80a1d82af8142dc6ac9b81be61631790a6f829ae17775cb64a047ec1ab2dc7ea6b041cea0fdc758051ec0081f2613d0a2801d280e21b70a984287a065b13c81a281310a4a08882b320a8c02a240add02b3a23e061ec2b02836009f829330a485307cf41f210ee0e5071dc38029794490acc4287b0a1e4a0a0d41cf9073c41cbf0a6e4187406f9c2abe1780eb0ea1750a8846b469041390c2a2d0a88c5e5b9c1afe0e6071f41bbed85ea3b0401a30b006b981c600e40028fe401efe27b071d02f4293007ce83883ac29763860a1e01cf61c1be41750e81aa0075320041abd073b43982a35306dc1fb90a6d42bc2b2d0a0c429250acfc297f0a5f4021d0d810a8987c43a81bc2b02b41ae200edb55045f01ab00a7af1f550a81002aed1341200a6ec29790a69c19ea1351b81a6067a41a631650a18419ec067ac0169275282dc28f80a4a82b280a1c828700a0b01cf0073a01e0617c16008297a0a5e0398c901aa50fd005d84bc1abe071cc1ce9072e7613a8ec10759317610a816ed0a7b41df90760a6945a31761d281009c05071a4286b072c4286d 0x100eb75704282d075c418be0600c1f6f134127068f403ae9d4106a901b7f06fc4026e06aa4498187efeb61090400ad841bc4bda0a39c18c2bb10a9e4287d1760a7f46ac186c1222240abe81f670aab88f828bd068f46484a830a895d5318ec11006028e50610aebc2a770a1ec5d029fb1a91a60dc8738041b02e0494006b12b2200abd81f637c2bad0a9d560a1e43f81a393828e31720a7e469c18680acf65d6d92c1381f3e1fe0a7a88f82af90085433041bf8069cc5c821508201dce954a041a74069d41a7a63b00c97540419fc00dc980041f610a5ac1a7d0dc98280403b655c1d9ec75a0468c6881a72ec74209041a72386bf71ff9ac10a2a01a7a06a89200dc546040736060c8501d0fd0a2d510adfc2a670a1ac59029eb179060e88e87c82ae807cd41d63064d81a631650a7cc1a651425d50a0173475ba64a04032dd5010190f91ee0ab901f31342b7b0a98c28671600a79c28b153c53d074fc032e6081235174060d4193126f0eb1be1a0163060dc19660ee07cd01a70072a1ea9dcf73a9d28106ed802829b622a0ab942b780a98029f8583d87ac89c8b88941cf2dcea64a0522790acdc2b290a194286100dc744042b6607be01d3a2470ac98187f0a7892b8197f43f4a70e51a5dcfea6a041e7572b0a7ac2867069c2552d8ec1b54ea3b041a6fdceb95a0773fad6812800a1f81e7a))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x122c754cb3b041b2100dc754040490ac03725dc10aed079c2a6e241af806a983fb262011e700ec977042a740d1c81929c74e63b041d6b0a49402b90cba658047d82bfd0ab97add086410feb758041a1ab81be616e070e01aeb00b1f30afe82ae20aeb06fc2a66076d81d640a1c81a6e067069bc7e1a0fd98280428ff0759c00c907eb000c807eb400c2b390020acf800899c0105c400c2af10030a7bc01029ec0030adcc0082b74002ac1fc2bed0a8ac2ab527f081faf0a43b70a2e46c8007e0a8a89f82b390afb02ab40aa0750a48828b81b10a8e079840a3f028fa075e371fadac10a6bca075840365d0810029c1c81ac1f7b0a3fc1ec2be90aac428b51ae0a8d478f73a5d2812a3edc4219045948e82b3007df42b7745722c22b1ed00c5423041db61af0628c0371510134689f0a6a403b65dc1281f7e06ae9f137dcfe65a0428e92b200dc7460441e05a4068dadd398ec1dceba7a0418ab06ac1bd5ae01833001f41f710710aefc2aa7088b41aaf181bfc06ea800700aef82aa607ceb7f65b04cdceb74a041a31001e44e48b82b2407dc41b42bbb0aa8c78418781a4220741f6d0a3c428a71a00a89c6d42a3b0698c187513a12d06aaee9f996c106fdc1ba5001dc4dc8b02b2207dbc1ac2bb90aa846fc1876dce754a042b68dceb64a05907da428ed0a28c5f02a231b10a8dfad5086410e6 (cond (Nat.blt j 40) 0x11bf0af063e81aab07dbb25f996c1263143b250a01001b819c296b2360b0f42b250a9dc2bef22200e8744042aa81ad2f76c52aa0779019251c1ab00a588bd41e2c072bc3225063e41ae81af76a1bc2a00ab06e801ab30a006a9c1f6a06ac4980d6e90a9ba532d4e81001ac1a01a8190aa050a580bcc1e2a2aa2330b0e82b220a48829680afb0981fc06cc20aab88841ca76ec06c982d41b2923906ca0006a0afac7f82aa52332320b0e42b210a9dd08c58c6c000660680695c03b65cc10a0948c02c370abfc28ff0afa47f02aa32310a9d5084900feb6504988293c2ef078981ca90c8f1fb06bc20aaa85806b4022e0ab2ea06bf5ff000620647819403fae9410af947e02a7f22d063b81fef22c0b0cc2afb1a42ee063c01abf1a6277060b01ddda08ddcac36e50a01062941fe45f394ba63a0767add2810a988079d64188180e2280b0bc2af70af847d02a7b2ea437101fe1077cd7c01af30b65f11f506c94f0aa8c1d3d06bd41b3700cb54004293426207ab81dfe25f907dc6849c8183e0609c8c81c6b6bbc9ea74a0406d64342c03b2d9c10a4d429392240b0ac2af30aef45f0b989f4f247857b41b2106abcb1f10a9fc1c78064bc03b255410c1d7600cb636041b24107c81ab517c26e06be41c01c6606fd0064b8cc2210b0a02af00a4b88f01ea8c54e63b0421f017a06e06bdc1bf2071900 0x41b6706f0ff06606dac1a400a207f07807d2670aab02c202334380aee4800dc76504a202c6d0acd42ab91be32823606be4ac8ac4422c0e70a8c41ce0068e428271e006d8c212036262e681d7b62f47506198187d06d271072a8185be8007a07c0760a007d3272650b1b02b340aff86f41af82b1242aaa1c60c8ac3982a30072fc1a380a0986fcac019292352310aae099819270a0a020b310ae9b0bb27006adc007f07c07507ff49902aa90aff48c10d42bb60b1ac2b331bc06bdcac371f996c122906d803a429703251bd143902a2e0aad82ac1c3506ce970729c193562c0aa001e87a41e390a5dc9882c690acc42bfb22e0aad46e81abd7770b006b801bad2b70ad0b806afa50ad86c107dd996f5382a7a001ec1d81dc1e047429712600b19c2b2f0a4bc29750aa94037211410afe08ac2ab21b70adcca0a8a85f03807e01e2a381e2207fe02aba2fb0a2f81db098dc75a041aba06ae42d81abc22e06bc4794aa8007207407523d0b1902b2c0a4b02bf62290aac08f818ff082e49a81e6e06cc5fe86f41b30078a0c07fd82ab82b6072c400710740afd48a02aaf23d00d9744042a740d974280418fc23a0b1842b290ab846c8bf08a81aed065c8a988e419f806e941ff326c082a01b31070b01c7e001b81c48e42ae00afc86c48e01ba426b078c0bec8942aac23a063ec19f70b1802b282ae)) (cond (Nat.blt j 42) 0x10a0e02b2a009754504be01c20078e48d01a7f16627026e0b194037214010aaa81e340d8742804b917ac2af906af00371d1415e516e16b5e8002fd160389434ee80365d4810dc9758041e2d22e069e578829a732306ae1ea42bfc26627f16a0abec2aeb00dc756065d2e8ec1641ba9078b4a802aa30ac8460110bf0bd28f20ac8bb82bbf0a1981e6c975cb4b04286d0a3fc1b787a507ed41fb300dc9560419e297cb64a057841ba50ab95506e901e290abf42a7f85d974a0401c2dc6f40182d01b6a0085401c2d02c41aac0060b4077f40181e60006079940201fe80070a6cc01829b40050a6dc01029b80033390020b1a000b0ac9c88f82c790aad450ad8482f4077c41e250a9bc2a3d2fb061841def2fd23f0abb41ce608ab09fc1b6606d9400a70a90b0a88f42ae42721c300eba67047d819312f20788c2a3b077b442700b1dc2b3f1e806c8c19a82bd066a400a40a50a726f0aac82c2823b00d8744044077b42a6b2f72f92f007884183d23b0aba41ce20a8e41deb00ecb63042ae026e064bc2c740acf0cbc1a2906d80ae89e819a5068ac19a600eba6304192d1f200f0c2001ded2f00a8d41e2b002901f82801e82841fcd2690b1c02b380a4e02aae0b0888d50e82bbb2ca0e5d7712c12750f01e8078cd70a0842ae32362e1072f1c85b06ce83a43a02a330a0a41b65583b89ec2975477 (cond (Nat.blt j 43) 0x11b30042c1bfd0042029763ae9a81003341d400ce94015b07647b0055c36150a010040ab94014207fe0014e2660043003721c81002298940122124078123120381cd108a071181eb570296742b1a407fec1a2562b066b42b3f336067f1594012307506af0408006e201d8f10e0fe12244aa09d81eb30acf41b7d0a9acb88ce6586e82c156206a9c1d78530001bca07206d146076384803f01c41ab93753f12e226e1a05b862023e26a07fbc18a506fac29e117c17d17e17f1a80020710ff1a90020b0e8008d8000fc06e0870a2b46888e8dd4fc400f306a283dc1b03ec1b42bb4320072941e6e1028ac5fd00c8742041d6d1a22f92715ff3330fdc74804fb468cdcc00f606c0f70f40819c194706a0aebc2ce70aec4bf41ab907aa503ff178067b819ff069fd4801e670abac00c1b0fec010180bdc00c1b019e10037c19f40020ace00701a43bc19c1981903c01883c83b8185f0632f01c2bad0aea42cf12fa2f80b38419be007543504fa4fd4b9c1e3e5f333406ba41ab80b0b41ea2079882be327b7288641170754ca2b0419f6067dd3dc19f9067e82ae2ec7fa6b0763b1d6810018da0600ea0ec0e86d92ea2fd2e140b1cbb8bf82b3f0a0f4500dc9840403725d0106b894ac1e7b00ecba304292c16907f8019e15f00ac9000e07da543ac3a170e464b98be4af4c1cba82b2500dc545042b3a 0x400c20a106206ff800c289d12f))))))

theorem ok : empty (outer blk 44 700 45 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 44 700 45 CC8.ok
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
