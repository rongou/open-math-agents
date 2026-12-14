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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,false),(3567,false)],[(566,false)],[(18,true)],[(3567,false)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1002a803261cc1002a003261c410029802e61d410029002e61cc10028802e61c410028002a61d41001f802a61cc10049c0372d9c1004940372d8c101b00c98610406402e6184101700a98650405402a618c101500c97610404c02e5d841001840361d8c101f00d8761040740321d84101b00b87630406402e1d84101700a87630405402a1d841013780261d941011700261d8c10000003bc100fed550400e200dcb53040540261d5c10130098755040440261d4c10040087655040000000f04021d94c100a0098747040200261d1410060098743040100261cdc100000007c1009873304007f00d643504007d00c643504007b00b643504007900a643504007700a643304007500964350400730086435040071007643504006f006543704006d006543204006d00a642504006b00a642304006900654270400670065422040065006542004007100d632504006f00d632304006d00a632304006b00a632104006900963230400670065322040065006532004006600a432404006400a432004006200943240400600094320040780210c90101c00843200406801d0c90101800743220405801d0c801014440190c8810123c0190c8010100054324040380150c88100c0054320040000009f040372c4c1004006321504000000cf04018c84c10000002bc1004320204000000df0401084081 (cond (Nat.blt j 2) 0x1cb632090401aafedb1090401a8feda109040269dcba1090401a4fed9109040265dcb91090401a0fed6109040261dcb6109040177a98610904017afed510904023bdcb51090401ae9875109040237dcb31090400bdfb63109040228a6431090402390cb43280402370ca43280402350ba43280402330e943280402310d9432804022f0c9432804022d0a9432804022b0d843280402290c843280402270b843280402250a8432804022309843280402210e743280401ff0d743280401fd0c743280401fb0b743280401f90a743280401f709743280401f508743280401f30b543280401f10a543280401ef09543280401ed08543280401eb07543280401e90a432080401e709432080401e508432080401e307432080401e105432080401e20c921080401e00c821080401be09821080401bc0c721080401ba0b721080401b808721080401b609521080401b408521080401b20b421080401b00a421080401ae09421080401ac08421080401aa07421080401a80542108040105c8019085c100317b00217c006885fc10c84201002c803fb7141002c003fb6dc1002b803fb6d41005bc03b72d41005b40372e9c1005ac0372e941005a40372e8c10059c0372e5c1005940372e5410058c0372e4c1005840372e1c1004fc0372e141004f40372e0c1004ec0372dcc1002b803661cc1002b003661c41 0x402f0d9872190402eea9872190402202b4fed62190401feedb62190401fc373dcb62190401fafda62190401f8eda62190401f6dca62190401f4fba62190401f2dba62190401f0cba62190401eedb962190401ecba962190401ea2ab2b6987621904033fdcb52190402b29874219040332ec64219040330db6421904032eda642190401bf272fed32190401bd333dcb32190401bbdca32190401b9dba32190401b7db932190401b5a9732190401b332efd632190401b132ced632190401af32afc632190401ad328dc632190401ab326fb632190401a9324db632190401a7322cb632190401a5320fa632190401a32feea632190401a12fcda6321904017f2faca6321904017d2f8ba6321904017b2f6d9632190401792f4b9632190401772f2a963219040089b801742ef2229863219040089b401712ec231876321904016ffe5321904016dfd5321904016bed53219040169fb53219040167db53219040165ba53219040163f953219040161d95321904013fc95321904013db95321904013ba953219040139f653219040137d653219040135a6532190402a91e6fedcb090401e4fedb9090402a5dcba9090401e0fedb6090401befeda60904027fdcba6090401e71f2a9876090401b8fedb5090401b6fed95090401e11ec98765090401eaa9874090401b0fed6209040276fb63209040274)) (cond (Nat.blt j 4) 0x100fccffbfa61da4100fc4ff3f661da4100fbcfebb661da4100fb4fe3b261da4100facfdb7261da4100fa4fd3ae61da4100f9cfcb6e61da4100f94fc32e61da4100f8cfbbea61da4100f84fb3aa61da4100efcfab6a61da4100ef4fa32a61da4100eecf9aea61da41011bceb3fb72d64100eabfb6e564100ea3fb6a5641011a772ea564100e93fb71964100e8bfb6d964100e83fb69964100dfbfb659641010ff72e5964100debfb619641010ef72e1964100ddbfb5d9641010df72dd964100dbff65d964100db7ee5d964100dafae5d964100da76e5d964100d9eea5d964100dd7b21d964100dcf721d964100dc76e1d964100dbf2a1d964100db6ea1d964100dacddbe61d964100da4dd3a61d964100d9cdcb661d964100d94dc3261d964100d8cdbae61d964100fdccd3fb72d24100daaa61d524100cc3fb59524100d9aa61d4e4100cb3fb690e4100fb772e90e4100d82a61d0e4100c9bfb550e4100cf2a61d0a4100fa8c8bfb58ca4100f8cc83fb72c64100bfbfb6e864100bf3fb6e464100bebfb6d864100be3fb69864100ee772e9864100c84cb2a61d864100bcbfb6d464100bc3fb69464100bbbfb65464100ebf72e5464100babfb59464100bd4c8261d94641008bcb9bfb59064100b93fb6cc64100b8bfb64c64100be2a61cc64100afbfb54c64100af3fb6c864100aebfb688641 (cond (Nat.blt j 5) 0x10178dd650ca810118d6f98cb686c1016df2f698681010fa98b2c6c1010f68cb2c6c1010edccb2c6c1010e56d18cb2c6c10169190ae86c1010d56c18cae86c10168190ae46c1010c56b18cae46c1010bd4cae46c1010b5ccad86c1010ad4cad86c1015d990ad46c10109d6898cad46c101094cadd46810108d5f98caa46c1013b261e986c100ffe4ca986c100ff60ca986c100fedcca986c100fe54ca986c100fdccaa1868100fd4ca9d868100fccca9d4681012c52f21da546c1012ea1ca546c100fb11ee18a546c1014e190a546c100fa60ca546c100f9dcca546c100f955818ca546c100f8d4ca546c100f84ca1d468100efd4c9d86c1014e18cb2c2c1014d98cae42c1014d18cad42c1014c98cac42c1014da1ec842810148190a842c1014b18ca842c1014c262884281014b952884281010e6186542c1014918ca442c1014a1d24842810149952484281013b90c5942c1013f0c9944281013d50cbfb72ea41013cd0c3fb72e641010bbfb6ea641013bd0b3fb72da41010abfb6e9a41013aff72e9a410109bfb6e1a4101093fb6a1a410139772ea1a4101083fb71da4100ffbfb6dda4100ff3fb69da41012f772e9da4100fd4fe3fb65da4100fcffb25da4100fc52df72e5da4100ffcfcbfb61da4100ff52cf72e1da4100feff6a1da4100fe772a1da4100fdfeea1da4100fd76ea1da41 0x1018c3b6fd96c1018bbb6bd96c1018b3b5fd96c1018abb7ed9681018d61db6d6c101ba72e3656c101b9f2df656c101b972db656c1018b61db656c101b872eb596c101aff2e7596c101af72e3596c101aef2df596c101ae72f6a568101adf2f66168101ad72f69d68101acf2f65d68101ac72f69968101abf2f659681017de1db2d6c1017d61db256c1017fa61ee96c1017c61dae96c1017be1dae56c1017b61daa56c1017da61e996c1019ff2eb592c1019f72e7592c1019ef2e3592c1019e72f6a1281019df2f661281019d72f69d281019cf2f65d281019c72f61d281019bf2f65928100e8d9b72f619281019af2f69528100dfe9ee19281016f261e992c1016ea61e952c10198f2eb58ec1019872e358ec1018ff2df58ec1016ca61f58ec1018ef2d758ec1018bad9358ec1018b299358ec100db18d72f618e8100daaeb618e8100da2d3618e8100d9a93218e8100d91d3218e8101882992d8ec100d82a6e18e8100cfa92e18e8100cf1d2e18e8100cf692dd8e81015da61e98ec100cd9d2a18e81015ca1d258ec1015c21d254ec1017e72e768ac1017df2d358ac1015aa61ed8ac100ace92dd8a810159a61e98ac10159261e8cac1017d66290ca81017ce5690ca81017c61690ca81017be1290ca81014ea1d258ac1014e21d254ac1014da1e550a81014d21e54ca81017954ca1e50ca81))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x156f0000001fc11a13bb014e5ae0032a6041000003f05da509372a196416c2ea18e0101cebb73eeac101ce3b73ee6c101cdbb6bee6c101cd3b73ea6c101ccbb6fea6c101cc3b7eea68101cbbb73e62c101cb3b6fe62c101cabb6be62c101ca3b7eea28101c9bb7f2628101c93b7ee628101f972eb662c101f8f2f6e628101bfbb73edec101bf3b7ee1e8101cca63b71e8101cc263b6de8101cba63b69e8101cb2e6365ec101caa63729e8101ca2636e9e8101ec72f6a1e8101c92632e9e8101b9fa5ff5ac101b9725ff5ac101bcdbfa61ff5ac101b93b6bf1ac101b8bb73edac101b83b6bedac101afbb5fedac101af3b73e9ac101aebb6fe9ac101ae3b67e9ac101adbb5fe9ac101ac765fe9ac101abee5fe9ac101af5ba261fe9ac101aaf25fb5ac101ae721fb5ac101addb8a61fb5ac101ad721fa9ac101a8e5fb69a8101ac61fb69a8101abdaea61f71ac1019f725f6dac101aaf21f6dac101aa5ad261f6dac101cf72eb69ac101cef2e769ac101ce72e369ac101cdf2df69ac1019bf25f69ac1019b6e5f69ac1019ef21f69ac1019e6e1f69ac1019dda8a61f69ac1019d6e1f65ac10198e5f6e9a81019c61f6e9a81019bd9ea61f2dac1019b59e261f29ac1018ee5f2e9a81019a61f2e9a810199e1f2e5a81019959c261ee9ac10198d9ba61e9dac1018d3b6bed6c1018cbb6fe56c1 (cond (Nat.blt j 8) 0x7b65442411f4012ec2b02d00854ba3b05d5298ec109854280662e9d68101e94182c073060d81d48bc21d50a01975a64b04b00b985204fda616992c100b975405b981f01e8000a9847041b0182f5b206e2284380fcba98046bcfad0cd3c41ef59508641f654219042e9d52011e4203f2e620100b9802072fb6a68137d4e75251b11e50a986c12a823600b9420043f2d0a010068d3972ebb5ac1542a61b0610a986c157400ba5420662e952810098424043f2d520167c6e423c84ba53a060ad4c681326753a61b0421d4ca0101dcd69557f80096535047887803d96576014bd695699448e3503dcc4ef5cacfbc1b819de941981c137f6008654504190b57800da765045844dc4d46f44f46e46dc02dd890100b76540402e195015e0b5c874a05aec2dd4ca0167e4f0478a98543905c502e150a016e0a7542190406ee0fecb8804ec43fb2de010fecba8043fb2e6016fc3e07d70615802e1d1016610fecb5804fa8698000017c17e44a75e13a70fecb48048f002994d41984a63b042e1cc6011b900c984206d72612811e100732110402e1d4810b87548043fb212016694b900b97560655298ec10b87208042e550a01007620005509d86c16a7237b4c872a056e82f805644654611e56ad6394f5143d405615645630ca863805dc801d94d413f215f9c02dd91010ca8748041d98d08b2a1b656c1 0x156752fdb95109044476005a55a4ba41f36ea5464101ea4590a070749320a04b63ca4cb93a0400628059c2b9056e614d802e5d081062c5fd5858dadd2e58e8100b87420402e1d0015245fe06053c2dd0a546c17e17bd1d4fc4f02a1d0201067749510a0518c3fb29201722a4cb92a06e4b546c10018750a31391c02ea10811e12a58a810018720a0009653704cf44d42a1d0a01061a94d03faea201eba965907ae9d964174a963a042e9d0a0100186a66a7b86691315380feb988053fdefc3b6e620112700653120418ec000004f0418b512a5205a26b60740be063f418fb77276073c7340a9732805eb50d4039d9101061f210a546c176edb5a04fa832e10a0166b0cb83280418c036e58c14e7b9edb6a06e5bb56c14e30cb9728057a8183e53a5a26e663e00db5130574fb3650ad46c16a1f2e5281a7cb94a043fb21e010feca780723b65281caedb8a05be832a10a01a84b53b0612a58e81236ea596410018be4432e4ca01b94e53b06e4f546c16ee336ba9d54b05d943b6ea201729431a06a1ed92c13f60a8720805ca4c4281003fae1e010cb872806e3b6528132c942d51b06e5354ec10cb94280407fe06194c0e200ba963061ee5928184b963a061ea592810edb87805b8ee3658e81a8b964a051f432ea1e01cbaed9b0407f40097653051e418222a7bad963a051f0dfb2fb61e81)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x10cb74080432dd0a010f1a8cb74a042b1fb44a56ac32e5d2014ec0a80aa06191eb02b02b4006485c8418710cb763806ddb656c15e95eb12d064b878c5dd6ad700cb8770418e452a5a463476c1224aa4a247e0b3b7d963a05f0cb73180432dcca010691ac4a547d3c78032e9d2011938029d84201327610a076e9d96417fd1e92e5ce81010ae18681060da92e18a81a4c872a043b6e920107abad973a07b2a196410cba328051a0000cba860432a1ca011ae0018ea6e76e66e91b15b80a25a00a53d6d16d98983e018f91ae061805881b018fc695db2fb6628100b86320402e191013a53a956d0feb63804197b7f27bc00ecb6704182d4b500a764404d899c0029d94c10feba78043b6e9e0114192800a963004ce1ddad3658e813402e1088107c0ef14af062dc8068c92006b96ba1a45f94ad0780086540056a018eb1a04684a4603b7aea44241ba6d95b04af0ae10a032e98e0100cb64605be85f5db85d832a15201179851a90b043b6a1e0142b851a054e03b6d0a01b4da63a0406ae17857f0695674c182706a5ed0638061419346a743d66b3430b92f35e900b953504b4a07bc38df0026b142b1796e3b65a810018ad6aa0cb8638045cd5e8191588e060881957a02e818bb70d14de1ee11f072ee0b40a9b86d95b06e1bb56c100d951305ccc0062a040b6615d8185791e88c2dd2e54e81 0x47c87dc7b46b6e76952813a0008f16f45883b6e52013a62dd4a8194b752a041872062e818ea82b751a050a1d46817c59018c06b37ed22200a5320066294ca810b4062d432e60a01ba3d61b060a94c681753d61b054c5d82c1188da62dd5281bad754a0426108201190a8c4281006c002950801543761b0432e90a0182a431a06e9358ec10018a55797b795da73a04029d0c41731a60b059994a1cc68152b731a064adcc681428731a060adcc6810cb8528043b6d4a01061dc49c3b6e0a01b85da4b06e1758ec100c982406e1358ec10619002614c01009843406d5358ec198cb54a040064f5ce818b31b522416b7ad6273d7b45bc19351c2c802e9d8c10745e2159c93a12f019a30b76108052dcecc0194400106d7f016707c06a0a842e42b761a04187b01cd5ce05a8032e9d015e700b76340402e9ccc100a7630041f17f8192c0a906c67006584196333833416400ba753056f4eb5fa4fa428437e142b751a052c0187406542613f0620148429944201060d81dcfd0180072f1f65fd0e75e5062943a07b819b466b4002dd94c10650608831107e473e3fa3855ee370082a99982a4d0ac4fe00192d72d72a060847b019b23818a30edb74804e73c3f85fa0e45e200cb74405f84b0cb8748057a83fadd201b76ed5b043844d87b12d021e61e9064917b07ac2e82ec2f02f4f012cc3b6e1201) (cond (Nat.blt j 12) 0x4036e5541cbeda5a0448832d50a0101d89988f4021cc4201a73cb1b04006ac87d9abc3b72a601ca7d63b0729758ec10ca5428066329d6815f276e96813b9a54b63b05ff000edba98047aee9f58ec126800186e6286345e400dca70069f718e81a7cb63a04dbc18bf00197a065e0197b06a8c79c0298854106a900299494147026373a00a641504994192b0b500a6315048f4fd98c0db0da0186ec9da75a066369d6817ec7e800d984405d52d8ec1754c63b04ac0210c42010b51d2aa632dd6810edc988057e1891532d8e8100dc7540437150a010048402e9cc41140098532804261442011800668d60e12292be066fdfc4a841a6426e00b96540419e43a67e65fc23200b98510418f722a228b9da75a046b400ba8528042ae14e986c185b731a0418828c0a74d63b069d758ec100a7540048bc32e952015f5001936087540804015040412a400875400432e152010875108049bc019505c16fe3f073400da623051ac196f068c18e4036e9c41cbeda7a04369d520106099300a7513045e03b6e4e015dbc819002ea4c81062a42610420152e00953260418f7752a61b055063f8817a0b5077428531a048b48ba52dd4e8153006382e3694e81532610b045dc183a328510a06e17586c10212dd4e8184ba73a0612dcc68122406309531080405f82380cb98480402a61141984a62b0418f1 0x1603c01ab30095324041a20593b01aa27207f436e07e4ea06cba5d63b043b2ea6010cba8480419c1c25294ca8116084a532a043b69ce01068884fc036e9dc1377b75d63b0458832dd5201139163cb7ed6b05509842c1064f40062e0183e06cfc1c4dfc1a766f406cf4a1a506becbd019ba7e83644fe102e950a017a62950a814bc067a9c1600018b5060ec1b3c06e37c069c46881b3a3614fb32a975a63b043a54ca0100e9754050c0036e99c1061e41a2b00edca50403594d410b95328052d83254ca010d95328041aef2e8066b8029d4d414790690785432e254ba73a041a41b01ac06b3fdba76905100cba54042a03fb2620106800dc9570459f15358ec1ecfdb5a043b150a010018272ba06be08f11bdec41a3f06be9a6c369cca010ba732806629cca816a66a8066c83b660a01425061941ea636dd6816a206b6b80cba8280449402950901dba521905798cba5a0727b696810ec98280400678c19e1067901aec23006b06bb81b12ecab81b4ac41977754d63b041b4aa41a302ae00c9754041b362e853946100a753104a67a0670da75280528d53698e815a0752cb1b0510ed54280552e98e8100ed75404036e984100dba6304ec01a2c40183006c66e06e06d01fbc1ae02246bd06b8801d94941000006f041aa400d6545051b83b69d60120c2ce5403b6e941389ed2a54d63b043b2e6201)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x4794006ddc3ba5d64b041d1f06d880062f81bbd0aa0ab56006efc3c4ffcf8833ad57e576a654219046ac1a7d0710018bc0f3073069c98f81a7006eec2a02a54f8254c82010a30a906ef03b8ff148c186534e3c1b5dfd4846b818b3305a05a459cfbc1a7b069e46ae52e94a8100a521304673d5b706184daa52e9ca8194ba32a04fa72d61b04ca9842814a9066cc006aa01fc5908d43b03f82e1529cca81788d9dcc2d818cb94cba2a0529ae8b586c1066bc00e70075431041bae07b07c53100975310432e5ce017d3cc18a50750097533041d41e82d01aa0077063069898b83890d130eda74805d5298ac100e9854049186a5d068069a4dbff6e98641060c02ac48c1f403725d41ecfdb7a0550ec75480403cc39d9029c021d08014c182b6f9742a61b0458cf0698114c0062841a7506c0b8601a3706e801b41b948c02614cc106806e06e842ccf853a01ab63a400a654104029950c157a0eda648054f419f10639cdb25d298ec10631f50a4065444b1c80e4e232d36506091bc8193e12a13d753a60b0508f27b69e810e984280403a611010fe9848043b261201428530a07a7f71e817340e94208071d758ec10edc94806531d4a8100186f06db9b713c41b700a23b04b77f90a82a213d00db975061254ca81301a2d3a10f93449c0061b0cec1b6d07f3ad7380eda948041b6a06ab418bf33c (cond (Nat.blt j 15) 0x1001935070d85a11d83f42a83f94b58fd8bc1aa9060843ac1823176070d01b77066a50984886e81b7d0ec06badadc1ae907b123062fc5a41d81b2d17e61ed54dd38c1b3b065dc19f30648418b9a75b63b069cad86c12dd52d8ac146606e06bc03c9db75a043840070de53294a8194ca72a06532dce81a52b61b045b9ccad82c10dba548041e0007c06ef41b617bb3836dd52010ca7548041a6d00b753505d4ad86c1753b61b0459a529d4a8198a752a047b81ae006ac1cc6d82c182a731a048c4480da2a12d8ec10018fe0ec07312606bd81bff13143f7ea401bfd06d8019723ef441b640647ec062a170ed9848043ec2c47dc1abd43198a754a046a803b69d010710ed754804713b13d105d43f663295281ba542190404f5c9dba7a041938a74b63b040066b1d99dc9c880371d48175dc63a05d72d8e814ad067840063c01bef06fc448d0c41b3206590f842f45d41b38124384e5dc1ef003b6a5010bd00c9654041b3450ef4e8418418c1ba20ed9738043d5494193b37c2002950d4112413300eda5404036d8cc1066f019ba6fe0f74ec4e852600fb7650419bd0ed98580439858d1a01c270fa0e554dc73a059dc07b412a0ab0e44e8064a04f43972b6dd68100c985404495481cd800638c1be20af56307a069e41be40f6424061b41afb77910036e94c10e407a0e200da651046ed6841a6f 0x13ee3f4063e7f6e596413f6068fbb3f6e281062e4ff8bdf2bb66281feb965904d9cffdced0801af700c86440723ae5281c86ed5b050bfb54c82410018f63644a4ecfd98a0418bdfd95109043b65d2013af001a25144060b81c2006fd836e18e0100ba966053f878018ec001a2500dba6404192e00ba61304197500ba6230418a400ba653041a6500dba660419f0067a1af01b7e64bcd39c6e92a81bea06ef818726a06e66666f60dba9380436ea520100ba976041c6a00ba8610418340b406bd81b3676e463972b61b05fe42b49843b650a010ed9728041b3506ea4182b4402e1d401852b61b0593001d50dc146b42f068b9cf150ad86c15e994db53a041bf906bf01ab4c9db54a047d0ad81abf84db53a043b610a0126e43e751b60b044c03b6a1201a85b61b06a36d4e81239740067b018f606e061b852bf4b3068c19e819b47c1b41bc1a8329d4a0107023d1e81b306bfc1c41aed072a85b64b045c00067a41b250db76380402dd84c106dcc32dd4e010650a87784a01b013a0b27079c7987b8ff00261498106be4a06b965729d28195cb74a046ac02dd0d41743b61b04150c42010662740670ca8528043b6a0a01a8db75a0402f10095435045e402150c41854b63b0615298ec10954208041cc9c032ea160116926a79536dce8154db83a05a3a2832b60b050a0c42810ca832806a0ed86c1)) (cond (Nat.blt j 17) 0x436e1d2014abcadb87a041ce00ca763804fa51a4182d46b06f84031d890176cba5a041ab52159d1dc4065b61ea58e8100ba9650418c1a7b5a30600b707006db4190194192b7f1066067068001aa606a8c1cb5065b15f82809064a15941d2b065d12c7eea196414af56f0edc878041b41b6a12c47306be81aacdb53209041a41a968cfbc2cd9cc1ac0069f81970072c5956a063f002a1910184b953a041b6a001a7c239072b8196557707900b865304192000865370436e14e01061c81bfa066e0186c065aaea544241009510505af9294a5380da863805057300edb95041ab8066801ae6060ba146e42c17b5ca8d95b072b6d928142a851a041b2c0eda42806936d8e81001a716b5066b41861530073d81ca0a86b95b06e54c8241fb951090402e544c10da953804c53a4cee000699c895ab41939071e818ed063972b6e6281101b3006cb9300d86440403b72001063c800719d0d402ea59c1068e888019a2060d91d018bc43623eea59641064a55841d613698e8184db63a0418e77ad0eda98807b6d44241a96db5b040068fc1a3c42d4fd4fe073919fc1a6b064b41c6e00ba8720432a1c2017f9066943950b01ab306996d4f6cac100fb96506a1b6d6c153a3a606a62a84da53a040068d09c8db64a0721b6d6c177e065a00070d41a35068c47bd3d01cba063fc19234630719018ab42c (cond (Nat.blt j 18) 0x50f81a3d070b418f1a7cb64a069db2d6c10619c1bab001aa4071b41afb2b82b700652120402548541062a018f2071e81d2b5ba0630d49d6f4032a1c81077074bdffd7941c630784b9780073e81af72b45b8073d818a6061dca7659041879074a019bf5f10f307c065ec1cbb066cd49dcf402ea54c100ba9550419710674819b5731073f0196f06d8c1a2900edc84043b721201060fc02e944c10ed8638041d3484cb63a041ce407e87cb64a041da206fec197f06ea41beb070dc281d36d8e810ed7428051d5d0a946c10ca97480436a5d201dca96590419670791e742a961a069f6d8e81961b50b04329cca013f000193c062f0a8019aa0dba8480402a61081061c0197e287075d52881c2c1212a5ce810c8732804186c001ce106af89ec19a5073c019a75b90bb0640658d3bda069941f56f5f8c3b61d2016bc87db63a0419f1060a4006aec9e01ced066916d82e018419600709029c3b210a010c8420804a076a40072ec9d53a58216954077001cba2744e8064c0372a62010edca88040372a1010dca87804192e6f0a96cb5b043721ce0134006ac09b41ce2065e56ac2b56066855060fc56f5064b436e612010690db9638051bd5bc19c02a194c1001caf06abc1a3506ab09a55b81d3444183d060d4183b072f819755a70a9481931070e418a5070b419eb061fc196b4bd0649436e1ce01 0x4006da01aef068d58a98b802a1d08100a76400432e99201068b01aa2075cc1d750ba4ea63e43b0c1a7c76a4680a7510d819f042f76606fd1fe03b2cca01062c40068b8f2c295da000758c1b63541c2d4f4070f4bf58881de8068c55c418ef063c544e94fc067ed18819eb56943e0688d0e830ed9538049001d61068bd3e819f94e34364600638418ed56f065b419e77b506fdd28d2bd0a50ae54681067c11803b2dd201fecb959040068ad3d819f5069e4707e761069cc4067f5dfc1a754b80f1fdb951904bed0ec192c4ba12afecb519044775001a265fb5ff4eb068901a76075a42b90c41ce0067991c819f80ecba48043b21d2017f812d070f81928001d3706cd01abd068841a735650759803b6610100edb84041967066fc19bb069ac19f57ab00db863052e01bea46d4294764364a20cb7628050ad946813fb7340ecb63804006cb4ba81d3f067d98a04a82cc19b2067f931429002a1d1014e077106fe52d419a90db9748041f419e24ec62e0a84208044f41b81dfa0eb729063941b79001d2c06ca41b2c06cac1b285eb0096530041d3a067c588c4942b819ad073b41cb5076c019f7539074fdfd53a41c3706ff53ac031d91010a900c76530490edca78041b66066817f819a8062f2a1b2d6c10dc8428042981bf084cb53a0613258e8184dc63a041b2b133c96fb5b05880006c801bf7))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x1071b436a10a01071d01ca0072d81a745b8076e41d70068c8036e594156b068d41b71068bd5a45e055aab84d53b055c15c4036ea1c11731240ebc84d53b04006e941ba4076941a735b3068b4d901c79665478664078a81bab06ea47b96fd5b042902cd5bc3a3b3ee6281001da206e881ba106df81a6e66700cba82041c7566147406af41cad065c41a39071dd9801e26069bc1bf15af076c04856ad9a41a2907a36056a5660a1db94219072dbb56c1078b81ba5070a55c96815d018a9072e55e55dd5e8196d001d7e06df81b7b06de8ce01a6c53763d0788d6b01dad067d18f12d02903b2a1e0156b0629c456cdba8659056981c6216916decfdbaa055950fc5b85ac1ba116d57c001d7a06dd8cd16a01da95a513d067e168a12a54e81071852cee36592810689019fe0ecb8780568c0075d81b7608cc18d41dfb06ac96901a3a068e1ee81bac061881ca2065983f01e418fc56d57d56700cbc1c6f181d6f068e41a376387b90feea546410d9c1dc02d40075cccb568418ff07656a47d56447a52800cb1ed93baa56d46c106a8c032a068e81a3e06ab18c4e201a307b206aa0490206a99b0b176c06a894a54068a13ad506da11bc196073a4ee644f80068d41a3d06aac1d7e00db95304036e5581771124075c82b9e9d9b419f70dc8748043fc037218c1661064ec3b729201071c01822 (cond (Nat.blt j 21) 0x15bd001bee06fc01abf06cb41e205aa6f51a8566174069cc1db31818bd0db9538041cfc073803c019e000d7644043a06881c2d6bb951cb0b05db725681001bec06fa41b7206ae9bc1585aac1e71077ec1c2006fe8182e76db95a04b0ed762805bc8006fa41d3706f981e7c3a306ad5ab81a5aa168d90095311041d01b72079b41aae077dd2062d0021d0cc106fec1bf906fdc1bf5060a45e0182300a8634042a0c8201532910b04806c981c6400db91304192511aeded46f5d36d4e81b86f95b043cdba407e4077bc1d385e813d536b84d93b0460628548818794bc1d2a18dc3b2d0a011c183810006ee9f841d3d06a9c1dec0a816600edc95043a97904e761be56c1531c86d95b054bc18744f20ec7428058c7b3f61e81001bb706ed81bb406ecc1d3737106a8d9f171d9d81e3c06a841af3077981ce3072b41ca90669d3d02b94cb725442414f4a76b95b05db2e5681165a76c95b0460669c02a18c811320ab4fa071f04d13c93e41be206ba04cd3a95c80076c41bb106ec1c741de536b670078d81a7b069f41a7f5bf064f4193f0a2064dd5bc187b074a55a81ca7071fd5b95c01bbb519d90071ec02a1088143d169ee592815b54ef0ecba78055baeb6592814e5068cc0076b01bab06eb1807780d997064c81938061d81f41d24069e95959ac1e31064e95a81c7a56956b06ed8f2c02a61041 0x612e5ce81078f568c6c41d7006bd98f019ba066e18d02a1cca0106ad47e82941baf52c06fd419f75b5143d803b261811fa5b5a4c962a056d725bb56c15b5072d003e306bdcfa17881da1181d6f06b9e1f2d8e811340aa84cb92a041cb15b2001e26070983075b81ebb3e06e507aac1c36063c81d6807abc1af006bc98d01e3506ac818e653609bac1ae80ee0bf53e52d06ab01b3c530066c819a6066898d54e406e653a6e8001c210708cef81e331a806bc81b600af0742db8832a14e0116e0a7201d2f073dc1cf5067cc695b8c3e86a4025440c15bb4f576ca95a0772a4424157b065b818621b106d62862b072881c62064f95ac306cd87dd8b3b2bf66c1677001bfb16f6e0060815d15a8032d910157206a841cb37fb56c56a56b001bfc06fe429c31226ba0a806e98ed9aec1ea1078ac18e8070c01c2c070a8183e1ad1836ea1e01067c4006fe81bf706a0a606e901e2e3b46b9079fc1ae006b981e296bf07a2921818e6070b81c2c070a81c28060f06ac18367818e20a742080610a442c1071e16064e826f07ea1f25d812a72001fec1e26075bd7fc5d15b5e062e418b14f400b742205e4bf66e65f061c1c001bf106fd0ebc1ae16ba0a106514dca842190402a190010ae075cc1abd06cbc1cff073a41ce50678d4c03a95b9e5317c18418019819e70ec17553353a06ca47a878bb2ff66c1)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x51a58cc3fb2a6016b53e9061941d7b07184193b2ff5ac13b70ecb548041aa106dc4032e9541cbafd6b041ba354ba53a05aacfac02e95001067adaa019e93e16e86ace9fcb5a04dadaf8e8a125cca81076dc00c1eb700509b9803c1c68010076e52a803c1c686e500e07ae00341ebf00d060dc0301ab600b06adc0281ab800906ae40201b74007072b40181dfe005077fc0101e28003078a4009ba0009c90009c80006f841daa3f53f413f601da328306bfc1afd061fc4faea5486410e70e9064f9cd8183617b001c3620fcc1e6806bfdcc48cc6f01abb077ec1a2f581d7b07b881da107bb81b277c306e06495be87c020f01018f10668c1b6b078f889018731b6001afe06ac1cb818720ed001bbd070d063f1079981afd72f2311ba06ae41df9068b41db5501d7907b801d7f07bb01ab106cfc18791e8065dc18ffa4cb63a054f4288329d8a011aa0ec068a5cae1b2e56810dc863804006ee0f075d01ebb075e81ee73ec06c801e615eb0830e5061d18e96a018f4063c949d4d04813ed9903e80381d7907b98fac1e2b06bd41af36f45ad0bf001c303ea341d7807b95bbc1eb50718018fc2d49c187206bc01afe5e906ba01b6c081b681e45ab0f53ef52f068816b83d87f8186a0f9001e2f070b01c2f3e9301d7707b91bb81eb4070fc18fb294981aef6f05fc5b606bf57a01ae7075d41ee052a 0x1002c02d41c36076c81801881b223e007252a430a054a8c4281437610a055dc1d79002b82ac2c02cc2e82b02e0037290c100ca946041c41c81cc1bea072a01f6f07db41cb2072c003b6a58107dc81f70067a41ca3074061ac03f699414e73fb078a81d41d8193600c9744052f81ddd910fd0f01cb70ba0718c1e10b81e41af906fa4d00edb9005a9c6dca4219041e37078cc1fac854b62b055883a6152013fb72206095c803a5d52010018b50eba4280662e90a81ebafd6b043fa60a0100feb9404007e0a70798c1b2ddc97219052841af2cbfda9a0552e5ca816f8001c01ed29b2b65928115fa4c953a05b07ce81c7b00cb957041b2600db967041c6d47a0728c18429818c190007607e0720780a04a107d8d5b0029d0cc100a8431041d72066c819b6077e802e9d10100ca744072b69d281076841de900c98220729f6dac106aed5860b2d4681575071e8552400b53110434a02aa06fc4036d8c010019c1d41b41b10c5d82c152006ae0fb4187000dba75076dd0c64100b754006632dd2812b5764dba7549054d4fc01a3b0769c1c6906f9cfc8dc52c4261482010cba5280614ed86c100a7522041d2b527610a04069f0670696c03290d41ca4db3b0729358ec1070d81efd07bec1c60070f81f2107bfc02a0c841070c4036988817f807bbd1d43a60ca0100edb3507293b4ec10638402614d81) (cond (Nat.blt j 25) 0x10fd9748040329d18148800cb9800402e6108152c56e984a32b041b7c00dc977041eb10b974280771d08641003fc4b049c3f81fe953f066b81fe70a298ba32a041ec1eb107ab41f105bd07d477985b32b0418a007a901f41cee4b37bb493065b14003f04a43f44844ac4903ec3903981d2307f881cf70eb0ed073ec1fe607f803a0037299c1074a003194d4100cb656043ad284032e8dc1070ec1b6b5380669c1a39079ec1fe00689c1d21062ef7290c6414a9329ce810eca75804029cc8c1087320804b4c1e01ef206e901928061d81e41d01c6a0e97328041d81be5ce986c10eba328041ea34fd754a32b041de806f975b31b0529001d484017ab072fb594c824100b532504193a00ba5360400f6073a01fb1982a61b04a070fc984ba63a054bc00f3073941a27079a41faedca743907729c864184ba72a050e9ee662e9d28152a00b982207728c4241982a31b0400bf0ed0ea0eb0e406f070077841a21071072077cc1e3b07406cc41d56d5198032e9581113d41e81ec1f51b41c6406feb297592c1ca7d65b041e223af5b0001b29070b4b363002f82e83983803a002a615c14e8063074dc02a54cc1341f65068076e819fa067f819fc00a54360402950c41068069078c80326080100c9524041dfe06c981a96aa572e8e8173706e0e98528041cc18740d3a41b20070932b6dd281339 0x107b8b257592c10ec4001a11731a217817e17a17d1a61a017f1a8416a403729cc106fa43b6a4a010eda95805d06fdc032a11810ed00c9644041fa100dc865041da007fecf068f00321d101065841da300b6535041ffb301dac07ad13943b01fa600cba6704197b00cb7600468d56eb00c9844041ab106acd1899d55881ee7064b64a90c6811290b46625a507ad81eb495cb64a042f832548201005b05d85dc1daf07c841df1072dc1ca306eac18a306bac19750dc9828043726120107fc03726160106aa80329918100ca64105faa90f2c6c1178075fe9972d2c106af81a2c07ab81d72060e419f262207a9818ee079c16ac1ef200dc6320553718e8174dc63a04d84018c40c107dea9872c2c1063b4ae52b03c827e053a53453c005a458c5aad9508641060fe9f2d968142f004fc59c1f2907cad5a83b7216010edc838043b720a0100dca85072b6e128100cb85204032a148100ca83204032a088108282f079d01ee2067e82b81fed001d7613d13813512f13f13107900cb822054fdbb41f700770720f70f9074b81ff507fcc1d38074d81ff907fdc1a70074a83ec18f2068f928c1eb20fe544801d3c597073b04852dc1ba2071c98074b1407ab0268771d004ec032e9c0106a06b98ba72a041ebb4a30f2dff5ac17ac004c04d84dc182d7b43fe070004b848c4e04d92c54e42d403f65941))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x107d0640778c283e072069fc1ef90f200ca9440402a508c10a2b02ea4ca01070d1f062066881de40a0f41b90069881dee062a42a81ee4060d5cd818a407fd01c303c2bc3c81c2653b72f38283917d00a9431041af506bdc1f2f07cdc711aa54a10c6815a043c070d90c57a41efc3f300954310401a91bc1b41b61b51be1b80660765bf070c1b127701fbc741dbc0a0dc1ac1a7878197e07bc85ac3d9a9179c1efa07bd81c34c85d64b044811883214820106bd001b5077c46986c46e46b46ec1aef0635bc124641fb9073681db90a0d01a01a7507bbc3a019c1de7062881ebd061f41c290a80eb06ffd4d1cbc1fed541c2d61b065ec196f00edb6504b53b0e98208057883b2a0a0116982a430a054d76dd0c2410069c6ac1daf076b46178177006b46b86c41dea1aa17f07cf06986c83f5207ec9c06c4c1db20a0b41841a6e06007780187b07ad8187607089ca01fe6a65c64b041a335b407b06098d06fd41c2543721086410a1fd0f0480287707b993dc3f8900a9823041ae516a0ac16c5ea076ac19038c1961ca7ed6b07729842410e20ec9858043b2a1601985a61b041ef80cb8518041b401a41a81751a31a017f1a21a11aa497945183cc807ea01889076a02823581db65c1a6407af93bc3d96ac1bfc1ca065a9a895bc1ef4064e81da4074885941e7e06b80f068b04dc3899c1bdd6cc1ee4 (cond (Nat.blt j 28) 0x47f08bc8a48908981e2900d96320403b659414f1067bc1d18d81ca3068841e37063cc1aad078bc03b69941067815d81e2407783b2bf5ac1062f418f900fec960418aa066f003f2e5016b70c87538040321d501068b41bf30c85328047b2616d8ec14aa1754c02221fa1fd1f407e881fa8063a81aa40a284287207ce003b2a5010eca648043b29d2010fe56c076d53b54e01ca1065cc5c81fbd5715a83418b094ba62a041e74075a01a6006eca52e94e8100207bc001e81f31f71fb16607b07fec2957f82d41c6f07c00ca844041e41dfa0a1d42a02a41e28076c01ab606bf01f303c1fa007df01f7a0a39dab2132a0a8106cd403210941c84d62b072134cac10a2fc02a10d41481ec1da10778c1def071dc1c75066ac6dc196f07ecd5841af2be6128100cb9420403b2e40116b854a62b07aff2a28194b873a043ae15201070f8032e10810b1007a079c6e47901f761ec0760a65ef13706c07fb01b41dec0a19c1ec1aa8cad874a0403721dc1078077e01f20531070f81a5b0a2e51d86062cc807bb82e05c418ae0bedc74319071d358ec116c070e03a5d0a016220a2801de3077841f01db5065f4193d6c6a44fc3fa616010f2751701f34782a801bd1e106f5e8070e41901fc1eed52fc84d63b04197a0748801e21b01ba1bb077ec6dc78c6fc7941b57984cc28aa79f0709c1844b818c1fe3 0x4193106bac1a676a60be068a418e1079b41fa71018ba2ed5a75aa53b0bd063e9bc0026823a0a39c1b2407df8193006ba84dc3ae616016626a4062fc8b01a2707e941e6b062e1d32d8e815a42ea5385a7063dc2e9bb40069b5fa598003b2e941008c88fc98c9948ec032a1d415c1e3e6019f85285ac068e01a26066c01e6e0ab06d919b4d735141883b2a12010eca738056b418e9dba7319041ce1066cc1ffd076a5bbc1a67008c08b49808e88e48f88d48dc1e3a4d45240688829d9a41cb6068d01e6a064981ae0542f01b600a2f41e381ab067d16a01f661c1a3e316acf067c10062cc8063c8192e062d018b60638019f26280cb985804ee032550a01073881a64064b83b6e560107e9656ea128177f0638f6e984241008e089c8e88d08bc8c41e3434e4fe067f028598c1cb0068b81e6406ce8f067b96916881e324018ec211062e81cb849ba01923069809064a088002150881067ad2f96ccec92f018e007e842addf00225078c8b313f019f400edc650419f9078e41a2b079841e2f067ad68419ab5a007cb419a307cf41fbb50600c98400613298e81c9e984a04a00fec940402222301ff23222c227229078b05193d819f407963b072a01a26078f018f806ac81e34078a85f47067984068c15f7b3f6a6810638c18ff062c419e36bf28b068dc1bfd30032e98c1077a0c4b51a07801ff22d)) (cond (Nat.blt j 30) 0x1a975439065ee9968106582d94c824173597db65a043d9ae100755ee064d1fc002a56760c97548041c019a1009f0a84a941ee22aa2ac27e068065cc1fac4b70a2e8292906d981fe05f10a58c1e7879712807fc01ea4607dc197206cb01ea606253b1ff5ac10a106aa65f2996816e50fd069a019200f1079c81fe66b3065e953298e810ec95480657298e81285620073ac21b76a0009f41cf0b9ca65a042e5d4e01631071c0027a28999f904065ddd72d928163b00ec75404027e27d063cd59418fbba7d65b04027c26e0a3ec1b3807ec9d3298e812ff0658c1afd5bcda74219059c818eb5b82dd7298e8107394192a72006106a85ff59d3b2ff6ac1009dc28f606ccc196007dec193b0739c1fad064ad8b81a7598ca74a045941e7c069f959018fd067a8027026d26c27526e2740a3d01b314c193e07de41939073941fab5bc0a4b81e632403b68d410f224a07ee81e6e00da632047808dc1cc1d01d403b29d011712892370ecb8580440a0bc1cf9072f47b418e50659c18ee0b975480725f596c1009809a49989c09b89b41e68232064dc1fb40a49c1e3c00da6300403728dc100edc35041ac28ea06c088c17981b2707e856c8307dbc192f072ec193306bb41e67068841e87101db55ac0a50678429818e307ea418bc0638018e8063cc1aad063d8026526a23c0a3a41b2607e816c43b25d201 (cond (Nat.blt j 31) 0x41aed2a506bcc1f27143b21ca010719372550e4100ec95405aedcf8a18f981ae81402ed87cb65a04032e1c011e1ee596810ecb978041ae300be8b9c1f2a06c881f260a190283a073d81e2807ec8a06ad81aec06bf870e873280428bd07ecc32e1d601071c0193932d06b832fb69a816f200bc4b94b8cbd81f3107c881aec0eb07bc07881c602429f30a1802836073c81e240097545041fad066981801ab1643a1d0a0175c963a061f259281078a83b21d60107ffd48d0903fb1d601c7eda6a0400a1e0bb8ba4afcaf0af4b9438c1eea0e407be81ae45e900a9855040298c4c107b986e01c36066a1d32a5508641a95431904193f3432150a010a7c803219501073901fa0c8eda6a04b46787c965a0553258e813fe063ada81c802dfb3f65681fda31090655368ec100ac0b84af0b80abd20b607af42dc1eed06add6f0197d00edc90041c2a14029951415e507542080428c1cb85b307ddb27b69a8100aac28662bc2b72bb07ba1bc42c41eb80b20709b2769968106cf43b69960197da65a041f8021d518107dc13b0029840c1a974219058e821d0820100a8cad0aacabca98ad81c82a41eb00aa0a5b41ea207ab82933065f01a0188197d06dc01b3606906122107fe81fb607fa81a84c84d97ec1a684e80602c1a660a60c974280419670fec85804193485c974a05fb01fef0668c663a 0x106fd02e42e9f981a610a0aae3b65e8100d973406552842c1075ae612842c10eb8408041f6526e066bc021d4d0106cd032e55201b9da65a04193f1b307ab1d76d8e8107384033707e845b8ce8d9cda1043b4428ee0a98c49828ea23900d8632041f6300ed8650428ea07a8938c2a33068bc1f7606d881f3a06407dc84ec1f60232072c01fbe101ffe07589952842c1075320805ee01e7600d8cd901b3906bfc3a1d5201079d019fd0c753280419f900c7654041b2c07206246500c8742055c43fb1d20100cb0cd029a406ccc1af90a17363c19320e85328041b2c85c963a0490ec85480419bc56c067b8007cd41e79125072b47ac032733133832532f0f6a984219044b01f3122307ccc4b41ca10a407d9c1f6306cfc1b2d63230a00edc9704184297d0ed9758042ac1b2f068ac4067c4287f074c41fed07972e85c964a0419291ef06c901b260cb97580418c19b55650679c007cf8215082010e85428042a3900e8754041d2b06bac1fe70040ec975804007ce81b2c07ce01f3c06cb81afa074e9da402fa32632b07ce41b2b144801f2712107cdc1b2162607cec29e6071d438c3b25ce0107507c891067981ec01d50981081fe1074942a320a1c41d41e6100ca0be4c9cbd803b261010ec9658041b2e6b306d06b89d8d8b03a1d4a014b276e9a810678419fc6fd07be019bd063e5952e8ec1))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x10794a433b1fa7bc07ed42a2e3f72995241070c81f6622cda7fd6b047060fdea85cc18611fd2829310a3b44bdfb401b43a63a73a23b03ae07ea0e00ca763041fa922037112575eca4a0403b1d58107347e3351f47b60eca428041fae241b3c00ca74504197e060f86dba4219041a7e76310ae81dee72398cba4a047d47f1f966169d2c10a390037d3791ab3a13a706d478077e41fa1147e0594da4406cdc1b3b07dfdbbdbc81a2e06e8c1eef36a72000df06a8e90de0e98406c47700ca765041f39072d428f92b307dfc7d8d9c032a5d8106cd01f7c0a4902922060d1ab5bbc1de806e81bf4d9c007ee869c292c3a137a37006947417607dec9b41f7d1776dc073ac4fc1a829270a494292307af42a6e060cd3f81a6a7b307ec41fad07606ea41b7d06ddd9f2a6150a410ed85480480c97538043d01c81d6c0620a0d83a01d7a547610a04214c82010b854080616e58e8106d881a01b6a065bc78c1ebc85db63a041cf100d9c1fb137817e37737306046b0610a3f82a731360a3e89a5207dd130a3f01eb44f50a9941a6107ea01b7407db01d81ba007e902a6916d16e183465d2e8ec106d9d6ac196c0eb1e0001faf17c07ec8dd8dc4d94035d8c8107dc403b5d9417119dd0a3eaa5d50a4163c1681691310a3d42a60068f01f7f06da59b829cd3828f707abd3c01fa306dbc1b7b072f403658c01 (cond (Nat.blt j 34) 0x143e0db965804043c0cb965804027253f011b5aa8046c0cba94804046a0ba95480404686a400287e5af00287d67a010e4ebc046400cba9404043c00da87504043200ba76504043300da95604043200ca952040438374010dc5ac043100a975704043000a875704042316b01094029d95c1010c402ea5081008cc032a1141008c4032a1001010a418ba010a019c022d00ca74004006c00da64604022900ca6400400a0e57d400a0e18b400a0dc197500283953100fe402a1cdc10018c036d8d810018403698c4100f9802e58c8100f9002e58c0100f949d803e406ae801f600a54300403ed00a86130403bd00b65150400a5d418200029740ff0029747fb002974007321304007ea001d8808100296e27900a07fecf88f8cee81a61064e429f7071ac187400a9843043f2dd2010fcb808043f2e0a0106eac1a39069cc6c7f6984241da7f65b041a60071ac02e5088143b0033ad7690020a8cc01bf3b13ad3b83b93b43ab0a14ac6585c2b8a070ec300a975305d84bc41a690a0b801bd3ab3af3b03b707ecd722a0eca958041f92a5407db150ab07ec01b2e06da0e102974078f81e2200fcb95041e3716672222a069f818674028b90a4dc02e1510106aa81a2800eace9c6e41faf07b4a64ccf47f120a822616f0c1e39061a064025d50a01389f003b01b73b33a93a53b107ead1141fad224375129 0x6e1f58ec1006e01e36006dc1e37006d81973006d418e7006d325758ec1006cae5758ec1006c01a61006be61758ec1006b418e6006b019b4006ad4d6d9758ec1006a4d981a2c006a2e5358ec1006981a3900696a1358ec10068e61358ec100684dc801a0b74d63b04017e06694017d077fc017c064b8017b954d63b040179063e80335a4db73a0404fdb5d963a0404fb06aa8052a229013e41b6c013e01ae8013dd52e58e81014981e280149661698ec1013f818ac014881beb013f01868014801e32013fe61698ac1013f5ef804fc98a742a0404fa0628404f9062e002fda43b61b0404f607a8804f0975a61b0404f3983a61b0404ec3f4013c2629cc6810139c19b6013981be3013941eba0139a5c6982c10138d1e004e116c0138128004bf427610a0404bd068a404e20619c04b4065a404bf07bf404be07bf804b307c8c04b2feba7690404b0061c404af07c8404b607cb004b507cb404b407cb804b307cbc04b607f9004b507f9c02b907fa002b807fa404b207fa804b106db404ab221012bc1feb011fb2e994641012b2a6150641012a8282a012a29950c6410129c2831012985c004a01f00128c1b2201288cec04a17a8011f02879011c828f4011c428f7011f8292c011e2a5d48241011ec293f011eaa60c4241011aa994c4241011e03f6ea601011d8187f011d5fb804740cba958040)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x41c81cea3c2c2d001bb806cad3b401d508811640760c6d860b0b4a077942b3700cb754043c419f6002c69077b42bb9077ac1de9320072ecc9c1b7606e842060ac1b6b0768c1cab060a400a0f81d7e07a983ac2ae8002bb57418c28610b1d03d01e42af90acac1cb906e0f54e81c4a41ce910e943b6e1601060077a04d8293cb8da74a041934002c710760aca03c86c44cc283e00ba8520616e5d2811b90acb81ce2002baf5c283b0b1b81cc2b250ef06eb41b204e20ee0abcc7c42c230acd47f819819c2bad1e73a0071901d83b41885b01ca03a712e0c2064c08b592330649c1e7d078842ae11400a4d88c5a5c1ca2001db9b7da65a04196e002bab4c18c1c6e07dfc8c2d3694e8106dd002317fe008c01876008bc18ba008b818e9008b41924008b01969008ac197f008a819aa008a56d41a2f008a17801a33016fc1a6e008981a72008956c41aa9016f01c6e016ec1cb3016bc1ce6016b81ce7016bcea805ae533016e01ce6016b01c37007e81df6007e41df7007e01df8007dc1df9007d93a401f5333007d0d8001f3b87d65b0405792b0016a81e2c007c01e2f007bc1e30007b908401edb85d64b0401ebb75d64b04056fb7d964a04056d06f84056c75b964a04057d078e4057c06fd0057606fc4057a0618401e1078e401e0078e801bf078ec01be065e801bd0668401bcb97d63b0401ba 0x428747ad2220b1d01df07b4079b90a88c01a81cbb0adf0ec8794df02d6f2fc0a188bf42b20070ec1fbe077b1ecc00a9b42a751e11f81b0302bf7077afae7e9ac10b1884079a090ec0075433046d0bb43ae5d601002a690779c1df10a9c43721d60158a075c83b71d6011ae0adb498b1f6d9281c7dba6a041fb30a5fc00ae9828380ade82a680a9b01e2e07980286a0abd93dc1fb285cb64a0401b60b4bccbca1a50075423042d38073a8196e0a9947b02c3b0788cd881e2d0a9a41e610afb41c2e0660f00e60cb952804c982f86a42b76142b6e0c8742804025d0cc1078a03dd3c6172e5281002b7e0a0c02a3c1e7070c81dbc0b4a4ca440e1322db9fa6b042a3f0b0d41dfd33c0789c8bc6882b6108d8c7060f400b49cc9c325cca010be070c8bfc2a3b077a41c353386ee0f20b3f01f7707de41c600ae9c21d48201b93da1b041c63529310a042afe00321d4a0100c87520509c1f731af33c4720ecc7ed94a071fb6928185b942a0650b686c10aafc01a10af98287207406e482a320a8b81dfc077b8c1a2185c42a03b6dd601082c370a6077c42b3b06cf83f4032d0b87428046981a41b3b0ecb758042841b76076a8017d0ad84025d51010f90b18c5c0307707617f073d019fe072f43b81941bf2fb656816e500021d5101071c81cec0accc5f02c2f0f54436dd0a01001bb906cb0217a12f) (cond (Nat.blt j 38) 0x509509c1d6400cba650418e61f10fd10506fd419f3001d2622f56a22e0acac28bf0a3c5ea0371d5201142ab2066881d611ef101db6ba7f65b07ee98424106fc419ef0041419ee5630028ba7a30ac9803ee9941078b41db1065d03729d2010dca648041978067a81d3a53f1e8002ca607a982ba82a80b2d82baa2a90b2e02bee0aef0fd81e6806b942b220a3a028780dc7428051882aa9078a41e257f553b0020b4946984a82bbc008842d7a2380b580af02ab50aab4ab4de81ead07506a811a41842be51f570321d520106e0fb1f32231fc0afb01d0c42013bb2e022c272510737071e02c3533b23e9ac13a107f905c0334183b0abf03a41e260a1c80372558153406b841a7006afc1eb70aa8c02b417600b610304036e8cc1fba320907fb2c4241c8dba6a043981feb060d003b65501076801a6954dca3a0402670b0981c7e060c723ae9a81c8db65a07fae8c64116b002a78132077e81ab200cb654041c68068b81a71061b54da3b041a2cc8edb5a041c77010d0780ea01a6b2230b1b828a4ecbfa6b041df500db961043b725e01071cc1c62077d723b656810f93ab071b50c41fae1210af89ca54c681002baa0b4fccfda0a9e81e720a9c81e6e0f2160143861f2e568136c1e81e1954ba3b042c660095422041fa9077b41ca50aef41c3c0f4128071a01c7b002a6e0a9c81e380a9d81e6a 0x42c37065e82c3d2ef201d7a068e01d354a206cd07101da80a2ac1841c3a158a4590292d06bc81cec4fbfecba69041d7db9d754a042bf106ab02bb507ca5d7800668c6c436e9d201625b9da74a0429280739c032e230241da207684000cba6104580bf859958c19290a8e4cb08b82a3527d00cba76046075fffb2d8641069bee9d4c6411ea1a8079811881aa31400e6066070987a85c990abbc2c2b065b82bed2ec0b3ec2c312fa16207ba4b06ca01a6d14ca08a832d842010853108041d7a0a8bc79ca1a5066ec1d7927643f0689c1a24c9edb7a041a25069fc01e60afa4ba02cf71c1a692f613e074f0994b07b943881881c2216e546101c6b43908836a001eb432900da613051b82ba5069f01e77012b018fe26ffdb61090401e10af90b8c2cf200cb767041a630bc701bfc1683c2ae52f0138068883075c9d6e98e81065bcf0708c00ba2b7075881cfd1662ee136074d0015084c106d8419ff23c0ecb658041ebb23a601bf80a1c47070804a8c4e142f0aee4325d4a01c9da74a07275d52812fe07bb918c1a71079b327b5d2810ade5d0b586c1002c9206fc86d84f852e612e074b08d02bfd26a0b384943a122264063e828f907b9c2b370a7f54cad82c1742b61b0418fec9db74a042bb000b884a81d282302310aeccacc2ce10aed4ad02ce30afe42d320b2c41eb130306bc01e734291b1)))) (cond (Nat.blt j 45) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x116d0708c1da06711a9079d81c251f7070881c671b8003bc1e73069f01b675680b1ae616d92c1008a82c2d32c0b4ec2c7133a1a21260a6071982d210a5ec2c3f0b1ac6c81da0066b81e42b2f351e4526930b805f071f6067e4909c101db37af1f30699c1b685fa079fc1db617800ce46841d7f2bd0b4d01f32241cae5f906c941daa12f0718c1b670a5b04fb2ff69e8106e941901cfe0aaec5ac01230a30b0f089c2c2a3290b4e0cdc5fc1d7d0718c6bc1d82b2c291d825d0820126520af05e03142ab7067d42c67066a82c6d0b3f42977065898076bc25f6079ec1db2174001dae1210a10b0e8329d0a011f04732a206d8819f10a4ec2172076c01b20073e9016706af01a6e01706dd81c3d107b41a61741abb0042a007c8418d2f81b60070f1e9c19ef74ba63a047ac1c53a82938076a9b06dd01ab9dbaf65b041a3e0029340a5812ec1e801a61fe0affcbfc2d2d0b084c802d2f0b194cb85d82d7e08293306f003e41e4025d50013b332c174075c86902c3d1fc0b18c1c380b3cc296d2f51c1f250dba638041ca046e95ba63a057a81af647106ce01ee9082a63584d88e80075070d4ca51b11c01f2206bd42cf00a5a97a41c7e171075bc9dc1d7d068ec2e984201074de52e98e810afd1e7ccf01f2c4a106abc1eaa0600aee01840345f8ab05a03c81c81c321f60650abecc985b81d6c274 (cond (Nat.blt j 41) 0x106d075801b695320729c8e4ce07cc1f3a06fa910aad801680e826c0e64bb0630b7b02ca106cfc20aa0669c2ab70aad4ea82ab306ea0be8a808b42cab3e7070d87c985e223806ad8026b1670e72e70b8ed21c9e860b49829a20840c1a6b002dea36433f067a483341f03804b80b1fa165d0a81294b56f829ef0a252f23295b742a0402e20b8d8d0c98328049d05843842c7a2650b1a0d9c2d760bf0ada819c1ba32fb4b40b8ec2db85e80b794bd490098541047a86fc32614a015b900c98520429ad4b212569cca81387b41a2e0a5e323b6de8107422a071e800b2e17a568d4a0c4281277004e42e450a6986066842e33509c88f42c3e33e0b5b02c6033f0b5b82ca436d1b52f10b5a0ae42c7c00985440402150981078b82cb6521078c05ec5e801360b60b1bc8e82c3d33c0b5ac2d02b3f70bc02d370acec89c365d0a010a688025d0881065f15ccf26d234071d02d2f0a6a4bb02d6333232d0a6ec932000cb95204707ab0ec81a261f850369d0a0100a7422048ee569d0a812e21e0277063fc2ca50b2b429770aed42a7b16d22623e67206dc15e07a019f7066cc19ff067e14a9cc68106bd83b694a01066988802c710029b40edc958058802e260b0c4cc42d3f0b0cccc82d610b1dc2ceb2770a5a42bb50a59c1d2306bbdd0e986c106dac1bff107e2571d0a8198c742a042ca60b1f81bfe 0x42c270a7b5cc72c2c106aa0058285e5c1aec3a514698e8c1e2e077a4f8cafc2eaa2aa0b2aceac2db90b2b4eb02dbb0b3c42e2a33e0b6d42baf4cf10356f3752302ad442ce90b49429ed079f4ce01da0570079fc988036e50c10b91e92ec1e7001fdc541aea3402dd51414c2e272a70b2a8ea42db82bc3a200c7545042bab3c1be41a21220b7e58a42ced33a0b6c42a2d6b92ed3363429e907088cd0ba4bc499c8ccbb01b69071c081430ec8538053d569155fb00994cd02ea406385cba4a047842ce2239079d95a4007cdf23b692810b18a90b586c100af60a9842812a70c9820804000ba740043a08f02ae232903236dd2810c00a6b478029b962606ee07f81bb90b2dc1bb7002d6006ed58cc1a2a85cb74a054f02cb5079a4024206adc5c43c41cb10b5b029e63290b6801f746650b5d1aa0af0fc08d8c8c29b80aaf02d3e0e2729001ac8007542704aa05bc3bd2802de62730b1d97d82cba26f154e029fa07df019ae0aaf8207dc8fb82d722340aae8c8400aaf4c8819ad069c97a188111ba62e07cd41f650b00aae42abb3b02b02ad32006dcd7f01aae4bb3f6e6815344e1072d723b69e814f8002def0eb072ac2d660a780ce87d42cae46007988aad39420ad0e30b5b81f3007db81bad0afa81e766260e8001f77073cd8f81b6a0a5f41bac0aa002ded1690e90b288c842d7808cc41f76)) (cond (Nat.blt j 43) 0x53842bf40b5c02ebd0b5c82ee70bbe02dea3f228fe819374c3f6d8e010edb638042d7a23237b1a70d541080436e6160133d0c1a2f3392fd1a70dc9758041f7522e07c8c192f46917246f5e40033ec10b0b5a02eb32e50afb860d87548041aae0b7c41f6f002de2242d680bad4fa8257f3f233023b18d980202d650bac0b882bf307fac2d673353ef0af94293b3ed00db9350419e4076dc1efe0ac90193f07ef800b6fc60b58c2eae2e00afb42bf10b5942eb23ef064b15f11e433632380cba658044f429ee07ec81928002dbd102d610bab0af82be707dbc2d63331079c11fd38b1f6d9681062bc3b71d20107bbc03371b71370b8b81cf7182bec0afa02be44b107f901fac07da81db107be01f62378068a019390b6e82dea07ee01f660abf829340a4c8fa819b687db65a042cbd63d1a054db63a042078bd4c0ce54b002ed75db64a041ba706ea401b21320b8a4ebcad82cb96390ad4e306a063078e81af83b100a7545050061301f7818200237f002e332390b3c8a90fb0ad82d2e2e80b2d0ed02de20b2d8ed42de40b3e81ea60d95428055e01ea700d97540429fa067d47c450cbd0063e06f1f866c002e2f07a895369ce8157406df81be506e801bec07cc570aec4007dc8b882cb03af0b6f82e2d36c0ed9818041b6d06aa0af8ad08c82ceb2e0079fc9e81be852206a941f6d06df01bea (cond (Nat.blt j 44) 0x131254eb4283c3ae2a3361627342b720a6b82e6d065901974c8db53a049cc19b60a0cc2a61c8dba7a04f941a640a6e02caa3e06b000c9836042d250c9320806529d4e81a75b60b045e0ca1d42812700e006bae636d4e8100236b0023b700a0a8d49a01fff6ad0090b7f81fe207ff9ab01eeb267065a001433b400dca63041ff05ec065980182c2b0b0a41ffd07fbc1ee8065940102d320040b48c00c2e680020b9a40742d7a0bb94200bd82c270b08c2bff07ffcc07df41dec08de49b92b8601b0b5e02ee32f50aff8b07df02d7c0bbc4207df891a920bbc0682d770bb88bd02c2507ff42bfd281f7b077a81b6b2ac10d841eb02652bb0b5e4d9c2ee608bb49ac18f3074a01d690190b5d82ee12f30b0901ffc0aff0907de81de906da8aac33604b40b0802d783660b5e82eef0b7d81fbc1e207ef92a86b01d272e24b6063e41fe8c7ed95a0419fd4b60032793bd5c2d740bafcbc42c2207fe82bfa1c1f780779c2dee07dd82bfe07b841c664b116f07f981fae07f901d29064e8ba41fba4a8060a129029fab92da1b042ca90150b5c82ebd2ef0aff02c2007fe02bf8141f76077941fe02b60b5d0d882ee10b5d82eeb33b068dcd84c952f81fb82e92e70edb548041d260b6c41fe307f853e018f4092ec1d6307dec1ea30688400afd82bfa23307dd832d4ca012e00110b5b82eb92eb0aff01ff4 0x107ba655298ac10b7ac006d423073d0286c0b1d0eb82bfe06bac1be067406ba42dea0b6b81eed3a162c00406806b06c42106ca428270b19d0881cf30a1ac2c734722ba07bd0d84cf82ae942406dec1c3b07eb41ab106cc41bad07ecc1fb70087422042bfc06ebc1bab5b81a707acc1b7b0b6b02da00b7a00261514107ba83bd8a419bc37e001801a4194f88dd4add8ed00623ed34ac8606eb41f2b102ae60a1a050768ccac30cba5380429f30ae9c1b7a0ef0ee07cbc006706338facb2b008307684ca42ae4101f2906eacf80ad4dcd8e4efc1b3f13e0a1c03b43b81f2e00189d0663bf2b43726387cd06a901f2c0aab4ef81ced72d0aaa41d74196f0aa42ba50a1bc29f13690738c2a29078e800652a909b882d38302ae20a1901cf10ae9998029f000189b0600612cfa082ad3bd2b2370636741aa213f3f40b2b41f2a0aaac2f3a0aaf5ca8032e61c10b7d82862073bc1fae2a70b2f82ba40a7b9d2e94e8107b9d8f41d6a078d43b2e12010bc842d7c07afc2db8377073c42cf8751a60b069d7586c1b75d61b049d81bb701a10f84df8da42e9d4e0184a753a04de01bae01661a5d044eccaa0d998b12069e04d4fa82ca30d87538042a7e3b12780a18019bb0b9c428380a9982b760a6c81968069ec1a7c065e07142ab206e8a532d4e810bbe02daf073a099e9d6d86c13700da7538040))) (cond (Nat.blt j 48) (cond (Nat.blt j 46) 0x41b2a06136e07798cbcd8c3b695201461074c828aa0b2c81bb284a732a041beb5663b696810ac881ef217006c96572e92810b6ec00a77c28c1f81f50f41d2e0a2982cae4ad2f507cbdc2be369077850f01b640a1890c42ea842b98dba5a042abf0b0ac2be30b99429ab0b7cc1b2d302aff06fbc20b88c2dfd0bd981b3206cccca029fd06eb400a107b07c0a50a207a43a4292c2afe16c43b074b028a406d8828600af881ab642f0ba982abe0b9902cfc68d9c1dbf0b2802cac0bbed1e83b7192010b1ecdd90c8ebc1efe2b307bb40261098195ca83a06572dce810b7a030b6d00255090106bf41afc0b7bc1af506bf81d6706cec1b2406ce41ea106c88007407c07595ca84a0655318ec106bb4ce210e986c106bc0bf81af206cd41b36001ed343107488287a06ce028360aee01aac0b3c90942e7c0aad02ca236d42142919be0706dc42d6e0708a50e986c1082df7636075901ef407d8c1ab406bb8906ccc007942f07480287806cd828340aff81aab0aed908c2e7a0aac82ca036b3ff31521cca812829ef2000750773c1b340a0c82c720aba90b41cfe0a1d82c7e47d2e507bfcdb0da50842e783fd4250b8f82e3c66a067a5ef01c380c98428059a92982d6906ff59acf9c326152010c872080529883f80aab42ceb0aec698ad82c106a9029ea94db73a06576dce810fd9428043b655201 (cond (Nat.blt j 47) 0x1003801e02d82d42f51d81d670a2fc2ce74e632e07da0ec91a82ee146e47506df4287b0b2ec1d4f37410dac7464009854704ec82af80b4d82bfc0b7c80214c901071d861c2e2f073b81b731ed06dc41b753b906ddcd802e350b8941da806de01ebf06cd0de400b90bd311e41c8dfc1df700dba52041d253fd37333f3a0070bc2df10b7bd500dc952042b3406606f4800b60720b10af0ba0b0073d51c01d610a2e42ce14e032807d881bcdb8937c077d11bc1b770a1d42cb54640baed1a0d950f82af30b4c42c3f0afdc182976dce810a6f81aeaa53b61b042b310a8bc2e25070841b3f181e3507c86a16d8ec10689836ea0a010cf841f3007cd81b69501d713380b7f5094c428106dbc1b6e002a82e2d0b8acb06d80cd800b30b2469074e828b20b2e8e941d2070f0b8c000ae0b206737446706dbc286d0b2b48081cfa06ea81cb20be902de70b8bc1a4e002b41a42c47066373077ad19c1d380a2c02cb80acb02b2e2cfb4614194306fd1fe818213a4071b4fada941bf507dcf23ae968113607ddc00af0670ab0a6465074d828ae0b2d92d4bf41f370642e60c52440636703ba0b898283c1c2615020168ef82aa50ac9c2d6506fdc1bb706ed800650a90ad0a40c73ee06cacd9118c1d340a2b02cb44b32fb07cd4188b902e2606fb983b8142b2607bd85d01b29182de0002a02b028cfb41bff 0x100a0b92c71210f8142c6246b36f07ea41caa0aaa93942d283f60b2d0fe42b2e0b9f82e78728070c59b8186b6a90ad901da80adf81dad94b732a04e841c793b3078a0283f23017c061a4cccfe42e710020f53a90020b62401cd84018dec0151800110c800d0d80082ea9003dc3b82bd2b51f41d7e0a3d82cfe4fd36507dfc61d3f82e94ca010da532804029d4cc1060a00369d50142c323324003c82ced0b3ac28ad23f06ebccd000f10ed0e80e7490a8f76437b4a7075e028f00b3e0f8cd075941cb40cba758040329d40106ed01d6100dba7304a9c6bd1c880bacc2b670a39403721c410e5070d86d02c7a0acc82c2a06cf4f942e200b8e81b7406de65729ca810b98c2e3b3f716707cd6176dd2810ed85280403b61501076c01cafa73b61b044c400e746b47d075b828e60b3b8ee42b6407207306d3294270b1d836ea1601070e5bb41b620b98c2e2707d985ac8c01a383fa001f43943901d2047b075b028e40b3b13acccc1f6d3b70ad892a41b6b3c2830070e01c01c45e41ec1b610087522042fb60b8942e6107d905a41a3606e3f832622e002e41ec38c2e9cd87b51e41d6a0a3882cea4e933107dacee053b60b7d9addad82ec2cbe0c1c2707e941a22c8da75a041b6807ca82c18bc1c3b0abbc7c8dd400790e1477075a028e00b3a139ccbced1ad5ad02e42cbc07da4282c072fc1b67)) (cond (Nat.blt j 50) (cond (Nat.blt j 49) 0x41cf80adc01e710b2911942dbe00cb84604488032e15810b8a81fbf074d81ceb0ba882e7406ed51d656e9d2810084313042df66fc46426d0f586c10aeec32e60e0107cc41ebe0ae80ca1c428142b971a051a0006313a0640610ad9c1efa079a02c7b4615630b5850b02db55350ab8c1e200ab8500b97328042ba00adf01f2d0f9077801fb70aed9bd9bdc1bb606eed0a184281b83d61b042dee00181f13212b13379b13607eb11842b6300ba75204ca0fd42c760b6c01f360b98428041fb70b90bbfc1f7e0b9ec2b7b07df41f273ee076dc1e2233882b741a0616e9d28107de5d06982c1071a41ba5076a41e61077dc1db53b2019683a1213012d12c47a37e07ee02d374220acf42c710b6ad3c93d01cb90aae460addd0101f7c074b41f7817200a95470402a151c11f6071981fa807eb81ba20ac071bc1f21077d02e750a1b4fa0fb81dfc078f81df93af016417503944a44b4d0b1b93c402a14dc10aacc2d333fe47637a07ed01cb50aad42e1cca010adc81eff07ec8efd3b50814d02b380a3a02da60b2f82f950a186c10054215041c392630bb075ddac41da3852a61b042b6b076bc2ba50edb928041db34f007e8429460a19828683ba07280d84ea03a0015040c1075f846fb00b853104ed41d3f3ae078ccd8212dd4a81070076fc0075f88c81ef6077a41da7004881c63061ac1d7d3f5 0x1061c46d4df41eb8b8d975a05647c0b98548046202bed00db87106d761ce81b4d873a046b81f2654b872a05b0bc8400ad0b39159c28c02a151410a08800ab0b6a11cc2ce24c2efe284a82b2a002a42a86802a02945dc2d334780bbb42da74720aeb4293d0b3841c3d0bd842be507106c373482efd0bbe42ef70e18090aca418780761290af9c1dee1d2e5db81daeb8da75a044ac1ead0afe212dcca8184ba32a041ce63fe94cb72a041ca1b72d61b042e320028c2905e82881ff00b4b51c82ee70ae9c1d69081e210afdc1fe40789818e30ed071f029274aa071f82e31005e42bf83bc061804e400a10a21750a01781300e1a82d2b4700bb942ba50b5fc1dfb0748a52e9ce811a00788c2f2a0afd02bf0077f81cbb1d2c0ee828221373b700fec9504ef12d3f69c86410af982e14ca010eda858061529cac1062ed19401290a6dad769ce8117b001e05b81d85901e41dc5bc1fe50b5d91842b7c0b2c02dea47a684941fef078e5cc01ca753c07cbe172a12815440aed44b8e301fec0758d68801cc40c10b8901cf747a842d61b042e7f35ca42be9077cc2baf1d207bb4007407512316916b0b5c92d4ee41ff34600b2b11b42b780bce10ae1c6810db9758041e7b07ba82efc0af881cad0ceb044ad00da84004007fc819bd3a70a7a129403a9cbed84a051f82e2eb4da73a04006c06d06b160) (cond (Nat.blt j 51) 0x14c1dc257f72807242d0729c2ded0b0c4287547247b42a0e00635280b5cc1c2f07807199fc42f2b0bd9d3f8286a624007a468429e8481d81b6b4285220a8b8c0d5076f87c9100cb5440556924bb0610079879c78c79519c2c2e4fe5200a7981b69426062b81ef50be802d05f438b90bca02f640074213054dc80b49429b30a6bc29a70728c2a690b0942eaf18021cc80106cdc3660ca015324b60074313042de2070dcf955841f6442b831a0405384f5b4d973a054f41f6107c8001bf0a6f81b613fe0ac5ec0a0fc54b10a9801f600b50baa01f02b68006f86f53dc2a230a6f4706d802f710b0dc28a03fd062941eec0ab07ba01f41e2c0a6a51902ea70b7842cfd0b8dc2d6943ba61a04454ba62a041da30bce41c3007a990ae9868107a841f3c078006e81b3c3f9076bc78c32d506010c01b806ce8fdc187f07b981e3f3fe681813c401b7252a41b390bda82c30073ec1e3e854a61b044fc2b3f0664ef3f90640a1853d0fd801b50a6d01e3c075f12942db80a5d001b40bc16c0a0a95ec1b363f31bd1830a7f6d7698e811be006c81b340bd942c2b073d81e390b3c4ef0fd53883b2d020100b54020401671af0b6c86e4297c071b000b80b71ae1660b6d53e02d610b3bc2bbb4a03fc4a64b00a0d928cf0b08c2bed00edb94041dbc0a8c036610a01b9d975a0428ee0a7c82e7c0b9d002e5d401 0x10030819400848001f00f31ef1a80a7bc1b72079dc18b70bd42f0b0cc1efe1c029d4dc1081ef90770a6e91d50e82df20b4b82d7a0a1dc2b784e40b77774f6073fc1eb90bdb001ee1a6156c829ed06dc10b50d01ec20e381a1f70604e1071a819c01ed1ec0ef1029ec0ba1a306dbd0b02f6a077a8fb0029d51c10749020a0d18787d401eb0b0c829ea06db42f7e0b1901d2f079c82f2c156801ca80a6e11ccfd43853fc01a21ea0a7a41b6c0bdf42c63074b82dc1e715b1))))))

theorem ok : empty (outer blk 52 700 53 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 52 700 53 CC8.ok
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
