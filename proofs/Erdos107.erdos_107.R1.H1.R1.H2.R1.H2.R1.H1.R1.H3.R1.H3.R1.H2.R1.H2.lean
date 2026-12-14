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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,false),(3567,false)],[(566,true)],[(1435,false),(292,false)],[(1435,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004dc2d90ca01004d42990ca01004cc2190ca01004c41d90ca01004bc2150ca01004b41d50ca01004ac1950ca01004b032e54201004b41d8c820100494190c8201004a003fb6d41002d803b72d41002d003b72cc1002c80372e9c1002c00372e941002b80372e8c1003f003fb6541003e803fb64c1002a00372e541002980372e4c1002900372e141002880372e0c1002800372dd41002a403661c410029c02e61c410029402a61d41001e00372d8c100900b98630401c02a619410028802e1d9410028002a1d8c1001f81e40261d941001f01dc0261d8c1001a80372d4c1002d8036e5401002d0032e5501002c8032e5481002c002ea5581002b802ea54c1002b002ea5441002a802e61401002a002e5d4010018c0261d5c1001840261d5410028802e595c10028002e59541001f802e5940101e008765504070021d94c1015009874504060021d91c1016008764504050021d90c100000027c100dcb330403c021d8dc100d008763504006900b953604006700b9534040000001f040261c9410040087625040000000f04021d88c101d00b9522040780258c80101c0076320040680194c8c10120084322040400210c80100e005432004038019084c100c006421104028015084c100500a32150400c024c854100400000af04010c84810000003bc100000df04000000cf0400002fc1 0x7b64c8641009b3ee4c8641009ab6e4c8641009a08a661cc86410099bb54c864100993e54c86410098b654c864100982614c8641007d0993fb72c2410098bfb6e824100983fb6e4241008fbfb6a4241007b372ea4241007e87d6a61d8241008e3fb654241008dbfb6cc241008d3fb68c241008cbfb64c2410078372e4c241008bbfb58c241007b079e61d8c241007a879661d88241008a3fb4c82410089bfb6c424100893fb684241006cb72e8424100883fb644241006bb72e44241007f3fb4c4241006d661cc4241006ce61c84241004e661884241007c769084241007bee9084241007b765084241007aea5084241007a6610842410079ed908424100796990842410078e55084241006fbf4c84241006f3e8c84241006eb68c84241006e2e8c84241006dbe4c84241006d364c84241006d83b6e5601006d03b2e5601006c836e55201006c032e55201006b836e54e01006b032e54e01006a832e54a01006a02e550a01006a436d8ca010069c32d8ca01006943698ca010068c3298ca01006842e98ca01005fc2e58ca01005f42e18ca01005ec2a18ca01005e431d8ca01005dc2dd8ca01005d429d8ca01005c02e54ca01005ac32d0ca01005a42e90ca010059c2a50ca01005943210ca010058c2e10ca01005842a10ca01004fc31d0ca01004f42dd0ca01004ec29d0ca01004e421d0ca01) (cond (Nat.blt j 3) 0x40366361a9876390403a4feda5390403a2fed95390403a0fed853904032edcb853904033c337987653904037afedb439040378feda439040326dcba439040374fed9439040322dcb9439040370fed84390402fedcb8439040327a98743904036afed64390402f8dcb64390402a9a9864390403242ff98764390402f2dcb54390402fb98754390402fe2f9a9876290402fc2f798765290402ea33afedcb19040338fedba19040336fedb919040334feda9190402e2dcba919040330fedb6190402bedcba6190402ec2e7a98761904032afeda519040328fed95190402e62e19876519040324fedb319040322feda3190402b0dcba3190402fefed93190402acdcb93190402b5a9873190402f8fed6319040239a9863190402b42af98763190402ad98753190402ab987431904023198643190402ac2a798762190402e7fd942190402e5fb942190402e3db842190402e1a9842190402bfa9742190402bd27b98742190402bbdb642190402b9fa642190402b7da642190402b5ba642190402b3a9642190402b11f798642190402af27287642190402addb542190402abba542190402a9f9542190402a7d9542190402a5a9542190402a398542190402a1a65421904027c2a2fed321904027afda3219040278eda3219040276fba3219040274dba3219040272fe93219040270fd9321904026e 0x1012b94ca4c6c1012bd0a1cc681012b50a14c681012ad509d86c1012a509d8c6810129d5098c6c1012950994c6810128d086e82c101285086e42c1011fd086cc2c1011f5086a42c1011ed0868c2c100efe18a4c2c1011dd0864c2c1010e10ce1da442c100ee618a442c1010be1e4c4281011bd085d82c1011b50858c2c1011ad0854c2c100ff11b3fb72ea4100fe91abfb72e641011a3fb72a6410119bfb6ea64100fd1193fb72e2410118bfb72a24100fc1183fb72da41010fbfb6e9a41010f3fb71da41010ebfb69da4100df50e3fb65da4100decf9b72e5da4100fd0f9372e1da4100fc8fb77261da4100fc0faf6e61da4100fb8fa72e61da4100fb0f9fea61da4100fa8f976a61da4100fa0f8f2a61da4100f98f86ea61da4101093fb6e96410108bfb69964100ec372e9964100ffbfb65964100eb372e1964100eab72dd964100ee3721d964100ed8ec7e61d964100ed0ebf661d964100ec8eb7261d964100ec0eaee61d964100fbbfb6a524100df372ea524100deb72e1d24100ea0e8ea61d924100f9bfb69524100dfea61d524100c96a619524100e80dee61d9524100db8efbfb72ce4100ef3fb6e8e4100eebfb6e4e4100ee3fb6a4e4100d9b72ea4e4100ed3fb6d8e4100ecbfb698e4100d8372e98e4100ebbfb658e4100cf372e58e4100da8d97e61d8e4100da0d8f661d8e41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1016a21daa56c10168661e996c1016915fe1da616c1015cb2e3692c1015c32d7692c1015bb2eb652c1015b32e3652c1015ab2df652c1015a32db652c10159b2f699281015932f6192810158b2f655281015832f615281016b2a2e55281016aa9ee55281016a29ae552810158e61ea52c10158661e992c1015914fe1da612c1015894f61da552c1014c32db68ec1014bb2d368ec1014b32e364ec1014ab2d764ec1014a32d364ec1015d29ae54e81015ca1ae54e81014b661e98ec1014c14ae1da54ec1014a61d254ec1012be19254ec1013eb2d74cac1015a53e32f58ca81015869ad0ca81013fe61e8cac10158e6298ca81015865e98ca81014fe5698ca81013f13de1da54ac1013e93d61da50ac1013e13ce1da4cac1014dd3c61e58ca81014d61658ca81014cdd658ca81014ad3ae1e50ca81013b9da150a81013b1da14ca81014953a9da10ca810149610b646c1014820cb646c1013f94cb646c1013fe90b4c6c1013f590ae86c1013ee10ae46c1013e550ae46c1013d14cae46c1013d9cae54681013cd0ad94681013c50ae4c681013bd0adcc681013b590aa46c1013ad50aa46c1013994caa46c10139dd0a986c1013950aa546810138d0aa4c681013850a94c681012fe10a546c1012f590a546c1011f91e61da4c6c1011de1ca4c6c100ff618a4c6c1012d610a4c6c1012cd50a4c6c1 0x772fea6c101bf3b7eea68101aab2f72a68101be3b73e62c101bdbb6fe62c101a9372fe62c101bcbb6be62c101a832eb662c101bbbb7ee9e8101bb3b7ee5e8101babb7ee1e81019e32f6e1e81019db2f6a1e8101b93b6fe9ac101b8bb67e9ac10189725fb5ac1019fb21fb5ac1019f19de61fb5ac1019ea1fb6da81019e21fb2da81019da1fb69a81019d21fb29a81019ca1fb65a81019c21fb25a81017cf25f6dac1019b199e61f6dac1018eb2e769ac1018e32e369ac1018db2df69ac1017a725f69ac10179ee5f69ac10198321f69ac1018fae1f69ac1018f18de61f69ac1018ab2df65ac1018e2e1f65ac1018da1f729a81018932f6a1a81018c98b661f2dac1018c21f2e9a81018ba1f2e5a81018b189e61ee9ac1018a989661e9dac1019a3b6fe56c10199bb6be56c101993b63e56c10198bb5be56c1018f9983b7ee5681018f3b3ee5681018eb63ae5681018e323ae5681017a32e3696c10179b2db696c1017932eb656c10178b2e3656c1017832df656c1016fb2db656c1015c65db656c1017aa1db656c10189b236e568101892a36e56810188b1f6e5681018821f6e5681017fa9b6e5681017f1db6e5681017eaa32e5681017e29f2e5681017da1f2e5681017d29b2e5681017c9db2e5681017c2a5ae56c1017baa1ae56c1017b29dae56c1017a94c65dae56c1017a16aa1dae56c1) (cond (Nat.blt j 7) 0x127000da637041d81b549f6990c241da643190401d908010b86428041d51c41d0c420106e341d50c2013f70b87528043ee1d601527631a06e3fb1a81142d484201b5c642a049af193b4ec15ac0085d0c2815f20b87218049b404647801d50cc1da6543904021d51011e7001d01d5cc10c0ec81959f18d832a1ca010e50ca8748048e93a8e06946622866e00b654406db2a168117ada85439053f76550c241d954319042e150a0127606431080509402dd89010b7621804c728531a048590c2810b7210804062722d4a90076423053a0bd002dd91010ca8648042dd08201a86d95b05098c4281d95310904043773a0b87328048891e8fb91a0000017c100a6545047b2d72992811ab242e1d52012e42e2da63109042d508201427310a0403a46363e6eca63190772990e412be1e40b874280400c681ae0066738f000007f05ba8dc8db0deb72a19641075caed98a057e02ea192013ef4af1ab0b7642805898ff800fecba8059803fb2e20132b0feca58043fb29a010feca78043fb2a20100ca9810400000fc1000004f05af0d93729d964162733b067dca54390402ea198100ba876042e9952010ba7648042e9d8a01ca6d95b046b889929b72a10e410ba54280488002a1514100ba85404072aedcfbab040728edbfe9b040726edcfb9b040724edafb9b040722edcfa9b040720edbfa9b0406ae (cond (Nat.blt j 8) 0x51e1cb002e950015210edb54805a2b647c7306fc0a6109915c13d8eda12a54e810ba84280405b53a70c021d904106c0a006a5419c06f773d00764260433260a20da86480406ea3a24ee23e44e3a400a8537042e14ca01853a91b0614ea42c1065310804f8cff60c6a42c10640ae076210806db695281864a93b043b6d8a010da8628058ae0c6813aa2e856602db694e817c3b6d9201012f07e8c5f601f9432e15201392e94d07e16c8af1ca0716e1b656c1229482e94c601068f9531090405324b8378211b8da64a0400c8914c12d90ea546812e907c002e94ca0174ba53a057a81e592a54e8143ba51a049f1b88000dba5106e1b696c11f9b7da54a06e36952810cb8648043b6dda010cb8428055d9dae952813710da64280432d90a016f10764208054a192ea0e8164ba53a0590ea42c100432000610a442c1b85d93b060caa42c15ff36f0cb832806e0f646c1531a90b050a0c4281003b6e1e010cb872806e36596812e146900290f886f829c1cc8c15c80009543504aa09c9af80cbeda6a047904811c05fa1aa54e81010b12c02e5b8006bd0632250b707d72b060a965439045921ee596810018c032a1d010ca842805dc14a8032e9c413310ba7428053aa9d364ec1003fb2ca010fecb58043fb2da010fecb780429028c9e8eb9b882881f174a443c3fa7a76b666c6ac06f13c47c 0x56e5dad50a8100b54220429d886010ecb428050f4dfd7e40061901c0187a1af07932652200ed98404cc54d55e41877062843b6192010a86418041843a018e40065422051a9ff9b6266204fa1b368c929ee1928177d0ea76480429d882016e35fb006320004da7ed95a043b6552012e2c86d95b0429d4ca0163e0ec864806614c8241d86f95b07b23e56c1ecfd87a05db214e810ec7648040060c1c56643a193bbf654c64116cecfd98a045a83b21d2010a74208057f80060ad74fd7ad1764e906185cb4db43a5da4bbc700edb95055303aea1e01dba8659047a9d803b2e9e01365cbed98a042b407fb72946d0609513677614bd7632e900cba70043b729e010609d3d5e94385df428ca16e4bf2418394b72180cba64804b90cf9ce82a190a0173133f1a40db8648056a86f0fa8fc83b6e9e010cba42806eb65928101fc9ff080097653052bdffd3b5df42e5dd41eccf5ce4029d94c11652e24b8060c1eb86f09e12b12a02ea1d2011695a30ba6428042c818300ba3ea3e872eb8d964a042812b407f6000006f0539dddc2cc580af52cc182b7f9baed98a049164cbaed9b042d43b2e1e017284a800ae42adbac4f8036ea4417f213b4ac52606099dc19915b93a92d06c0ed1cd8036ea0411bb0da87480436a1520152b0cba8780432dd52010608d6f402a194412be00b76510432dd0a01)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x13b1060ad0bc9b16acabd88d9e419210648c1823064c1cc49803f0e3403b2e901062a83b29da0124dcc2cdb0c864280402e19081065a93cc3b2d92016ae6a836c1200b653280528c32dd4e0172e0a2062a0f931db656c10b10ec7628042c80062cc18a900ba976043b83c418a057c2615a02a40ecba68043b2e96012337bc3a47fe422063d068c18ac00ba981048e818615f55ef00d953505ca01ec194c82016bb398acfb418356e51ea1ebfd95439041807b32ff662810ae1f80ec872804406c00a7624041d061ed1029c842011eb5ec38067d43143b79ebf72150e417c29884201a7ec85a05fa6b542a04187abf2d6816220018a56af0a76428057f81828062c02f018e4173a6b754a055acddc2f89b5eac183d5a1060946e402995101060d818e86a0009864504182f37b33132d32f0ecb628069ae152810ecb7680432dcca0100b862205ad26150c641008543304a5eaca7d95b043b729a01647a6ed95a041a5155cacff43a988201269b150a8128c43abf65681c54d93b05aec0061f82a818b21610a75428041d5082015383640ab23a77856e7fe34fd9576b842a072e4c8241ed93209057a44ae952e4ec13ae00ecb5404f7290ea542805dae0ca810ec5428043fa9da01eafdc5a04ffb15360ec1003a9d8a012a9fb2d28162b431a05194e9d88407be0ea74280402dd0c41429fb2d681 0x41d002150d417a3066ac8e831d50a012e11ab1370098545058c58cdc8419355e36b91700663311a717300ba84305ac8bac5d8cd07006521005462a431a05272607534a885d5b80029508010c76428076e948641540660063c06e031d88601060cd300a8422076e950e4116e4047eb21a930a056888bad942a0400e3854d93b06e9364ec1caed85a048690c2816a60cba21806eb610a81018cc18e362a931a058a94c6816f3ca5d93b06e9764ec10ca542805db2e9681a54d93b041df1fb69681018a818ba2a56342fa854a93b05daea16810018737bb0f90fa0649c02ea1d0163e2f600a76220432e98a010ed07a0ca762804de4ab018b32ab3b93f93ff667639063c44b3b2fe62c13b02ec06399a0a65328045d137addb656c10edb728043b6dd201caedb7a0402e1c88100b87420403fb29016fa0fea628069bb6d68119cca6150c24107f0e607667323923506e213edcad4c6816b8b54d93b050ec32d50a0100da49ecfbd8dc183f6bf76b854a069ee152810700f452923b9853109040063cd8cd73a112300d96550419301bf3a43ea33437e3002dd88810b75428042dd4ca0162b1667256b9b6d854a0548869004396b5064f019760e273f009532305c8a9ae14e8176b853a05cb8298c42010cb762805eab2fb61e81cb7e93b04cf92c0fc83b6d0a01060c6d3614e810018bd062ccc0f9) (cond (Nat.blt j 12) 0x69974cac100da313056bc32e99601952a31b05ce42148420130bf65d68cac10c972180432e5d60197ba42a040065dcae99ddb84197367f38b9103f90ec9728043b25d601dc96439042e590a01759642a05be021d48601729631a048550c28108721080406b7065a59d5be419f30cb9858043b261601cbeda9a043b2e16012b6667ecfda9a07f6990e41fda6319053c97b0cc00332067ec19f96b76a34b34ad0652a80659dfc4a8c3b05a4c27f0631879ca065d5b84e9c2b82bc02ea15810f30eb762804da1196df2a168133f6f2b7eca5a04cc00067d802e1954167da76b85b043c82ba9f2e16810a91b86ed00300cba72049012a1f9819ee27d0656ac064f12899d8dd85fb8543906152e4ec13a06b00ed7628051ac0065db1f6e168170371d8a0100bf832e9ca0100a87220419fc0cba7080402a1c0811a9067947911c5a851f5eece064c4f26d4019e32726914772691b134c1dbb5afdd8c182f00ed9350535ec07d0619002a18881ba8d31b056907d97920864c2c106300a8210041a0067b064ad99c6d86903fae9e013c3971fb65681c7eb85a043afaff66281019d8192646c23edb8543904bc0187d1b41a517d4717af0a654280419b80086547048fc02550c41066d098cb009854304036a4cc1954d93b06e9b656c106b14032e150176cb85a041e42dc1e31fb6d681019a818fa0f30f2 (cond (Nat.blt j 13) 0x4eb01a2936c37d0a26c38dd7310eda92805e7b4068b8ad01aa806a981a2c066b819a4543fb2560100ec98607b2ff6ac107287cba4a0539802e90d4100ba641041801e5fb03b6e96014e1063f5ee42ddc7802e8c0c10600a40a56b0921a30b069b6d0a810ec92180656988281c9db42a04018840410edc95806986cc2c176c00edca50437298601a64cb3b040065e8ddc19f433773e067c1f81680186c0e86428041adeec03b619c10ed875804d941a8ed421908201a64db3b04d89ed403698d4100a643105bd403b6a5010eda95805ddc19f1068cd0f4f0659403b6e94100edb650418e587dba4a069b6e8e8146da32b30b0690acc2c1a31b30b0402e90cc10ed9858066168cac1065779066071362671975a42b0419e5f6d0a810ed9758040727066e55a557a542f6e500da96604183407633f3305419bc2ff14196258cbde89af925d10714da529631a041801ac3214860133b063e16e80321d50106006147b06277501c8819b47a416f6e07be0cb9658051ec032e59010c87518043b21d6010fc875804afc01d94401c8eb96a065974c6c1ebfda9a0418e5c8feb6a06d93b4ec1014e1bd819a86b400dba96076e990e416ac7c036990c17713fb064bccb019a92ec2fd054310804036991412fa7ff76d067bc1a37db9643904025948810c964280616590a81c96ed3b041832062e00368c8c1 0x418231383ee13a13b13cfda63090419323293fb7620e012500928706ae41a7343f7e9069ecd06de0e06b9c190025d51410695c7063baa5d0c241a9743190418f4eda6439044d5e0087424043cc4910f8006acdde5dd50e5f8c1a751c1b720c87a106b8496a5d698ec17207f813312f1313e5010dcee978c1a773fc001ab07765018e412c772069a8196e06af92343008542604e2c4843e997355c04347be069c001950dc106db021d4ca0106ab1dc8f66276e06ae82e5d52014aa5d4c641dc9753905bdc3b25d201432062f9094c4281087420804006a95dac486616992c11d8e8183e06d85d982e5cca017f5061bc1ab16ed975a64b0421508201403ccf88bdc97319050a8842c001a7f7650ec9828058d1f903b261201062c4021d098173e068d9eb01a3e060d81aaa422062e8ed4ed83f0019508c13b60875428042e5d0a010e8742807725d0e410e9a975439042d4399080006e4357a5068dc1bc18277637657e70608579cef818b33ae3af0f50b5068ecec41a42d0df8ffd3069d5cfdcdd1cc3cb2ff6a68173a0ee4233a70f31c021d498114ed02e5d4a010e8752807725d52410e0003942e88002c8386e3b25a814b50eb8758043fa1d601779e8fcb6a043a1fea16d90a81001a763af06680196c0b97218057ec2cc3a1c86010b84aa97ca42a07fb290e410108ddcc1a255b50a17f147f))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x106da41bfe000002f0419818720b806b985eb6e5d0e41069dc025d95c116c13a25fc86941a707f8126065e803698cc1069ac1b6d0638c1be6060e52cc6ab6e58c641064a000c840c16eb172da65219045bc3a03994f8325cca015f6e5cc6410076422052bc19610a30a001fc1f7018680fd12b06cb018ee069a0d76c069b8b06d981abc060c81ae4296061995b849c9a63b31b0698ed86c1a63db1b0418f3067c43de5d36cec100b6103041e81f509d84281395983a818ba0eca63cb1b055f407e85018600f500ba633041a65009752204c060f15903f4182806ae802d90c41061d4c12006c8418e3068f4025d508176006ce8186806b89d890dc40ee066e03de98ecc2c10fb160217630a05da83f05854f8388182e0e40e657601f843b94fc3b660a010f706bf0b06f0085424044f1de419ff97db64a04325d0a015390bd0668c2fe98f2c2c157000700ba63505ff01aae7be060f81a2c0edba9805ecf6e98c641127dba6309041967105910aa62990a817700ee133001a337b9068fd9f5a8432e60a010dba95805eb5dfc1a25001a7e50187e06e855c9ec1ec9ed81af206b99e98a552f0188c073241a3c67c67a974a63b059a418ad00b97240402e60801069466973a61b043b6e0a016ed7a37253ae0ecb82806e369d28113a77b001abc7a27ae00cba9405e95fac1a7d7a9060b418210b4135 0x5cad8c681eda310906d9368ec16ec4660018a306cd5706b9c5b4a063cc18e506bd579419ab3f200b754105aa91ed780183e56c06e801ba6283b2d4a0106efca070a802a5d541066caa590c241103fd987ecb4a05752b430a05b9c1a3100187c06cb818fe160062f81aee416f8406ee81b3806de86e06eda32090418fb216ac912128700e5b8060d959018bc06bb16f0187a06cb018fc060e01b7806df879d6b03b2dd60106edc947275b964a043f83e019aa1b475b642a044ec18f7e8fda6a07a3f71a8100ecb640419bc0ec64280719368ec10139c50eda6580419b45bc060b84ec5946f4187606c991aaa6150e413b44b45af00b8654040061b41aff48307a6af00a6435042a03a000ab061ac1afd062b41b27060a41b69401aa706a841d418a10e7137066ac3886dbeda9a044dd8c836e99601139602e04c419fb13a1201a5952a30b0421d48201002981a7c060901c0187c132066982f4b0e206bc01a7806a881b7a061981af8060a01b64069d81b060e107f0b506be8196c0a1065d06d85d05cc7175063916f97813815c03e05dc3fb216010f51aa85c964a046a94a59068113fa64d31b045dc1a2e01fe46b01b0606b061dc2f41aeb069cc1a7d06dd4186106bcc18a317f6901c577d4720c8742806165d0a810615b717a09edc1a06bc5b43c418bd0ef567006075067e03c15983b80) (cond (Nat.blt j 17) 0x14eb134166136b75da3b04182c2f906700b9742044dc19f31380018a806ef96d0187e064b81b3e0a062e562063b01b7e130071ec1b62062b81c2206ea01bf00734751c1ba21325284e64e7070b1bb8032e1c0107d068bd4c032150a014bd06ca10bd2ed2e4f76e0fec878041bf23b65681954da3b04006fc8192806ce01e98a019ee43506d7260658818e606de18901b305418a206ee16b98c8196806fa92fc19191c19f8741a13c8a527431a058942b01c232c1c2d558bc3b6d96012c1c200d10610ed9658045ac19371fe06af53e94540063881b7407606c986b01932064901b34624069d81a2c1b81fd4f9060b14b7da42a0404b906ca81a61ee592813c5b7d964a04fbc18f80019018ff06de41bbb407e418cb061e5becbfa9b052d41bae5a40705fa062f01b6e064f93a0ca48817f090cb8758058ac3b6e16011858003a1d50100fec84043a148601c8edb6a044f930018b506d9dc063dc1b7106ecc7c5b0695f31f9964da3b041bb85aa5d486416f3064bc1afd009643104186e06e915e81b245f45e05e83c1926704e83b6dd6011ec06aad3a2df650a810cb7218040064a93a129c18ae06d801881af21785418fe5ec06be0186a06e815d81860063c01b205f006eb01bb212e0cb752804021d49011f25bab75da4b0542b5066f6a590c6413002e5c8814b61f1a963109047c65ca8c6c1 (cond (Nat.blt j 18) 0x568c1bff0639c18bf66b5f506206edcf677641d1a071a50068c402a615411a12c6905dc6945998f8197c06b801a76067c8a542630b048975a30b0499a5d68c6c10cb750804206ef85fd48d49005201a226d0875108041f09ba5468c2c132f26e7f5002e01b68063801bf65ec64666e06b1c317d636067a84071801a6e1fa06ae00298c0c10648c1bb51ed065cc18b5065941b75665071846881cd4d08f8480186d0750630018be06fd17a82d97119b01a45062d0196406dd19901b66063801c20068a0183e580298c4c10ecb7480419e626d002cc1961295fd8fc183b06dac19f10018e0070d15d018fe06ec05881cad4b221306ea02c98f01b68062e81bf05e6062c019a8072ac196006dc1980eb01b62062f019ba06ff01c226ae250060e07070f01b8298d46d06890183a85b974a040298c54107516c0f157800a61050402984041b73da1b041abd26600d062e81c2e56e063e01baa13c0729d2b003694d416a70cb87480484ef062c018b206fa16f82a99803b6e120100b98420419f816906df98c81b3e061c8193606d998d81bf206fe04b45bc19fa12e12f06ea02d45b518c88e16e5928163b621b74da3b041ac1a240edc858041b8184bee172d928107a73823606b2382390040a362d06ce418ab06f856dc18a1064c41b61631565063bc1ba1133071f81bed06fcc1ba513543b4ea 0x12eb07506b807dc7ec19a0070c81a22072909f8a8c321482010c32e5920106ac03d4fac898ab418c3a43ec3e801ca800321d481066f81c38071e81c04c01bac6e22ba30ae01b4183206fb3f6e58e417bb3f6e28106cb83fb1d601c7eda6a04006b06eb41ba7064bcb881b002a550c106ad8193817c06ea04a819b8070c81934071e97b15bdd993070b01978fda5439055c049c9d42b2e7b69a817220ac3f12262e306099fe03b2596015e5b2e8e81001ba106006506e9c19292bc06606ac4495adcabc193317700dba63041c3206eb019700708819fa071b879c321d4a011292b51ef1be1ea6b76e76e9952a10b06a548424167f070841f41b334ed06c841b3185cb94a0658ae86c1b94da3b041cf5529431a0432e4ca01a64310906e4f686c1529310a040601c7606de81b74063f0abd906a90de41c620f86aa0cb9748041a694c192516906dd419a506ffd6e419690719d4f1d95ccc1bf9fa65439069950c64112253c0f3066f49841e15bb6e7e9ac100c86540477f17e3b96da3b076e8c82410e306a9723b69a81b9fda6a041cdb947b4ff9532e8e81003f21ca010c872180723f6d681c8fda5a042bed5368ec1fda31090401818ea27d1c3999e032e5ca0106db4197306fb41c2f00a3205043a65ca8c2c17b30e90c8720805bf80064b41bbf0e106dc47dc196f06dfd9bc18e9070ac1c31))))) (cond (Nat.blt j 28) (cond (Nat.blt j 23) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x419231a800306a8870c875480418ff2e30fc388c8be41af50050762e2069b81d710c87328041ab11770709c1a250652e0527310a057cee98c4241009581d26065f196a8072801a22071f019a2636074896e5f89e981c7606c901fc5cbae7e9ac10d85428043d5da9df83b61ca0120186f061841b61064e5a8e8cb2c2c10dc9648041abee8c82416a66780f896dca3a040381cfc073f91066e01c6a068e81974072f01aea2909419e419ee802e994c12c3b721e01067819f25932cec10dc9658040072fc1cb7066cc1c650096435048b964319041caf0097647041ab6171068b16f44a49964ba3b0419bb068c41ae13fc00a9643041cf41626fa065c019f02ac18180ac7236e9a815be072fba643904aa59e0a843a8a883e41af6001967119cc1fc19ab070f41a2d072bd884aace5a606af41c613f85a4c8db96a043721d601001f01bbe13c066a01c3a068a819ea06fe81ca6072b01bb806581bb8032e61012f22e507c06b9d11fe5c88882e30759030ed2a52aa15bc4900b7657043b4a0e3241ab80fd3f322e2b506b1231220019e7071841ca307913906ed5bacb8cf54b841d81bbb064f4bc01e81ae51fc220070e4183b0719c1bb7066941c376ed6ff0b52b600db9650419cba41b3806ab95ec2d401373402e1d4816ec00b8750041c7f07506ec5b9cafd12bd074faa5d4824106ed81938 0x13730051e06ddd01a6e071f019b813c00edc84043fc1d3f2e97fb071844801b6b2a2071bc1a2b072f41d29074bc4ac706bc482a6141cbf33a0ed85280468418be1e7dc963190400fc5de881d6c0a11bc069a81c781b92f50727800a00689c1cb9069a41c77074949d8a881cbb33654772b76176d928106ad87001f86e41c690699c1c750655db72906eac1c65580069981c74066c03e0d88c1b84ddb003721d8107c0688c1cb5141cad630061961f6d9281ba643190590ee86c1581ab0003cccf46cc1c6312406aa41dac074cc1a61071bc19ab2bd7631eb39d9c4bc1e019e106aec55596eb2f8974da3b04880a26e1f367aa61b10b065cf6c6c106ef800689c1aab1a5cee86c11fc199d89a8006a8c1da61ad0ed074b4addcf47948761129072070f4036e99816fc06ac01a242a5ced86c1101ca1974ba3b047e21725d2816712650019f4072981a70060d9887e990c641001ac398699cf81c36068d01c62069f01d7f066b9006b801a132f006a0a407719ae072ddb8833d06de01aa21658ee86c1062941cd0631ba0b07e98c4241070bdbcc00673c1cc19aa1a273a06600dc98605acc3b71d601068b81c3c171f6e9a81069ec2fdd9ccd81f4ba540610649d7f06b0ba01a67061fcbfc1c6f00b96330418b2067fb1f6d9281005f1cd01c2c067a01c7a066a81a2a0caf5ad1dfba6319041829) (cond (Nat.blt j 22) 0x41cbc074a01a2e075a819f832a7b006506af0306cc87c81c203a636216a3b23a726906790ea019b63a997a642a04ea58401a773640a17370e0007f84f81d7e06ab01cba067d8ca1eb9f066989b04fc1e4183a0e3072981cae069a81cfc068b01d681c1e273a43603b03a53a63a814d8dcd83075069d82802ffee98c24162a067840068a9cd07f04f01d7c06aa81cb8067d0c99eb01ddec0199f883841a68073e81cf2062a82f41f81a740ba561f6592813a476d67e4c01fa13a075e81aa8072d819f23247aa0757ae0640bf069981cf806997da64a04d381cef7693a206467c30906fac1ec01f8138075e01aa6072d019f03227a86419a02660763108041a63073d41ca732d701ab30727ab173641840371d941060c81c7813706e88ae42ec1c7e06891200dc9610725b68ec1063d0cf145cdecdf8f073a818a200875460493381dd8c1c7f788e41aad141be507585dba4a06e990c241070cd9d25f690a8137900197d643ba0b059c4cc8ddc00738c187b1ed071f41a39073ac4141c3f67097da32a04dd400738418791eb071ec1a37073a419f90679dc8dcf4a00fa63507e990c241070ed9b25ee8ca810d9721804055d32b15bf800c18049419f3074bc7ba1f259281073901cba2ab4cdb8ca5b6fc0c012379ea41d75068bc1ce1067c42845f3ee8c424116c6fa00485c7fd071a418e3329 0x42cc1874072e85e41be42fb7fe077a83f41ce0076e08e01ce8069981dba06a901d3600ba65504aa028c3e08d0c76f06da41b671e1077e47c0d94ed83729960176000dca3304cfc2db25b6cec1754ca3b04deceb82fc01131720ad061b81cb417306ef8bd41cba076c88c81ce206b801d7c2ed2eb449dc3842cdabd006cb019fa2747f07f673c0b80121710ac061b41cb317206ef4bd03d81bad06ea5fd5e841d67067e41d7d06cb42c8196575cb64a0402d016f072c45c01bbb0aa7f5061ac3d01daf06c94f84727b064bcdc4ba065fb0cebc1bab7f30759419f736806cacce42c01b6113171d7258a81005b42a1fcc1dbf0f2069e41d2b068ec3ac02e8c4c106f901b3c764964db3b046d4016a072b05ac1bb62762e336c0a57f0069d81d28072801c760e83aa001e361690a406194eec5281da9229069d41d273b0186fc8fc71bd00a310505e981c28066081c743b91c2a41a7e067c0cd9fb1f9887320081670a20618c1ca916806eccba81da7227072dc1d716342e2067ac60a806fdc19ef2767eb0dca6480467300061661650a0061841cad076948941cb5069c41d23075bc1e2e3ab3673b73ac0d8521804eb00361d50100c97500428c1bf2069e019ea7e609cb1f809c4cc019e662f008841cb1069b41cff0e2158b819e5005845801ec183c0e5072a01da0069b01cfe220072c0cd81aae)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1077c01dee069f01bea62b06ec01b6406fa0e5703c371d0a01081ba159d8c006e063d18c81dae6bf0086433041bf564a853a0699324ec1a84b93b05c956acd6f774ca83a05b96a0ee46c1001a1b0670637dd069781a9f9c36e1c201069a19c81a764818ec0758836e1d20106fec1de95ea7600709c1c3576262a67e0659c90639c1de50778c1a7162006e941b3906ef618ee46c1853b91b0403724cc10ae7620076436057e9d2a14e81a74c93b072a3656c162001ce01d3b00c7644041bbe0c7420805cec074d064bbe550c6410619c1df5062eddb2d5281076e150ee46c106ddc0397296641a660dba8780418bb5f9076b5ed41d710ca6428041b665694a9062f018b643e069801bae5f6864b93b072b6e1a810106b80113818b4010077d40401d7401073c00f062d803818b700d062f00301aa900b06aa80281aab00906ab00201aff00706cf80181dbd5ed005077e80101dfb00373100373e00273c001a6723f17f076fc2e9fcc400c9850046e81a327700608037261601005f02dc1878121072f81dbc06aa01d3a076985f41be82ff74b305060801d72068901b380bd6cc8c33b70b60a97ac0db6428040305e81ce2076e82d437fe06888d9160ff075c0dcc1b6c06a981d38060801b6e0f8061d81cbc17b06f98bf5b0bb75c964a04198e841c2b239073a42d82dc1ce57a900720a519178 0x1721531b90b06e1be56c1063c5db6d4e81061b93c000729419b50ac072ae9b6d5281063b800b70b50e10b2064009310304183e0798971c6dc1e81c746e3071a01a2a00764210419b10a85f4a6cb84a04193ca6cb85a041e3b070d41d334e8676068cc1a23070cc1d6bc84d93b057aa9b210a81002b81f270b00bb0ad0ab0af0a8750060e01d01c6e078f11073a81ae4060d8193a48371d92014e84c1a41a23067d419f3069be4cb2c2c1346063b01860060983b5d0a0154dc93a05d3724e810ed5428041de807289870192e002902a10070fe132e4e8154cb93a05d32e4e81077929f2e52815c1c7d85dc84a04e00dc85604007e0a20a00ad07be41f42ac284f0032107041ab5064ac1829078b4032e1c810609803721d014b806796ea4c82410dc7618041a3d075b41ab507106ae41ab37f154ca93a0403eea541fb9310904528032a1481071c4037215010dc5428040a85b93b0460679c1ca9001f41c01d01c81cc1bc1b1ff1806ab01a16353c41bae065c1dc16e81901c22076c8029d5101243b71da0106a9818f6101aae7e60ca854806ea3e56c1001ac372a1e010dca7680418ef76a854a04006b0690630667f33cd113a01ba576706fe41da500c75440419666818a0c7db54a0418e36c1bb1001b01a01981c41901c018c1cc1aa07018f6298d1bc9fc0b069c9b67c301c26077d018f24bb) (cond (Nat.blt j 26) 0x100ba933059fc1ab4a8b932a04e35cfca0eda8780430e77bd0f30a8531805d601b37004842a10c601ca8db4b06a36d52810ca821805e218430a0401290fc0fe120062a01eac0a107122106ce03d018ac064e036a10a01c8da54a042f41e32003f41ae15aa7377c18a90049c1f71069894911ae9b6552810ca6218043b298a0106b841abd3c32a18a01ca8e95b0400ff0f60f41210fa0f1067061f90062b01ea206cb81e765d963f6e069afdae019a6201f6b0095313041abf06adc1ab5068ec2994c60106ba8029d848162767a065ec1858c03b698601627079e81c2c067b88594c2817f1074bc1e352614ee42c1241926003c43e03bc3b43e83e43a8187706294181ae5ae0197f06c9c1e6f4936b10edca88058dcf0edc988041e87dc931090564f45a662067338907cdc1de06795370a85428042f81969a85c93b042a01d280c1920f95430905cb5fa5fa17f800e80e60e3075061c036e1ca014036d4ca01543b90b04a7e57e45fa003901f3b0ee0e80bc0ec0e20ef558b4e6ae071064061b02a01ca2101db0065b01968072d988d6881c818fa0b7078881cae6b1281878613e9d36d4e810658d4cae42c10748000ea0e10ec0e50e90bf4803b72901061a018766aa6a9065c18a4a57a0eda628041b0a077a41af7078fc3b72960100cba52059fc1e65074f41cfb068fc55fa0729c1ab36aa (cond (Nat.blt j 27) 0x1076941eaf3c6061b01c03dc1d310f30d7642805200d765305ea42a8197b06685936d4e810ed642804016b13e16013a16d16206d063a9351506de84d91724078b1c941c3e062c41e3e301ce2068f81eaa076801eee0e30b32630ef00dca81044b32a364ec1063b040fd683b6992017a30a4065d69b6d4e81005984f05841e27075ec70ea06dd41ebd62c00b8535041b32831b90b044b98aa0c681068b97d4013816213513713913116406406384a2cc06dc44b41ee5074c5de886fb0788dbf01c35062a03f41cf7068d5d981ea1075dc1a2907cf41fa876f0ca6418041dea06da1fb41a448c3d4013313f13513712f16213b160062fc188824a07b8c2e02a08e03ec1f3b06dbc4ac19e507eb01afd069f54fdde066f906306cb446fa075d41bfb070cce062984b0206bfc1a2775fb1b12276d441b67068004f85844d84d04fc4c84c41b6e12a07eac18be07b882dc29c8dc306fe8e069f14f9ddc56f86f9070c840620fa07ce81afc061067901e2a06c06e1210e27dfad5628531a043d1dad5004fc1fa9069e94f01dfe066a81afc321004ec4c44ac4dc4f84cc4f04b84bc1b6b127062ec1ebf07ea01a7953b77400ba85705bd01afc065a01b402d50c41070d5d06c9dccadb87a04329d520100a76510729b6d6c112207bcc3c41f3106bcc19c1a7b00943130419ba075a818a206fc003fa54c1 0x44a419aea4c42410ec0648c4fc1d3906ecc5bc1a2907c9c1d737bc06a075ad5075b41e3335ec41ae1244ac707c8c19f306894412a066cc507ad430769c192d063d43bdd36a4e81005dc6846905e05e46885d41bb116d064841f25075c5ee81a01d690ea141f210688c4a13075ac1a271c4a419f10eda8680419b0c7da54a041eb112813b074d42881a0674db93a0430ea06498017517317417e17106eb45a4f0759c1d6d0c49449818fd139074cc1e2d1deade8819ab07ce428019840e6072f41c3906bdc4845981ae712406be44b41eafa74b93b042c819240e8005c85c45d85cc18fb137074c4d078ac57a97a00759419a90759c1d6b07e0640ca7428041efe0f30e3273484f45063f849c1cba0eda768041af3a7db54a04017816d16717a17216f16e17307a063dc18018418890758c18be079ac1d61066941efb0759dec190f00e02700fc06e9c1eef074858ac53c4eb2b6e6281063e848dcc41dac070c81eb6073b8f0d8f5306d91416156992e4ec1628004a4198e0b13c017416717316a16916b163176063cc1d9c073f589c19fb141d3d066841d630f806e8c4fc19f9061c01d03ec1d350fc063ec3b5d52015a000d76510419e9066941da7072c41c2d1c1aeb0f576db54a05407ac02b45005bc59859c5c058c5c81b7f13b063bc1ef3074fdea16729443d019f5078cc1e310698c1ce9)))) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1007b478078597018ba0768d11a4061e907f2073fc1f3900cba81041d7c76cb84a041a71063a0186d061dc1c83b2a1e017e000ba85506a16e12c100ba851045ac036a14c106cb81b30076c81db0532910b04ddb8f95b0419f67aaecfdbaa041a03fb1da0107bd31faa1281c7ed84a06a3b6568106cb41e35006c8784d061a96f99c98166069981daa7a41801b11bd1e0306c01a630be061a41ffc0085431041eec06ca032a0ca010ca8538041aa266e06989e82ea3656c1ba8d93b0418a9062a937e6079d02c02a02bc0106e1eb00106c03880106ac1833003079c80081f23006cc6a86c86a06d46986941be2064c81f2a17e07cd81a381370b507b3c1ff5079f81eb62ce76d077a01c6e07298a63c5fd1dbfd6fc80da542804b0bf1740b2060f85a0c7bf06e8c5066fc19e10db54280428402d50cc1072ac28aa36d0a81006846b468c6946b86c0680a241c6906ef41f25158ddbe8192d0b007600ca76205da950a81177068c41fee07abdd981c7f07cbd7d96e02e45b82b04c01e77105060e058867b900f9535042e81e640a207a0a1006846a85f46a45e45f0607fb01ead15d901c7d071944b81e759543109057dc2ac3c41bb8174068b8192812f5b85b506bc0021508810b55ff16a0a8060d18a10c68113d005d46a025f40ee07c9419f70689c4b001781a417c17a1a517b1a7179 0x16a47fa079ac1f2f7fe076cc0294c8015b264a532a0432e8ca016b7062a5ffd50a442c142a310a041eacba3d91b040234072b819796e472c008b089819b90a0cc1d6506c9c1927064941db907b069dc1f691e06f914022b22e22807e225222060f819b806094fac032e1d01061a81de70f8db8531905fa84075881b24064901922076d81e01f661bd1b60cba76806e9f656c1008a48c08bc182a07e84183907db419291837ee065b4036e9d417616e37b1077e001fb22e0f50f60c1e39182a14ca0106a900222066bc1c59c86f9fb002212240731f822b07da01834dc95319041f7b066b41eeb0c3c43c8206f6701bc7ea007fc1cfa7bc064e55065840228065969f25528107c99ce5ef41da60649002231f71f622007206f06aa418f0062bd8064801fff076e42a81de50629419c6e818b007ab419484201180261504106bd41aeb060e86a418727e7db85219046901a01be6078b81921008532004187b065dba83190400691f106b1f41ed1f01f51f6063a81ff90611b4062a81bbb076b419a351bd81db348180182206cec1d2f4c1f691a400932050501a400ca854041deb73900cba56059a5a8c18ee6bd767c7dba5a076ebe62c1201e3cfd9310905fa2ebf662810f1fae96815001e7ecfba5a07b2ff66c176316400785f1e40601780d75428040371d5c163e6b173563b7603bb3f6d681) (cond (Nat.blt j 31) 0x48c86ac19e573d06fa440ec7428047f71d364ec10b80b303b3f6de81ecfd97a06dd364ec1fd9320904027322920182d079a5fe41beb009e89f83c4a94a883b89d49ec2801878068981a28062b9b5e60edba68041867060ec1b291296028a1076cc1b7507ef419757bb065cc9a41e2700db855041c418ba06b902f41fb6db5431905ddc0369d1411019b1cbed95a05dde9f2d52810028ea26e27b0e706dbc1dad065bc196d062d432e18a010a1e81e2007ec01fe6078f93c870c1e2a2828bb06f9818f3060881c7a628310a041eef063cc02700e70a1e01dfe07ea81fae06da8032e1101063902b4807df418ed77107bb7b2be62c1242d71fb6d28100380010c8041006420205fe81dfc06ef81bbc7a2db84319042b41ba1a7cb84a041ee60fca76806d0f646c1a43d91b072bf6d2810ca430804026026a07db01dec06090029d910177e078ac1969060881dff4220738ce7ea074f402640a2dc9949a098538019c2e4c4201061cc1941aed07d8c19ed581ce1541fa70086431047f402a150010cba54805ff9aeb6e94c641081d3706088182173b008ec9948d88e5007e8819e80aa17000a852604606ba4182c1c32e9d20161aa6eb6552817ea00a8742041e6e0608418250a0e851802a108011818ae062cc807acc901dc490a2841de6008f88d08c81f7b07ebc19e106b8c18267f94c19a2 (cond (Nat.blt j 32) 0x11f826e06d90306dca9db256c10629c1a240f800af8ba0b842e818677f406781fd419bf0659c1d620629df8002e01332e72ea2bf136077e428230a39c1e7d06eec1a6d06ccc1921141b6f7bf19ddddf01b2b070bc18217ad07ac419c032e988116d00a74220419ff4418ac06bdeeb61528100af04c81a69062a42d44ac9c002ba0a4c4ad4b88b94ac84b818fc06906106ed84ec8e838018b8069981b6a5cb26816707fd037bc073095070b84f41861001f2507b8c1cbb06ffc186900b88accae04b01bb40a0e8a0095433041de1063e0a077c41ffb7f600edca00729ba56c1ca7e95b0419c6fb2a3652c100ca76005db8329d82010f81e707fa41bf7072dc1ea3060941f2f06bacc0fa064981c2700aecae0ab8490aac49c1bac0a0cbfa550e41063c0036e14c10a2d81e6c0a6062cc18f0741b2206c801fec13d19dc32bb61e811b7b74d53b041daa00ed855042abb54c824100a943f4307f841de307fb42060c1d8c1c6d1b1078a47d8400a98a903f03f802a1d18107efc28af07994186807f941fc18ac063a01de107fac1ba306fb41bf77fb079e41e41926b84d93b043ac1f2406fe03907cc1c20235067a31d354ec11840028fb2af2a22a527c0f80fa06394d0a2b01e6207c062a4187f06bd81dbe07fa01ba0224066fd07a6281fe20609818367f4071b01e76079c83a49d69b2d5281 0x100986270400a5e1684032b2ff3282fb32106ab8499372807be1cd615254ec10a4edcb42061d05f5ec090f9401dfb7ff0639803282f62f92fd3291752fe2ff4418647260087540041ebb064a81e37067e41c6307bd41950820107180025080c1009320704296f061a84801aa87ac00cba54069f2e968166406095f8c4a44c01f6412a068cc4ac1a3b12d00c88bfcbd8bbcbe0bdcbc85b81eef7ea06d95c9418676ff07aa429310a4cc183e76f7651757a80f17f70f207f2018be7b40a1e5f06977d14191ef01871a7edb5a069fb616817bf0788c182f061e8182d065a41fa707deedf610a814fc00bc8bf85a8bb9bec1f6707badfd40329d90110329882017bb060ac02e82f11672eb06181d89c81eedfc81a2bcaedb5a0577b900bdcbbc588bd83d01b7c07fc81a7c1e50753028360b12ad0b20b3062c07064c02060ac2ec1eb80658402ee1642ec2f12f80a0d41a7b06df418e0062edcf84f43b41feb2237bc66d0738c39d90a0106595dbb656810c18ba0b5772542930b041f36001ca10728c1e6977900bb04f0bccba4b8cb88283007791fdc19f10688c1cbe062d018257650076424076e190e4106dd81b706f8062b01a29062b43f41d5fdff654c2410f70a95428041cf4072a018fa004d8af8b90bb81a83a41a710a3b41dfd06efc196ddc95439044076f81eb6066edfcc19eb067f41c32))) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x10ba821804042a0609c03ff429062cc04283f5274067e403f6420273068a003f606a9403f606ab403fb06ac80421ebafd9b0403ff067c003f506e8403f5066ec03f406cb803f306e8003ed06ea403fb76eda5a0403f912400fe1dbb2568100fcc8fc1a2d00fc81af100fd01c3d00fcc1c7200fbc1c7500fc41c7600fc0187c008e019ba00ef61aa55281008d44f003bb061cc03ba061d403b8069b003b70679403b6068a003b63b554a953a04022db8da42a04022bb8d942a0403b0543a91b0403ad075a403b6076a003ac543a90b0403b32bf00edffb2ea64100ec81e2c00ecc1e2d00ec81ae400ec81e7100e8c1af100e8818b800e847e439403a01f97ef00eb41ef000ea81f2f00df41a7c00e801f79007d41fae00ea01fe1007cb6e14c24100ddc1a75007c36e4c4241007c0196700dd8197300dcc9c003720fca8780403701b300dbc193700db819730079cc8001e706790036d53000da8196200d94196f00d902e9d520100da019f100d942ea1ca01006f819a000cf9ef4033d060e0036e0b6542804033c0a953280403390a96218040362065c80362164006b803b6a54100d8c032ea4c100d84032ea44100ce519803317ee006a02f4033e00b765304033c064d4033b22300ca402a5508100cdc0299500100680036e4cc100cc8880032c00b653204032100a54330402ff7710028e3 0x42ab80e77614aa46c10fe076d0d07dc01d26069b03e428240a9a82e43bc7072c802e14901141d61074c429ad069c819ed00b64200402e10801077b402d908810a3d01fe2101a78075981a741400f00b40ea072b43e41daf201f6b074841a670ecb5480429be072a81bb10e0590ac3cc1ffe0bd078a028f80a0c81fe00759040a6a01a6d06df41a7612e072c019650668592e14e8162b531a041a70003abb2be56c10e5073f82972064a49065fc3b01b01d2022a1364ec10a5dc1886ec91ba004983b41ff806bc43a44843fc19439018838c2c0293c502aab0ba436a1486413839039803fb29c158b1c1bc19eb06b072932bb6568106dcc28290095423042820da8f95b041fe916a07dbc192276ca54a042976065dc3901cfa073e019750a5c01926075e8283c06bb06d3b3f69e811b2002aa30a4d03942a360a09bf6548641074b41d730a5e47d05b419ef141e610a0077dc1a6706bcc1a3a077d41bffaa10e410ea8628040501c41b3300193c067ac8fc3c000ac0ba8548042e829a90a23f6dca8539041b6607ff81ff4401d2606a8c28600a5c88d07b42ea0ca0106de772a0c641068c41aac077d81b31002fc1d750b60ee0a6942d428fb06de02881c71060c2ebb256810a500d9545041fc2a8287fb250e41ecafd9b04a941d730b0068b01e81b730ba862804a941a380a2c0c8aa3250a81) (cond (Nat.blt j 36) 0x438401a112f0fd281e303221c1b7b073b01af5077c061220f017b06ad839d88601079f420a3ac3802fc2c0dfc1fa50c39c017f136077b0407ea02ab507a8818e00e80cb821804017d12b0f9181e2c1380c1cea125066fc1ce807f06ddc017c12a0f8141e2b137081ce916f078a42982b849019be1b00739c1f81968005ec4a43dc4078a84d829f80f316c0e016112807dd83d029428c2881e049c18a600ca855043fadda010b4005e049858c4b05a01ef50a5d44bc1de512a0a9ec29f5783b01fa1074dc607dcc03b655410a2f01fec13507c0a2a03901e320a6f329b54ec10ba4208041a7d0b90b84690a6a990a542c10b0005cd91250a0c04843bc3d029f016a0a8072f0297406f8c3c81a10f419420a0f8283c06ddc1ae50a90fc0a206ac41dc4981cba162005c848029ef072ec1be20f106743c60b0790750fb082a0de800ff072e81be10f00665c1e01d03e8acc3b6952010a71220a0b45078dc286107fbc1ca920196b123069d04fc1cbf06b9c406b94480032dd8010cb76080419681f12b4079cc1de10a69cad828eb4c1de3069d800a49029b4069e41ae506b9c1aa223e3380a3a84003d43e84dc4804f01ee9069801cb50fe0a0a42a6f0759cdc6a36552810a6c81a7706b8c1af7069cc1ae20a3f01e3006ba01ae506a801fea0a3a294f646c1a85d93b04cd001680f60e4072c41bb8 (cond (Nat.blt j 37) 0x10848c01018c49c0142a750062c5c80141d01ff3005284a80145f40158341936005701d3f00516d00612c0061ee00606406fa801429e200506406f004063069cc00c6b000ca07be8008913b01f34f06506044774c06bf81eac0b86208041a2c27e1a10c1fe3074dc1d3306cfc1be2b6d954a047f4070e31d28b06bec1ea9068a86a43c83b419e5068985b41aab074d42a6113d0f452a931a042ac6d84f44f83b294a010e100313100579100574fb001dd00cb93304015b0a4ac011a0a0f800c69000c4c0008690058f16116f3038c59c3c891820a0e8a079e81e7c067b4f8419ec0e60f306fec18ea00e54d14b1690a1d45b829a30f006780031d89010c72108041e7713b1784a1133064c831d4ca0107fb818fa06ec04cc020f411104f070be1620ed06bd06806cc494293bdb53109044d40254c0c13ba3ab0a3fc1d33007389139102ec4fc59c2ae706b981a37064c03ac3a418e20a3fbfb2e4e4107eec1eb3063c41bf2a8b942a042f0eb4018a2041640ab901fb707ea428f90a0b438c8f01e7106b8c1eb1063bc3dd10030ae0052019a2004077c00146880146940144a00105f000c2ab80020aae4017b1a4132120341e3316013f13e281cf3242a27203d830a50e50a6077a44d160a2aedf6a16812e90e30ae064d801c80b71a21300fe2c3b41e3132306df01ced23006bd8207994c902821 0x400c414dca8d32b0401101240041af0046829bb00512f005201943f40101809ec9fd3b0400cc06b880))))))

theorem ok : empty (outer blk 38 700 39 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 38 700 39 CC8.ok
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
        exists_eq_left, v1435, v292]
      cases h 5 9 11 <;> cases h 1 2 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1435]
      cases h 5 9 11 <;> decide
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
