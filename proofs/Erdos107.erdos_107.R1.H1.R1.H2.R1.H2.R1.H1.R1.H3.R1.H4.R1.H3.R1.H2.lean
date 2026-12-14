import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,false)],[(3294,true)],[(3567,false),(838,false)],[(3567,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10fedc7804013e0feda7804013c0fed97804013a0fed87804006d1380fedc580401360fed9580401340fed858040743fb21601004c03fb5d6010190fec75804006112c0fedc4804012a0feda480404c3fb29201004983fb65201004903fb61201004883fb5d2010151200fedc38040243fb28e01003f03fb64e01003e83fb5ce01003e03fb5ca0100b0f600fedc40401003f72c4100000027c107500edcb10400ef00feda604000000df0403b72981001b803b6e9c1001b003b6e941001a803b6e5c1001a003b6e5410019803b6e1410019003b6dd41001d003661d41001c802e61d41001c002e61c41001b802a61d41001b002a61cc101800edb670403c02a6194100d00a98630403402e5d94100b00b97610405c02e1d8c101500b87610404c02a1d841011680261d94100f600261d8c100400edb5504000000cf0403b6d4c101100987570403c0261d5410040087655040000000f04021d94c10080098747040180261d1410040098737040000001f040261cd41001a002990cc10019802990c410019001950dc10018801950c8101500a64250404c019509c101300a6325040440194c88101400a4325040480210c8c101000843210403801d0c94100c00743230402801d0c841008300190c941006280190c8c1004005432504000000af040150c8c1003006430504000000ff0400003bc1 0x6e990ca41009a49b6e590ca410099c9aea590ca41009949a479e6190ca410098c99c7d61d90ca4100987f950ca41008ffb550ca41008f7e550ca41008efa550ca41008e69d50ca41008dfd950ca41008d79950ca41008ce9950ca41006ebb6e986410059372e98641006fc7a2a61d8641006d3b6e54641006ec79261d946410078aa61d064100782a61cc641006b3b6e88641004db72e88641002df72a48641006e2a61c864100693b6d88641005eea6188641006a46ca61d88641005fbb6d48641006ba61d48641007c47d7990c8641007bc7ce990c8641007b5950c8641005d3b6ea4241003fb72ea4241005c3b6e98241003eb72e98241005d45faa61d8241005abb6e54241001df72a54241005bc5e261d94241005daa61cc2410058bb6e8824100583b6e48241001b772a48241004f3b6d88241004cea6188241005845aa61d88241004dbb6d482410059a61d48241006a46b7990c82410069c6ae990c824100695950c8241004b3b6e84241004abb6e44241017dca9109040126edb6109040124edb510904013498751090401329873109040179e643109040177a6431090400faedb2109040168e642109040166a64210904016b16f64321090400a316e0fedca80400a116c0fedc9804016a0feda9804007d1680fedc880401660feda8804006f0feca880401620fed988040075160) (cond (Nat.blt j 3) 0x1da9876904032b334ba98769040320edba9590402aadcba9590402fcedba6590402a6dcba6590402f8edb96590402a2dcb9659040223dca96590402f2edb865904027cdcb86590401fddca86590402ecedb76590401f9dca76590402e3fe976590402e1ed976590402bfeb976590402bdba976590402e9ed876590402e71f3dc876590402e5eb876590402e3da876590402e1ba876590402bf2e8f9876590402bd2e6e9876590402bb2e4d9876590402b92e2b9876590402aeedb75490402bea9875490402bca9875390402a8edba9290402a6edba629040230dcba62904022edcb76290402a92b2a98762904027eedb9529040228dcb95290401a9dca95290402aaa98752904027f2a898765290402a6a9874290401a1dca73290402a2a9873290402e026eedb63290402befea63290402bcfda63290402baeda63290402b8cba63290402b6ed963290402b4ba963290402b2ed863290402b0eb863290402ae235a9863290402ac26326c98763290402affea43290402adeda43290402abeba43290402a9fe943290402a7eb943290402a5ba943290402a3eb843290402a1a98432904027f165dc7432904027dea7432904027ba974329040279234987432904027727bfe64329040275279ed64329040273277db64329040271275fa6432904026f273ea6432904026d271da6432904026b26f (cond (Nat.blt j 4) 0x1543a92b040466987a62b04042b986a62b0404a7943a62b0404a5843a62b0404a3743a62b0404a1543a62b04047f43a872a04047d43a962a04047b43a862a04047943a762a04047743a952a04047543a852a04047343a752a04047143a652a04042142a876952b040428874952b040426873952b040469843952b040467743952b040465469643952b040463543862b040461438752a04043f543762b040461643b91b0403f6987a61b040439432a61b04043b643a21b0403e73f0876951b0403ee874951b0403ec872951b0403b1862951b0403e8873921b0403e6879631a0403e4879431a0403e2879621a0403e0879521a0403be879421a040421432761b0403ff423432651b040421436521a04007b85c980a0403f9432a60b0403fb643a20b0403f9643a10b0403f7643950b040373862950b0403f3643910b0403a8879430a0403a6879620a0403e9432760b0403e73eb432650b0403e9431650b0403bc421650b0403e5431620b0403bf3e3432610b0403e1431610b0403bf436520a0403bd436510a0403bb436210a04033eedba7690402e8dcba76904033533aedb97690403332e3ecb97690403312e2dcb976904033d334edb876904033b2bedcb8769040339eda8769040337eba876904033533eed9876904033333c23bdc9876904033133adb9876904032f338ea9876904032d336 0x14a1c8db73a04047fc8da73a0404adc5da73a0404b7c4da73a040479c8d973a0404a7c5d973a0404b1c4d973a04046dcad873a0404a1c5d873a0404abc4d873a04047dc5da63a0402fd465cad763a040469c8da53a04046fc7d953a04046dc7d853a04043fc9d753a040461c8d753a040467c7da43a04046dc5da43a040463c7d943a040469c5d943a04043fc7d843a040465c5d843a040433c8d743a040461c5d743a04042fc8d543a0401efb9c983a0402bda4b763a040526987a63b040524987a43b04056b64a953a040520879543a0404ecdb6ea2b0404eadbae62b040425c73db2b04053d437c43db2b0403f5c95da2b0403ffc73d92b040537431c43d92b04043bc3da92a040439c3db82a040437c3da82a040435c3d982a0403fbc5da72a040431c3da72a0403f7c5d972a04042dc3d972a04042bc3d872a040429c3da62a040427c3d962a040425c3d862a040423c3d762a040421c3da52a0403ffc3d952a0403fdc3d852a0403b3c8d752a0403f9c3d752a0404f1943ba2b0404ef743ba2b0404ed4f1643ba2b0404eba43b92b0404e94ed643b92b0404e7a43b82b0404e5a43b62b0404e3743b62b0404e1543b62b0404bf943b52b0404bd4e1643b52b0404bb43ba62a0404b943b762a0404b743b952a0404b0863a92b0404b3843a92b0404b1743a92b0404af4b3643a92b0404ad))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x15e1c7d965a0406ab876b95b0406a9876a95b0406b0987a65b0406a56ae876985b04067adb8ea4b040678db7ea4b040676dbae64b040674db9e64b040672db7e64b040670db5e64b04066edbe974a04066cdbe964a04047dbae864a04057dc87da4b040678987da4b040579c85da4b04057fc75da4b0405eccbad64b0405eacb9d64b0405e8cb8d64b0405e6cb7d64b040567ca7d64b0405e2cb5d64b040569c85d64b04056fc75d64b04053fca9d54b04056bc7dba4a040571c5dba4a040567c7db94a040565c7da94a04056bc5da94a040561c7db84a04053fc7da84a040565c5da84a0405aacbd984a040561c5d984a04053fc5db74a040529c9da74a04052bc8da74a040539c5da74a04057ecbd974a0404ffcad974a040523c8d974a040531c5d974a040576cbd874a0404f7cad874a04052bc5d874a040521c7db64a040527c5db64a04056ccbda64a0404fbc7da64a040521c5da64a0404e9cad964a0404f5c7d964a0404fbc5d964a0403e7560cbd864a0403e54e1cad864a0403e34edc7d864a0404e3c8db54a0404e9c7da54a0404b9cad954a0404b9c9d754a0404bbc8d754a0405b6987a64b0405b4879754a0405fb64f983a0404bbc7da93a0404edc4da93a0404b7c7db83a0404bdc5db83a0404b3c7da83a0404b9c5da83a0404e3c4da83a0404b5c5d983a0404bfc4d983a040 0x101bb7236e9e8101fa2636e9e8101b8f2b6e1e8101cfb2f6a1e8101eaf65ff9ac101ea725ff9ac101ed721ff9ac101ecdef261ff9ac101e8fa5fe9ac1001822c8fed6a04072fcbaed6b0407abc87ed6b0407a97b2987eb6b04077edb9ea6b04077cdb8ea6b040725cb8ea6b040778db7ea6b040721cb7ea6b04076fd97ea6b04076db97ea6b040779d87ea6b0407777a0987ea6b0407756a1c87db6b04077377c987db6b0406f4cbada6b0406f2cb9da6b0406f0cb7da6b04073d673c97da6b040769675c87da6b040767770987da6b040679c7dba6a040677c7db96a04076176a987ba6b04073f768987a76b040734db8ea5b040732dbae95b040730db8e95b0406b9cb8e95b04072cdb6e95b040733876e95b040728dbae65b040726db9e65b040724db7e65b040722dbea95a04063dc76db5b040727876db5b0406a8cb8da5b0406a6cbad95b0406a4cb8d95b0406a2cb7d95b040623ca7d95b040621ca6d95b040625c86d95b04062bc76d95b0406f5876d95b040676cbad65b040674cb9d65b040672cb8d65b040670cb7d65b0405f7c87d65b0405f5c8dba5a0405f3c8db95a0405f9c7db95a0405efc8da95a040664cbda85a040662cbd985a0405e9c8db75a0405e7c8da75a04063ccbd975a0405e3c8d975a040638cbd875a0405e7c7db65a040634cbda65a0405bbc8da65a040) (cond (Nat.blt j 8) 0x1191bdd4e98ac10b9743804214c8201d97e64b05d9403bb698864152b537621a04214c420101e895b803f6a50100dcb910418285640fd9848059954e41833000005f05d81ac9ac1ab002150c411ef0fda658042e5d5201008753607b6988241d97e65b0421cc82010fd9738065ce98ac1019d800001fc1061a96cd6c7b69d9641483f69d201183f2e9e015620761e00ba8648043f6a1e01eda8659040060d8b56634f5e046e01da418357ef76d00dcba1043f6ea6010fdba38043f6e92010fdba78054c803f2e901000006f04000013c1009765305688186b0fcb988054ec5567a76b95b043f29d2015b3a7b964a0518005f376157b7676e74bd5b767b060d1141200fcb84040372e0414f953b7e556b0d8a471882a1279667d86e95b04026100b87420450fcb74804cc5095694063a5ec28c40029d0c014e34e10fca43807b6544241389c51950bc29d842012e4ed86109043f28c601a3b861a0406325e46306b84ae00a76340429cc820100a7644055a5cd54f569418220fc8648043f21d2010fc8738044a17d909029d0c201ed95209052c807f4dbaed9b0407f2dbaeb9b040061b32ffb628100186acafed8a0407ecdbae98b040776cbad98b040774cbdb98a0406f5cadb98a040061832ffb5e8100183ecafed7a040060f327fb5e8101efb6eba5ec101d9f2faa1e8101d9b2eb65ec1 (cond (Nat.blt j 9) 0x5000a76470402a5d0410ba7428042e9d0e010e1072073577da7ed6b05ae1c89d242c57a88e018b85f407e726169d2c10a01c2e550e010075430041fc2a019655298ac1065085421805085d82c101ced4c42c82bc05ee143a0798ba74a0405ec0bc0b30e30be5b80fcba9804d0a83003f2e5010e40fc9838043f2612010fc9858046e662e9d6817a26aa66c5f616c0714e42726f298b743a04c2af2b522598ba43a0403f2dd0198ba54a055a93881d41bc1ccae83f1d4e0101fe82c029c00000fc15e300fea940418b26f80fe9648042d02bd6a578c1dd99c1e81e0187f5bb00ed967041903f660e016e700d654504e00a76570402e9d4810ba7538043fa9d6010fda758041d03f2dd6016b8eda74290769f992c16742a2762742dd0c6010b7421804195f8a60e98ac108321080407e75b3067068061bd6ac1a5ab5684187b06a07d1802150cc16fa6f86f406523806c543620b04021d518106d08743080456af01f896b818818c186a5a6415f01e018785a200fda8404187b6e1061d4e0fda648045c05a9ce1ae04f03f65d2016ab0c87438061ee592810fcb878043f6e1e011e5061942e150e0113aa985429043f61d6010fd8738057ed8dc1d508601073210805ebc05780fd98580588c18676ad63b00da65306616992c1985a63b048882150c6010875438065d6992c10fd9758042e5d4e01 0x4a104c8f989883f2d0e0143b761a040060dd8c5c8d5dc3ac2b10cc1892ac314c82014254e98ac166f2bb00b9530042e1d52010fcb538056d8ba03d4280062b067982e819e206e0c832080439402e10d0100c843407a98842410a033d3ab56d2028a16e9d2816622b007e0a007d07b019b44a8d2f93f30b42ad3376f7064ec3a82e1d0e0100874320438c8d598c32610e0172c1690fcb838043f2e160144e5620ba141fc5883f2602010a12390a30a60a498a620a043c418223365665ee060d02902cc3cc3e4cf9d4ed8ac10a5003f20ca013e90087434043fc029951412ed064bd8d4cb43ce16e50e81974a62b043f214e0108742180420f12b94230eb1230ea121060e407ec061b82bc06fd0fd6e10b198ba64a0616e98e810e61330ee0e762d0e9018e002e60c8106f00cb983041b40771598841dc3faa62010fc06595fe1eb1ba1ab0029d94c100eda9705ad18f17b05c9981490af03f802e990810fea6480402ea1c010ba8748043f13e83f2d920100eda67042adcd0691ce1998be81a83f2dce0100cb7660402e18d010fc74380402e9cc812630b8320804cb93d02e10c2010b84318057b17a97804b04e5cea5468183a952a0431cc42013b501cf019201f40ec0620f86780658c5803d83f2e8e010fcba48043f00060dc3b4391f0f40ba7bb7716a76230ef0b70fda948043f6a56015e7)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x10019286ee0ef1be0f206c06a6ba06b0ba1ab25bb0ae819b000eda65041821eda65490469c3f6e62017f73771222bd1323b50fc98280448848c49018a6060f1dc0caa62e90a8112612812417313b6315e913c176421a60b05d5298ac10f701b986d839c3a819018818c2c868c19ba06080195ba84a4199dc019b46b2064a84adfc8ec154d1b029821d0c6013717eb3de9c71710b5431804f16e3b83f20fe00fcb5205f8c03f2e58100fb955042f802e614013ae0790018296210ba7548041ab69fd96c16b50fcb8480402ea10010c3210c6013f63ee0ec5b86ae7601b42ac016d612e98e8173e01094a843150c6010c87548057dc06b80f7066a1fb85c4415f98a9862701ae0608882781607b485b964a042c01b0e8400b30b638f1a2401f85bc19a67ec45ad83d52063d83ddef8df03e4d00ba64504036990c106189f897e8a889e83fa9960126b265060bc6a5ff43fa616010fe9848049c5eb4412a12b12c12d37b2f1065c402e10c8112d266484b908b63fa9a8112f12e765729131130062fc0061a019787b27b053c00c874404f846b43210c201388f10edd82810029c2a803f6e98100fcba2045d003f6e90106f160065ddef4025951416a60e50fe96580418e50e67ad36b0e80fea958043faa52017297f3060f4196d66b0707c02e9900132a0fdb6480517a35fd437621a04182253a1a0 0x4ba8df819fed87ea4b044c4942917712f1a600b87300402e1d40175b863a0418fc0698cf881d4c82010fc730806a614ca41062854b46d3617a92c10018e31a200b74240419640c32108042dc842015aa062c801f5068f9ebdcdffaa196415fe3b60ea8748049e51dc183316912400186612b6f87419e11fa7b6bf2da81060d4216b1f1068e818ed06285ef5e85eadccc8fdb8c9a4ecc7d43ec3f07dd7d46a018312a17633f71670ff1201211221233651244315f71251266f16ef6e523123e1271281294bd007e1c060d0fc9b5403fa9941060c419bedafdb6a05fa0183a1e3067d1ec12b1b00e654504ec570679dc9dbd4ca446671370b16fd22406a06b00a9847041b03f210e0143f060a42ddf01c806fd73ae067c018361af12f1b01b214026151c142f3750fc54380403f2d50101bf1f814d018324a47a8061c818bc48182a00a984505ff491a737100b9852042a42d5bd0fa82c402e1cd010f70f86b3431760b041fd0dd842810f41afeda6109045a98f92c94ee1c6810c531080400678c18291b228e8468868dbcc9060844f1dfc1869062cc03b698c10f56e200985420432150e010085434045f402a6154136c1a50a41a407867007507e0019296ef1bf0dfec6b04d8cbc437b3b90608c3c1af46a851262e11849c4a04a418ab06185dd4712c12e12a1791616375ef16217c2090ff) (cond (Nat.blt j 13) 0x1065b1d984dc192272e06c841b2326b7b4067a838818ba1f53f40bb16e43a3a27b62a077a060e01a7c067c8f6ac274188801aff1a913d22100853230432610a0100b85340403214d815701bb1be13d3fa0e01ba77a1b9146f06dc067f2661694357ad060cc7bc03f6e5017aa7780cb9838045c402e5d581cbfea9a043f6e0e0107e77a062b84c002e1d50153b872a05b9088db1af22c3aa43c3f61b10cb5428040069b818a623d7a6066f02d018ac1e73e606188dd1ea09c9db0032e9d01060a48d418252610b762180448cdc02e98c601cb7fe6b042c9db056be1ae12823c4b8772975a63b043883f6e120184b753a04005431080438bf98c4241317620a052cf65f98ec10b973180407fc00c5434054ad1fc78c1871fea6209043a50dd88281008ac4b8fe9fe018e2064b0ce0cd12f12e02e0fc07ac2e98d8032d0c810746af00c54360432d50e01076b5da64a054edd86810fdb5380407f1068d4187b061e4187733132d3231e400cb876058b8186ccbfe98a043f6d0e012e642000187f066841d803fae9810bf00fdba205800dba6304cb0ca8cc8a808e88b1cd0c9141a2068d01a2e7ea061e8600b9642043fad9201068c0186a0c9c06ec8f4186423e00b9742041a212613236250e347d4a72f71001f91a3068c018760b9640804182906e7f14e11b9069e01935fea6409046e46e8182c (cond (Nat.blt j 14) 0x1112c92da16e90a8185ba43a0527641431be1351e00019ab0649414c84201376ed62109041a2b0c97438065d358ac11bb01fd81ae42b37fe2e81ad14a8ca90fa0187a3ea7e222a6f40cb74380419af1802150d8122f1019ec2a72a50cb753804186f12d1888c9946e003e4061d8193e6f23f423101fc4f95fe4b8def43261520122b3e2061d01960066a81abe2ad4a40ec4a83f222f543a60b049f09f44a47fc226122c06cf1cdc4a098807ee0c98308048940214c081c9fdb7a05d4e982c10c975380407e83bc7f02ba7b47ee06890a941a82881ec3f018f422f4b842e487c85f45f81ae47be17f06d0652818f22c8dcc272241aaa068b03fa6369d6813b922398b754a0419a2064e03260c601754a61b060edd0681085410805d06982c101f805d5ed83f6e160185b743a0432614e01267683e49e85f51a5f8c19f906aadeec37ad26f109c49cc6543621b040503c48847dc027717a46606aa01aa426c1a417c26e22c17e0c1b37065b99508424122c0099439c9990d007bd067cc3ac18e34a73ab7bf2a97a36528418790e42741774637bb06184192b065d41aa506cb01b2a062f5cdc8069e5e9ded580cb97480402e5d181209ed156f57d0af2271e72280651e64b90b9421805ab96e82e50c601d94e62b044dff988424101ec03f6e5e010e5069ece85e94183559ab43d43dc78c59807ae 0x107f741b3a06680186a32300e9642041a3d065bcaa819712ac14418021d500108197613e2ee0e07403f53ef785001bb732622100bf818e14ed4a9066bcaf89bc0065f818683321418e4432176060c01e5706cd0197a0c1974065c90a8fc8fb06b1b75b964a040065a01864069e8186206cb0bec51380ba1c2a7b65cca410658c298ae8ad4acd09cbfc0060e81d4186432e06cc019762f906e8c186006ca81ba506e8496724e82003a59001068cc196500ea6420403aa50812fd1337332ff0b50cb97380418280b116e27e2f42e0009843104198b841882150c2010018352f206df0029949414e006de4183206d241e0af821e91ea2ac060a9f0b116a07b060900060cc1dc590bc04bc183b3254e706df109dffc18bd067c5fadcc4b9802e9d0810cba748046ec3f6dd2010a14364340cb754804032dd50100b953205dbc38c39939c0065a8182c06dd5989c881b2200a86230419032dd9201060b819e806be0021d4c012b40af68ac51f5d9c2882fc182b7f94e312e0cb98580402e5d4810e00690a30fdb75805ff0ee0032e1c011ba12b0a417d7bd2201ae0b40018243f8060b0bd9fc0182a069801af22e106b981a6e069a01d84e8fc01af03f6138064e04e5fe819be065d018a84b00ab06600ba8420402ea14816fe1b923672027a38d2ac0c985180432614a0106423a85a621a0614e98ac1))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x40067ac192506bc418f1007654704ff018bc1ef00a76510400679819e8066c8dc8f064881aee063b81a6e061901920064f81bbb0dba6480432e9920127887ba64a041b65064a418b13e5cbafe9b04fd88a8c994c0dc818be0ba873804dcddc402e1910127c3fc27f07b00b76530418e14a1409f435ab77127f061a4773a952a04a845636001a65060ec193500c74340431d0c2010c732080418647b4fe95209040066c9db83f6e9a01063f40066d819b813833706db81968061f802195141066cca06ebc19a1064bd7fc197906ed81a73066bc19ad066ad1ad18d0d46bd09432e592012f60f42f8065a81b3c4261605280cb8638049bc02e195011661eb27313200b76440549c4c81aa34c3f6dce015325fc1e00075436044f003fa594106df53f84f819ee065f019e01602722f366cd85e64b040066b81b60061e03faea601061acd841b63066a4cb04b42a01981b14063cd184694183f285ad49402e5900113106d83597992c134508b10197f00187433e063c0187206aa0ca4be46e1e436472064b8c89d0b174ba63a0469c032722a061c01aa6063d01b387ac2f817917a2f62fa4ee2ff0019a7061c4cece063b50ec5fc18390a206006cf419a3061b418f306cdc67ab1c197b2f385ba64a041842a8390183e0f91620649bfa9886411fc0eb1ec065b43c0006690186e3382c18ea43817c (cond (Nat.blt j 17) 0x50a829d8c6010730688cff98f43fadd20148407e316520a0429cc4201180066ac1827b76e95b06e9ba56c17290feba48040fe952190403a549410652108041874fe9210904310c420106189af801ab07432f3b506684196706594196322330b065e55d432e1d2013ef1a80bd064a9098193662e00ba953055d4af802a1d08142842a0ba3be0dbf818b00ca4308040066e0193e065887f8197457000ba87605094ee8f88329d8e01064f81b2a06aa818a0065e81bf506af0fec025480c152306abd89ddf53ec9a41a5fcd38c03290d012510019ff064bc2360064f47e418b3064e5fd5ff469c2d0192106f85eac31a017f57f06494006f9819fe3bb064f07e018f4064e01bf3067a995033f6105f832e19201063e4d855a4cfc196d7fd001be4067f8ee418f23f03bd3bb7fc065b00067f419af064850acec819e7064e47d41a37061841aa3061e419735018a53cfb4fb8873b652a0402dd9441a3b652a041a402dd51012028c8420106e81ab81878d76e95b04ca9d7ed001bbc067d819a8069f018723e63e706780fa029d0c601068bc187f065ac187d3b0064c47b418e906fa0617933523b3374b506dec18ef6ffa54424106481fa1fb029d886016a10609c328c8201a3b862a0407ee06191606ac92c1fd88d8006ed4ea818e3063c4eb0329d0e01069c0eb4183e0030cba76804e8c9f018bc 0x403aea1410a843080419ba069a82859c81a740ee001aa7067fcb0ab183bc1931071f019a30679470610feba880419bc1019f64ae0ca87080432a1d201063f01a70069883a99a00068dd7bd1892f42880067803fae6201071d803ae54c1b86e95b057ac3fae1e01001a31066e41ba506c9418fb066ec19f506ae41c70071c90a41d41bf306547b4a35819ef067c57ad50649c192906cdd1d81f43941b6957d57306cac1b2d46200c76340418326b80e33460feba38041b157f543a46607c07a0accafeb7a068edd4a810685710cb7638040069e42bd4ec01d95141071f419ee071ac1982c0186a0ca75180432e90e0143fcafe87a057deeba55281e86f95b041a79001a70069c81c6500865470419ab3fb0eba648042ac1bee06ba91c8ff82ea152013ff852a90b052a1cee14a811260feb7380590019fd069a41a6b3f50669d100cba910419bc5b6070f419660a906006ef919819a406dc09071dcca0f0feba78041be7184ed9532905598031d91010ab068c4bf01811a43e40069916c819a0070e5d8a12a54e810a04673f32fa3f5068bd8bc2a40067d81a640ba764804bcc01d94d41071bc19b807800ba86104f0f3fe9532904299174a953a0418a50a30743108059e88067a82a18c601001a3c067b9206ec10e01968065e0032e6101066ad0fc18f5064fc19b178fe11a4029d9001430)) (cond (Nat.blt j 19) 0x106e9a0ee90a8123b324060acebe5d2e8ac1d74e62b047c94cc006ff94ca106c1447001d2b76c072d0365d0e0130e9c418506fecf0019e4228074a5da81cb20eb9858046f01ca3066dd1d51dce94a538742a040314c9010c5321804a06fd8057d065fc1bad0668c1be35b1107a73b62b054c19c81b783fb431a60b04006fc819241463f9060c19c29cad86c152d001d237f0062c01ca87a24a00873218041bef08721080431484201972a61b04182e0019bb06fc41cfa073f90fd1800321510146c62c18000d9752075d7992c100ed975040460753a61b05184adc1970003841c3f475069841a270688c1a403aea4415403faa541dbfe98a044976ebfa6c12650c1fc18018c19fb068d7ae5482414ec065b8180184193c06ac01aa212a6a8001ae306b9419fd00fe984043fa192010db86480419fc06fa01a38072d51b1162e0fea87805200eba870403aa19c1eba8659041a6c067b81ab20ca8648042842d13d72bfa628106a98329d920100fca74043f2992013693745b36774b0ed95219041a700a2063f8290c4201001ab6069a01ab40750738df072ec1a2c4600ac602e1300fe955041d83ec2981ab7064f429948201063e8cba9e54b07aea54a410a94308057f41a6b15eb432ea1e010dba87804d9019a100fdba5041a780f20716bc078068c07d0006aac1ca00af0669eea3a52c1 (cond (Nat.blt j 20) 0x1367087420805a071b660e886c14aa973a61b04320c42017fa060829cec86c15ab06af58ac1dc8c81cf9068b7b65d0a414ea001a376e5479068f41c7306b841d2552e075908dc021d4481741b3e06cf1b0b97418057fd7cc1a294f706bc48b945d882816261c1aba06ae032ea56015a51e9d2d8ec1001a316bf47362506fbd4a08c58075d9edd75944a31c19e9064bd460c82810ba74180432544201067ea569d06810dba958040068ac1d747fd2c8b1ae51b51f40214c8415e8068c01c6633e075bdec1191288d981838076b1b070b8ccc1c660e986c1141c3522f008310206629886810c9810804006895acd19c7075a9eacd851dc1d6e060ec18fb068ac1c6143f4740627e55f746106a0676bd06d478087310805f89ce9886815c8ad5d5adc1bbd73ba42a04cecf988b08ad5f95b09c9a01abd18d1cd6fc18f70689c1c3d06efcec0320c860106fe019e2066e01c2432976629d0e8106446e0019fe6ac4600758de902e1d0601067cdebc321d06015ba068881c3807595fb8cc01b28087410804183100c98540403254c81073a419f37af433074c48b48d43260ca013e27b27e083a640a060e98828183a741a04021cc48183a621a048c4ca1d068183ba62a041cbb067bc0190404106ef818ee6e0071801bf4a83b62b05ff47b0036a54813781f41f543d7b0a73b61b05585a876ebf9ac1 0x41d508201a654219040674073b13b8c881819b01882e588201d96ea2b04006a941e207334e706aac1ce1076c8ad9b06cbc19e7075cc1b6756753b064062ec7119141a15a46974a21b05f8826760e227d075901a7826853633242933032e001dfe06a8dcc53941b2d06aa41cbf565417620a041daf2b3614e151d886810c541080429ca801ac1b41cc018c80c106d8418b55634de0627769bacac1067815d41b2406c881b0a063117c070a07b4423eda732904c9e569cc68132800321cc60100c873404c941800eba7419048229feb2109040069d41f1c8d2dc1aff07688ae4021d4c81537620a043254c20152918a8c8066d0ab81fcbf8bf0df4fdc182c95a743a058c57953a74b21b041ca0001de8069bc46fd4b1074fc1a75072ac1a69060941af9270074073528741a058e18b01a64781b305305243018202c18a4381d8842013caa50dd1071f41e41e98fd2ec1af1060bd6fd5001a6c6fa4ae075801ba6075e49f4021d508106bd419ad2fb7bf07685fc41b6b076a01bfd06e841b7f06df4187563d63726400d9852053c98b81cbcd9fea6a0539d88c1b3b0db87580418366f806c891953b819b2071f3fa8842410b8421807613a8ac1001dbd6f24a6381981a6a072801d3242306a0694bc3a062e62207799498036988c100da625041cc019080c1068840188400100db62707b6884241))))) (cond (Nat.blt j 31) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x10a6077d01afe6f806cb0032615810c852080661698ac10c9850804d90cc4021d408185a620a054e1c8281068edd698828100da854042a80369d401075c064b04b1984a62b0421084201ed742190419254a04a10e506b941c69742a61b05480006bd41de506bec1d3106bbc1b7f071a41a753a75680645677ff329067c40210c081001cb10076200041af8074b81b7c0c87208050f43f21d6010630c87518040321d481067901a300bb0c851080425a3501c2355afc00799c1b81b76095a4aad1c41ba6376073378001e66079901b7507f0758c31d882010aa06c076f81c2406fc81ba0061c031d0820106ffc1bfd06fec183b6b7c7eba6a05ad01d2c1c1a72072c0197c060b840c18c288e068c81f401d0c4812c1b89a81ba1001bfc6b806fe8180b6aa2bf0003fae941dbfea6a047dc006ff8186806fd9ab81d2606fd01df806f881bea06db01d801d0c08143a0c87308040321910106de723fa9a8126100c7536041ca16588681985a21b056075015dda911e81860060a1d994dd098db019fc240078c81c610c86208042e1882010062105041d81daa06fc15cc1df76a06a2071a01be853c2bd66406dc036e1ce015e8639ed653290444201819f63a206b2ad074999e19b94c9fe0361d0e010c5430804d9002711c1b67074210804000c875404321d4e010c8530805a015a01b29737 0x1008540204021d04815fc0f10ee0f384a620a04187b001b7006fe9c12406dd81dac07e73a070c819a60729018f672e06de01e3e62d072f01ab23b532d4fc28e841b662d7ed812e12f13213307680916d084310804250c42012a1626973a21b041c6d064dd890473f06fcc1bf10636bf94a753a044d369f996c1064bc006fd189c036e6001201dad06cf55ec007b8c1b6851894eb41d9cc81c7c063b81bf206aa8c94de421d50601541620b04e5bc07b943a0c941b6c076881c2807a9c1e34531620b04fc421d4c6013ea62406ce0573675ba63a0432e6120163c33407189aa12efb5d4ca4106394006d801b6806f981be459acae9d4ca410ca754806629d528106fd40326110194a731a0432504201001eb206ce57d81ea0583e41e2906cfc1d7506ccc4cd91340084100040210810107aa16a4dacdcc588c6148281063b89a4007ab81b3506cec1d710636ff469071857c81e7c4821d482010f472806cf01bbe078897a81fd04ef975a62b053b4e00c985204182806ae1208542080421484201201ce4069c969968c325d52015a1679363ed75219040214c001062bc2ec3250c2010689832ea520106be41c7d575752a61b04006ca41c7d5b6008543205509d86c14be40f001ea1079fc1b2606cb01d6251bc16f02e988201067ec1c01cad0e5070e418ab0e90738d45e2079b0019480c1) (cond (Nat.blt j 24) 0x10754318041d50c20163d0788049003b6e841077a41b2506d9dfa45bd9cc4d01db9653ba1b04183a0f6174135067e01b7006cd20e58868100b62040432e1c2010c87108044f21ced82c1007310004006ecc385df41ce7064e4c1023f716517d193bd2f81b73001f2b0e077c0739819380c6d81ba811e901a81df606ee01dee070f01f8598b17117506363f071d05c81ea063c63d0a23fb63e36922306dc999c1ba6ed75429050ac19af176178009070e81f01858f44c02f9de81ce412f12c3ef63a001baf202f5de41ce3064d433f3161179538741a053a92e41b6e001f2606eb5e63a0bb76b072ec6070c5bfe9d6d92c106ed01c320cba938041c3507712b16b775072fc193116f06ec41de7071b58d58d8b6370608c1b6b6605f998a753a04f00c983404f001f2106ea1200a9843041c31073618d049d9901eee0065213045982d1dc01cba064b05a81bac077881c68066f1d901cb477a06eb81e74069f95855a068165601a106f1250c97418045c5c85bbc1b79072bc7d432e602012e616d92c10098505043215060107162d0085100052e81b6016d0ba751805fdc5f001d4c5c106da97b4197a0dba938064e9d06810c9310804006de9d901a4ef84b14e1886813f04a4179318620a04ed0006ddc1c21063218903dd51d882810a4760072a818fc079981b7c076c81b700c984080432610601 (cond (Nat.blt j 25) 0x53daa6148641072f41aab06ab4b4f2061c41ee77af16f6a101afc18ae064070a01e3e07d8c307d841cf6101f690617ec072881d7063067f5e2074e1fd01ef6074f1a8c1830081f3c47c21f99a8006be062b418c1c27078f41f6200a6535041f3f073d003695141075b5a80182d52e5bf074c41d3507bcc1d3957e071f4a062941f6679fac1e632cc35fb41901bab077f41f2c071fc1df94eb4ed063078b5adc198187f13b073c5fa58b59f01db1072c48a65420905a8c1e32075210805a8d9c13bc1cb7839542a0432e1ce01d95ea4b059e01aa27a6952ba1b041865001c786b5062916e01df24e407ce402994cc1074a41d2d07bac1d31576071d41d650c7543804187c06ff01e3207cf557e2078eb67ae9a81000002f04031d95017e1601b7f077c41f204e15c1e216ab68187312ffea5329059cdfa036150e0100ed965044f41b3a075b8ded9620905ee57f59b05984fe994842411b11a8155f46d60e548681068cc32550e0114183a77866a83b962a044dc197b07294db80172067e81a26d54ea2b06552e8ac100ed855041eed060d41e3387db54a05dc952e58a81001f3f07cf5a841eb8073f958c1bea078801f2507cac1c6e1661a40e10fb481ef1071d81c640718818700c75208052bc4ebb6994a41ba6532907a994ca4100a6543055fc1d2d061952b7b6950a416607aa7a87b07ac 0x12418b56724f923154ba62a041c30077f952e9ca81721a60b040075c5b0719c1ce9077f41829066b56a418236bc0d7910e19c17c41831159b8182122d001c3e07b078b81b7c687d01c64079e81c66073a01dfc07cb01f3256b060a8182807a886c5aec321d0a017f313b0758d9b8197b072009754504315086015a6062d5af57813c6a58842410767fe433060b003ae98c1ba62109043aea5601666001d74487b01cc1c3c079c81f2a075c01db0074f81cec066f01f7b07dcc1de8075b01d6a075a0029880c1074a4182706085ffc18fb063f41e791a91bc1761bd07ab5facc1750798c1b7f06f847f0b1ee6b37f97e14af141e690c74218060e50868130cac193353e060845b01dfb06b9c1ae3065e41a3916fd94ea2b047b000608d0a81cbb07bfd48d0e01ab506aaea5d4ca414fe27f0cb9758046901ea57e72b5fae9a812ea972ba1b07fae842410019b1076941d3f7f51b20074310041e38185f81d3c076f01e240738019c1dfa07bb9ee1f9019f8062a16cd4d54ee18a81537421a0432d4c201078ed3e54dc8428106a881daa01b881ef9074fd6901c2b079841f6607db1207cc81cb7072941ca3062c419065e5075cdfc5fbdfb41f64077fc1db7074ec1d37418cc1a41a81e6942e4f14c18ab6a2078cc1bb1441f394f37f36bd0788c1b018a5161073dc46a7009854105aa4b078e086aa))) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x41db40b5421804197b0cb531804c6302e706ab01864079d01fa04a6061e81cae079901c3e06e901b64066d89476071c9de019a4db7fe6b041b6106a9c40084312065690c6814bf2766f5274001ca807af81d2c079816a589c014c40814f1274da4e62b0656908681001c7e06df01f6e072901eba071e02ec1e6e06ef01841db07282a50b35419019a806de98d46988e402e1d101071cd9c81da9065ac19a106ddc18710749c1c6b63021ac58d98884d51db2ebf9ac14ec07b8019684eb4e9001c7b072841eb70b873d1a3612fd4e10868163e1d68c1e3807647b20966f07698186e071f81ca2074901f6800a97570499d7eb6baa56812ab071981962078d15c85fc1ee8076881eee0c910ad51c54ee9ca81070bd7f019636204e74e4069f539805b24e406dd019626aa46f001c75075fc1c7b07ac42c9cdc5f40188404157d078c81c11d4021d4881521760b041cfc0cabc1b705f70669938b69f98ac1001c706a406db9d0a982c110a9d2fdd298868143a621a047fdaa95e12a43001c6c069e81a7857726c318420a0529c0071a81b600a7078e81ba807ce81c7007a981c64060f81c7200854230615298ac1677170062e88d97fd3f81c36078901b64201972256cd0e1c8681001c6606cf01f36071b01ea207180183a071b81e24296f8321c86016760c84218045b17ec1b60065b802a151c1 0x1775097a81ca37a566a7a706aa4007eb8bed1273001cbf0fc07abc1bfd073941efb07ecc1df907eb41b02881df1769523281fb7201f7f072f5d9c193309cf1dc418a97a15e86a139a8c057407ec81df81c1f7e072f01ce600ba966041def0b90fa0738c1ef90759c1e7b0a0c01c756ee11998277f66f627662001ed4ee98a810a15819e90621e3001fae077d002e59101079dc282c6ea52607e9c1dbf0eb9648041f780f5072f81ef4568068b019bc067d81a260ea060c9de82e58860152706ec54981abd001cb60f307a981bf4079077a1d80af43ad3e81cbc07bc9aac1de2063062a81e7407e901e1de16fc567a299e018a80ba62180402e9d9414ad0db9858041ca7065fc1f75765520072c5cec1927569072079066dc19f1067841bad060b46ede523696e94896f81ab9001cb26ec4f607ba01e7007e81b8c010840c10a090bc0bc898c1abf974a61b07b5d042410c9742805fe00072b43a81e7d06fac1c01dbf7372b40e2072cc1ee906f76f064105f05181a1b9d3c5a881db907b8c1f7d0729c1f7b67166f0731c19b1066dc19a106e9c1ba96641b55032136372ee23f092d88f41abb7f7060a4180b953f40072b01cb207ba03a41bc1dbe736079f01bea2b30e106e76e063072066c01ba607b893c01f7c0729819b606ea198c6d130c9531804032a604117900ca8560432950e0106367d) (cond (Nat.blt j 29) 0x41ff4074a81f60073f818f8079e01ca4070897d94ac1b745271c3260860106dd41d210638c1fe507dcccd8036e54816ac95ba74a04ac01ced7436ea160107c92a0ad86c1001cfe079c81c7e5f006df01d2407ce8626d00c854605895899b0c82108050e08428100c842405ac48880073e41fe9073fc1f35073cc1e6d071e54813f0196b0fda85805dadda94b17a81b7606fd81bee361063b01d20068881a2e06fd3f69c86412245ff6205542a60f16a10a12ec0738c0181da00e160aa84cc1ee6070d01cfc07cc81cfa073f81e6a7b80638818e0062e81f3a773141e285a77a006991ce53bc9959a418e85fe06283ae988241a62b61b0529bfad84241001e66071c97901fe0077e04bc1ee2070c018a8068c0626107d905062b01e7606db800bc4c4b81ee1070bdeb81fe5078ad9c01cf5073e41e6507efda0db96580403aea50107ebc6062e5db01df5071bd7841b6d1168018a5068b48f90dc8428185d974a041e7107cfc1b690629c0229dbfea9a04ffc0073a81fbe07891307ea81ce8073c8e07f882d4c12707ae81c280e62a0073c01f26078f81fb8077f9eb1dd1de002a588c14ea52d064f5de55fc2a0150842011ea5d086417790719d6e53b81b3953b962a043814dd84281538210a057b660a986c1001ce807bf83fde901fb6077f0b07e881fba07ec028353210b97428053a01e71 (cond (Nat.blt j 30) 0x1064a16894fcd941c343a7075901f7a0a0b0766707d89015256507bb81ca61018b0768067c830af7f0074c94dc193077b07be0d9c1af857e6e7328410a040074f16814f4bbcbb8dd40075841f77064bc1d630749ce84cc0badea9306ebcbb8e940074e9bc1bc498898c4d8b9c192e075881eae379532761b049918add8c1bab074941dccb81d9b8cba00074e1bb9bbc98098489dbb41d3000cb85605ed04cd5ecb90cf8192b074fc1eab0a0941cf90737fb2e61317fd08dd9b841f4c941d2507aa5d84988007de85cc18f407c901d3c07dc94f5afc1ee606bc01afe7ea3387e87a5074a81af852f0cde4192807a9818a8005c9ec818f307c8dba81d2b1312e2076fcba41d3b07dc41ea907ff41d331ed07e9419273680c1cf70717f92e46bf2e553c53b6be7a406bddcca986c137707a9018a6001d39074c41fa33666e8074a4607ef4036e4c811ea7af063c01c2807cd836245392daf260ad86c12e006e001d306e66e7074d81f6c7ad063e98e6612986c1063b41f336e407494036e61c1074b01f7e34d847981ffe074a01ebe368071d83254ca0195ba43a04af2576a0e81066fddea0ca986c1061f0cce9d2d86c136e2bc001d2818032609017a4063941f2b074b41f63063c58c1af5af88bc8c01ff70748418fb06ddc0324c801224cad86c152c36452823019cbc1cf1001d241202b1139 0x42868063b1af48c01aae06ab04dc28eb2a27ec7315b6072e89a04a4365d5201438521a048bc3250c601065a41c7107cc4036a5081752a60b041ff5260075cd2a01b31001d74075e81fb01b13c193e060d81c7245695a941f320a39de95e91e8c2862079e85c01968077f818217f5060809b5e8436550e010075427044dd7c1bdd9e5ca402e5d5011200759c1d610c1d3d7a5229201fb500ed95504007aac1d6f060b13dcc7f04fa0a1b46b0a064b41f3d16b7fc219f819e50e607ec41d77061847cc19b90eba54b62b056f839e62950e81ca5e62b047924e9486811f1001d6a07a9818274f21dfad3d42868075c01fa614193467eed65429055e99e8698182b778776066ac192707cdc595fd9d52d8ac1677066f81f7e5e267e7ba0e43695b806de355398ac1003162077c1ac8ae41ca86750058427bc077fdc9028ba001e341601a107cd01d6a07e802838079f8be81ca218021d4d01077f41b7b06de428b80075323041e360a2adc841a26068901a28068a84b8287806ba01fa627407ee81e6207cf01ef4079e01e746eb4e5517320a05f9d7c4bd81b6b4e242227507dd4192f27a2a7859421a041f2806fd01aa827c2fa078c84bc1b6606fc01a60063b1ef8be42824067c0bf0bec0074fc5f01f2f071f44a82841a828a47e922e3665605a377907ecdc7bc0818e72c0074f9bd1bd5eec18fc)))) (cond (Nat.blt j 36) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x4a9c197407ca9aa024c842012e4e950a812509d8428107eddd4ad86c1a52b61b041a27070dc4b7697992c107ae80076bc1db507fac7b01a81979061c41ac1b06ac19a3076dc1f6d07f9523dd98adce060f087b93b100a7545041d7a2265ea2320c93218064e9d4a8193a742a044e9ef1eed509d82c1160708c24e988681001da80a1d818c197207af06907060d418360656b77ff2dcf41d7e07ef96e41dae07f901e6a060cc214c8601065941eb51e4061a4507ee5fd819ff1fc060e018f9060dc1d7b088fd8841feb7f93f53a806e940076981fb8068e8197807d81afdd52982c16bd218540a0428800606b217f060c01da907efc781e065b418657fa7b37676bd7f1067ec0076881da807ef86fdd065b01864785008743005ce0aa45f5e7f8736075ddaf41fb7064fc1f6f078ac286f060f828fe07bb41ce3071857997a4676513ea74b62b05d881abc06bf018f2060c96bc1d74075c08e17e9ad81fe47f2dbfe65a04fc0e817bc1bab3b7001d7e6d6bc1da407ee86ed9065a0186027e17a065c81da6078a01f3c060ec28f17af071f0b07ba81ce0141d6a0dba948041c770c709cd01cbd184b00076881fb81b95c1966060f8980a908c84e41ab0001d7b076841fb726006ab48fc8c40075e85d81e241c1cbc726075c0183707b981da007ed86dd506590183c071e01f380a3b5ead75ab27a 0x41be30db9828040320c9011290f0001df00a09889c29419b4062b029c798187711be4b07de818390698828b807bf81878061e81dbe0c183c6f307ce81dac75ba64a05de01a3f06f9c28af439001de83f16623819ba62507ce002028b50a2066c41efb1e3061d018750a46f6641ded0a08c89018a9060e97b81839081ef1060d87068fc1f37061e019b9061dd9841db9001de6077b028222230a1066c018a8601839060e1ff800c840811828b307be47841872061cc288af9be419a300edb61057d403fad9410658c1961064fd3dc1b6d6e15fb474da7f64b050b80077841de707ff47f81f019ab0628d3060d018337f95e86b30828af07bd46f4186e061bc1f9bc17c8b84ac81830068e418722b85f9071bc192b431001de01bc07d061858f81db62b97770a2b81ec19aa07bd18a56ad25f1077981ffc1fd06288b80ac4187d6f407bb018276f1066d01f34101dac7ea7f407581ba09e018336b26e90a0901832952a61b058e418250719c1a21064e5fb01ee9d95e64b04007cc48074f423bf001dbc1c1de42600791b8381de207fe07e41dc19a6061f8ad0ab0ad5dcc186907cc01f7a2343e5328541a05505d82c109b8c1d7c2044000ab932a61b041f0324c8201001db607bc81cdb941a20076f88e818a81b20618c9061cd4f818375610a2d08076f01ff21f30710668018782ae2a65e72b6) (cond (Nat.blt j 34) 0x172907dc08067c81ce632d2b80cb4308041eff06cac0077f81ea8201d60067c82077a9d847e9ea81df407890283a23b0b9067a018e0070062ec1fb2061c418706f00bb62f2fe2ef073d119c28ec4692f5071e01d3e7b562d2b66780a1881df2060c00077f41e230a0e48e82e019e7062fc1bc18ba1c1fb1061c0186f6316ef07da41cf3466066ec1feb1f9065bc3a75b62b04ac81d3c071c8ca518840a0800077ec1e210a0dc8e02d819e5062f41e2307f073d428eb077d41b418b8141faf6ed071ac1ea5074f41f67066e4029d51012be0a07b12ef073d950d842c10ff0dba848041ffc0fa001f33077dc1a42d18a01dfd0a0cc2c819e107ae418a272b07c8c8d019b507f941f25062e41f2b1f3062d15fc1dff0a39418a4061e1c99980bbd68818270a3d5806ba44063a4196926c069bc329d4e01061941fee07c81eec18a9065c05c818687b2060f2636dd681001df4547c02c41875672077a828e20af066f81f280628418a206281c8c1998941dfa0a0c08c418b62f42e507ad8187f381fa40618c1aa8069b05466062b0ca14c681076dcff1bf01d3b2ea060c02e5d4a012aa0779828360cb9828050fc4bc1c7d0f6002b5bfc1df60a0b11281fa0060fc1a681ec061f4029d504106006a8c28bd0aa066e41f23061f41848b018b1087532804187e077881dbe1c1860141d36532a61b04182a (cond (Nat.blt j 35) 0x10a3881ef8075a0f52507a982e990201067b4186807df5a8419625655f1066b4282b4a6241df9078c485f65f7061b930c73218041874078f018b2077881daa851a90b057b8025440c14e65a074b851a04efeb9109041971069b3f69442415af49d841e2d50f001b01801faa06b06307eb01b955c2077c819ac064e87079e01af84fd079f97a81ef0075815981bba06aa93d41da4063d07ec636a001ac1b5f07ea41a819ab064e46079dc1af74fc079f4186007dd41eef074fc292b0c74318055b41bb80063101041f2d0ba63080406c1fa5066067069079cc1af30a49c19a7064d41937064d802a194c1da6e52b0769bf96c1fe52109040581fa0061062064079b81aee0a48819a2064c01932066f0183707db19c178031d042015e374ba51a041a3a00e4c1f7d79f061079ac1aeb0a3fc197f064b4192f066e4183407da59b41ee3074d41bbf00dba53048b5d2e94a81001ce00739218ae46c1521a90b041e260026c1e7f00d0a1f804429a4011076e80441df101507dc8021950010130a5dc04c1ae1012401e7a011079f40401ea400f07a940381ea600d07a9c0301ee000b07bec01d94dc100907be54980201fa000707fac018292a063fc01429340040a4d400c18eb003063e80081863001e20062f41eaa07898283c23d1fc0bb067a818e2072281fb40758818737ac061c81df6634103 0x45d01fb2005cc1a3c005cbae9d9641005c01fb6005bc1fb9005b81fbe005b41fbf005a81fee004c82831005a02832004c04c598001660a19001340a2a40164ba9621904012b5eb00586ea548641004f428ef004f828f6004981a74004f2ea548241004e029320048bb6584241004801a61003ffb64842410049261484241004a17c00127061a401260db98480401243ef003d419ab003f432a5d20100286866c0028675ad002866067d800a19d6b400fc0db98380400f50ca973804007fd18fc00f30668000f10da97180400ef0ca97180400ee523003b5290007fb031d8c601001fea6200038829800e10b732180400e60c874080400e4435002f41a2200388cf400e6622002e5f8800b8636002dc1974002925066f800ea00dba910400eb00ca9840400e600ba9630400ad1770038d7ec00bf00d96550400bd00a96550400bd079002fd88c00be062b000b000d98420400bc00a984204007f00d97420400a600a97420400a500c87460400a3060ac007fb802a19101001fec00a864204007fb1698007fac19bd002ac02595001001e90c8007de55a8007de002dd8d01001f76066d0007b00b753404007300c8724040069009532504007ef401d90481001f6d00763120400640073214040063003210004006206907007507706c07407ecc1801c41ea106c842935066d4196306594036a1c81))) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x1075e5ca4293f06b06fdc28b300213a002ae30ba0a8541ef706c0fc067e1ad0598292d0a0d49178075c419428e7062a480f654842410e607d0a5725002e01ef54c3e85902981a9ac8283300ba64404507f0ba4218042abf0ac06bb85075b46f1df41f370a95218041f2a1281bc0788369394ac100217178284194e77a12e1310bb07cd00343d02f869e186a42c107f0630aae829c69c2a6806dd019ef0a491aadde1df46c419f5124078068e81f32067f0919873d861a042aa760212c5bc079fc29ed00a07d0616a9776067b4292277b12207cc1df01e02f01c2a1af0730aae03c42941b72060982ec1dc6fcf9c6f001f966d007e1ac801ec725007d9cdc01bf7b4007c9dbc01e4ebaf98b0401e306cbc01e4daeb98a0401e2caeb98a0401e006cc001e61b2d96eb5b0401e6d86eb5b0401e7d76eb5b0401e206b9801e472c0078c1bed007881bee007841bfd007829db656c1006f81bfc006eaa1ae56c1006ec1ab6006e81c64005fc1cf1005f81cf20069a12a5ce81005f365394ac1005e41e2d006c2a52d4ac1006baa4ed4ac1006b2a4ad46c1006aaa4ec86c10068dca994681005f41f2c005c5c64c8281005fc1f61005f81f62005e01f69005dd05948281005d5aa0017807d9c017c07ea0017807ebc017707ec00176eda965904017407ebc0173176eba965904017306990017207ec40 (cond (Nat.blt j 38) 0x10ee22a0a5f45e07dc80a9fc21370f40f6545e97001bc1f02d05e43d44e44ddec029d486010ba072a436a1d2017a90ca7318042881861a73b92b07fae4824101e841a6e07ae01fe2137001a01a580750ea12b13812ae95210906e54842410b20ae6fa0aadc1e42bc29c5841de3ca8e95b043290860173a852a041f740eba7380436e90e0106fa4b852a041c3f006dc29660a40610bd7ae7651b84c0386ec1eab07a9428c4b02a7306012507edc2f0384a08296506dddd906dd2006e82884903e86b9f8c296a16516d1e40e10c841080430e276a1bc181d9be82a028f1484d01ded749310a042d400a59c1fc3dc598407412e070bdbe21258c6810a5d82943d432a592010a3b40605c428e834289cf036e9d2010161b207a0fc0f20aa882a7a103b437bb0a589bcc1bc28e60a0a7b953a04581d882e80502a780eb0aa80036e9c810b50a4e41b6b7380620b806c0709c50a5bc1fad076a43b400b30aeb42bab16413f13e0a74218050886c06b86b43881d520f70ae7360b6102a7d0a9d4036e9c010e77c1a41c240ca871804296b07ea41da50e900e0720f40b3070802968075f82c038028f40ca63180450a387b6a54a4113100ca964043981fa513e074c5c650c2810e700806d0ef0ae541ac2b3500feb55043901da616b0730a95318042a58c6016b900da87007f94c42410be0a9d361b94ec1 0x1072002c87bc1fbaa4b962a041c000b0286e17b829bc222067ec714af45a081600c1fe607fb81fec0fc0fd1f80cb431805d0acd41f7d07ee45942a7307a8c28637e6064fc00ad1b65ec0a6e888019f90c02a1d001062848d4293d0f70ba1ae0add458c1ea1077cdf91b13217617307efc1ce7007d802a1d10107f9c3d8293b1eb002a841b25e80a6d87f019f52320e317d0ca8738041fe51611600f42b60abb45c03dc1f84b8025cc4c17bf07bc01e3a0aaf048401284c1fe722b07f842c220b0802dc6cd1e02be122307a8c1dfd07f8c3a4798384584594a7ac0a8431804812e076a84eb52109042a7d0a0944a81c86e02804bdc65482811a7001f690a94318040250c48107ff41d7f1b40ca9318043d46943f8007f1bc103733001f81f4a07ee06a82b82bb807ee81eaa07ef83fc2bf946f077d04e07e83806ac7ec4bc7f87901b83ec2a2e07d981de81c4982b41b2006ddc923e1bb87a963a05cc2a2e5928100db870042a1086010abab61394ac1003e48883e001cc40811aa07fe42bf24681a31f30b90f40a89c1f3f077846907dc6f45a41d7bdb6fe5b041f3c236079f83980083c84d8e342f02af70ab941df10b50040ab8162c313d13a0bb0b80b91eb17022d072b829a007e981dba0ca43180400720aad84a42abe0600f717d17b0bc7c292222b0ab0a5f9cbc04c1802b2e487849)) (cond (Nat.blt j 40) 0x11a582b961a04798226f402c200ad806b800a89c9b432a10a011c05930f910283322a63d0b1c02a250a0dc01d084c126a1ef1641650097213041a742fd060cc2a7d0a0cc1fe907f947a8c902a711af0a1ac1ffd0135c3d920a0b1ab81fa20a0c0283666b0a0b87e09a0283416216335a14c8c6b81b869830a0c88f82b7c1ac07dd822fc060c81fe40a0802a700a1b00585ed0b07842869015401a7100a8432045e50a81bfe1bf0a19c1c3307dcc6a400f14ce6670a0a87d028301e90a0a1aa82908420120180025884c10a9d879bf65886410afac1f7723b0addc4b48f418e32615fc0a0bc1fe1a8b974a06a365928184a762a041a690acc05fc5c908c5f9e9c5a72b51b041f6500b18282007dc98fc28221ec0a0a08d82b721281e117623c5f76a21731721bf064e448c282617f341a671bb405c258ad46c1feb51090400c4e40186a80187e80147ec0107e400c9b80087d40161688ed113d1606ab1c2820203e46f584b21770ac90207fe094b116a237077984884cc2a700061c3e06c81ffb0ca8438041ffe0db9648041ff3384f86fc8bc1a6607fed1fae58842411b384a962a0459c02c4dd417b0721210ad981eaa002e05847d9313a07fe451bb07fc61ea592810a800a87320439832e9ce01002d44f47c81ff507d07fac6136068f81ff312207111886542c10a9e82a7807f8a92e54a81 (cond (Nat.blt j 41) 0x42c9e064170209063b44e42af707b94c902b770adec2a86b41ff71c9b4ae06d82bbdda6eb5b041ff20c293e063d82a7c0a190182d065906a46e8036e55410298ae46c1862a91b042b702661a5001902982b029c1da50a1f418a7071d82939072dc2af91a907fcc071e0610650aa06660299a16a06300a96420418e507af4b8802e54441952b51b043ae5520100feb950418781a507fac40abcccb4807fb48f82be50aec469ae31d8a8100dba42046a02821264071b81caf0145970a33d207d1616c4a82ae807ad8293000621020418e7061f431d842010a0d02872064d01d7aa76b51b049800381e81fc2aeca62b51b041fe500c7624041fbe17d0c721080769ba56c10afb003b69d411b400da7220400c1d81b3b005445a0014ac4010aac0102ba30051317e500a17500917700827000817900727000806c0095213040181a8025485410040681e90030671e90021320018849019818428650a0fc1fb1346ac7c462270a0f4406f07d07013e1ad13406e9c029d09016740a72108042beb0a1dc6e41fa301f7818c3224286a0283c2330a0e1ae828621ba1b906b0ad986b86bc6b0784885ef41f7207e99ce48428113b1786800ff06169c07eb081a61ec0a1c0b0a180283e437301a2c26e16d2a207e8018f44291b61630afa02ba60aca81f72268972b51b0550a0ee10a546c10db9748041f77 0x400c2071061e400cbe800c60023c1c870020be0a0a0006f3c1c81f43801ac1f078763ae5a811ae70006d06e141e8a2c2fc1ec2ec827b6188641ba86219041ef92772b81b40ae8d94018b007ffc6f8227e0a2a41ce9072a000752e31e10630afa00082c270040b806aa3c762a040082d028200030ac9400c50a4b00082d829630018419c1945cc1c02bc1b418fa0aa801831062bc1eba1ad065a018b00a89028a61be076b89c00082aaf0019819019df0ad06517106b06e13a07b982af8087e018f8062b82a7e0a19828a4060bc1966076b06ac9b82a221bc0018c1981945c41a01b1f06a0ad))))))

theorem ok : empty (outer blk 42 700 43 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 42 700 43 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v838 : CC8.value h 838 = h 3 4 6 := CC8.value_turn h 3 4 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v3038, v18]
      cases h 11 13 14 <;> cases h 0 1 2 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567, v838]
      cases h 13 14 15 <;> cases h 3 4 6 <;> decide
    · revert c8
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
