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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,false)],[(3294,true)],[(3567,false),(838,false)],[(3567,false)],[(291,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1161063210804013f05321080400be06200fedb50400bc06000fedb30400f10ba00edcb10407003fb69c101a00feda50407c03b7290101d00edca20400b000edba70400ae00edba50400e300dcba30403803fb654101300edc960404403b725010029003b6e541002e40372e541002dc0372e4c10000003fc100fed830401803b72101002c00372e0c100000037c100edc740400ab00dcb730400ac00d98730400aa00d98710400a800c98710400a600b98750400a400b98730400a200a98750400a000a987304006400edb6504007900dcb6704007700dcb630406402e618c101700b98610405402a6194101300a98630404c02e5d94101100b976104006f00d876304006d00d876104006b00c876104006900b876304006700b876104006500a87610400630600098765040061780261d8c100000033c100edb55040580372d4c1017009875504060021d95410160087653040380372d0c100f0098747040340261d14100e0087643040240261cd4100a0087633040000009f040372c8c100000007c10098727040000000f04021d89c101800b4325040580290c9410140094325040480210c94101000843210403801d0c94100c0074321040280190c9410080064323040180190c841004005432504000000af040150c8c1008007321204018014c84810040043210040000010f0400c84081 (cond (Nat.blt j 2) 0x4022ddcba219040178fed9219040176fed621904022d22a98762190401ee172fedba090401ec170fedb9090401ea16efedb609040225222c987609040223220b9876090402211fea9876090401e2166fedb509040164fed95090401fb1f898765090401bc160fedb40904013efed54090401f298743090401b613afedb209040138feda209040136fed9209040134fed62090401ae132fedb109040130fed91090401e1dcb910904012cfed61090401a6edb21090401be987210904017d986210904012b0edca980401290edca880401270edc9880401250edca780401230edc9780401210edc8780400ff0edca680400fd0edc7680400fb0edc9580400f90edc8580400f70edc7580400f50edc6580400f30edca480400f10edc9480400ef0edc8480400ed0edc7480400eb0edc6480400e90edca380400e70edc9380400e50edc8380400e30edc7380400e10edc6380400bf0edc4380400bd0edc8280400bb0edc7280400b90edc8180401ab0d832180401a90c832180401a70b832180401a50a832180401a309832180401a10d7321804017f0c7321804017d0a7321804017b08732180401790b632180401770a6321804017507632180401730c53218040171095321804016f085321804016d075321804016b06532180401690a32108040167093210804016508321080401630732108040 0x100aa3fb61524100cf2a61d524100cdf72d9524100be6a619524100ce4cda61d9524100be89fbfb6d8e4100cd4ccb261d8e4100ccccc2a61d8e4100cbaa61d4e4100cbccb261d94e4100bc09d3fb6e8a4100bb89cbfb6e4a4100bb09c3fb6d8a41009bbfb698a4100c94c8b261d8a4100c8cc82a61d8a4100b909a3fb6d4a41008a7fb2d4a4100993fb654a410098bfb614a4100bcf72dd4a4100bd2a61d4a4100bd4bca61d94a4100ad88ebfb6d0a41008e3fb690a41008dbfb650a41007cffadd0a4100ba2a61d0a41008c3fb590a4100a96a6190a4100b94b8a61d90a41008abfb550a4100afa61d50a410089bfb64ca4100aeaa61cca410088bfb58ca4100acf72d8ca41009d6a618ca4100ad4aca61d8ca4100ac261d4ca4100babee90ca4100ba3ee50ca4100b9aa610ca4100b92a5d0ca4100b88a9a61d0ca4100b83b590ca4100afbe990ca4100af2e990ca4100ae88fe6190ca4100ae3ed50ca4100adae950ca4100ad3e550ca4100acb6550ca4100ac2e550ca4100abaa550ca4100ab2e150ca4100aaa6150ca4100aa3d950ca4100a9b5950ca4100a92d950ca4100a8a9950ca41008a86bbfb6e8641008a06b3fb6e4641008986abfb6d8641009848faa61d86410088869bfb6d4641008eaa61d4641008ec8e261d94641007f0683fb6d0641007e85fbfb6c8641005f3fb688641)) (cond (Nat.blt j 4) 0x10129150dd8ac1011a61dad46c1011921d2546c10108e18e546c1011821ca546c100ffe18a546c1010fd0f21da486c1010ea1ce486c100fe618e486c1010da1e54c681010d21e588681010ca1e548681011d50c21e4c8681010c5da108681010be1dad42c100fae18e442c1011910c9d82c100fb0dc3fb6ea64100fa8dbbfb6e9a4100fa0db3fb6e1a4100f98dabfb6dda4100da3fb69da4100efcd9bfb65da4100ff4d93fb61da4100feff721da4100fe4bfffae1da4100fdcfc772e1da4100fd772a1da4100fcfeea1da4100fc4fbbf661da4100fbcfb3b661da4100fb4fab7261da4100facfa3ea61da4100fa4f9baa61da4100f9cf936a61da4100f94f8b2a61da4100f8cf82ea61da4100e90ca3fb6e564100c9bfb6a564100e80c93fb6e164100df8c8bfb6dd64100df0c83fb6d964100bfbfb69964100bf3fb65964100ae7fae5964100be3fb61964100bdbfb5d964100db7fa5d964100daf725d964100da7ee5d964100d9eea5d964100e97721d964100e8faa1d964100e872a1d964100dfeea1d964100df4debe61d964100decde3a61d964100de4ddb661d964100ddcdd3261d964100dd4dcae61d964100cd8aebfb6e924100cd0ae3fb6e524100cc8adbfb6dd24100cc0ad3fb6d924100acbfb69924100da4d9aa61d924100ca8abbfb6d524100ab3fb69524100aabfb655241 (cond (Nat.blt j 5) 0x661f592c1015fa61ed92c1015fe1dad52c1015ea61e992c1015ee1da952c1015e55da1da552c1015d261f58ec1015ca61ed8ec1015c261e98ec1015ba61e90ec1015bd5b21da54ec1015b55aa1da50ec1015a21e594e810159a1e590e81015921e550e810148e1a550e810158dda150e81015ea50f6cac1015e10f6d8a81015d990f2cac1014e261f18ac1015ca50f18ac1015c10f2d8a81015b990ee8ac1015b150ee8ac1015aa10ee4ac1015a190ee4ac10159950ee4ac1014a261ed8ac10158a50ed8ac10158210ed8ac1014f9d0ed8ac1014f190ed8ac1014e950ed8ac1013fe1dad4ac1014da10ed4ac1014d190ed4ac1014ca50ed0ac1014c10ee98a81014ba10ea4ac1014b190ea4ac1013ba61e98ac1014a250e98ac10149a10e98ac101491d0e98ac101489d0e94ac10139261e90ac1013f90ea5ca81013f10ea58a81013e90ea18a81013e10e9d8a81013d90ea14a81013d10ea10a81012da1ce58ac1011d618e58ac1013ba10e58ac1013b1d0e58ac1013a950e58ac1012bd2b21da54ac1012aa1d254ac1011a619254ac10129a1ce54ac10119618e54ac1012fa10e54ac1012f1d0e54ac1012e990e54ac1011fd1f21da50ac1011ea1ce50ac1010e618e50ac1012c90e5d4a81011d21e590a81011ca1e550a81012b150e1cac1012a950e18ac1012a10e1d4a81011b5da150a81 0x1edfba9a0405bdcbeba9a0406745f8edbf98b0405f6edaf98b0405b3ebaf98b0405f2edfba8a0405f0edfe98a0405eeedfb98a0405ecedfa98a04067dcbdb98a0405e8edfba7a04067c98fba7a0405e4edfb97a0405e2edfb87a04067698dba7a04067498cba7a0406385bcedbfa6b0405baed9fa6b0405b8ed7fa6b04062fb97fa6b04066dc87fa6b04062998fba6a04066987fba6a040667664987ed6b0405b3a7edc6a04066387eda6a04066187eba6a04063f87ed96a040637cbadb6b0405fbc97db6b040639c87db6b040637634987db6b0405f5c97da6b040633c87da6b04063162e987da6b04062f87dba6a04062d87db96a04062b87da96a040629626987cb6b040627624987ca6b04062587cba6a04062387cb96a04062187ca96a0405ff87cb86a0405fd5fa987ba6b0405fb5f8987b76b0405f95f6987a76b04053eedafb5b04053ced8fb5b0405b653aedbf95b040538ed8f95b040536ed6f95b0405b0534edbf65b040532ed9f65b0405e9876db5b0405e7876cb5b0405e5876c95b0405e3876b95b0405e1876b85b0405bc987b65b0405bd876b65b0405bb876a95b0405b6987a65b0405b75b4876985b0404fcedafb4b0405764faedbfa4b0405744f8edbf94b0404f6edaf94b0404f4ed8f94b0404b1eb5f94b04056c4f0edbf64b04056a4eeedbf54b0404eced9f54b0405a0))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x51953b52b0522f42ea22a2205829d8860100a76440429d90a010af00a874605559e2f266e6da71d002cdcf11959ad384ff56ecfa4032e5d810cb75380402dd94413b83f2576a76b95b069db256c1a76cb5b069f2e5a81dc9532905cc07f5cb55b54b51ad0958e402e544c100b9523069dad4ac100b9543069dad52c1963b52b04b843b658e010ed843804199285100a8744042a1d0a010a87438042a10c2010a843180401d908012bb437621a0432e5d201158d50dc84281a3c972a065cad46c101085942c1382a10860184db62a0406b70733bd57b4ab2ed2a76325b552c148f31b070701bdd642b50b0402d90941642b51b042a590e01317420a041d084201a96b52b042a0c4201621b50b060e588681009fc6fd7b48b4029d0d01a7cb64a04000a8434045a8db64a046e88a00731839642a046e16f802a1cd0101cd06a8b543a056ec0a7c963a06a3258e815e05b8272839542a042a1cc6015801d0c4015190ed46c10c9643806592d42c1964b52b041d9086011a8f258a815eb217640a047205a82a1c860187db42a040962b51b041d884201421b50b07d508424196db42a04588000a76340429d90e015ab1eb23d87db64a043b61ce0101a8800001bc1009765306a5b6d6c13bf3791e5a96b54b045d806a0624edbfeab04067e622edbfe9b040620edafb9b04067a5feedbfa9b0405fc (cond (Nat.blt j 8) 0x403fb1d01a6ed95a04ec803b71c0100d9545071db6d6c10a200c7634041f031cc42013ed07d5f30a307e0a407f0a263f001c15d0af0ae9ca8182e071b9421090599428a54f6cac156606406601cbdcac03fae94100ecba3043fb2a60100cba92045852ad9a51ddfa93cdbe55bdcbc3fb2a20100cba82052843b6a1e010fec9880528d2a588d0e4000013c10feca7804032e9c810feca68043fb28e0100feb9505cc45bc4f403fa61010fe9838043fa6120100ecb910428828c2910ec2843fa9da010797b722a22c00ed8720403b61d0112e0ed8748043fb21e0100fe874055943f9d4e010680782743c02e615810a557506543080522c02e151c1415843b10b06610c42412795fd06531080654f6c6c1843db1b069fb6568175ed84a0429d50e01000254c9413372716a50fa012c29b2e56817c02994d010ed763805a9d49c0262215901950c601154949b5aeda9650ec86c15f6a6c843a049df23b652810002e5494123c00b9545052fc3b829d8c6010fe7638059dd476ed94a04cd07316520a0429cc420137200b9213055dc70654208047942b10b0445e1010952b20b056fd6de50b6c6c1954db2b0419508601012c5ee53853c500e10ed7648043f9d92010be0a743080429d0c601436520a05db6e568176ed95a059910d9486812f5952db1b0654ac42c15b100036e550157b53b479433 0x1009520505ccc025440416e619ea17a3c652a057862b91b071b6e568100db91304052d1f97f40cb874805880bc9ab81873f952109045ca61484241b86f95b04ad429d0860122a74d852a043b5d0e0101e9deac1f81fc2802847854b56b4186c0a70feca48042a44e03b568018652b82ba1346eec86db5b04b12a1bb062c57ac6e83b861f9060fb95219043c0190488290c42010f0fb92109069321ce8143f017e82b03b6192015f10f80f90fa0fd0ff3dabddcd0d884281a3c862a0618b6c6c101deddfc1ec1c81cc1d01d46d44b55d4183a1290a4521060f92c41e81f96c4bf438d7fc2b018445e1329333777061efee50c241943b20b041b47b5a843b8d5b3202cc05fc7c3802844a95c818372ac6e02aa0bf4fe57e060ec1886b438418dce103d6cbee550a41b95420906e55086410af1e9316420a0419084201a7ed85a046a82fee548424142f738521a058e8300db921040854db2b0432150e01c85db2b0400b90bf1800fb56327b4ef6693e53e70a7620804680019480011bbfb95209040ed94219042d3ee5082415c036e50416721b67360652108045e69bb61681738542a0614b6c6c1c85db4b068f214a8101cedcfd447168af56fc29950e010a26914941740ec5347f90e806326c0a1412a1499cb12f1581ff403b6610100ed976045c0b00a7632045b02801f43fa98e016f6)) (cond (Nat.blt j 10) 0x10ee0ea1aa029b6d528176db52a0550ae42c1521b90b043943a469406b742533fa6cb54a0418f5016cc9fc187a36d07c77d0eda768041b16e1dd988018263785b66f40fc63207a66a3b669344036a14c1065166150824195421090540a642180400a2063e869029950a010a85428066108424116a06235bf97f2152e42c1853b92b0485950281a6c853a046b1fb92919bbe5084241b85f94b04dd0a99db610a81165016f8cb81e0198019484014b11a7005c4b00a6544044fd700dcb91057c2152e4ac1a6c854a05000ed855057f4c9d8d59f41c69f550e813b40ad1651690a900cfdfdc2a598439429d8c2010eda6380461680a642080661508641f954219069b6152812ff015c88f8183932c31fb91c95e89a0288d5760bc0b15fa0b47e86dcf0b0cb86380538466e15d876cb85a071db656c17257773dcf214a8100dc8530502f90b14400ae7e21fe24a00a652404ca6cb94a069b2e168125bfc0568234060bcc8832e1ce017e346756f23d077fb94219055a82c0294f730062b54c907bc06c5ee0a800b865504a1f70a621080402990901a6db94a059e83852b91b0400a7a6d852a07217652c12ea46ef9542090406ac368f1d8a8167376cb95a05fe8053922506080bcc032e1c81722061fd490037218c153b0a1318ad6fd9e44f87bc4fc4c84cd8cd0d9442811331360db86480403219081 (cond (Nat.blt j 11) 0x12622632aa2b62b8fe5421904af8af4ae325b952c1b96f54b04ff8aa8bf8adc186a2e24fc00196e6272f3063b8fb4026148c10cb85280402e194415e8064913c98a9fa18b018a0061e8ad93e28f2d8a81a3c952a068ee54a8100b62130402a1cc810db8738056e9d903b69ce01062f436e60e01278188b69db6d6c173963100db52704aae8ed50a8100d542504a9098c05fd7bb00dc953057e8029d89011fd0a7210804fe0fcb2576d2c162d62973713d3a7872b41b043b61ca01001872061d85a05a45a85ac5b0ab17c0af018b7061e85b45b97b85bd9e019375a81711721731741750ec3aa1fe0b900db872042a4391ee45f9b8dd17c20186d061ac18651316b74effe95219046c321ba56c11eb76db85a043c818a872467a0ac1330af13011a90fc03f01e550ae46c137576db54a0401f02a11e46e50ee0b50ba017a0ad018af3a20bd6bc0e31f667076a1036e552013eba7b954a05ce89f87b87888b47982fc2f11370100633060e57adea5794ac418ac37f07f0ae7af102e9ae43819b57219f47b09f46f87842f801950c011e21e46e67383cdb9d36d4a81006e571a207a065061f9cd98d1086e42c168365b1e74bf74480eb4291db6d0a816c68818286a80019711233f9060849d80411006421205f1e317d07506073162f061242a150e013f6a85b92b0449c9c86985f419423650b107f 0x11eb1e61e46203241e9066bdfa9ea9ad99c19b99a19990b818bc060b07a0cd079d8e8192f1e0079226063536476064062c81954f98b036e18e010659d96ff5392c18e3062f4be54ec19419819c1a41a188c1ac3fa9ce017ac064997066ed4f85065f81c8bf802a191010724a52a3061944c3725442415a057e16aa3c872a0453f962f066909980065f8bf99a9306706488bfc19a9a7db96a0419cde5dfe18ad46c12f11662ec00dc861040372584162a62626801bd4be419a463d3290649108d865a621064f58ed995efca90d26b26d5f9065f818fd39ae49b94d4b9c3008743104ac80065dcbdd8e5bcdef4a88b26b065f1adc9a57dc18fb26c2e57b900b950305988b53252c066858e8c9819214205565d7f94a06e58f8bddc7871a4063fd898cc188b23659281a7d864a058b03210c2011300db974805d0e542c15252720019702f0264065d5ac09897c018f42652be7b263c1596327b62f123e26e2ee5fc87d964a06a365928126f2712782730019786312fd063e0fdcc34e5f56377f562367f062958e5ecc7b88e1412a3eb5215ed26e063c436e6120152a2726243261be2333e4013f58bcbed9f418a362d6372431ec235237482a50cd0b4fa7ee5502416643243e22e8019ec18a11eb43b061dd8ad8d48ec8f08f57a403b254c1065b418ec4403fa55417a96a766123c2a72b4261)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x1061dc183b77576773100ba623055c94a002e990c14fb5ad0658d1a73b62b04f281ab7065f8196c5a56990e817f3ca7d64b06569d0a8195a743a0555720610f984380403e611010f94218043e50c6010620630640255298ac11c8243e54c601254e1c868100b74250429df0a8003b650e01435763194e1d0a81953a62b0520ed953805295db74a0558c0430061801aa3065a819380f952180656990a8195ca73a0418b767729085d82c1421b60b07d90842410ca7428052de9d2d82c198db42a04861d02810c9821804066e424732060d021d08601a74b62b04329d0e0153398db74a07276dd2810c9843804325086010c9431806536dca81438721a05c86d82c101bf018fc985a62b06616882c1985a63b069bae8a8100ba2030698f6cac1060d80067b9bdea614ca41063f00000002f0419ed6f66ec6a846e4640eda9880418fb3730db8748072b6e1e81a9db85a05db8196b0db85280436e14e010db8548042d819ee0ca7538051884c614e50ac17aba7db85a047f4186c00eda74043b31f6e16810ed7628048f43b5d4e010c7543805d85cd418f72701700f00f51ef0c7521805daa10a81463a8db94a05d76d0a817e90b5018ea14a81569ca8d95b05bc80064f6632dd681c9db75a04183302176dd281854b62b05d0ad86c10542108040063ac18ef1e21e3063cc7b87ac798790032e8c81 (cond (Nat.blt j 14) 0x106494182373f73d47307c07b47107a7eb73107807706f1a507107007406afdc85c8c036e14810fe0cb8758041c1ae41adcac03ee608100fd9820403fa60814b64a2069c93a92e9c9018fa062f9fe1fa9ed003b615010a45f55ab0a557f0ed5438058c019e60cb9438042cc291f0b40b500853210614e98ac10fe9538042cc32ea1601a83b62b0432a0c60144026150410c95438042550c601095430807276e1681065e850b1942b61b0419ed009842604809821080480025508601098421805536dca812480bc0bd0679d0e08428193ca82a06a0ad86c10257ae12810a05e0742b60b043fc32a10e01a84b62b054e108681318420a04254c4201012a418b90678c19b10095434041981aee060e0406ba82981a41f81fc19c1ae053607995db43a0403f6548101295ecc18b5068ac2901e81996de572dd2810a5064b9bb829829c2a02a42a82ac2b00066fc19e30679c2d400000fc17b62b52b6068d9b90032ea1810cb85480432e14e010af0087542059a8000017c17790cb8658041a6c6b01320cb85080402e194016e800fea940419bb6e900fda940403fae9c13ed00fba9404fe03aea56010eba94804fe018aa3ee00fb9860403f6618100fe9860403ee1481067b003e615810ed8758043fa1d60147546100ba653043e550e010fea658041cc32e616010ed9858043fa61601467425437 0x1067845fc260c4201ca7d62b060e9c868101af5cec1a5d4ad86c130b0b1438521a042c4250c4201318520a04006bd0698db75a05ce426150e010002150c016b47327360600cb754806a16d8ac1752b60b050e148281010fd1b01ba90777bf06aa41aff56563d74db62a0436d90e01cadb64a055c198818f80ca42180419bf0689cb9e936d8a81c9db64a07136d8a8100b86230618ed8ac100eda44043b690e0113e0c42108043b50c2010ed431805abdab6536d8a81ca8db6b04d7019f5c8db64a0432108601436142c81ae7061fc036a604116700eda84043b6a0e01378540069ac1a6f362363069cc5881b30163619cc3b69920100da861040369d8417b27b44202e166e065b832ea12010ca874805f880069941a690db621804ceccf01a6c0b206da019fa067e019f6008732305a8c02e1cd0100c87340403618d0100d8734054d41aed0be184d800001fc1063f9ec95d95c1ea84d88f19d1de0bb8193a2b72c1a7c6b643a921a04ff6486d42c100b972504007d47400a9847051fd9943a40068e01a3c4765240b787db62a053ec1ab532e32f068fc2960f2d8a812419ba0790cba988044b53ddea55b55d559ea76d8a810c8743804321c820183a972a05dac02a54941064b25cad42c1069b5a9cfbc0766983a62b051cc3b660e01001a2b068bcc88c8c1a31068cc1e44841b91941cc1aa3)) (cond (Nat.blt j 16) 0x1061e53885e8193b59d7dcb41bad571063952063ec1afb75ba62a040299094100a6325065d698ac10609dac5a6bb00b975204480361d0e011ae00d98520436614e0106bc4182d06d94182b575c9ed85a057973b62b040326140106bd81a7cc5d973a04182bc8dba7a06ebf7168100ba75704006e8418b575b642a04193800b75250419bd0780619c036dd90100b765304598192700b8750041832566541ba47f806de8183806980182853c067d802dd80c1063941ae50658418f306db55060b4182b5eb6a56797ff5ff00b985705bc0036990c106b85fcc5f802ea54810dba948055fdca45fa9d6d8ac11ac3802e150c10668c8ba616992c100b7547044d50853b62b0540ca8538043b614e010098534042614c6011f3a85b64b045d8186169d0a812231281be315420a041820e988681061066f0180006385ffd4cc036e590106dc1f90036e60015eb16c7e106d9c18ff06d941823068adfcd7bc19e1441bef00854260402150d81098521804214842010085212041ab698da75a046cc32a08601753b62b05efe629d4e811e3069f859c50074213045f45fa0e9d0a81634077a8db42a0400854218043b8798a754a04006cd5fcc19fb7e30ca8548040372e841123062b41973066bc1b3506efc021508810ae31d52d8ac10f0087543804329d52010ef543620b050d48428165431090436ea0e01 (cond (Nat.blt j 17) 0x450f2465269942a61b07236dd68106e981b3283c942a0407b60639036ea560123f06fd41aa50708c2ca172dd2810c98538041af9c8db74a0455ee062c036ea12010dba85805ed06989b41ba4984a62b048f84dc02372212342361e406e880629063941931065d41bfd52e207990241bf9062e418b306b8579d32819f97212dde419f3437620a04c2eb06ac25d6d8ac10c97548044dca620904036988c167266406b800062fd4a078019a107c065bc1a7100b7654041f0c622064a802dd90c107643180419f06f80874318041869004310605db802dd5141087541805054c828107e06fb418ab06acc187b1bc0ba00b76230419767de9018680dba748042e41e03b42d82610c6010018b34fc1b40629c1aaf065d41be7068a439018ff06c062c4193506cd4196306b28366152011c46dd7818642600b606cf82b140d9753804186b1640ac0745f3c9dba7a041ab00018af4f81b01b55f3064fc7b1d6e992810b50b8543621b0500018ac4f51ad1b25f0064f019e02401950cc10ab0b20b100193a062a93cc6ac18785ac07b00b9623041ba5065ac02e1d48106506f8018f4061065e17b09e501e500ba6210598e16e9928100cb9820419419b9fa6421907e990824106a8d89dd6d90e8187b643a049d021d4c6010c9753807e988424106c975ba2b0421cc42010cb973805ce588681001929 0x1008754005b859fdac4192b063ec1af106ad419ef066ae9d6d92c106df96d09edfb09f0036150412062ac2bd1251262b512916983a642a060e9d4a812b4521760b05da84be176d0a81007ec19a222c32a3088e15298ac1070001924638070c8032e4c811f80cb984805f88192a0dba93804197d071a4192706cbc18f706f9c21c8420193b642a069cad86c1068824f29ca8127093a742a04888c80255082011f8854a72b041940067841879063e58b43f01c6b062fc1c2e071cc18e1070cc1c61063fc1b27063bc1aa306b8c19bb06a841abd0718c1c65073bdefc1a0d5a800cb742072b6dd28107106bf718b586c106d88037184c1201b6706cf41b3306c9c03725d8100ca94005e94890bc4032e60016b698cb74a05e841c2f0095436044e5af8188032984c1062f41bab2f1062cc6ec3a84946f06fc7847b09e1106ed47a87c47ac7c80070e01a78437610a041af3063b58841c33068b4c9998c19a106e841a23281a330f00719c18b506fec1a752ed1e325aee56e992812380cb95380402a615410e146f008543404c06e9c1b3d26b07ea62d61b041bb057967e972b61b060f25ca810018e55f90e8070fc18ad2e51bb0669deac9ec18e363b065e41b79067ec01d90c01068a81cba063a81af2063b01aae069b01aa8062a08cc02e980c100ba613043e02d887e223d943a60b0432e9d201))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x1067b4afc1cbf064d517b90759c1af706ccc1cb910196d6e3071dc1be13222e02bc2ef072ac1969064f49ecbc48fc5a0bc89848d88ec8f02060d4bcc1fc99899c9b0006f8019e42a1072d8197406df01964068c0182e06399cf0af4193273e064d819ec7b806bd81b325b70e60db7438047068001a2e73a2bb064c01cae974b62b041b7d0c3a43b8186b0c97438040068ac18290638419e72db23f737064b419bf67313d2b8061942bcae5ce4193127c06cb42b8bf0182f2e72be3250c9531804b940064ac1c690678c1ca1071cc1c6f06ee41baf06e941b7d06de4032e508100cb952041ca50f306cac1a2b067ec19b97276b900cb870041bfc27766e0765438041cb1069d419f1064d41cab065a42a41cad06c9c1aeb0689419e17b976f06dc5d0ed82c1943b60b04ac01821954b62b04ac1eaa616d92c106fc49d819352bf0ff2ac2b050192d064e49acb84e2e206fa482653630075427041a3c2bc2f13630ac0eb753804be4bc4322d2ba22f0e95318048bc9808c001350985308044dc4e14dd8828113917706cdc5e05e85e402b92ea1321331361763d0167068e8aac206ff9971b00b84b89077913e440063e8193666a071901c7e064f01b64064b01b2026322b00985430436550e010e95438048a5edc8a81bef0098536041ced440366150100e985404032615010087430041bb80ee (cond (Nat.blt j 20) 0x1068d9db0607542180459136a016d071f65ed90a81217540a04325c86010019e36019b16e5072fc4fc1be36c6a01a2f32100dba64041cb0068c1d986cc02e590c172506bd418310718616590e81071b2a6150a413c1d27065d4d069bc4dc1a2f068e4916913c13d66c00542120458421d486011340db751804e759621a054dd0868138214c420116b6650c97318040537642a05ce590a8113713b975b64b040066cc806685ad4036e5981072b81a686f6069881cea2c1aa0258b81d019fc061981aa200db98204906200d9643044b049c5d41bb00db7538045bc1ae3733759643a0530cb975805100ab55a5eb82d950e0106bcc0068b01c2c06ab9bb819786ac17b0db9858041cf116e064fc1abd2c2d00067d01a3806bf819ec766764060d9f8182a96a0064f8193a2e5063b81a85a82f01872181da1071906ecbe0306826c0c9530804bc0637a07d379240068d9d88b8c1938067a99f82e8407188bd85a01870075fc6e41c76764064f01cae067c9ef81a01834063b0a9c19726e8071f0c9cbdc30cb743804bdc1ec9ac0060c818ea067a0a95d8018385bb31d01d841939072ac1a33060c418e9072d41965067bd373f06ce4be832a7602e4dd00150c081065b89b81bae2a128006cdcbe019e52a2072dc197506df4196573d064cd9e458c1a312be061ac1c7173f064dc1ca90b5060bc18e7 0x6a5d50a41072fdefdee43b65ce01072825ce98ac100ba625048ba6421906e990824142d2280631bf973a21b04782886c82c106ffa5936cac1c96db2b05be80075a65ce90ac106a901aea076420805be81fe90ac42c1ba421090725b6d2c106ff81ce66fe962db1b060f258a81001cb906b8c1d61a975329046141d25d36cac1973db2b05ad81cc01ab0ed9758054dd8868106f490c6c82c106f97db43a04006aa81caa067e81a7407581ed01c24728069e88fba642907ee990241ba6fa4b051a0ebdba1babe90842411b3063c81c2e0c8721805dfc0067b1c801cfa06a901ca4067d01ab4074d0f074e9eb9e80183a1e30e03381ae3394c196c7ba722070b019b077a06793ee98ca4177d2751360618d000c874404aa0321cc601249ac80c4d418e70d98438040ba6210907ee988241674317620a04150c4201001cb06e22b2100066941d29066e44b01aa906eacda909d88681072bbee9886412af001d6606e881aa0068f019f00650679819be6f21e1168781d380098623041db30669419370711deac182707f06684cb4321d0a0136e0874308044842981d419b90ad12300c985204cec1bfa077841ca8071d86843254860136332e366360368364369ba7f64b05fe8d99bb8c940068d419e97819b76eb1ba241ce572d06142a1651ae2ea615024106fa0c981afc1c1838072d81c68)) (cond (Nat.blt j 22) 0x47075ace12a00ff01b2a06180fe41dfa061b81cbe06cb81bf422307b06ad1200a6427042b402d909c10e57a306eb82e828c32190e010e864380418070fb985a43b0772590a41a43b21b041c394690a1060c4188fb41941981a31936cac106a0ec643804006ce81bea1bf3f206c801df0061901cb4060c84e41b241f906da81de80758030a90a8071e802d880c10ab00fc01afe060d0d941dee061881cb2060c0ee002d9504106c8c1b2106f9c1d90c20106d06cb81de42323c1c7006dd802d900c1a43b40b0402e908c1063d660e90ac1074b01d620797750c97308041b83a001d4c08197db65a065f6d4a81653b40b05486d02c198a653a0421948601a65b42b040074b9f3a87818a206d901afcba653290430bb081b7d063a41d39078f41c403a6ba65429042e41941afd0e865380432194e013bb06ba41db9060b41c7d069cfee995241dcfba9a06e9950241a65db4b05feccb1fdd606ebc1aff073fc1dbb073e4f06a0c96538065976d2c16ec7f1c8ed96a0658e90ac10fe87380419003fb2101e8fdc6a041d484201ecfba9a071976d2c1ba652190403b259010ec652804072f0b77240ec973804d0748327b69a816429429a5f6d0a8197da42a07ed084241061a803a306ac41da17f507195f8c79cdac1b7b1bb00ba645041d7826b008753604321d4e010e875380478a5d76d2c1 (cond (Nat.blt j 23) 0x1078f43f9100c9754041a763ec0854318059e90075a5898a643a04332646f130136431620b043fc5b4006ad91ec019084c147c47d12c13a753a62b0436e9d601001ba6076981af606090490196607681012306ba89bd2b81dac06ac81e3606b988e0cb01af4073f018e006bc9406ae003729cc100fba65041df406ae003725cc106ba508c02995141063f01aea7fe077e01bb2071d01e30076c9fa87844b038019e83ae2a2123348d81d3e084210807ed908641183bc365d5201c8d975a05509d86c10c854280402774b20b41622aa087542806e9fd96c1f65421904006b9c1b613f742f0ae06cf41e2d06284a7f50ef0760bf063c440c1dad0769c4f01982c003260c81061c01d32001ae521fcc2b01b3f0ed0bdfba420904fd01c2426442c06ce81e2a061f81cee07306b8003b6a50106cef276996813b0063b036994a010ea061a41dff0e8521640b041d7612e135975a42b049ac00a525c081bae0c04250a421b301b33061a50881b6d06ff47c81e23061dc1ce7061945b01b3706df41dfb0768ded51e94916071a44c82f02b4381dd02f401d0901b32078881876073981b3606ff170a306af01e283ec242d81d667ad064b8193606ee039290ec82c12cc06b072ac2bc3b659601060f81bea5950a410fd06cf4fe43b21d60107187c643a04c00ff81b2c06188fec1b30079f0029908c1 0x106af8dc4abee9d4ca41062c4b801d6f001f9707090192e441b241715564210692bd52107a8858c59d1d01cc196e073982150c2010676e000c875404e06ff01ea8063b018fc076b81d6c063a8c2698ad86c1174078849d051f02a5f699281643b10b0698b6c6c1074d807e6269972db1b0402d840c1074cc007a8018f40759018e213e7e11ac1e9b643109065f6d9281001e75071164204d8306fc41e7d063c41d61062fda425281bf706484406bdc93f406ec46b01b3706bcc9d4fcd2c52a81df74b23611ad9084241001bc806fd418ff00ba761041af41611463f164ab401d4c94106eb46a01b3306bbc9c41cf547a067cccdcfbd2b54a41df34ae42122495db64a052945c81cee33c4b44b595db42a04196b001f2a077989800062ecdb81be9333001a04ec1bbe076f81b2e06ea01b22060f0a9c4f13981de40868d001806cac1d33063dc1b2906b06bbd9078b41af16c1b2306cb4183b078a50f419dc064dc197306ba49ac1e6b2b94f40f62b8975a64b0418ccf595084241071e41c7f4b5e97f65b041922062c9d954a049fcba01da1075ac0326048100c9840041c3d104ea5d298ac1067f83a5d0e01010d001950d4198a621a04a804d8210c4201531620b040281baf076bc1aff060b44b5912c06bcc9e12dc1db506bf41d25063a41afb741ae12c1dff06b8cd06bd41abb23d06efc1ce1))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x107bc41933065941db5012e83902e419b4064241e3417307d067c01baa06d98ba01c6a07ba01b22073e01d220ed954804e076cd72f2181933c9db65a044a81df40ed9748045d01cbf1751e52f73ba325a62b10b046e41d7e07998ee9fb60f254a81001b604b40be0b3066b81dc9781ee248032a5c4156a1c1c6306becbb01dad073dc19790087534041e2c06e88db81d3e070f0ae13a41a64975a60b045bc1a7533749616e4f91ef43e97db54a050f0325d0a01078fd085d42c1594b9701852c064a418e706bc41c3736a012b01cf0065c81f23073c82d82ac19a658361d4e0106d84196506806cec7dc1ebb06de41da106da46a0ea01b7b06cdc9cc1e7506dcc18a707a84c841b71064d418e7077941dbb07b848b81d37073ec1c35068d53881a3d068ce632d52810098436041dfb3b37f9098430804af87984078d89c64e9d4a81272ca7d65b049c80073a4196b07db41acd46c84db52a0404a30739c1969073a41f6b064f41801b33347bc2b4288197d0087532041941eb206dc01d7806d805fcdfc1ea406dc81b2e33e079b01c32075f018fa2edc97d65b041d2d070accc92e01a3306997276d52814e80c9430804ec4ad53f825d48201097521806636d5281a52b60b050a260e94ac1078a8181486d82c14f994db52a0400a117461a064c5406c9c1b23079841c2707a9459990ed9848043 (cond (Nat.blt j 26) 0x48b01aba074981caa5ff065f04337001be5063e5c066cc9bcbf01d3b66d4fd0759c1ef3373077dd8e01cad07cac1ead063952a7f6988641065e8197c12b335078e01a25ee99681952ba1b0418723fe074888a00071e41e79073d41be1063d58066bd55e907d941ba926507bbcdbc1df30718c1ca907c9d3e41c6d06d84d986c86cc21d4c20137306706e271066a0196a079c8197c07af81da0075901c7e070e01c60754ba2b06596e92c1065d01976372078ca5d6e92c13751bc739652a041cb63d90ee82c12018b4239964ba0b0725b692c10c1ea1062e46fa58ae86c1001941f33120421ba0b047a48b019ee00fa645056bc192f5aa001bb4063a01ee22c19a2362077981efa964ba2b04186e642ba0b0590ae86c10629cec56d8da1886e82c11aa3690759b25b68ac1001bae063881ebc14197c33c077801c66079981ce200db984056d41f3106dd48c4cc81c3917f064dc1eab070b419636c1f29501e3f17e065d41e6d070bc7fc8a4375db64a04ff96841cf20649801ee332001ef04e206db81eac0ec0e1066f01b093e30a733e201c28089fc18fe32d076f004e10eb0e0066ec6f8806f065ec1f81b7106b22d07bbcf88298cf472f71ff075b5d52d82c100b7543041c2b06ebc1b6b2a707bbc1bad076d41b7d3b40da7538058078c01b70079b09f81988615028142a3b0a8db52a040 0x1c8db96a0594e50ac11be001ff3068ff236d0e8107aa81c26064e81f419f42b05eb67953e06906db96fa4b060e594a8106a905b4196858fff236d96812fd0c85218040201c79076941f215e8061539501a330768d7dc031d9501076b81c20064d01f2e077067b8eb81e3207d981d2e1ff00c8732048dc1cf9079d401d4c401c7db65a071f6e5a81653ba1b04b786d81ac18c9e40071c81cb8075f81efa101f6835a07ae81bfa064b81f28071067a0ea01e2c07d814c819e2261f2d928170a2e1f259681264069e01a01eaa2761f7060073c8006e00dba60041f6452e241a28075e001d50c01541eb506fd4192907c8c19e33a30789d8d01d3307cec021d0d814b20e8743804ecc1ea5066ee1f2d9681065e819ae1f100b6545041d75072bc1c69073ad952e8ac1653ba2b05223b1aa7d726d001ee0381941bee064881efc07cd149831bf141d41f04b509c197007a801f6a066a81d70181dae075c8a0ec5a008c3a6061f87901d2e3663743a37c1964065a10fdcdc007afcd0087544054910941d6e0631be065d81eea075a019ea07a066a01caa06a90036d5101141beb063fc1ef9066e4de41dfd0a412a1bc0f8753804196c00fdba7041d6d1439d6841ca107a841cfd757c41f6d06ec49b4df419c197f337072b41b3b94ba62a052d8006f9c18fb07bd5e066d4dd41df907cb436d0c201)) (cond (Nat.blt j 28) 0x41db4063067a81f3c2f42750090749c1d2507c941da1071b419a10e4068ec3859d41ff1070d41fa7068fc02e9d9414b80075434042e9d52010c8754804286b005431305d4e886c1068b5d4ee8ac1077f8007fbc1c65065e41f730bc068ccfcc1e776b857d0a5078069dc1d3917c0779d8ece07d941e25077a41d23072f41c793019fb24ff40325cc81241eba0a7c7d965a046067654ba0b041ccab8307ca8891f652ba1b0402ae0ab2af97ba42a049c81a770ab22a066dc8d0007fa01c3e065c81f6c14025d8dc10cb963804fd02cc1a2a3ea079b81bc1a6e141f3c071c019f257417307c6af072e819b22ae13e99502412a73ea2a806498aa81f232a900357206d069b05c41e81c3a065b8b072e019b043d2ac07683e9950a4106aeca941eeb3e82b7017fc1e15c01ac1a6a076e98b9916f070e0196c0af06898b881ef85fd073a01fac07ceb1f6e9a81067f41eb507ab41e6f00c8722058c8dba6a041b390758c032195011ea07bf9ee6a594ca412a70db9658049f89948d0785dba4a041ba542c341975015a018c1a62076c81c01c300659029c19fe065e0ae81ef05f5566073b97079a0327c854ba2b04181ed0d015079981ca6073b01dee566061069805941eee070b819620a5067f19b402a6114107cec1cbd34283207bdc1ebf261a642109041dea508424106cbc1b7f23e1432e59601 (cond (Nat.blt j 29) 0x11b74bd17163d626974ba2b041d6e06980d84ec819390fb43f54db62a041a2357600ed7540401c18c1d610729c19bb07ed43f81a7543507ae5b981de56fa331075bc28b207dbdab019660042102046b95a8be81da60874108059070945ac36150e01060a40361d50116a068fc1fa30789c1d67974ba1b041a38068e8ce41ef6064ccef4601d074ec1d3907ce41db50728419b50f8069bc3d5aa42825071a41faf42f07acdb81bd01d6907f9c28aaa98421905407080f07e801e24074f882a76cd3260087546041824008742604f841ef20c1f6637f562972ba1b041d613b8068cc00759028a5401bfc074d01f34076c01c7c066c03cc1a6a0f06a40a0801c6432660b074e845d9e95c81faa07f88a8cc881cfe2f9079998941c4ec65ee992813b1539742a0400c8078e41c79066b43c01a6732307d9c1f371720e41f32bc0a1942867068acab01eb906ac6172d0e810a0bc0181e37074fc28a02c1bf74c1d31071dc19ab0ee06994c841cf913e21ff01eb92ac10287e07d941d81b038a61690ac1859642a0482a807a06ab41c42f019b9065c16f0aa4197200aa4adc3077e10071d019a80eb06988bf81fa2073d81fba2f127b6394230e42fa85db64a0419ef46e066dc0381d2c0e9069801c72066981fa0073d01fb807dd01a2e0dba648041a375b800c87520419b407ac9a0c764380431d90a01 0x13719368ac100c764604a0e906de84c8cdc00a0a41ce3067dc1ff11019730788c4e81ab136d301fa123d06307f075f4283900ba865041fe4069f81aa86294a2073068881de207c901dfc271f6e92810091b92f50758818019b9077901f01d7a13706ab8307f881a7c06a9989c3721d6010688c2ac1a3b2370789400a0d81cbe067c81fec13506ab11b01ef01c6dcc841a6e0a0b0bcc1e81d780a394cd01f7c07eb01d607819b76fd077f0da01da6079f81d7c12c47433100c9752041e2306dcc1eff068e6172d9281c7db64a0419ff07bec31d08601065881a6c53b076e95e14f03210c601065a0197012a018074075c81cb8067b04bc1aa66f7077d8d881fe6075c01da007a881ffe1ae2bf67d33e48ec460fc8538042d83214c2010c85318059cd4c5d82c12e032d1bc469076d01a01a2a068c81a30070d15c819f8060e4d94fc57ed2bc1883e81a70079d00072cc19e707f841ff906f2ba339344a81aa133d6780075323041d344819ab075b01d6a07da81de61266ba0a0d81c7a07fb11801ee4072e01ee05ea075881d7a07f1790a0c81a784e807ec81e72075c01b65cee8ac10db754805ab8036dd48100cb75204fc41c2e5a407bc01fe100dc763052a032f06c1a3d0fc065a0ca21725d2810fd0cae0196a326001d73070ac52c19c1d65072ac19bf07ee44881a7943907af4cd4f88d))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x41c29077841ee90a3a41da307ec4032e0c8127f0a0901a3c0689e0ed50a81068e81e63360067d00601a9d07006e7c1ac6061c41b6207590286806c881b68075b028a806cf828e907b981da007eb89a819ef067d81a390a0896c05891f819e40094213041da50768ea4ad46c157607da20f2a4a8183a962a04d0164c1ad8066701a4186c06cf41d3f0a18c1afd06ce428e4076e41ba1077fc19b706d8c1d670a28c1f2106bec1a2e061f1b9c19f4007421206992d4ac1068ac19a813b87c964a042a5c860187ca64a04029d94c1067a819e906ffc0372594100dca610419ef067a81baf0758419ed07efc025cc841a93b52b048dca96590432a5ce0187ca94a0432a4c6014e0a94b52b052f4c6508281005601f7407ce01f34063d418f07360050a0e00158075880153078e40142822007068e40241f3000a07efc0401cbe01106cbc040e074f803c1d6700e075a00341d6900c075a802c1d6b00a076c00241de900807a8801c1ee10060a1e819fb0050a28801028a30035a0003062ec0097f80075b01cea067f81ff816106ae0dd01a819e34c1fa81e332d0a0e08076a0206ac81a7c13807ca8cf4f06e8001c1da707fa4282f073a419fd07fdca065e41e2936f48788cb01fa7075ac1a419e20a50768c5801ab7373621075e46c01e8321d42015a600c8650041f29975a20b041de607ca81ee0 (cond (Nat.blt j 32) 0x1068c41a7b0698c1a60071cc1f6f962b50b04297a077a01fec00cb842041c6f06ebc1db30a48c1d6900dba70069f6d9281a73b52b05cc8329cc601068b0ee8a94007a0a007f0b206e8819fc06fe0283406e80292b0799818b306e901da60a2a81b64068881e2006fa01c6807ca01cfe06ea81dae0a3a81f680778828af0680630a5d832d90a01067c402e591c1942b51b05d069e8d007621004b068d42a5886010da9638065ad50a81069cc1a7700dc9630419fb06ee1eee1f258e8106ee41aa50a0941a7b87d942a04036a50c1069b5cea50a81076e9f881fa0a7db42a0464400790a20a407f0750a5a01b720a3f41df2076d01fe22b1069ec1a3806fc01db80a0801f7e3ec065066001c41c01ac28c1f81d11062901b710a3f01df106ee419e306dd41d770a1ec1b3506dcc19ed06fa4282506dec1d7f0a2ec1f39076cc1fe1b962109041a2e1989c707fd01ffea8cb63a041f7bdca76590430a9642804f9c180184006c06b06607e07c061fc1b76075e828b606db819e806f90282000b6325061f2d8e81076b01fba62107fb81a3206dd81ff80a1e41fe200cb822041b690a3d01f31821b50b043b60860187cb62a040361c90106da41d6b0a1bc1b29077941bad069b81a3806c85cea58a81068ec1d6c7b20ca7218069f6d8a81001a1b073060061d01b650759c286b06c941b610a3b01e27 0x10bd0f50be063d81e2506f8c1be70a0cc28290a5b81de97c1f6b07aa428ed072b41ba706450b06af8207fbd0078a428a7069a01a6a4fa069ac1cf7069c1fe01a72002f03d02f43bc3943c81be20a5b41f6a063d41be6077a028ec06e98a06af41ea80634c1e240a0c9600ca8320430a2953e02a0a0b40b82cc0a7073d429908d0e484281002fc2f82e43c43883b01e214d406fac1bbf0a5a81f67063c81be30779428e906e8c706ae81ea50729c1801a690a3b81be1068ec1c370a1cc1ba7863b52b043b618e010a4dc1df507e941d7506f9c1deb762069ec1a7462a62962c064898b41cf162e0da9748043aa5d2010778ffaa59641631072f800b30eb0e90e60bc06ee42964079fc18ec68a072841f61074dc1ab578294025d08410af146782ac32a5d2010ca9438041cea439621a054a400e60ae0639c1bb40a4fc1e7a071f15068f81bb8068c828aa0ad002c038438c2b42cc2c83942f41bb5068bc1c2b0a19c1bb30a4f81e79063981bb7076e428bd06ddc1a35069bda071ed4068f41aa7069b01b7907dece06abc1bbd077858f002e589c16630688829a6873b52b061d2d4ac187cba5a0402e948c10a4d81df000dca8504180032a1c8106ee01db419fe83b69d201072a53fcad419f553eed5210905cea48681ca9d52b0400b70a10b906e9c2932079b418ba06eac1dad0a2c41b6b071bc8)) (cond (Nat.blt j 34) 0x1007d41928007bc4d801e9062c001e80688001ea7230079432ea0e01007b819350079836e9ce01007986dc01200ec87380401be064b401e00dba6380401bb0638401b67ee006dc18ac006d818a5006d832e90e01006d436e10e01003cddbc01e50c654380401e30699401ae0cba8280401ad0db87280401ab0db86280401ae0a974280400e74ea003983b21c6010069036e1c601003892e001b406ac401a516e002fd2c401b106b8401b006ae801a8068a800a5a403fae5c100296900fdb970400a59c03f6e54100296500fdb9304017400dca910400b000edc810400ae00dca840400ac00dca8104016a068d4017206880017200ec984040166068d801660639000a500ca87604007d00db96704017300ba96704007e065d4007800db8600400a4a803fad4c1004ec18b1005ac02ea55c1005a402ea54c1004fc1a33001c002e5d5c100598035d94c100590035d9441005883f8016100a765104006500db64404012d4f3004ec02d9500100494182b00195acc006422400484031d4d01004c802194dc1004c801950c81004a018a6004b802ea48c10029a043c0029a100976270400fb060f8012500965270400f6067f8012000653100400fd00652120400fc062ec012000ba9030400f000985030400f60065202040082934002077dc0083e81a3f0020e3068f4010380032e1d8100207fe00 (cond (Nat.blt j 35) 0x71b6e168100c98bc81a7300c941c6d00c901c6b00bb8c8ddb2e968100c841b2000c81db2a568100bf9db2a168100be6a1ae56c100be81c6000be41deb00be01df200bd6ea7d52c10088321b6d2c1007f81b71007f41aed007f321b552c100aef1f6e128100ae5db6e1281007c41828007c07d41835007bc1c7c007b81cb9007cb23699281007c3236d5281007bb2369528100afea56e92c100af41cb6007a721b64ec10079f236a4e810079723698e810078cdf401bca7cb63a0402a3853db2b0401be1b9c8db62a0401b7a8db62a0401b5070c001b9c8db42a0402a406ad00279068f002a8070d002a7a96b42b0402a5a95b42b040273853b42b040271273853962b040271854952b04026f26d853952b04026d26b064dc027406ed0027506fe80279068b0027106eb8027006df8026f216520a04027007ddc026f235009c49bbeea59641009b81f75009b7fb219641009af72a19641009b01f7e009ac1f7f009a81fa00099feea5524100997eea54a410098eea550a41008fc283700983eea4ca41008bbb654ca41008b3ee54ca41008a88eaea54ca41008a8287e0089b72548641008d6ea548641008cfeea54241008c6ea550241008beea548241008b6ea508241008aeea484241007ec1a3a008ac18bc007e83b6a5e01007d836ea1e01007c032ea1e01007c836ea1a01007b032e9da01 0x403219101064b612a58a81066c85bbb3eea28100ad4adc1f240ad801fbc00c8634042b2b07fec32190a010fea86b54b04dc078800b1f07f82c3d07ee8ac4acc1f200acc81c650b80b2a489c2c6a282b3c07ee0884b0ec84380428370a507f0f01600b0bc2a6f0a9dc02e940c107590036550c10e7125074f02a190a010ec8218045a2086542c1821a50b0419a406ac87c6a2e5528100aa0aa81ef70accc1faf0addc2b750abac2aaf0aaac8cc510de031be1f80ec8638041fac0a0b81d82b2a0a9983e81d3c334008d49d88cd61800add020aba0a94a842b620acf01fba06fb06ec4fc000feca4041a7c00eac1a3b00ea4ea81ab400ea41ab500dd01af800e98e9c1af800e94e981b2c00df41be000e8ce901be700ab81bf000dc01c7700e841c7800df81ce200df41d7200dc01da400dbfb2be62c100db41da300db7b3fa628100db81da600db7b3ee628100daca8373ee628100da7abee628100d9f6bee628100dc01d7f00dbfb3ea628100d832bb6628100d832bae628100cfb2b6e628100cc819fa009ac18af009bd098026ec8da96a04032da7db86a04033aa96fb5b04033a06db40337074c8033826606dc40337a86db5b04033806f880337069d40336078880260332c86d95b04033306bf40332a76d95b04032d86db95a04032e071900238c8da95a04032b76da95a0402f50679802f4)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x1072bc48828cb8c2cad28bdc32e90a5c82983a87f018029221ab7291f2181f72077802a3c0a8ead508424107b84196f16100707ff82ce42660b29428222f92fb07da02ba40096325047ee1ea58e811ae078a81d720b3bc9b81fcafc2ca918bcc5881db507db069830e658395c1f87250a3fa13698a8100307fe82ce02620b2841ffe075c099040aad029b207ee04d44dc196a0ed8718045bc287b076a40081b08acb9099c4902b6a0a3c08942d451b32223b11aa1a9078988a07fc1dee061fc1ffe0e72360aac8296a135076a04f81da1076c4006b2f20aebc2bad0a09c8a848c28ef2240b4106c8884ec06a46a01e251fe077b41ffd0e62350a9c429af0a5a4ce84d04f41da4076c01da100207fd840aeb800692282e12261210ad9c28ed0b20ca8738046bc7f9a3ad1a60019cbb8ba81d8ad8807b0b30b000a8622042bea0a3a8a803b298a012abcad962a0729b656c10eca218042aaa21a950a0402e307fb171a1305dc1e828c2cb22340b1cc1ff00b2fc8f8b9cba41f360adc81fee2c19e1282aa61c6101f3e00b9542042a2500fb955040fa95409041af70f50f11e600e127171064dc02bd17b18ba01f4b1780ac33ed484241a84b52b0400b2a48ac2c6a07f9c19b82be2e007cb42b6907f9432a18e012b9345dc3218860116c16f0b2d08cc89c02d4814100b5405041d6f1a192d4ac1168 (cond (Nat.blt j 38) 0x41f6506eea9b6d0a81075f83298860113cca6db5b042b3c001bba072b32a3a56c1ec8f95b042bc0067e87841bb606fa81be406edc1bb406c844dc2b3800232d00cac6d89e89ac2a1f0ac79d0a0d02cfa27c0b2ec2838270183d03b43bc3c42a1886011e30ab8c292b1be84b962a0402e5888106f94e0a086b954a0428380a6981bb106bec032a32c07de42bb50a0c41b822e913813c22f00ca4cac1f780aed0283006d5c282e0b3d09d82cb50a0c82baa072f44c02c4bc583250a49882be307a490a2c06e5cdc70f80f9073a42930141fa00a9a8407bc01945c02ec3b618a010768e1b695281481d4197c1b601432654ca01f750aec4282d06a0a48c52bb2479860a2b46d840f607398207df43d428af0a0ac2cf12730b2c8282f068802cfe27d0670a9941a019401fc06ce436a54a01078a4048c8cc941f720aeb8282a0670a48036e58a012b71478832a1c6010a2a06c4f0a0982cec26e0b2b4282a067ec2cf92770b2e89e02cb30ab8029be0a5e01b29076da552d42c106206f0760778018fe1790738020a19c1ba506e16b077d439c1b3a0789401ae076b4197413f00c0a08c2ce926b0b2a828272fe0a62e632007db42ba90a09472212040add403210d0106a13d0ec0a80a6e87fa98ed4ac10a48c5b002428200b3989a02ca70a090becbf41f6a0ae9841fe146c81e2e075d84b42b7c 0x100d948dcb077981b79a7c954a042baf02e1484241852b90b048cc8dc1d0c4201001d4d886d4aa06c42b640a991886542c186b952a041d0033f1b22a51ae06632912c1b12ad0aad45d4406dc06fc28a10a852180419e62be072da92e54a81002ba446da7c864a041cb3076e48a802b633a1ad2a01a9101f66082abe0710f30ef078908a800c1dbf0b1dcdbcad829f10658cc8c498ce46b09fc6a06acca8dc42a550e0106ffdf0a7d01b6920cd45b82c680aef02ba60ae803cc3d8ca03d05fc3f03f41d6700c84490cdc6a89f4699d0718cdb4ad02a18c6012b21a82af0b3e4599b6803218c810af85240db4af0ae81a3f0db543805ba6db95a0403ed51410086423042c6f0ac9c29bf0620b7682a6118ba81dfb738421a07ed508241ca8d94b041cbf0add81d7fa7c863a04072d070a81f7a00f9545041f7fc6db42a0550ec6218055ec6f95b0729bad6c10e500c985e49b05d42d3a0aa9aa36d5281077bc7d41bf90ba70033a2a132417726a1730ea8638049fc2cf81752fe101ea70759c58029f70c2d3707fd6a3ad5281077b07c81bf60b76400b3d85cccdc9f803ee154107a901d6413d0a6b829f40abd8bec03ae540100fb950044b82e42ce100cb95004036e54012e60e92fc16f26216b00a8632041c272772743332a20a8643806192e4ac1281fe1ae50a8118021508c12b006ee41bf5)) (cond (Nat.blt j 40) 0x45882a760acf0d882ca20b280cf42aec0a3ea18ee4ac10738c3206ac1bb20709c4007c8be42d753b62fd20cf890b1f8cec28f61c6d84ec60ace81ce2106941bb10ca763805cea14a811ef2f200ce0bd82c7b0a3ccabc2c752eb0abcc2cad0b0842be513b074941d661e4fec8549042b01c6013f0aad82822074b81cab00333910cd87b4bd02c790a3c7f65486411b00660b0982c7217d073b82bfe23900cec5b06d0fd401ea2e60b59df071c4cc4026108c13611643771ea2bd1e607d0728ceb4bd0188bccbc0cd4ccc63af2fe067d81801f8194be4025509c1fd9542907fa550a410ada82a681aa842b90b041c7907b12e074901c3a0a106e901c3b073ac2bbb074a019c1de400790b802d61641c6b33c13f3721e52b81e1078071f9d2ee2a3142da01270719c0190c4810a80728550e486c10abd01f7e073cc1f7c3ec0a18a1b6d528100780af02d3d541c673a42eb36e1e12b41bd64ba82d630ab9040abd02af207de85f02d3107bc81db2073ac6ac2b640a98828600760750a0f89081c3b23d441dec06dfc30aed800b4c0cdc4e81c2d073a29f2d52810aed031ec0a2b819f4067ec4006f4ae42d3a481c643a12e836b1be2b11ba58b9ccd44e02ae10a20709c1c82ca90ad842a3f0a0eca36818d07ddc5e41eef073a04070e01c2b0739850aecf2a36d6c11ea0a2b019f2067e6936d4a81 (cond (Nat.blt j 41) 0x10aae02b2427174f8450b1a02c320b0b0ed08ac6b46a41df31a80b3902ce20b2f0dfc2b2e0086325042967073b81e271a60abcc8a09842afd0a1a41d250a2c41d75067076b210ae46c117423b638420a041da7073c01cad07fb499c00610b3f992323730a6b02b200a9b82ab40aed8ea86b4cb82b3636a1a01e534a80cfc1ba80b1f0fa8e7c2bfe0b0812d81bf1605102abe0db072c69f6d52810a2c4287b07394de01ca1072f5294282d002cfc3a81ab17e0a9b1f2301e333d3e874dc429aa0abf8b0b1e8c0aff8da02bfc4b45a16e50a810abb42c02bb330d00b8523042aba544d03a01bed0aac02ca879c32b0ace881c52ed0a2b9daa1528107295dc819660739d50e482c19543109042be93103800aab09e02bae068dc1c7f33a072f8dc8dc41981c7a072d98ea10a810a0941ce30e2008a06eccd4f8170b3d0f12e0aaa82ca258c942b340ca6438042bab50dfc6885d4da029a10abd72a364ec10b1c00218c9c10afcccf42bf14a92c02e14941821b90b041b8fb0dc428370a1ae9ae55281064ed0c5482c13290763108058ea4868163a821a07f6484241ca8d92b0400b39c206ee82a7d3731761692690adfc1b01c760c02b30aaa828380a4802c7400dc45d01bb80ff0b3102c730a0dddaa14e813e9071dc1cfea7db52a041fb100db85c428fc06ecc1cfc072c01fb0a6db52a04036c16f 0x4190ff01bf23a942a27d37027910e8cdd050ac0739cc0b1e82b740b4a83073f81cee62a16e52c126b068dcba4042827b36e27706200ca864040329d8010b1d89e0dd02b7c3f806fb840abe8dc090ca76180568029f32a1a84b92b0428f206cfc02753710ade5d3f506face88df10982d65260072fda26d0b1cd74370b39429a558f07e94736d0da763804369d86010adac28b30a7842d210adc41da4c7db94a069d6e52c1a74b92b04c579073c8026f36b0adcc8e81cb90b4fc99c2c6d44dd90c42cbf0a5fd024ff49c0d8c9b17482b7b4c9b81f7b1ce881d710b2a4031d8c010ad9820b3f000b4f49942c6b3cfec9b8d841cb726a5500ade48e1126c26d3690adc4dd10bc2cbd0a5f4e1c1f79141c253233b40ca8628042de90b0e835d88601073c81cf707096ea3e52c100ca02b7b76ea3e56c100dcc1d72078e43b5d86010acf829b40b3d0cc860c7542804031d5101073995b5d36e4a8174da92a041d7307cd802f720ea01de700980d9c2d302380b0fb1f6e56814210b2bc296f3ed26033323c1c32a192010ada88a435d90e013bd36aa7db95a041deb072ec1bf0a8db95a04f367078b4be82b3306fcc2ce92f175db94a04e841de0008e4ee0ec46d040b4a436e54a011e92300b1a82c3400ca761046bc6a81df400194eb86c48d8cc82b3a3770a6c0f908dcca8cf4ed42d220aee82b7e))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x10acfc2c250a00afa42e710a4e4021084c1298f2a0a8173ca82a042cf40b3c8a818b828ee2e607ab01fe6071b81c88d4fb52c6da85a05f0070640ace82c204662b93ac2b50a006007b0af902c88d8ae0ed02bbc077e01f397b20ae82992e4ac106262b7fcc7eba6a041b7f0ec7438041b7874ca82a06a0ae46c101e0acd02c364602b33a62af07a0750aef8ac8eb82e2f0828e646e1f9076067ac1aa9481b7b465074a01d390a6e81ab807db41d2d076e0286c0a1c0818058ac1d0accc2c350792b13ad0aed50fcac8e94f3f8341aa80749c80af8c29310a1ac1a8b941af5701b7a131f6d528107ef031d0c6015b8076e81ab5073f41d2a001d90f0abce89a0acc0c14292e0af8028682e206bc9906ddc2dff3f5281aa5074902c322ab0710aee82da70b2b0ee918c286c0ed643805db2d5281067941f6764db52a041d2606ac403f11960acb02c2e4382ab37e2a70721bd0a3d002150c810b48c1b720086323053a83b92b058e10868106cf029c1b72074801d7a1210a180033b442b2746e06d364854a92b041d38070f09fc9d02ca20082a23c2c2747a0aafd0c4a90ddca801ac6d8fe4a8cdfc2e20074a81d25073cd086a42c10ca84280441c32a14a01068f09ecdb8bf0bd02c7e074b07b89c170a1f81c3907eb1d7690a813ab002e60638542a0428e70b3dc0202ab80abf89f0de02ba0 (cond (Nat.blt j 44) 0x10ba9432a0820106fb8cd429b70a5a41fbf07f801fe807fa41af70a4ac006270c0aff01afb0a8a8f381f6807bf439c4942bb00b0c02a6c0a9d802e5454107c8c2c79a85db2b058e1486810798c2dad2029350a5a59d418662e20b4e41a0506faa10e442c106f8c02e440c1a82db1b042ce001b07d842ba91a7a8d954a0550ec42c107cb02cbd018082a2007bcc1f42c30078e01c8e06f8c05c2eb70b5cc01d90d010a588292c0b0b8054f07a0a7f41c2ea18ca4107ce81eef0b90ae8802d508410b0842baf0c29290a4f41a2eb543109041eba17e06ef4044c0b0a41e3043706b06ef050b2b402e480c1063860c6482c1a8db43a041ba602a0f6cac10c1ba406ee800a8fc1a01eeda84db2b042c620090a4c41e320789cdfcadc1fbf0083b2078dcae01fbe0063e30053e90040b6dc0111c800d1d40082ab0011c4b8cb90fa8edcb802ac7d82982bef06f0b6bc2c2b0ea482d6f3073f306eb02c08a83078dc5074a41da06370a1f4aa4bdc2cfb73c842a040402d6f0aee41b42afd0a946f2e23b506710af02cfb00c763204046d2e03b30a70c1ba822620e0b5b42bb70b5ac190af81ac2c272bf3e6078cc1ab6074941d7c0a1e41e01d2607fac1eb100d42706a0abe82c260a646c2bf3b237d0643f17cabc1dae006302d6b0aed42d6946b2be3b12ba0a51f00690b6a4390188a90af02af9 0x41efb143bc2a720770a207d944bc2ca20b1e029a0381aa516c16d090b81e7b3c2860002abd4b406b437079f002a148c100a952704283d3000a00a63f7781ef706ed42c6c1002190c010a9bc2fc1fab0b1f42bf324c943218c6013e71b23e3428079d490a0e800a346f509e13951c93f4fd1b07bd02b3b06d0b0f48d032a1ca01265474070b402ea11c11090bb8829772a10b1e42ba96a20793214aa07adc2def0b6c4192700d763404207953d28c063c4293a1bf3c28fa56c001fc1f02ab922c44f809d5a509c42ba90a3e5556b001f82efc5280b1a82c76372074e99a8f80ef420a9902dec3be101ba4271001f509c1eac0da9548042832001e01ecd26d3bb0a3cc9a01ba184da52a04af41fa6001e436990e010fe201f7e0710af994d4be032188201061ceea188641a86b42b048275063e41ff2007642404015080c107fdc7063e418e40a4b46ca1b690a810a3b14f8006e06c0710a5dd0f402ea19c10aaa82a360b6fae948424118bbc9b4186b0b5deea190a4126e07fac8981fe40d85428047e8eb898c886a542a048f82b760a39a1b694a81537001a87b41a42cba0aee02b720748cdec55bc07dc85e89801fe70a990b84b881ff00a0801d35001a01a47b018cee88b0823ea8db96a04ba42cb80b1e02bb60adc2a1ad42c156a07fa81f6da86b52b049995d8021880010a8bc21884201)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x10b2e01faf07d802c7433b3620b4c1484f81607ddc1f2047000ca85604ed13941d710ca5438042db63a9536cac100dc757043fb1da01c54db2b07b3f696810ec54380400ed0ef293e81999682bf7460501f603702e456d07ead1c02e2b0ab8c02e508c107cd82c6a4f7311981eec0ca8508041b6b3aa0759ccc16a0c0c763080431d8c60100b9505071fb616810acad5f402e44041853db1b042d6b00390399d4110afb90dcb07cdcd9caec94674bb528281eea952b21b0654ad06c107ad42e340b3f02cfa32e0b1faa176d2c11b506d84e80d9c3b1d8e010e5ecfda7a043fb18e013e6c6ed85a0405710aa9829be0b7e800bd42e081f2e50c802beb07ab81dff56d120002e82f02e531870af90cf0d854e90b41beb0b2889fc548fe02aa23f626906ce82e2a4e53fd00a8543041b4ac4a0af94ac01c419e1aa54a815a6064aea57ed2c1325002d82e0f00b85450402e150410aef8cd8ced653442706f942c7c4e156c2ac154f0aac1b34062ba85429042c314be37d064ec19267380a5bee57ed2c185da42a04bd81b32002c81f6e1020a1a10bc1eb00a6c92f02dee07b902aa6002c436a54e01110b41f2f2f3010b909402a551410a6b92e02dea43a0aa8800ac4e133d3681250b5b42a7dc7da95a044a000ab07abd0bc1e7c0b7ecbb828610b1941f2a33b07cfc00aa3fb26d06d8c1d02c64062 0x15aa75090cdc19c2a370c2db10b2bc28e6862b50b0428664710a2f42b200aca82b24064f0ce82b2e077f0e06ccd4d004226c1942a350beb02b394be3e406407efc28eb2fd0b4942a670add472f70a2f020ac8c193b33930013e00b5435052f02a3d0b9e41f614e7109ad1f150ec86c1064e02d74864db2b04047d182dc2db61001393fc4b80adbc2cff782a390b9d48ed0bc02190901064d0507cf13891dc9991ec2d618f6cac186db53a042db2531b20b04012e0abf82b6e0ac882ea1ea592814e43b200ad44c84c5398fd52c42a320b9b93a97a89891cd9ac025884c10b7852d41dea4b90db96380436e592013a64bd2b90b5fc2a25639542a042afc064aa192a4ac10a2a8b948bc02af12c12b1275538083ef4ab0a8b02e684ec5640bdf036d0860143f42e46b0abcc2e330bea57dc1aa64b29b6d2c10c8e91ad98c1de34b23a10b5e828a00649802d508c122b00aad0d50e8bf8021884812a337f32d2a20aedf23b69a8100490a9caa0488fa12902a250b9856842d7b0b28429ed00db9440402e500c1590dc02d908c1721940b05886502c10abd14a17b040b0a002e950c187a542a0429f20a290287b00e88df4aecbcc2b3786db52a04192d011c5490fd419a10aa86db42a06a576d2c1065a92ac29b3003d83e11a41bd5d91e418818c1fb44fe0b080df5d07da535232829fa0bdb02a6e) (cond (Nat.blt j 48) 0x107ec4fdcef828325a12350b6ac28610a1c0c0af9c5d41fb6921b20b04fa82e2e0020b4b400d200b9421040082b7e0022828a50026620023c6ac1faf0126c8587386a82efa5b50b5901f7b952b91b041fe70ea7638041f233ec00ea87404ec83b2192013ee0afa02d7407f945a829300b8a82d300a9f028793bd0b5f81fe757d0024c1ee6004350e801108c00d09c01090b3c400c2cee00317f0a0e80085f828a4009145f0c802b3d0c2eeb0bb9429210ad8c1f356205640b9dcf841826fb96219040344085d45d85dcb3870c929bf0e9d6c5588ed0ed82f250bc8ceb400d6e8018e9c01c2e300060b8d40142e600040b9a400c2ef40033b00051713e50045ab0034e00025ab00bc45b41dd4894b92f50c53b42a6e0baa80258c8411d2dcec0293100eda86056d12d13c93812f93942bfc0a98836a5920146a67a0ace42e73fb9632905d06599e81fcc2b2e0b99028e75ed0acc02eb80a3c1086542c142d83a942a0401662ea0704fb42a082eb55724eb0ac9c2b2d0a3ac28f33ec0a6a42d770a3a8006f4fa4294e50a9982ea24fe0626d50c663207cf02e02a618ea4ac10a9bc2d330a8ed3bd3cc1b600ade489c8a001631642e713e4274e30a9902ea03e43bb42a0b6d02cb20a1b999c2fa50a3a4286a4752ff0a3842b240acb97995a428e000c8430041a2444310c42015360a1d401612e413b 0x10020c1ac297800306352c0030ab8800c707ef400cf1ea07fa000ca52c0035f10050640a2900219732008101c293254e810060ab8c0181981abfb254a410051e006407fbc010185607ec800c6f94ec00c2f670033ff0025f80171ba65e0666020aac028b30a590fc005581b840c1b90612418d60a0e169c8ec0369d5c10b6c028745be0a19828205e107ed8ff8ff060b5c82aba0ab902ef20a1bd2829b150e810b7be9fb216810e50e20a0cfabf716810ea5438040486c861b36d14092950a1bc1ffb5bc))))))

theorem ok : empty (outer blk 49 700 50 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 49 700 50 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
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
