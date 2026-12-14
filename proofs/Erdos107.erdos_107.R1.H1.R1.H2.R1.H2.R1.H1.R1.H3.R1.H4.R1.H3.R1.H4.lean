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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,false)],[(3294,true)],[(3567,false),(838,false)],[(3567,false)],[(291,false)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x400a00edca6804007e0edc76804007c0edc95804007a0edc8580400780edc7580400760edca380400740edc9380400720edc8380400700edc73804006e0edc63804006c0edc82804006a0edc7280400680edc6280400660edc6180400b32c03fb6d410021000b02003fb6cc1002e403f72c41002dc2b003b72c410000003fc100feda50406003b7290101600edca20400a300edba70400a100edba50400aa00dcba50400a800dcba30403003b72501001e403b6e541002880372e5c1002800372e541001f80372e4c100000037c100edc8404006e00edb8504007700dcb8304007500dcb7304007e00d987304007c00d987104007a00c987504007800a987504007600a987304007400a98710407003b6d941001940372d8c101300a98650404402a618c101100b97610403c02a5d841001bc0321d941001b402e1d8c1001ac02e1d841001a402a1d8c10019c02a1d84100195c0098765040063680261d8c100000033c100edb55040280372d4c1013009875504068021d95410180087653040000009f040372d0c100a009874704044021d914100f0087643040100261cdc100000007c1009873504020021d8d410130074321040440150c8c100000003c100876170401c0150c54100700642150402c014c84c100918010c854100710010c84c10000002bc10043205040000010f0400c840c1 (cond (Nat.blt j 2) 0x48b661d48641008fbee508641008f2a6108641008e889e61d08641008e3e9908641008daa5908641008d079a61908641008e3ee4c8641008daea4c8641008d2ea0c8641008caa60c8641008c2a5cc8641008b87d661cc8641008b06e2618c8641008abed4c8641008a2e54c86410089aa54c864100892614c86410088ad94c864100882994c8641007f87efed0c8641007f07e76d0c8641007e87dfe90c8641007e07d7690c8641007d87cee90c8641007d07c7e50c8641007c87bee50c8641007c07b6e10c8641007b87aea10c8641007b07a6610c8641007a879edd0c8641007a07965d0c86410079878fd90c864100790787590c8641007886fed90c8641007806f6990c8641006f86efd50c8641006f06e7550c8641006e86ded50c8641006e06d6550c8641006d86cd950c8641005942f7fb6e82410058c2effb6e4241005842e7fb6d8241005f85d6a61d8241004f42d7fb6d4241005e85c661d94241004e42c7fb6d0241002bffb65024100686d50c8241004cc2affb6c4241002a7fb6842410029ffb644241005d3e50c4241005d369084241005e260c84241005d85cfd0c84241005d05c6d0c84241005c85be90c84241005c05b650c84241005b85ad90c84241005b05a550c84241002b03b72a601002a83b72a201002a03b726201002983b729e01002903b725e01002883b721e01 0x1fed976904033c275fed876904033adca876904033832ffd9876904033632ded9876904033432bfc98769040332329dc98769040330327fb9876904032e325fa9876904032c323da9876904032a321ca987690403282ffba987690402e723ffedb95904023dfeda9590402e323bfedb659040239fed96590402bcfb976590402baba976590402fada876590402f8ca876590402f6ba876590402f42ebf9876590402f22e9d9876590402f02e7c9876590402ee2e5b9876590402ad225fedba490402ab223fedb9490402a9221fedb6490401fffeda6490402e42bbb9876490402e22b9a9876490402a11f9fedb5490401f7feda5490401f5fed95490402b1a987549040274a9865490402ada9875390402751edfedb4390402731ebfedb6290402b02a7d9876290402ae2a5a98762904026d1e5fedb5290402a1a9875290402a827f98765290402671bffedba190402651bdfedb9190402631bbfedb6190401b9feda61904027e275d98761904027c273c98761904027a271a9876190402391b1fedb5190401acfecb5190401adfed951904027226998765190402311a9fedb4190401a7feda4190401a5fed9419040261a9874190401a1fed6419040175feb6419040225edb64190402622399876419040179fed54190402359875419040175fed62190401f6a98621904023822f9876219040)) (cond (Nat.blt j 4) 0x1467879643a040465879543a04046c768543a040461987b62b040468876b52b04043d987a62b04046443b876942b040462439876932b040437879642a040435879532a04046c469432ba1b040464842b91b040462642b91b040466a32b91b040464461432b91b04043ca42b61b04043a842b61b040438742b61b04043c932b61b04043a832b61b040438732b61b040436433432b61b040434431432b51b040432532b41b040430932a61b04042e832a61b04042c732a61b04042a427432a61b040428532a41b040426732961b0403eb874951b0403ae864951b0403ac862951b0403fe832951b0403fc732951b0403fa632951b0403f83f5432951b0403e63bd876941b0403a0863941b0403b9872941b04037c862941b0403ee832941b0403ec732941b040376862931b0403af879531a0403e63e3432861b0403e4532841b0403e2328741a0403e0328641a0403be532761b0403bc3b9432761b0403ba327641a0403b8327541a0403b6327621a0403b43b1432651b0403b2532641b0403b0326541a0403ab432ba0b0403ac321b40b0403a7432b10b0403a8321950b0403a6321940b04036b879510a0403a2321760b0403a0321650b04037e321640b040379432610b04037a321540b040375432510b04032727ffedba9904032527dfedba6904032327bfedb769040279feda7690402fc277 (cond (Nat.blt j 5) 0x1edbfa9b0404b9edfba9a04053f4b7edbf98b0404b5edaf98b0404b3edfba8a0404b1edfb98a0404a7cbfb98a0404adedfba7a0404abedfb87a04056798eda7a04056598dba7a04056398cba7a04052b4a3edbfa6b0404a1ed9fa6b04047fed8fa6b04047ded7fa6b04056287eda6a04056087ed96a0404fcc97db6b04053cc87db6b04053aa87db6b04053852f987db6b0404f4c97da6b040534c87da6b040532529987da6b04053087dba6a04052e87db96a04052c87da86a04052a521987cb6b0405284ff987ca6b04052687cb96a04052487ca96a0405224f9987ba6b0405204f7987a76b0404bf437edbf95b040435edaf95b0404fa876ed5b04046a76edc5a0404f6876db5b0404f4876d95b0404f2876cb5b0404f0876b95b0404e5987b65b0404ec876b65b0404ea876a95b0404bf987a65b0404e64bd876985b0403fdedafb4b0404a33fbedbfa4b0403efeb6fa4b04047f3f7edbf94b0403f5ed7f94b04047b3f3edbf64b0403f1edaf64b0403efed7f64b0404753ededbf54b0403e8ecbf54b0403e9ed9f54b0404a5987ba4b0404ac876b94b0404a1987b64b0404a8876b54b0404a6876a94b04047b987a64b04043e986a64b0404a0477876954b04043f3b7edbf43b0403b5ed9f43b04047a876a93b04046f987a43b04047646d876953b04047446b876943b040469879653a040 0x4bdcc95042810dba8280426084201741b60b060a9d0681017883f44c54940000005f052ce996d52c100b7541045bc21d50e01012acdd42a550e01ca9db5b0401b24aa1be1e64f247046e00b954506e17e52c1172a6cb95a057e40372e4413aa1fa1f876db43a069b2d0e8100a632604298842013f217e0b80ed76280404a00a6543804029d8c8100a763404b0eda63804b2a435506e42c1b954109052829b6e5681006811e0ef8d8048802e15041177a76b54b069ed50e811b10cb87380429d8ca013fd27b0a7320807e5504241326410a04052552c3274e13a527332900feba50403b2e8c100cba72054ac1bc01d90c814435d90e010e76438069dad96c1a76b95b069db2d6c10a87438043d4bacb9c0372d4413bc0db6438054e436e60e015a946e37232a1c184190c00b9543047ec7d5d5cd17917b3d0ed1b96f54b0520700eda728043fa9ca010803b52f54af3732610600076426041d90c201769db6d6c1a76ed5b05194da4c869dad42c100b9513046ec02e550411f01ea4a58ad46c140b16d16f964b51b07b550c24142d07641080725b552c1125941b50b069f258a8187db43a0429c842010ed8728047c8000a87340480a832080489cc9d04281641b50b04047223c1601000762108048991c02a1cca0113d0002e591c176db94a069f2e5a810a764380404bdedafb9b0405634bb))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x400000bc156e9950241ba65419054d01d5042013712a10600660087324043a1cca011b564c57f0765328054cad02c1a41b40b04ea9c51a64057b4a3a64b40b056527641a04214842015aa217640a04dcc9c4325c860197db32a0403a996d0ec1437013a1898a643a0402e991415222700087326050b42bd9b832d90e0100b65410509508d9902aea5d50241a975419065d690ec1073378087210804a98a653a069976d2c146f00ba4130402d904c12bb972a41b04cc83b65ca010c97328065f6d4e8101398cda5f6d9681ba64109043b65ce010764b508732080400794393270c97438041e94b18c54894800299514197db64a047a03b65d60107a975a64b0403ab3b900b7653047804b8036dd90100db8740402fb75db43a043254ca01c9ed75a0402f733b0ca75380419c5190f003715ed17bcadb96a058bcd817e57fc1a0ee989cc98ca75a0729f592c14ec4384a0a990681097532804184cd004212f100a7434057e4188fe8da97a15e8032e4c8126f009832604ea800000fc10614f337700cb982046a818c188ee09c8ec13e2632dd681985b64b05d52d82c1754b61b04215042015e0e9d06810983108048087532805d6d90e8100b7535054c12e1cc6d82c1406ce0a9cc681a8db43a04500c814cad82c132a36d4e81343b6a0a010026150e01098532806152986c1a85b64b06152d82c1 (cond (Nat.blt j 8) 0x52bcafc36ea0e0100eda840402ea54c100a9832051fcedc36e50e0100ba947056f43b690e011c036a50410ca9438061ea50e8116d16b0600b9623527271964b50b0478c794fd079caa7d943a046dce0bd66142f28c01ce54a8fe0bf07df729d96410097653051e836590e012e952d6235eb009641304025900c13291be3ed602c4321cca010ca73280499c9fc9c52d45e65ad50e810dba728042a58ca014243f20b2ed5410905caa50681ca9d54b0400660ca873804a2ff2bd5bf001c5273400da9530472a1063011f119036e612015ad0ca8438045fc1b4e4f63e47303a83781aa313c0d72a4f8276638dc862190432190e01184d8e256909f12a93e8bc9ea86d95b06a3650e813d9568067418497d94a84d91b054328410a04584026b0ed8738053b8ef072e02f20615b65a1b6d52810627958c037e36e00b95150402e504414ec46e4361730610eda9880400001fc13f467e12aa95db4b055dc9bcb9432ea1e0142ea1886410ca8638054e990c763280439d8ca0176ca85a05dbb65681a85db4b058a150681954db1b056f402e440c13b4832910b0438c32a0ca01017bd6dcf8c680cec5b4d4b3261a8db54a043b6a1e01012d8e9158802ea114100ba945061b6e92810dba8780402a50c810ed8638048e09f0ce949802a55141007643406ea544241076320804ac0ed800e55770e823567c 0x11e895a743a04388254c820147446e0db7538041946b87806bc076876e00b74130402e504c146c4607f30cb9838043b660e010087322054dcdc4b8d1c56dc012a1b6d6c17e11a177a2bf5775313f3a8b643a046b9988cf8057f5373f3a8b543a046b19a0d8807b025cf5e80a0e00ca8648045f0b317e00261914152163700ed984042ad463037e0d7632805b76db95a0429c995ab1aa9aa0dc83946999e002e500c147322a36cca812007aa7a872d73106106206307457b4ed4690756d8c4299a5310a20ca8628042dc32ea1a016c026189410098635057b460be14dd4299357d67342923e6a3821940b051c8db032a08601a8d932a0406236211cc9d5845ecec407a177f5282f057246006b4e406c498a01f4036a10c100d8746058e93b8990bf14e9ea19e90916f8194842015755ab28db4dd5db2a0e815fe5fc2dad2a36e52813213230ca85280432a14e015390ed7528057a0ea214ae46c1134c7db85a0431d4ca0101dd5dccfe95b19c15990d1f4b8060197f01c42ec29001d8c9010ab0a522c669a85d94b0429c1d01d46d46faa36e56812b76330ac1b301dc5dbdbd0824a5624306d2d1c0098647057dc1b04a8d954a0419c3b6a1a01019e14f0fa020640637a50a53e201db14ecf9c03b655416ee00eda9404036ea481000006f054e509ccac8991492ad300da963051f8000013c14b3)) (cond (Nat.blt j 10) 0x1766277217c0de09d8b981ac2d47de61690ac11e71b31e62210c97528065f6d0e811bb00186973213353c53413b0ca93280772a5964101fa4036e9901060b5ca18997d97816987f002e9d84100b76030402e984c147f07b00ba6230402e990c107c22b5614a54f73bb26b06089fe836dd0e016fc26926d1f515ca8fa002d500c16eb1b985a643a0429554c32e14e0144cc418c7f47ec8f0000a9837051f4995bdd28c3f002a615c147e7bc0619920a1443a60ca0132d56932b7ddc69f6d0e8195cb43a040254c98116169cca81852a61b0549025484201011d890cb8528043b614a0185db43a043ca7db4b047c07b48b53880471009832404260c82010c9832805eb07c089c0060d5fa86f92fe632d0e8198a743a06636d0e811a073200da741043b6616017286b0c9db43a04ebe61698ac11750ec93280654a986c10ed952806576d0e811b898a753a04325d4e01a75b64b07276e9e81001bddec5067103d19fd2943b661201a86b61b04c856dc077800dba820418de12c00ba86305fad3d002ea194100dca80041a1df1dcaa36dd2810755178c02e505c1a86db4b0528462f9a8db64a05500da981059f51846dc3a802e544417f6c86db5b056d406724ea6ac5aa56452a1a000b761306a12d86c1a64b61b0402e994c1a8b654a046bc1f4cfda85ea0e8c3aea56011f100ba875051ce9d2d86c1 (cond (Nat.blt j 11) 0x10628979da9d5d59a4186500cba860432e19601062d16f41f8036e1c0100b874705cf46d8fb58d441f20cba838055b003aea0c10f000183e4fc1230af5436ea16013ad07a0bd98da75a049d4ad55a8027f5e93750619418785ed7bd5bd2bf7713f763567d77906495ee5ed5ecd6942dd90e0147e5b40fc3436dcca011ea5b90645b53c369cca0177462c2a8a7b643a04942b2be45a97b643a04325cc60118a8845ad06f0dba75805d6990e8100fb02e990e012766277b73b7014f96883b09e007a727376d5797a94730f10d8732804186b5e07b05b05ae1bf6443a07a42b2a65f43b07e99502411f357e009bdda55d5e951bc5c9ea56e4d9418352af061b8ebcab490d98328048b5db87f9a6200ced9d897e8f3444d2654ba0b047c15ec026c7665727a246c16f2ac13a0cd908d823fc407a87bd5e807a106188888aadcf4ab88809d15e4077cfba640904b5730da632804006198ed499dd855b5df519c5a8e8df94032608812a67a02f41fa2a42257784605fc0c76438056bccec182b060f04cc02d900c1715815b87b95ca6298ca811ee1e61ef1c9b07e832e5d60122c00c9752065ee90e813387b25ecba6f43b071f6e9a8100fb61f2d96811ea65ba43a04e8d79c073456077043a1bc77463852627a5fa0609436e19601061995bd006098ec57bdde5fc43941dc4c0dbce849ac3b6a1601 0x72769d6811362f113795da73a04056f6fb5e9062f436e5ce01063c4b8c0325d5011362ba974b61b057915a9780bb2576dce8112613112a13012c2a212e00be1ab8799aa8aa41810f9ea8cd832b75e62bb2c029905410687213ef12a78800bd9aa10f1e33406676c2a77a84f6664060d054660786ac063b4cd8791db87e50e81866187209fc43eefba65490419929436994e0127c5ea0bf2fd2ab001d4bcda950e5b3310637692a47a5661060c4037298c14624f2063a5da87d50d8186200c98520661690ec10085326049e1a9432a60ba2b927718029904c16f800bb49f9dfd3b418e47651f006f67f43354cadd76327f2a5063b0cb4029950416a600975340442a997da43a065f694e816f347d56977326c2f20ad00e27977a4e826a4202ad67a40c98182e061dc18bf3282a56f200dba4106597692c1729541a072576d2c110bb4ada1fb6568195da43a04027e7632fa2a20ec953804a8ffa9042410c9653805ca590681c96ea4b0402fb7ad062c88e89c51acbf806b85a600dba6104bdca80be49e09f460f45a3085320804e84c9d84281974da1b04029840c17bd025f699681975da4b048c568802b166717f063f04b89c0ea55ffee99064101ab55ec8fd28c321d0e010c18ad3ea3fc0609803260c8100bb1df89d10f0bbc36990e016a323b4a15f97e94235e300dca730579803b6a1c1)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x432e54a017661a500ce4db402a615416b64622019716a23ac060f9cd83b90e5da819637625be6fc4b4160a62b61b06996d92c116057c17f4fa53e2fa3222f33ad060b25ca986c11a03345273271a1066ac4d41b46885e018ab1a61a51a306b63333b0019396ee6aa4a86a4368064cc19614e0064d5a9831a65c3b6a0e0101299cf1d818c9aa0192600db96404196a67b13c00db982052e99e11b802e9d1c15a96e93633a3060d5ae53b4e99bcc5fc8c4a063fc4e44dd2a5cac3950c0196077f00da623054c12e8193367a0b40e30609035205226c037290c10002ea5981065919d438c19b1063ec032ea481061f036ea5e01064e19ec2d836ea620173a62837c060b836ea5a01065889e82f436ea5601063e81920065d832e6160116c0cb875804dec192947846200b8737059cdcb5bf5b9c5cd6955944b5494a90bbc21d08201a72b61b047119b42b0369d4a011001d4c841368005c0d903ec48805a30ca7438048d06942d8f7f21374ee138011bdc95684192c066b04cc0254c90195a642a06569d0a8195a643a07b59082417ec3234e895ca72a044e8187713666f015e999003b6a141473064e18fdc957cc369d0e01062e01f418f100db87204193063b5755a10cba738045805e4be57a97b8513733998db73a044ac4c04a99a54a1d0681061c049a57290a8101bf8bd57a8be04d418622a9 (cond (Nat.blt j 14) 0x5395c47c01d88df8ec9ec1bf19f92a019782c1b8197f60306694361d0e0157f5a53b2079061e418f35b90d0b8801e98df0ec1be92989065f5de84c91f5fb8a2d9c8c5f8065d9eb99f14a1bf09f9d802b0827c065b9ba92a1ba1bd803725cc10aa0c1dc2fd4955f418ff6e31a5122c8dba7a044803061c003793ad7ab6795256e50a87a36f74a3069066c9b8c6917dcfb4187f066904bc437561753d65b84684fc0cd83fcde0186f178ba7f64b05d4a986c113401ce8dd8ea9bd128019903ea061f04b12e018727f424a2cd88cccd38fb54e8c67a32a3694c4c43b9200dd4ea5bcd1fc036e61810a46e477e065d5dc84a91d5f9836e18a0100b8613059a032e10e015ed7a3671061066a9aec5f17bdcd4b065adbcc18e31ef00dca8304f9018764fc4b22211b700a9833041c9aed76b734186b7ed859643a044b61ed90a81859642a04ce0ca4310f8d4c3e995064166f2ff33e2049838c700da8df9df19a8d9418666e847406591cd12b1cb9dd04f45a46e4494294c999a0cf470e746700da4df5ced2ac03e99141060a9cb1b991c9800b96430418635a3065c8cca5d6d92c13303a307f0db972805fc42f4cfbe99042413b101b851b4193d4ed378062e4c3b7061a4196e33f985a64b05498021509813b82fe36075ba64a044cf276dd68197ba64a0432550e010c974280656e992814b1 0x14ec53d06e6ff3ab2e687eb65a050c4fe407bd068a01873076420805190196c1381f0137eda42090418b3456ee17258a814e7065d0c9d58004630688818eb3b63b77bb0b83a01a557131fb41821067e91844b0ed0abcdfc18b56231341353ac2c02d905413be060a88007652006a5d48641ba6521904fa48e83b6996016e8a64db1b04598192300b610305be87a0598eec07b9067e95a442a74391e60e8752804ea54c00067e159c032a60412a47ae4366e63a037a1e352e3a701fd5b8deb4dd01990d419c1825095b578459c18a9061b57dc185f01fd1b8819818247ac062f86c9f80dcc5e138c18347604ec066f10d9ed819f7434064f1294186c060797d818a80629818a43a7c96da4b041e89066f53d549ee5be92c100dc8630436194a010cb9658071f6e5a81a96521904196131d7218a81017b4187b5a3061fd0b5eb4da85bc3b6196010ed875805ee55ec8a985219047c4600c865404bf032194e010c8520804cec186f00532020418ba35b807b803621677b30752108055d1e99790187257a061d9cb92e819aa42412596e92c1535c8db96a04192a0179e1f2596810c965280418670649c1d4c8201c8dba6a0418b17af6b7652ba1b04793236d96810c853280407b76a525f9ddbc19ba16819a9c7a964109052840067a8187f0098643056f836190e0116400d873404bb5a88360c8201)) (cond (Nat.blt j 16) 0x1002c41a615b03bf06181fe1ec9eb9eb1cb94e01a28084a89d45c96e0cb819b2195f84a46d4187063662c585ac18f4062e02b19882a800b047f060fdcb50a01aa60629c1a3a068e0032a5c4113100a87470418f97a9535068951fc19313bc1e17af068f96b456334270ea1b25ef0085436043a95e9284f9c19b64291b21fd2292793ee0ed72806481090036e99411a65357690b2fba6109047942c803b81bd0aa479068e819233ee0653c18b16505a333b6630ba064bc182d7e73ed6773f31018e95f10e05f356b0cfe8ef508089cfe50945fca1423bb4747f9464011e8192c068c4fc0a47d4c0477060ddc95081e8d4bdfbc1a30479062c5c9c4f8ff4311488689c8c9d053fb729240068dcfad1d818367243ff7a252e478064a81a2f28186a641ba0b045062bc4f25d2e86c14ff17f720271975ba4b051e1c961f6d968110066f63b77d529067e51cc1925068a91c41a323f23363b53f81f41f2759643a04346b3e8654ba1b051d0a00eb4ecd0e47d00779525067d5f95bf45ccfb832e5ca011ef01ddd48c19f33aa07c46b2a917d5a301dd9489657607b068ac18f43bf7e24b37f63a91ae4f90688d1b11a819721bf295d019e47fe7b8668964ba1b0658ae86c10686f83e910eccec87d4262a1eb3e13bc32d0b23e23e7060d1616d06b7204330199418b9062dd55bf0ae5e106b16c (cond (Nat.blt j 17) 0x5eadafd5a01a7d629067fc3d99ecfd9fa50b1d9dcfdd94eb0ec418803ee51412019605b486db43a043b618a01001ae87f507206af01b0192d4b3062e5e9cf981a793b2060acecc183d3f221aadaf50b169819ef06684197d5a05645a5067dc184cfc7a86b54b061aa552815affba951906ea7d52c173f0da943804182200ce8fc1cd419297d0a1ef4006b841abf069c9fb81ad2b01826062c9e80eac18243ac372065a0fadef81a68060d8187c06ba8df01a6a065f018684fe00dc95304c007632605b81af9ab9ab018fc063e818ee06788193e6a800b953505db2e4e813603e94f2067d018ea067cb1f6e5681572b6e5e810c7543804ed8329d4a0175db94a069d6e52c1ba8f94b04cf96940370065c031950e01069951fc576cb95a071b6e568100c76220419fe011ec18253ba36b4e362e57ed2c1fb9540904192f065410805dc0192267cfb94109043218ca014f472aa76c95b041d8c4201066e32b6e6281203254c6010d9532804014c40c177efb95109054f1bdcbf21aa54e811beea5524156b00eaddf81a28a95b43b06e57d0ec15f8065f0ead4dea1ad0ec17212f6001a7d468061b9cf0d9df80da1fb15881a357f233806ae1394dac0321cc815ef00763220419e07b873e09598dfd6c17a97a01822061998f948dcd007b7061adce5effee55064116963c6f0220061a31db656c1 0x1060d02cd3d018fa7e806cd01b2e67a068f0d8109c70a61426ec6fe46d06788182442e46f46b065c00069f1d060cc2c93cc1b3306cb59e41a3b33f063e4019440810c86108041b673e1060e54e42b81e019a7064d41e9fa4197b6f572507b07c56f7a557c07e068d42881fdec42980069e5a060c02bd3c018f67e4423064f83065a8ddc195e6e80076424040069dd8060b82b53b818725e806aed5ad9d825a8063b81b286706744270a7375001a765c182d0ac4ed061c579c1aba56a6750619c7c85d4183557c42c77d7777793e247f5bb27c46f4b2061b58dd9bd9ac1a2d067a418ed062941a002e540c157c3f0092901a283f10cae40069d0758197506db95060ac2a93ac18f17bf42a7fd227181923066d559cfc2a6d50e813f01080ca963804fc3ee5906413f25693f1072001afc13606b9829939c18ed7bb47a3e64262b638f80ad48ac818a001a6e06bec1a6f00fb96504f060944d01ae40a44e5063adee51e0f9109003f2e5c1060a01a266a85752f80a964380489cacbed9042413bb004310106a52d46c10c9310804ca504281a93b51b04aac03fb7ee43166a5763418bc5ba63e3f5001a6415fec1e92ecfe9fb50c19a418e17af6b343406a85b8db9419a906696a5ad52c156b87a963a058ac1a210f83ec095cc1aca062e5fa56dcfcd0d10c01935001a6100fdb9705fdc1d92dc18bd))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x14b4ca6d95b054061a032990e01851b90b069b65528162a851a043b698a01001abb07c061c83c54c81938060981b724818a4471061901aee4256e0473242a190e01062d58ac1afe6b95ae066adf85cd42a0386b954a057f0b7b8001ab706ae1efcf062f41e4186f0ee52f062cd8a41afc6e100985130432e1460185b943a04187e6b45a906de5ed91ac183e06ba0ffdae91b6a2e50e8147806695cbc2881b6ba86b95b041a2006ba8fe819c186e069b019fa00954150418e5060841fd69c2a18ca010b486b943a041a6b0cb8628072a3656c17ad0a85438042a14ca015f0854b90b041830001aaa06b061843814841b613f1061a54065eca00fb9550487b07243f507706b066a865b00bd0a800954170418b77f706ce518d5f5a956ab1db6d6c1069981a62069f8da82b00321c881382a02c9cdc182b065ed7aa1b6d4e817a4069001aa40deacfc019819a53819756ff07210194183b0ba4fb06485fbdc8c1ae10618dbcdc957b81a37067957a16b01859b436e58e015ec06989ea01a3e1390a50a80b206e0025b31818f9001aa1061810a019b406af818818380b74f8437060a81ab4061c818e806cd8fa0fac32e5520107a6a50679c1a6343807956907107b561073069ec1a7306984193100c761204031d8c810a307007e7a76f942607f068b419a90750733ad064dcec81c97e41d00069f5e (cond (Nat.blt j 20) 0x1681a31737001baf06c901b250e6062f04ed5f0192006ef01f018ee4bb062b81b3846f72a4bd073065c06862b91b0436a18a0167606680186e06a864b91b057069a42d818bd06aec1b39068065f43bd9cc1b661e806de14b01927610fc1a351f57215f6067cd1a57f84959b17a97c836d50e01001baa06c8150699c38418b71365774b6062a41b33077063a51a9c952e07981b76065f4186b52a06495643d068cc196b06cdc18fb67106d901c9d067cd3c92eddb2e96811d29d2f108aa12e46c1a85b94b052f6952e46c10da543805bb803e551415f1068952a019d2f8006e8c1af806be42e818b012f570063d19a81b3d5819ec07006cc1f065d1180e069817882b418b406ac83997b83f01ab4643298ca014b376cb85a041a41826065e86f41b6d065d01862521063f0d434068a87a818e06f600cb872041ab506585ec41a634ac061fc1b2900dca81041a32a3652c1667068854b91b043ce106e42c162a841a058ea106810cba6280540f3a6b943a069b6d0e81069c1bf8006dd81aec06306c8d20659c2b418a3122563065a4183706e8c18b54a2061d41aff4366f14a4693064dc18e763d06cc06c81b624f6063c402e59001428067f86f9e81e881a3873a009854106a2e552810b954380504b863207100b85440432a10a010da84280432e18e01a7cb86a04029d94c1625635066d41a7d 0x59a0197006fc998daad8a419ee00506d8003f6e4c100306cf403f2e4c1001b3b06cf03c03f418f7063cc1af51725b34a34f2066e419370639418a76ad06dbc1ba00b306495ced6898c01a2d33707106a8d895152c158e32b6e1e8100ba737041afb5f8a6cb85a04006f881b380af0668dfccd7b30698dda41bf10c1afb0f9063bc5b96bc1bed065fc1ae7467067c4193d4ee063841b6b06485289cf53c01b41a7f7bb707f81bae066d418a356206e475069ac19336a976112c093811a91ac4bd1b41a3346e12b46f12e5a06b346c001be106cd01b3731ec81a627680ae06689fc83e018ee16d5ae064c9aa01b7b06481cd98ac1a284b23ad06fc1db2d0e8106be71f6d0e810ec73280403b29d0100feb97051e419c1a79065430807fa50c2416c1aef1f606e9819ad061ed4e8193506646d0698dcca8e94b05a89daa10e810eda76804006cb01b2b061069cc38018e706b9428c1b630720669c3e43b418e31625a30649d9f41b70063d5cad88019fd06fc138818b506cfd1d9cc53901931069e43e846700a762180431d8860106ae41ab112d501dc1d81ae54ee07d07e07f0a0062bc006ca43a818e013f470781a705f20a006d801bc19a45a006f8018f24bf062c81b3c47372e4e1077065d1f90192e06490a00b86550402ea19c11298ae46c142a119e41ac206b841981e41e94061d41d8f077)) (cond (Nat.blt j 22) 0x418e7063cc186d064dc7814c6d02c106582946d02c11366fe862a51b045f402418c184032a1d01ca7db6b041c3c004243b610e01004094ec0101ae50065d6ec021b0711b5007074700181cc18c0141c9c9001818f700b3c197e00a064cc03419aa00c067bc02c1a2400a070c8025d9541008070c13e801c1c38006070e40154dc0141b3d00606f8c0193940157d00158c40101bf10046c9a800c6bc0088f8008a9c06c1ba706dfc1b6106cdc1b3106cb41b2b00cba32059c4abc193a4ba4bc065d81974065b1bb9bb03ee612014c1b2d06a9c3ee10e010c3aa10e01259ac19ff7e166206ae41c2376b07263b674522681a6363063a016501ba206c98aad2d819726e8067b818bc064d92e01b2806cb01b7a141a7e7ec29dc04099e019a007089da99cd485aec1a62067f98e40541b2706e841b252aa4b50659c197106cadefdfc59a43aa1ce0118045306dfc1b232a84b306c96a32e5281069e9fa0676c06dd81964534065b83ee60e0100cba82041b2606ac81ab07ba53166406789193abee628167b0ea832804186a00d06de41afd2a24ad065a5b8419e5062cc1aff064fc1b2306dcd8f01a3919eddfa5ac99841aa966a00feca407fa9d9641066fde8c3a9cca01060c29f2d0e81008101b7406be09f52a0196400fb98405afc3b5d8e014616ba635068c819be062b019264a806bf01b6a (cond (Nat.blt j 23) 0x146ba96b51b0432a5ce01573468063f06ed8fc6f40070881cc1d42902981d838c1e01ac39c1e42882b4a0628d6c9f8dfec1a796f60699418a90db9548041b741ad068c06bd5f5195d95cd169019fa1bd064898a98c003f6d5410095432055ac186e06591cd42a5cca0157973697b543a05bc03ee5ca015793af3b757cfd54109046e55f032a58a01001d01e01b82e81c019c2f81f41f01e41b4025d51c106cbc4072a5fc5fd56a0afc1bb7181ab74bb5e86f67245a276dba5a053dd6fdad9506c91d88c1e100a954304d641a271f606595a1f8064847e91223381ba106bdcf73a06084192b406e800b606890036e55016fb01f0670b607706c0b80b4071072c40361d0417eb1444f21ec0b206ed4186d1e306e841aff1e5521d7fb94a047981aaa0fd7528040741981b82d01cc1c81bc18c1ca07ec06eb92c9fa003b61d01072b96d81abf35ab41afb061a42b86f0c73976da94a05db6a568100a954106ea5506413419fb1ea064e4e1ec063d47b851f700a9535041b7406baaea4c424172c7f3063f61b690e811ab01a7221818fd061dee94c4241065aa1b694e817281a8063cc0062501ac19c19818d706ad1a881af0060f86c402ea55c1071cdefc1ba14a57bb6fe0ed8718043b61c2014755754ff5a77e5531da95419055daea5502411be064b41b3506b841a3dba94109046fc7aaa56d06c1 0x400c20706a700360192600260743100206b0f5233009060fc1c330c1aeb0800e80690c3c94d98917f401c63018c2133221065dc183d070c41e4193d7a52353282740040e52350050e60ca9728040108065f401080ed63e0040610f75ed003283ac2bc00818520170e91023d6e58e81970004b42e43b03cc2ec4a591470602decd3f58bc186d725301bbb06afc196f065a419335b45b96714be7a06777715e80057deac014180015040c10040ad5bf004587b001157780035019a6002074c801240b00e30ea1200b3246100372a4c17a94f36250618dbef72a5464106ad019647715ae7fe5ed00a0ac382f03f570b13120b00c61fa0ca9538056ac182606da0196206fe9e89db18b0bc41ab2067897958b57b01b2e6290110e50b90af402e82b952845b21f800a95440772a506411f00608c1aaf06fdd3ed78819355e9629626066fc1b2b62a002b03882d02b429c6202e02dc7b032590e01062d402590c8147bc96db5b0525a406e9c1aab1ec775063fc19671eb4bf6701ed1ee1ef479005301b2a0050a773f0040a6621004061ac0183c0f005061f40201b6e00706dbc0181b7000506dc40101bbc003073cc0081cf700e0800a507b0a20b007a0750a90e60790629875b57e67fe06de01a7c068d06cc47397661ba)))))

theorem ok : empty (outer blk 24 700 25 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 24 700 25 CC8.ok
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
