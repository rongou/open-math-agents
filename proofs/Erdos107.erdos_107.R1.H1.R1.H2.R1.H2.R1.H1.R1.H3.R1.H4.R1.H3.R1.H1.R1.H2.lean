import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,false)],[(3294,true)],[(3567,true)],[(838,true)],[(1127,false)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400f80fe987420904013bfe43209040139e94320904013795432090400b5edb910904012e0f498761090400b1edb41090403772484241003ba61c84241002de61084241004a790c842410049e50c84241001a81e03fb72a01001a01d83fb72601001981d03fb72201001c83fb6a201001c03fb66201001801b83fb71e01001b03fb69e01001a83fb61e010190fec878040601983fb71a010150feca680400620fed768040443fb1da0101e0feda5804039c0fedc38040683fb5ce010090fec6380400ab0cb64380400a90ca64380400a70a6431804000000df04f00fedc40406803fb6c4100500fecb10401003f72c4100000027c14c03b72c4100400feda604000000ef0403fb688100c00edba70402803b6e94100800edb870401803b6e14100400edb7704000000cf0403b6dd41001e81800261d941001e1e0098763040076008765504007400876530404802a1d041010580261d14100230035300987430403402a190c100c00b76430402802dd904100800a764304018025d90410040610087645040000010f05e0087643040000001f040261cd4101900876350401003190d010000003fc100a643404048021d894101500e43250404c0250c94101100943210403c0210c94100d00843210402c0150c9410090054321040000000f04021d84c1004004321304000000af04010c80c1 0x10089c7b5dba97649040225262ed87649040085c4022223f164dc8764904022023dda876490401fe23bba876490401fc2391ffe9876490400858001f92361fcd9876490401f72341fab987649040286e40261954100d64031e00b0a700a0ec0091b500976530401c6d40186d801400001fc1005000004f0400c00000fc1007948887a2a61d924100697b6e55241005c772e55241003f772a55241003ef72a15241007e06fa61d94e41005efb6ea4a410059f72ea4a41007c86e261d94a41005d7b6e10a41006c47b86d261d90a41005c7b6d50a41006c261d50a41005b7b6e4ca41007986b261d8ca41006aa61d4ca410079ffa50ca4100797b650ca410078fae50ca4100786ea50ca41006ffb610ca41006f7ae10ca41006efaa10ca41006e45d05ea61d0ca41006dfad50ca41006d7a550ca41006cee550ca41006c66150ca41003f772ea4641006a05ba61d94641005a46985b261d90641005aa61d506410049fb6e0c6410068059a61d8c6410048fb6e48641005f058a61d886410058261d48641004e04fa61d08641004f261cc8641003ee618c8641005dff90c8641005d7ad0c8641005cfa50c8641005c6e50c8641005bc3ee610c8641005b6550c8641003afb6ea4241002df72ea4241005884a261d942410048c58049a61d902410049261d50241004f048a61d8c241002ffb6e48241) (cond (Nat.blt j 3) 0x1c83d42b0402b3c3da92a0402b1c3da82a0402afc3d872a04027bc7da62a040279c7d962a040277c7d862a0402a7c3d762a0402a5c3da52a0402a3c3d952a040277c6d852a04027fc3d852a040273c6d752a04027bc3d752a040361843b92b040133a96b42b040131a93b42b040336876a92b040339843a92b040337543a92b040335843a52b04032e2f4876952b0402f2873952b0402b1863952b0403282ee876942b0402ec873942b0402ab863942b0400f1853942b0402e6879632a0402e4879532a0402fc768542a0400f3a93b41b0400f1a92b41b0402fb432a91b0402f42ba876941b0402b8873941b040277863941b0402b4872941b040273862941b0402ea2b0876921b0402ae873921b04026d863921b040275843921b0402a8879621a0402e0768521a0402be768421a0400b7326541a040261863920b040269843920b04023d861920b04023b863910b040263842910b0402b5432910b040274879320a04016d321640b0400a5326540a0400a3316540a0400a1216540a040076316520a0400b5316420a0400fb326410a0401f1dcba659040075221edba9490400731eddcba9490401ebdcba6490402291fbedb9649040227175dca96490402341f7edb8649040232eda864904023016fdca864904022f1f1edb764904022d1bddcb764904022beda76490402291ef43b65d9241 (cond (Nat.blt j 4) 0x403bdc6da85a0402a0a86b95b0402a3a76b95b0402a14a4876b95b04027f76ba85a04027d4a0876a95b0400a9d95fe4b0400a7266d95ed4b0400a5264d95eb4b0403eacbae94b0403fbdb8e94b0403f9db7e94b0403f7db6e94b040433d76e94b0403f3db5e94b040077236d95e94b04042d375c76db4b0403bbcbad94b0403b9cb8d94b040365ca8d94b0403b5cb7d94b040361ca7d94b0403b1cb6d94b04033dca6d94b0403fd365c76d94b0403fba76d94b0403f9436876d94b0403a7cb7d84b040365c6dba4a040363c6db94a040361c6db84a04033fc6da84a04033dc6db54a04033bc6da54a040339c6d854a0403e6a86b94b0403e5422876b94b0403e376ba84a0403e176ba54a0403bf76b854a0403bd3fa876a94b0403bb76a854a0403b93f63bc876954b0401bed96e43b0401bcd95e43b0402fbc7db93a040321c6db83a0402f7c7da83a0402fdc6da83a0402e9cad873a0402f1c7da63a0402efc7d963a0402edc7d863a0402e1cad763a0402e9c7d953a0402efc6d853a0402edc6d753a0402ebc6db43a0402e9c6d843a0402212e7c6d743a0402e5c6d543a0401a9a96b43b0401fba6b743a0403ac372876953b0403aa370876943b0403a8768543a040167c85eb2b0403a9b43e92b04016cd96e42b04016ad95e42b04037e876d92b04027dca5d92b0402adc63d92b04027d 0x4dfce8de1631690e30e900a743404b4ec0fca628043f298e01a6b854a069ae10a8100a7630069ae10e813f63bc4380a754380418c842013b647a06542180403b03781a84c58920e20a64208042990860100fcb740429950a01451884e255084241431a3b742a0428c8420100680dc0cfced802550cc11eb30029d8d010a76318042dfb6550241ed9541904ba4195042010a7310807b650424127c00d9c5dc036551411321300b00fc7638054d92c429950e013ea954310904298c4201012fb2ffb6a8100cf76ebfa6c100cef2ebfa6c100ce52cf2eb6e6c100c9b6ffa628100c932ffa628100c8b6bfa628100c832bfa628100bf92ef6eba62c100c876bae628100bf52972eb662c100bf50c72b6e62810129b2ffb5e81012932bfb5e81011f32faa1e8100b8d1ef2eb65ec10109f2b6e1e81011df2f6a1e81011d72eb65ac1010af1f6e5a81010a71f6a1a81011d32bfb5681011ff6dbb56c1011f76e3a56c1011a32e3a56c1011e76dfa56c1011df6dba56c100ba2e1ba56c100baf5dba56c100ba6ddba56c100b9cfd71db6d6c1010ef2eb656c1010e72e3656c100f972a3656c1010d72df656c100f8729f656c1010c72db656c100ef729b656c100adcf971db656c100ad69db656c100acd2da1db656c10109f2df616c100ecf29f616c100f8f1b6e968100f871b6e568100eff1b6e1681))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x45d460f106d0e106e1370790761fd17d0b64208042d950a01985420907a55082414018004301205b1142e031950a010b8542804189ea85e94b046a4042023c46c12615086410b90b85438042c53a004610c6421804d6260c8884a91e0f76b843a0404222363fa4620f2fda832907fa550a4176ba83a052282ea1520116647c3004213fd4733f52310f10ba8738057a802ea1d010ba7438055fc3f6a1e01682e06f53342942e108601438eda842904e2214670fcb768047b04f82dd0c2010b74218042dd50e01eda7429066150c241e954309043f69da01221da8e95b0404310e1572176a3a52c10ba8428042ea10e014ee4aa075009a57950b5297a5084241073013ec7ecfac6dc2982e9d8e010a600c7634046dc1d4032dccc100fda74040372dc41283f5d8e0156e183f44b50ec300ecc7d0f910a81d89802d950e01204bc4ac1fc031d8c8100fcb64043f2d8e0100fcb7606dff18e8100b76300401ec3bc3ab4222383720ba8628042ea18e01070ed95429041c019508201071ed9420904bc4ae4ad41d8c86010762108052de60c84241da8e43b042ea0ca0100e8d2dc784ec4e803f6e62013b61320fcb878040372e8410fdba38043f6e9a010fdba780403f2e90112a0fca7680473ef6c894198029d8c81243c997879802e1cc81783f28c6010fcb73805e3612b7a3b761a0401b33f5377 0x10086311054c402e14c010fdb538043854a92b0429c2846e004a90f263b542a04426000add29c8ec6ec293fa5506410ef3f0fe942090431cc86013a400329d8e010fbcafdb7a0448804722b04a00f14a622206556a526505c03f6e96010f40f51ff40a7832fd101e52d48bc021508c10b2126011c4ab53dd3cca9c6ac046e47847c6784bc53812357c1244b80ed065430805dad50e811203e84b41e05660f2a54b92b072bf6d6810ca543804046c4764722a62f24b62285680aa065320804298c82010fc4b6a6b753a04694036dd5414e84aca6b543a0404e22a04700b7431804b9c3298c20112d1b812c12b010fd1ad2fd1b49f51a42f91cd11f32179c3faa1e010702e81ee4403aea0812036ea1e0106c5e947c12e07a06d4ae0f2207eb69fa52c14a52b2ff69e810cb7548046179010e11909d92e11991890e8b882dd1b07a0b287b178803f6e9014751350cba878044a12a003a551411f3103f6dda011f41740cb74380458c1c41c03a41811f52ec1ac068998cc8043126f43d4230b04650c7947842c42bd7811bcfa44bdf088ac7fcb13b0eb0660fb64994cc4043043c26e43e42d0af46400ba9530478de6271bf0fdb87804fc12881e4ae04f83a03e06a05903c43ca1aa50e810f20b863180402e18d010f23b736d0b831080431cc420183a941a049c0046d4354292651255b60f02211f5) (cond (Nat.blt j 8) 0x116f00d9425044b89c09a019084201ed92109044e81a9a4a64bc0ec06f46017c013fd3cccc54853c038d856737d1725272a30e64b50e52a716a16b0c7ac79432e18e010bd4221f0205d8a8004f132f4ff4ee0e1585a05a4c1705252a10e44b33434212802e18c8106f013ed3bccb53b1aa558cde45b948c9fc3892c43852b41d8c82010b96328042e18ca010a7632805f5e90098637049e0990cb05ba1aa54e816781e71ff13c013a0c993d93942e0d53c1a813422a0711ad1affe954090403b650c100fe945044f04f4fc45ed2dc5913e49d42e129cfd50f466b04ad06016d06d3f33370732108051cbf90842410b862180761b90ac10002dd89010b76218051b0f0b7210804dfd08c04bc4e84ea4e62fa13b4f00ae27026c1a52b64c1ac4a448903d9cd29032dd8e0100b763204032e1d0122b606c461301740b50b75428048c08b87e96b803298d8162d0a34617c184328c82010e5a3b942a046cc4dc04be4e24b94fa2f24fe0bf0ec1fa1f65a000b65440402d949010b64218045b430c842010b6210804de559c04ae4b34be4bc4ba2ec2a81777431d8ca0100653200431d8c6010f112a00db943052f88e81f51b01f08f83f6dd2010fdb7580436dd8e010fdb738059cc02dd94415c4b45c07f512331294e31a3070237177853a92b04c0fdb618043f6d8e0100b8612058ee50a81 (cond (Nat.blt j 9) 0x59b98e0328c86010d73208042ec89d0d03fae8e016216f60a62108046940299090117473a852a049a018005625713a35650610622f50632f91bb37d37b2a12b12731300f22f33a16eea3a56c1015bd58d5b55816a5594e846e4af431d8c20106b5ac79f0602f60652f206a40606e5fe166e954219042dd082012a43320a63782ae27c06f366638420a07ae108641014f55ad68d4e95a4dec6ccadc68c2cd3bc4d47d584a92cc65a2ed0656cbc4191b8092aea4842411c03aea1011266e822d1664f613a4ac1b84e92b04cfc9d4300da843049a0b881f82f4dc005613755345391ad5a133f36b17407d1642a95bf16f015815914d95f0dd14cc6b0ac05f02b13a04b8010841411ed41ce1086814110c6420804031951012b847e5e87690c73208047ed5ed823322fa84b92b04cc8a00ca733069cee4ac173a421a0403f29d010feba7806e93a4ac1fe92109047fc894cbc32a10e0142000adc6e4d20ad490b427923527b06d1bb0b9014c14c9498d903fae6201eb9542904ad2ea550a412b756d29a9881321ab0cb8738046d08903fadce011f90cba638044ae9add528123f26707900cf15913ec9e15c88176246f8ea0a2c6c85901d11a09c92c0329d86010f52ab46900a8732044ac32e9ce011fd013e9490ce15813dc5e54b8aa83fae1e016aa0e9795b46e4e8c70095423055885bbb6508641 0x42cd49405be3f86284627ea08a2cc63e1e54662b010d8805ff5bb3f76270e526e1bd6a5465017896e0fd97f96f16e97997902d1746262e4606260b53680e06227e80bf209d091bf28ef07660eb8542907b6150a4116716a0654318049a50dccf4cdcaad7e46f54c5495abc1e82b4693553a4ac12b233816a76a543a045ac8e4bac05be5af5b65f85b23f00bb7ba0ae450f18a09b86e4ed97f98810e9f8a54c842410c632180403194d010ac33f0b72f32253290ad3630b643b3e76b116160ed4af436e186013f463062a3b842cdbfe95a057fca3e32f9178142941d2e0fa4ac1522618320a0431d8420100f9d50e486c14f20a84318042aeea3a52c1a76b93b041ec05b0a54b93b05294c9d78405a257f5ac5a43e05e85ae0ab5ec1f807e07f0a03360a53320aa2fc1ef6f606067e17f1a0208f86a46e71ba1528137300eb8570439bad5082416cea402e950c1542a90b04036e950166a015ed5f4ee578569d9305e45e01dc1e0cac28c289bf829c900c64240431884201631182fcec5500eb85506e95086412c03ae9501eba910904057e5713b21ea5be27a2e62ba1ac43e6600e5015c15f55d55cd5e15fcec56e41948420107e06e07b43ae508241542910b045b85b59b16e87981b41b8c901cc1ddbccdf8dd3b614864167300ba9130550aa46c1242cc9cc9f4cfcafcacc694f84035d8d01)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x418018394b7304c849d8fc732f0ca87280432a353e17e37433e26e5b90ec16eb018a18d9895199d63c32c2432a1ce015c32a1c20100b95430436150a0100ed85505428bb0b9cba0ba8b994ecae57d44a83fd6b55ec736ddb5fe4b056a06b44fd198582e4f90ac1010f98b17e4ed03faea201eba954904000c76240445aa0c72108045b15852f405fa620438060a12994c8485df43d8dd031d8860116d0065210045eb9540907ae550641eb952190568d5b538c59806204320a8542804d8c182147f36d1671c32a18e012381f33601e43a237e3a60f11bd738542a04b8c5f05e95a405f07fe47c1f10ec00eb9530403b6544132c37e3680f6162332638542a043f005ec5f85e95f642a6320f30e87fc0f56360ea2620e963c3a037c0f40ef06b63a47451c2a8747cd1b119935467a124700ed74304700eb74704f47666c3f478e0e2211e8885198ef100c036e118153f0b0017b17d17957c98b97a109819d02a40ef0e40e53780f03d10feb76805df18d51bdfdd76119c7b98c75f9d528100eb757058d50fc03b5d541251c1998fb980ed23a0e23780e7202f35d3a4ac10a74218051b18d147ea6383e662e7cfb89ecbf8e809c87d43fae9a0176e0a8da5e92b050f93929ee152813e71fc1ec3fb2e10cba7680403fb63d5949c5f433af017997816f8e6266641871f443e36433c24ac832dd8601 0x13367ae4301a838a80cec284fe8fe0bb4b99fe07a88ac4d852e3b85e94b06e9ba52c142613643ca3b842a0406a63f65a85aa0a41a162a17677201aa49ecffccc42ec36e98e01358e950a815a9ba5e94b04aec06a56a36744b532d7a517e2773fd6109c5fdb94cc8bb81e1fe84f4988a98adc182476763136962d421a90b0433f02bc2215a42ee2204622622b573ba42a04e945d46ecef404b267133d33742a17e5fe6221b25a20c51641138806a14b16700a832907417a0705ab0710a407a33c33633717d0694234c5ed44294829d7f57ac5060f18e4ffc1b44e48f828c182062d62f1631b063a942a053818806c369b90ac10ba62180404ad66c33266100a863204b8c2a18c60136f36b5f916e1d7ec6ac29d886010a86218053fc6acfe69ae54a814bc0dba73805ce988681260012959cd9b19908e4cac3d86906e3b654864173a952a0549c5ad6a7b952a0429c84201019c12818fd9a9ff1de81ddf06007306916960036e548100fdb9504fd802e59541328323324326322061b53ad5dc1805c8ae05d45ccca15028173c060b4fb05d52804d02e54ca017ea321540b04ad98a150681280372a0416202ad0a863280402a1888133a57cd86e43b0432e98a010cba728053f69ae54e8169ca98c6810090ca832805ca150681a8b953a0551fa5e95eb62a941a042e98ca014f1da6e43b04062b469) (cond (Nat.blt j 13) 0x407336f252b6fb06085be5ee5417c1f936e77762b1d5e4cbccad2a4ff4036a1c8147676ba43a04182d852a91b0432dd8a01d85e94b056e1e805c0072d5257fb6f56e43e90ba872804d9c18757b23b167c3f26a01c7c801d8c98132a33f6b100da8700418260c015085413a863b1f12370b70a44bd43d4793aa7a56290b60b80e95a701bb9bb1afd481ec9dc8e98be90f10d10b8ca08d88a13e06c9506a42c167501bb9bb1ba9af53f9eb0eaddf818bb00763220426372b176f3a34734371e42ee060dc6e4f8406e37246ec6b36ea6bb4fc1ea72c2336f46f200b954505d8ee550864100cba9504efc31950e0100ca876049984631b95321906e550424128ded4b59ad1ac69c2c5dd406bb6e46b36e26b632d1651f32271d790398cbaea50824116500b9423052c92c13b86c3fad082417f57f327ed85eb4b04ec96910f2ea14864101ad5a95af13b9a81af84fc321cc2010a96a64630b07e96e7ba9541906ea548641eda95490432a5ce01370579569739210a0519179bfad0424101abd6d108831d8820100652000478c7dd6d15c15d00361cc81fe9520905fd8fa806a86a14e16b16a067513200d985604dacd99d1343675fa3691bf1f313d5641a85e87c18006af4bf67e1a80b62a14270626ef3372ce8cdfd0b4708da8d910dc6ad8bc6fd6b56c565d4d5542f1e1618b594f3689e406ae0b5 (cond (Nat.blt j 14) 0x4057a7396514206b40c2dd8ca0135c8c073776873a72f57872a3cff8ffd76b22ae5240618929108d0853d1ff8ff41ec1d8ed1db84d8ee50f91b84e658ad06c17fb00963200490c8720804321c860112d4ea76e0ca97280432a4ca010ca9628059b56ddca4c4281729631a05af406646765701365f601cf55b5cb1cec1c0c06b3a910fe0fccfd0fd99dda9c994e95fec1d8c852fd2d52f538c036e1c010fa2f9061c002a1c8814b923b6730f50ee1334e35f57ef0f701ce95a9cb86241b5fe01cd2a9298186e3793722a0062807f01bda931bae56816bf0095413045fe94109042dc03fae54101595c91ccdca440687f32624ef52136d27b1f706a67f7e76bb2f99854109052e82a150e012f04754b113401da9ca5cc9cc1c85589fc01adfb86cc8c1ff1ee16b96c0d99df1de1fb13b14f93f81a14d8bbd2aaa16e52c1281f4018c80016a606098532a4e04aa43034329d8a010ca852805daa10e814ef0162604f000cba740402e9c8c12bb00a76200439806ff7246f77607265387286fc6fe7e60615a47725342e53f847e22633c5a676e4f8060f133e54e247206189f89e4a03662e643c7686df906a5ed1ec86880318c9015ed5e9577571ed8421906614c86412b167b7fb852b91b051f92d1dae10a81a5b843a04036dd80176a532a04183c135d75e94b069ee10e813a40ca73280729fa56c1 0x4182c46c63e0ed514e0077f5d0a02d8d9549d233e5237e111cecae4aec032ea04100db87404192476312b0ef7ab01dd5df1db544250b33625243cced3f14807fc18c18b2084ac4a83b99e9ea85fc07b577477d7794d0902c93fc18818b17bd2e91fe060a4b819949ec22fc3f647d4e332142343a7b94e727d3fe4654770e83c1fc07b477377a5ac4908def13a0eec18e222d0b136052234ce53e91b0afcaac7f49e93a93f018ae1263f2273183f05f96a88b92f82f8eac5f59818b98e0842816edd8eb95a06a0ae46c1feb91090407af76e77576b77734a98ff82b0ced3f49b99dc83344674f91f82757f136d0b03e073a542a053b93b1e1f80664f22230cbc81850f89c13c3ae14864101daca2b72a31f5da5e94b04e918c5cea10a81a52b91b05b94186701ea1d9c187676e73f0628063f70a53344f67b02b327f1f126e3e37ec46e464063c4e9cdc5cb99c19a81fc9b03f418a453c4ae42c0ceacaf0ff13d15e10d01e47dbfa50864163317107a00187476c76573d76a76257e1ef109f4fd428ccc93d1188dbd9a03edeb91b0e94f8418ef7282a64704b209fc0de1fa1f915f0df40769061cdd91dadcf1e949adfec327c3f40a23314f346136e66d2697ad7272a55312201ee6670fa4b1063d91ace90f8018ee72b07c06285fe4ac18d41f42dd5060126c06e42e2e80026f7431577071))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x51b4ef8db4a854ed2d407ba7e17b8063a8193b7b37e07e47d4d018f8060f83f558003b6a04100a87550402a195411d4b4643400ecba3052d003aea1c15630ba853805095b8823262f66fe5222bd3e82bb7fa5a04663f0062f807b37b97b17bd6018373fb0dffdff4fb48811958a4790192e1f41ec4e9063e42f407b27b87b07ab7bc5c18363fa524064903d54d0194c86017fd52b063bd49cde12ad4c4a4260063212047f58d86d18998b819b20608019ae57c062e0742346200942030418b93ee06295daa10a8156c0e31ed622853b92b054c559c2d69ee10a810b60ca72180418f14fb0b743b01e8dec0f1149018e87f01bb43a07f4fa08aa90b1bc0827e33c1f333e4be01eccce47cc29ccedc84187f01ec9eb9e99e84d060b03acdbd2894a14a803b6e44146e4fb063ed48418e54fd7f11233e92f907c32e1281cbf467ed3a00085425049f1cd2614842412a637973a521a05bb3ae4842412ac33563733701eb1dedea0752e4f83f54343f6328062b15b9b2a427852c061d0cadcb12b06994f02a807a719eadde818f576500dba760462e24f8a7b763a050889d49f018717e57293f20ca62180418763f2a6b742a055ac07be77d7a27a42a4227060c9c42d4362e97e60bb36a52852c5cd8d1d8920192f76000dba7404192a2bd5257692bf3fe278153a69add4a81a3b752a048b83f2e8e01 (cond (Nat.blt j 17) 0x418ec26b2f8149890c6482c1b94310904ea17d818ec01fb98bc187167b061957ad2e818e967d061d4d109a0018c40014bc0a743180578cbcd5ad8ac192f42c0019227fa7f27eb62c0774aa182a108601677061857ac192f222679061cc183b063fc8f819ea5fb0a20e60b632180402d94d01061bd4b48f55c418636252cec11b19ad79419fd73528b8cac99a5b8d7c4df549c3e402ea14c1064d18988a08b48a48b007ed7f50726277e6675159cc183d5e7064ac7f8186f060dc18fb23a067997dc1f8388183b0618588c93ae57523b56f4a50a632180419e75e0064c17892c419aaca8e94b050996ec32a186010649855622b72ea73c01f881b9fa588dfc59bc183d5ff14ea8186b571060cc18f723623756b0639d28419e2060e56fd8bd7b436a186010cad6a0ee4ac173923923a0018bc061e1d81cb08e407e55ff7be7ed06a66b060d56fc19231f6065811f4182f063cc8c819be552a818395fb669065c1ffd2fd2c4eb3fa54ca4152c099b0fb5b88ff57d93c17a0890899b80ae1cd98f8a9c07bc0687e37e97eb7e14bd7fd060a4182d669063c48c08c418335b9064ad6f419210619cd9031d50e0156800ba852055bf1fae16813807b87b07e20647e90608448d5859539063f54d50d09e8cc4da04ec0194c0017347285360b3fe953090418b3063e4ac403a509413f70ca84280418e5 0x100b921306e548424137fac842417a877617acac166100183e061e019f6060f140bb060bd9c1df0cfc193838f738408061f002550d414e55a53be5ad065c402550dc10098433054c53ade950d9b94197126438018c85816e806688bcdcb0e3c02484141171631c6eb94a0419261252fd43763432546907f66800d060dc1828060e42d19a4182d775338064c4721cc492f072973728b31385d8cf16f10fd81f8612900985330432a14e010018360609418340b129dc8cd4192e1056be065a8cd819ab7344be46b064d8cccbb5c9818f852a5f44f61b346876ba42a05198db54dc0060c81823060d02bd9908064b0018840c1007621405cc12e8816873c424068c9db8cc5ca8036549412e8721007631404018c40c1003210304fac1cc3f98c08bcb5aa0663b801ff01823060b58f4182b0a8062cc186d6a9068941873064c53a17f57e41cc018c840126f0658089819fb270191d52d1cd81d0192cb94210904025084c143f1351606202e1674063d8de41d169819d6910e81996e8036ea10100ba843040060958ddff5fedfd828818676a3064ac9a89ac19f6061b5388187163364ef95f4906286ea150a413a967a5a215d88c96a1364ac10725fb4fb061b4032a15014f63ae0659295364ac1001f5fe018227f67fe7f163267e061a12f4183e10187c4a8568260061881926265266515e019f15ee)) (cond (Nat.blt j 19) 0x16b50790628cdd58ad3b402a1d5815ea4235f2066d97d019b82ab5f04e3067a94c91f4d945b05bd2852cd698ef19f97989c0fb002ea48c13fa6a31470d181884d98a918e1086810018706b106484187f0fc52f0064210053a17b09e819625be38d001cc3e97acf9d2dd7bc19b33bb614824136806081ef11a00061b1ab41c4187b36d62357f3b54e55e93e54b5638521a05ce1486810da8638051917e1ff90dc193c5b82f06a2001868062c418796a9061dc1b43d019717b506a067330378781a1c95dc5da5c8419bf069066b4184a8149c19ec4727e133a38180590d8c94764360eba87804193a5b653800feba504ccffaa10a41572c6ea85a04eb4fb1dae94a81674521a90b07617a4ac17b8001868061b418716a1062a41860065061943b1eb4dc019697c181be419a5649e018966fd066dd3fd1a86604f0ced7667064f469ccc9ee53f018ad769061007632104edd591581798833c523a73d92b04cc8fdc28819a166966d47e2a276a852a05da9486810bf00186a060ec18a4061b19f018330e7060513e9194cb5ea0dac196469b6f4066809cdd91c76a36932377e3b5feb94190465e35612018e324694a7b13ea6eb5b90c8543804197c3e153c5e600183867906284183d0e4453dd189e94da019615d86f1065f49c1d9cd98196500c942505d81124032e50c13b000b94250432e54e0153b (cond (Nat.blt j 20) 0x55dcef818627e03f7269061f198869c19f63e227566a3f206ae1da1bd82a5486012770052103049dfb654424152a7e10c18775262672655b33f1060f4eddc8d2a5cea546810018bb062dcc242c5bb418ac284e045783b957263563f060f5eecfc818771a2067c4ef49c1994fb41ab36f12732745287bf2710b9621805d8098d8f0036e9c01067b51fd984a9caf18e51e018675bf23a0018a1149062a48182b818b81c4d51f99818993c908018344370c7d0a983d90e5ee8af18a14902c13bc19ec4eb5bc6363f21aa477065f19e08de152a42c10a5060e4acc00ac1336243fe060c97e820060f42b7003131066d801018b54a7003062d14f000818b34fc0018ae06285b884b418ea0a6063b93e95801ab953d205083bd2c5b81699594df800628018af062b84b1b8418e9062c418a50a5114fd2a8dc8762d0f106ae0e858dd3e4eb09f432a1520107a0ad2b1069e8192a0098531050e439c0061f44a418e6062b9af818750a253c4a736f118a93d97f819e22b500954250418b3feb9529056895f879819be42b5fa001fc187a4c1971062a5aed3cd7dcbd0019040013f24e237a6305ec2761402ea55c1b95420904791798182c4654720a3738541a04007a121062f818a6061d5ad818a437662c4ee5e827253447f3675f23ee4be3a15fe081972064b83b9f90182a4700048018bd062941874 0x10030818cbe000dac4010180182a0047390649eea5502410031929000c68418a60031a0061fc01192fe0030f74690020f653a00266d0018ef0a855d61c06d17b5818e75c3d1cc195b56ac6aa06280aed4210904a2f91bc63b6252f042f06bd5ccc18272b656a2c8008732105ff9eb0321cc6012e9007631205a88187a06498320c42010ca9638060e5886817e5014402803b0195ca018e7173355062fc18ba5ad061e0bc97f9a93ad0842410076210046cd8c8b9d0981aec72a7fe2ad561963b42b041871472007320405cd9de02a588601060dc18a50c871080432a5c601007310005c64c8281061b5ef40258c4810ca931804009fa801859980e10075e0006062ed4e801818ba0cb983804015bd87f0011bd4acc00dbd018ea0026f3063ac006380e6f244f13d062c42d92999918e8957d)))))

theorem ok : empty (outer blk 21 700 22 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 21 700 22 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v838 : CC8.value h 838 = h 3 4 6 := CC8.value_turn h 3 4 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1127 : CC8.value h 1127 = h 4 6 7 := CC8.value_turn h 4 6 7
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
        exists_eq_left, v3567]
      cases h 13 14 15 <;> cases h 3 4 6 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v838]
      cases h 13 14 15 <;> cases h 3 4 6 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1127]
      cases h 4 6 7 <;> decide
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
