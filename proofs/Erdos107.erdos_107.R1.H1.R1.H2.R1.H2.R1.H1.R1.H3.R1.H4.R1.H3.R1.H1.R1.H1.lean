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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,false)],[(3294,true)],[(3567,true)],[(838,true)],[(1127,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1003f8321d0e01003f02e1d0e01003e82a1d0e01003ec32d90e01003e436990e01003dc32990e01003d42e990e01003cc32590e01003c42e590e01003bc2a590e01003b432190e01003ac2e190e01003a42a190e010039c3bc3dd90e01003943b431d90e010038c3ac2dd90e01003843a429d90e01002fc39c1d90c601003941d908601002d81d8c8601002e43841d90c201002fc1d908201002c01d8c8201002ec1d904201002b01d8c420100000037c100000ef0403fb710100000027c14803b72c4101000edba50403803b6e8c100c00edb950402803b6e1410019c03261c410019402a61d410018c02a61cc100000033c100edb650401402a6194100300a9863040076680261d941001d180098763040580261d5c1014009875504006e008765504006c0087653040380261d1c100c009874504006b00876400400690076547040180261cdc10040098735040000001f040261ccc101300976300404401d94d4101100874340404802990c8101000a64300403802590c8100c00964300402802190c81008008643004018e007643404010c007643204000000ff0401950cc100000003c100876250401001d9098100000043c10076424040480390c94101000d4325040380290c94100c00a4323040280250c9410080094321040180210c941004007432104000000af040150c841 0x7950c8641006b372ea4241006efb6e98241006a372e98241008c87daa61d8241006d7b6e542410068b72e54241002df72a54241007baa61d4241008a07b261d94241006afb6e50241002bf72a50241002b7729d024100792a61d02410068fb6d902410069ea6190241005ffb6d50241006f2a61cc241004ec5efb6d0c241004e7fa90c241004dfb690c241004d7b650c241004cff950c241004c7b550c241004bf6d50c241004b76550c241005afb6e88241006a2a61c82410059fb6d4824100597b6d08241007dba90c824100587b6e84241004bb72e84241005f2a61c4241004efb6d84241004a372d84241004dfb6d44241004d7b6d04241003b7f90c4241003afb50c4241003a7ad0c42410039fa90c424100396e90c42410038ea50c424100386a10c424100497b6c842410058a61c84241006d390c84241006ca90c84241006c150c842410039839c3fb72a01003903943fb726010038c3fb6a601003803843fb72201002fc3fb6a201002ec3fb2a201002ec3fb66201002dc3fb26201002d82dc3fb71e01002d43fb69e01002cc3fb61e01002bc3fb21e01002bc3fb69a01002b02b43fb71601002ac3fb65601002a43fb616010029829c3fb70e01002943fb60e010028c3fb58e01004a832dd0e01004a0329d0e01004982e9d0e0100490325d0e01004882e5d0e01004803e1d0e01) (cond (Nat.blt j 3) 0x1dba76590402fbba9765904036ced8765904036a1fbdc87659040368da87659040366ba87659040364328e987659040362326d987659040360324b9876590402b2dcba9490402e1edba6490402aedcba6490402bdedb96490401e1dca96490402b9edb95490402a6dcb95490401bbdca95490402a2dcb75490402f0a9875490402afedb65490402b3a98654904027adcb85390402e8a9875390402a7edba929040274dcba9290402a3edba629040270dcba6290402fa2bea98762904027dedba52904027bedb9529040268dcb952904017ddca95290402b4a9875290402ee2b29876529040271edb942904023edcb94290402aca98742904026bedb642904026fa986429040267edb54290402a4a987329040269a9863290402a0987532904022edcba91904023dedba6190402b627aa987619040239edb9519040226dcb951904013bdca9519040272a9875190402ac270987651904022fedba4190401fcdcba41904022bedb94190401f8dcb9419040266a987419040225edb6419040229a986419040260a987319040225a9863190401fdedba21904023aa9872190401f9edb62190400fddca62190401fba9862190401f3edb52190401f798642190401f598632190402a0fe4321904027eed4321904027ceb4321904027aea43219040278ba43219040276e943219040274a943219040272 0x1879642a040463879542a040461879632a04043f879532a04047e537642a0404af432ba1b0404ad432b51b040437987a41b0403b0943a21b040433875951b040431874951b0403f6864951b04042d873951b0403a6843951b040429872951b0403ee862951b040479432951b040423873941b040421872941b0403e6862941b0404393fd876921b0403fb873921b0403e0863921b0403f7879641a0403f5879541a0403f3879631a0403f1879621a0403ef879521a04042e537641a04042c527641a04042a327641a04043b432a10b040360431a10b0403aa864950b040362843950b0403bf879510a04033e438510a0403fc537640a0403fa527640a0403f8327640a0403f6317640a0403f4217640a04032c431520b040423432510b04032636eedba76904032433aecba769040322339dcba769040370368edb976904036e335dcb97690403bf364edb87690403bd330ecb87690403bb32fdcb87690403b9eda87690403b737bed98769040089b803b4378261dc987690403b2376cb987690403b0374ea987690403ae372da987690403ac370ba9876904032fedba9590402fcdcba95904032bedba6590402f8dcba659040327edb965904022bdca9659040323edb86590402f0dcb8659040225dca86590402b32fdedb76590402b12eadcb76590402b1eda76590402af1fddca76590402ad)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1cad863a040472c7d863a04047ac5d863a04046ec7d953a040462c8d753a04046ac7d653a040468c7db43a040470c5da43a040464c7d943a04046cc5d943a040460c7d843a0405a043ec7d643a04057e466c5d643a04057c97b643a04057a87b643a04057895b643a04057675b643a04053b987a63b040539987a43b04057098a643a04056e87a643a04056c95a643a04056a85a643a04056875a643a04056652d879643a040564859643a040562759643a040527879543a0401adc95ea2b0404e4db6e42b0404e2db5e42b0401a7c93e42b0403e4ca5db2b0403e4c96da2b0403e2c95da2b0403beca5d92b0403bcca5d62b0403baca6d52b0403f8c3da92a0403f6c3db82a0403f4c3da82a0403ecc5da72a0403f0c3da72a0403b4c8d972a0403e6c5d972a0403eac3d972a0403e8c3d872a0403b6c7da62a0403e4c3da62a0403b2c7d962a0403bac5d962a0403aec7d862a0403b6c5d862a0403bac3d862a0403b8c3da52a04037cc8d952a0403b4c3d952a040374c9d752a040376c8d752a0403aec3d752a04037cc7d652a0403aac3d652a040378c7d942a040376c7d842a0403a4c3d642a0404ef943b52b040479987a62b040477987a42b0404b1475876952b040473874952b040438864952b04046f873952b040434863952b0404bf843952b040469873942b04042e863942b040465 0x406ef6b3987ba6b04067a97ba86a04063c62276fed5a04062076fb95a0406205a2c76db5b0405fe5a0c76da5b040637cb9d95b0405fa57cc76d95b04056cc9dba5a04056ec8dba5a040576c7db95a040574c7db85a040568c8db75a040562c9da75a040564c8da75a040562c8d975a04056ac7db65a04053ec8d965a040566c7d965a040564c7d865a0405e076cba5a0405e2a76b95b0406a3876b95b0405bc76ba85a040663987a95b04067d876a95b04063f987a65b0405fedb9ea4b0405fcdb8ea4b0405fadb7ea4b0402bfc96ea4b0405f6db5ea4b0405f4dbae64b0405f2db7e64b0402b7c95e64b0405eedb9e54b0404f8c87db4b0405b9cb9da4b0404f4c87da4b0404eec96da4b0404f0c86da4b0404eac95da4b0404ecc85da4b0404e4ca8d94b0404e2ca7d64b0404e2c95d64b0405a7cb9d54b0404bcca9d54b0405a3cb8d54b0404bec86d54b0404f0c5dba4a0404e4c7db94a0404e2c7da94a0405e9987ba4b0405e7987a64b04026dc95e43b040573cb8d43b0404a8ca7d43b0404acc87d43b0404a6c95d43b0404b2c7dba3a0404b0c7db83a0404b8c5db83a0404acc7da83a0404b4c5da83a0404b2c5d983a0404b0c5db73a04047ac8da73a0404acc5da73a0404aac5d973a040474c8da63a04047cc7da63a0404a4c5da63a040478c7d963a0404a0c5d963a040464) (cond (Nat.blt j 7) 0x6a5950a41381d508601a94210904043000fcb940570fc9838043cc9bd2a00000005f05eecffdae002595041009754105ba821d50e010b2162eda65490404fb2667e55e95791a007321080421508601ea421090406633f66af76d00dcb9105cbcdbcef7b6544241018f80372e8410fdba98043f6e9e010fdba880403f2e901000006f05d891b91a10f04a438c3f2e62016ad0fca878043f29ca010fca738055f13e12d91e1d890c002a1c88100a873204eacbddaf09969ee10e812fa5bb6e717a1781740fcb8780403f2e10187b942a043f218a01421950b04cfc1d88420101bc32bfb628101c8b6eba62c101bbb2eba62c101bb72eb662c101baf2f6e6281018832b6e628101b9327fb5e8100ef727ae9e8101883236e9e8101cc6636e9e8101a9b6dff9ac101bdb65ff9ac101bd325ff9ac101adb2bfb5a8101ad323fb5a8101ac9d861ffb5a81019e31ff69a8101bab65fadac101b836e7a9ac101afb6e3a9ac1019c9af36dfa9ac101b8b65fa9ac101ccf61fa9ac101adb6e3a5ac101cbd78321f6dac101cb5bc661f6dac1019ff2e769ac1019f72e369ac1019899ef2df69ac101ac96cb25f69ac101c8d6d321f69ac101c85b9661f69ac1019cf2eb65ac1019c72e365ac1018d16db1f6e9a81018c96d31f6e5a81018d29f6e5a81018b96c31f6a5a81018b16bb1f6a1a8101bc61f2e9a81 (cond (Nat.blt j 8) 0x15dae5f9c2a550e01fe42109059da8e42b0596c0060000003f043f6a6201000007f04183453e1bf00eda9504032ea5414f61252211fd0fda87807b6a19641eda851907b6a152410ba8618042ea18a010ba8638043842ea10e01eda841907b6a10a41da8e54b0402190441008642105eec18747b12c3c7950842410a95428058e150a81ed9540905ed5ebc86150281328540a05bbc2ea0860100a8324076a390ec1010918a1506810b200541030406f00a57e34b600a97470403f6a50107f0ad4a17bb4ab0fd9838043f660a010fd985804bb1feda640907b6990641eda642904036991410a07a16691e098a652a0662994e81eda42090661690ec1983a42b0661690ac120214842010832108050b14c9906c10b975280421d4ca01975a43b04043f521640b042e5c86010875218065d690ac10b97538043f65d6013afed9720904214c820108532180401cc80416a80b973080765f90ec1001893e5e891a003f6a1010fd8658043f03e0380c0fcb7580452a962c283f21d60100875360402e1d4010774f501100c87320402e1cc0100fcb8606e3f1ce8101a943b83f2dce010e90fda428043f690e011ad181bb23f69a8100dcb81050d5c81dac02e1cc8152bd86ea4b054b9cb96b175404e10ea39395dcc3f2196010fc8728043f21ce011ab52a6fc0e106587b943a0419a1ee596815ac 0x1171574565066061fc19d7b10783b05ac3abb69886417332aa061bd1c0ec3b69042410872108065ca906c12159c3f2e0a0106400b9822060ee98a81982a41b043b0320842014f86b53fa0b97328043ec00b87328042e1d4e014f44a005321080405d7f45dda9c02190801064a04dd7b87cc7bdb7e61230fd6fe6363a10fc7308044f1c8cdc1ae5accac092a012d0f7285c1ecc7b04a0182701e80186952b7e87c1c9e00dba93041d01c84d018721305eb0b113e561532061b1fac18a9516e53060e41833a984209044b81920207bc7ad70fcb72805f843f802e5c8810f7a97210904de83f1c8601063e1bf10cc4dcaa763fa92812781250ef00db8700459dea878c3fdff80061a84b369ba92c1da6fe4b044b82b04c81949b82e994a014f90bc435da6e42b042f02e1c86010bcd97e42b054a82f05843f2e160123385ba62a043f214a01014bc214298036d2bd00b983205ef43f2e0e0152101da57e5fbc4a06e86d86c86d003f2dd010e97e81380e30096423042fcd997bdba43bc00fb5b27ec0b8652805af57d42b5fe42e1486011210a401eac3f2e9e01518528dafcb9a053f94000004f044ed5061a07cc8cd5d94b08dc02ea1c010fea878044b54d821bf29901f8faa190a4186a954a06a1ba52c17ee062e942109048595028186a942a042e1886010121b63f6a3f96c10f24d55b6a3f92c1)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x41920063e5a806dc4e07e97a16e4adc2e82ece1c2c46fc1d9e9bfa9042412fe4e442407707f0785be0790b607a00b98500616e5ca8107a00a98550458c1ea54a906c14aa006d59b018fa27126d2690b9061906845dc18a017b77c6b43ff0a01bb06681e89e81ce3fa8c864132e2fed96ea4b046a9d6e50e810a63b41ec0fc753804182ea96321904998b99fd86ea3b040a9641090769904241061dc98000b514183e062d072a90e9063a469dbb04a16e0187c0ab12e00a6413049989888f8981b842b85d818751e41e51700096413061ee90e8116b6e377517b01fc83a018bf7fc1b100da982046880062b82bd6b47ac20e32e314a180062b4681b956c468c18750a4ed95419044981d50420123e2386351651bd00384b8d6e000aa063802b42ea1d6010bd1b90087651042f9785a8c186f864a91b0400e326e2680ea0fcb978043803986903940061d418ae570060b42902dc19940b80a60fea988042e418ec00a7653059a57d57b57849d803b6a5c15f85ae5b20652108046f0183107a1622b8ed9521904acc18ec13b0a20a34ad4a94a31af0bf17b0fc7328046cd6dc186520dc98ea54a810b8632804323e142f4187b00864130400a286a943a05bc000b623a0e70b4001834da6e54b0418c3bdbc5b8c18750a6da6e43b07655042410ba632804c995068101ec829059c18a562c1630e41a6 0x432e60e010c831080660e886c1839521a056fba21090529a552e8ac10c95438040973a21b06a5cc424140314c4201d64ea2b050fc0063fc193e06594881bbdaccd9031d486011f9ba6542904cb87dd952e8ac12e13317f61e5ce882c14720c87308040063e4193f1fa1bd1f000fc87405eb9ab11bc3f1d42011f2ed9642904cac7c00222064a97b018a912013307d0702c6064ec19341f21736235f40f50f6063d59ec7c43ac19e32b22ae2aa0fa0e50629478818e10e61bc0e77bd4600e80e1066fdf8df84183b00a421304dbccfc18c18f6fea2109047ac3a12f1bd48b81871a96210904fecaa44a761ba8ac1003ec1ad7e48dc18a412e12f0fd00ba980044c019632ee32e0702236af6716270fd22a633063844864a92b0448018f416227b650824112212312400ae44904cc00639c1883d81997d08c8187f1290042100051184a43dc4ac193e0746bc63432906b7726f066c6226260760ef0f80ba873805d0aa42c1075223066a53f58b08a07bc1d818ba07c07d3e70fa632a91b04036551410767b6079001817b8c00d98540479419236aa1e1065fc5888917c978c79039110e5d95ea4b0403b698c11e716607e6687ae2803fa99413260ba4ec985a62b050ac7901f85b42981fd5e7f99486415e40b016fd97e65b047e81f82ba5d6906c147a66f82b751a043f2086010152b90f91bb) (cond (Nat.blt j 12) 0x41d41a3b0c984380402a6114100432110419e4067ac2881c1e953f13c031cc8601a964209042b86a538129945d082810a30c85108042bd7c2616886c1963a21b049dc19ab775062e41990e806b0063b0197e0874218050e8888cf018f333a0c74218041a49f41a81a37066ec19e27303e100c7544049d81b49d5307f3b03600a60659d3c8c80198e801e5ce548681576e8842415240740750018c19347b65565c1978774065a1aa818e64351fd337063b8280bd4b7700652790666ac066dca4b9973ba2b041d65cec86c17707beeba210904ce83faea601ba6210907fac84241006521306993acac107211f06d4c069b6a1062f4196f064ad0b07d0cb818e507700a642505d99b76a064f9cd09bc19f32b23fa9a81ea6420907a9884241060062101ad4dd8868165bf8ebc997a9950a410018be67a062d90ed1b41820e588681072eda21090419304ef0019a23c19217a3007421004321c8601060fc021cc901007320304c673062bc19613fe1e6320062ddce7fa990a412eb43b0c53208048763537421a040321d5010c8531805ca9853290500cb985806e990824132a00197500cb97304321cc60100c87340599c18a3064d418f13f21ba2f4062add72d074210805cc0192423500654270419ee0c8753804325d4e016e537600b9755048ad4a65210906995082412ffc8fba6a04c5d08281 0x42c9536c0087530069d6d92c138369d4e013bb69d0a410854108064e9d0681417620a0406ff7250658419f35dfac19af3b0278560503a4bd01aae2f84382f700754270419ac3713a300edb6105fb41aa406b725061fe61298ac10842108054e108681521760b0432614e01137985a64b04bcdd5298ac1954a62b0662e9d6810e46e36bf3e90cba938064e98868193a521a07ad884241ed6210906952d8ac15710ca54380406f2064b819e011ee0197c37d265066a1bd019ff00cba9405af9e8c1977974a62b040066f5ee419af6ef064adbb41a232be06147a26237c37a378374064cc394be46068fc325cc6010cb87380419002e5cc810cb973804336e07a06694d8974ae0ae0b907c0a876d2b22b42b30019b87b4066a9ba81926711d48f4dbcdd4ddc192e0e02f406b0a5066a1ba1f8819f76c29c1ecfcbfea9a041ac1a01b480a30a20600076310042d02d5ce5886810cb9758041bc2d02ad4bd4f41b4032e5981065d5eb461cdebae590a41203fae5e010600019ae511b419b07ac06681b8818fe23536d36f064982e0706406100ea6450419a136648707c2dafdb8c19f57af5264fa4f2302e818e77a94b2066ef23f6da81436ffaa681374964ba2b0658ec86c15da600066a1ad9af018f8066a8e46722f367341e41b5e98197c3610cb875804321d460106c065e0d9c18fe0b0325)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x1a73b62b040069ede8c1a9a0607a97ab068fd7914d1f1802614c015e7079072067f1dc4192207377f068a9d06982c1595a0ca1d06810c5321804077e069d8192054dcc1b2d612dcdd995bf06652f318740a059071068e41ab700a96430523d7a42980214c481318540a05c531760b05a0c93218044767063e02e9d4e01754a60b04036a06c90f4ae36d526068941af471df428c32e90e0193a642a064e9d0a81e6421090419234b60ca753804ed6e9d5024101db803261501076494e1d0a81001a6376b0043101041aa600a8643041af00b7a9841090418ea33d06bdc029951414a033f541760b0569cce43260ca0130010841c17fe069dc01d90801a97421905085d82c1067ac00c840813ad328541a07f990824100985410419d2981983254ca01532841b04073a760065f0cbc1ae97627f4062f01a2e060a81ae10a807206c881826060b819ea067a0faceb4accccc19f657b4730c9831804cc4021cc4812cc5d8828141c318420a07b5908241542760b042550860132f75c6844b20c953180432ea560157601bfc18b0066e1d0a982c101cb9cd0197006888199fe819be3bf2a756f00c983404324c420110254c42010ff5704f200da95205c9c19a401ca4bf81ab872f065ac185fd419b93ba322462321067f4a8819e53ae7f706bc5ff5cc5f8cb1b9eda620905f81ef951d88681 0x12b1068a14e42e994e016fe63e5ba2b924ac5fe1fd0a2b22ce941a6939eb1030d001af67fe0e506ce81f002a191c1068bc5aea61086410b3060881a3e06cbc1b363f106de41b6a06ab81aac008742605fd1fc12b0dd01b0b9b69bb52c13743f3371372068981a222ab00a9653054c96d002594c81531640b0421d4c60137c73106635f9418704bb00db980041a3f2ca9caa047a2182e9d4a0100a975704006ba9fe01a34062b1098a892dc1c0da5ed42e42a42bcdb0dbc180dcda94dc8b906b4b8df972ff6a6810672bd3a4067dc077d2303740c97528043f254a017e143b0cb95280419e56e98e81067c89dc00688d8276278001ae27ea7f0068b01a11ecd88d8dc95a7793617a70a146f00da64304036d91c1067b1eaf69bad2c1067c4ac819f37ef4aa0cba928042d8183e00ba64304fa10ab6dbf92c1a75b43b0419e926e28d843214ca014e33a4a9cc68195a732a06629cca8100c952404326086010c92108048614c28101ee910c98528052528731a0530c9521805395a632a0769f90ec1321640b0499831484201a72b41b058fc006aa5ec5edc19f33d188ca1dd01e01a01b8caccbb69b992c14357b806b8c1aa6071087321804cffb698ca41973a42b0661698ec10b9731804390326146010fc985805df0fd94619028116300fe645043254420146b2b606081ff97ec1d8fae569cc681) (cond (Nat.blt j 16) 0x122b1c6ac8fcc85d82c121e983b58e99813aba98c4241001b610e70638d4b81b019fd12006df01ba312a06a0694f634029900c100a4101041a6120898321cca012397f5732ba1b04025d4c012ad2ac75cb73a054c5d02c11fd00c875605ab87e8006ce0485df418019f806c993ad3cc1aaa06dc5406de82f95069c049c3dc3f50d456ab67f1b2ed9640904aa01a35006542305b1872117eb2418ee2959cb313e55e50a8d3958c197c06dd4f41cc4006cd5e753c01aa706db910fe0bb062dd4881b77481a6d1240f40fa432063a400000bc17ff006410505509902c11f96a5679068c1fb49f41a347775ea54c4241a953219041d94c60129f90321d4a010639831d4ca0153e965b43b06a59486414ee32f56e4be3ff65b943a0432e1ca01536065bc1b680c7210807597a92c1722001b266790032100059b01a232700639d184197106d9c2ac02a591c1068f03cc38c3a41d4842013ac0b52108041e018ee00b542405bb1ba00314c90156b962ba1b058d13888bd58a16e50a813f200db850045c41aa14bc3ec06bac0069b99bc99c182a0699998c19e6062f90e0196806cdc02a5d541262538546f8036614817af571069f81c0fb9b945b8fa52e41ae8001fc18270698cbb0de01a2d7e46601e0001af8062e90d01f8187a4e57ef0c2dc1826069881b333f54b15713790711cfe4ddcde0ac019e2 (cond (Nat.blt j 17) 0x112f0a606b845a05e12981c60062e402550d016c79868032e50e01a954219041d8c0ae56106be0706689be5bb4bdc1c6c06ae81abc06184abcbc57a402e99141568566965ba4b0419e806a916d431d50e010c753180419320075323041d0183607c06b8c1b7f1fa61a80006e806062c131780701be12613f06f8899c18dc00731030401d4c40116706a88021d4541060d08f4bbae990424123d6f156923f001b7b0628c18ab385cc1ac6c402a54c410bd0a512016913913f062a01ae44775335275f35ef87cba4a055902a11e8fe0fe41a633fe068fc1a7506a9402e99041063e01aa85b90618dafde8654e90ac14a24e463a0aa1680bc0bd060f059c1aa53fe32ada5e43b040369d40114182c10182a0e60ca752806629d4a817680e36320bf0f00bb0e10e0003902ec39439839ccb03a03a5c9c0061e5ae03ad0a4183aa73b42b04fd83d03bc3cd460c8281001b6e0790f413d12d133061f01ab806ea51ac18f053b38b0949d79d1bcfb41a383f35af078060e42b1ad42803a02843a9ec43b109818693f4231001b7b3403b2e8c106eb83c81a41aa413b641d149c1abe2019686bf6b3070c81aae06a809d41b6a1e52b71f4065a99aea58c4241963ba2b042e18c60152c4fc5ac43d1bd064856981d4c860100c753405757866a594ca41001b54801ab71340eba64210904196a067b81b7f 0x41ad25ac16c3e61354f447206c9c1b25634062f9ce879078d1dc4947a84981905c48d018ee3c5829731a0403260901703f260a0113d5bd565065c8197017213353d06bf84e04d85917dc0063dc1bef063f41b39175396a11bc6f86b86d11c51d019cf881b2373646e062e87806fc02614d81476291dc18a34eb4ef62f4721201217c5b018e70d97318042e1cc601063a44b81afe098210804eac1e5f884c54e0196b5b80fba658043f83f6e620100fdba7041b3a3bc00ed975041af5d75e43b040063b5d063cc1b2f16b115f9199389399899190ee01af972c062c06d86d51a43dc3e018281418aa0098531044e41b2413237713098a632a040685a06c52fc1c79070903a95f41b3444aa8aa418ad286ac254c86010c83218041f418232ab007531204196f62074c5d502814aa5950241ba65409057b42e594e015a80a556c2ad839642a04006ee482a06c1abd07c2a106dc41a75444fc5e01a6306fed2d8187032c871a041d9d32800c83260569032e60a01376829531a041f0a8019655f6327541a0699504241001bb20ba56d06c9018e2282ea54e01170062fc1afb4ae065941c68070bc19ad7246f872a0097531041a7a06b901ae6a954109049e98b8ba4be8193f5f01a66b80c7541806994c424100c7324048956f42e194e0106bb4853e0a456e067c419330a387b953a04006ea41beb))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x1eda610904006599bdc1bf65eb06c7a723a23b065b99141a7a7a122d069914ec1cf522067f53e6c1bfe2705cb001ba306594196b06e9c1bfd00eda65048ac196c5de948e07b47cbb5908641069854e01cf21fd67c53b60185f6f406fcd6a17a01a48e24e990681069d88f819fc57606a881c777a51fe0087322046f958c1c74975a64b054cc1bfa06a888ecc90029d4c011f02685ac0cba53805aecdcc9a3f99086411ec4be085420805b28182306ce9900fe06f20ca986c11ba6ff328410a04bbc006dd819386e91ff781c38069c81ce12a613d0c982080402108081785ec1c6b064f01b78064c4193e068d14e036ea4a011e4a990681779069a1dbc51e823d1e71f977b427610a04d0cba858041b303aa0ad86c17bc001930064e036ea56017740dba938054c5dbc7a83260c2012211f4068ad4881cbc064cc1b6f526666525542761b0419e65603bc0098533048d4d800214c88100853020432150e014a9532761b041862537610a057f588c6bc30c8420106c8e94ad86c156d93a542a05fa879b697992c10019215a61c192706d8c1c21eda631905cf421cc4201066e54ccebdff81ca00649c1c32478137479476477060e84e01bfd062a8ef01b233b00853108047d018ad973a41b051edac0ed859418f0008752005f062a57841976065d07b158428c0063ec192106cf419234f0179 0x15a75ab63b071c819a566506ff18fc9e419b6073b01d2400d983204bb003618dc1070c15c41c322eefea6549058c01866062c3fa9086413f11a06b70628c5f006723c1a675e1066cc1bef07381688dc18f96990f549d49419c2e994601983a62b041ca9006510304dd10ec21d44201065f0f854d400a4465281a2066d26f066b81bea06a981cbb073881a380638ea5d4ca41642a61b06a59086414feea64219041c6463763562d06fb8cf0b94cfd88dfc418390c85308054dc8428107d972ba1b04029840c106de00065fc1a395b32660a5071fc1ab9074a0bb46901cb4066941be1065e95d01d2e069f41cb2239070ec1c397e07306b806b848ed5c86955dd0c4180e065a81a7b06bf41c2749d0a986c10642332a73b32a84ff0772c1e857e7062e4aac32e9d60167e472da7e64b072ebf9ac17c033e2245bb5e7eda754905d4a986c1181827061a49ddca990681d75e64b07f9904241001b88d87f9d52986c1001972239069c159c1d2122c6ab56a067723070897dc1ca77b57b322e481e099899c1c2a065e01bb4065e81af40655b7441aa626e209b49bce27b1f327ceda741905623322c0cb327610a05e147fc0065bc8ac98c1d41c6f06aa41cf82bd984a61b064ca986c154324c820100196b065cdd7b06fc06fed7c01c23065c41bad069a461ff2740c95308054e0842814819260a986c1) (cond (Nat.blt j 21) 0x41d3757b061aaa614c64106db8fc1cdd0fdaddfd518a58ee86c1073dc1bf3066b00120073e81a20070f17bd7cc3ed5c9ccc7f09bd5f43f55fc19a5003fc19ff070ec1d2c6aa7b25735710fb073dc19a84aa4b20fd001e81a706bd06ac98b17b41da7074ad5e83d01c465f04b406c067b4029885412230628018f606d071860ae986814a83e04ae972a61b0419e806299687b65d52410019f30f95ee06b9c3d41b04b41aad62706cdc3bc18b84b0575075069adae01cfe073cc1b2d075f0d84ae819f9070d57a01da206adc1a7b72c1e91695ec29a99a90c070f56f9e3bd5722c0290814100a6407047dba42190402984041381be70098641041cae12d642ba1b041cb106a0728cdd59981bed0606e6952b61b04ff818b701780aca9950864106989abced20e550a8156807542080419ee070a97859e41d7713e073cc1ae6007610204321c42010649c1af0141ca61250659c18d90a842c10064103058f41bbc4386bd954ba1b040067a01c242a9eda4219056d96e99d01c2b39cd0d32300feba5043fae62011c4d01a3b00eb9650432594e010edeb6532907a994c6416e0dbfea6a0405ae0699419bd073cd9d032e596013201a61832d94a012fe069840066f01bf85ab5af6690708019ba63f071d855350ffa9082414312f3016a41a60073b8fddaf468832194a01062a18906940066e01bf4 0x6e9950641001a38068f81c7a62d6315b00679d6ec3e16d0bd0013d0b915bc06ac1bab061d84e49cc1a3f63a068f41c7962c0dba1af19f18c09bd6bc9c09d1dc01d35067981ba35bc070ec4de9ced06c1278002dc36ee1a906ea41874068ec1c7706bbc1ce51f006d9c506792e98c86411b15ac060a513ea002d44e41d33068e41c75067f81aab70a068987084d08e96ac187006e8419e26c7b80071c98c41d3f06bb01d6c6e36bb073892073c81b64107b401d8c801067811dd1e7b6590641060a4d3e6001a2f071bdae01cef62e074f04d41d2f06da41db837d37e06e9c1a35071c58901dbe075a41b67061b8506fc41ba177e3754725fb85b943a0418254744b26b96a937a72906ad86900071b58b01d3a068cc1c6f621068804cc1b2b075801d676221272b75b923b075bc7d946be6b63f006ad5d98716ba965419045c479c1b64061ac31cc420106df4182c43d001a2a130074a81b64076ccde0de41ba206a89bbc1d3506ca17fcfd0f945f2a60c864146841af1ae81c73072e41b3b3491231f23ec0cb9538041ab0761a653219042061c8f9c788316c105b40072d81b38075817ed7f01aa66e1101b7806194f98784320c8201066d0c9d0428146d01d9003ae90c10661770049c4901a270718c1d3b1e6077ac1d94ca0123fa96531904eddc981ae30075320046e418695f84610048c1cfd)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x106ab01ce81ac07699cdc69c18e33a13af67b078d59fdefd9f8db4d981be0078bcfd0aac032a6041073b41db806398598ebd9e11a58c45f8021509816f1069dc0214848146d2e76a629d0a8198b742a04cc6d908424100642130729f992c17e5fe6210904cb9de8de6dd798ac16bf6e1c9feb7a07fae982417bf421a60b0662e90a81001a77069f41cb917d075ddca05e018b43723a066c078999c1ec19bdbf0cf9265421090400c84041076a17fcd5ec070ac1d2f062d84d8dfd9a10e5885ad9b881a6843f281966a6c320a05486982c114adca98a542a047e262e94a8132136dba5e64b05acc0069bc5d4a00321030418af3622f77ff06fc0cd4cb96dc861d02812f82f92f7068e80069b07333ed75409043d84bd6d262990a812ae001a697a20087524057c83068b57c0021c84815e22ab001a6632d069b01ca863b077d41a6e06c819e83a146ff13914d52366109321080458419a006ce4196036036e0dbd9ba9aa98f93d56f49f9df8196447a0758c1c6963d4f75e62b4067c818f493a752a043b00298f81b370e532a45bf2e99086414ff065f44f81afc676069a01ca463706bb81a6a62d42506c981aea77b23863beba6549049ba6532906e9948641063e8f812cc32194e01064ce98ad06c16aed65eb4b07fad04241002f086f31ae06ce18bc1bae061e441340dbac7d4ff41ae277317f 0x419ee2266fd47f66c248a48a8d6ba7b23d2dc01f2077b01c26079d432e10e0106bc41d2d6e044ec82981d7b061f0a801a264ae06091b91df81d3506ddc1e7a06dcc985fd81d4c420107890182711090036e1c81070841934074ec2fd4b003b619417ef2ba0ea063b4034eb82881d77061e09f01a224aa060801b6f06fb47b41e81cc1e216bc2d1e40321c8816b0217540a0485cc8281007521004031cc9416f21fe1fffa654090529c0321cd816ad7a5cb9fa6b047e12a60e594a81001abd06b8c1cff6b20ce901e01d6d061b89c819f84a07f66b67700749c78c1dbd06fdc1e6642b42c6ad066f819f06eeba42109053fdfddf8dddc8c4006aec1c3d3a207637b06b841cfd6b0079a9db06067d801d4c94126f36a421610b04f84186a064885ccdb8f88f8e616986c11b1008521005ee0bec4f16001abc073e1aadd9dabdfbcdf41c4010840c11bb077a15c41aaa7c700dba62041d7077957f62e2e06b1565073f98fc365d4e0163f1e506a981aa447d1e3983a41b0403f6e94147c57d062d17875d790ac1001aaf641ab5073c46d41daf7601b0063b0ea8ee1cd01a8dd81ab7295e8ba58981b2906c9cbadab01a74069b8ef5ac9bd019b062f0690c8520804bacbc96f84eb42109069d6d0ac1006c41ab1073b6629d4e817ab0098326041922da7e42b04df64e9c8681001aa6070a018503ae) (cond (Nat.blt j 25) 0x57fc1d7367f06bf17e8196a7a87744673a3fea6409058e01aed5f86b1001b270e23ee06cb41d6900eda4707b508424107b85c888ac2e103a700cb98105d8418b9078c42e0c860106c81a8818ea008a01e22070f02f42d4d3a40648419352b306ec81b2807590724346e0db875805eb01e300779dba0006c808982ec2ccb3a2064cc1b260758851dec41db03e7064a41ebe065062bc846677d063a41b01e20070e81ea946e46f6f007b88192d7b3075abb65042410d2e8186e73b941a05ba92f4006bf4f9088c2e02c0837f06c8c1d3f00eda4304192507ae93f5bc41eab00c54340418018a4070dc192e00da64705eb41d6400da640050fdde018e87aa0a56a8077d41df9070cc1ea24674686e9078b01966859321a054ec025cc9c1063c16f4a992a5ec9ca01832001af61fc0b10a9077d81c30079fd191194ef5b981afc074e1bac1ba207a941e30701da60629caac1a31352e41e3a06df8182f4b026c6ef7a90758061ef00c853406a615024122d4129819f50689d96f15377fd2690f6965ea4b05eb8985dd8182e77e72483b942a050b018b1070a83a0006bdc1d336e65cee02b01da106288a981a2c4b4060a9ba81e35075941b7d00c865404477b076d802e19501c86ea4b057a404ced02a01d7d061f8a881a284b0060981b751f30a06e207806bcc1d2f0789c26e76ea4ad6b8427 (cond (Nat.blt j 26) 0x17d80686c2e98860106ed55915941b6873a621a055bc32e9ce0183a621a069ee54a810cba838041c2006fb9efc32a1ce0100707ba8024800edb5104024500ed953040241dff00a078a002c1de1018060fc05c18620160618c054186601406eb804c1bb3012401bb601106ee40401bbe00f06efc0381be000d070c40301c7200b073d40281e385e600907a9c025d94c100707aac0181eac00507acc0101ebd003676003661002672001b3e73306d901eed076809903e43a81a5bb402150d010c03261481062d5ae81cfe001b3b2610f60ee06638f3bd065b8bb01beb2734220a706d841d7d06d8c54af3b669ce01ef9065e88f554a706cc0d00db98505ffc3076d01da443100db95205fb1f80197e065c9ac0dc81bb106bf81d3d73c7a024490dd819266690b2001b3829ff48f83cc3ac18cee81e6b3ff2cc4ac5dcd41ef6065dcea8eb0192706cf81d7a0a4065857a4390d39ae0196b4cf00c985604ec81e3306cfc1b347ae063f9ab403ad91c1065dc295e842a81bb006eb9484020c40813afa63b42b050913d032604201663064a1de1885aa8af26298868106bdc18fd0b695a721a0769f98ac1008d43a8389a3b12e006efc014c8501005310205284c1d1e41b22063b81e603f472a07bac196c37f3a1063f02e4854c82810c8521805aac193e06cc41d6d1803b5904106cb8cd939402e61481 0x42f83805079d1d5b006ccdd8f6a7952c1065a03064d21ea50a8110182f002ec2b8036ea441079c04060b7b6a54241075f5ca29ae55281078d018b107bb8182f67b624067ac1b215690090800d8881b250699c1e3207bb159d8ea50a81067a000a80a707ed8182f060ac1c818ad06085cea50a81a6b943a041a63067941e2e563002842a41ec1fc28c2802cd68c1fab381b2a0613c1b2440d079841e3700dba70041c3c0700c1c70075d01b250608dcd69ee50a81064e8007a0a307e07c078069941fa8062ac182da6db94a041bc32a1c601b942109041afa0ca7328044732068ec03950cc10789765b952c107af833400730a8071068f9bc0806db81ebd74ca7d963a04007507d0710a707306f07e0a60770760a557707dff65790ec106bf54068ed085942c106bd84bc329c8601070899b369ba52c16af7266e906bd97c1ca438dba8c85502c1701eb606fc01bee06bc4c9950281681aee06cd14c019bc38c59502810a86318049061e258ed4ac10a96318040258c48106cfc1c381f50ca97180432a4c601719320a06a4ed4ac1001c81dc036ea581070d3b6a552413418ea1c006007306b06471e06f6fa6bb381be2d95e42b041eb10073102047ac1b3987a621a041b3600521030432ea1e0100da8700765b90ac1076b41dfd0668b61b90ac1963b51b042a1886010618ea1ae56c10709c0)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x10628990e5061b01e41b72ca6fe5b0457aad95e54b05da803f951410a9621805dbc2d41ff906ad81f01b780a007cd56c02901a36003d83a83a01f01b71501d0c06dccd7a3078c01dc5003d43bc3c83f43a439c3fd7bc1ec1b702ce76d1418f8061f0db53db5fe4b041c802e550414c1b70063e8a7a0078b41d020bd0729c1801ea17c006da41aab079d81f305ab07f068c400e70fb0f90ec29da46072e7657f92c100ba95304196600fdb9504196d636060eb2ebf66c1061b02a400e60e40be0e20e30042105041c97941b68005420305ddfb6548241065f146bb07ce81ea1063a8189a063076d41864003803a03883c42e82f82fc3c97881b81b6306f07fa81b41b690c180019500817a677707ce01e7f079d41b64063a01801c7b77460188197a076cc1841862003982e02f038038c2e83b97801fe806b06d9c1aa506c06d841ea430036ea541063a0186c0db98380418e500b964504184406d836d50864176fa96b54b0418e834e0ab06ce01a7a079941eff57a0c19fc002c82d83a43a03a9dc1cc41a41efe06aa63b52b041b03698c601067e419f7069217c41b355b40a8a96b52b04193c0ca9638041ca8002d438c2b42c43943902d81e795b507ef41801b3c07328676b0095427041c01ca272b063064e43698860107bde9ae54a810626a3062e419f3060dc31cc820162b06cb800b00ae 0x106a80016907de859c4e05945844c84d84d01f625f8065321807b654ca41065421807b6550a4107de13d82ed7d41aef06b9c1af506ad5a8c1a7b1e9ee54e81101cbd0b8062b018818f2251070b01cc036548c1075801c6900db52704193c07e841eb55eb004d41f6800ca864041ba6062f81d3d004dc4b44b04a01f3a072b1706abc1f3607ce02bc36e9c60107bb43c802a1c48133907bbb59394ac1d64eb2b04507d8bb6190a4106e801a7606900d9525041c3fed92109041f7706fd8013312f120124072c03c3aea19641061f83fae9e014d7dff948424106ff018c1d31070e8192e07dcd6f4012412a12b0fc1200fb0fa12f1216240600b006e9564f707cb81f2c281ca02d0241ba70617b70621418a5077da1ee55281a7b954a042e550e010e9738281eab07cdc1ee1301f655e0141b7a069b000fe1271261200fd12b6200ac06e8524f307ca0630506e8decc19b907ca81c7c1c2b428300a0061fea2e50e8107e21cd802a1cc0107af0907af81abd07aa01f625bd06df41a2f069a5e9761b952c107ccc012312212b12c1270f90f80f40a806df53bc1f2487a642a04707c941c770dba878059ddec01ce8ed9421905dc01978065d819320e17300dba73804186a00fdb97042f81eb773a642a04d77407ff82ec2841b7d0a507ce96d41b750698400fb0f80fc1240ef0f10ed0a106dd818fe) (cond (Nat.blt j 30) 0x402a5cc8107ed086b96f50649dce9906813d9d01a3006c00da525041b73eda9529041b1a981f2b06b874a21b041aa30c741080401b51a21ad17e07eb803299541081b7407d06f07007f9c1b3606d901c70072e8ba41aea076006cc6805f06ac691a07eb81d200ad07606e06f07f99c694828173a520a04632b6eb87a521a041b60072d8b941ae6072005e85e05f05ec6b85dc6806a05e41fe207b802fbb6948241341bf206fd9cea54a816656ab069e5173a521a05ce9086810f2073f3b5484241a4b962a04b06db459401781771a01701791a41a91aa1731a71a107606007e8c1cf507dfc1fa107eec4982a5c8601067d419c1d2000ca86104f0097521041be906fb58f5a8da9018af166c86fe5b041d31074bd207ca402a60c81241eb4a94b52b046073cc1e6507e869ee58a81642950b05886542c16a76a96ab13d06cda6e52b040176065dc1a67964b52b041bb807df4d073bc0005210504c5d482816a56a3005c05d059458458c59c5a45e45a05b45dc1fab07dc419e6601cf107dcc1ce50a7060581d750615c1972070c81eeb34329cc60100ca73204329cc2015f3070c47d4c59482815fd13567e0a0e01d21067a836ea0e01075d20e9906810ca97380432a50e01416520a06a52c86c1739410a04016c13713d1351c1d7d07dfe9ed50e81a73b21b041c7066807ea49fc1af45f36a8 (cond (Nat.blt j 31) 0x419a80768c1eed0a0c41cfe008987d08a0b074b4025900c12a307c844fc1f7d0a3e401d8848100cba910432a58a010cb942806e588424107bc019fd007ec8902a590a0147f075d032a60e01007bc7c07e03b42832142a508601060dc02a5910106e9c1d706fb0ad739421a0401e61e41e81fa0e90a0b828fe7c207cb04a845019f30759001fa0a0a47ec79479c78c2d42d8282d0a13802e9d941075f01a67a64b52b04036d48c100db52504036549c107da02f8a18406dfc1ba5072c5ccc1cfb0a7310804ca428330a906ca819ee639521a041df00078c28bc1e71f36f06f10076312041f9bec6c81d7c0c1f76007907b0196e075a41ded07fdc1c36007c07c47b81d7c069941f41b5bee0e5906815ca067b001bb1be1ba1b81bd1ee1ec0740a0804f41f7c0629486eb727142ac2b01f60101a391aa4c19390620698c1de85819e5067ae992c86c121ce590681006f07ac196277e735007a06e592a54a81739520a041d323469001e61b31af1e51b706d0a10a207fe4287b06dc01b76ba96429041ceb0678fb6a4ca410a9310804025cc5c10dc6548281072a4cec01ad1a91ab1bf07ffc2a01f82a41fc1c7c07cccbd41af2a63b21b058ea48681066d81daf006d46ac6982ac1ff00a1ec1fb807ed81d2c074a96a41d5612d0b707db0f081b6725bec01b41ac1ad1bd1b11a81bb1a4063 0x11720f623f00190a81f27d269ba942190441be07c9ee5908641642951b0428a3069e01ebd077d45b5bdc02760a4fc287e12e077c0026d749ec181b27023f27d4401d880815753aa0671b6181a75067e47ffae588241962b51b048e86d4febfad4424106bb81ebb629510a04026759a26523e261709c89dc0259088128b061982b01ae177456f241ae3a73b52b041f3707acc19be073e8d07ed402e944c1a72b51b0454ad075801cfa641950b042a190a013ac077a4eac8c60ca946c1077f08bc026f070f01c64077b41df507fcc19e2077e48bc023e35123b23d409b89b08e132cc646a01a6b0c872080401d080810a256500954200581ba227066d41ff90b01660be077dc5cc1db3eda95190419ad069850a544281732951b076e7f96c107e9d287f9508641a62b51b041c3e060b400c97630032019b50042290729400c1ca2002221072ac00c8ac89dff80088a01ee20022317fb01d08022123922722323122223523707ebc01c841412b40a4a8021d49412c01d48081062f912c014840411b3065d4506d20025908010669d3068bc1ef813e12572a951a0432e9ca01008bc7fc7ed42ad062e41fa70087325041be10073212041fab007dc8808988c088c8ad107e90021d09410074212046a828fe074c549dcb0190cf0c85942c14a42c5101efb17983a942a047a07ac1a79076e032a1ca01))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x41c2a56c00af81f4294284b80aa0288aeca9ca98ab4afcab01b352032a10e01381d26067e07f01c6e1b77c18803659141067f01de50a3e07f81f66061fc1bf30ca8638041beeb96321904192006ad428e007be81e301aa1aba8b954a043f6e1e0122926c1b10a1a01aad36806284007607b2a72ac07a2ab07e2a12a5201d2022e067c87d81c681b1068d81b7207afc1936068c851f9564a8c732a041dbf5e7067d81d6500a8720041d680a4a7b943a04007a2a82b00720762a627d2a127c0772a21ad06db81932068a81e2d0a2ec1a321f2101c64073f019ee07db41bb006ff81d66067cc1ef3076f068e8ee54a810a3b818bb0ca3208041f3b0a18c1bec1a700ac09f0a881c01dcac81d0a80ab4a8c1bc1a079d2547a07bd6ad15903c1d3f075857841cb1141b27125272067ec1e2a068972bfa62810a2dffa508641d86e94b04007027807306d2ac06c077b0ab81acd4819078ce447907acc2c1d3b5bd00c74240428e506507fb650ad46c106dd41d3b072ac1df406a8c1a01ca310032a618100ca964049a828a2078d81e34067b4282e064061c819402792a4277066066c82269067d01e21067c828af1419fc17d064009e0aa0194032a1cc1078c45f403f2a1010a0ab2a7f96c1061b418002740642770672a457d3b207b881a7d0688489c9906fc1af907b9802732a12690650b957c1ab 0x10e80602ec0e01a0079d41fe907b9429230b2077c019e30f847906f93b550864100becbc0bc41da4739510a0401d44081066b46b91e01de007b8402e62ea0be2ee2fe2ed6cbccbf0ba01a3c1d0b01d6b326510a05fec18362bd43706dc88941f3f281e86b1ce508281426510a043e6ea5906412300a4d8036d51410a0ec00b92e80bd2e42e02f7068d9a5f1068c423c8e01dff0729c1865062a4ce10002d4bd8b8cb84bd4bdc7076b8f2032a18a012028380c1b6b083b002bf0ba2f52e22ec2f32f00b32f42e114d1870a0dea56d06c106da41da96230c1b612ac2632a60a2881e6207aa0196b62a941a041969073a818ba00af82dcbc4b94af02c0ae802550441062f41d6607699880995d541a04036d51c10a0c40255058107ab256d5068106b994ec7c258ad06c107dd81ce7d96e43b0400af2ba2e92b22b62b82e81c62b7070cd78c1c730688c1a2832a0a498195042013f8061e81bfe071e01df00a48c01cc808134329c820106b801f3307c9402ea50c1236308c0523506fdc9e0287406ae4197c0a38000829e500ab82842982a4b88ab0ac01908841e87e419c7e93071cc1d2b067f441ec081a2207c981f22077ac7fc1abd0a3f8900b84280aac2942a0b481d2a067f06ec18c1d74070b21ea50e8156d0b85f1075bc007e2a90a32e10a6250074a019fa1b906cd82dc2075b81d725f0) (cond (Nat.blt j 35) 0x4032c33433c12132833b33732f0fa3263243126350a7b9f069d53341deb06700a9655041bb0244c4287b077a01db866a5e607280287d142865063b019270a963280432f2a8b543a041ef706cc969c1b88f01d3407f8c1bc03380fd0f632f3373243336c506eb44b81de5667074bce069c41de70632ea22f07a98297f063fc19af066b803273213253370fc0742ff3320f507332432e3363231da06eb04b41de4666075b0ddc01c840810ca7108058aa54681074ac2a5442010a1cc962c0a7941a6c284072f01de2781ce2065dc1feb0a4dcaa81ea7074b82e81b2c06ef29ee50681068f0890a841e4b908a428e03e007a8018f9003d8c8429673302f92fd2fb06d32832f1d8a829e3501a6a2032a0ca01076e41cb97250a5b01a0296e464062ed0fc18e1071941cbf632951b042969078d8286f964b51b06a52d46c106c981b01f791ff2bf079ec1e77063e18ea5468100bc8beccaccb0ca8bccbdc1a0c98bd03a0be83c0ca4bd4e076c01d78060a41a3406190584bac1eb707ad41ba02ea0a2bc1e731a8069b830a59c18d1981db2062f1194292d4a1832951b043fc69895640e506fac9b06e41cef10b14286a003a4be4bccbe0198c9c3b8c843b03988c41d76061890dc90a1a471b80ca942805ce4842810e0a92b51b055801cebeda965904ac499c981ce550a812a70bf06bf42f803242fb (cond (Nat.blt j 36) 0x107107bbc0149182941a81fa50790655130710a86328041fc18c29760698503c6cc1b2806cc0bbc1e7b541e428700779761b90ec10020a7a801018c00cd0020780020a1001e4184d0b50af0a58c1b81d46075b81f8188f06607e84dac1f1d0a1b41ac1bbc0a48418d20096320041e330ca9328041c41b97729631a05ca4c42816800740b0069401d6307070293e0620a1c8c2fc06edc03aa12900ea41b2d00ea41b3000ea41b3300ed41c2200ed01c2300ecc1c2800df8ae4037d379d95eb4b0403ad2e500eb01c800e90f8003a01ab60039c3a800e706be4016b077c800e5077d403a5a93b41b040163078d00162078ec03a2065bc03a132300df01ef900e801f2600dfc1f2900da8d98192f004ecdeeea588641004e04d803663620688003630a284036436006ad8033f3b700d901abf00d9032a5ca0100d84ba0036266b00d84186e00d80490036e0a7004cd9f40132064f401315a6004c01aa400dac032a610100cd4196f00cdc384032a00fe95504032e07600cbc18b000cb8036550c100cc0cf81f0494ca8ca03f8507aa966390a7c818c1a795d1073a44d832f2077b41e3723266f0a2802073bc1ff82b706fa41d3b06ce439c032912432732b33e0fd33d3d5069e018832a1c201078d4287e076ec4d01deb66d5e90728c28a00c99818ef07c801efc064a81b37076cc1cea5ad0ec1138 0x100309f34bd800c80a7003441e23003101e7200407a005381df20056c1fba0046828390040b500407a00406400461f0035c1b6900310ec40081fc00d506cf80088a000c1a800c294008294040b3480c40ba8728041b375c6e990a0ac1e7407ae81f01ec1d7c0610a2941c76001fc300b288141ea0079e028370740a0b42829062068e05a429028a307bc8190297b0a894cacafc18c1d260091c400732110401cc84c1078673075dc28a0071c5d0a10a5e0af01d230779c1801902a22))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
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
