import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,false)],[(1931,true)],[(1129,false)],[(1178,false)],[(1197,true)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1001d40372a4c1001d40372a0c1001dc1cc036a6001001d4032a6001004d803b71d01002ac03ae1d01002a4036e1c810029c032e1d0100294032e1c8100f0a300b987104006b00dba630401c02a6184100800a97650400aa00c87610400a8140261d94100206a00294000007c100987630400f000d76540400ee00c76540400ec00c76520400ea00c76500400e800b765404050037290c101200dba4304007b00fa94504007900ea94504007730036a514100328036a1141002140072000003f0402a61101001bc02a6104100800000ef0403699141001bc036590c1001b402e59041001ac19802a59041001a4025d91c101b0087643040065009654604006300965440400a300765460400a1007654404000000bf0402e1cc81001f001d94d81001e801d94d01001e001d94c8100f00a94330404802590dc10100096433040000000f04021d88c100600a94270401002a5094100000037c100a942304010025909c100000033c10096423040780390c94101c00a4325040680290c8c101800a4321040580250c94101400943230404801d0c9410100064325040380190c8c100c0064321040280150c9410080054323040180150c841007007651204000000af04010c84c10000000bc10076502040200148404100600421030401000c840c10000001fc10032101040000005f04000013c1 0x12760fedcb80402740fedc880401390fed9880401c9c03b726201006ac3faa6201006a468c3f6a620100313300412c00312d002176002127006885f03b6a6201006802e83aea6201003138002171005f02d836ea6201008f43fb71e01008ec3b72de01004b83fae5e01004b03b6e5e01008d43b721e01006a83fae1e01006a03b6e1e01006983f2e1e01006903b2e1e0100688372e1e01008a43fb71a010089c3b72da01008943fb716010088c3b72d601004f81e02ea61601007fc3b71d601001d02ea5d601005c83ae1d601005c036e1d601005b832e1d601007d43b719601001a82ea59601007943b5d96010078c3b1d9601007843add9601006fc32dd96010058032e1d201006ec31d95201006e42dd9520100481a0ba98380401380eb87380401360cb8738040502ea58e01004c82e1d4e01006b435d94e01006ac31d94e01006a42dd94e01004a82e1d0e01006941d950e01003b060ba98280401240cb8728040000008f042ea58a01005f031d94a01003f42e1d0a01005e01d950a01003e42e1cca01005d01d94ca01003d432e1c601003cc2e1d4601005b831d94601005b02dd94601005a81d950601003ac2e1cc601005981d94c6010039c2e1c8601005881d9486010038c2e1d4201004f831d94201002fc2e1cc201004e81d9442010059003fb71010058803b72d010058003b72901) (cond (Nat.blt j 3) 0x1338a9643290403752a39864329040373fa54329040371a95432904036f965432904013efedba1904032ced964190402fe27b9876419040279987531904027398653190401729854319040132fedba0904012afeda5090402f9fea94090402fcfa964090402faea964090402ec26998764090402679875409040261986540904026398753090400fafeda20904033bdcba2090400f6eda520904023b987520904023598652090402e1fa942090402bfea9420904023398742090402e0a9642090402fd2b9a9432090402fb26698432090400e4feda10904022998751090402b6a96410904012298531090402ada94310904023a98431090402f9fea21090402f70affda21090402f50b4eda21090402f30b1dca21090402f12f3cba21090402efed921090402ed0a1dc921090402ebeb921090402e9fa921090402e7ea921090402e51eb98721090402e3a9621090402e1ed521090402bfe9521090402bda9521090402bb96521090402b9fa421090402b7ea421090402b5265a9421090402b31f298421090402b11b597421090402af26496421090402adf5421090402abe5421090402a9a5421090402a795421090402a50e698321090402a3a6321090402a1963210904027f653210904027d271f43210904027b26fe43210904027926da43210904027726b94321090402752695432109040 (cond (Nat.blt j 4) 0x4046a964a52b0404a7463943a52b0404a5461943a32b0403b5875962b0403b3873962b0403b1874952b0403ab864952b0403ad873952b0403a7863952b0404773e2843952b040475436643952b0404283a5876942b0403a3875942b0403a1873942b04037b863942b04027a853942b04042a964a21b040423943a21b0403af843a21b0403ad84a321a040270853941b040371875921b04036b865921b04036d873921b040367863921b040266853921b0403a0843921b040365879431a040363879421a0403f0964ba0b040439921ba0b040437421ba0b040435921a50b040433421a50b0403e6964a20b0403bf943a20b0403bd941a20b04026c832950b04042927e821950b040427621940b040228851920b040264831920b040421218640a0403ff218540a0403f43fd217650a0403fb217540a0403f9521640b0403f7321640b0403f5321540b0401b8fedba590403a6fed96490403a4fea96490402f2fa976490401b0fedba290401a8feda529040377fea942904037aed96429040378fa96429040376ea964290403682e598764290402e398754290402bd9865429040178feda3290403602bd98763290402bb98753290402b598653290403a5fea43290403a3163dc943290403a133dfa9432904037f33bea9432904037deb8432904037bdb843290403792ab9874329040377 0x6df6a5a810148d5ca1f6a5a8100e8ae32a5a8100e82df2a5a8100df95b21f2a5a8100dd7727e96c1013e6e36a5681013df1f6a5681013d6df6a5681013f6e3699681013ef1f699681013e61f699681011b7c965a0403e1f25968100d8f727e92c10158aa5bd52c10158365ba92c1014fae5ba92c1014f365b952c1014eaa5b952c1013a14e0cdf25b692c1013994dae5b692c10139321b692c10138ae1b692c1013831db692c1012faddb692c1012f14821db692c1012eb217692c1012e2e17692c1012db1d7692c1012d2dd7692c1012ca1d7692c1012c3197692c1012bad97692c1012b2597692c1012aa197692c100bdf2769528100bfae1b292c100bf2ddb292c100be939a1db292c100be2dd7292c100bdad97292c1013821db252c100be6596e92c100bde196e92c10139a5ae95281011a71f6a4e81011cae3690e81011c31f690e81011badf690e81011b21f690e81011aa5b690e8100b82df290e8100afad7290e8100b8e5ae90e8100b861ae90e81012910861da50ec100ffe1d650ec100fe619650ec100ad3697a8ac100a9f25768ac100a9725368ac10129259368ac10138610f68ac1013b72eb64ac10108edf6a4a81010b2e3690a81010aadf690a81010a21f690a81011da592e8ac1012ce50ee8ac1012c610ee8ac1009fe16e90a81012b51a650ea4ac1012acfd610ea4ac1))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x4bed10764318041c83c81a05d143d09114d2388c832dd460112d7401d50d816de060293e93b433a626d8f68ac1540963a21b04029484c10763108054ad0c5482c1a96520904042007a4220a00694ab0a80fa4e93ae06a1ae06e4282f04ad2ee2cdf8de8d68f06f3ea00ffc1e51984a7597a92c155b00ff41dcffc1f41992a0295084194396df658e814a92ea0f6007643604594fd41d8c8601963a52b06a58c82412e8b7d643a05380e94184694194ffc68432dd0e0143d47506337a374370b63d92b04036949410feb63806df69528130184ec0ef188c7a13918e550a8116b0cb7528043eb657a92c107532080429adf659681b7d952a04e8aa594ca414f30cb653806df594e811b597a8ac100f9c1850bad93a8ac1d64ea2b04ccbfed6a0403e374f9418cc46e0fedb78041a92acdc0c3e6282aadf658a813712b116b0bb0fedb68051dcc0cb7328047adce1886811b62cd88df0cf2e1b64ac132d9368ac100cb8640432d90e0100ee533bb64032e1d814630600b24a13660cb72180459453bf16146e27900ea42504480cc032dcc60100a921304780053d26536f0764218040563edfa98a040561ecfa98a04053febfa98a04053ddbfa98a04053bdbea98a040539533cbda98a0405fab8edc6a0405f8b7edc6a04053757cc87da6b04052bc8da96a040529b8da96a040527c7da96a040525 0x10754218054d9086811b10780064ae12856546e46c40a9803fa91415bf90c42411c04ab12552a4af4e43f3339381a81d0d84c5508281012b53887c4e36b305c404a812253f4e106e283ccda803a909c16a81ef6b0089fd0005d92a92fd1e8c0ba532804584800a65370765b90ec14730c96328040965a43b042d91e8f0128c59d1fc3e54d92852e31f659681c8d965a04031d4d010650c753280432150e0146eb85ea4b0431cc8601349c14e1086814350133660604b94760f05233644f54784af6a70096430059a51c59e4cdd094bc7db86a045b0d07a06b31d6190e8107a2733e9075321804fc0fb01d4c42010a7c86da2b0658fa8ac1b8e965a054e1886810cb853804063f32d67c42920ced6e554ae46b0e54b85bd5670c764380432190e012fdb86ea4b0431908601631b6e12812a196886c12cefc03929d1902f938d1f52d539c3a97815814c948d3ccff0cf031d486010c75438048e0be198508031508601c5db84a04ca870fea96806e3aa5a813c6e996108681658431a048f2e13a8ac13b500c88f986d194e486c10c753180404370b1470342bcbfc20bb0bd213d86cc04e94ab0ae2fe00984310432e10e01db8e54b05380d84b948ea9654904026194410cb865807b6e19241008764104a801f032e086011b9017d53f81ecfd0042b0a54b82f942d0ab0744b64aa42f06a06c0b3125) (cond (Nat.blt j 8) 0x1c5d843a071bae5281d84ea2b052d03c1d61086810fc1218ee4ac11406256a53313370c751080431d8c601516320a04f8805381003fae94153d3a842e3b05ef1aa3702f80c762180401f252217c5a153b0bf20fa90c003aa59413b31ef27b0f60f006e06237b106f7a994ca41a65e43b042b93dc03e62780c75308042ed4d9082812f2460002e0fac3954f93ec5d56c94d148c18d6e82a07cc03ae19410f111cacbe91c1bf92e11d12a85a6e1ba8ac113313cc7d643a0419c01e75aa53a0e100edb80054bde5b50a300eb8630403b619c10b13e41ec0eb55b913f003b6e0815304f316d5a03e14f70bf0e02c8ec031d0d01c7d943a071f594e814ea3b20f71ba1b80f3c7db96a071f658e815e05b3db9ea4b043d43a11ad19c3eb653a8ac1c7da54a042e5086014b4006e4298ee548915a81e10764308042fc900a9655042c41d13bd4a939c5855f93a53ac75ac4e5a954309041bee3a552812b12ab4794755ed0e5eb865290438c3219520148bbc49919f21b64ac1006c432594e015b65e4577a96542906a5950241eb8654904cec02194c810650712b4738542a0418daf1aebfa908241125450d091272e6019d93bd5b06a53841d8ea53f12e44cd4e15c16c53c801950d810065431040299504100ba54504180284ba48bc28950c9652804d00ea924050b4480afcb0c731080480065421044 (cond (Nat.blt j 9) 0x4014c40014e701b5a9649a15c07a8352e1bf4b862710df1ed518059d7bc3d44e43e42fccf039c025484c142512d12e4ad16e017b5895dfcd98ba03cc3d03dd5b0fb04b528005a023d595b479d7b15c53c4b4bd0fc7518071ffb5a812f3303259460156c1ea1b3162550e968c98828c5841a560661e20f70676217695281b71b94e44b232844698ba0010c80411210f7072c86da5b0431cc8201130738651a05ce194a810b41651640bc124754ba2b0405632eb57c308ec188f7c6ec3c0e4331bd5e25657ae7031d482013383265204f21b1758621a0480a00f9008c15e492387cc706e03b4b4305601ba5bf5f7a96510905c9028001950cc10fd4700054100052bc22b70e20e35310e63354fb1ac102cc50ac00742c575148d04cdb2181b40e953c1b65bb5f376d4b24fa0053102046a90ee192e8ac10bf738641a042a0056b0d0a171141b067c1555381b25b75a966a6b66b46aa6346265f70ef1c3c1bfd1a0fb0fb8ec83d8cb9cdd3d9df43e02a83c83e4484fd8ac8972c4a23fad86ea4b0493c6912e52c4bb4baca2cc4bf0fb344a10392015a5500fedb40511ad6790fed8780515341ae5b356d5a56665b71bad8ea96a05ac5abd8bd8857c97883fb196014ea42a0f00f13283e87314f07770f20f3c5d864a0508c3a0f9428c3ac3e8fbcaac314c860147ac5d863a04717c4b14a92e52e3 0x12470ef13100a6535052a49d4036589410764108051b4dc7fa9042412f8133632a41b044a005e15caa81cd6a08898fc266d2c3a8e803e559800969d6ac652b32f5e0588f41c91dc1c09fc5f82981cc28c7fc4d08858f96a56944c0dfcdccdb55954f54dc7d9abc1b869c4fc6983983d87a805b95a65aa154a8cb88818cd1d16fd52a817f06f27e1ac0a50720a21fe1330714766ea0730a32ee2ea0af0b50fec73d92b05ec95fd19c02a4c9c11c6ac9b07c59da18ee8ac10b64fd106acc8480b91bf56d1f2016d56887f18bd1c16ed12a417b06b27a1a806d4720a106e07e1fa6e606f07f6395a63ae11fcc6803c44c81d8c82013af2e90aa0b00f9c7d863a045a118850b12681a30b367217c1a84fe4fa1ad1bc0b61ef56a016c9cf16d49bd5fc7e58b11b56e0e2a117807e07c6362d4f4ddc56640ea0eb083803dc4a15dc3e805b107d06a07a1f66e206b5b73419c4acafb1f61968100ed865055f07d98a51a89f85d419c1e43f02fd9c8fe8494b902b50f85fc057b1f563253937306646b5b40642731726284691a157f7b8579e543109047d54310904015084c117f1212640fed548042982a94a42b45fc036948c1016b84277060465789b45b15d47bd8895e47903992f508cccc3e02dd8e85d2950c42411744b00aa67c0c7420804533b01d4625ab6c9a85a55c87b17c4518de81ac34a82ec)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x52849dd4cc02f60795e86f65845e4060dc5cda8d9acba0e81ce94b01d199ca81189280c901c41c06d50886ecef9781eb81a49d81a81ac05e76f55435e3060d8c950421099809fda901c0dfc6d000750772f45e25e66f450021d504132338ffda9929c9edbdc18342e30edb758042dd4ca0137b67c0d7ed7dcdb43b61d60127052c06d47c17f00bbc1c96f418303772263402dd8d0136eb7c963a06df650e810609fea58ca415b5409bfb67e92c15780feb75806dfb65a81963da2b0402e66ea1371ab0087531042e14ca0126e5e862f0b7321804acc02dd4d0100b841916cdb8418267b45bd5af7b66744e10b41323c7a8e2b32b162c26b63a70680fb4698d636630b8d965a04bc0aa8b89ea45dd94e90ac1fa653290432e596015a700a42130403ea5941ecbfa9b07b5be92c15670fec8780723b59681653da2b0402b561ea16c42dd50a012a45ff23e5a25a67f91bd3c5ccf805e5ad0021d51012a56247f41241304e946b44ffd94ee8ac143c2036e50e0177cfedb64907236d968124ddd5e5d9fb6fe92c122e85db42a043b614e0100aace128250d403b6e541fedb949050ee16e50a8113c0c852180402a6258e56c16b169032e0ca012fb5fa0d0c44d0ca6a5bd0ec10c40064b96363eb4bf0db965807b6fea6c10035e100feda50405e127e5e75b25ae2286650ad0ab0772a6749a8d532 0x10eb6e0b86da2b0418740656fbc64da2b05c061f58a489d4dd886816f744bc8195bac06ec3676ad0ea75a0ba4218041873062ec6dc4b4998183752a3ac3721e86b740bc1ba5ac4cd8ea872d7814f0b98907700d8645054cc1a455311700b75108051f05a8b857cb21368ac13f9b5c843a0406e60e43612cbadb9018323a76b23655c18b61b25251e36ac3310b7531804db133a4154d8b801c54b8192d7218e8123f0ed865805bc54f87e89d44863da2b049a57a400bf3683a25203e43e60b76318040321d48106b6e12ba3625acb5c763a04a0b531080406bc3370ba060a0df5aa0cecd4fb2211a81b95652818ac49ba08ddb988e0cf5ab13bc23bf3e126e2300e51000b94ee52c3fa0b6c6db94a0400b756a0c8631805d7218e810064310047c56dcc59082815a2942ba0b042bc1fc0061911d10c8ab4019084817350b7621804ad8dc19dc06be062a17e56b4186c3b3597143327641a052d95a800aa3290ac41bd17dd4550c5bc0acdab01a5af12f4ac4182444cf4186a3b1767007630205bb401d8c8815fb52700c965205adc82a62aa41e3320b7643804b24e9c8b5c643a06d7250e81060fa58e882c100dc64504037250415ea5685da6402ff56d7258e810b5321805d4e50ac1537642a05a912c402fa07b07d69ab52b852a25e819089fd43b6dce0132d1763ff32f0b75218043b61ce01) (cond (Nat.blt j 13) 0x15e6060b9c9c99994e50ac12ad5e736706391a8d9bccc8ad888c8dfb7ea5a816666623681ab5bc0ff72975c864a0403b595015e81322330ed5438053ed536e4a8100ebc4c8881d896bc1a4ad8d63d5f74bd4bf13552531c90508ce5cf90e49bd3944274379004c5bd0eb9d84c63c5ae0683842bc2ba4bc0a4069062eccaccb55b8cb87fdcc5be42c43881ddf537641a0594e886c14e877737a0b600eac18786f112e21c81cf895f34fd0a1066062e002a480c100a642704029880c15a80622af6364b83275683281f9431a20b054c5882c1526317640a04fededce42132f0b66f042f3750660049dcdc1e9e32356453c12446612300e8dca1ba8498a8dcd81e5d3225633230665fb5a3007643205dd418f7007643404ae0aa01d01f1cc970654356518c02190c010ed9658043fbfb650a410fe6f335892e3650e812453277206e807a36d0a1795ac2ba1f650e81874da2b05eb4c5d08281009d832e0c601b84da2b04c610828101af03e04061a9ca15d45a01acf2f44295352d0dc3d03d5ba82d82e150e012f45ec5f81fb0e9854da2b0403726f76b90f506830bc5099c954c884340f10f26e70b35722722f25461c906d7232819418a663215cf48ca1f65968123507b2362e42fb0b7310805aeedf190e8100db9ad43c5bcdc855b89b819082ed52e2ee4619368ac10b8643804036e88c142d0ea (cond (Nat.blt j 14) 0x56e54d4d880060c018a277b7b90648c1921063ed9b10b96e01b0d851e94d0188007b1ac3217f663f7b86390649c18a177a6f73a8086421804192142c0065423041a51ddf5653352ae6790f91a776db94a0400771a87b46350648c187d776473065c0193b6f95e9064d0a9884372418750ed753804577963a1033a41a475db94a041883d4194aa9184cc5a5610019387b163206480187a7735e26743b42a90643304725606801a45b95daece8404302e52ba5600aa37d6ac01d94689ab5ac41a8187777055dd0d0ba37e064b15b58dc57f410a802150860175cb84a050b429cb88adc006e5e426e78eb8062f0cb854806e1768ac13bd5ff0d04f7638521a05af8017a4ab7700bb1cf36c3ab5f726007836e2f42c8b8d954a07b67e96c1fa543090401766e36e10cb8428053f93f0adc929088ed8036e19c13a511fcdbaee369528162800a9503054fd5a52acbcc00601716bc76742a2614285723352f2cbed96a052a6e3650a816b6123005b9d0618dcf15ec8064c8da9ae53d43b618e010cb86380442b137b0c81693bffa9654905af9fa80650e50d5b85fa4086ba54a04fa5afc77e74230059d7e94b818fa6b84a6063cc02e5094167d163c8db96a07236e528164db92a0432194e010c8421806136e4a810ed8438052f002e5494186db95a043b61920100ed864056e83b590e01008139765 0x1060a219768ec121a918e818d280d8018b2060b4031d8c8127f965a10b07b3f6de811636f10fec6380610f686c1c6ed84a040060c87c8dad994fbcfb8cd8dd885a10fec75805bf0fc049803b219010ec6438040060b87b82f58dc196d061fc1871060e8f62f20da0d9d5ad984fac666b2b53720ec7315ad57d6f300865340418a26f8378865da2b041af1fb61a810ec7538040060a47a4d898f0f98a62a6323fc3fa7ed0cb86480599cdb169d5ddbb419cdcc01e7061e08628732065cc18bc7b5660065067069060e463f80cb8628041ec021908415600086431043ac02a548413676ee5fa0c1c401e262362b63f5ff52d3663bf5f9070543a21b047edbb0db01900060d02bdfb19b4193b06194c7b224026108415a206b00db8430463725650733ef10014c8501a9653190419c01bb0aa3b8ed8f54b05cb41c0183901d81cd12b06c8011ea819647232b73b4381824064b9db2e12810086541054006d59a0557c0819617200706ec2b43b11b27ff3400a311f81984192f0c1f6594c42412ef066bc01b2060dd5d56fd79c18a77a0184060c4182472972573d3665390650673af06b4250cf8400a01b15be7bd63e064b018a677f060d8c9865740680c18300608dca1c91cf0d954e01981a832190a013bf06c4231ad001f86bd6f01834572066060c818a477d081b8ef81ac1946b0047b66f063))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x4ddc02a195c14bc1a72060dda9c899c2596886c112e060b018f76354e7640239008632305aad5ec98d5e4ed82c0ea88d418f5060a939595dbf6146882c10178dce5d95d84f855e58e1086811c5c004303b815785d8dcfd5dc5bc6004888cc186d6ae3b90b425a990c0183f29ec8c0678419ef67a875da3b0403b61d010618ddf019267ff4602c3f10b5ac0021908c13b45bd73f73b57316b75c843a0400fd10183a15eb477790648dff0da8cecdace9035d4c60167a43c730064d0be076b23b1075431805aac3dc00fa22b060dc02594d417a90c18ff7f8066bd4c54cccdcea10e50ecdbdff1ac58fe192e86c123427d06a37f173003dc19e60f152f36401fa889d9a01a018b86b2061b5e9818fc7f543613f17700642100419b00c86218040218c84109fd98e45b88bce894b59dd5948841f00223664064062d01971065e41b90d12c0e8432e1460166f33e75cb83a06e0f68ac172b6e53fa0f45b75fb062f40061cc183f1ff668067063c81837063d1fb4182b0c2acde56c0185db0de1be15a199926723fc422090d10b90c02d1837d67e1d9b0bd419ed18bf4182d0a0399801a4d98183320a90a3f92dca8d532001872060f83b47f8de0ddd9c5084fec2a818110660cb8418056b9991da99981837678063c01835063c9fad9e8ca83ecbcce8f6e18ca41dc8632905972e128107b378 (cond (Nat.blt j 17) 0x49e06143218ca01068fc2e019283a5068c5afae1b68ec13f4068f0db039c38548c1d5ff50a818a23a357d76d065c5b70bed8b5db2e0e81064c957c1d9ce80163081a3c0b5064941a3a065a418620628128d3d4e84ebc0273065a018611c19240b40689829818656a85b2092884bdac09c002721819230b36b30689419fe0a5061903bda9c4c43865ba2b04b9419263b62b05f0002063884064842c5ac41a23067f028c18620ed6b91250a95eb62b6ef2af3fb3f406494ff1cf400c18bb064802c01a220a2061842061cc1964060f43c43a0026e6a35ad4a132d6ab26b004f09b41962060ec18790647ec066067e418db8033a937a0606ba065a91f0f884d4facce3b7ea5e8146647d6f10e677b060f8ee16b49a439c013a26b0616be468061dc189fa819019f90689dac9ed819f706295b98e3dbe1a35b061bc3b5d0e012d6ac55f776d7752bd2f05ff2ed10183c6fd26763174db92a0460c7421804006916e004d4999c061c9d7e57c19f206281b8492881d69c186a6b973d0c74318071f6e5281261060d8199af53c40210c481758431a041845a0ba1460c828106263c726135009801838061b1dbdc9d9d50e84d018325f54ed2e67d8ec023f12e55ac90f0186b59ef98067b419fb6a638f061c418796ba007543105d6150e813e37a8067a5a981932060ac1835742f8b064e1ae802a594c1 0x100eb86404fe15f00061e5348af1462b72300dca3306d9728ec172d4b7069e01825181a2e7777656fb57d56357b57f3b90b642180418a7260267063bc9a42dd8c2011fb1f60669c0190c0012247224b86a87ba23825df0794a738421a057a47c47c802b52cc068c81a306fe5ba0065323041a7a0b63218041a717aa7267245fa069fc6c0ea402d90d017fd4af57bb65c94b0401d50d01539571061f95d48f8193b06398ce0197f1ea4b16653330feb658052a6dbb612817b95e11e9b6c843a04014187e005061cc01018a6003062a400819690024ae00a981979062c818be501a6e069b039c193737c4d00f70f1152ec307f43a1c1a34068c9fc468d6ac4201a6277d6f9061e1bb528d4cd2a52dc295090d0a4066cc18aac76da3b04192e062e4ca8fd82c11fcc85ec02cc6b16e0ffc0491381a6c0e5064d4182d060ad6b569d08802a36b80819a0441a691a05a86f65e460a8018b50fb005c4a890069a838c1933069a018bc6fd062b8ebcec074285a9060a51fd4d50d81c85fc18b40818746b727f5e30fa00a845c0f0699c1a690e2064c8ebc18280c632180403190d01068e5b981972062dd0ceddb68ec1062a8ead6941a3c7e9775965a93b04a9fea594e41479372243b439c652947f1c1ecfe854767a70c1f4865cb83a041924062bcfb0298688bdcfd42a56b8069960c8681064d80167)) (cond (Nat.blt j 19) 0x42e194e01281ab0065e57b12bd5981dd49dda19d94a1d886060d9fc1ad8cb85066e0197d541a20b052ca1b6952810098631046f003271f607d065d55897a148dd914901aa65e23f66d095a5ec00196632607b07c5615e75227635230f727647f63523722db7c943a0590eb8438043fadce0152400c881e47c41e01b81ae206b801aa577577366f009632704186c4fe7386401d90c01065c17069fc196e53b5e13e7060f53f1291ab41823060b4182b0620634add7252c13fd3ee065c5e88323106367623052062c4c3fadd2012c0062e81d07b01e01cd4e0f91e816f93e5f060b76ca2b0401d88481065ac037294c13c42a14ea22822900b7434048badf29528115485de54dc18e82001e62f706d5323be77a5b84f362887da54a047e61f655281776445fadf2552812aab8ed96a054c98803adc8601064d018e266bebfdc6a0402dcc9012251ff001941a96c13ac19372ab0eb7538047f2dfb61a811fe1ffb86ca2b052f09cd5fc7bc02dd51011c008f2802e906298181f1b80616387303dcf13981aa7060d1da1d9ad9328ec15254ff52300b76460418b50ed8748049d019f5064902dd086014f476a7b8b5c864a042dd50e010b5420805c9402e1061f86c17619701a7f060b12f58c1ca0773423a4654fc66e7e41263ee7ee7ec227b75ca3b06d9328ac12390eb6438047cd3a49cd2fc18e6 (cond (Nat.blt j 20) 0x42f1491bdc8e4abcbc400e70e406488dbc8f81b81af4291958a05982ed48d4c91f03d258e8cac1963a42b04bb8214c86016735697b32e7b85da3b0402e1d4010688419f1065c8be0037250c106cf81b3956a5f2965a20b04bf4b84182d2fe6772fc659421a0418ae001a690bc3660bb2350654019b606bac1ae5067dc19b4066b968589d3a9227800864340482b556106bd8183a7a26b006289589df2e1b696c114bfc22eb5f706f462433066d8690df81871061bc1a002320be3ac4f00c9c54cdbf2e1b24ac1061d402304654ed430066cc05bd0b636063d2f1719bc186b060953a48dc218c420100cf82d48b42d1d06b8ca270066b15e41abd0669818a9254ec61c18b5066f57dd8950b83ad94e010db88be18e99b7c653a041af45f10628d5956b4192c06c00cec18a6065f4b881a57b9d8019ee67887d942a0418a12ee0018fb3390af5b60669d5d0453606290a0a54ed7ee7702dc993b9cf0ba819ec6762e02f46be001a3b0ae5c025d0cc10669c1897d0af936bc2f2008956a47b018a9066d400ab0b03352240668d5c02853a57d0a06281af002e18d010b832180425305a61e90629819b20018f42210ad3320a85af5f10b8630804187c1c197f56c3f80ba6538047917ac19af0629c87e500a6503046f9bf258e942c17317232bf067842dcc820166a6b22b40028829ccb07ec196c5eb 0x400c226c251b400c3c96dc00cb7a6003067a000819fc005267203b8316f4a6063dd6cc2dd8ca0100467b0040679c01018fb003063f000818fd0039c3a41c01af63035ac06a80ba9ec82062f11c0abcacc00eb23f0e806f06bd425a92a25ad064f97c4b)))))

theorem ok : empty (outer blk 21 700 22 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 21 700 22 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1129 : CC8.value h 1129 = h 4 6 9 := CC8.value_turn h 4 6 9
    have v1178 : CC8.value h 1178 = h 4 9 10 := CC8.value_turn h 4 9 10
    have v1197 : CC8.value h 1197 = h 4 10 13 := CC8.value_turn h 4 10 13
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1129]
      cases h 4 6 9 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1178]
      cases h 4 9 10 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1197]
      cases h 4 10 13 <;> decide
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
