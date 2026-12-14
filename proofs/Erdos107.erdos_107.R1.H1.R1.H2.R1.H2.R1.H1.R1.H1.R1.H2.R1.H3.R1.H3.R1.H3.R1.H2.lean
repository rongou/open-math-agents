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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,false)],[(1931,true)],[(1129,false)],[(1178,false)],[(1197,false)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x400c032e9c0100f4802ea5d81003f8036e1c01003f0032e1d01003e8032e1c81003e0032e1c0101800c9873040583d002e61cc10140f200b9871040000008f0402ea590100900d98650401c02a6184100900b97610401c02a5d9410061c0261d94100206900207200000003c1000001f040261d8c1003e0032e95c1002ec02e1d581002e402e1d501002dc02e1d481002e0031d9501002d802dd9501001f003b69141001e803b690c1001e0037291c100700fd9450401403b6514100300dc9470400b007000da9410400ae00ca943040085002ac00000fc100a98440400a800a98410400a600a97410400c03b5914100506200da6410400a300c96410400a107e00a964104007f009764704007d0096541040070007654604006e007654404006900b873404006700b87320400680076534040066007653204006c00a943304006d00964330407402e1c90101b00b87220407001d948810000003bc100da4250407c02a5094101d00a942304078025908c101600e4325040500350c94101200c4325040400290c94100e0094325040300190c9410000002fc100b8712040000002f0401d9448100a009641304000000af04010c84c100000037c100a940304000000cf04025900c100a00621010402001084141006004210304010010840410000001fc10032103040000005f04000013c1 (cond (Nat.blt j 2) 0x4023a0eb87580402380cb87580401330ba87580401660ba965804012f0ba86580402330cb765804023112f0ba76580402680edc5480402660edca380401aa13a0ba98380401380ba97380402240eb87380402220cb87380400fd0ba87380401300ba96380400f90ba863804012c0ba95380400f50ba85380401f60b875380401f70c765380401f50b7653804022c0edc4380401ee0b874380401ef076543804016c0fc0ba98280400fa0ba97280401e60cb87280400e10ba87280400f40ba96280400f20ba95280401be0b875280401bf0c765280401bd0b765280401b80b874280401b907654280400e60ba93280400e10b973280401b00b873280401b1076532804012e0be0ba98180400bc0ba97180401a80eb87180401a60cb87180400a10ba87180400b40ba95180401a00b875180401a107654180400ae0ba931804017a0b8731804017b07653180400770ba72180400a30b972180401720b87218040173076521804016e0cb87080400690ba870804016a0b8750804016b07654080401660b8730804016707653080401620b87108040163076510804017a00fedc404017800edcb404017600edcb204017400edca404017200edca204016f00ecba504016d00dcba504016c00edc940406c03ae610101900cb9840400ac00da9820400aa00ca9820400a800ca9800400a65802ea6101 0x100beb6990824100cd7b690424100b93b650424100dc76a50424100df7fb48424100deff708424100de7fa88424100ddfb688424100dd7b648424100dcf7248424100dc76a48424100dbc9e261c8424100db76988424100daf6588424100da72588424100d9f7148424100d976548424100d8e5948424100d87f908424100cfff508424100cf7b508424100ceff108424100ce77108424100cdcba76908424100cd4c9ea508424100ccc8e65d08424100cc4c9a5908424100cbfd508424100cb79508424100caf5508424100ca71508424100c9f68c8424100c9728c8424100c8c38e60c8424100c8658c8424100bfcbbbd0c8424100bf4bb390c8424100becbab50c8424100be4ba310c8424100bdcb9a90c8424100bd4b9250c8424100bccb8950c8424100bd03fb72e0100bc83fb72a0100bc03b72a20100bb83b726201008c83faa6201008c03f6a6201008b83b6a6201008b03b2a6201008a8372a6201008a06e03aea6201008986d836ea620100af83fb71e0100af03b72de0100ae83b729e01006ac3f6e5e01006a43f2e5e0100ad03b721e01009d83fae1e01009d03f6e1e01009c83b6e1e01009c03f2e1e01009b83b2e1e01009b0372e1e0100a983b72da0100a903b729a0100a883b725a0100a803fb71601009f83b72d601009f03b729601007805c02ea61601005b82ea5d601)) (cond (Nat.blt j 4) 0x5085482c1012e5085442c1012dd298c85042c100ef772a1da4100eecef37261da41007d7fb6e9241012c7fb2e9241011fffb6a5241011f7fb2a5241011eff72a524100eb7b6a5d24100eaf72a5d24100fe3fb69924100fdbfb29924100fd128772e99241011cbfb659241011c3fb259241011bbf7259241011b3b6e59241011ab72e59241011a3faa592410119bf6a5924101193b6a592410118bb2a592410118372a592410088f729d924100dbb725d924100db3ea5d924100dab6a5d924100da7721d924100d9f6a1d924100d972a1d924100d8cd93661d924100d84d8b261d924100d83661d524100cfb261d524100cdb6619524100f8ffb690a4100dcbfb650a4100ffffaa50a4100ff7f6a50a4100fefb6a50a4100fe772a50a4100febb6590a4100fe3aa590a4100fdb6a590a4100fd32a590a4100c8366190a4100c8cc9261d90a4100c8a61d50a4100bea61950a4100bf4bfa61d8ca41005f72614ca4100bea61d4ca4100bca6194ca4100ef3fb50ca4100ee8df7b690ca4100ee0eef6a50ca4100ef3aa59064100eeb6a59064100dd7fb69024100c93fb65024100ec7faa5024100ebff6a5024100eb7b6a5024100eaf72a5024100ca3fb59024100eabb659024100ea36a59024100e9b2a59024100ae261d5024100ac26195024100cf7b690824100bb3b650824100de76a508241 (cond (Nat.blt j 5) 0x404f9876ca4b0405e4a96c64b0404f6987c54b0405edcbad43b0404f2987d43b0404ef4f0876943b0404ee875943b0404e6865943b0404ea879653a0404e8879543a0405afa94ed2b0404fed94ea2b0405aba94dc2b04052ca64d92b0405a7a94d52b0404bc987d42b0404ba987c42b040339985c42b0404a663ba92a0404b4873962b0404ac864952b0404b0873952b0404a8863952b0404ab4ac876942b0404aa875942b0404a2865942b0404a6873942b04047e863942b040323853942b0404a0879652a040335839652a04047c879542a04047a879632a0402f9859632a0404b0d94e21b040474987c21b04053e964a21b040470873961b04046e875941b04046c873941b04046946a876921b040468873921b040460863921b0402e5853921b040462879631a040460879531a04043e879431a0402bd859621a0402f1839621a040438879521a040436879421a0402b5859421a0402e9839421a040430879321a0402af859321a040523621a40b040521521a40b0404ff321a40b0404fd2fb821940b0404fb721940b0404f9621940b0404f7521940b0404f5321940b0403fc879620a0403fa879420a0403f8879410a0404ed521740b0404eb321740b0404b34e9217650a0404e7217640a0404e5217630a0404e3217530a0404e1521640b0404bf321640b0404bd321540b0404bb 0x41acbacce50e49dc894f5613af6a7a87d42b06a5b50ac1cb7d43b06a5b50ec14af13d0b96328042dcc860122700bf19b4aa82dd90e01b7ca96a04cc0b882d07f063a653813000fc498cfcd5acca4aec9dc8f43a59e44fd39d1d53847a479c2dd88601536dcb7649072df65ac1076421804036595413b24ee16aed965490772a552410fed9880538449ca9cdd4df51bd4c43fb50e010a23be0feca68043fb2a201dca65290488772a192410ba653805195d6190e81d965329041d4c860101ac7b2ff6ac101abf2ffb6a8100fb7aff72a81017cbb7ea6281017c3b3ea6281017bb6faa6281017b32faa6281017ab2f6a62810169f21fb5ac101a82e3b71a81019fadfb71a810168325f69ac1015ff21f65ac1015f6a1f65ac1015eea1f25ac1015e61f2a5a81019876a7f92c10178b69bf92c1018f7aa7f52c1018ef2a7f52c1016f3a9bf52c1018eaa5bf52c1018d76a7f12c1017cfb6bd52c10168bb67d52c1018bfaa7d52c1018b76a7d52c1018ef2ebb52c1018a72a7b52c1016ab29bb52c1018a325bb52c10189ae5bb52c101892a5bb52c1017ff6a7952c10188365b952c1017faa5b952c1018a96e76bb71281018a0d9eebb71281018997d6a7b71281017cea7b55281015d29bb552810149a61f712c1017c2a5b712c1017af2a7552c10148261f552c1017aaa5b552c1017a2e5b292c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x772e552410b9652804f2ac0b952180450a50864218042950b8ab2a5750ac10bab8ca95a0471800e7dcb86490505caa02dc02195041dcb8549042e148601088dc1e0ef4f38042e4261eaa85d42b054c4067f6fced431090508cb0a30746bc0b9653804290014d5518c067b3741766e55264f00630665496b900654230425274f11795ab35bbced4fad91ff5c0372174341943da86329049450fc00b863180484370a81908cec41b0c5908281075310804036c6bd785b81d9082010773ad3f76ef1c5171653942b053a028ea1b50ec14310b8632804056968e8f6a1952412724fa186d0053f529009542104035508c1439a86d54b041d8c86014f51a500588e936a190a4117f1714f34bd3b31650095213047a95d81d15f81d8c4201da6520904c5508281431520b04cb13f806274314790a1339343f2dd60163113c0fcb73805a803f2dca016ab5a80fecb7804025d0cc14f66a50fed9680418cb844945a44cd0841b033bf7cbfcbec5b8ca96a0402bf0776680ebcb8ed6b052b02e190e010672fb0b8653805a2e43ec528010951b41d4cb59f951003fb69010feda88050ac3418c9b00ba8ce0a905c13e114c7e8046907132967a0929506264ff4e73cebcbdcacc44a317112d3bd146011a01c0ca0cf8bc0666b48acb72dd52414fd4e54a122f12b0b75218042dd4c60116d536421a04ee00463 (cond (Nat.blt j 8) 0x658e90ac10b94ef325223ed954090401b51254b35f1001984c819c4999f006e20fedb78043fb6d60106312f3f17621f500a7433056d13a8d1f66eb62256c56a7a3eda8749044e72ffb6281cbfda8a04ebcff4da45a48d56f55acaffb6594e41659421a0594e502c10f50624740f70b8621805db761b90ac100cb75405c0cb530805792d7618e812bb2350a70161223e44be19df03fc31c1f5abce9b2f6a5e8151594050480f89ccc798477a0a44bc56033e12c6785ee0cb7538049fc74233a7ed96329042fc9c81d81d4057b443f4efd2e5e911d51cd0a4994e33b965a43b053884a19d17a96a95b832dd460123122bb7da95a06df6596810cb732804fc0b909d870f5653a42b0654e90ac1b7da65a06df654e81134d95e42b050fc03ea4a22e0d96e43b048b4053006b0ed0b75328051fdac2df6a5a813e014a996b804a94f10f93b10a5281f01e9cfdc99aa86d453713bf00eda9504ca85b09b14b11b16a88982fbb6a55241155fca857bc7e42881983a11eca8f6a790ec15aa012953b43d4eb42841d9a986c41e1c88673b5ff63b0feca78046b9298288336e32a17c13e72c26853e52843846a1e25a60bc0bacb8d96b05a0655291b1002803fb69a014a14e90f13a907d0726a21ad0fcb71805cd88f01c9bc46a92f8bf0bc81c1abd566d00da96104ef4dbc5ed34003550cc156a1b00b4 0x55f10f10d031d90e01c7da96a0400650ea0efedb864907b6e152410cb86580432e14e0126d538420a05ac800b51a14637b426753d4253bf7e55f730494acc3321639421a0438d9b83d839c00b317f2908d1c47fdf8dd7a40b56333356a32ad3bd5bf57f45185ec95c4b0fdb738043f6dd6017aa73a2ad2652a90c75218071f61968100db8670403b619412431cc86011750f3c7d653a0484c6d538c046852632e0ad63601c982a45d519cded884c9d4c543f927f3b36273291621640cb7218047d1ee120634360675fa7a700db765076df90ac1edb6549052f46bc20702395af5ad065067002905c14b0df85a8710901e0a316f73252b37d0fedb6805f799a97c05a0e3f24603ac1ee7b2620322344f4c773eda65490428d88579cc8d4e5086816704bcb65d42b049e432d94e01121cbfed6a072ff69a810a2b86d42b046952cd6e5ce188681d65e42b047b7d653a04076c6211334e3001d85890d0da17b8bd1990e816e114247752280710650e601cc104578d8f520751614237742274fd16d0746b962f5b32b922d29eecb84395e8c0365094146477d4784762ae0cb731804228f9c4c44bdda00963a52b0658e886c100a52130438d8fc396a5948241a9654290439178401c84f41645aa224366132256e81ac02a595c16af5fd06b1373f976a1fd4af4ad26706206006416df658e81)) (cond (Nat.blt j 10) 0x43a53c92883f4f98db82061fc5c46ec5c805b52256e737712d1f94bb060b18d4b8551f666b0e85eb4fd4fb3793293251230a207ec7da95a041a048c8e31f654e81563125016c88899a0394b88247e2781e80b4016c488599cb85bc44a47d52dc18282bb445e5b8cdb5bec39179c57210bd094853fccfcf30d07e17f3254f901c8018d6e0187d005410004ebdc9cb96596886c1526016b47f598caf58b43804947c5ed93bcf7f8679153f4cc41878076410804039084814b533300ea427056c948807bc1211ed4af0608002550cc100d95440569c7dd8f4addb9cac4716f6b93636f10ba5bd3a93354f5171f658e810c73108041c85d0bbfb6548241012a5fe8ab42cd3a4029085c10a9003e479529dfe16847c5884ab58dd9cc2d15fceec3d19b53c4183d1c4532641b04ed2a59502412af003d87892916d1aa031d4ca010e6c7d965a0400f31bf4a17f22a55b1635615ac31d8ca01015e56f56d41bc03b6e1c13f2707a0456c566db8e43b0432e0ca0101eb15d47958ac1ac784f294c4ba43b46e5df14a54bd1ecb30e0777ec5f52a16a757f27f5ab5e913d33f1b62ebc53d42b0418432e18e0100c7536071f6a4e81b8da96a06a4f90ac1ea96549053f84847c82f31f69968101e8c1883906c11c802a10cc10cb843807b6e10a41db8e54b059e81edefccb064b001eb02fc6ad1b402990cc1 (cond (Nat.blt j 11) 0x11e72600b5321804dd0ca9d6e18e8167f0ec8758049e32fb6a2810ecb758048b402dd8d0122a2253f136d52db5c873a07b3f6a2810fecb580406276296695f516d2397fe4fb2c186c2ff34c1031505d2f54ac647743f2b90f80e4061f4d8c76eb6af6796711bd0f720fb4dad122625ebca086d1350c85572d675585cd6944cc4d0062662816c2383003fb6d813954bb5292b7061ec3d4183c16d6eb3ed73b36500fedb4051d19d803fae94100eda930403faa541fe9654904cf1b90f987ff6dfa5ac17a70fed87805aa82ec3bdfd403ae91c100feb45057a9881ca879430e31680b657a6a00ea33e0b80b7017f45848b57a57fd8ac1c46101c8b4b14ff46b2ad0ec0b826b061c59b43ac18321636e16a73e373133b0c6a1ca479036194e010e11660b457867e0e833c0b60b5017ec4fc8ad8a41bc03f6e941213f11a1a813b0183d2f00b51ae632940b052b4cedaecef50bd98499c3a003fb6c0106d5e4638075320804314c86012eec5d863a05be5985d650868113e5700fe0ff0018241372234e5060d81e96fd7d48bd8fcbac466307c7e26bb6a307b0c75308055b12d0a536420a04006085fbdc1342204e2060cd6f08b18f0ba19c83bc1dd7c8b006543104490506000c75340431d50e010c75318042952c0cb02f54814d0698da94004bc7ed2f4182e2e15c5fc0194c9c15b62266362e26e8 0x152147922d2a37b5276fed420905880cb0cc0be942bc2b807900186307920eed82bd5752627377f3060f9d8dbc5ba57ccab659750ec127d063e19895c0ab4de0186d7a46ee0fc8758042b372a1d241a87ed4b0403f2a1015fa2f027706f2392b6cbfea8a04bb402b656e3746ec370062fc1a1fb1fc98894c14b125b0064902e50c20122d34a981a0dc5b6e7301a80321d481093d88888b94d08f88ec006f7ef00dcb950528003b261012b156936b062e929419c1a01ac3fb1d60106bcb5d43b06d71d8e81fed430904bef1dbb52c1b5c963a049a4426a013a8ae87e14a800652a95613635f5063dc88568d3fc44ad7e54b56c9e5af76a58ca415280b96318048f09ac7c93b539c7cca10d8cb6b9701893a418400622a653e3646bc36061f8818215cac06d1ae911fe4018ba4fc4f8dcb9429055fd6d72fb66281653921b0480c7af7218ca413e640a709948980539062a88ad26b56eb2ab33f6b71eb0c9918225547a87ef72190a4168e0018a8060d08f48cd494cec7a9ac540b5310804aab72d4ca415d800cd89b4f33875b943a05ab5048a9f23b65a8123d502dd8c60150ef6d7218e81009dd4bccd4221aac79870122761db80691ab14b8cc11a885fc5f85f60b76328047988e079721b50ec1283b2196011f7354df6a7d0ec13fe72600d36f27100da96305bd85f80372e141279527329463)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x1061943841f8cbd4ed79c2a818c1e991c3901cc3fb21e010ec871804fa558df5fb06c4a12fe6eb26267743506252d4ed0ec853805b26ac85d42b0617290a8166c1400e506585784f8c19324f7060fd5a4b9c9dcbb59cd206c66b4538dffe1f250a8187ca42a04853d64199b949ffb2bf52c107f0fec988043fb2160137285c963a061f259681085321805dcdf0018a6061c0a95de81836734330dc9653904bbc190da4cdda94bc0eef72dd4e4173072c0652e9ebfca8a07b27f52c10feb75806dfb25a8100196d5e75e1329014e0193411d7ee72c4b25e600187d0b3062064bcbdd6bc9f1dc42a445372f9c87ed4b0499178194b0c87d42b05fac00b07c1bd3e0bd084e85ac060c1480182a614a865e26b22294b44d03b03f42e52a73fc25d9057f07b873c0eda8780528d19ca0c9dd3ccbb6e329968132e230634232002b4bbc1b8d8cea569400ac2f0516f8182c4fcda96539048912bda2cfbc01d484817e42a10628c1a4036a59c131694ea4afb6994ca4106089489aa93f019244f04e01c8e8ac03089c0ba8288cf8a8cf00294b94a88c9d8b400a6cb7d65b06df299681653d42b04ccca014b14a0aa018c2809a802e5060853c44063f418767376f7485753942b054dd90a816ef521016c19a12909f09f4007d2e15af4f17f74f77fd412bd157937b4ed239074682e58c201006430004d (cond (Nat.blt j 14) 0x12f147652c3700edb638041879a65d42b052888a8cac8aee3b69a81cbeda6a05dc0d004e58d50dc01d94c016e87b02eb0608818f44387ac06e7a2062a9eb8192d47a067d55c3b2594e413a972f66352333c0ba62180433653e462eca9d43b04182d5252f112c1c072c570064f418220669de98192956e07d00eca8405ae44b259750ac120e82dfb29a81ebfdc8a041e8012f72700fecb404cf41e0ef2dfb69a810b4a63d42b0729b50ac1b5ca63a0406254297f7065f1dfc18fc3f363b6b552d2ab43f0690c45a37215b1a87c42b0549818620188d094b8d1f5bc4c9406386ba52c0e30ddd96a14902a0183e0fda97d42b042fdab4edc0124620424060c1ad019e10a5759321a043e82f503b5a93d42b042a407235fd3ff5e5633077062dd772d76b06285106100ecb910446b06a83b23b4b7c965a0432594a010a15222ba2f50bb4620b87b40f507f0a076e5a0003f5bfd7e4fed784e729767066bcbd8c94ae55fc2e9ffc53fd3322f53edf2a56813acda95329042892a44cc1865719530a0400f932157b769006421204183a060904b5d6588681759631a058d0a942f5d64c42810afb5ca93a06a4f486c1c96ed2b058e805b500da965055917b066fc061c14d0306688ba4be023f07660e95760ee00c90b9c1a01b0067e67c674065c8db8d32c3e0b7ca43a043b21ce0106f2ec43400186b 0x17ef7614fb06185ec53cc1a377630629419b062b6bd00dca95057b11f1cf0196c061e8183e060a15f07837258ca41769068c5dcced001d88481070063a0ee4187a57c063a93d0e13907c1a000cb86706d9710ac10ccfc388f85ee12b01d2dd710ec17fd1a40f60f50f307c4270fb73101ce93c0ef0de43ad94e01a65c42b06e3b29a8100eca6405ef03b194e01ebfdc6a07aff29a81c65d42b04ff9ca000689dfdc3b2a1e014a000ca865046c4ebccc8ec4017e063c96d9e01977d097d5a77911301cb1398182c603b8036a194106885fc51ec1863064dc1865060a5fcdcfcec0cb8eb460fea87805700edca004300eca930403f167d3ff6fd72d713a418b33a25650618c01767264e0060981a3300ea8650466fd065e2997b52c11c18b8061aa58f54ac1005420105cb3fb548241437005c1c812e81820963d42b054a8ed96a0418aa6723f453a53c724669b654a814bffed954904016b060cd0b5bdd1fdd95bec19f17e146b061cdbfc1a2816067d00ca963050990816c95c09803c4dff725952414b54b77fd56da8ed95a053fa54f50ac1a95c42b05fe001018bb062e5cf403fb29017645ec3b67604266f07658f10ac1061f5fc55859d4076a1626f4060d9bc819ff5bc0ed66e00dca93050b418fd7ef7b90639cdc15e5bedc94284fbc03b6e941639542a0470e636a374ca9d42b04182a)) (cond (Nat.blt j 16) 0x196ba43a0436e59601007fdfbdfc418bf068f0025500c1626063f14813f01ab66241ee5ee063d8a7e87ec063a018764724215ea1a7060c8182a1344f8060f0acc52a3c8da96a0418370c86328058c21ae90e81007e9f80036a4cc100da935047adb7b642e86ba32a044b8321886011e101efc27210e15e5063b400777f47e44f27e07ec15c9aa5b10ec15f900763220559818ee062eaa1f10ec10018347e2062c01aa2066b03063b90897e3299502410019aa060c9df81a744ec108b42e994a013a9a65c43b05ee000618ddecdf818b506e7eb779069bd4b41a7177d062fd00ba20037258c17665e59710ec106594fb8037108c17727b4b7ed96a0529d1a4ff139cf060f41839131a87dc4b07aff6a28101dd01a6a4e6060f8183c377778069b0f061c9ef1fc818660677e4067b4182a436062b0183a13673a4e4063e8fe4dbdea9e903b68ca011527f93fdfdc940907727d0ec15b1a7c932a0401bf7a56e3ed9f43b056b8036a4c41062d40060d1db0dbc18a67c19e5067cdda81a604fe06989db818b0762066f4676800dc6450403725141061d92891e818207a67363ef3bf4ba75ba43a0508c182b123ebfd98a04073f066e9cf5d9c1a3d4b9060c4182f36a76b068fc01950d8106191eb9ed803710881965c42b0403f711414253ed060a4495fa52ccfa0cf9df6e3b65a8113b014557ac1929 (cond (Nat.blt j 17) 0x17a9009c0a06c95dc8187007c061c8186056e061881930060e81b2206ccc18fe7a21f36760065403041f979578d9dc196b065a41ae006af819a9064dc1935065b4a00b852006a1f50ec1067b499d1064c43b2d4a0153e0ecb72805ca54c681feca40906a5750ec116016d3b2001a31060c41aff259b598419610690c1867a97d43b05190192a5ba630066800068bc994182f1d8fc1961561060dc192506a881a19b4196306bf59ac18357676a74dab48196ed6e4197f0ed872804456487da65a0599594e902c1001a34064bcf8d8e40260068a81832064801a7d063668064f88176061b0182a0097403058e4193b53b35a9c03b661010609107606241da80182c06037b06bd81b21531640b041a419e1060dc182d53bc96d43b0520c96218044f58ed7f50cc197587da62a054e94008e5ffcb73b5ff1e5b68ca8106bec1af063e67a1c8698801826065d8193e558a9791606bcf65bd0ec1061c4186f961a40b0403f6e5416690db9618054008cc1af673506bad8e59d43698ca01631a40b057dd300feda505a89fdbb6bd0ec10608418ef069b12637064b5ff4db17fd7ddb066cc18297ff52d0d96318043b659601064a96f43b0658e902c106e46762b00dc93304196487c932a061f68ca81060f03b61d601c8da32a054983b20860136f4631273ed4670cb821806e368ca81060f58dfb6fea6c1 0x403b50941667067ed5cc01cc4081220068a8f87a421a0539cd3000692b51eb063801a622784f37ba5be0053214042141b7c3261e524a1fd2c0069d81b211419ee502e4c4201066f4c5d9028173c001a730642b906bf802e5cd812d9060b18f06dcad5ed16d91d11495a95a07e06bc0298c941060bc01d88401067c054be93a421a06ddb292c1feca4290400618018381f01f101c2b100dca900479818fa1bd062c818b47ac5ae46c26d26a7747e206bf41a734b22ac27c00b963405cb5cadcc42e4c8601b5ca73a0419af1ac386b418215a16310b761080401904001dc96109048066f0025cc4411b7a93d41b05fc3fb504241ca4ed2b054e1ce9086810fec97804182a1e300e4a36215eb1df850c8035df96810f8196c064c00258c841186b92913d402a4c94127c26c27d7f40096313058976a4c42410b731080401c18f477857a438083b1ce8eb0027b063cdddd5f418f506ba018730ae4ed7233ab4a3965c21b0569b2a190a4100dc21305199f82e3aa5a8157f009d8187e0619818600a2401b2b77a778137061d818b077e1d1d0183a063b93a86062d12b06b43065d15e07fccac986e1b50ec107a009d1a88e06ca5dd818747ba06198193406ac54ca506c167b064976a550241009c4b06c99dcc1871060ec246f07d061855bc1835261474061f41863064c469d0f0196f460679))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x1065fd4a92e94edf95ef4a176561064f40065d0c98fb53c92b0418772dfe402dd4c812ec064c1fe8197e00653230402e614412402e54c8166d6abdc95329041b7a7b64b07b406481ff0898183e06db6d7250e8122416afdc942905ef018f6538a87c95b041933068949bc2066ac197553116c4eb4a84bb01f80ae52adaa0006c88bec42e30649c193b06bb81a27065c4196d00b8532041ba77ec66606dd0036508c1062a5eb418f9078060ddef52ade8418f1773063ec7e47f57b48e419c02f80a352d2ef2c18f806bcc1a6c7fa7f27ac73a17b06d8c1b7200dca63041a7b5f55f7639063c52cc1aea0688c196b56322d0658419231eeb5c973a041818ca902c16b74fa4f83f92af1725b50ac1dc9620904187b517620a05ab0a007eda8c1961265ce90ac1517320a0400792e55237ea5ee067e8196406588196006dec8901938063e81b56e018207b209da018e67766ec4f6068a0187a1e70019710782e45227e95ed0658488c19375eb4a90658c193f067e41b7a063e41b0aa8a9c7f9d85ec5fb5ffc1a2f06b801ae2063bc7e9d40920025cc4c10073210041a251145d902814f20b8510804785aa498c7a0b898001ccba1da9db819381241e61f31f42321e7477b76ed4b049b80065a81c4b980261cc410639c1a697a91fb063c4024c85010671f21e3065009732704182b1e3060dc025c84c1 (cond (Nat.blt j 20) 0x16b6415a41974101c50a13b0aa0197e2ef2770d3b8f0019bf07a06485af419712a22ea0620628ddd4183576f2f306aa41a276b55683c19730c1c109d3aca9c197d2ee27600eca63053b0d001975065c41e0a80ba018018a1773141a7306695c94dcdf8434eb063dcc5ffcbea65a04b8419ac013ab2faa5681066a8036b0f6063ec1d09f0b91c061f5dbd4c9902c133f7b2b8ed95a06e3a996811488899019fa069a819ee4e4739521a05bf41a7906ac41a6d6af719320a049f15989941972b7ca93a040063b018ea5fa5e206580006c063cdabc19f7281b68063bc196333800dc967077194ca414818737657d8dc7e1eec795eb419397ab57ba87c65b06a1710ac1065d41a674e1b8ec65a06e3b256816f3ec6fd4b0725750ac10638400630668019340c1abe7e6066c86f4186e06080193a738562624069d018e666e0018880c197f064cf2594ca4106af1f9019b01bb7fe064e158188818e400cdc180bfc1aa7065c520c19377eb779479b8da65a04033578bf41977cb6532904f00b865606d4f10ac106cdc18be16b40182260182600b753004cb4193d065c40194c941060b1229fd0019508415285374aa0854218041d5086014bd7af068bc3061acad1b96e17b52c1068c0032b5092e87ef40d8d2e81a75068cc1a2f2320096312072a1d5241b86ed4b048b81a380648018204a51f400c9d0 0x17403219581068b4e817a4006888ed019bc0bd1c19fe2ea068a018a800987510418a9468067c41b650b14696ff070b41c2b061a41867274066cc19ed062bc186d063c41927db86329041bff5e873c2e9562681a2a5e637d0c86438043218c601db86429054f8006f9ceb82dc1fc806c8818b006189fc0029900c100a6423041c264ee0b67b06ee6f8cbda65a0419eb066dcbf8ca14b555a26ef06984cb4cb14dd88681067e9db0182a85da62a057943b614e0100e9c1bcc00cb654042bc29018760669818a206fcca068d019fe0096531054e16e4aac1bfd060ec18e3cbed96a0418f806788d98ae8dac3ad4c601066bc600eb8540425a55a436e061b14c403a10aa061dc19f9534060dd6d47c02e194601061f01bed56e068b819fa07e060f84941978067db2a18ca41127061cd4b002b4066a81941b6f06c4fb06ddc1e01ba7004a0df4197d06500b6533042941b418ae06181306e2d6901c15d53dc1bdff8d8c1a7e067b0406dbc1a818700075312041aad0818b97336e306b941aa306a841a7f57b0732b1070065cc19a77f558c89727a001b6d0a307807f07006a8000679c2881dccd8183d061d41be61e4da96549041dc2e14c6010b9531805b889f018b406a801ed4940259448106afca81459082810075102040067801ec19722a32eb06306291dd819226be09fd01a3606788bcc1a28)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x59b48b52ac32194e014ad865ba4b041a61060ec042665f1b1062e81ca076a061a036994e016e30649dca56b01c6806cdc1aaf0b83218041ba4774652a40b0402994941317520a05f8c2e0c42017b47bcb96c42b0419ab00ff81c37062c81cda881c3f06bd189819b400f481c361a83fd063fc18b1965a42b041b387e000a532506596902c17f606cd13f81caf7e2071d0183206db802995041fa9654907fb69524163300dca53061f694a810ed873805cf17d2df294e81067fd8dc7c2e3694a81068b018261f1965ba4b0436e58e0100617a5ab00606a900181aa700506ba80101aff003070c40081c32003c4200f9c1c200b8681a312fd06de419fb503063a4187b060a5b5297ebc8da65a042c440688067fa001aa7067b419eb498068bcbec1aab0098721041a2206ba81b7606ecc1a300ed0b50e22a50679019fe215dddf01a3c065c88d018f6060e14981e9fa17e819fa77a2fb3e8060d850c8521806e1750ac185ba42a04196966d0323a99681c8ea95a041ed4e8006794ef419bd062e41c2a27e067dc39818b3401a272f3472067ec1b6f061cc18775f32f40818a13c1a35357c4ea0006af019e43bc3c1a262f206db819fa066f018765f22f3063e81872065b039419f0062c91c49f419f600db86304037219c107a1f6e14ca4106afc0261c4410a90aa5b15330ac0853108043214c601 0x1001bc2bc2c02c91e41abf06bc4b201bb5070d5aac1b2706af41a71a65c92b05ba819ea06e801830064b819b663a638060801b28ca8652905998884b99dfe58f486c1066f800ae070c5a9c1aed654942b0729950a41064c41ab70019f400542120401950941002a019c2841cac070ada841afd06ce52358e81c782bf072981ab3069f41a6720cb4ba298f10ac106ad1b801baa0eda638041b352f80678cbd01ba30da9c1aa31f7065cffaa55241060e81b3800aabf7255241060e29f254a8101d78284036e1941067cc19f12ada65dc4b06d97712c16e76ad2bd069efaff69a81001e81f01d45067cdeb41af3072818c97e72a1952417a8068e81b7e2b225ad91801a760ec86380772195241001c41cc1d81e170819ef2e366262a6275f5439001c1307743e067b9ea01c7b06ad81aec06fc01a7c4e02971c1b7a159d0dd4c081b2a060b019be0658999d0a404d0f41bc036a54c1a95ed4b04bc019e34262ed0100658bf6a552410609c1b25010071069d81bea067981bf466a0cdbd9b8186efda65490462fe526001a0b381bc19e67a04b8db8654904e069c41a730678c1bf1667c8eda6a0723aa5a812f8066ec19b96bf2e06ad65ba42a072ffa9a8152000206bb800c1bf95f8002071ec00c19290030699800c1a2b002068c8bac06dd062429062f418612ac0728ddccc10d62c67d068d41a3d) (cond (Nat.blt j 24) 0x14b3341cf41c1b7306df4a7e3101ae90c8f58673d543109059d5dd8d8800a54b10a40a70e80e506dec8074a41a25065ac19672c1b71101b63073c8567f065e5fb46674671060e41b6153366f23947206aa4196f6b472567906b952bd1d81c400a406ad828c29839c1b7a1c1d2806890196a281b700c1b62073c444b4065a022ec23a67e7ec66e141b60673060e19c000a306ad42882943981b79192cc19670749c1a23241b6f0095431041b60073bc1d90c60106ec450d9ecb7e9060d76a54824166c66f002842801f81b7500964210419640fc0c3e81e0007f7b50659c86e306a8c19f30608c06fc6733bf06b99af8007d07c0e00718dae591c1bab06af4183f065844065d769950a414b30635652fedb6542904006aa81e82e82dc2ec1e42f56101ba8060f01cfc067e01aba4a8064f019e2064f85e19981934664069f8182c0eb8638041bc1f01c426f766e3ba06b85ae40072ac19601a56bc002cc2d1306cbc23481752f3064c41a7b002d12802e5206be01b2e6a306ab06064d83d96542904196d2ee66e011f82c81d02c42d02d42dc1b2c41a841aaa101cf6067c819bc064e019346f206ac81af6341bba172064b19818f8182606cb8352066d43f635dc8652905995d47b011f0193206ca8898bade9070679000ad073ddf9418335345f606e858a57e800b0301cb7182064e1a9559c1b2c 0x40143750739510a040101843fea57486c10032018c6d000d4981a6e0040fb0698c01d84ae5bb4ac10074cc739421a04015645ce59468100314f739621a040081ba20040f1065f40117006421004009472000312a3c2203b41aa7069fc183b67346e1b1070bc1b7d3f30035018fa00325ea400ca0619000c1c7100527d0ef00606de40141c22004070d400c1d310031266740021257f00022c3845d00189074ac1be06f206a900081b7b0031210096530040183e02f128c0142ec19a90040ba0679000c2e419f50020b87b2002c82dd3842d03cc3d5b074881bb73dba41a71069ec1a77069f4182b7af76b76706dc446af563a86c54b059ed2841ab83306e37346a806bd12fb21b552c107f002d02bc2cc2c43c1806ed01cff31b981a7a7b606ae01a74768069e0812e0c9a02b01af45c1ce732edc9f54b05bdc006b892f01c78142e98c601541bb1073f096e3069c5d8418e7069d41b6976377f4bffed5109041af0963d51b04ca000ae0ad0ab0b00ea4b8481bae073e466e0069cae1b552c112706f9401508441069c81b36068d01a6c7600638298f14ac106be4c94e0a30a2779a63d52b04d9000a60a90ea)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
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
