import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,false)],[(1110,false)],[(1930,true)],[(2219,true)],[(2782,true)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x400fd0ba83280401250765328040084a000780f80ba87180400f60ba85180400710ba75180400fc0b765180400f00ba841804006b0ba74180400ec0ba83180400f407653180400e80ba82180400630ba72180400ee07652180400620e20ba87080400ea07652080400e8076510804000000ef0403b6e941003e00372e94100700eca950401803aea4c100400dba93040000008f043bc032ea4c1002b803aea001002b0036ea00100700cba700401c03ae1d0100500cb8700401029002ea1d0100000033c10a100ba87204007f00ba86404007d00ba8620401c0366194100600d87610401002e1d84100000003c10a4009876504007200ba85604007000ba854040241f80261d5c1001d802dd9501001d002dd94010021c008c001c01ac025d94010019002ea1101001c80261d1c100700d96450401c0365514100500975470400677c0259514100195d00965430400630086541040061007654104006200987350405402594d4101300965330405801d94d8101400765340404801d94c8101300654370404401950d4100000037c100ba8220403c0261c9410000002bc100965250401001d949810000000bc1007652204000000bf040195094100000007c1009871504030024840c100a004210504020010840c100600421010401000c841410000001fc10032103040000005f04000013c1 (cond (Nat.blt j 2) 0x1009bb69084241009b3e5084241009ab65084241009a079261084241009987c259084241009908d1950842410098bf8c8424100983f4c84241008fbb4c84241008f370c84241008ebe4c84241008e364c84241008db24c84241008d02fe60c84241008ca58c84241008c254c84241008b994c84241008b3d0c84241008ab50c84241008a250c84241008a43fb72e010089c3b72de01004ac3fb69e010088c3b729e01008843b721e01004f83fae1e01004f03f2e1e01004e83b2e1e01004e43faa1e0100212c004d83f03b6a1e01004d03b2a1e01004c8372a1e01004c06c03eea1e010020fa004b46b43aea1e010030f00020f8004a46a436ea1e010079c3b72da01003ac3fb69a010078c3b729a01007843b721a01006fc3b72d6010038c3fb69601006ec3b729601006e43b721601006dc3b71d601003d45d42ea1d601006cc3b719601005c42ea19601005e43b1d9601005dc3add9601005d432dd9601005cc3982e9d96010069c3b72d201006943b71d2010038c58c2ea1d201005842ea19201004fc2ea15201002e82e9d5201005ec3b728e01002128002e04e02ea1ce01004d82ea18e01004d02ea14e01002bc2e9d4e01004e82dd94e01004b82ea10e01002a42e9d0e0100212c002a44a42ea1ca010049c2ea18a01004942ea14a01002802e9d4a01004ac2dd94a01003fc2ea10a01 0x100da4d8765950e4100d9cb9a61950e4100aa4ddf72ea4a4100687f6a18a4100a94dcf2ea50a4100be7f6590a41005ef6a190a4100aeccfa61d90a41005df6a150a41006d8cea61d50a4100cd769950a4100ccccafe5950a4100cc4ca765950a4100cbcaba61950a41005af6a18ca41006a8cba61d4ca4100c87e594ca4100bff6594ca4100a926194ca41005876a10ca41006c8c9261d0ca4100ae7e590ca4100adf6590ca41009ea6190ca4100be4bc65950ca41005d8bea61d5064100bd49d261950641004c36e14c641004bf6a14c641005b8bca61d4c64100b97e594c641009aa6194c64100ba4b865950c641008acbe772ea4241007dcba3f661c2410089cbd72ea5024100b876995024100afcadf6595024100af48f261950241004e8afa61d4c241009cf6590c24100adcabe5950c241009bf6590824100accaae59508241005b4ad261cc824100a9e594c82410099e590c824100aaca8e59504241008be614c4241009fe594c4241008c6610c4241008f6590c424100ac7fb48424100abffa48424100ab7f648424100aafb648424100aa7724842410021a500a985849e661c8424100a93b588424100a8b6988424100a83e5884241009fb65884241009f07ae61884241009e87c261484241009e098259484241009da19484241009d3f5084241009cbb5084241009c371084241)) (cond (Nat.blt j 4) 0x59524cac100d811e21e50ca8100bc9d6190a8100cb5ce190a8100cadce150a8100bb1d618ca8100bf1d218ca8100a9ea17646c100b991aa1d6486c100f92196486c100bd119a1d2486c1011850e5952486c100bed18a1ce486c100ef218e486c100f8614e486c1010c594e486c100f8e10e486c100fbd90e486c100cbd0da1e50c68100cb50d21e50868100cad0ca1e4c868100ab1d610c68100aa9d618868100ae9d218868100b8dce18868100ad9d214868100afdce14868100a81d610868100aedce10868100ab9d20c868100fed518c8681010a5486a42c10109cb86086502c101095886502c10108d486502c101084c86502c100ffcae60864c2c100ff58864c2c100fed0864c2c100dbe146482c100efd946482c100dfd906482c1009fa0c6482c100bccf921e50828100bc4f8a1e4c428100fb48615028100fac8610c28100fa48590c28100f9cc85502c100f948550c28100bdcf97fb2ea64100bd4f8ff72ea64100bcc7dbfaea524100bc4eff72ea524100d9ffb65524100d97f725524100e9ffb19524100e97f719524100e8f7299524100e84de7fa59524100dfcddff659524100df4dd7b659524100decdcf7259524100de46df6a19524100ddcbdbe619524100dd4bd36619524100adce9772ea4e4100ad4e8f2ea50e41006b76a190e41007b0dc261d50e4100dacd8fe5950e41 (cond (Nat.blt j 5) 0x1da8f94b0404ef3f2ba9ed4b0405a9c65ed4b0405a7a65ed4b0404beb6eda4a0405b5cbad94b0403bfa86d94b04042aa76d94b0403bba85d94b0403fa875d94b040579c65d94b040577b65d94b040575a65d94b040573865d94b0403fca76c94b0403ee875c94b04056db65c94b04056ba65c94b040569865c94b04053a76ba84a04053875ba84a0403a1da8f93b040539965f43b0404a33a6ba9ed3b04037ab86d93b040379a86d93b0403e4a76d93b040374b85d93b040373a85d93b040370b84d93b04036fa84d93b04052f654d93b04036ba86d43b040523965d43b040367a8d963a040365a8d953a040363a8d943a040361a8d643a0403b2874c93b0404ff654c93b0404f074ba83a0404ee54ba83a0404794fc876943b0403764fa875943b040474865943b040372758643a04032eb86d92b04032da86d92b040378a76d92b040329a85d92b040368875d92b040325a84d92b040376874d92b040321a83d92b0402ffa86d42b0402fda86d32b0404b5965d32b040265a7d962a0402f7a8d952a0402f4b8d942a0402f3a8d942a0402f1a8d642a0402efa8d932a0402eda8d632a040338a76c92b04033c874c92b0404a9654c92b0403264aa875942b040424865942b04033f4a6873942b040420863942b040425853942b040475653942b0402fa47e875932b0403f8865932b04047746f 0x42e9946010753218043f0187b650c2411f72bb57f011e41e4bc81c52941802d92f55e159c2e994e0144eb4ce43e4bd4add4ac82311ed38d3c02260772f04776c50cb7518042dd4c601cb7d96b048c54b405c01d4c9813b71ed618bc1d8c86010075324046fd51ff5654700702e906847c5d1d372dd4a410fcb74804c32d06175b864a07b6508241113fd390894cf41d8c420156a315420a0402e63223320b86538054d9086810b86318041d4c4201316420a0405f83c1d9086013294ba2fb32b0b8643805d2e18e812210743208041d50c60133b006b0025084c11b70093213047a94c07c10edb2b44d19f2e365ac143e5fb139a75d93b07b64c8241282dd506010754108041d508601007543405d6e18e812fa0065431052a8ae4bec2e190601416320a0403d0ccae29d7652c1054321807b650ca4101488b42f4ed4a33b51bc0b7621804e944cc0537630cbfedaa040463ebfdcaa04053decafd9b04053c43febafd9b04053a43abafed9a040538626cbaed9b040089e00624535438baedc9a040528cbeda7a040434ebaf96b040429da8f96b04042dbafec6a0405f9cbae96b0405f842cbaedc6a0405f6b8edc6a0404facbeda6a0404f8c7eda6a0404f6b7eda6a040422baed96a0405ebcbad96b040537c87d96b0405e8b8edc5a0403fabaed95a0405e3cbad95b0405e1cbad65b0403eb))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x484bf1a1aa50e810c1901c40259084132664dc004e80e83611250e04f40af6cd95148e4760ba521804189188281a8044bb0b8632804685b26100a7522049913a42e04e82c554a5013dd390390cf44842f13c02ad736134e7d0fc7ac194036a18c14e721b5a956f0632321f036c070743fb61e010b6139cb7d94b0403b619413b50b76428051855f11fe9d358ac10b742180400bc5d0dd045380cd47dd2f02d13a028cf3390b86528040259484100d95250519c3d802e1948100ba656041c148e9d764ac107e0b7521805bcb7d95b0694f64ac13fa22c06674ba53a04c0740a51273af0b86428042e950e01470a54d92b041ec00ae250a52b8c9c3ac2992e92c93c95854d9498291985b14e6251840093212040364c94107416949c37d22154612d012ac28d2dd4cd8fb72e152416210aa3230a05ca00ba75005484ce0f8844244ad2e85771aa4a70754328041ec03650941387e0ba16b000a64aa23557b1069424fe335073079078341b0b9c88d6ac00a54a923457a0c1b403b64d4107c4a42fd1bf0ce67307b4444b006b0721a3148e4bb4c9c6ec61cdb51b01b41a41d98e41bc18c1d4cf41d0007b4a30a32fc4a71be009621304c6710793c3f2dd601508c15d92b41a02e1886012e932363d2044f886a932a061aa50a8106406310e3e5701c524d6018e8547d07d2f60ba4e132c22e36e17e (cond (Nat.blt j 8) 0x55b4c863a04017257e0a321693abf65a811361750f9144f401d50481b7ea65a044fc3add06014394801740b53218043d05b15e01f51ad1a8ed96a045bcc88da13a90d80324c94154b863a0402e18d0123fa75c93b043b2d52010feb548042e0c860156cb5c863a06d7aa0e81dca83290723b65a815770fec878044f40192e44acbd4016412243c074321804218c8601338128004310207f6504241dc9310906dd324ec1a86c93b05756d13400010c84415240093215040250c48100d94350403bf1fd0ab52e012c44d84cd4fedfb65a817c3dc3adc8601539531b7c942a0403fb2d01fdc940904912663eca8d96b0558005f836946143f1650b301f12d3a03849cf5331764003b299411403fb2901134482c05d8012a534665528154b03b50f4df44904894c14ecddca854907fb25024133d158940127125531322624159894943fb2de015280e93791200fe52c537272a350ac1a8c942a0484b20151236fb32df250e81b7c653a049374963d42b043ebfb5082414ad525168166b8ec96a04cec9fd4b04c126cafec6a0428403fb29811660fea6380400f90fab7c963a040258c9412f4b8ed96a044b53f01ec2e98860133865a942a058ea50a815f4b7ca63a04bc4d869b254a810e733a00da4295a949941c93813a071b5013bd3ac3ac38ccd0d913dc8982c8199199e3681f20a406c6a4 0x106d1a90a106e06f1af0610a60a70bd5f31ba003cc7890e86ed79de2480ec12356b1bf6694a61069c4a42dd50e013710075426052e14e0c981801957842c57c06dc1981ec19c1e800f05ed4a34c61b85e46c50e90c6991ec7d50dc48c4901b97a81a1417306a1a806216017b52107d4b70b85438044a83015e15d04a08b400ed1bc1b561cd03082a1f5e10e61b91a3175474534558942b57b161b30b601cfd1ed5c868800eb1b91b35bf586dcfa8de8ca0237c20928ad0ac84ec594cb8cb0ca99a99a03a83902cd3a070b00e70e20b90e80ad01d8c025908c10d8ad3b1188fc84b1a840250c9412b30039d7906bd6ed2766282a1da82816943803b04849e90e16b41d90ca0100c88dd8010c84810b73218040250c9c12ab2a90af13213c32332166163f0a70e1003856f86c05d5ca05d9a1a95b5306b5d8049559c5dc5a8015084014ed47146f3296221e50ed9638042e01e81cc036a19414610f100b86540459c5dd84680f10b854180402590c410ba5418051844365521a54c92b057c41e56e2df2a168117e0a1002dc6985fd6ac03fb64c10af1a262c163111f40258c44106213a468170dc932090419819c1f56cc5e801a216047a0b4321805f416b06dc4945f80250c5c17091795a50aa200194c8c146313b0feb748042dd0820120588390cb53d4b8e9d724ac157d06d5ac1735c3fb2d201)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x45a50ed9f43b050e58b1ccc2a50ca01372fed94390406621650644a66216fb2fc6230a87e4491ebfb650a412fd2ff2af62462c1a707f4b9287e818223ad5bcfed9329057f57e47ccba0bd0c916a1b6a36b72ee338343214ca01008521205cb0dcbb5be4ec12f23b596816332325036b722300ca63105c018e80372a1c16499570e6634469004ed2c159179578d0c1bbffb64c241a64d93b04ba8ba080085431050f48ac2e14ca0172262b364b8ed65a07fb590e41018c488c1dd34757b322023962c202dd50a011e95bd5b94280660ba642805327d12b1e35fa6265fe06db7ca65a0729b652c1a64c93b047cff724c241018a9aa15dc1c03b97bd7a5b8cb917ac8c82e98ca011f86243754b700543260579578d784bb0ac19ac021d8c41548632a044b82dd8ca011211b90e35fc0eb8548057cc38ee3299681b7c632a0729b64ec1dc6f93b0479c012206d1ea5f66170640fb1178049c266454a9c6e16e8dac01210c1b175854ec47a0611640ed9438057a000ff1ee06a55473700ed984043b6586012221e9259bd8fdde94813a12b91d82dd50201706c86cdd8c037250c123e5a316b2726a96af0ed8428052d58b15c0037211c116c6e8579a65c42b058a32a3652c15f6b7ca86a046f02fc00f55f21e43a61bd5e90602ca0ee1e1774601cd7bc1b481ab17e4a04781af0c28cee80190c8411a8 0x14ec4ea2ee4a21a16a56ad6377a44ee1a72b63e011299ea001b84690f73a12283f97373fb37f23206d1b73f50f64674f91b485a942a0457a23e20636330daac6c0ad13b01a4ef9291e986cb19750ac12291a42bd6a20065032e086012b12652062786b317401ac06cca891901a03c8df06c91883d803fb65c14f14f307247b62a16c0640b82fd0ee0ba652804aa801b006184ee451706af08984addaa088c9f06ad394189dfcedd1f406b700edcb0059e85b05f06ad39c5c404bc4e867917b017d5aa09ed0eced4037251c162b060f0fa0029cc9017a46ba6ab67a26e00dcb82045d29f194e814bf1674e3b8c952a04a891d07e9dd82c006a306085ffc9d43a429539c1825061d1989cf0cf5990188025508c10bd4340731b1589c4aa83b658a011653d9f01e5b41880e8d363c391b51bc7bc5f48d72e3e5ac16770eb8218059b803fb2d814b2b8c932a06e3250a81190b0fa996a50e81fd43109059841b7727d0ec1ca6d43b048fc0269fec943907f7250e4177423c67713801fc19d10983b650a0100fd945057c4dd02e11d0183f0ad4b627a064da64109055c44b85e48b86fc5d53951eff650c241018b9ca0ca58c03b64ca012f646017612b005c18b1c9860c2a4caffb65024143e43837e73a01bdc026108417212fc0094320046bcded5d5cdd1c4016b10362f4ba3b6012fcba46b58b80) (cond (Nat.blt j 12) 0x13b31bc0760eb32b37506c25a98186a2362b4085310804b918d96883d8010c40012093b90b8410804a008a84a55ac88c1c839cc9cdc41a02952ec3a0ebc6e0da598c42e06b46ae2b90064327050d818d9b0fd89e54e190a810630650f301c9089c4995a08801bc390c90db81959802892e0394eb06d40194c9c167e365061888b96cfb63e5ac1eb8f96b05a63f3b32b17e7008641204266806a4a24fe2b800bc41f57a45c46bce9c6c048558dde0037248c1c63d92b0473fd7e73e30085312045c4ea9dce15364ec1b7ed85a0432dd52012322731707686ecb4ca83a046ec02e96f707537f1a813da63d92b05780698ea803724cc10f75394bb7bda74c93b05b9c6dc44ce8899ddad520c86812aa75ba63a044f8bf1b8406f15bb1a10085435042a14c6010853218040215048100da8550589089c2dd042010ba531806dd318ec12fd6b8007ad7e1891dc0210c86013d6c40150c8417b02763a4626f94310904b3a5ed6f94b04e653d92b04f8c2c40214c8c10b853180406e06bf1e3791d0284da0498b0a032e52a0e2524061c818700086532048d49bc02190c017602e876632465ab6e3194e811ae1650fe43166c5ed102dcc420111e98ef0de86431920b04043e47e6203b6006f0c61082814b83b4fed9209040060c86e5446a0b8060e03c51a0fd83e01b87943dce88e808a46e08ccff025b6 0x17a21bd0e21373e53b90f552b13876e179063e5acd8c4db402e995010ad38c88b4220b500eb854043ad4c6011a99364ac1473b53d92b042e990e010edb54805ac10e0c800272063c5adc2e53c55bcc9c183956d42d0ba6418042d04e41d90c60101db09bc28c1f802a14c010a04292a66b30b54ed0b11b52fba54d93b0407696f62fb0656af07b2a407e009ac2cc3993f05a96b0990da04a04a4ec8ea8fc07e42a436a4065062321060d9bd4020c840106206c4370632ba01d99f909a45a16a89882c4498d98ec029c3913e849cfb85806b0ba466ae00ed9250539d3bda9cbf0bba98f486c1c63d21b041cadd718ec136c73100991d842fd3d458d6948f4488fa47c82b0484d84eac289f6bc1a706c0655d3acb064a01fca25f8c1d92ed0e4021484015204fe0b8521804182d0a436d12d18be09fb15364ac10d9a98e16481d1d2e98e8107536772c009eadf150e8136f72a008f5b9db851a81dc032b73923c13b57d2350a40f93393a307a3d38c1920fed9109058b982635c2d93b03e4f807a566b30053216050a5a379061d85f58a589d3538321a0614f646c1538621a04187a6e14346a52ed1d8b85989c9b17f0feb73805db87dadf2a0e817212e633c00cb8540552e98a810cb54380401305727a70743108042d0c42013f21a14d42652a61a377b6ff547bc072b22e0a94bf12d56f2270ec)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x106594eec59dacce8ccf07aca065c7f654ca4122eda65329047e44c98ac196932e7701a7fd9432905cb0dc8ed4fbadfb656810096433055a19a9efc1d0dc43adcc60137707c7b27ba2b31b6fdc94290772990a413a801f80b8c4ac89878989027691a03793e866e33601efc89478588d0b4cd4ef4f9d0a448007be3b07e9063d4183e060cc1823064f9b919c98e8798ddcc90de01928769065a0187500da84505d88a33033a67b4ff333324c94d92b05d8d088fc90a90d0186d7ef7351e9062b87a9eacff18ee90a8165ba42a043b6d8e010cb6538040372d9c13b94212a30ec653807b3f69a8101ae9dfd781288186f00adbfb64c64117316eed9fe3b056d5595de1d884bc5a80250c901d94e32b046006c06c83b648601104ac5009321007f64c424101ffdfbc192a6263f02f0364060b1dd4bf5b919a0187600dedea419213b91ab5ed1ee3b16a71af0ac1ef1273eb47d4313f723a2ff0fc0b46e57240ba6318042ffe58c424137f19df8a8ee3b652811bc3330b8421804cf9b952852fd52e18a81334061a9f9c8ac29ad7b64e81063b488cbf18ec037437177d1a45e63aa0a514bd4af7aff69681394ee18a81b53c92b04ccded807f73330adebfda7a04301df09fde9c18aa0eb754805dc83e54bc3987844ec4f108c8b052ee335007543606dd764ec15f10edb74804db9c2828c027a777 (cond (Nat.blt j 15) 0x7719042411d08c380fd08840060b0ff9de49c91e819a406d1aa5e017722e6703fb4340609c777677236e31eedee4989ecc7f439d50a011fd0e43bf06775ed93a0418217f92e937db7c642a047f194f24ac11fc061acfbf71be52c10018263f5060848a19a90b91a0197e1a45ba17126c5a85a63b83bd3be4c188ad872a42b80eada631090437f43b93ad3e26bb4ad3e3fd932090400608cfd568c197b5a53ba7ca8468489599d0ac5b8ed502b33bb2694714655b72b81f6fdc9329049c9106090b94fa5fe4bf8efceb4f80006084fcc5fce0043214049c8ac0f84ee5ac0fe0889bf8898fbc9991b85cdded6d05ad99018791234f4362c93d92b041c929dd3b64e814e02b02af7f30e74108044a178d6ed6dd52e98e810e04fc4f476d0ecb74804187212114284cd0ccc9c81fdfb8a88af81e5ff44909eca2736b375ca62a07b3f69e810ec75380406611f963b06586df2196812620e9dc8f96b04ae0ef007f33e67f43ad6a43ec3e32ff00db867050fcca84f88e47d58ddaf4eb4894cc4673d73923e4e7066332060b8df04a0ad818757f523f0e0caed96a04af9d8d53298a81ecfda5a043b150e0101fb8f81ac019666b8220283add0e013a737d3a66fd004320304196e3781fc3bb7e71f023243a347b98c15d95e8ddcdd41f0294e804c9f8deec6fc78299324ac13b2fdc92090407e92ec 0x13234640e61af009841104186f3351fe0eb8418043b250601b84c93b07fb24ca4100186f061b8de81f42c36d94ca4112706195ca1190e940194c9417e84652b30a77252e1065d4186a1b81eb26f6b15613b4178592bc188197d060f03c9084fd81868061999f4be851312fd73725099fe9fd05a48fc18efea6f94b052cb23a996810c85428040061d01971065dc3c8b9c032dd081b75d92b05894e2d4ff1faa16810018653a33a417acbfda5a0418e61361311357b500186e6f343b066ec18324752656a746d0a41e1602c53acbd0585ef8b9cff8baced845375630e00f400dcb5704494206832e5282f272c3a00743a1073019c43001860542b8284a99ea03c97a8fa40060fcd89aa4a98484da9bbc4f94cd4ddd6e18a810bb0bf0638031d486012b1fb61681cbed85a043fb1d20174cb53a044acba5c8c0060e0183742a33b066884ec1e46d8d0a64e02e91367b31643630664a427e4a66a223a1aa67a67ccb7e96b0418add724ec12293a96f03c4d4187920fbc60ef00ba861049f0ae4db03dcaf54b54d418b72a1853d92b0614f24ac12f6061c0186ea53c92b049f45a4dc1db9cb1c001831060c108c607f13d33c7d1f41c88cd9d418280b64272f2368ecaf96b0418322f3061acfdc9edc36e06095ca93c849001ad101f52dcb811c45e819fa7bc2657b65a112a0e8270b7c643a041825)) (cond (Nat.blt j 17) 0x14aa4ab3bc2ff34df41a3f061e81a632b5061f82dd4ca0123672e06a9d29ca4a3062bced0eb15c018a16261add7252c1dc9430907253b4ec16e3fed32090419a65ba00193f4a462147e062a8e9c9a8196a062b819bf06288dfc18a6dcb8649051ec8f42190ca01062cdeef72a10e4137e6b8065f80062bdff1284bd43373068d4187006a811f818aa6f323e23c4b736d3ab4636a12a736e06298187eb7c932a04db9b88dbc8e18f97f08d08d418752a123623747500ec0bedb949b49ac98803b651416ae5fa57867837f3ae065e819eb5b667c065f8226567e5be0018ab2f1a65d42b057a8bacff47d97c10812a07e1b80dec187900eb1bcc2e194601453a90a437f01f26246a40b751080404786f03b906084f4e84273bf5ee73200d942404aec2d5086012ad4f8067e90a81a2a6fab5ed94a0487ed7e932546e0feb75806dfb652813b20d1a818a3364337061d17e69d324ac106184192a461762011b83fb2d60132bb5c864a04ca404be3fd6e63af068d4fa17e0fa8193e0eb75180402dd44816fa43a0feb518043f40067d0dec19fa27a1e37be5fa42a4304246fe0d0d4025904c16753251e106c007849e1ef10a10bd7e10b90b47d18a9ae82dc4bc2061b4fa46c55881dcca03ed1941ac187133732442a2200619450611c0378064c84b8186c0b61f36291e02776b972d72f46b1d62350ad (cond (Nat.blt j 18) 0x57bd7b52c1281ea52a12ab72508241fd94209051e920019734f24919c2a5dd9385f8819aa062a5eb01f41d13bc4ec64eb574441fc50087641052b1f94ef428402dd91014e742f0b743180418ff6ab3e00619c18f007e00ffd3b819240704eb4630a539dc92f44df7250ca41315bc03650cc1fed432907650c824176207147e0628402a1914177d7aa1bb52c17b647d063e018f346f4bf00fea9505eb41e0e88dd721bb52c1b5c843a04df1ea5458c828106c66e6b4060db213a4ac1011c5a5cef018f24b90018c9b5eece061e0e98ccc010c84c16362909c246f774497c90f418a3572001a694bf4be061d8e90a8003724dc10628d8d1ee0cc109419be20025909c14ba0639ae1b0cac1152d418e13e63be060fd7c002188481061f8187c066dd54ced52cbb27f4ec1063aaa324ca81012e0186f37d62e7b232a3ff009432605ca7653f4ec1478061dc18b3c94d32b04d001a3e26006ac562fd5fe1d6b9cd0bf90c8606884372650e803add4a01012c52c8f8cbf17f1cd92bc18bb4ab062dcef0ed0e08b31bb8d066c97980735b86c94b04838fddfa1bb004af452b1c9cfc0fe90ac18387316e73f62fb26e201a270c43a9062fd2980062f01a384ae2f732240e801a62061f52adc981a662b810fbcef8fe41a7562a73072e2fa42c42a6aa6e62691eddb252c1a86c94b04e9818bc4a30018b9 0x4eb1333873e331330001965065c54dc1ae1067c419b81569cdb8036a50c106ae8ea8dfcbec3f650a0167f2ae2f1671067e8abcf068c419222fc5a9067f17d419f462176b062f0dfd1f02cc2b76990c241064c4cd15b005320b55300736f50dd8dbcda84be4e8ce898b58ac02dd8d014b34624bd6a66a442b0678818603fd37f42843f43a431460425001abb531066c91881c42cd4b8193a7a9075063a12983a0b7b552074032e1941245e41914a42856d019350feb65805f290e4db418b20608c7c58b7650c4241943d21b0419bf4ae061f497f7b86ed2b06d8fb4ac1064b002d94c016f4249f428802dd4d810019a906ac94a14069d51f42fdf88021d5041062f9edc1ac19c2a5490193077f172621439066e52a0c0864218046a75c94b041926101f508d2b03add4e013f00629c18604b62776b66ee061f2e1b24ac100192b063fcff1391ed1fb13e49c81932066c8fe405214325207b14fe00ca940045b483418786b209ec9fa93e419fa064952c9088a2731893fa061c10a0b013f14d50a46f4192400a642304fb53cffb290a413ee064b404fc4f9064941b45a43064853d4fad3c5dbbfb250a413ec068a0192b013e90ad3e53dc192306b00c94250418716ab076063d864233fb7e3c94ed2b0419f2061a12a8218c420126a963d21b04ff80069fd3d51a82b018ac541dd3c9db52a44160))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x418315e7068d818fe4be6f5064c84881867068bceb97e4197a3f306bed2c019bc066d04a52062b59d72d90ca41061a002e991812a21af09229198197656a1241224b43c0066887999fa90f64ac17630ba43180449818e02004a20639cba5beddec3e40065f819f14a1060a9e5e006a5e4068bc18f74b76ee064ac3ed8981a20008653004183f068f4fac1af34a85a7066d0a062959b418b3061849f15cc3f05062f42849118bdccc0210c4810f606999dd9460c828167b2e5015b1a3a306bc01a2224543d06388196d6f6068068f00065e55ad1f1290183d278060ec1a23641aef26d005310005c983c818e2fed921905ce59cc19ff1a10f64ac1439b7ed84a0419684a60f60159819e70608145b60605ba0689418ed4ad6e4064843c4df41aea067e13b402dd4d01061062bcae019662ba436b5ca84a0405631d137a06b9c6142ec1960095ec0065c019e356247340de42e8193f7ee716d819f27243315b20723b65be4e61ccec89198138c9b07f818b82ba6fa64a920a053e0c61902812b4068e18b000f95274e000196c46f09c80cb57d0ff4ec9f91f895903d48943e09dc19634bf5621ef00196b53d066f81aaa1cb5ad37406b84ec4192a2e90689176256295b1064b01936067f02ec18e40d2902d4193a57519d6e992810c046c6b16bf32a5ef029934cac1332063f12c40065991a465a8 (cond (Nat.blt j 21) 0x419704f46e1060b55a41b694f606df1add4c5ee463ad66b4eb066913b819362e25bb42a064f8a95aecb23f6bf1af069b51cd71c18adcbed87a050b8fd0186e75ca84a05c13e068832d7652c1c74d92b0458841e7016c019be060a094f106ddc1f84d9ac94b019315b6424064bd8813ec196b2e1064e55901b643e706cd06cc186a060d18c8a13b38581c99481999398197f57f062801a68144f93be9d364ac113e1e5066c03b1d0e0147f74ca62a0419bd1ea016b0192707a1af060c01824155801b601324ed064d4629c893f1989388197b57b061f16a57f14ecf3e362e066bc1b736ae528064b53dc196700b8644048d5ad41b2f1384781edb7c862a06df2a12811e347a57e0019b606cc96a0ff01d98917e0efc1b2c06bd41c83b075a51ab5be4b2474066c4186262a75ed94a04ca019ac00cb863055a019a900eb75604192e57e067a819a20eb54280439d486010fb721137064f9cb5dcc18fb063ddab4284181da51d019245781bd001aef066060089a48d81abe0019af066e81a224b20edb75805d88dbd8d81b97c01b247f83f44b907a060917d15bc1a6e068fc1a30061c0a0649d24e76fe064ed140923c52823e0cb7438043b2dd60152400cb75204186fb74d92b05ee9db0aa431d086010fec75805a931fb61281068bd20019a6067e55e12a5fc01981c97b01a6600865120472a8 0x1068a90356681bf3305d019f906499aa09b819af00b7543057a80290c9411c1afa766066c56e99a01a49bdd6e90a8175ba43a041d95e41c818e453ba42a04196d57b26e0ecb5380699764ac162500e48c40197f065edfb0014c848137406ac994e94ac166606eb019a957d76200b5f114d0fe73d76106bc4182d16a76d6e926c57c00540428c4205b75b826156406ea0196426b57b5b0760009061a4020186a007061dc01818ae0050639c01018fe00406ddc014196d007068e80181a69005069cc0101aa100306ca00081b29002bc2018c1916652b065ec3089d169c6b06dc04f0081a36060dd857306dcd4801ba60ad1656e153b7e340edd9d53d419ae62f56e7c05be4ef060d9757206dc93fc1ba50ac1646e053a7e23ced99d13d019ad62e529065e4bbc196706d8824fd192bc1ae9066fc19bb16d069d818ae5ad061881a651b54635250019eb4ee4f606ca01835593f81ba40ab1636bf539064fbb5fe5ac100edb70055bc1b6f7bf30ecd9c53c419aa2e862b526065d912656e5069c6dd364ec10744780730019e74ea0a7484fc18314fa06e81aed4d5ef4a3b166f46b56d06db53bc19a846f6e74f2064e8b996fd0b819622a96bf068f98a549019744f86e51418a974ca83a0569d0e01a37060f0bb0bbc1a3f2ed4ff2eec75d92b053f440ec7548050f07b000678d39828ce13b625520)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1069bc1d81afb07507266157219cf4192d008542005095da860679c1b6006362f4ee064b85d1b88763d1019b800d92130419b34819af069bd8d87c13e85ef213b4ac1001a6b56e06bdca07706e07d42276700da84307fb610a41098e02f9f95f9c1b2b06cb44dd1dc1a3c44056b0741d0a019b00ea6b87e406cb2dfb61a811ed004069c43b6d9601003069bc2dc0081baf001a6206a06863406c06507356506e6e02a6512981b345d88c1922191adaa06b01b22068c5a88506cb819205b575b843a05ccb8d94b043803b2e1a0162e0669cea5ef4183906cdc006863006dc0185585af021519c4b01a3146b6a406b81006ea087e673a0e8066918b4e001815801a58bcf7ef6bb06e9cff58b0e34906afc372b06ca477e5a84c92b0419a6001b6d06306153e62d7819c1ba535fb4fed8a8c2c706af41afb6b947f06cb505fc063ec02e9d481163160128068b772a10a41658421a054e10868106cbc014c40810bc0fb4e10bb06c8000617586df0636276b31d1e41b27297d8021948c122a1724ac154197d7b9084e407996fc72006bf96d96d40063068cd0fd7e93f4061359c79709f895ddab91d01b22157c44c09ac19766fa6fe7b606bf16cd6d0049b5595326ad06fe11179189f1df4406c8419a8060f41ae00094305059d2a17252c13e23be068bd7f17d93e40609e5dd99610ca8106799af40 0x5eb0197c67f53e06698db8dc8bd01af1dcaf98b049070cc223c6e357b36b0689400ec07707b36c6a706888daad9364ac10cb6438043ad90e016bbebfdc6a044b719364ac1631b5c643a041aed016e02e81d11cff650c641119fc5233002e82fc2e43801b6a066068b01ba57fd06cec1831060fd9981b7767472f065ecd9c00be0710e20e45b50b70b86a406df9e804060b8183062a23806dd9891ae1381c80a4700a7caed98a059cadfb29a811b672801a842d42f02ec1b7b061067e491dfb429219724ac11a866f06b8c1976081b72701ddc801a3706a852ec00bc06c282061bd8e58947cc006ab02e16bc1ac47ea00ca843041881a34068c9bed2e11dc8f94b041919c48a400b20b306dfc1b7b0054200041a210aa06ce41f000b90660ad0d9a01f01c6506cf032dd4a014b4001aa50b40b20b10640625a806dc57008642105b772065897f4bc4196c4e000943230548d000fed950518819ea06799bc803a4c9412418b1cb5e93b04032dd4010f81addb652c10c76428058a71fb61a810688fb63e52c1001ae5219b9af80602ac2943b929c1b3d1c189960c86816bc067fdde1ab9d72a0e81b5ca83a041ab51f9c76d94b049f41abc001a740a14c2981fc280193c069d8ae198c3a52881b380b76438058ddc067e019fc067e81b32bb652816b66a8b5ca43a05db290a811f306adc9e0007b) (cond (Nat.blt j 25) 0x11786ee13e0a40699c1b6a0c7621806ddb64ac1003fc48c4a04882ec2e84b849c46bd06aec1bb506b06ecc2bc1a7506fb8186606ad5df01aa75b3279206ac1b3313c06cec1afe06a064b1b945c4f069894a906e03b1db64ac17f10668c3b1d9201322004804982e02dc4ac1a01bb006a909d851a806cc019e1102064a45b8c5273429cb0668400fb0ff1251280c19e03a806706ebc1aa32751069c4e01989ec5c5b9c1fc1a607746a40c7643804e95bec01220fd5f906506eb41aa1273086941af806f89f912d0cc5b95afc9e400fc1216e71200fb1225f80b30fa064063068fc1bac0a8069b81be7060fc1aa006df41be17e3066cd26b9060ac1ae845ad95d419bd843c92b04288197c1854b232f0646bf0feca78046dfb3f66281b6ec84a0400fb6e20f70fc0f60fd0ae0f406e9c1a7b0a3069a41be2060e9e068e9ad0182606b8cc6b1066e01f819780b6421805306ce01d83b2d9601cb6d94b041b24146c7aff71e815ad078ecaf98b041b3200eca740405c1c3b06e801a740ba421805c9adbb65281068bf29364ac1166076001aa406a801b7e0c06b60eb0f006b9179c28d306dec1dc1a3d06ed92068b9706be4182e069bc706a8d5ec1a7f069f41b7d734ca8d93b04036a0cc100ca83307b63e4ec1dc8f93b041e5a988f800ea6b00e40eb0ee0e207d341b75069a5ce99a8c068a01baa 0x10020c5a818e20040c4a8011cb01aa40053dcac8fc0104e801074299724ac100239eb4008e3c2940084e060a3003118d53c80102a4010977e004061bc020b16053c0081dccc020456d00a1320054320040204c8193500813867e00706eb401c3947d40183906cc01438c32dd4e010030e126b00312d067e400819f4004984944ac4881aff62212a0bc06e06ed82c81aaa069e09f01bf1061a41b4b13f1ae1db801abe5b606ae01bb876f7677818042a2)))))

theorem ok : empty (outer blk 26 700 27 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 26 700 27 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2782 : CC8.value h 2782 = h 10 13 14 := CC8.value_turn h 10 13 14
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
        exists_eq_left, v1385, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2782]
      cases h 10 13 14 <;> decide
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
