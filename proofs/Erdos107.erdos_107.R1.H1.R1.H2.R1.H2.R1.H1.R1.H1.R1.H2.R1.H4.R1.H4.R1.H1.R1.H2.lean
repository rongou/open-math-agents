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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,false)],[(1110,false)],[(1930,true)],[(2219,true)],[(2782,false)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4012f0c7650804012d0b7650804012b0765208040129076510804013800fedc40406003fb694101600feda104018400edb9104018b00738018f0050c036ea5c10042000ce0023c0284a003b7290100800edba104012300dcba10401003b6a5410000003bc100eda930401c0372a54100500dca93040103e0032ea54100000023c10f500cba930404c03aea001003c803b71d0100b00eb87404028036a1c8100800da87004018032a1c010041c02ea1d0100000033c11002ea1c8100000037c100ba8660401c03e6194101400d97650401002e1d84100000003c107a0098765040441e00261d5c100290031d950100288031d94010028002dd9501001f802dd9481001f002dd9401001e81dc025d948100214008c001d81cc025d9401001980261d1c100d00f96450402c03a5914100900d964104024025d51c1001b402995141001ac029950c1001a418c025951410019c184025950c100194021950c10018c021950410018401d9504100e00987350405c02594d4101800765340405801d94c8101700654370405401950d4100000007c100987250402802594941008009652304030019509c100a006542504000000af04025945410000000bc1007651204000000bf040195054100a0052103040200148404100600421030401000c840c10000001fc10032101040000005f04000013c1 (cond (Nat.blt j 2) 0x7b6484241009bc5eb2e484241009b43dc8c661c84241009afb5884241009a7e58842410099fa5884241009946be618842410098c6c261484241009848c259484241008fff9084241008f7b5084241008efe5084241008e7a5084241008df65084241008d46c261084241008cc78259084241008c7f8c84241008bfe4c84241008b7a4c84241008af64c84241008a429660c842410089e58c842410089654c842410088d94c8424100887d0c84241007ff90c84241007f650c84241007f83fb72e01007f03fb71e01007e83b72de01007e03b721e01004c43fae1e01004bc3f6e1e01004b43b6e1e01004ac3f2e1e01004a83faa1e01004a03f6a1e01007a83fb71601007a03b72d601007983b71d6010048048c2ea1d601007883b719601003fc2ea19601006b43b5d9601006ac3f1d9601006a43add96010069c36dd96010069432dd96010068c3b42e9d9601006c83fb71201006c03b72d201003a83b42ea1d201003ac2ea19201003a42ea1520100213c0038c3982ea1ce01003902ea18e01003882ea14e01005c031d94e01005b82dd94e01002d82e9d0e0100213b002d82e42ea1ca01002dc2ea18a01002d42ea14a010058c31d94a01005842dd94a01002bc2ea10a01002b42ea0ca01004ec1d94ca01002a42ea14601004dc31d94601004d42dd94601004cc1d94c601004c41d948601 0x1272ed96549040370ea8654904027427efeda9390402a5379dcba93904027afeda8390401b3337f987539040276feda439040264fed9439040272eda64390402b632f98764390401a932d987543904033cea6543904033a334f965439040338332e9654390403362ab986543904023a264feda92904026b33fdcba929040260eda862904023eeda652904023cfeda42904022afed9429040238eda8429040236eda642904027a2f3987642904016d2f198754290403202faf9654290402fe2f8e9654290402fc27198654290401fafed9329040228eda632904026c2e5987632904013f2e398753290402ecf96532904026598653290401eeed9432904016d2bb98743290402a2f96432904023d98643290402e62e096543290401f4eda64190401f2eda63190401e61f0feda9090401f72ebdcba9090401bcfed94090401252a998754090402b82b2f9654090402b622b98654090401b4fed93090400fd2a198753090402aae96530904022398653090401aced94309040262f9643090401a8fed92090401b6eda62090400ef273987520904027ce9652090401a0ed94209040236f96420904017ced9320904027496532090400e32679875109040270f9651090401e9986510904027226c9654109040170ed9310904026896531090401f298431090402229643109040273fe92109040271166)) (cond (Nat.blt j 4) 0x404a1654a92b04012163a952a0402e846c875942b0403f0865942b040321468873942b0403ec863942b04046f653942b0402be462875932b0403e6865932b04046f469654932b0402f5738652a0402b6758642a0402f1738642a0402ef738542a0402b0758632a0402ae758432a0402ac430875921b0403b4865921b0402be42c874921b04043b435654921b0402e1428873921b0403ac863921b0403ad853921b04042d653921b0403e9643921b0402b7738641a040278758431a040276758621a0402aa748621a0402af738621a0402a6748521a0402ab738521a04026c758421a04026a758321a0403fd546321a0403fb654a90b040424821a90b040422621a90b040420521a90b0403fe421a90b0403fc321a90b0403fa2a3821940b0403f8521940b0403f627f821930b04033e865920b0403e73e1654920b04033d851920b040369841920b040379641920b040266831920b0403e8218540a0403e6218430a04023a748520a040238748320a0403e0216430a0403b3546320a0403bc321540b0403ba215430a0402e62b1fedba990402b12bbfeda9490402e23b6dcba9490402b7feda8490402b5eda86490402b3feda54904033b2a1fed95490403392b83accba95490402adeda85490401e636af987549040379edb65490403772a7eda654904037536ffe9654904008b90037236c (cond (Nat.blt j 5) 0x42e18ca01853a92b04ecc1d4c860101c27d3710b8621804027516c2bb0ee36500d93250403650941cb5d93b072d7652c10b53218042d50ca013b3012f129f6ebfa6c1012e96bb2ebfa6c1012e11fbaebf66c1012b7b6be62c101397b7ea1e810138b2fae1e81013876faa1e81012ff2f6a1e810128fb6be5ac1012876a3a5ac100fa91ff69fa5ac1007f15eb2eb65ac1007eb2e365ac1007e32df65ac100237e0024ab007d0f811b329f65ac101582df9d9681015bb2eb656c1011bfb6be52c1015ab2ebe52c1015a32eba52c1011a76a3a52c10119f69ba52c1014d7597a52c1014ced97a52c1014c6997a52c1010bf67a19281014eb2eb652c1014af197652c1014a6d97652c1011d1daea1281011c9d6ea1281011c148d96ea128101486196a52c1010bfb6be4ec1014ab2ebe4ec1010afb6bd0ec1013ce597d0ec10109f6a3a4ec10109769ba4ec1013b6597a4ec10108769b90ec1013a659790ec1013eb2eb64ec1005eadf658e81010d9d6ea0e81010d1d2ea0e8101395952a4ec100cb92ca1d658ec1010dd2c21da50ec100ca92ba1d650ec1010ca19650ec100c99d6190e81010bdda150e8100f9f6a3a4ac100f9769ba4ac100f8f697a4ac100f87693a4ac100eff68fa4ac100ef769b90ac100eef69b8cac1004e2df658a8100fd1daea0a8100fc9d6ea0a8100fc152ea0a81 0x6d9364ac10aa1a81a6166b5da64a053f10f81e190ea0ac1b5d643a0432d90e01d64e92b072ffb5a81003fb6de01242d0b8039128d2dd7c8ae13b4ff54846e921e42ff0fedb58051913f138d2b07d4e982ab2ffb5e813ed3eb0cb5308042a81ff2df652c113a0b74218053c35d3a4ac1431b5d743a041a8d88043d2d2bd1ecbdc60e40b85ac4f54e90fcb658047b46ec6c4f9890a4cb6d94b042d9086013260b7643804d841950ad09d3a44c8047632c4aa5e54a036df6a1a812aa4eb4bf3ef4f31ac1150671223a72ff518420a05961086814f900fe8fd93883ac03e14334610b827a2b71220b865380402e195010b86518042e194a015e25f75ef3e90b85218041c94f91802a43fb61e010fcb7580432dc86010fcb718043f2dce0100fcb7406df619681b7da85a05e85a942a05c06ad86e92b0445a12f62bc3641213e60754218042e14c2013f048d38c9004212682a52bf4233ceac024c84c11b51af65a921a0616a486811bb0b85418043f1d4601c7da65a06df6146810b8531806152a4ec14f617a52c185a943a04150c8601fe943290404e369bb7d921a04eb75d94b04de403faa5412d082df69968100ea86504a8ba994ca41a65e43b041d50ca0138f9c026e85a932a04a9cbec0258844137c1e1372b7da62a04edafe96a06dd764ec136d00e932507617a4ac1d86e93b06df614e81))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x52ece84d012817843a08e45d4dd99c586520096321042a4c82010a93218049b21aa4ca81b7d932a0516e600b752406df618a8100ed93305c00fe935052cf5938cac10ba642804442b083e48b0dd41ccc8801f165a932a04c99684032b3f60a9431807f90c42411e10f42b706b321574016c11bc71643283f31801cc84414b04ae5803650d4100e94370478c7bd2c81b82e98ca011bc0ef2b20662fc56f016ac03b650c100fe945044f4cf89009432704eec484394190c860146236a1e326d0b75418041d504201783a3fa50424167d3630096411042e99060100be46844d478c7861aa50e810f40610763218042a803b619410c3dc8a889873432dcca0144c9c032b1be744c0bd00365898143643c2636032dcc601102a50860163a942a05194c1ec018bd8c44ac02590cc10ba6438046dc025509c13f500952130558060ba6538042d4980db4dec1d4c42010ba631804c590828100b98cf4d847b88b7da63a054e18ea48681315420a04218c4201016783a4bd51e83f4b843e53b12e189ccd0bb54893d50c94d87e47bc40e242407b22b2350a60ba6518054ccded96a50e81010951dd20fe06d4db0e62f20f64b536b4e96242ea4ff42f5331ec0640b54218041d07d43e53f10b02e98860132f0fedb680510a4b76d94b0432dd46010cb75380402dd49810764218047f8dac02d4c9013f83f6 (cond (Nat.blt j 8) 0x42dd886014f700e9425075dba4ac1db6e94b07175d9281132437013e1bc55a87b4ec51f03fb6d20112612512d1b83e41ea67b13d0f057b1e45b113f133238078743dc30e327ab7d943a0438c3e02f9d1622ff1a24f0361165331013d5bb87896bc4c41d83d4eb88d84f4fad0951e402590dc140680cfcd1c3d43d930f72f532b462434503e53c13b86b458eddb64ec1b5d863a06d7619281863a92b06192a4ec10b206f53f013b91c84d85e8ce4f90ff84e85c05c82c89acabc5d801d50d0113d53d16c1a200642110761ba52c11f8653a92b04bf6df594e810b100e2a106a2b70670063216041b819c0190c4c116816a4898c04e51b257f1210660e512d2d5a46e8c0cad018c1b1d6e992810138c6e159c6c04ad5f43fc19090e3281bd3f4fcc18080e40e50cb754804394b8cc8d0c1088f9802d509010e64bbd84e92b044fad76a1281b5d843a0610ea4ac1012f15806a44915d83e1db7d942a042ec212813d1003f6da6f94b042f53ac01ad3a30ba65280538cf9c1dc18c2913c449e152a4ac124c4320754318042e150e010d8543804b9003b615414ae4acb85d92b07553a4ac12efb7d543a041dc03f81fb2f3fe93209041a9058c8281002d0c86010743218045f8ee5d2e98e8175ba63a0432dd060113b2ab2e313a4a0136b4d853a0404e44ea1f16802760094321043c81d90ca01 0x5126a0b864180402e195815fb2240ea0f00ef4f30e40c75438043871f6a1681016b96a04809fc06b55730710695e700dcb71057910ad2893d891f52335f45f21bd2696260fc7218071f698a813bb22715ed5a98185a915b018c41f500a8627061aa50a813b72280690671e610cbc9fc6f968805fd0644b33341ac1bd1ab2aa4a7018816f91f13c17814d878c790cb4a1af76943e06343167266657667a3331ab1bc2a9c75d94b052954b46a000680605e60735bc4234604ee5be437db8e96b05e2aa0cb8658046a402e194810b86508046a46a819d10eb862a90b040194804139946a42c11bbcbda65a0432d48201194ec6d0da0dc031d506010c753180518dd6e192812e11bc0701bd75b643a041900db6e92b076d7a4ac151b620a043f6d46010081805625a84ba5aa75b862a047b031d4860137f1ac00a65250405a43eb2734b600a862504337a01689181690cc469091a80168568d4ad4a72e364ac117d271f619681180283f6dd6011d78d69d457d4af57f6235bbc7da86a054c9b958c831d8860132c4f72e45230c7510804dc76e3a4ac175b821a0403f21f65e95b572446b3ea62b5ff52f6332ec16417526243f22e163fe94209058e8584057f315d56a403b6dd411381e33efdb7e96b05b89b818ad7fd6ec3f6d960152c1ed0b75218047c0b917dd6bc4f949d194c8831508601)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x101cc57b0b9d8f8ae48d0b852dc4d97e018201e6060986f166667003fb6c0170aa803f6e94156e63e5a80a7fe95209045c02d96941d479dc2744284260d85218043214860122c5e35e11af162136db8e95b05cee98a8138b009321204018c84010c73218049ed58b1f6e0e81c85d93b044e6e0fa4ac10853218044d8320c86013aa539c8d543a041a44b48b007bc4a61ab7e01257ed62113817113900e932004cadd00e4323045944e52e4062a2ad4a31b27f20ba6508041d15cc6d49896cc48578d5d4291ff069def11c18ac3d01b52df69bf92c1270516430a04e895ac014c80810a9432804cdbf90c82412673235f8168019cd88ca994d58958b42e803b6e1c10ae0fdb74804295d47a1a90f95bb0d110556d56f181f0a807d1b852a90b0400ab0a3621702881849b99847e0066e5fe2a147717c7b10b54654a24bc2ed38021d50414af0e82e8edb8549052a94a13982e1482012560064210054d90868108642180488118fb6e19241788f04a848888c3a4432875b843a053e32e3652c1017d12c97d88dc1908d8e017cc9d83ad6b45c50e97d4d98db87bc1b8d27243e2f43280864328057b88d405f127446a16f7a40e97b17a0100259084136b12a47e0065431043f42c48c978d7ac4ccbb8077d00da861057b49c11985ade80290036e98014634aa5ee0f80f71c7a85f92fbb6190a41 0x4e8cc9526f2a84e93b0490003b6ddc16e572d63d006521604fec4e5581be1a99ae9960c86812b1316a56b7175d0e81c5d643a049948f042702fec5da83a05ba9cb7ea86a040261232db7e94b06ddba52c16e401a941ecba99f4c813d889427236bb63342e2296253b8019f0bfd3d47e8182f6a407a2e94f706007b53a6b02fb2f7188ac32dd4a0122b16842a3f83ee57756952d6231a60b60c5321804a984ad1a7176a128116816bc5d843a04076a6772fa4f01f567f0752e470352916252556133008a8ca90ea0e98ae87a0fc95bc2c84887dc1fc7e07d806762f94ef1f4060a45b98c12f59e19a86846e8fccdd430f16726600ba0723bb5ba2224b101da19d4be13b87cc182816d060d59f41ccb89a119a41a46e57f769bf8ec10096213058f47fcee006722f54eb1f04f61a408fb46e8ad4e8c07646714f51a3060819e41bcaf93b0bc1454bb1ae43fcbd13a85a58ac7bc1c1652f6736bd7371661bf1721792b45e7385dc310c8601177c4da83a07136dce8100cb7420432dd02011750feb748043fb1d2014a34a13fd5f2b75e92b06dcfa4ac1a83e92b04a943894c7ea85a071f614e812a701cdd990b9dfcd9b018891391bf07f2622b14bf2e32bf4bd13c5fe2018d4899995b95a04f81f432dd0e014225e907d0735eb13cc7db85a044fae17a4ac113e42e1600c73108071f550e81) (cond (Nat.blt j 12) 0x11774201612672f2063a1edc8c44145b8cc8cf46a04ec4e42d0cad0b85e93b05e983949f5bc806a16fb0f136067b499f41dc2ddbcd4e9895bd41b4e802ac914713f063985e9ed4465a942a07597a4ac127a3391a47a313530067e3c2a001d485816ef6210730c4ec5d95cd96a4c6813f96f00c18e56ec32466e13223001bb4dc1bbc794bcda9c5a002cde5bd03a82c019803b5d9c10a36eb56f1fd32800e943506dd7a4ec1b75e94b04e8ccac31630c7542805a8418ad01b994b4e3b506a6ee0e40aa0e55a45f86e82ec1684351321ab1aa2e4062e71f594e816ad00532030431cc820146a019c1b88198a00da86504cf0addca5ba42fc2943817cdbd4d1f62702711ae43e4345bd3f23ee5732fe174b76e93b0418c42bd2ff4a546b4b96b400a63250419b17698e8101af55edbc436bb06422ec5d863a045ec06bb53f6ef487a71761928117a01b842dcc99bdc246a0c06b86ba0628ddc1db8cfc4f499c58806bf0b532463f73d66d6f507b6b700652110460609c3fadd6011650feb6580403b6d9c109d9493e6016c96b9cc4988ce406b163b6ef73766731098be4dd10c0be0ed18b42bcbf98e55ad7ad5bd78dacdff83cdfe84dc4e031d502013f976ba32a05dae90a813794a54ad4ab1372ba27a12f1a0b84e92b0432e10e0101ba5cc5984642a2e85656ab6bf119f5aa5ced0e03150ca01 0x56bc2c10dddc05984b059ced4fad7b18999e9da9bc9bc1c3390d8651804bbc73ec2b94724b653c2049c189318182312f2a30760773ae3afc75d93b046ab217652c137b4ee0c014c84c17627f62ed01d8d885d944c0e981fc8a007625a90aa43158021944813323e60cb8518059c8f8cba14d418e576800eb86504192d13d0054210054e483fb3fd3836d94601570dbfea6a0432e08601b8e942a06e3a94a816f9ea5f94b04073757e07f4262c64ba5bb3ba2bf46257866952c73f1353a46bf0bb7391ea21198b81fa55d8490aa31f698e812ae01dbc192300c8751046bc321506010065215055cee17a52c14b4fe943090518431d4ca0100c7534055b43ec073512b37a6b506c72d5740753fc0f112c63f64717900a65130402a195c1063f06c80294850100a65270402a149c15214ff4ed1a8485bc07ab72f1253746af0667273aa542f53307c8fc96e5ac55b81bcfd82ac3ad7958e4a95b00875210528d1e4e0e636d36e1b94ff4293e975ba32a05d6e90a81523521330643a92b047d453a836e1ba52c10cb8538050d94e18868117000a170db8e94b06192a4ac112812516d01b6fc5630643eb0a07240fa0e037f62e06d16b00c7544053c19e4f0c7410805d6e98a814644f24f04e074b821a06e1ba4ac117f0db86580406fd0f336267d519fdbd54f1d3e40795700b90f45796276f72fb)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x1233cb7d85b048d43ecec47945a81993986b8fb85a476af204f00061d98418950ac18bc37e7aa42d2a276400ba65204784df0f9d8b4aecf98c9ccc486bb7ab7f5725006510305f982ce186a42c1426db8e93b05085133528fa5bf0443f4e12710ae1b62211641e06aa853a62b044db13614e8101e8d0989edcf4c85100fedb405981e91fb8ea07bc32d486011f61f153b861a046a3136d4e810a30c43208047bdaa06dc06f97bb63b6af4a414723c180061a1df1880ab8ffcc9019642fa1742803fae5415f63fc062b4dbd8e5ab5df54b94a94b14e0ed127b93fa3f62a432a23ae3e5ac10a51e136a3bf3a21e41a71e54a175b863a045f08e07e1458c8281832a90b05bac2e0c8601cb8d93b0406646ee3721fb1b801dccfd96e98c5dd5dec5c44dcf803dc2ed1882ccfb8c52852232208bc4de429d4c078878d3c13998950f88f9290dd0a37f0712653a04a807507200b7725b90ba46177a1703bf5f66306a456737436348fdd31818825b137306090ab4bec18c077916f3be29499dc58bcdcc18350054102056dc2e10fd03613f54440602bc4bf5f447b5270f477237c37d47f2e02f92e1060a826c4c44f4bd539c7ec02e763a941a047e4bd0bcc076d67f56262b4bc5f1478183c56d1dbd3d821508601085432805288025084c107900943250418252f22e67fb5a81362ba512e807ec3f1768 (cond (Nat.blt j 15) 0x57845bda8802a0c8c12bc53028bdc03698d410018bb060f418b97ed4702e57a7066b4dd41ec1b01cd9a0183f46c468060d49ec7f0021d904146d063f8f80e6aa7ee060e0dec767a33a3262b71fd7b42f80792f7ea8f96b04bc45f0bb0bccbc90bb135d4e8100db74204bc83fb5d20157b5b3d7ea85a05dbd0a50941900062c81d01b198519c18f83ba7e64696a46f87e8060c8fb03e958c3b9ec96fcfc85dd9e08d43b1d915ed6e43b5db8a956b713618e813e20119da89bb83887f4abc0062c8ca5f8d198aec19a336b0717e50ffae18a41069064f5dd1e8969c1bc0062bc18ad062c0c9c19818a706f00fecb4051d41998ed18418f23b47c03fae9417bf46267d6f17f32de9de956f0eb07e9dfc010c84810b8642804186b843a42b050dc3c3ae3e52c1ea8f94b049f818220b776b843a04da4ca9ad58ee10a8113fc5db63a043f36faa1a812750018a17b543800ba65404ab1db82e94860106165ced3c0036994010fed65804cbcce58b10c818e33a5419bdf945007521405ca15fc9fc206089fb99a9ac0ef04a44ddae1fd04e44b8a88da51e4d880061edd558a9ebd9b5f8d0b90a8233f27c6ab67d6611362603bb1381372a100187a7ae5f547d1f571462942f06380e888a08ac0061e5b4d8a10b818bf3a17357ad4302a576714794e80fad8c4afdcdcfd0cd5ebdfe44066802dd44201 0x49d8a888e98bdfb0ab44bc0060c52d1fd51e5e848e5eed459082813af2af3b17283b00019be6fd53e060bd9d9bb418316a83b8063a418ac511dddfdee4ed17981d8c42011ef3b20f900395cc5cdc182d6746eb00764360434fb1700d8653804bc00063d82e02a42c1a94fc8ae031d90e01060a4182b060f418671722ae5ba1a426b3f67b1065e8036dd5011773ba1c6bc1e0698f840063cc18ed0fec758042d029418266e45753b1db5e94b042ada8129819373f9737060e71dba52c1062e818a14262702e97ac2ab1ab5f32f31ad2f600a8645053c13b0036d9401061981c85ec0066a018ed0af0a700fe9470403e50cc100fe4370403e50d412b87fd6a17ff1437e910ce4ce0b0629dd84caf1db652c100d9109caedad418390018e87fa47d3782f20a87018e467e7e6579577060e04b8ae88b06950c00063959d829c1fd9d11e8192b3ed0787f947c061ac8a11e11d018612a71c5065e00365d1814b94003b619c109f8df855d0cc04accc5a94006389fd840a407c67147547147967a3284222fc6a82fd2e345a90bdcd90006385e8dfd489030a307407b6700619d1d11c0183d2a34780618491569001cc858133577c4201a56a61a72e11be3d4bc0677725065d93f990ea42c13fe32d7be0018bd7f107f07766c0618d1c11b11d018252e97ab1418968001d4c58156d7786ec7bc1773fc)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x4197e460064c82b5ca8186e77647976e5210aa00edb8104600643250429c5a018322ae22946836485ba64a058a1fbc32150e013647f27f0c85d92b04d918d0d988a08a40064d019324ef762061983d03b1b853a4f91d9818a44e54e13f60a8064c1c91de018683e133b17a46c16316e2b613966363f7e86233f82277f016a62f0c864380450019304ed0f20ea6bf4e5065d90e018646ab6e87227760619819e756f5b3151c0e47116276032942c7018fe4eb3f42ee2e95336832194e013b53274fe17f1215e65ea2bf642a90b058ecf9c88d7e58adfb321b64ac100192e064b019e706181b915ac19e32fb0ee0e66bb4e1065c90d12c403fb6d8106494c0a1771061841873060c58f81833060f418ef7cdb51d46d92ac03f650c1db5f94b041ac1b0a84bcc03fa4cc152fea8f93b059f0ad84dd798036dd4014790fed758045ff5faa1a81001923060ddaed58819ba0e50bd6b24b8065a50adbd5da518c014c8481479463134063c95acac8be98bca0019230648418354b83b00e30bb6b04b60659d0a41dc18ff063ec03fb2d8167b6f2766060d959558d1dce9420cff0c3294bb3e42be2b95231383e66317f47f64e72f8131285a0ef405623a4564476060cd2d99e818355aa3ab5ae2203b10fe6ac0018fe6fe0678558c3802e1ab418324b5764060d043ba32a3b0732061c12c52b4f8824f5 0x10628549018a30c187f061f423ff4a7068d168018753e501b9dec99d50a5afc193200196b0689819e812d4f0125061fd489b9818a127b07f33a06200fe94304b8828db4a43a92723aa00e9424040065a81a23065a04a8488182406098187c4ff64dd018363376f74fd066b91c02f819660fb7ae062c0bdd7e57bd38d2e53915fd4fc4061b99ec1870061e81868064b05e189f6a3e4ec10614ba4f64f436800db75205cb01887c4780cc018c00659418794fc371060ccbd17b0cb0014c85812e81260fe6f34f9066a91b0193e0b97367aa062b07fc2d819a2393bc03b6a041c5db83a0457a000c5434047f4d9c7f8d90342466666483ba42a059c405e6061cd3d9cc5e945c05ec2c19c19b16a10941a85dc0064f84803e1bb53cc19a4466061c93d5bd9cc1e901874062991f8de01e1c90406390cfcb845e9fc19959ac5e4cc58e46dd1bc0064f419f8061c53d0e369060acfbccb03fc3ddbb13c819a34654e26f572f7a3061cc18bd76d15dc418af4f03304ec421181c51f4ddc8881dd47230ad07d00fd933071d364ec108af8ba9fb58905dc5d9fdd9a11b18d80064e8186e0fc0f46e94f13ec76e062b13b53a4d980194c8410609d3b8197f46172b061bc18b94732a77654af3740ea3766206387f54ab0019384f5768061b03e83c9b9d3bc93ea76c062a93ad39cff1bc0df8ed0d9018264ed) (cond (Nat.blt j 19) 0x107b0619405027bc0019a516713f4d39818b973d3eb421065fd40b47777eb57c0ded41a4ca5e942d81963064d8187337e2e13340f76b60679c6d83add4e010019a30649c18b757a45eec193816513d4e473b3e93ff065f520b2732538067a52adfa418eb23e3c3b0b0b437b5701fc1fa28186306184183f4fe5ba0ba3218040298c9c16ae33b083cc2bdac92888a14c018fd0019a0065a9ef8180f16213a72f535067992a018b47e6063a019e206a063e3176e1281226843b92b05abd7c48ef17690e813a021a818e1086813370c76318044e1ea40063f8197a063888d44f04d1ca54bc19e04a2212ec18ae5711838cdc87cc1974242a42ac19647b2064bc029d90415667313bf3f576b7bf63e4af13232c063ac3ae1960136b86ba43a044d10caa42c1001975101d0c913b04dc4bc34b6062a5cb4eecfc4198e5c39d8e03add4601066d80092ccfc1ce5cdcbd9763c300068b44d13dc18a672a062a060cd8420a64b23ac2370ac0695b1642c93a571610021419ee0629debde9cba42a8d9d54e8001972068ac18f4104c8398196e0629149dbadd8818a63fe5b30723ff0700b93794aa5f342d064f83c7d943a045b93adfcc182d4284270760018f2068a4197006289ba418a4081c04c0390196c5253fc3fd06e0b73774a842b064f1d817c5ed09bd8a4186a0614a04272e62634ea639060b00 0x176512f3b000191f8deec19671aa1be4ec157d00189c069c81963064fc0371d8413abed7f96b04f943b5d520119ed82d50c60101d06aa595d6ac193a3bd063d819207ae063d019b27a800dca81041aa462c56d281937b5ca84a0441253a542e3e012fb5c864a050e9d8018ef37ac86d93b05aa4049461bf01af4066cc19a736943937965a432a04e8c18e86f5431a90b05af97b0e86a13e4ec176da32a055b8193901306298f064c018f67a4063a819a877e6f7573065813b824260fd0668853746f100c390489622069e84944982a17a1ce17eadf68ca813711f20edb75804024f066c8de996a4c281265060bd7d801018fe00506794037254c100a73200973300873c00776e0067a70057fa004066c400c19b700fed93040066c819ac06399fe1da85d05b0184384a06af418b86e5065d89063903981a430a30e3065f019701f93620619bfa4c42416be5e85be36b560237064b40066c81a6b069b419b017216a1c80638839019c02550dc1062e4df818b5065cc18e37f56e2066a5e0be125066b42c1598eec187d33e6606704e43ee062bc1a0036994815b50680a87720bf13253d0d64328075baa1281064a210ea42c12316fa3650026418be5615ef7c6c10f018b6001a66069915998062f5581fbc40095433050d97b4bd50dc2a0cb06bdea81e0aa598c1ec029909414606b427c6a4672))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x57dc0069b42a02d02c02b81977142e10ca014a6596b8182419ddc8065f17ed8ece9118c2e90ca011a606085eb08f6e368ca81062667773065894a0e001a695fe0ac0b00a40a70aa0650659c1a257fb075065cd28d35ab75ca84a04d06080037250c177200a8431042d1ff1ecc1a2e422b75c94b0419755f443c2019617d9d1d72e128165ba32a057d03b6d96013bfb64d93b050b5d72d9281cbda86a04007f64a932a05ba13ec19a7510a4007f5f10a3767064e9b95d720ca8175ca32a04193200dc8350403728c41635001e81aec06ba81e01a395ec07e7ef065853481a6f3fe064dc28419397627fd7f97f566e0668578018108c037298c1c8da65a043698ca01443214ca0100a64310418f8008543105f9c406586df2996810b7542804fadaf100649d8b0007107506c2c18f47393a71ba154e1aec1926064a98ad8f6d768ca8154ba32a043b6d5201001b41941c418fe063f1ccc5eae3690a815ba0cb8428047eae1364ec1738061bc006706d3765687e863d5af538001b0192f7bd065a500ceb018eb06bdc19bb0da6528049a84d56b5f890f81876771001ab65b80688818418bd06606a0659cfa81923064b5eec1921066fded4f72e06c99ab1af1ae818fb063fc18b362000f963505100dba3305d768ca812286175225a7065884578341b935a1065b140def06b5c764a040438 (cond (Nat.blt j 22) 0x16dd12c12912864481fe81939064bc0150c181007543104192566c00dba6304998286e369968106cbee1b64ac1b86d93b04036dd841086321804394399d7698e81fea6329058caa42c13287bf7ad243add5201b75c93b0419e86690cb85480552188681548320a050c2e0f64ac175cb83a0400f02003b6dc81b7ea65a06dd364ec15250b7410804193800306ab403724cc10020f2062b40083ad3a000ec06aac19630e80f07b430ec5b9819af6aa00dca33047066e2df28ca810db721804353b066a9aa42dd4ca0162e5e30039c3ac1a627ef063a1e958b436994e01003842158c58cc4bd4b01b616e10668819ec5ef4fe003803902f03a1eb043a90669da898065fc32e0ca01272b8d943a05eb018bf003941a7e067e98cc2e43842fc197c068e81830060d819a8601e81e41ab6067a818d0181b391bf060eb21b652c118b069950e59066b490eb7e40c862180427274bb067980067dc2d82f81a7b0e20b906694d060dc2d90ca01060c9406cd41d9f065e01a36060b01d41ab206799db6a12811d0d55066a55ac6eae1b652c10698040e67bf0cb621805e88196f065cd9d1a9adb68ca8151500a658432a04eb0f9c0069cc19ef0ae0b606cb8e8ee17652c1060c0c064e019367bf068a832e14a010bfb76c94b04506680ea000b20b606b5019794a964342b064d5ef01b3f1aa0638436990a01 0x41c8d068e418326f800a4325045005881ec5a01f41fc5a81ac1a418264f5395f8193d063b41c08e51e81a3746a2bf5362be2bd001b2507a16916707e07c16816116d675763062f908dabc194c06f53a068d81b40298c8c16f475ba43a040290c9c1060b074f13a0064e418e90f3235069b43f53b8addad032e10601070008641204206e066dc19757e2060f15e00078548321a05060c8281575001c41d44fc5904e01981a2d73a062d418bb6f44f46354fb32743473e4350a6470060c17d41971b84d92b04007213907313d6b013e162064859a9ce15bd9c81b6567a1271330b754080418b86322c74e50086325041a635ef066ec182c066841a6d4b7065b49e9a801a3bb5c763a044943fd3dad7210e81c84d92b05fc5ffc19e276da42a05ac8006bd81ac1b019ae13613713b62c0649198dcc55a018ac67d0bf06cf99cc1a79101a3667b069a17d8ef96badf6992812fd7343235b17fc066fedf690a816af004e01a44cda999a002d50d0162863f72d062a2d7299281b5c863a04be01c9cbc006bbc4d01944bc4c1a898f019376646760b806cdd9b0a064cc192f0608802d50c41068d819602064e500b7542055859c8372d52017e906992d7298e814b4337b4c863a05fb46d18e401286c4a5d7c4a819311018fd1f90cb864804192c068c0f6f927a067d92c49f8182f27d27c001ae4123)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1067b801bc1b41b77f2061f018623a6068bc2ead5364ac14eb0edb538054914ee08681006f01b771b772a1b86c19a106afc197d6fe16006efdbd0196f62c1d8c42dd4c60100b75340402dd4c816f906880183b4a60dcb538042dcc420106898e802885f88f03061941875001b6e06dc46d86a86c46c8193f54e065ec1ab953a7f60658419776f80af13a0ae160766566069fd5b4de4029909c1061ccbb8da43a0440f637d4e0452852957e02e1086015f9842a90b0401ad1b11a5070a48c91fd39c8d5becfacdd832e0c60100863120445f3631920b04c6108281066e81ac06fa372060b88c419fb006ac699be469c3065c01aae52f7eb064d8196c185067e8222c4e1248c1bd45d8dc17bcdc401aa17e1a51a6006532304196e06ab14b5fa41934065a83acdc86476631a90b057b001a217b00a6430057bd0ea486810b86318042190c6010e5005d81b3a06cf42c82cc5f45e42c46885f9bc1b904980329948106a881e4af83e41e8369946010da6508041ba26b76a76af7755ac06c0b854080525b40c63218042d8c8601c6da83a04e063c99b00190c8c100c6434071b6a128152f245a53e41aa56b8069cdb1c306486db690e811b32e52b17eb060ac19e66c017600a84230436908601060a1ba8abbe50c82412e1005b85c81834067dc46e8c6da43a0401700a107d16c0639d985d9818e1 0x17f16f20eb1e61e75b80e41231f2071a4f91fed9bc1972101ba606df996a48281531068b4ce839018b4007e9db47d87cc4bc7fc4c03070fc197a06789bc1c9dcbc19ea065b1fd56983a5fe5cdc197062c1611e406a901bff4bc66c068f82c0ce47c01873062cc1a6e0e3081b2c73f06be87943896d801f96ad6713e7675001bb576b12e12c1f41f81f91f11fd07081cfdcd43d46cc6883d81a7c4aa07c066f8183d00853210419e107406bfd680c4dbb579c210c8601065c86b8873b6706f20edb74805fa1799d2e14e8174b863a04ffdbfdd8818b606cc42c0463c831a90b041c01a15218c6810fc6260688c18e8007a418773bb069903bc006ebdd887bc7d04947c1cd81cc1834066e41af710b5be06c578066d45e45e01b2706af6d3214e810e5b4ca63a045f0fe58062c019c006eb07b41ba91e81f1066c869c1a70175069f818b3069d9d9c036e90c153ba42a052b5da42a04ccd4801ab7178563060e1d7690a81a86f94b043b5d4e01725001ba51ea069060a81975066adcb05b850770ba4218040369910177000a6423041ab04b417134006df81ba17341e11e21ba1e672816b066d499019419ab06ba419a717c069951cc5a82f8196f2c1c3a5a50b7543805aa18f05bc021508415a23ad06ab41b244f60cb54380552e98a810628036261ad068b41a2b3c2e190e0172b3fb481fc18b7) (cond (Nat.blt j 26) 0x123923619ab0be8a67e067b46d5ae54c1bb86b1fc06901b2b5f96f67ea6ed7f607a0cb6538041b7f00a842705fb09d818fc0edb638043f58ee086814785a4001bf6248c48d48f4d239399e419e83b71a51b00dad069dfac1b260ac0ab538421a054b5084023b3c8dcafc1a720da643805df0022d2312397a72853d9d419e43b31a106aa01a66062d418b900942030456ec2f300dc86705a85f84284ff2df194e817a006bfc02302352c19ea061a5ddc5b0022c146067b5fa19f81b722ec062c80145919a401c58dc8c01c1b7500606ebc0141ca9004072a800c1cab002072b0022522313c13a1ff22222622b341c737fb6795b56fc065f1385cccfb83065e16c8182576316d201b3806bd07387f1eed7893ed3f14dcec42069e81a380628418fb06ed0022422122222a22513b1392261fe316d1382e1764ec1181af2677065e9cc41c717f96fa3ec0608c197676106cd85307e96c1ee57813e53e8ebc5ad4d5ec42fc995fd594ea42c10e66b906ec4014c4001518320a05012c077007fc4d48804d81a781fd2212251fc1d9cc1976081aee7ad6e05af72d6327f56f60639c1aaa0b777b0bb0ed1f6007f87f04d07fc4d48808901bbf196b9cb0197173c7346726317f46f576406bfc4063981aa90b677ab5ca43a04037290c1007e44b87e07ec4c87f07f4885dbc35ab729065b9ce5d841afc731 0x400c22d18c011b06084010aa93b8da52a040102a9da0010aac952a940a0400caa41865004070dc0101bed004065d0010a94e4a100307a063a800caac1aa40022aa068d40341dd92a0060c58ee90a8106a0806ca9c9ed714b07d27f501833067222060edcec02194c817f046b1ee065f90c48dee3650a817fb06ca800ca9019b600427f064f401110ba54180400c1d9b8c00c9e1fcc009f980081b6600806c2747ea270381c86b53060c1cc0cdc19821be0609818e806710006b1c9cdfa41c2f27b3c6b01c49c06ad2060bccd819403b65141068941a7306bf418b60b7321804192df254e81c65d42b040254c9c106fdc193e0027e323a002274066880101be600506ad40149b4193300406bec00c1afc002074a00072e41c267bb799749941809849a49b418daa4025909c1067dc6fdcbc19a650015084817a306fb08c0f6b50edf2a1a811bf7fe0b16fe0b4164063e01ae1064a1eb16ac6840549849a5c609908f5a45a9419f43e31b172c6be7f96200928d0b849ce01a260268509919709948fc98db72b6bd7f86a4067cc1b317f00a024192473d0edb73805adddd862dac4bfcf5385ad7b10b50ab73b821a0490a6fea8429043b2d4e014ea190b72faa1a813fb6bc1bd009881bfb393512448f48e9823e)))))

theorem ok : empty (outer blk 27 700 28 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 27 700 28 CC8.ok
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
