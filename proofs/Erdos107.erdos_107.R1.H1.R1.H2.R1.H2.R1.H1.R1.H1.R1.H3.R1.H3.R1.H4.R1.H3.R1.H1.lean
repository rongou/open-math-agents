import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,false),(3567,false)],[(3038,false)],[(2237,false)],[(1694,false),(581,false)],[(1694,false)],[(2749,true)],[(1400,true)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100700edc9104007500feb950407c03f6e54101d3003b6e541001bc03b2e5c100500edc8104007000fdb8504006e1003b6e141001b000002fc100edb8304006900dcb870401c19001d900707b0060a70050a80051c010c003340081cc0782ac036ea10101c00dba8104079a00db98404070032e6101001b402ea6101001d402ea1cc1002b003a61d41002a803261d41002a002a61c41002ac03fa5941002a403b259c10029c03b25881002a029403ae58810029802ea58c100000033c100db8650402c1f803a6184100907f00b9865040241f402e5d941002980321d8c10029002a1d841002881bc0261d941002801b40261d8c101e00dba5404070036e948100a00ba853040000003f0402a6158100800db754040400321d48100e1402e1d5010022402c000027c100b87520402002a1d40100500a865004007800b7650040076000010f04021d94010000003fc100dba420404403a5914100f00e96430404002e5910101900876430400680076542040000001f040261cd4100400e963504000000ef0403a58cc10000001bc100b963404028021d8cc1019007653204018021d89410150076522040000000f04021d84c101000765120404c024c854101100732110403c018c854100d00632130402c010c84c10090043211040000002f0401d940810040032105040000008f0400c840c1 0x1275e632109040273c63210904027107b653210904026ff43210904026de43210904026bc432109040269943210904026764321090401ef0fdba580401e00fdb7580401be0dcb7580401390fda7580401370dca7580401351e50dba7580401e00fd87580401be0ec87580401bc0dc87580401ba1b10fb8758040084dc01b71ae0cb87580401aa0fdb6580401a80dcb6580401250dca6580401231b20dba6580401ac0fd86580401aa0dc86580401ac0fdba480401aa0dba54804013f0b98548040086c001a20f90a875480401a30fdba38040086e8017d0f40a8753804017e0dba4380401350b974380400e80a9743804016c0b874380400ea0a874380400e10a964380400e70a854380401700fdba2804016e0dba528040086a401680bf0a875280401690dba4280401310a984280401390b874280400b70a874280400ae0a964280400ae0a954280400b20a8542804013b0dba3280400f20b9732804012b0b873280400a90a873280401680b9632804007e0a963280400a40a85328040085bc01290a00a875180400fe0b8741804007c0a8741804007a0a873180400710a963180401220dba2180400f40b872180400720a872180400710a85218040085a800f606d0a875080400f70dba4080400690a874080400600a96408040782a58c201001902a148201003b40372e981003ac0372e8c1) (cond (Nat.blt j 3) 0x4cffa61cc64100cf7261cc64100d83fa58c64100bafa618c64100da8cde61d8c64100ceba590c64100ccfa61c86410039bb718864100cd3fa58864100affa618864100af72618864100cf0ca661d88641006c3a5d48641006b7f9948641006acca3a594864100c8661d0864100c93a5908641005af9950864100d93fa4c864100d8bb24c864100d83a60c864100cfb260c864100cf0bce61cc864100cebf98c864100ce3b18c864100cd8bcba58c864100cd09f6618c864100cc8bf21d8c864100cc04ee5d4c864100cbbb10c864100cb3a10c864100caa5d0c864100ca3d90c864100c9b990c864100c93190c864100c8849d950c8641001b3b7258241009a7fa5d82410099fb25d824100b93b21d824100b88abfa61d824100b80ab7261d824100694ac3fa59424101eedc94090400b6cba74090401e1edb64090402a8fe96409040233e9864090402b227f98764090404bb724c241007a06dfb6e4c241009fbfa58c241008a7a618c24100aa09d661d8c241009ce61d0c241009dba590c241009d3fa58824100000017c1edc910904026ffe961090401f0fe861090401f8e9861090401f6c9861090402752629876109040265e964109040263e96310904023c987210904023fe9621090402a1fe3210904027ffc3210904027dec3210904027be9321090402799732109040277f632109040 (cond (Nat.blt j 4) 0x40220edca7690403fdfec97690403fb1fcedc9769040478fec87690404761f8edc8769040474461fe9876904047243f370ed9876904047043dfc9876904046e43bec987690402731eeedcb8490401ecedc96490401eaedc86490403b936fedb864904036dedb764904023ecba76490403e1fe976490403bfec9764904043c362ed8764904043aec87649040438425e987649040436423c98764904023b1b6edcb8390401b4edc96390401b2edc86390403a1337edb8639040335edb7639040226cba76390403a9fe976390403a7ec9763904042432aed87639040422ec876390404203ede9876390403fe3ebc98763904017eedc9439040334323edb943904036b321edb84390402ffedb74390403e1e9874390403bfc987439040172edc64390402f7edb64390401fbcba64390403bcfe9643904033dfe864390402eced86439040363e9864390403e23af98764390402e6ed854390401f93b0e9654390403bc3a9e9876290401f6c9754290401bf13aedcb819040138edc9619040136edc86190403252bbedb86190402b9edb761904032ffe9761904032dec976190403aa2b0ed876190403a8ec876190403a6373e9876190403a4371c987619040124edc941904036de98741904036bc98741904036efe964190402f9e98641904037836598764190400f8edc93190402ae27dedb9319040 0x1015fe61f8cac100eb2e9f0cac1015ee61f0cac10158296e1ca81014fa92e1ca81015f4e929ee58a81015ee96e58a81015e692e58a81015dd52e58a81015d54ee58a8100dea9ee18a8100de29ee0ca810129d52a58a81012950ea58a8100ec9d5258ac1015d15861da4cac1014fe1d24cac100eb1d524cac1014ee1e50ca81013ae1a50ca8100ead4dd90a8100e9151d8ca8100dd6e9b246c1015921db246c1014dd4ae58681015d90caa06c1011ad0aa58681011a55c8caa58681015c0caa18681015b8ca9d8681015b0ca99068100ea9d4a586c1015a1cca586c1015990ca586c1014b93ee1da506c100e89d4a506c101581cca506c1014a13d61da4c6c1013ce1ca4c6c10128e18a4c6c100de1d4a4c6c100cf1509d86c1014d0cfd4c9d86c1014c90c9d86c100dc149d90681014b8c9d9068100db149d8c68100da949d0c68100cb951d8868101498cc14c9906c100ca55098c6c100d854990c681012fd0ae5828100fd486a58281013f0c86582c10118e186502c1013892be1da4c2c1013812b61da442c1013d0c86182c100bf54c9d82c100cc1485d82c1013b8c85d82c100cb1485d02c100ca949d9028100ca149d8c28100bb151d8428100c9149d8428100c85485902c101380c85902c100bf54858c2c100b85509842c100b914c9842c1012e0c85042c100a9c88bb72e1a41))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x10199f25ff9ac101b9361ff9ac101b89abe61ff9ac101987a5ff1ac10138ae3f71a81017bb6a3b1ac10178f6dfb1ac1012d2e9fb1ac101ad96f361fb1ac101ad1a8661fb1ac101896e3725a810178aa3725a81012aae9f25ac1012a2e9f21ac1010b372f996c1010ab72b996c1016bf6fb21681016b76fa61681016af6fb1d681016a76fa5d681018ed69f6fa1d681008af2f661681018deeb21d681019aba5bf12c10198e61fb12c100fdb72b992c100fd3727992c1018f661f992c1015df6fa5d281007ef2b661281007e69766128101192e9f252c1011d6e9b252c1019921db252c1018be61f192c1011f1d7259281010ea9dae52c1010e29dae12c1017ba96e1d281018b55baa2e59281018ad0ca9ee59281018a696e59281010ba9ee192810188ba5bf8ec101883a5bf0ec1017fba5bd0ec1017de61fb0ec1017ea593b0ec1015e54bf6e398ec1014ab61f98ec1017be61f98ec1017b661f90ec10149f6db90ec1015ee61b90ec1010e97b259790ec1017aa5b990e8101096e9b24ec1017d21db24ec100fbae9f18ec1016f661f18ec1016ee61f10ec100fee992e4ec1016fd482a2e58e81016f4f929ee58e81016ee96e58e81016e692e58e81016dd52e58e8100ef29ee18e8100eea9ee10e8100ee29ed90e810139d52a58e81016961d258ec100fc9d5258ec1016d16861da50ec1 0x124a804b179005a95af56c7c3f72ea016a43662fa0aa64fd0d889f0e0fe25e8d1f10ea96e18e81a4b862a0696e18a8106515706827727d0cb542804ff152e18e81601d01cf990c82412781245bc012c4aed4d17f85c405a06f033a372458848a8b00986370539d0945d519c9ec906253a06e3ad0700a864280429508601421630b0403e726f5fe33536d00985350661790ec1461a4b832a0696e0ca81188842e18ca015eb4be3fc338e98543904ad49c4329482015d4bc18c190e8a97219281015c8ef89997d661798ec132b00ba8610518948c290842014898499d790f9e15258ec1985e64b042a190e0175c46e00bad4b838cb9c61403f725010fdc988043f66160144052a0bf2e300fdc84054d4eb88e97a4288cd03f7216015742bd85c973a04921cfd0d8fc85c2eb258e81ba5c62b04294c820146937d732960b056f44b93ceeb25d6811fd0a52108040156f8284bf4000dc965043f718e0107e42a0a763280405273a022c5bb0742ee32653a985c43b0661718ec14261e05abc98543906617192c100ec645050b41d90ca010a5432804cf4cce96e192810640149b72ffa6c1018e189fb6ff26c1018db6ffb2681019b76ffb2281019af6ff72281019a76ffa62810189b6bfa6281019976ff26281013dd1cb72fa62c1018932eba62c1018fd7d76fb26281018f76e3f9ac1019a765ff9ac1) (cond (Nat.blt j 8) 0x12ad6a40eb0ae1e30b86428055a81b429cc4200a66b61ba2662620dcba58057904856a059725bf8ec10055ea0045fc0045e40035f80026e00020fc0ec378001c42001a9afced8da83e94a0fa819818418843320786750e00a37b536c5604e0217630a049b4329c860101bf17d4f06d0676bc06379f0cba548043d8f990a9180d982950b802ea04c107621080529099952a18a8105421080513032e90a010cba43804029d080142a761a050aa1868127d2ccfd5911c47f552a18e8144150c8201327610a0405e772d7d933907807c2403a191410039d0c4cdcfcc69424e72bb1675ff00398ed8cd8f0ca432804f8692e18e81631468427631a0406126a7389284f83016fd745a98d2090e13793310703650ae101d12ecccd0dc7cc62b9016f9641a94c1c80e037833006f364164181d90c2010a76438041c7a610c24132f4331ef0ca732804ad005b944b6a01c032e94810fdca5804ca41a02e5ab0f952e5a1770a7432807f99086413b30e3cad874a0405b32c50b53ff2a736d6e63250640ad32f3716a051eb929d34653489cf1c1cc607643f2ab46b42b0680a42828d1111b42f72b65d681cbd975a046387473063016c0800fdcb4042c4db4c8504a33693dea9184b0722a74270a03fb2a3241bc180190607f3488c29c8420143a0ca53280429cca43d43dca0fdca48049fa9321ca817403f6 (cond (Nat.blt j 9) 0x10eeb258a811e26231801868c183d62a2fb6bb3b25b90ec13e263773216b859432a050afb250c2410a7621805b018bdbed0d058859d8d406b562e6fa62c3bf5b75b30bc0fe9858046e8584717c001f01f5d061e4187b0750602337662c1870567006320504ef17e402590d410096430040190c0815b1ec9640904025900c15ab0dc962804010c40415a34d7b1980d9e1f250e816e701d91ff9cf096ec060ad7e040076431051c8180f132168a7dc96a058c80761182060a17d4b98186e5e9244dc501ee41bc025d8dc15f56e36215ffc87e43b048ad8e0b01cf41a01b003b2e1c13fb1d8d82dd8c60120a83fa50c241001908590c2810a30b7621807b2dd9241001911916ab73fa6281318b9bbc9c87e32b0465e101e060061060fd5a4fcc2e4dcdae9ad9fedfe56e88ad7997d04a1700cb86104ff02a18c6012465c3fb2ea011ee1f47274345a43071786ea2765bd47727f8ec1dc8fe6b061f24ca816260043ec56236c6af2245ed1211fa5bd4240b22bc6a76b30fa0f6176317d472766e61ea1f0432c9643090485d0c281018f14fcda5ab08857a90842bcae4029d50410b2079421760b050ad9e8013223b2590e41ec96309042d87a00190c0c10a543080401429daa1fa54dccfdaf43f44bceac03f98d410dc9858056b26178cac100a3bd53333d6a01f55be0f24311eb5ae3f50a3 0x13179418b36a01c5dc18f9674523104cdd8949d3cc7e41a81b02faeb2596810e80e976317701ac970b96f91e12978c18b167e145d53e58ddd885d800f463a1750a76428042dd90a014b60c2e400f50f10f436b37736f15b809942cc2e12dfb2dd8e413952dd8a8114016f12a63401b84dccdad2f52e47bc1892d42d06ac00ef0f06e00b067f76b7692f832467b67967d0dcb5480470fdb548048d08e05e46c47b050ac0dc85480721798ec1742bc6997c325f98ec13fd73c017b053fc73b002a46dc6f403fb2581106882af2fa5d6815e9e97f63b04fe1cdc05e9c97f63b04fd9cd400e20a306384b2730bb67e1bf1b31b70fecb5805fcc57682f2fe63109042d50ca011f21f98ec15e57343f1002f49b82d8182a062f018765a86372785fc66363d334091f8d80380476a141f4026d060a5529d8a815036d50a014a3b5c874a0402c021d0cc15fc2ea4aa061c18f4cb830076432041c499570082e8061b98eccb81d834b65f46ff26a1330a742180400b46a44bc2e657e4ac1b21a807267166f67f26aa5b764a07b21d0e410a0470b7dc96a0403b2e14116c073001bd3159a12b43c8029d91815be2621ea3e24ae27007c73c458c43fb26201985c32b0403c1ac18a935c9018636246303211003fb250126863b0ed17122c4322829d8c6010632bf20029c84186062d2fe17c2db8998ee97252c1)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x428c1a152e0ca81005b889459cbfc8dcddce8c284ae6d7258e810db532804077016b1db9c1930007621205ba1ec819018c9a4196907006e0677b455b91aa560096327041e52b05b1652c10798c805894a8395fc8869d828121a630a051c0cf1a8803e15cac5401f09ffcd3226e701f8c59019347e97f139e7498c1a9bf819610658c018c8041006310105a85aadac1ef0e94fc5bb177b2ec9f63b05fa85fec96090519449eeb24ca8172913814bc062282ac368341cad724ca8101ef04f4192d7e27e01871f487c963a044d5c98bb403fb21411b8e87f63b04b2a720073e7b81397bc00742110401d4844177f450236064d9d6d400965450419330bc7f0063bffb258e416bb0dc965804eaca4f71c4b4b946c4ebc9fc36d48601119f16f105d8828142b0a54108040130379b5c962a0418804ef3690a7620804029c84816757b50a8004ad09d8c2813ad1e70a5420804488b8006334f543b77e3236b67a22e56676aa12b3657b300192634b11facc2266324f452043a76f77d0f43226b53aa1e81a42be6e30feba58047ec8e4b9ffb18c2416a91283627b0014b5494b9c9fec3109041839222964c31b053ec01d904817a201ff9b9802a1d08100ba74304acd3d53cd3fc7cdaf000dadc584ac93f8b8199003fb25416a00e61fb3397a701c85ad5a0e7084fc00fb6eb0bb0c2e5b99ad196fb1e3 0x10e5115e46bc03259141606d0a9db649ef25bf92c14232b777a006f46edc1b81be060ccea18d819692fa1b61a1149e4ff0b232662ecb643904bd48a0a90029cc901495a7c943a055006dd2b92a92c1ccfb2d9064163b0a7310804f9801b7553b41872007640204186b4381bf061b59b819610658d62762ac2aa1741397777a87737717a12e600ec64704627c6375b1a5b642a049bf261486414a9852931b04ac21d324ec117f62516100e1b000763220418240076324046d49b81d8c82010609bb10c8241e94320904e9c4e0aa462663efa5b632a07b2588641375139fe4320907727f92c1018e91ea14a506c1ec96319057b01c001a377329ee4611ce9ce1cd93acdcdbe824757f837f36d2a12771611260a773e76e1301370f41660aa1250ff7fa0037393b815ae94d13889d82dd8ca0173e52701ea431c01950c412662675330bd27d0a301dd857b4064a5ac92f9fdc19366bc33c72372f3f426508643280548489821371353f93b3060a45fc00fc0a8621804c9cfe55ac0065e01fc1f41e81d9f8c1cc23ac064c9ae1bfc7dcfc839800638c18e17b817807e0720712774e7062a9cc9ca019777e051bd0193d3c018840c16e54267e735ff9fc42e1c84cf170af298009760304026180c1721960b051e51dd294585284025d4941009742505fecaf4bbd40600db4218045aad725ca81471321) (cond (Nat.blt j 13) 0x107346a27a6ae0658418dce000a32242212224a722e6bd07822c0a52e5079061f833611fd0724696ad1291e81e1ecb640904184022257f1f11a007b4671fb7be5ab2fb2ea06507c00280888d074061dd2908ac288b881d81d4187b4f64f267e009631504d2f72f51bf1a4009641105f85fc9ef5eedfad8e8cc05066b419ab6b806c00764200418660cb981d41c01d06b018ba3fb66753b2fd1afec9610904067f4f35f506d2fb6711eb1ad001e9dd59e0894186906194ecbb19086410f22e02f90ff07887c964a0617259281061803fb216011fb21cc641001d07d41a0186b4781ff2b606a061bd5b0cb19b884d3a99d1dbc0258c4c1278799ac193072742326418ea48e001d0c4c15ea054310804183a427310a043a6952e4ec11e97ac32d3e906e20afc0064e818fb299c8b4e6060dd798006d3253018418644711f80621f62af063061a082aa00a542404306090ad44e00190c9813bf3592eb0623e9007acc888ec43a03a222f1e47a75e2328060cc03258cc1223068fec631904ae00067064cca90214842016fe2fe063cc025d91c167fe974219046f4182d064856f178864c18fb7a110ad3fb190241001896060e51987b571eb2a460183d061ecf4fa67c061e4187f38be8ce16e84063e4b88032590c13bf6b52aa2266655e9fec6439052e0de8ac09f418fd77d3d6f807d9ac18363ab53d (cond (Nat.blt j 14) 0x10689dcb5cad1948b4183a003b01a3b5344e42750018ea066d49a49b03ac1858e5bb41a2d063981a255dc85e59b66d6f562f00986430418b51c183700dc9840589588edf2192810d0805c514b02f456616165552c5323b420c0db74280589c02676e8062909814a98c68162743b2daed4a4026539a5cf519998c8d9018bf066a98b90f0cd84c7fb24c641fec763904fb81ad498eb018ab0818a023c21890006380384989494d6eb50c6636f762f3616276e33f916a292a4bb54fdd0a4c6c11391a8b5c974a0509d8428115eb53a00060dc8f82f5bcc02e9d841294a9d86810dcb528041878b5c964a04588684372e92015364a02e40018b60b734a0076434046638062857e8019484416bf6b7062c019ef060d5fd1fc91f57d4fb4b854cc4b86fe93109053e13f94add868137f0fdb5280402330608c7117fccc57dd7f5accc9c7c44ddfc1fb9ff97c57ed0a44f8684691bc47d84fcbb44a93ed098c4281ec93109040065e88c17f0cb91997e86638066ed4bbfa50c641ec94319047b0ed1fe400ab062982b422e852131aa56fd6ccc85fa800aa065d88ad6912b88d4bb018a57c500976430418743bf3e1580190c8412227e526d3662e62fe00dc98605a95fd098418706211783272f90f4001e8187d07c10c996f109130df8cbf18a0de8bbff10c8241002901e48b423246b25ba4a822f6be 0x429d042010dc940325d1415b4063d0078419eeded418f937dec87419053a0ed0187f01970f84adc31af4773264f5064a853ab479061f8ecd8c520dc974804901a4f536c0dc975804192d6fe5aa01561d4733224f10649818aa2d394290c82014700a8432804ac4372612011a83ba6fe5a6064a4d9ce911c818773b4182fe10a586c1742961b0437210a01063c84e63b04ef1df804c86f9006310304b9c3fc192b0e000b48638ecc6844b4aa418f60638418b356142a731a05498eb3f2584241fec961904e89bd02f15f01927063fcb8ccf4b880292c40252c80201968007069ac01819a300a96340401018b4009653504019cdc019dc8015dcc011dd000c1a76002069dc05fb063f01dd9bd9b4e853060f8dddebc207b16f061b85b99acdcc02a1120065f8800ba9330510628534f70752796611e62aa66b060f0dd52dc0250c8c1720063e58e19b90902990ca0167fbac964a0418bf42a931a050a98c6816f0470009e83e4b061ecd4f106f27363b1e02a400a762404b95990dd8e0b5210805994ddd8f52bc1a397b56ef0094303054e94f0a9418b9bac974a056062f85061881860b5c872a04c6301b5664bac864a044e8fe59dc2990c2010019d8f43060b8d9d8fcdc52a418ec63b36313efec9439041e4fe19c9b003bc314cb01941a3162d2e5a5b932a0436e6009bc18d8ecdb58e418e8))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x154c963a0715398ec1dc9fe6b05ffc077a060c989b21f992c1065a400af0b40b31b43352bc314f08434069a5ff93a9a908e9aa1ef95f0f804060d17c01b0196e76a0628c4f81bd1e8fb836d50e0157f0fb0dcb538040069f42b0dd81d8fed59559c1d035fd00976130418a776e7666781e4002a94e4197e277854c63b051d001ad0a87756ab4b7217ec90658c0294c8816a05fc00a432604fd4edd4d57dc9cc197a471480064c02886a8294ac80325900100c65450418f55c7d9e7706a66a44b200c984504032611c10fec94804fcc193b6795f5194b40290c9010da432804ebf6bb252815ee0feda580419704a320fad19d4ac9a4007f1a007b0a07685ee065f59f0fb81aaa066d419630feda480491c025885415ac329570064814903694ca01daec65a076bb216817e500c854504efc18fe00032584c110007506a07273f06463316200a540205dc94a0196d32832903fb1842410618d0b03fa61201001b035ae728077430064810e9d8a81005c01ad98854a6335524064e40150c9013212fa0dc94e9c1d10b41960064c8bf8ca9d82815765fa060e8057b5819300790019d3f948818ee3a80019818c1a85ac1acfac9cc18b81b92e11650cb2f6377561854962b054c8d220063a9ca98e8f90ef16e0fc019677b222101d0640611b727147f0064307056903b590064101050c9842c1 (cond (Nat.blt j 17) 0x10b2004903fcafc63209052ed2cd1e52bf6ba5d2810a05aa068dc19e50ac3b2063dc00fc121067c16ac1cd0b8ba474e94b9008803ec48019a0064f56a14e01f43951a90b16a99b0ba019ef07242d193a12e001ff0fa0ff5353e45b3067a01b300b9432804546e0fec95804197d064e96954d41e838919d0a569d9a4b9419ec067a90aa55318ec14e4ec63209052cc00f90fa0f000c943505da486f71f3c94e63b04be41838061802a4c8201091c51a51f438c317c007d9bd0db01976064cd6f94b9088da42e001f50b800c9744057a82f4dfc00ee1f32fb00c9644054a01b2306da41870061b8186c753b07660662066a019a4060a93f029d08201471ec9420907b27d92c1c97e64b051802c4192b574a5b942a0509d0a82a18945c80061a1399dd801d9058106389ecd8a42991affb2506417aa0a8002f81a610bf06ad43903a0da95a402a591812f0064d4b0a943280402a50c01103b250e01061950065cc197f096062f1dec2805bc3a92ac5c0cfd326b56b12d7ef3ff516c400e33651e40dc943805ad4bc819ba63163306780197985c943a045ad2a3725886417771f75f15fbb5c943a0419b1bac973a04498ce57a5694ff00068c46f8cfc2e4d802f8b996064ad50dcba3804498cdd59558d3d5128c88bd5e858ad24cfa58a419ac2109d59dda4fa89c40372158133200ecb550437150a01 0x1fec940907fb25924173a2f02b01cb061d01a6153006df5ab0a81dc2d725ce811b00dbc429d842013fb7724a23e25ee0019e12671623e847267952b861a041a374a347e62c3e0005905809945941a621f04b785c963a0419a17664c8f97a98a91f928546b649dc9a9049c01631621362631dd85400643220419fa066bddd03448f1ad9ad01a390a73208051f8ddd89c8f0197e2254bb004ed1067e019ad0dc963804a941829068d8025904c16b2004e84ecef84e046ab068e8e067d4506ed8187700764300419f2365066a55907fcdac1ecba01a334fa6b03b6060b019355e22e24761e7327410a043e80138066b01aef2c19f20064312041bb2061cc19a6066dc1ba37fd6777f97f332c0b8643804032190c1114fc7e8b8c01d905014f4fec641904de8012c13412f7feec94109041a8a843d9297b259064106290196f326410a056dd1ac012b065f4ce01b615660687933f55e4067e427f866e4b00675c012a33706d81d49e67d45c8c5812bc23e14695e15b5066c4022e12912e3363dca91f01abd67c068ac43b943a0e07e00ab5e05b6066c01b385b40b00b20b4dae975a0424cb4e54b94a3011c41fc19b000498cccc72747906ae9584fc16fc19f453f0f1677c97421904a47456206be82a8700c64350569661318ec1067fc19ed3bb0b0636067ad6c029b6bb21281daec64a0610b186c1)) (cond (Nat.blt j 19) 0x1069f41a7b4bb5767a63343f30f4083d43d83dc3e018f601342f1ad00dc7540773fa5681dc7fe6b0655398ec1063c404295061a433c3706f406fc8197f06181dc2d7218e812bd0109ce1a54281a62a63511a106dd01a284206385640f47a82a0060f03c19c01a3e5bc6b6063b90c41a7700e6435044e55fc1a6ebac943a058e1b811a4017642430e063063a423fd105561069d018396b3001b6c2c5f5090e1a14231471b96285744bc1eb063d1bc18a81bec061a059c183a3e20648818ac061819b95b83c43c2d7219281005cc1b6a42117b245e8c06da03146dc18018e606888fe98caeb21ce81431069c04bdac41a2d060dc6b40285e4ffc5e8906ec418727a26fa4b86243f853ebac863a041a6e6b16b36bb5a30619c01c5e8ff45dce901901bf5062d9df8ca19f94e92d8fd98880101b7400576c00406af0011db800c1ae40027701f0005c059c5a01981a2d281b2c4f5235060f5eadb8c1a721d7ec19b24e50c2a0c82015018b86e847506190180de54b00170064601a29213cc18617a9068ac26e764196c005c05b45945c874f276e4e0117e01b620f2063068a9a06fac18ac7a82fe069a4369cca015edda7ec6b041d8016d16c26f162113bc18376bd060501a25060f5e9570689d2a40294c9014ab6e00659c010c40c14c8e01a64061a4016b3ed167741a24066e536ba069a502880a3 (cond (Nat.blt j 20) 0x1066e54881abb17d32a610a05dd5bbc19b50041e7063c800defc0081b79001c41b4606320b941b919878119c1c0795094dac196f063ac5e01ab60d4887bda947c90fce993f72eb98ec112e064b0006b101bc184606a2e34641be46506e1e34237f74a24b43eb063a418a906dc0da48a418f506a853fd7ec8b10a14b5a959b53bcdddcbc4a4212a12b12c12d064ac00694630cb88506e0601bd4641e24227f64a14b33ea062a08a01aa05fa52c063a01b6f063d13f88ada913b9cb81ab14ef06abd8dcf985a05956b064a4008b812b40086e47a00710070d4010c80c10877297a3066d001b743e0682bc1bc68e5d9897d17b823fc06599fc018a876c06f4f972e3019b5064902898981ab1001a350640661b61ba1bb2bb439067065646dd0f1ef6df258e8106f9d55ac1ff0639018aa6a07360aa4f7fe9410905cadbdc1bec3f77e17bf7bd3fe06ec036dcca012ff2ee46b066a520731ff001a3d068f8add0e418d5062438241c2e00a65410508c9ac029d90c14f27271433f5062941aa0069b51ec5c0192f5af066b019a47237256bf6ed6f10699c7f3a5fd92c10f55a02ea011064f52910c9d82c1069a81a68066ac187e16e010cdd42e3c1b643f83f100ca8610528418a24bf001a2942c60abd0c171aa431686bca5a11f863700ca761047cc1b44aced92e97993e18e0d88706e94186a6fa 0x400831fe6b70031fd50c1c93360020d39800c907e1bb00363500206ad800d91fd07b070a818ed0650ed0046018ba0037390030787e2002702c800d40679c00828818ad001be2191dcb4428441f116772076423d0c1ae162e4bc5f008cb01bc4dda81cc95800141be10ca3c7c01cd1098b41aad16676106b91cb57856f4197952253f064065bc1aa7062001be0111d41fd71ef41bf88ec595d89cb0ff1fd92ccca4182032a5e00022f34ff0032dae8010bc54b80111c48e400d1c04cc00c76b40020765bf011b479c1dd19836fc06af549027ee001c8794e2eb46c1e6181d91941a6d3b2476085fc1ab467f6fb06af01ab66214b15e50687274b00061e5341a01d418a0)))))

theorem ok : empty (outer blk 21 700 22 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 21 700 22 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v581 : CC8.value h 581 = h 2 4 5 := CC8.value_turn h 2 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1694 : CC8.value h 1694 = h 6 9 14 := CC8.value_turn h 6 9 14
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2237 : CC8.value h 2237 = h 8 11 13 := CC8.value_turn h 8 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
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
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v3567]
      cases h 11 13 14 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2237]
      cases h 8 11 13 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1694, v581]
      cases h 6 9 14 <;> cases h 2 4 5 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1694]
      cases h 6 9 14 <;> decide
    · revert c11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> decide
    · revert c12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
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
