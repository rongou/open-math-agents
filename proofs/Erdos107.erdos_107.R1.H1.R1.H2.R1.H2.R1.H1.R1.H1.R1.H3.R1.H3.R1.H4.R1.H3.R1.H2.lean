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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,false),(3567,false)],[(3038,false)],[(2237,false)],[(1694,false),(581,false)],[(1694,false)],[(2749,true)],[(1400,false)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4012c07651080401003fb704100000017c100edca504006900fdba404006700dcba604006500dcba30400c03b724410192803b6e541001b403b2e5c1001e003f6e141001d8400edb8504007400000bf0403b6e0c1001c40372e0810020680030690041800cd00248006a3c036ea101001a0036ea041001a003ee610100198190036e610100190032e61010000000fc100ba98404000000ff04036e9d01002a002ea1cc1002c803261cc100b00feb610400a700fe9650400a500ec9670400a300ec9620400630a100eb96204006107f00eb9600407c032e5901001ec03aa580101b00ba96304010036e19c100000033c100db8650400d400b9865040741dc0261d94100700e9855040140326154101a00a8751040601bc0261d54101606d009875304006400e965504006200e9653040000006f0402e59501001ac029d950101600b874204006000987450405c03a5914100000003c10087645040000010f04021d514101d00765460406c01d9510101900765420401002e1cd0100000027c100b87320402c0261cd410000003bc100e96350403401d94d8100b0076534040000001f040261c94100600765260401001d949010000000bc1007651204048024c8541010006321104038014c84c100c005321104028010c8541008004321304018010c84410040032105040000008f0400c840c1 (cond (Nat.blt j 2) 0x49e7b0c84241009dfa4c84241009d724c84241009ce60c84241009c7d8c84241009bf98c84241009b718c84241009afd4c84241009a794c842410099f14c842410099594c842410098fd0c842410098790c84241008ff10c84241008f650c84241008ed90c84241008e550c84241005a03f6e9e01005983f6e9a01005903f6e96010058836e99601006c03ee59601007e8329d9601004f03f6e9201004e836e9d201007843ee1d201006fc32e1d201004d036e95201004802a595201007b02dd95201007a829d95201004b03f6e8e01004a836e9ce01006c43ee1ce01006bc32e1ce01005d03ee58e010048836e94e01003b82a594e01006e82dd94e01006e029d94e01003e836e90e01003a42a1d0e01005982e590e01003882a590e01006b81d950e01003c036e9ca01005dc3ee1ca01005d432e1ca01003a836e94a01002d82a594a010068829d94a010039036e90a01005ac2e1d0a01002c42a1d0a01002b02a590a01005e01d950a01002e836e8ca01005842e1cca010029c2a1cca01004902e58ca01002802a58ca01005b01d94ca01002b836e9c601005a029d94601001e02a590601001d82a58c601005881d94c6010029036e88601001cc2a1c8601001b82a588601001f83f6e82010049432e1c201001ac2a1d0201004d01d950201004c81d94c201004c01d948201001802a584201 0x4036ce9643190402b42a5edb92190402f52a3edb821904036de98721904036bc987219040362fe962190402f1e9862190402efc9862190402f5e9852190402f3c98521904032833f9875219040336e96521904033b9874219040332e9642190402e198642190402e7985421904036d234edc321904036bfe93219040369ec93219040367e983219040365c9832190403633299873219040361fe6321904033fec6321904033d2fce96321904033bfe53219040339fc53219040337ec53219040335ea53219040333e9532190403312a9985321904032f2be875321904032df65321904032be653219040329c6532190403279653219040325fe43219040323fc43219040321ec432190402ffe9432190402fdc9432190402fb98432190402f9f6432190402f7e6432190402f5c6432190402f3f5432190402f1e5432190402efc5432190402ed654321904027a2b1e9875090402a8fe965090402a6fe964090402712ab987640904023be9854090402a0e9654090401e81b9edb93090402a3e98730904027afe96309040231e985309040276e965309040274e964309040279e987209040277c98720904026efe96209040225e98520904026ae965209040170edc3209040266fe961090401fde985109040262e965109040260e96410904023ee96310904027dfe3210904027bfc32109040)) (cond (Nat.blt j 4) 0x5287261d524100ecfb6d95241011dbfa59524101097a619524100debb72e0e4100de3b72d8e4100ddbb7258e4100fe4e9fb6e18e4100e97b6dd8e41010d51bf261d8e4100dbbb7254e4100eb8dffb6e54e4100fbcdf7b6e14e41010c3b21d4e41010b9197a61d4e41010b118f261d4e4100d8bb7194e4100dcfb6d94e41010dbfa594e4100f97a6194e4100f8f26194e4100ce3b7250e4100de0da7b6e50e4100ee4d9fb6e10e4100d97b6dd0e41010bfa61d0e41010b7261d0e4100cffb6d90e410108bfa590e4100ccbb6590e4100ebfa6190e4100fa508e61d90e4100ecfa6150e4100ec726150e4100f98ff661d50e4100fd3a5950e4100e8e61950e4100be3b72e0a4100decca7b6e18a4100c9fb6dd8a4100edcfc7a61d8a4100ed4fbf261d8a4100ed8fb7a61d4a4100ed0faf261d4a4100f8bfa594a4100dc7a6194a4100f97a61d0a4100f8f261d0a4100ea8f8661d50a4100b83b725864100d8cbc7b6e1864100bf8bbfb6e5464100cfcbb7b6e1464100e83b21d464100df8ed7a61d464100df0ecf261d464100eabfa59464100ce7a619464100e9bfa59064100dd0eae61d5064100e8ba595064100aa3b724c64100ba0ae7b6e4c64100ca4adfb6e0c64100e87a61cc64100acfb6d8c64100ddbfa58c64100d84dee61d8c64100cafa614c64100d80dde61d4c64100dbba594c641 (cond (Nat.blt j 5) 0x405b3879432a04053b869432a040561859432a040576758632a040574758432a0405b0437652a04056272b961a04056042b961a04053e5bd32b961a0404ba72a961a0404b852a961a0404b642a961a0404b45b532a961a0405b332a751a040560577875961b040527852961b0405ad832961b0405ab732961b0405a9532961b0405a7432961b0404f5862951b0405a3832951b040567872941b0404f7852941b0404ed865931b0404f3854931b0404e9862931b0404ef852931b04053b879431a040539879421a040571328651a04056f432751b04053a427651a04053856b327651a040569327541a040567432651b040565532641b040563532621b04046021a960a04053f321960b0404b5854920b040521879210a040539321750b040537321650b040535321640b040533321610b040531321540b0403f6edcb8690403f4edca8690403f2edca7690403f0edcb9590403eeedcb8590403ecedcb7590403eaedca75904047bfec97590404ae4e5fe987590404ac4e33eeed987590404aa4e1ec987590403e0edcb6590403beedc96590403bcedc865904043f3ededb86590403b8edcb9490403b6edcb8490403b4edc96490404373e5edb86490404754afe9876490404734adc9876490403ee3bfedb954904042f3bdedb85490403bbedb754904046eec8754904046c4a3e98754904046a 0x1018a17e76e7952c1019a57df6e3952c1017d76df952c101afe61f952c1017c76db952c1017bf6fa5d281017b76fa1d28101a821d7252c10199e617192c101ace61f152c1019b17baa2e59281019aa9ee59281017aaa2e19281017a2a2d95281019c9aa61d6592c1018b76e3f8ec1019fba5bf8ec1019f3a5bf0ec1019eba5bd4ec1019e3a5bd0ec10188d6c76e3b0ec1016b361fb0ec1019e661fb0ec1019c2597b0ec1019ba597a4ec1017e569f6e398ec1019c661f98ec1017d568f6e394ec10169f6a394ec1019ae61f94ec10198a59394ec1017b55ef6e390ec1015ff6a390ec10198e61f90ec1018ea59790ec1018a21d724ec1018f661f18ec1017b661718ec1018e661f14ec1018de61f10ec10179e61710ec1016ee92e60e810189692e1ce81017aa9ee58e8101599d2a58e810159152a58e81017c98a61d658ec10189e1d258ec1016de15258ec10188e1d254ec1016ae19254ec1017a17fe1d650ec10169e19650ec1017ee1e550e810168e1a550e81015f54af6e38cac1017d661f8cac1017b25978cac1017c661f0cac1016a94b2a2e58a81016a29ee58a810169a92e58a810149aa2e18a8101481d2a58a81013f9cea58a81013f10ea58a81016a97861d658ac1016a16fe1d650ac1016996f61d64cac1015961964cac1016e61d24cac1015861924cac10159e1524cac1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x4029cc90100a7424069ee50e81a7b954a043ee18a01522c954219041a41d50ca01672ec654390403723f23f67216285ec63e6240fb8328052f51d47bc69c58c1d8c82015705a00752108041d8842010a72108051ef25948641476a7d862a043ee14a01a7b652a05ce81f6d9770ec14ba67201c8373f6ea8101bdb6ffb268101cdf6ffb228101ba76bfb228101ccf6ff7228101cc76ffa628101b8f6bfa628101cb76ff2628101a9b72fa62c101a9372ba62c101afb2eba62c101c95acf6fb2628101c8f6e3f9ac101c85abf6e3b1ac101ab76dfb1ac101cf5aa361fb1ac101ceddd661fb1ac101be6e3725a8101aaea3725a8101ab2ea325ac101ca2a32e5a8101c9a9f2e5a8101ab36e7f96c101bb76e3f96c101cfba5bf96c101cf3a5bf16c101bd7a5fd96c101ca3a1fd96c101c99cf661fd96c101b859bf6e3b16c101c899ab61fb16c101c81cde61fb16c101aed9a76e3a56c1018d3727996c1018cb723996c101ad598f6e3996c1019876df996c101aff25f996c101bcb21f996c101bc1c9e61f996c101bb9c9661f196c101bb21f25968101af18faa2e5968101aea9ee59681018eaa2e1968101bd3a5bf12c101bcba5bd52c1018e98af6e7b12c101bd661fb12c101bb2597b12c1019dd8976e3a52c101bbe61fa52c101b9a597a52c1017b3723992c101ba661f992c101b82597992c1 (cond (Nat.blt j 8) 0x59a0290842013637214671b70a7431807950c424100ec19d9dd5400fdc94043f725a010fdc98804188ebd295284f8d5941843f69ca010fda738043f69d2010fda75806e9f0cac107423cba7c43b072e9d0a411baba7c54b045a54d47ad5941ec1bd8a69ed8ca810aa0ab07cb6fdc3a054942b1487259086410fb6528042b02801d9082011287e7ec5420906d97712c16f001de198d99599d9fcdcba65390402a5958118356d57112b22eb254e8147e2ee002a54ca0160fbae9f256c1018f19819a08e88c1088f92e97252c1bac965a06eb25928111fe19cd5c50ec2950ca0101a8d9fee9f25ac137601bb4f0096533044c8036d0fd98380403f661016316fb7a40fec948043fb256010fec988051e04994801adc253e124135046e00fd873804be560b3ec651090403e51ef1ad00ec5350515b04bc0fa7208041ae9ffb16815f80a753280400fe3a2470232bac320a05bacc0075210042a8c6a415ad87a87a00310c8c100c532305d6ba78f98ef82e1952013402ec256d000f74314690fdc32806e3f70e815bb0b83208069ee0ca816dd4ad0fd8728042f8283b19486416790daacb94c9d442815ac006ec6dd3dc03718d416aeb8fdc6a04ee42e194a01003acdbd0859b58cd88d14a51ff0087321046e06d90b05c92f16c003710d4100dc535051481d084201b9fdc4a06e7f716814a5 0x15f677e220062ee9f2e16811b307d4b547546742f06289194563d0cb8438048e88b19998e1dd84dd9d95d04d41d8ca150281728541a0458018dbd0ad0072f062bc2150ca014fe118b1881d2194e810095435041dc4c807a572b7757b1748532a056819e12d9ca14c681a7b654a04029d08810a7421804029d0981421530b044d00060a5bf41c05a5c8c18ae0610eb2ef4c7248062c18a4677372b6fb658432a053d0032a1d014b90b8169a5cb84a043f72960100182570398ba9bf818a93832e1920100986410418a96225032e196013a356100ba86304af018bc4b07e707a6e86eaa76b94b0418c03729c8164329d520113f32552100ca86405a90150842010764328056a2992e4ec10ca6428040061acf291cc32e14a010b82b25b84e6468008632004cb432e0ca010a752080429d48601534528310a054a18c6816700018631c2a14ca0146a0cb85180418b7008651205dc0329d460100b865504e01bcd695b8dcb4183d00753210401d4c8c15b50ca752804029d49013c32e14e010a73208053bcffc5e45cf994c8241e953209042a1442010087541042a150e016f26ee2a0269f2e1a816390a7432804fa1a89ca1946810e500182a5ee4ea43a3fc1780ca750804c9429d4420107a00a753404029d51010a75438056a5685ba5b944bd8c4eacda692e54e8172e00a4326053dc8b429cc4201)) (cond (Nat.blt j 10) 0x495e853c4fc4bc466061b01832061a9fc0182c6f86ee32c6f4a7b853a04b7670ca7308046e52b18b83f729201a4c862a043f9181ff9590ad03cdaf007a17797777751200fdcba80429002e9d4414a53894a347ba7b865a057816a14d13d0186a43e06198182a06189fa1c9018246fc6e6324a7b852a0692e14a81a7b854a05cf46c43ddcae146814380fdb7280432dd0a015382a80e96b2009a419247e77ad06a6ef63f1de0ca7208041866338664129ee18a814f3542a18ca0147201ea4c8418334b55fd56f381f5cf54fc2980061fc99018f8063fc6f818327a877863a0648c1943f729e016018611bf441f832e18e010cb8628041e41ec2801e819220cd9d2d4e6677fb36352b67ba75b94b045f4032f064d558559419280ca65480490ca621804673d6ff3aba6b932a04e91499ad81d908601a6b942a050864c2c1010d85ed79a9dae4ac100fd8fa96c15ea996e4ec1a7b953a05fb98e8077762920c8d8bdd9c18b653d4bf4a10793a5748632a04021d90410ca832804329d0a012e92e127f0d4cdc46f4ef7e96ff1635f50cb6428054889c01bd9d80061a1dc588c329cca012fc6287aa7a44aca7b653a056d4a00ba853041bc032a1501008652005ad97a831d482010ca5208045a296d8ca816fd4ad086432804585d72d92814f7012e11e0e24329c86016f91691635e301cd018bf764 (cond (Nat.blt j 11) 0x1348f5ac10e08f05062c8fc1bc8e98585299389eb19a0ca184281061ec1d4c8201fe6521905bfcb9c5b8024187435880021d88412386ab4250a8210805a9032e0820143123527557f6ef6751390863108044f44e44dc021480813a12e12a9fe6520907f94c4241061c418b35b100527057a060c819e206895ed04d4de8d9bf98c42417a9062bcfd5dac32e08601218630a040065e8182e066f818680679c2a42a848849002618c4100986210402619441088ed7f56a59f4d9419e9062848a9ed405f45363a267e5e02291277be001920063a88fd7b55ad4bd3dd3bd5fcaf402ea08c100ba833041802e83f81a81b0032e9c810cba7280432e9ce010cba748041f402a1c80100a87300402a1d0013e6066c0de0dc0da8197b5f62fc2f26ae61ba96804a47ac6f99881d4c4201e98310904b5b80b854280402a15001e6542190432e952011eaa5b832a05dc5dff994842410b863280432948601d86fe3b04a014b17881d50c2010754318047ad1fe4310907990c42417a40a86438047b761bf92c152a831a072b619681060a03294ca01a5b843a0400638002ea10c14f4064b81878060f82a194e017236a97736a15271b7d86fe5b05feba61086416e900a8422043842e10ca0106094df7a610c241a4b853a072b6192810ca43080402725346e8061fc3ec3f05d8032e90816a715f9d29c05a6 0x100a874204a0dc862804372592013a727b72d7af0b864280469fb2190e4100197f6761ca99c819c8a9dbf11e802a148010638c5f8ced6fd7f418fd23f6272651cd9580f400e6545042e14ca01723061c466e722a74a852a042989d02a82a18f82cc2d42d018b6c96fe4b0403365ae5ba5f87ac53e063c8fe8fc8fb01836060b8182817f27b063e08e818f663863c6223b026000b8654043b8299984294372e9e01061c88959538cac1c96fe3b05fd803315f37a76c5539063b4fb403f94d417367f4063c918bf994c241063fc85d4c28100196f32d5d6c57bd99d9fc9ddf062e418b71c02a1cc810688c18e8061d001d4c881521523236731ec9651905aa08e47fc18aa7242003950d413fd3710a432080418a24fa00c9d9849c59062c515ab5e93eb3e372d063a57cff994c641ec96539048f02a194a01066bcaf17b0372e9201a4b652a046d109d4c681062ccda403f9514135cf018b626562c00193b06294186b060ec03f72d4174d066a56c8aa09eb72ffa6c15a12fd42f3e13b93b363f33b06680721bf490cb632805c89f802fdce1a9018be2382b6261428631a0578c90ca842804dd800af064b803f72d0127270187e0619018345ca88727457c2f842a3bc3ae63a36033600fe6550403f98d4100fe64505ee5cc48c48ebf9508641fe654390418a900187845890627c56063c060f819ee)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x1069859a61f255281e9542190419636b9128129e94310904d380068d99cdcf59b5b94193d442ac22f523d7750aa00183466c061d0187207d065e93812f21f24ca81331061b4297727f8ec133c0018b1062f4e9d8adbe42a5ef418f94c032e18c1dc8fe6b042065851ed5f4ac1c8c1f819255777f5063fcfb40062e818ae401ab73a47ba063d9db818fa3747ae068d9ec9ae91c9180cb0187c7aa2ef0882892c1ec18cce00467068b989c19232e80095430058abb25952417bd2f1335dc9fe4b04bb21f250e817390dc87280401ae180066f818b206695c064b83721d20123656f87c953a048b194b647b2588641017c01e819e36703e07e81e11ff3f02baec9643904032e54c132a5403757ab5ed6ab0b8653805bb18815a818f4064c10c0186c2bf734248995a0192666c3bc7e41bd1fb676a7b864a040066d41e81d019bd5b40763726342e82e65b82f20622fc1b508192e0685687a86ea0f80019b42fb6a7073066f16cc1d5c2bc7314af1b43710688c1a6d76f6f743542d76b00a832004192855e81e99df9dd818e60639018e20f633032edb7fe6b0725bf96c16e65fa16d00b85340418ed17e241adaa4b862a045844b87f8369cca011fc2b753fa7dc96a042e5cae0c6810db74280470dcb72806df2552810019a767f2af72967b2b07255bd23abac853a048bc187cdc8fe5b07727f96c1 (cond (Nat.blt j 14) 0x5f955e4706adc19bd06bf82ec1933066b4500fec9405dc018723bc4419fc5ee060801af6fe95109052c4f5b7a4b832a04ca0dc0aa8ac4a300068e402a1d101065c01968067881b2b7e05740a8432805ef41afd06acc1969066dc1af80b5064b419a706ae903710fe984804dc83f6dd2012ae3a100ec65705ff261314ec13792050e8ec9650905790233b2a207852c0018e75f9c96e53b0419ac001a26066bc193f06aa5fec1d019630f52e20a4282b003b2e1c17f2c87e53b0400669938001d8c8815bf0e27ed0e02f484c963a05ce03fb21201018a83b83a01a31060f1ce18a0f98ed83a81d418fc4c2d803b2e541067d0b883fb2ea01309066f0193e116d8506490306699fb8186e9314ec1065fc2f0bb806260ea0713cf8818380e4068b58903982c8afc7066e801d50001fe65409041920067bc800fe6530418e9063d5a85fd5aad97fb0e8165fe93a04b845d9300ef89068cc03f6d8813bb0e506394db58fd9f5acd08d0bc2f02065f4afc63e3017f82f01a255fc0be1c2a819e900dc98604ea4ee58f5f8d600c5435041974064e16c3f9950641019fb19790ec119fc40062f818ea6386766ee069982d8e00753200419752b72a9065bd9fceec03a54d4147646016b764341a3d120399e886aa3e40c1aeb062c9fc8bf259710ec177b3653210cbf5476b00bd48ddaf079403e7473633 0x4190494197d46d0ceec197b469067dc60ed5a12f7542631b0437f001c8d184d9c1879001aa406af4b46606cc019bc00754320419a1062d44841979469060067cc01d508811681622c6cbb258c64143b43d067fd4f403b2e1413b406180d881ec1974ba4c63b06eb25d281135742961b054c9842c1ec96109040069e9706c981a30401b2306bf4e067a83e01cc581c8818b8061c9fa93a93a002594d413b364ed4197b065e4183b065b4194e0bd2f26ed6ff3a030710e8418211362e9137427631a053f9be80258c4c17b53bd0ec1310001d4c90176f57d4fb3bbec93209040063bc014840c1063e818f80065214055e558e5970cac100752120418f10e4067f42982940069b81a652c1af706bc402dd90010666f53a70fdb64805bc81af80688801d50081062a4196b5dcf43a4e9cb904c4b0af064fc196d592e52ec18b30658419bb517f42a1086010c18f2063c26130cac13af1232fc0be06471b9c40fa0a0067dc1fc03712b800652170449006e40f7063a019f4c87e32b040069904a8491d3a406b9c372dd2010e1064e419b30678c1973181a760a700dc9840773fa62812f3775061dcf85c0fd5f55f3060972df94ec1a4b732a04abc18f36274a3066ec0068f8196e065c819be0bc064d04903f9737e083e819322f13723703780f33be5f20608819b8480068f46065d4196d0679c1b30)) (cond (Nat.blt j 16) 0x16f206c9c1b7f3f3843962b06df210e81101b75720060983d01d90420117fa50424166c001a3d0689c8432610b053901c037214a01639012b019e6067e0f06db438418b6062f0d6a4062f9a8802a14c81062a529c19f55a542d12d341a395234fb288f52b51fc19ed066bd79cfed08436dcca0106bf6df214e81fe642190418a2478c85e64b04c9818f50743208042b019f21398ec10670dc84280610a586c100ca4ca8c8c18f00019bb067b441a317d0b63fd0b816806ab928cdfc0194c8c1676061fbb25906415794f74f1327320063b4006ae86805e82ccfe81b6613806cf41a70068a819b01c1e01c19066d81dc1841b38066e128123c3f81e41e81af10b946e2c1a6257606ea4df01836062a01974062b10f867e06306286245fc323068c0372cca011340b4175cbe953a056c81f8ca1d0a546c142b951a04518006ad45ec2b8a0f9075072133066adc47b1753f506ce01cc1b6106895400a75400419b0301cc5570376062990e01a3c06e8c18305b8065b819ec4819b206398d8c60af1701e92dd4e8132316a60192b5d7cf2fa5d2810dcb428040066b819f806db1c8018f47f806190cfedf259681296dc5ae92dd4a810b7521804bf43001aac06912a06689347210fc819f446e141ba706599736e2bb568521630b07b258c24101cad1a4dac187f001aa83c19a606cd01a3e7951884281 (cond (Nat.blt j 17) 0x124681dac18fb3a537d066ed0c9442c1001c2e0638cde41bb9064c7b2195241065e8187807f1a772a77c770466185f5ca190681063dc19b93791000a12201fa13347a069a81a384fe1ee32596814fb10192707e6f3073063ec1a675f73e81e44ff2a907c061cd5d41871066dc3e4c95042810dc873804dd418f30031fc1f612f4763f80b75328053ec29c781b479001b344f8068c81a6407b12d078478696067b8d9cfd835d4ca017af4f906d841ab5069cc19fb00a87120402a1c88146546346b00fec960496542109048f460a61bc575421630b0419b0067a81aa0c96e32b058fc1bb417506af7fa50c241216430a04006aa17a9bd3b25902410699559419ed42c001b3f4ec068e019e233b070941c216b46b2101ab05e60096437048842dd0c601562508fd55e6013a41a6d06f85dd41f06c818b907b0669d8c42a148601c94e32b045eb2178cac175dc94a0500754218058c00066101bf63f9007432404182062a5bc464062d003258d41003d41811803fb2de014bf06ee81881ba006295432e3bd1af0a71ea7774e10076326050881b280678908d542e42c434160085c4701bec1b30067dc1a6106ed5da41e725b90ec10fe073076310804897fa4c424167e3941e04c8c01a68526431a044f406f606cac1a72062cb21798ec1b7c854a056c8352e06de5c90182a0f8326410a049199c40 0x419b266e7be337065c01b2462866c065f8bec78d3d8006e8c3a99948d8193f289065c49a498c1bac17c0054320040150c88100754230402150d41070b8e98183b6635fb4b9068d419630699d1e4be4cc8192b5291e80a864280419661fb964c53b053c4006df1df838c1bf6065a18f81c2126223c1754bc06ae16c0a22f00a74340419375b10074326041ba8225069882d436dd0e014bd4ad4ab4b307f062b419af4f9b7c964a06df254e8106cddcbc59c193b77fec95109045811c321394ec117b842951b042d403c1ab106abc8e48cc5b12cc1b3c0ba069e43729ce01356a0eddca819a22275a442d001b6d601bed24193b069fc2e01beb064f58cc196506a94a0ca753804ee8369d4e010fa7538069ffb1a8113a064d42241aa95a3201aab3b217472557f2224b3005948c8212c7b4538060a01bfd06aa81978373001b6706f9c3064d41a79102c81be5064dd8b4193f069fc8c48acb082b8f7af0ec4b11661a93fe001b6606f9803a995c1064cc1a7700ba754042bc1be2064d18a8193c069f08b88a01bfb06a98ecc5bceb55e81c3f065d92b818f4c96e54b0463fa0e8162002b44fc8b00259514106a861f259281a7c964a041aa13a86fb061dc19bf12318d3a1063fc0070cc18e837e06ef0192e62406ef81936069da9f721a81141a7f0689c196f46bc86e54b0721f952c11e0))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x419bc6b400a8644042a1906013ec06de01ce1065d01cb406ea01aee06bc01c6a52e141922068915c0192606eb9e8819b40731b406da19e94d3fb2596410d3d8196909dfc1b3d071c9abc1e90c8cd188c1b3927847d010f1399b99ba8aa01ae247f01ecc1a7f06da58bc000b864404cc548c6d01ab123542e6ab071b04c06d4b53552f1b61b7fec530904006ef81ae906cec1b7f071841871061bd1f18dc1873008653305481488186052c061881aae2a0211e4ab0784a986986e41befec86539042950f9394cfc7ddbd5e9c1a6decb9209052fa9d2e4ac1001b20062005432404150c82014e3471060a01f01b600609018224fa4fc63016852606ab01aaa06aa09e803fb25412a517f58186f366a65b94b050e03f6996014296e1928128f8c2990ca01006432404ef29b72128106c8c19613e86e16f316406984186b0fec87804190842010a5210807b2108641a5b842a040279273061d43864c93b048d019681336e01ad1119400dc8658041c01afa0a7642805ae4193d068dced40065c12c418207e25206e6371060f0ef4fa819f8064816f08550c2810543108047b52d81a2c728631a0401320096431059650ca8167036b47d7bc001ba723a070b86809b419a7093841a6f4a60d69d5d419b5066941ae56351e54ed01fb95c81ae4066c8006e959acfbc8e01bff26506eb9291694032e50c1 (cond (Nat.blt j 20) 0x153626b0a226c26d00a255c41b4b0e70a51c19e70fa7328058881a2a6f00c1baa4ec6aea75fe4b041a23007195b81a880e40a21019e44665250718535644a02ee5625380b7620068a1bb89981964069981af01e80729019fc7f60b80f11fa532a75c94b07b25042412677a40055fd06895bac196110356b070f9053f06bc419c1cbc06dfc3f6dce012b87ba061882d0de800c19350619decc1b3b635068cc1b615f5064fc1a217b96b106dec008193607d7ba06cf00415ac506e8418a908f063341c3c00f071a4406e8018a67c18ea56a2c18a853a06ba0fcc18e822f1a80678819704b5069a0187206dd01c7a2e61671e0062e0ed5598fd429d082014fd2b93f6231425310a054a15c01a7e074061d88fc8bc006ff81c793159c7a9c0639c18291c18e5072b10901c77067a419e53ec14b8c590288af5afd9e418bb07b0a100cba810518419e0ca8d96b042a95b69f255281277001c752158c79819e1081c3453f15a94606dcdeb405c18e00729cffc1c741d5887948066f19d19b81bba2b87e8067b018e2060902a19520164b064ac1a2d56d7a534acca886f98b519d0f1ea4f941b65001c721e37f61ef606070c4032594c1fec651907fb194e417a706dcc1b6d066dd9b404418bc4ba301b720d6807ac192800fec5505e9419b506dad9ac006fc4fc4f062e01c7f3f7071a818ba4b8281b70 0x15201e31f632d1bf32801ee9f81f901be6009743706eb25ce8167832a18f9c74be1be7ae0173c1a3d134068fc1a6362d5b3282bc1c2f068ec1a616234aa5f52c1b27074f81a2900a7322052a8606f887c4ac03f21d20106b8d7fc03fb21c17e07ba2e55f03266763e30db4328052e6d3254e817a81b8009441a3712e068e41a3d6275ad118a4ab3fb2586417bc00f1c1a3512c068dc1a3b6255abec9f65b042981c26068c81a385fa4a15ecdcbf98b046892a07a19e41abb2ee7b97ad4ec06ee40241b3000b62500a06cf80241b6f00806e9801c1cbb006070e402a59501004070dc02a59481002072b8ce00070b97074b81d2c59557d071c01e4188bf45f95c55cc7dc1aff2f81c1a690054323041afc069901b380bb066a019e20b00f04ae4e9a7dcb6a043d48c08a32db952c10f60f5a7b642a043f49d02e190e0153c067b8183e4704780f506ab80070a103d5dc1c6a715ac1af90732f71f156d441b6f62f069bc196d0ed26f068e42ad2a4d067b54b87073811f44141aaf4e40f122c2240f63a80619464a00c1beb06ec488c014c40417fe27106ab14e91d8007098e355d41c4f06db43ac2a4b065ac50754108041aac47a0719d956806bd8bd07b95a92998b01a36072f429d90e010ed26b4e02282200f23a406185ce19068147b061f8a8419e8529624068b1ac06d01aea068981aac)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x13782ab1f917937276e5f20096315040258c5c1075f5ee1ef055b85aa060808ad6459d81bf033b06de1fd17d17902dc842011b5ec8543906df214a81001d81b47cdee0a941974097981b746724f7352845f8006d06e07506b1f27b72a437136b5eb172767515065cc196706bbdbaca06ff48845f81b2d6711a81ac0b7421804cd41b727ba5ee5be1b01a91b9001cdfcc1bff073ed7bd2071ac3acda418a95e924866f334181c27bac963a041b36fec960907b27d8ec1061981864bac932a041c31001901ca506606e0e6062901c663645e434366a32f38196006fd92dc02150c41064d4f98196b074fc1ae7201a371765321a406dfdeccec8006556473e074f81ae6068d87e1ea92c4006b073cd79c38c18a10718cd857841c3f281969141af17a55a97e706f9c46677795630a75428056a9cf1ef852f80dc9658047c00068781cf05e40e0070f00188400106bb5e85695f8c1be37ed061f41c3f33d5bd06dccca0c914b15dffb258e417e473c06fa02a150a01bac954a0550a586c10196818987401950c4106aa41d680699c1a65069ac1b311bc069b41a6913e54a853a058b01a386365fe070e002a551814b20096435056e920a94328042d41871417dcf72b74b853a05cc01b682303e2181bec09fa030116d3069844e01a676315b70b3070cc1a3f0699589d2b81a635f93c6ac1b7f301ae9 0x106ec920098537041ba306ed41bb306ee5dd5ef4fed4906f96e402a0c881636138fec964905aec1c6b3a073b06e0090be0d8e97dc01d50d0106ebc1bb71ba070bc4d41b2b739062f41c6f002d02c8706eb149419367a25f506ec80101d670098547040102bd4c800c2cc2a550e01002c02b02d81d464ff382071a9ea06cc9632776301b7e002bc2b42d42ac2b01d05346101b75060218c5aac98c19b1fec654905ac01c18e81bb2654c32b0588c1b6d72b002c82b02b42a41c42e54ca012403254d4100c965404562bfec953907b2550e41069e498c8a82a550a017ee23d5bc0028c2ac28828419bb6a12390669d7a5a9c19c1a6506edf195086413675ba001fc2a41d31625385072844841e8dfc18bf0615ff103075eca069cd3956e5fbdfac02a15081075841bba27c22f0029c1d2f6230c3fc18bd071fcdf57f4c07806677977757f06ee5a8d5b0da002c1d2e622083f81b34062a19070e000a51a2777075dc206d8d00028c2901ec685dd81a7c075d8884acce809074b188019a2101a647e646f52a069c01a6e064b1d817d09e848c1bae06e884accb5a83b21886410a75408048c800a107817e77306894ac0197f5b1097c41b7f67d522602e48c82e81b37001e01dc1d81d72060065f81972067f81b2e070f01c28231006410305b07542080429d098c4281060dc6f8007307207c065e8a) (cond (Nat.blt j 24) 0x167606ae01832073f8ff19f0f9c1a7472606ce1fa9a881a17ac1ca23e052a641a0418bb73fb250641003074e4fb00101c20003070f40081d640020ff6fb001a450fe0f62ac5a067a770076ec1b347fa1fb5f6176063b81a6c00306506b8c00c1881b36002078a00065343cc1d300fa1b0170633536065d1db19d81db72c21720c183663823c1018627f62205f2071c1bd800640f90f230a63276b076d8197116f5351f67f5101bf7669fe9421907fa50c641060cc8e58d40241843d87cdfc8fc98bdda05b14c81ab8201caa077a0196e16d1ac6f20d4ec18342b717506b80bb026660018080f2185c45ad4c41cf206fdc5bc5177173003d077c3b58b5d985a94c01ab61819ba154c54b029d8ca01069cdbbc1db006abc8d54dccf1498c4281004536172061845d019b90036d8a5d885994b01ab20064320041ca307784196966b0659c19e10cdb459d8fd98419b53eb06fb52b0b955fc5e05cce98065106599d80b077801bac060b030678002590cc106db58f419b317706fad2a94c800e50748c3883b038419240eb241dbe06ea8182a2cf0659116685291684e506cf01936521640b054894854c07f9985b9c18373ac06fa6e9b252c163e066bbfb250e41c94fe3b07b250c24132363106dfc7cc5bb21b8cac10a862180400c7736071e029c0190c881002e82f01d6e073e43885734064e8763e 0x40102077e0010180206300461aa4011ea801418730040699000d90075424040081999c404d90785c4c9406bb836dd4a01181b6906d9c18bf00c9845041ded00e984505ce5aadde54b9d6e10e8100a843205a8c8a81c793ee0fe5f3004b049418282290dc81ac90c803fb19410048c4a893110720609889c1d22420159e9a801abc3eb061881c76101c7c5f006d981b6a7706a60fbec9f64b0418a9bac943a041cb400918480e1449c3f0019484c1)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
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
