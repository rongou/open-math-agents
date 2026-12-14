import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,true)],[(3567,true)],[(1930,true)],[(2765,true)],[(837,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1002bc03b724c100400ca984040000003f0402ea6101002b403729c81003c4036a1c01003bc032a1c01003b402ea1d01003b803261d41003b003261cc1003a803261c41003a039402a61c41001e003b719410019402ea59810018c02ea58c100b00e9865040240326194100700c986104015b00b98650400a000c876504007e0b6009876504007c0b4009876304006900dca520401002e1d58100000027c100b87520400a800a87540400a600a87520400a700987550400a500987530401002e595810000001bc100b96540400ae00c76540400ac00c76520400aa00c76500400a800b76540400a600a76540400a400a76500400a20087650040000005f0403b7114100400dca4604000000df04037291010019402a1d081001980261d14100c008764704028021d90c101d00a8732040780261cdc101c0098735040000000f04021d8dc10019c01d94d810019401d94d010018c01d94c8101e00b54340407002950d0101a00a54300406001d50d0101600754320405001950c0100000033c100a8722040000001f040261c94100f00765260403401d9490100b0076522040180150c981004005432404000000ef040150c8810000000bc1007651204048024c8541010007321304038018c844100c005321304028014c8441008004321304018010c84410040032105040000008f0400c840c1 0x1004a43fae8e01007a83729ce01008b82ea1ce010079837294e01004d82a614e01005fc2e1d4e01008982a1d4e01006a02e594e01008d431d94e01008cc2dd94e01008c429d94e01006d837290e01004982a610e01007e02a1d0e01005e82e590e01008903ed50e010088836950e01008802e950e01007f82e550e01007f02a550e01007e82e150e01007e02a150e01007d82dd50e01007d029d50e01007c87d41d950e010030b900dcb220400b80e10fedb280400b30feba280401740dca7280401b80ba87280401700dca5280401b40a875280401360b965280401e30c765280401e10b765280401bf0a765280400f40b984280400ff0b874280401a60a874280401280b964280400f90b873280401a00a873280401220b963280401af07653280401aa0b543280401a80a543280401a609543280401a408543280401a207543280401700ba871804016e0a8751804016c0a874180400ee0b9631804017b076531804017607543180401640a872180400e60b96218040173076521804013e0ba87080400e00b9650804016d0b765080400bc0b964080401660b5430804016407543080401650765208040160054320804013e05431080400e100fedc104010d00fedb404000000af042f003b72d4100800feda40400bd00fdca40400bb00dcba004000000bf0403fb6501002c403b72541) (cond (Nat.blt j 3) 0x12b498632090402f9edc9109040079cba91090402f5edc610904032936198761090402f1edc410904033d98741090402a6986410904017596541090402e9edc3109040335987310904027e98631090403319872109040372fe32109040370ec3210904036ef93210904036ce93210904036ac93210904036898321090403669732109040364e632109040362c632109040360963210904033e653210904033ce43210904033ad432109040338c432109040336943210904033484321090403326432109040087a801e31ec0fedba80401ea0fed9880400c6f80372dc81006f47983fb6de01007903fb69e01009e43f729e01006d03fae9e01007dc3faa5e01007d43f6a5e01007cc3eea5e01006e03fb61e01008a86a83fae1e01008a06ac3b6e1e01008986a0372e1e0100ab43faa1e0100aac3f6a1e010021b200aa0988372a1e0100a983eea1e0100317d00dcb6204017c1a50fedb680401a30feda680402380fdca680400c5d40372d481005d05f43fb6d601005ec3fb69601008c03f729601005ac3fae9601005d43fb5d601008a83729d601007943ee1d601009b02ea1d601005b43fb596010088837299601009e43edd9601009dc2e9d960100313b00dcb4204013a1630fedb480401f80fdca480401330feba4804023a0ba87480400c4c40372cc81004c04e43fb6ce01007b83f728e01 0x1986531904042fedc431904047b98743190403e49864319040429edc9219040475e987219040425edc62190403bcd9862190403bac98621904043546d98762190401e1ca8521904046998752190401e1cb652190403b098652190403f5edc42190401b7ca8421904043f98742190403a89864219040277c65421904047c3ebedc321904047a16bcba3219040478fe93219040476ed93219040474ec93219040472dc93219040470da7321904046eca7321904046c429987321904046afe63219040468ec63219040466e963219040464c96321904046236a9863219040460c95321904043ec85321904043c985321904043a8753219040438c6532190404369653219040434fe43219040432ed43219040430ec4321904042edc4321904042c1a5cb4321904042aca43219040428f943219040426e943219040424c943219040422984321904042097432190403fee6432190403fcd6432190403fac6432190403f89643219040365edc96090403793b1c987609040361edc850904033fedc940904033dedc840904033bedc64090400fcca964090400fbca864090402eec9864090403693a1987640904037f98754090401b9c9654090401b72e6986540904032bedc9309040329edc63090402e0e9863090402bec9863090403719875309040321edc430904036d98743090402b69864309040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1579ed876490405775afe9876490405755add9876490405735abc98764904053bedc95490402bbcba9549040537edc85490402b7cba8549040533edc75490402b3cba754904057de98754904057bd987549040579c9875490403b3529edc65490403b1fe965490403afed965490403adec965490403abdc965490403a92e2ca965490403a7ed865490403a52bfca865490403a34b2e9865490403a14b0c9865490404f5edc96390404f3edc86390404f1edc7639040525ed8763904052353bc9876390404ebedc8539040537e9875390402abca865390404e5edc94390404e3edc84390404e1edc743904052de98743904052bc9874390404bbedc643904027dca86439040470e98643904046ec9864390404e952198764390404b1edc96290404e54fdc9876290404fbe9875290404f9d9875290404f7c9875290404a7edc94290404f3987542904032dc9654290404a1edc961904047fedc861904047dedc76190401fdcba76190404af4e7d9876190404ad4e5c987619040475edc9419040473edc8419040471edc741904046fedc6419040231ca86419040424e986419040422d986419040420c98641904047b4b39876419040227ca854190404af98754190402e9ed654190402e7e9654190402e5c9654190402e33f29865419040437edc9319040435edc63190404694a198763190403ea 0x1a32c91b040728832c91b040726632c91b040724432c91b040722a32c41b040720632c41b04063c6fe32b961a0406fc532a91b0406fa32a961a0406f832a861a0406f632a851a0406f432a641a0406af872961b0406f0532961b0406ee432961b0406716a9876941b0406a7875941b0405f0865941b0405ee863941b0406a1872941b0405ea862941b0406e0832941b0406be632941b0406bc532941b04063f677876931b040675875931b0405be864931b040671872931b0405ba862931b0406b0432931b04066b879521a0406ac432861b0406aa532841b0406a8328541a0406a6532761b0406a4432761b04066f6a2327651a0406a0327641a04067e327541a04067c532641b04067a432621b040678321960b040633875940b04057c865940b04057a863940b04062d872940b040576861940b04066c321940b040627875930b040570864930b040623875910b04056c865910b04056a864910b040568862910b0405fb879410a0405f9879210a04063a321840b040638321760b040636321740b040621327650a040632321640b040630321540b0405f8215430a04062c321410b040534579edc97690405ad577edc87690405ab5e3ed987690405a95e1ec987690405a75bfdc987690405bdfc9875904056dedc964904056bedc86490402ebcba8649040567edc76490402e7cba7649040) (cond (Nat.blt j 7) 0x40531ba8c43b04052fba7c43b0407f9987c43b04056da86c43b0407bd876c43b040527bac873a040525bac963a040528b7c963a04056fb5c963a0404ffbac863a04056bb5c863a0404fbbac953a04053ba8c953a0404fcb7c953a0404fab7c853a0404f3bac653a040533a8c653a0404f4b7c653a0404edbac943a04052da8c943a0404eeb7c943a040535b5c943a0404e5bac843a0404e8b7c843a04052fb5c843a0404bfbac643a0404ffa8c643a0407a7875983b0407a5875963b0407a3874963b0407697a1876943b04077f875943b0406e8865943b0407a877b879543a0404fdb5dc92a0404fbb5da82a0404f9b5d872a0404aeb7d962a0404f5b5d862a0404aab7d952a0404a8b7d652a0404a6b7dc42a0404edb5da42a0404ebb5d842a0404e9b5d742a0404e7b5d642a0404e5b5dc32a040478b75c92b04073d987c32b04046fbac652a0404bbb5c942a0404b9b5c842a0404fbb3c642a040467bac932a0404a7a8c932a040468b7c932a0404afb5c932a0404adb5c832a0404abb5c632a0404a9b5c432a040725875962b0406eb723876942b040721875942b0406e76ff876932b0406fd875932b040666865932b040664864932b0406f7879532a0406f5879432a040427ba4c91b040467a84c91b04052b654c91b040463a83c91b040461a82c91b04072c4afb32c91b04072a (cond (Nat.blt j 8) 0x101ad6d771928101aced765928101ac6d761928101abed75d9281018f6ea3252c1018eee9f252c1018e6e9b252c1019cae1b252c1019dea1b252c1018e2ddb252c10018e5876c94b04062fba5c94b04066fa85c94b040630b75c94b040731a65c94b04072f865c94b04062ab75c84b040623ba8c64b040621ba7c64b040063ae61f192c1001834986c64b0405fbba5c64b040634b85c64b0405fcb75c64b040663b5c984a0406fb65c984a0405f1bac974a04063db5c974a04063bb5c874a0405ebbac964a04062ba8c964a040635b5c964a040633b5c864a0406eb65c864a04062fb5c764a040060b2a6e5928100182aa8b964a040060a296e592810018a5875984b0400628e1d6592c10018a1875954b040060c7723a4ec100182fdc7e93b040060b771ba4ec1001861876e93b040060a772798ec1001827dc7e63b0400609771398ec1001823dc9e43b0400608772390ec101fff71f90ec101ff771b90ec1001869987dc3b0405b4b86dc3b04057aba8d93b0405b0b86d93b0400618661f50ec1015d2e9750ec101786d761ce81015dadf718e81015d2df658e81015cadf618e81015c2df654e81015badf594e81015fae3710e81015aadf710e810158aeb650e810159adf650e81014f6e9b24ec1015f6a1b24ec1014faddb24ec101fae1db24ec1015dea1324ec101ffe61f18ec1 0x101dfadf6a1a8101dd6ea325ac101dcee9f25ac10019efdc7e95b040067b773a596810019f0774b7dca5a040772b7dc95a040770b7dc85a040768bad985a04076cb7d985a040764bad875a040768b7dc65a040760bad965a040764b7d965a04073cbad865a040760b7d865a040737ba8c95b040735ba7c95b040733ba9c65b040731ba8c65b04072fba7c65b040067e661f196c101caeeb25d68101ca6eb21d68101c9eeb25968101d9ea325968101ca2df25968101c86eb21968101c92df2196810019f96fdbac765a040067ddc82df1d96810019f5a7c765a04006592a2e59681001962a7b965a040065c771bb52c101ca2e1bb52c100196ddc9ec4b0407f5d65ec4b0407f3a65ec4b0400659f723a52c1001965dc7e94b0400658f71ba52c101faf597a52c100193fdc9e64b040064f7723992c100193bdc7e64b0400669e61f992c101aeaea7712c101ae2ea3712c10019a1987dc4b0406ecb86dc4b040063a261b712c101adaddb712c101ad2dd7712c101ecdbced97712c101ec6997712c101ebe597712c101afae1b652c101aaaddb652c101a8ae97652c101a9add7652c1019fae9f592c1001967987d64b040063f1ba6d772928101b9ed772528101b96d772128101b8ed76a1281019caeb66128101afed766128101af6d771d28101aeed769d28101ae6d765d28101aded761d281)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x4193600a532604182d7670610a52108049e09901a0196462c534752961b0448c0062e818a2614d86f0183906390193a40500ed945041aa81392eb1ab0fdc43804507c06ba0197c436124063d9ec1c910ca442c1140095f9db18e0590ee8cd819ba4bc53a3241220b61dc99cc8ad8cf0414000dc965041e0c888f04801964063c9c80715cd1c90d88ad0294c8201087d4ce4195cbc4f407645be632940b04dbc9001974659432a047cd6ec00a76408046009640305cd1cf819701f00018732549c2dc182a062d43f725a01256b94f8506e0a763280429d90e016e6730009643504196b23f014e95b98a16f0037191413250e74ab302a14ca017742800678dfe03f7262015fa068084883007d47e418e5065951fc00665326225b64a2076432804193b6ef27d001914c2617192c1985dc4b0661710ec15b176b0764308040066deebfb66810019b5bafed8a0407e8badc98a040066c6ebfb5e8101f92eb725e8101f8aeb721e810019abbafed6a040067db65fb1ac1001a39dc9e96b040068df723a5ac1001a35dc7e96b040069a761fa5ac101faae3b25a8101ecaea371ac101ec2e9f71ac1001a61069e661f71ac101eb2ea365ac101eaae9f65ac101ea2e9f61ac1001a287acb7dca6a0407bcb8dc96a0407a8b7dc96a040068ce1f725a8101edae36a5a8101df2eb721a8101e82df721a81 0x41d859d300ba6350402ea0d4100ba935043ee8c2010fba318041d002a4c081a3c640a040298c48100a8322052e13a8182606ed0183872c5a0a3c620a042a190e015a0a3c862a05abc3f7216010fdc838061725928100c983005f8e0ca442c106990006400c9646041a760fdc6480418b2063ecfa4e8d9cc1801b7d0698419ff067e41a297259281a5c764a049dc197b6590e4100ba536043ee946010fba52804a844be97658a81a5c641a04029d4881a5c642a04188f0a3a5c632a05ba18a803718d412ed0064311043f71d601081a35061060bc600183c46675c932a0429d886017ea621930b040063a1c93a5908641642931b069721928100c9313042e0ce8601fcf718c8241738060f98ca442c13710b755fcc2d43f71d2010fdc87805d0b246c1874c63b0419ab01db1e8002e90d8127d00196e061e57134065916a818aa264069c418717a06645f057847c0a96328042a590e010fba32804da528c1b37183ee9ce010fba758069d7192c1066e1dc92886829f250e810019665643c18b223e13006590aa01974301afca5c974a0490a7432804e9819a0a5c874a05d0a586c15620542108042a1086010fdc8480418234ef2ad84c932a040767477175a5c943a04000ba534044238128066906060c05001939063a418bf0629c183e6e7754ec3ac600c654504dc88d84804881aee066881932) (cond (Nat.blt j 12) 0x163500c9732041bbd00c9632041c35065c41938060bdedcff46061b5cddb9d5f55fd1e5207c244cc010c81410ea5761ba4320763108043ad5fc010c4041601a78062e11e8929a063f97b8e999724ca81001c307b2060a81933065d0c80b2f05640a641080439418b543b46353700c9416041830064808f82a18ca010bb1ab863c91b04ff0bf829d8c6010a86528046c194b106c10e144f001964064ac197467606191cc1b904a88f00329944106ac43ee99601481828060811a8fb87138630201d8c82010a832080437be0bb1aa067a16c03e297258e810e856d725001a640a73208041baa0bb569723018e8fb16a01a60001bff7a166d0648819ad629246942d8e0b7a7c963a042e29f194a81a7c965a069d710ac1060cdbf594a506c10f00752108069f18ca8106390dc8043b0f5326410a04187c4fc0ac3ea4220eb00192006be019310064322041aa60fc0a643280429d8b4acc495a943a138d8941bb30fba728040067c4192d0ba2e70631b9067acd00fdc94043f725e010f406ba9bbd9e43e4ba57bc19a70fd9858041a2a066e02c197b857206ee81aa00a84328044068bcda4ecdde4183b72f475427631a041a6a0ac217630a0406b26ea7fe0076320056e4c9d842810730a8061aa61318ec1842c61b0419fe0019e5064842b86b419bf065a4032990410fba648055063b81971 (cond (Nat.blt j 13) 0x11a90864328041aba0a76be0019f1067e419b20bf0a8741aff5c20be167071bc1b55fdd84006ab829de586841e9d06be9ba803259401071f41af36b365c983a041afc06cf81c7a00c6541041bf600c75470419e626e23006fec1ae017f0a51a13663680b61220be76e12506718183257616a0a7421804196706594196974c832a0619324ec13ed0fdc868040545e01c45e83f718a0100c96220403259081441bed00c86400403219081734c8fdc6a044b403fb2181875c94b043fa1d601084f019640fd17a3e80048990b246c17ba063e10f04985e00066d41ae76bb06ba41c671e5065d090aa0ab17e7236b36e51a100a87500419ec73a130b8fdc6a047869ee19281174133060d8193c7301b213606ac83f65d201c97421904006c1bf065b83f719601066b86e83f718e01065f01b74067d41c71061bc187f0fba438044942e4be01876282843f72520116c174061cdbbdaa5dfc1c03f650e010650a7641804186706194193ded94219046d8ab365bb12c11230fd965805d6a50a81c965219041c000699c1c677ef00965410419696a267025de0025904c1063bd6dc29d90a017667a41ea0fb0fc0fea75c94b069d724ec1075410805dfd4dc2a194e01062f818301300753208040065e8498700dc945043f71020112b2ac00c940204183353f5ae9bb12c1062e0c009410104006e84031d8dc1 0x41a6e06fb81a8b901c2533c33200dc845041afb064ac1923063edd846d95946ed5a53adcac01d8c981064e018221232a466a1690f472c6b6a7c865a04bdc19018d8f549d8c28100c8750042e94820117ca5c862a051cd98419e7076210804006be5bfc19fc0a916b0600a81ec07188ffc1e190e30b469cd53063fc40616f900c87320418b4187a7c843a04d001af60a5073d818a06fc3fc063f05a07a41d42c5cc98067e41a3a069e81aaa069b02ea10e01062c4032a10410ba7328069f254e812068053e21ac0761c2e994e010678c1cab00754240418e00f80b2652c91b046fc196d002c819267f07be063a18e96c81b34a65c43b042e994a010f30f4066e1aa11802f0050bee9f218e8100c86520418eb062bd4b468d4c4394192106cbd4ca502c1001bf6076070c07201a650771ba0b3349384e419ea068ac1a6b072d41b3759de4294a30b1ef181a3d06b637758432a056b85d0182677a4aa4819802ea110148186d1a50ba42180419a4066829320ca81429001bf1067941c41c2b00dc76506ebf71e81068f81c06cc2b00325948139dc69db252c11e606cb81f02e9d4a010ba7518041caa0098637041c26bafdc6a044b019febafdc8a05ae40372194100c875204fb5bfd89d5feebfa62817f60619a99324ec13fb0ba6428059320ca81060ec1973173001ca206be002590c415a14f9))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x106d9697590e81a5c763a05e87b59086417a61330a42fc001d276f7721061bc18a71e9001aba71b0bc07c7e2073072d81b687b033606db9ed1dd01a7706c881cb4009754704197b541d6b064bdbe41f0021d4dc100875350558c3f71ce0100c8532049c83f714e012a8f21ca810ba320804233606da92b9ed1dd82dcc001a6e06bbc2e9d0e011c0329d04100ca75304186e7ac2f0327410a05bc7a55042410018b567b0b0060ec506b8c2e9d4e0100ca763045a0a97fa59464100cacb9c1b3f06c9528c19336ed2ebfe964190401c19deb41aab06d13f0a032906cf5285da4196f2e506c8c8f819a376f532640b04ce829d4ca010ba53280568a97190e81064f4dbc0070bc1aee068063d8006af419370617a7068f144c1b6306abcb1e708008182e76267206c907c8196237001e961f194a814c1cbb074d84e69f25928187c965a0419640649a1f190e81235367064b418b5064d61d710ec1875c42b047ac3cc1969060cc89c4e21f18ca811384aa067f0006a941b39070901a3273506acc192d28b064d593018e9069ccda4cfc1939064c41afb1e95775757390659c2ea1960100a75340401d4c9816e400ca861044c02e9c820126a12ee9652190659790ec1130067d00069b41a2a72d06aac192500a7436069f261281064acf35dce9f194e81062f81ab200ca73104032d9441071901af673e 0x4b8d38d3953842e14ca010b75328041c0197d081cb612212c323065021d7192c126d06b889e14841b2b06db43b448c2f5a9c193b0ba5218048e8223e320526264069e89f800c19a3065fdd7218e812fc01a8dd618ca81237060f9491d7219281069d4196127900380406bf01c284fa7e200ca961041aba1e42bf26b7e70f806cd43e819ef061a5da44982e9d42011bb001c257fd06ffc1da506ae01af906c841cfc00ca761041be62283b40c75328041b31061dd7e41ca8143f8f9c6214990c2810658829d48201679001bfa076802e01afc070901b260768c3e1ec0e801d4a2246818747e65f40c64328043e8f8ffa50c241fe943190403a50d41516430a041c3ffe93109042e9442016f7a5c761a04006bcc1afd0ef7a7075dcddc1b0f0658c1ce12aa060cc2ac89c1bf126506ed41d750af06cd5edc182d2e92af0618d1f46ec183b302d42953dca2642419b9061f41829843960b0610e586c106ff41be9527430a041c38fe63109041a670a800fe9650498a97210a810ece9842190400e706a881aeb1a232306b0658431730ea0608c183f227017801836060803a47c7fa590e41011d08e56f9ff8193e32227a001ae10a37e907a072f41b6f7b7071e9de41ae7075ec18c18838ccf5dec1b757bb201b3707f36b1fb06db48dc19a31c182971d0e81a5c873a04eaced41935065ec19a35bd) (cond (Nat.blt j 17) 0x47e818ae0a84108041ab9330984c31b040062bc18b12a90fd8758045c803f721010609c0071d9c1c1b29061c95a0cac1830088d87fc5e46d86d4af87c85a07905d418b8001b6d071d4187132a567060bc1d636c1ce406cf01c731c1c6f072dc1df3077d4606ca01b6906dc4938f00fba540402a148812210fb5328061650ca81062cd3c46946fc7f0abcae43949f08b45d13e4e9c18e527327d2be2750652ab2a12ff0629c006da01cbf06ca53060881b3706c8c1b6c181df0077b81c70071bbb6a1524132210186b5610087545042b4c8c19ba1266c19c1a8036e94411818b92fd7d3fcad89e4aadd278061789f418a333f0a2001c644a606dc81b5022d001cba06cc81b673418216038c2a0036a15410fda508043f694a0106fa03f694e010be00a8502069726128113d068ac19fb7f50f9a5c843a069721ca8107b273423066bc19f500a732406971cca812b6569063cc1abd7350a72108040072b81af800eda9505fc07fc680bcc5bafd98a0419f106e8465b9da9ec4b0419e4001caa06bd01b3506cb44f4817d2e82f0bafdc9a041ceb072d81bf406df81b7206d819c96d939018b8060d81976070e803710d41067b419e106ae419f74390ba9438047c01bb40fda9fec4a04682a5b712c10fa9658040072a9f983b01a81db4076c81c34070c81c2ea5d984a054525060acf30187f (cond (Nat.blt j 18) 0x4bc773ee9a813fc07720183606b918d044623b02f3dcfe98a05cfc19f30fb0689c3ed486013b65e0672732068f0020cb43edd4a0175a863a05d698ca81068e0000a7502043edd420143900fba7404006ea558c1b78075c01a7300a8432054070c87f4aa44061db727f9ac1065841c37fe6430905e91de12899d8c800079a41ba53ed577069e4ac9a8c19f100fba3404bf9be03ecc820177b32a640a041af0060b0ca90428106b8dcdc00748c1bb006db41e81dc186606540a1822742f7070d01b8adc4a81a74001ba30718c1ba7074888f07c41a711f233600dba61043f698e01201c2d1a35311fc174061f69b254e81001c3f141cfe06dd89c0d9003f66101062f90a83f61960132600da867047a8006efc1a391ec4e3069841b7706e9c1cfa076b81d75243f6996011e82ac26a530070a81902a10c20100a8532043f80190c0c10699c1aa52aa2ea26833c26a985c63b04006b581b60074e01b71073d01b3e068060dc1b6c00eda85041ba0073981ca2071f81c7c592f8f0769c1d7000a865004bac8b86994ac8fca9498d4a4bc018f70fda51805b70998a98a0cac8dd018e8a5c741a0452bc067cc9ac8bccd8b900073bc981906db1498a881d6c2e806fb01b3b074cc5e81830289ed8743904dcc1ca50cae819f126975c963a04cccb84006de4b84aa8cac1a7b065bcaacecd05d8c281 0x56b83fb29e01070066ca5e93b05ea81a7200192f42975a864a041c3c07d11ec019722645a60fec87804f9fb2190e4100192b425201ae30c02dd4d01116a81828066f8075a843a05c815d8196c0030799c3e46b89ed69c506bc4ab4ebc00096537043edcca01064919801c32079c01d26079906ac1abc6ec1d0d822aa06081ee019b806cd16a0d889dc9e01aa6001a7b2b108196706e9ce9569caf41b332ac1e7021b250e8106baf727f92c1066d07ac186a06a981cf80fb720805895be5d9caa0186d2b82b90018f0dc8f94b0419b36b300c8650041aae060b1bd81cf4002077f11dcfdc18fb01206fa01dfd072a8a9d7b818f4062d90c10c81c7035bc8193e56c2303e458400a64340599c02a18c81065b81a60064b899c8addd800729d7ac18b342f071b4a6ef064ec8b4f844e5b9c1cbf06f950b57a4197b077e8a90029d8d81300298c88127b3a533d067ac298c4201064a81b362271428ce2fd2fe5c029d448152a731a0418627f43c1af00fb6645ea0f973e4b406d91ae0d901aaa068b0ac02dd90a010659c0064d11d15b11e8de402950901068841b7336c00590029d4c81069c43ee94e01470001a636e36bd12d064bc1a3f068e4884029cc8813b43323bc676001c7b06edc1db9364463071d402615141381e6a073a81ce4073883b16f018e20bc57c57852e062902e81dc3ee94201))))) (cond (Nat.blt j 29) (cond (Nat.blt j 24) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x41f2b06abc8074941e76075e570799c3992dd2855072f5dcd21fc1c03b2a5414d500feca405885bcc1e28070f01c2e06cd41aff06fdc03aa1941073c94d0cbaa5bb12c123a0ba965804af4007afc1ced075fc1f2506aa401d50981073f81d72c95e64b07b2550641065d003b2594106ca4afc1e63074bc1cbd073af2590424100c96430418a90b953280725790ec106bbc1be7dc6fe4b04c892cbb19486410002619441065dc196b0fec9880400778509eebfb2681063e00073cc1c2f110941dfa077b01973063dc19e1064fd2fc1de60fec948041d62073c0eec196006bd81b20079850f90e81cbe43c06fb4cecba4ea42941a2206ab0bcdd06ba81be26ac2a82fad9fec4a04aa0aa80070b02b41d8190e9cbfc28c1e7507ac01aac73a6c192c6f2283fb196016f9101ea9075f41d3f073ac793b190c2414a6072eb71be52c1067d418f706bb418794716e34e36fd7352af06c9539da3e32e1001801fc1c6846000ca65304b98e881e7006a9d66f52fa07aac1c2762d063d51bdb8435b94a3067b4197d7336818357bb4e506afcafc03218cc1664001f01ec3edd4e0107406299a901b34001c230a46cdf81e6c7310648d2a41ce107a06a8d26e90718d0ec3ee9d2010798c1e652f507a98df81e2400ca65704193323942d38029d50c1064b044641fc064901b9ba01ab0074a9cb019762a25b2 0x4294000a8652041cef36c24ae42d848cccc1afd06cec1e64075f41c76151f4a63b9843109042dd8ca01526310a041ab6001f3106af41beb07894196b0708c195ca98c681063901ab01e72bcda6e93b0436990a01001db54f34a562b42a06add4990c681068c07c0ca52b01af46a000f06efdec41b7106dec1b6d06dac2c5d6190e812ae3e5612881d765280bc0ba5308045d80071e4c441d6233f48ca41e2b065a8036ea04107ad01e7e5654fb0ee152fd4f4f066dc02594cc1484cc1c734764a806ad01c6700dc870042e4ff0280dd03e1fac03729c0106bf01f2436c36b069998c81db40ad22d4fc001e7a0087547041e25065913d881d3f8da85474065a819ae52e63cc9854190403fb2581076c0c80ce01b6efec4109041d2b2f5002065a0e6a0001df30fa001a2a7fc46e068880dc9650904bcd1b0d881a28001d394f953307a9802a1950132f0a8650804be12bd4b402595141066981b28659210a051d50e01aa34e57bb33d33c068dd88e17250e81077881da41a706d9361ba52c137c001e37066c08a8ca40074b52f41dad07ccc1d2f0768419a7064ec39c1b630689d4d41d6f073f4183b061acfd7f9908641070981ee8568073d8032a504173f73b16800b7326041e310b7210804183b72a961a0418621e1074d01d363e652e23a07498c9d50281854960b040071881ee5073cc1da5) (cond (Nat.blt j 22) 0x538cebd2e419ed065c418fd4733f1527631a053a82d484201067b41829001ea0077981ef6068801801ec18419fa53c2c1fa8077f92ec406fc01a6a853940b0418a77fd7ff078d47dc1c085d4c281001db5201fa5077edc4e50778c1ef3078539079f419fd79bd46e1bdc01d509416a267033800b752404b0b75208047c8f9801508481700219514106cc01a2a0086535041b37077941de35215236752f34b736d079f81db7072c1f0154be076f01eec071532079e9bc819ec067a96067c1bb9bc01bf406ed01bbe2d9f0cc86087b83d0190bc81b2e53407790067b3f6076ec1ae30075325043c43064e01abeed86419041c354aa4fd1cbbc636906d9c1d3d07cc00076e01bf006688d6780b75218041abf075b41d6b36a52f4fd06ca4bb59e4d9caf81db1074ed9a5ce994a8172a641a042dcc8201070c0c9504281001a01ee206706ef03cc1aa6068d81b7836006389fa850b75108043a078e146502c1064b8197a063b818b407598d8c57a0237528064d9caa14681065d41da92af2b0015d856c2a54ca017a1360065dc19f9062fc20649418e307cfc1da70758d3c4ab4ab8007dd802dcc9010710039818e8063981de23707e4d86e43b054ec0781da86be066d8021d50c16b90ed4303a80ae43112c07bf81f392ed073d44981b3566d6670e4068addec18690bd0ea4f90003fb25412e2 (cond (Nat.blt j 23) 0x137b5681660018e7401d41d7f073869f20ca810ba7218040079c9b901e7a6ae5aaa7dc86a0403210d41c84e93b046941d280649f5fb21a81daec86a0592a0ca81075d1d7699281001ee8068901e6a6ac28b07ad0276853a07680d941d74151c419220728006e7075f41feb07b9c1a23079a5aac9281e710c1f7265a832a041a66073806cc7001ae342d6bf07b941a210799daa47201d793fa181cbf75a832a069b20ca81075bc2e98860133f216430a041d79071cdae52e0007b8019fc07989a903250ca010098437059e01eaa07f992e01801b7e062c81878467071da90b246c1061cc5075d4cea9db652c1075a01cf775a432a07693a4ec101ac549d2c08002d81f7306de0187206de81874079801f6507cb81d642403f7214106a94187f272fd84219045e80361514106dfc0361d40100d8650041d3d075975d3a4ec1d64e93b052a13cdaa4cb81d69001f3d20372196016b13634f1001eae067a81e3067200986410419f107ed529c1b6f25a8cfec18ad062bc187f2ee07c8c1b27842931b04193c061d0183a069e846ae3a34ee56ced86439051f53d400a807c801d36078b1bd81fae0c19fa3276ac075883721d60107716d013a949d9068106cb41933079d4024c4141001eab06fdc1ae106abc1a710628c18af0608c2a50ca0107be81e3c6f8067a0025908c10096433055800190c801 0x4007cf4257a071f01af2068e01eaa060b81d2e5665b2072d93991f81bf407b9818f0004ac857f07cf01eaf07adc1a650b07710a972506f72f5240097437041d2807aa00321ccc10c1ae71fb071dc1ea90629c1c23067d41ea17b37b574c932a05bc007755e987c963a04ffc1d2a0096425054fc1823072b41bf74e50649d390012407ac01aa607ec41dba07cd41ea8069801f3b07ce5db15d9d902a4289bf81a13f41a41cb8062881af8074801ae2074a07a9dc97997910d01ae47740c1b242e47783fd5a206fa0192c6ec3b8073e8ee7723e4ec1001ea6068f81f37762066067073f91b0191bf938418c1924062073e9e900075dc1a3d07cd86074cc1d2f074a41a39078a418a17b30699c7217852981a690739c4434637078e429821578d4f14ec1ca1068cc0521640b041c7f07b001ca4062881a3207a800075cc1db7068d41d2f068e41f3200dc984041e24069881d247ae00ca833042ea0ca015ba47f073801a62074a0187a074a8283407ac0187e6300ae64a076a01eb446c101c7000864030485d90281068a8ddd0a01c6c067a80076c4cf69db212c1360066e806f507ec9bb51941e796b307bdc1be37b107a841e81daf6403650d4107be01be40a0981a3673465bf81ffe06eb0021d49413b3394dc1b7b3a907b8c024c40c1072b05774081cee4ee07606ed818b01ac0645a237a))) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x44d819a6325071d0187c001e331c1ee706594286000dc982041db733b6590241198cc372596010a09c1eee0b764380659484241076b84c01f2069ce8007a8dfe41dad07c9c00900d8001ea176b076ac1efd0028ba06106ab928c1cf20621b742516b07690307be82a594e0106aac1cfb001a3e68bc99b8007ac4707cec1aa70b86408041aa807bd18981ef62927908459c1da0075f0bc18359b0007ef81eaf07ee028b5201abb06ae4919784037260010dc9858041e23076a0f6c507ca41efdc943109041d7807337f073b0019500c106a841aa307bbc1ef121060006b901932073b01f28077001fb816d0098643040325914106ac41fb007f941af306bc41ced5b9076881a7f07be41eb107bb4c07ca41a21865c32b04de480739930fe069f0036591416f163307ba765b90ec1075c0197495c432a07b650c241dc4fe3b0429c1d3707c8765b8cac10019630659c0325094100c9321040069da614842410ba852804407ab81eaa965c43b040310c8c1073b9681b880a65210905c00a8656041cb5001ef60ec118c004e8c964309041a6c07bd03aa5970cac162d001fa10097637041d3107ac4807adc1ebf0a1cc287507ced6841f7606be41aa906aec1835c963109055d81faa06cc1499c995f95f05e83063d81eec4a407383b658c241156ec006fe3fb0c82414e9d86ec3b056c82a18c601 0x428c5d419e543806ae41db7076e41dbb0600bf06384fc1e8dfbd90f5077f80066297dc1ab806bc819e407d80207db02b4594007bec282a0a0b0194025d91c120025d00c106bac1f3b009864704026100c106b952c8025500c106bb81ab20a0d01de8077981de20ba0bd064f018e23366286a606cc86e4186a6b867a6ec85c932a053b1e0a8521804007bcc28240a089d4ae101a41ae906bac1f370a5439076d41db307cd42077941de30b7064e418bf3336256a306cbc1d2b6b51e05f600306ba01f360a0c01f620ab0a313b1b5074a819ba676076b82a1902010e101a1850a2b81de65f0076e81f6007ce02a41db80a11394e407ed81d2800753240419b7072841dab875d93b042f81dfb7a6d86e93b040582074c17d01dbe064c83019bd8cc7bc1d27002c54cc6cd2ac1d2c076d17f0ca97b41d226e41b7dc86409059e405178c1d26074b01e7c0a1c41da80b3097c10076e81db806b90192e063d81d206601eb5c1f2e581ae0074c00078846ac1e7b0a1c01da70b20b107ef01e655e2076f41f2f101d270086433041d603b906b801f68066c01da0076881da40a8460062a82f9db01de7da8e93b0405e4076b01dba07cb01f3207cd04a42ea1920177b187765071bc0310c881075e803250d412f9081d7f72d070066a41abb139018e98d81ded0b86328041d8007ff01cf67aa7ac065064) (cond (Nat.blt j 27) 0x402e9d5012c1fa2061b029606be254b81deca76c93b04e1a012f37c56fa5c932a07b618c2410769c286a7ef4a207a841db13bbda7e96b04d7e4a74c93b0400a18c307de11e81df4341eaa15ae14a028bf301ffa0a1c01ea6078981e200f8065e018a80b11726326a487c943a041d6b06bbc1ae9215a44a402c1ea80dad8286e07a901dfa06ca14d41d76081e2806cb98c55edae01dbc46006ae8007de58e41863631007d02861201ff606cc8907a981ffc0a0cc286c07a881bb206ce8b981d6207dd01efc061b01cee0097603041abf21a960a041e24562061f01afe067803ee8860107dd439a9f24ca8107db98f1ed848b61f98ec13a67bd217430a04196c002079fd8ec1d3d06be41f6b063d418ef077e41def0ba07db4007ca0d1c1dfa077e01b240ef065b8fec18f6181841f81afe06a0c0190414167d06bfc1d81f6d00b07ae828af077983c45077e01934077c81f300a3a4187a074f81ae2821940b0419b90ba8218040201eb7081df10629c1dfe077bc1b41a42801af907d9c01c1f2c07dc81f6a067c81b6c077f457a40620778019ea0c5e8286f77c67ad94ec3b041db9065073001f7006da81dfb141f2a067c01a81afa07f07c643980190c14107ccd89ddd40078e07881a0307ca019ee0096437041de507d941f6b07db41eb10a2981dbd0e80e707fc81e7b0a0ec1baf7e97eb0a4 (cond (Nat.blt j 28) 0x1073f41cff0a5a52a81d710a4c42ea18a014750ba8638041cf50086521041ae6653852b041d65079e81fb3215efb65042411fa0028ac07df540a2ec1d690a5e41cf96f10a5b43d94e070a1a41bab06efc1bbb101f3b53e26c0779c1cbb06ff5abc286506ee41ba71e622672353d06c9c1bed0789d2adafc20a1c01fa523907aa87e8186d061bd2b5bf4183d06ef47dc19a1220029f214e814aa06eec1ae76fb071f4186d0028a90f306c981d6c072a01caa079d5ab3b65906411e273507dd4007de0021950417eba85d94b042e194e016f706fc40074c0c9d90281063ec2d4c82010028a00098645041f7e1b916006be81d7647e47a00606186193246c12271ae07da86dc08643209041cb807ef149d0c6811b400287b0a1e48b818c28a607de01ee007af0189b6ee641fae53e0fc4b0078b01e2a5c1fb21231ac07ba11e18892b40329ccc1679671101e23078941e27dc7f93b041f1fd01820077885fc4a84f53844f82e9d0a01793008a9f07af028a24c3fd7f99d81eb807b901f74786a12a41fae5dba8c076cb727f8ec1077ec813ba7c962a069f250a815e7421930b042a18860107642180761b8cac1068adfdc0584076a81a245c287a07ac0b0f707af01f6c07ad0681284f07e9818706e20076212044a97841afd0fd0a864280402140a1dc1ead0f407ae41f6907ac5317d47e6635f366b 0x41b81d3906a841c6b225255c8025084c126500b532404187753f875d94b041d28fe94219041ee62a7068b44076fc632006f941f2b6f107cdd0929db24ac106de92fc1e36862c91b04006d27a1029701ff069f8287e071908fc1d660a4dcb0a6899d81d3c074c87f81a36069eb725086411a53291e30028e306512d077901dba2fb067b01f267e47346ec0fc07cc93dc00a3881fb306a06f84807fe44b15b81901f6f0e54773f35bb0a481cfc700654130450a1e81bee06ef07eddd9ea028222a1076e08ec9ac1cf8067e81d4c4201076d41b290094323041db242706289cc1f8018019e63bd07ee08cdca94c6810028bd07eb819433ee0a3ec3816d81f6a0a3b1806fc1ac41bbc1277266e0070b81bfa6ba6b75a507ff81da607aa559d591da8006408fb42fc1f6906eec1cbd078dc1cb96bf0a1d47d88d95b49981ceb0029a80a5f029ac074d040c1b384c1cbe074a14dd90a8107d94008293c07db81f6c07da81f6638007ea428b807b8c181a0a5e41daf0a69448959130a0b41fb307cf41eff4b50759428e7075dc1d2500ca843041d740a4d8296e00c86410454ae061cc1cbb101c23072c41b3307da41f654137af7ed6ae07a881bf90ca078b41aeb06bcc9ec8a819a9067e41be3962c41b05bf8006dbc8841ca75a12206fd064c41d6901b07e90e07be828e2075c02ea14e01072dc297f)))) (cond (Nat.blt j 34) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x429bf6b30a422c222076a400a484ad82a560a4b81f640600a6b08ec5ac1bfc0708019c29be6b21c1cf407291e078a8d841a3606ad01de64f906ce047786aa0b97224b70819ea06cf17981b34278239069988e800a80dddc1b2d0a05c8e48e01b335e506ced7d17bd3fc1ffd62a52a861a041baa002981b2b0a0d5bb41b3900965350419e67e0512cc8d97b14a9d868107fe400a3ecac028c5941dfc06fe900a4fc9e01f6606fd9a0610a6e1ab0296d062a06772062a9bac1cfe0708818b422a7bc3764b1081dee501a30067f9ac41a786ea07b07fe08d17dc5079d000a3e82881bf7164077edba818b3073f41f01df10600a5b187fb07a469b210e813f723207fd94a98c68152a741a041d2c079c1b997cc007e0a3d818a3078077b4b0a48c1f390a4e950a5a1c0a6cda9c1d6d0a11028f41ff081de951fdc1d93c46d5add3d41e71079952843001f41f645290a59db0a6c9a981d6c0a0067e1a801d53d01b6e074079c01bac4a0079929d3246c10080a4801f3607d8949d9081de6067d99f81cd3c81b6c07207706ea81e620028f21c1bef2210a3fd9edbcc1f3507d85498187f074077a5daa10e815c296300e984504abf61fa52c152b081e3e06e981b428220ae6b05bc23b07698196e001d940a6ad9fc1d670076424053941bec070208981a320028ec0742c29772260a28c28a54829a967d 0x4009307dfc1f829760a0f51a41da9069bd3f01cbb063b400a4dc2fd207ef01de40a2b01bf40a3f41fa607df81f429f46e80b90652108058bc9bd3f01aeb06d069b4a075d41cc18eb4fa865c92b044078b01e28532068f818361fe7a607c9c28aeda8e94b041be9658210a041a7207a881afe002e8b9cd07de58ac1ae70780a7bdb8c606f0639d3d81aeb076e41dab073bc1efe5b8061dc757026b2018a3073b428f807e854f819e70ba8428054f82e90ca010c18e722c0a2a41f2206f941e7f22b842c91b041a7c062908b4ea81db000df5c9ddcd5ac00b50730a7a9af81da6201f74626073a81ef906b896cc187200ba866055a94b81901f2a06b941daf07ec41db94f20698c99402d50901073a828f107de81a68061f8683b2508641077fcc9828ad5361b1d84ec3b041a78075f818a0daec98a041f3b07bea99364ec1223720002b81b029e36b7075fc19429b10dca41cbf070c41c63072e418f30749d7e13f96d029330a095bfc8dc1df1077bc1d6d23f6f9069add8761bb12c16ae7260029240ac2b90630a6bc1a829e16b5075f45b8297606ffc8f829bf6442370c8f48c81e6122c06fd4277b2a95b237f070ac00ab0a48c18829ae23d0c8d85b41bfe601a429e06b40a5d4223c2310798028a60a4c01f66075e81f720ae5370e06fc0a80029220aa0818429ad23c235062bd89d7068) (cond (Nat.blt j 32) 0x69d7712c10c1f63073c81a9f9004d17b90b60a29c30a1c47a52079941e3b06aa418a70b865280400a5b913dedc6e1025806907ed42d01dbf5f8532075a4d0798c1aa547f7fb14309d8418a7062adfdc1f3a3376375f532100296d0f53220685c1dbe531075a04076410804f0b207ecce2c1e6106a8d1f5fac6d870a19c1b2b0a6c81ee376400c941304363407cdc1ba07f433036306ac81e301000a5a83c8bfc6d1434b7b35f40b006507ec4c241e3f06a851edfdc6ddfa57f41dbb52e0759450a1941b29071cc18a507cd840a1fd9982f81ee106dfe54b106c163232e06ac1fcb65790ec13601400a59cbf01c7007ccc806289129ec17c42b41881fae246078f01a7e4787f45fa069f01db852b073d8bb46c4032590411b4ed9631907f90c824162333c004310305fb01eba62c00c741db3526073c4ba0310283d06c8dcec03250cc1061f01d7a003a026c1fa7281dad0a60a7f5bc41db90a5f828653af4712a0073d41a772e6078d46989dcb80afc1d7500293f089686a46a818f47a85230a1901db00039990a0e429029fb6ef076dc77a3081aff0738418f119357c00293d2f20e519e8869c1c381d807e90296c07da828380a30a1d02fc1e3453a00a8641044074bc183737c06dc614a506c1078901e203201b3560060818cd5841aa4766d65e43b0400d4063b818ea063e93f54fc1daa (cond (Nat.blt j 33) 0x10029b600986130400a6d8025d84c1004e8010840810193651380a2d5fd4f6780a2c42931079cc014c808100853200440a4b428ef0a1ec1ef52275b37f70608d6d028a907eec8989a9ee4207684fb81be3079ccdcc1d41af700287e1352428bc07ab81aba065a81aac07a81db818b2062d01efc060d81af606dd0dc9ca1506810141330a1f131c80a2e02a645a30a99828aa299cc28ac0a2c09073981f77073b9fa828a607ee088c196818293907df41fb13770dfd08901cf0077912d0f0a4c01f2a0fd962805800cf84c41d7c074b0fa41bbe06da81e6e4aba65e43b069f594a815ad06e7b200f0a1dce33b12e00654270401d908810a2c4021d50410086522059a828a30a8f428a1072f41f6e07395f847e8193f0a1f428a97e35b7073ad47ef0d865280428a6eda7549051cc296207ea01f7e00fda950403b61941081ce37e7075c41d213be06ecc1b3f0798cd8c1941ae70061256650a1f81ce07bc0a1e02a365753c03b724417b31f5076d5294292100dc936041efafd9310904806efc1abd33f0030a7b400828692ba003fc2f428ae0720a1c81fbe061077902a2e56f6987e02828781f000c9653041cb57b307d881cb91c1b371403725181076b91f88dc28fa07bd3b64c4241962c31b041bb806ad8ce0006d07ee430a2cc1caf5537bb142873072dc2938701dbf5a70b80a2a418a9 0x419a10a0e01db5068062e4292a57712c10b40780a5c02aec0a6886e01f2443f0ba953805b4680712c1bb506baffb108641d95ec4b0400ac801bc2bc29760640a5a0296c0aab42e02ae80a5f83062c00372510143b0f1079cc183e076942832061fc1da90a6ec29610a3ac1ef31b343a07ef571b206d06ea400abd019c297c0a5981f4296a062a82b42a829740a7062075c81d60062e829600a3a828722bd1350aafc1ef2101e38068881a260a4b99982a6b061c0232106d902e41f383b1065b01ae8001cb507f841e6d06b9cec1e90ca10428107ec81c280028e70aaf01c7f071ec1b332fe003a488801e83b40079cfb803f34e300fc939003f1dcfe96a0403ef43200fbb73ee92810038419e0003801a3b002f41a3e002f919800bd3bb002f1d6190a81002e9ca190681002e14a190681006d10d884281002d08e400b26bb002c9d8800af260002bc29800ae0b7002b5bb000ad0b864280400ab1b7002a11bc00a9661002a07fc00a708641080400a30b000688efc01a15f100680cc4017f6f0005f82d084201005f1e94007ff4032a58c1001ffc00ca86304007fe4032a50c1001ff81370029ec1e60028bc7a50028bb3a60028ba00965430400a7a4025d8cc1001b802194c8100283e00cb43104006b00864320400687800a2c4032d084100198021908810018970028aa5400a2a401950941))) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x418bc06899c84182917b843c91b041a2d0a6d42a2d0043106041b21d324ec10a74308057b48b01a6e0ae060b81bf406298400ef9ce42a3d6f9875dc4b041ef0070f0ff418ac0a2842b01f245bfd84e93b041d3506fc41ff1174002a240a5b828e80782f90aac01ea838fc01ce207ac81b300c1ff07fe852910b056e0f8000a39829b806a085bc3905c5fd819f4062c0006ccc1c636aa528410a04ef4007506a063c428e3002c019ba0aab82960076a1cc02a32075b81920068e819620ac9829fa0a6f0296a72c07cf909dcb9cec1f7c07dc8193007a9802614dc10730a1c2ea3a5ac16760c1fe8071b81c3e06bf970b8310804cd01c6101edc183833306dd800a7dc297b0a5dc1cc2e018bb4019b9062d429710a28cbb8249cac1f39068cc1a370e80e90a6d4293f67c3320a9f018a10ea00f0acc029740bd0a6901c429760a5e818be07a88907ce05e4607b7260054102065930c6c1066c1690f881872590c6410a7dcbd81ff1758631a041ae0002975062e440b80a5fcaec1b429712819b3062bc287d0a5ac2dc297d06694283c0aca41e02b2b0a5bc1ac297746406107744ebc1bb306ee419ad1bc0a6c50e508c1f65065b41afb0f3061ec182f0a1b99d81f370a8ca99750ec100da7650400a5b803259541079e41db10b40a5ecadc1a46066bc18ab0a3c41ef90a1e429670a7842cc2979 0x10a4c8292e0a7a029720658018ec6a82c2d50420154a861a046432610b049a01d3b53a862a041ce453a762a041eb30a0dd9b81d7f437620a0400a0e7b6184241074e1529d8681064959a801401904041072b4283500b5326041d340e80a5e87a4283801477332b484b4e0a7fc29f70a90aa084063f4fe019f10be0ab7e3060d418367360aad018f1063bc1eef0698c1a3b068cdb0a3060f86c173ed0a7ac2a6365898186c26506a9c39c1867070b418bf74000c941404282b3407700a7e81a783330a48829f40a60dc4328042f029fb129082a41c736e6060c41f6106dbc18eb1aa068bc6b000a4802ae80b00a9fc291db81a780e36ee3f90ac852931b045a3a590424107ba028a9063a36a3a5ac1068ac1a2d00c8437041b6a072994a10c6813709643109041c7c528310a04070399d981fb207ea02a960649829ac0a4d9ab81f3e0e56776a20bb101978064c9ea4282e0094103041fff0729614b246c106cd8c9c1c01a6c12400293b0aaf42ab45bf0a5dc1f6b069ac7f407624c2ab30a5d81a6a082b6e07eb8299206488293a1fc0aaf01f6a01d842ab20a5d41a690a5e4037251c12f80ada16f02e1007eb0187c0a8b829e40760752c18ea3e5066f82ac1e1ec018220608c2aa1062f01ebc0688083ba06cf8307fe8dbc182876a061e9dc01922ed86319041833062ac0074062e819fe075) (cond (Nat.blt j 37) 0x10a00a8c000a98ca0a8f41b2712643a07a9c1ae10a9941ae30af8c4c4390296b0a437c0a1ec1a050084320047ccefc1cec081bb872f12d463070072071002b310a0fc1fa9852930b041cba461003ac59610b106c1061d81a74064c000a8dc1b210e90aef44ac2a3f065cc1aab0fe0eb0608c1875061d818a70abd0192f063fdce80372118107ced84319059902aa1002b660aac81dee077a81df607b881ffe079b81e620bf0a6e02a300acc02a7207ea829e02c1b3e078a01a2413900ca43304912c00b4324047a82a3a0a8d01ca812400ba944041a7106bc41b2b06acc4842aec062a029f70a4fca0a8941aa56ee070adff599999000aab81dea077981a367ac06d0aca829bc078900365514128d841ebdc96d95b041924079a060b90a9b04bc2a2a07e9040aed02a360a8b84881b28069c01af00ac8829f40a4f210a586c1062901a270a885fe41c2766a66127b061f43f418f50718f61398ec1001f4cf429af079942a270b607e8403990d4107ae01cec13c13e00c9647044881cfb075941d3d06fcc1bf15fa0a6ac29a9482c42ae4067fc2cc3e41cf752a961a0429ea0a7b019a2063c1cac18a40a6eb61f992c10b00a6ec1b210a5ec197507585a9007a20fb404902a680a6a81af00ba96480419b3066bc2b710a9a42a250a6ac29b90a6bc3856e81aff75a964a04182f07cd02978 (cond (Nat.blt j 38) 0x402c39430a49829e907ea42b6d0679c19b93712b37e113e12b0a08c5843ec1be10a2c47c818230728419e3121081db77ed01bb54bc7c87d80065d41930068bc02029bc07f90297e18282c071b9bf45841c720a6c02a320a0e028360a0d0283216e06da85b41aa60a89019e00a48c19e4066db657992c1101bfb65842410a2a01d3c952c61b044ec1c7b011fdf981bb407fb000c29b7071b4297906a94032551410a9a819b00a7f82901b640ff0a0c800bb102bbf0a9ec29e30a6fc4a05b04c85c02bff065d5ee81828066949fdcb72994864107c8829b40a4f01aec7300aea41fbc064ebb59486410eb06ec4fa91e81c270b87310a1f400b85d32030a6c829a60a5d01fba0adf42b3c0a091ca81b2e0a0b82c9bcc4dc207c807cc18253a5067c800b75820a6c41fb94870a6942b7c0a08dca41b2d0a0b42c5bc84d848c4f02ba607f067cc1fef6f57bf064f42d819ad0a1edcbc1f819b517f3e8070e41c2b068c41fff0060aff01f7e16e442b74066804904b8282c076a85881b2a06cb80325910107dcc19f1067b43c82baf00b54260429f60a7b0192a1320f606cf0186d0a5b029b60acb42a260a6c1b98296422b06900da74405f0650612a8075ec18fb69d864100c0af942a3f1281330f10f206ca50f01f7907aa43065ec912606ad4187d061f818b4064e4193707cdc1aa3064bc031d08c1 0x40083241fe60030695c18b800306f071a000c2abd0030ab8800c1b01b790035974ce06b062d400c1d400819e80020a5d802d740e063067509301a41e8f481e7c06c907c9842190403b659410acb1c8c4ec642190590b0c6c1066c8292406c9818230aac81f30064cccb01af21ae064b81cfa073d019a65a227d42c00a0622c96f2610c6410aca018ae06db81b280aac3718c4241062a00142aa0007581af5006381b260066cd0b40056c1eba0061a90061c18a00050aacc0102aba0030abec0082c3600f0d4077ac28750a8c41b61004541ba20030a8c40082aa200e3bd08014d448b1a0a4f440c19b0067f05c42a345552a18a8117d00d062d4ba1fd85c418610a0e0038a3b92295c293a07ac41f33066b45ec5b920022c1fb4004174006078f00201ee500707c880181f390050acbc0102b300030acf400c2b380035019660020abfc00ec0a6a070b0802aa216e06dd0409fac516b130011182a7912a0a69c2aa106dcc2bff16d3c19a9066ac584293e475d8ec96a048d803c29a5102a7f06dc45801e790a4a818a4064bc2bfd16b0a8e4dd819eb0edc964219042ae213b12c3e147c16407689ca18c6811e906ebc030398a0a7801fe80a6882a360a0c01c727211651429f81351f606691f9429ea082a2866c57107d881db84a74a852f))))))

theorem ok : empty (outer blk 39 700 40 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 39 700 40 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 13 14 15 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 11 13 14 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> cases h 10 12 13 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2765]
      cases h 7 8 10 <;> cases h 10 12 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 3 4 5 <;> decide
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
