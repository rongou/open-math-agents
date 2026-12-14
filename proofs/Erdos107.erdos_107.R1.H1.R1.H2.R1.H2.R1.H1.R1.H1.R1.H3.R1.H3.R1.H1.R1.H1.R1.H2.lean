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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,true)],[(3567,true)],[(1930,true)],[(2765,true)],[(837,false)]]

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
  (cond (Nat.blt j 27) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x400a500ba9630400a300ba9610406403a6194101700d9861040540326194101300c9861040441e402e6194100f00a98610403c0325d84100d07300b97650400a400d87650400a200d87630400a000c876104007e00a876104007c0e1009876504007a0bf00987630405802e1d481003e002a1d501003d802a1d481002dc0261d5c1002d40261d54101b00b96560406402e59501002d002dd9501002c8025d940100400b8746040000009f0402e1d0810038c02a1d1010038402a1d081002880261d1c1002800261d141001f80261d0c100400b9646040000006f0402e59101012008764704007a0076546040078007654404007600765420400ac00a873204006d009873704006b009873504010021d8d4100000003c1008763304006900765360400670076534040065007653204006a00e543504006800c543504006600c543304006400b5431040062009543504006000954330407802550c4101c00754350406801d50cc101800754310405801950d4101400654330404801950c410018402a1c88100000007c100987250401001d949810000000bc10076524040180150c9c1004005432504000000ef040150c8c101500932150404c024c84c101100632150403c014c854100d00532130402c010c84c1009004321104000000cf0402a1c0810040032107040000008f0400c840c1 (cond (Nat.blt j 2) 0x431d95201008ec2dd95201008e429d95201004d03f728e01004c83729ce01009ac2ea1ce01009a42a1d4e01006c82e594e01008b42dd94e01008ac29d94e01005f42e1d0e01008fc2a1d0e01006a02e590e01004803f728a01003f83729ca01008dc2ea1ca01003e837294a01008cc2a1d4a01005f02e594a01007dc2dd94a01007d429d94a01003c037290a01005942e1d0a010089c2a1d0a01005c02e590a01007ac1d950a01004f42e1cca01007fc2a1cca01005a02e58ca010078c1d94ca01007e42ea1c601005882e594601006f42dd94601007cc2a1d0601004f02e590601006dc1d950601004e02e58c601006cc1d94c601007a42a1c8601006bc1d948601007942ea1c2010078c2a1d4201006a42dd942010069c1d950201004a02e58c2010068c1d94c201006841d948201004882e584201005f41d944201001d403fb704100500000bf0403fb6d010000002bc106f00edcb504007000fdca404006e00fdca204006c00dcba004006700edc9504006500edc9304006600dca9604006100edc8504018036a600100400ca984040000003f0402ea610101b00dca720404c02ea5d01005c8036a1c81005c0036a1c01005b802ea1d01004bc03661cc1004b403661c41004ac03261d41004a403261cc10049c03261c410049458802a61c4100000017c100edc6304000000df0403729881 0x198731090402aa9863109040374e54310904037265431090403a6fe321090403a4ec321090403a2e9321090403a0c93210904037e983210904037c973210904037af632109040378e632109040376c6321090403749632109040372e532109040370c53210904036e953210904036c653210904036a3345432109040086f401b61b30fedba80401b10fed9880400c6c40372dc81006c06b43fb6de01006ac3fb69e01007f43f729e010069c3fb65e01007cc3faa5e01007c43eea5e01006843fb61e01009a85f83fae1e01009a06803b6e1e01009985f4372e1e0100ca03f6a1e0100c983b6a1e010021aa00c8c7a0372a1e0100c843eea1e0100317200dcb6204017116e0fedb6804016c0feda680401be0fdca680401680fed9680402601690edb9680400c5980372d481005945883fb6d601005803fb69601006c83f729601004ec3fae9601004e83fb61601005c02ea61601006a83729d601006882ea5d60100b842ea1d601004c03fb59601006883729960100a8c2e9d960100312c00dcb4204012b1280fedb480401260feda480401780fdca480401210feba480401200fed8480400fe0fed7480400fb0feb74804016e0dca7480402a70da87480402a50ba87480400f40fed6480401660dca6480400ef0feb5480401620dca54804016e0b985480402790a875480401e20b9654804023d)) (cond (Nat.blt j 4) 0x403be98642190404befec32190404bcfdc32190404ba377edc32190404b8171cba32190404b6fe932190404b4ed932190404b2ec932190404b0dc932190404ae1a6ca932190404acc9832190404aaca732190404a8c9732190404a646498732190404a4fe632190404a2ed632190404a0ec6321904047eca6321904047ce96321904047ad963219040478c96321904047637498632190404743ed8763219040472fe53219040470ed5321904046eec5321904046cdc5321904046aca53219040468e953219040466c95321904046498532190404629753219040460875321904043ee65321904043cd65321904043ac6532190404389653219040436179cb4321904043498432190404328743219040430964321904042e3f8e54321904042c3f6d54321904042a3f4c5432190404283f295432190404263f065432190402e1edc960904037b3e0c9876090402bdedc95090402fce9865090402b9edc93090402b7edc63090400f0ca963090402f4c98630904036d3b298763090402afedc53090403ae98753090402ec98653090403b696543090402a7edc92090402a5edc62090402a3edc52090400bdca852090402e0986320904027dedc9109040077cba9109040279edc61090400b3ca861090402b6e98610904032f3749876109040271edc51090402b0986510904026dedc310904036c (cond (Nat.blt j 5) 0x1016fbfa550e41016f3b6550e41016ebb2550e41016e0b9b2a550e41016dbb6150e41016d3a6150e41016cb26150e41016c329d50e41016bb25d50e41016b168261d50e41016abf9950e41016a3b5950e410169bb1950e410169371950e4101688ad72d950e410168329950e41015fba5950e41015f325950e41015e92ba61950e41011afb7258a41011a7b7218a410119fb71d8a410148559b261d8a410118fb7254a4101187b71d4a4101583261d4a41010f7b7194a41011f326194a41010e7b7250a41010dfb71d0a41014dba61d0a41014d3661d0a41014cb261d0a41010bfb7190a410098b2e190a410099f2a190a41011aba6190a41011a366190a410119b26190a41012fd49261d90a4101087b718ca4100fffb725864100ff7b721864100fefb71d8641012d7b61d8641012cd3e3a61d8641012c53db261d864100fcfb725464100fc7b721464100fbfb71d464100fb7b7194641010b3a6194641010ab2619464100f9fb724c64100f97b71cc64100f8fb718c641007f32a58c641011ed38261d8c64100ef7b714c641012f261d4c64100fea6194c641013932550c6410138a5950c64100ecfb724864100ec7b71c8641012c3a61c8641012bb261c86410079f2a18864100fab261886410118d2a261d8864100e97b71486410129261d4864100f8a619486410128261d08641 0x589a1924c6c101b921ca4c6c10188a18a4c6c101882196486c101afa1d2486c101bf98ca486c101aea1e54c68101ae21e50868101be14c9d86c101bd90c9d86c101add09d9468101ad5bc8c9d9468101bc10c9946c101bb94c98c6c101aaa1d6582c101aa21d2582c101ac950e582c101a921ca582c101a8a1c6582c101b88c86582c1019fa1ca542c101af8c86542c1016ea1964c2c1016e21924c2c1016da18a4c2c1016d21864c2c1016ca196482c1016c2196442c1019ba1d2442c1016b218e442c1016aa18a442c1019a21e5082810199a1e544281019921e4c428101a90c85d82c101994c9d942810198c85d94281019f8c85942c1019990c9442c1015e94dfb725da41017c54d7b721da41017bd8d3b661da41017b58cbb261da41017ad8c37261da41014b7b7259641014afb7219641014a7b72592410178d8a3261d924101497b7258e410148fb7218e4101487b71d8e41016efb61d8e41016e57fba61d8e41016dd7f3661d8e41016d57eb261d8e41013dfb7254e41013d7b7214e41017d3a61d4e41017cb261d4e41013bfb7194e4100ca72a194e41014b3a6194e41014ab26194e410139fb7250e4101397b71d0e4101793a61d0e410178b261d0e41012ffb7190e4100be32a590e4100bdf2a190e41013eb26190e41015cd6e261d90e41017892d7b7150e4101780abf2e950e41))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x4056bb5d862a0405a3b4d862a0405a1b4d762a0404fab7d952a0404f8b7d852a04057bb4d852a0404f4b7d652a040577b4d652a0404f0b7d942a0404eeb7d642a0404ecb7d542a04056fb4d932a0404e1ba7c92b0404ffa85c92b0404e2b75c92b0404bbba4c92b0404beb74c92b0404b7ba7c32b0407ba987c32b0404f3a86c32b040771876c32b0404afba4c32b0404fdb54c32b040535b4c872a0404e9a8c952a040531b4c852a0404e5a8c942a0404e3a8c642a0404e1a8c932a0404a4b7c932a040527b4c932a0404ebb5c832a040523b4c832a0404b7a8c632a0404ffb4c632a040778874962b040776874952b0406b4864952b04072d772876932b040770875932b0406ae865932b04076c874932b0406aa864932b040768879532a040766879432a040769437652a0406fd876c91b04047ba83c91b040479a82c91b0404e1b42c91b04077c832c91b04077a632c91b040778532c91b0404b9b42c61b040774532c61b040772532c31b04077032c951a0406b476e32b961a04076c32b431a04076a32a961a040726875961b040730543961b040722872961b040762832961b040760732961b04073e532961b04063a864951b040638863951b0406f6872951b040634862951b040734832951b040732632951b040730432951b0406a76ec876931b04062a865931b0406e8874931b040 (cond (Nat.blt j 8) 0x1b4d853a040627ba8c93b040625ba7c93b040623ba6c93b04063ab86c93b04063fa86c93b040062f61db24ec1017eee9724ec1018e6a1724ec1017dee9324ec1018d6a1324ec1017e2dd324ec1001922661b54c93b0400648295324ec10018fe854c93b040063f1d5324ec10018fa654c93b0405e7ba6c83b040625a86c83b040623a84c83b040063ca95320ec10018f0854c73b0405bdba8c63b0400638261f18ec1016e6e9718ec10018e8a54c63b0400639a55318ec10018e4854c63b0405b1ba8c53b040062d261f14ec10018b2987c43b040062f153260e81016a6eb258e810179ea3258e81018bed3258e810018b454c963a04062bb4c863a04057fbac953a0405bda8c953a0405a0b7c953a040623b4c953a040621b4c853a0405ffb4c753a0405b3a8c943a0407fea5b963a0407fc74b963a0407fa061f952e58e8100187c754a93b040061e9952a4ec1001878754a83b040061d9952a0ec10018a5061d152a1ce8100187254a963a040061c152a18e8100186e54a763a0407fb061821da60ec100183e875963b040060f21d258ec1001866854963b04006191d5258ec1001862654963b0407ef060d21da54ec1001832874953b040770864953b040060e995250ec101caf7178cac1016c6d36a0a81016bed3660a81016b6d361ca81016aed3698a8101492df658a810148adf618a81 0x6e369528101d82df65528101cfadf61528101cf2df59528101cceea3252c101cc6e9f252c101cbeea3192c1001a32987c64b040068c261f152c101da6a1b152c101c9eeb21d28101dd6d721d28101c8eeb25928101d86a325928101c92df25928101db6d725928101c82df21928101be6eb1d928101bdeeb25528101cd6a325528101be2df25528101bdadf21528101bbeeb1d528101bb6eb19528101caea319528101bbadf1952810019f8d54ec3b040063a7727a4ec10018e7dc8e93b0400639771fa4ec10018e3dc6e93b04006387717a4ec10019ecd54e93b040067a9953a4ec10018bbdc9e63b040062e772398ec10018b7dc7e63b0400678b55398ec10019e0954e63b040062c772794ec10018afdc7e53b040062b771b94ec10019b854ec93a0406a6ba8dc3b0406a4ba7dc3b0406b8b86dc3b0406edb95dc3b04067eba4dc3b0406a2b74dc3b040066a9baed5370ec10019a8a54dc3b0400669a15370ec1019d2ea364ec1019cae9f64ec101a9ae1b64ec1019d2ddb64ec100192b876d93b040670b75d93b0406adb65d93b040666ba4d93b04066ab74d93b040065c9aced5364ec1001970a54d93b040065ba15364ec100196c654d93b040065aa95358ec100183e87dca3a0406e1b4dc93a0406bfb4d983a0406bdb4d873a0406bbb4da63a040634b7d963a0406b7b4d863a0406b5)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x100186aba7dc5b04006db261f716c1001866ba6dc5b040061eae1b716c1001862ba8d95b04006182ea3596c100183eba7d65b040069881862b7dca5a040069821f729681001838badc95a040060f2df72568100183ab7da95a040060caeb721681001836b7dc85a040060d2df6a168100182cbad985a040060c2df661681001828badc75a0400609aeb65d681001824bad875a0400608aeb719681001826b7dc65a04006092df69968101ff2eb659681001820b7d965a0407f8bad865a0407fcb7d865a0407f3ba8c95b0407f1ba6c95b040060a2e1b256c100182da86c95b0407ebba9c65b0407e9ba8c65b0407e7ba7c65b04006baa61f196c101f8eeb25d68101f86eb21d68101efeeb25968101ff6a325968101f82df25968101ee6eb21968101ef2df219681001abf7b5bac765a04006982a2e59681001a3ea7b965a040066cf71f992c10019b1dc9e54b040066bf723952c10019addc7e54b04006ab261f952c10019a9dc6e54b0407a4ba8dc4b0407a2ba8d54b04006a9261f552c10019a487dca4a0407a2b7dc94a0407a0b7dc84a04077eb7da84a0407e7b5d984a040774bad874a0407e3b5d874a0407a6b8dc64a040774b7dc64a0407bdb5dc64a040770b7da64a040768bad964a04076cb7d964a04076ab7d864a0407b3b5d864a040760bad764a040764b7dc54a040772 0x42a0c82011c1aa23b03a400dc5350403718d410f20fdc658041d4f068b429d8ca01c65421904192b4c00fdc98805bddd9c187d0fdc9780401d8c8017f55f9327610a043f65ce010a8210805c982c61b05fe418bd0fdc6380404a1141a735a55f300c732305d98837016a1660a854280419f7542761b04047706a94dfcdc40310c8c1061e1db01d90ca01217630a059b8290842011fb427631a041a60001ab8bafed9a04006adaebfb6281001922badc98a04006acaebfb5e810018febadc87a04006eef61fe5ac1001aacbafed6a04006cfb65fb1ac1001bb5d87ec6b04006bdf723a5ac1001af5dc7e96b04006ebf61fa5ac1001badc87e96b04006482e3b25a810018eaba8dc6b040063a2e9f71ac1001ba506faa61f71ac10018e4ba8d96b0400638ae9f65ac10018e0ba7d86b04006b9018f4b8dca6a04006b8818e2b7dca6a04006b801b7987dca6a040062e2eb725a810018ecb8dc96a040062eadf725a81001b7187dc96a040062dadf6a5a810018b4b7dc86a040062cadf6a1a810018a9ba8c96b0400629ee9f25ac1001a38bafed5a04006a9f727b56c1001aa5dc7ed5b04006a8f727b16c1001aa1dc8e95b040069ff71fa56c1001a7ddc6e95b040069ef727996c1001a79dc8e65b040069df71f996c1001b76987e65b040069cf73a5968100186eba9dc5b040061b2ea3716c1) (cond (Nat.blt j 12) 0x45001a220ab0aa06efdbb1af9ac03f7216011c19e20fb181cef06c9c2ddbd5c947ec7dcacc1aa9701afb10290192d06085f8c186d0ba547632a054a81508420106cdc2d8042a985c63b041aa3003d9fa81cf362a06ad05d07d818227f242c63006bf000a37019fb6ab7c18751002a0c881061a002ea0d410028196a869cd9c061c9b6b40a17819e706efc19f8603ee90a010fba4380402ea114100a8422040290c84100a84320402a1500100854220726108641984c32b0429261314ec1984c63b043ee95201060de99370ec132406c06d0fba648041a84f41b458c70728dccddc653209042c1d2a0ca810a85328046810c98530905c9c4ec29d4c201069b1ad800678c2e41a734c2eddadaf4d74a652a041ae8601978001a403f725016700fd985805bf43f6612010fd9838043f660a016780fdc9680419aa06e8819bb503ee9ce010fba728043ee9d6010fba748041c2c071dc1be206fdcfa4f9ceed3846c49adda41823062cdb94be403710d41641b04a951f20ac6e00680a84328042a190a01c98431904290c4201181a3c0a8654805aac1ae706adfb14c42410659b65bb16c1067227c9642190407214c3f659601074210804193b064b42a58ca01d96ec3b0400fdc95804f00c98510418aa77467066206081b9047f2583f718a0107d00c632104900b66d2e52bd00a43260402a0c981 0x10f7642951b043b69f190a815332b9135065dc0069b41c65065b0196627e1e6061898e999874be001bf972d729069b01a7d069981ab106e8c1d3b7717a127327132d0b80a9532805da184a447e0b22302784a200a5322040294c9810a53208043ee8ca010992c00098535041a7626c069941c3d068fc1978060e9cd20ca582c1853961b043ad3f94804981afc4fa3c9b02fa9f255281a7c854a042b150a586c173f0a84218043997067f9ad0de21324ca81001aa24760a47e427400c8633049dc1a6d46f2631a34a326d29efc19ff632910b044e84e029484201066c41903f720e0106a4e14f246c1752c91b057c91d01b360fa875c63b0550a75318042f08f82802c000748dda5ce41a65068b81a79065c4182706ea5c8c5ec2a18ca0129c9057ba26a07a0fba518050ce97219281a5c641a04183d63f001af0a7c654a045dc2a4006cf029d50a017b3a7c865a040068ec196706dfdbe45c42f818a733b72f231073e5cfc1a240fdc84805a0fdc868043f721e0100c86410403219441070d559028c298a77a87c965a04025951410e5950864144394182f425001d508601654932b040324c8c1066ccfc42947a74c32b045981e0006dc5bac02a1d40106be81ab40751640a762080429d886010a763080419676eb3eb0fdc75804193206091d5318ac175c964a05d7258a81621930b0590a4c6c1)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x403258881512076f41877061ad3dd6dc182d00c8652042a194a010a865080403b2194100dc935041a26065c818f83f67f865c942a043fb21e01065980258c04166b0ea659310a0594a4c6c1069b441601ef0ee0a76428043cd90b0c6c10f7001834a75c32b043881d484201421930b040073cc19c0372594117300c965204026195c117c00c96320402618dc106bac7843f71920106acc1d3b06fa01b7a13a1e21311320fba708044cc1965077a01d293802594c417b4a7c952a041d470764218043067c0193c63c63e070804f14864c2c1001aad217a74c93b042acc139069ac1a67a7c832a04ef8006aaa61508641e9542190550a4c6c106d220062e829a19724ec1001cfc06a941938070e81be2065fa9f214e8124a9d906974a853a041a72065e00254c8c1066dc01d0c98112e1fa064b05b81d0c820107f864c93b054ca442c1122067ed90b246c1001bb9074d403725541066e018a2060c9df9cc1a998801a2406f67e07631080450764318055903f590b146c11250698dbdcf859324ca81001a29431950b04afa9f250e8101cd81a79071c41aaa069cc1abe381da3065983ee94e012a5065b41d3d073e0c0758c1b670a9653805cf86f81a478003719541061f47b43b83bc3c418e506fcc1965a7c963a069f259281a74c52b0419f6a7c953a04032544c1676a7c632a04edc1a35 (cond (Nat.blt j 15) 0x41834077bd1c002e9d181439465061c4032dd041e964219041aa10619c1ca13b1068c41a73231061fe59354ec162e0fc1e70ba7208049d5efc1c63002070a01c222b0060b80074a9a06095b23706eac1e330628d916eb9d92813f643c00ed767040371d9c1064f018bc34bd8f2489cb811900541e2f061fc1a7307499606085706e9c1be100ba745042e90ca010a7432804186e00c764004031951410a53661c9542631b0799508641065c0ae2931d8e81a4c753a0419322381fd06fc97c0183afe96319052001cf5074bd5c2971d92815e5069cc1829060944fc9fc012a1c18aa36400182b061941c3f1fefe63109043e654209047d44061fcbdc0064b8ac2ebf9968106fa42e950a011f30018ad075c01dfb061ac1a3f073caebf722817ecbafdc7a041b7106eac1e1152b53352d00b954604cd0029d51810b94328052301e2d065a846380b42108047c5566d63d065b47bafe98a050d819a800186377b06aec1a3900e9435050d043fc3f2bafe94a0488ffa590e41001e300ba431804ba4c873a06931cca81066c00a4c932a05a9873e6001cba073d01b3506ded20668c1929435065e59fe9930cac163400a9646042a50ca0106098ee029d086016a13e10ba421806931d8a81a4c872a05fa1c9829c8420106acc5f06a9f8c8f4006bb41b2412307b583f71820117f6869c7e403258081 0x106bbcab4006606ff8032a5841079981bbe07bc84c059819a900c6540043f7152011418e7339073e41ab16a76a500a7434044ec5ba9f2192812672bd06e9659394ec1001c7906ee01c2300ca651053906c29f194e810ba654804f0ba7408042e9d060106ae002ea590174c532a05d801976060f9d3194681748532a053a01a3a068d82bc1b2e5ac00ba86406196a46c10ba85480402195081006a81bf5078d17601c6b061dc1e3206fa41c27501c2f3cabcc941963341ebe0fc132065d4032591810c943180474b14b50b80ae0b74218056a4c653a052965e32b043ac2981b3c732734965fe3b048ac1c37ba8f96b04006f841bff3019351c1ba20709c1c6b066bc193f062b5fb41cbf241a7700ca731044d93b019a8064e01b6c22e270076210805c95e9c1c33a4c862a04bb0186e0b8001be9078a0b30be40371d5412f206ef01bfa1ca88187600dc765041c3d061a41cb1078901b7c0f5585066a4f7e70076430049a02e9cca01a7c743a041aa83e6001bb706fd40329d84127c070e01ce0005421107a594864106f801dff0ba7548040329d441065f81b7306fe05b293194a81182e9082017ba427510a07a59442410018a9065ec18797b7073ac1cab0ba7428041ab8069881a3a120a74c53b058dc92ba590c2410b74308051947b848c183927d0ba721805ca194681071a4006f981c28)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x163c263266069900076d41dbd071bc19b70fda6580458c19bc070bc8d08cc19b80ca12933833200c8752048a019a9001c6c071e01d2e0ba86580419ccbc8b21f190a8187c542a048fc196f068f6ebf71681630121001c67076b45c84066d419af066ac19a96356f51601c58c1b6906ad41a3b064ec2e994a01bafec8a0459c58c1c7d16d7b116c005bc1dba070941c6407ab41d3a073a94063a83fc1d78075901d26073c81cb806af21f258e8187c964a041a7e0aa0b73c5c6ebf71a81b7fdc6a041b43edd0a011403b254c11e41b406cd05e4bb01a32a64c93b0699724ec1620141d3a17e1a11a006de80076c41bfc070ec03b255c1174ec542190477c1b370688418fd062bc6c81825060edb841ba30ba6428042e98ca01068d699314ec1a63c51b045f85f468401a606888dc81d7816e06dfa1f255281872c51b0419fa0ab1ab1ac464064b81b222e00018b522200c9752041e35074985a41e790fdc748040325d081079a03f71c2010fdc738043f71ca0106fb01c2b1ec00c8722040321cc8100c8742040321c081069fc1a6306f07c17a17b1ae3611611ad06c9419ef063ac18651a02002594cc10a6206810c85b01af600ca86104acc03721941064800073e41e6c06f906068fc1e05dc6f419f13610759c4f69f655281ed95109045e9f9e10a546c1079a7c842a045e50ac18fb 0x40141cac077c81dfa067d1f1a1077f003fb298100feba0044ac1ce80f5370067d01930165075b01d38073f81ce210526e00c8753056b41a2d064fc3b8fb41da5066bc1c2f0612f7136001c6907bc41d7e074c01d2c074a86c419363b8103b8380192e163075a81d36073f00321ccc100c87430530655b2068a81cc19722f4076901c32001d2d0749c19333b51ae07bb81dfb071981dd138c401f7a07de0192b0641ee1600096435041d66074c81afc0ec107d81a720688819703e2077a01de4076881b3a06fb81bbc1fa72e073874c52b041ba11e50fc2f1632950b047e81c2e5b0001d290748c192f3b11aa077dcd20192713c074bc1af90e90758c1ccc06007ba86d01ca11b00610ae145f81ba306bbd6ac1ae57f1a65c32b04bb81db2070b06d19254ca8164c952a041962001c3e071f418a1f24ca81874c93b041d791bc2e9070ac18bb1f106de40079d41b0506f07488ea81cfc1a607dbc1ee31e31ad070ec1c7a23b07206bc83881f46a5a0770a700c864205c95fac1ae5781d7706ccc1b2f1b73b3006841a83063f01ac1eb206d06e074801cfa06498ea01dec077b81c3907798bd08c850fda748048e01b81bc1d41aef001cea06f131063f000c1cf717e0653c18fb87c654a044bc1ce8009901c34071cc1db9077841f27066ec616834bbc196f169f2596810ba7528042fdd7190a81) (cond (Nat.blt j 19) 0x41bed079a4197d074841d3b075fc1db313b066bceec1a3906a2b6601dfb0779c1daf075a5694c4e317d1bd06db44f44d81aeb5f92c01d084413a506bf81aec00ca721045cc01cc8081101deea4c632a07a58c424116114006f9c5dc1c2b06da693218e811c806ab06bd0aa1868113e427310a046800075d41e31078e41ceb064068cc1f87801e3b06106216c074c41801be3395ec5cc6cc1b6313312c5ef074a44d84c41a2f074fd2e41cf7a5c874a055f0aacec01a34066901f7c065d81cab0b54218046e86f0b07ac81aa5065fc1a3b0628c1de506d8c1c6f00fe96506ea3f9ac11a71a8141eeaa7c985a05d6a18a8142b1ec06e9614a586c12f77f4066a8000ba754044c02e950201547210a04006e23212d06d84ae00073f935c1bb607dc81cbe078901e2c068981c46cc1e2e51513f073f04a449019ba00cb641041efd17c3a30689c197707dbc1c7e0748ca0c01d0c90106080182c73c068b05f81b3e06b2b62b512a0031d08601328066c13881c6c07da803990d410b75328041c3e4b4076d0196e001de700874250401d0848100d072d01dfa0788819fc0671a907890a2c4d41cf20ff37a067f81bac071d41d3e06bc001d0c8011280fb00ca743043cc19a807d881d62c7d753a04031d4d0100a7534041eb600dc75704fc9d066d04ec1ba8065929f150a8172f12d337063952c41d6f 0x51ed3f41b6f0789c1e29a96ec3b0480738e99770ec13751fe1360e90093a907af419ae00fdc84041e75073e01f6c075ec3f6192011e110bf4018e9419b936333e079cc1cf6079ac19ff5b15af07ed41bf9068ac1db53b30b74328041f2b4744f6068981a20578068e81cbd00da8670568c7e0036a15c1bafd98a042e83841de30608c1b656613301ba0ea37f0e936c0768cdad5cc0079981e70076073841d20079b819a4079069a02cc7d41dc684c0f60f50f22f100c9732042a83c01f6e07c9070cb803d8a06fe41abb069bc19b5064cc1937062ec18637a112d17f2a623646100dc855058801a24072901c8db06ac0141e63079ac1cfd076069942c07c890ef0a8079b41cc1d05f81cbe074a419a31b8076fc1dab06dd45944078e49c1df489c1bf706ae48f81c216fd0cdac20b51b60688c2d801a92a443c0ea001937072842817ec0081e60079a01cfa073069882b47bc60ec0a5079a81c01c45ec1ba00729018fa0a636806c884001e3f0799c1cf9072069842b07b850eb0a4079a41bc1c05e81e6f077d419af0a506310197f87c632a046cc1d30068d0af0b80b841fe306d901b206e6874c92b04dccd957bc1c730022e7078f01e64073d81bc1a3e0a91eb079981b01b45dc1a64072dcadc2a81a321640a52b306980ee80073d41e3b0798c1b81a3d0a81ea079941ac1b05d81d33160))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x41ca86b0181d32073f818fa069a8ae0ae81eb8127d65e32b046c918c00790096425065938cac1241cfa23727f8ec13018b7021b64ca81a7d932a06a364ca81074f08da8e96b0402188481e96210904006e0e30a0cc286c071cc1a2fdc9fe6b049079d01bf23e6678066d2086582c1062b42ea08601002868a8dc96a0450801c20003726101067dc1f24002d41af806381fc01d2906ee81bf6a86d93b05d218ca81002862076941aa907ed0ad8a80cd41e6d065c41fa90a1802dc18e3009843704ee869c1cec00b75440569c2ea0ca014ec501ffc06ad84073f14a018be292e81d230c1cf2073c1db365798ec15e701d06ab81f710065425041e6334edfb658c24107380e654c32b065530cac1353f178b6578cac1dc6fe3b041cba01607fcc1cf394c532a041aa607da40325094106997717f8ec1dc5f63b0403195041072d01ce05a67ec94c632a041c3f00c9521054858c2c10b95218040076e47068f578c03726001073bc45a823b6594241078cc19b5073841e31d96e53b040964c53b0453ac06dd805b3076cea3714e814a0072f81ce9078bbb6594e415a1964c32b041b72072a06d65ec3b044e8fac0079f01e7a079c82881cfd073c4d36536a3ac067805068996e16d81ab6201fbc07ee81fae07eb01a3200c6437048f81d4bccde45981dbb06b841ab7060b41cb3072e41ca557f (cond (Nat.blt j 22) 0x106adc1aa9064857bcc9cef01f2567506f00192837c07d2000779003b6994106cb0282c0a38c4e819660a5290f88ac1d70068c01a2c075b01d6e6300a60da83280403250d417b056a62a0084324042e10ca017b4073a81ce600842120599c18257fb0da821807697a4ec1075e41d73064a42e94ca0107b99b815f9f7b666a001c3707db81db0076e130a2e84b0186700a963504036a5901205070c4ebf63b25a81dafec9a041c23071a761bb0ec10750028b41260618428b676386dc93a04197200b4326041c89fc1d690028b1123060f81922064901afa07f941c2c06cd81b2e7765a8071301d6827e061c035b85ba106854910b047073ec193b001ca21ef77a0da854805594021950010b7540805952442c1548210a041cf5064d4000da861041f711b107d801ded06bc488c28a806107ca470fa063ec1925060d41b2d06ffc1c2357f00d963504199d2194e81066070d51dd8075ca9f721681a7d965a05dec1c771e71e4a85d93b0400769570a2901de706bac1ff62f82e207ce87f4ddc1e3d07fac28a20f9064941903ecff47a88a01d2f66706506612c5ab00ca833041d3800c873104506fec19ed074a41cab6a3da8e93b05f981d6b074f0607aa8c905c5a929f71968177962d1b8d65e93b051a0007e1c1f340779c7d0dc98aca00dc937041bec062b0546e341d6700dca70069f24ca81 0x41df600ed93305ea81d667a607c984902dd48601062dc1dbb07b841ba90a2c0406ddc19a7076e5fce1d724ec11f04f477e2a875a832a04006be81e700dc8758053b5fc5ca40063e01974071a81db6546210a04075a863a05d7218e812a04f64ec00282c0a4905ec19a706c95ad51d4021d0dc1072a01fb007fbc29250a38828aa07cb81ee43a10a1e4cf01abe363379073a94f91e0206688e071f80182922141cb70c18b907394a2c2d0c82017ba00292236e191eda841aaded8650904000763260428ff076320804ef84062ccda82dd0c60147667c076d361b94ec10028f9076d81cbc36a2e6268d86e95b041d631018e5862c91b04186452e53e0028f6062bcd981db3072e54b4b8d4f402d0c90106188007ef428f6078e4282806cf4286833436a181bb506ec402190d41062b01972076e46d88d01ca8071a81b6e1ea07a988b699764ec107bf41cb9072d41cb7a6c853a054e29b725681527071acd800077c828f1078d01b380a18cd94cbcf901efc068805982ea1920106607ddc0372a041077b41db32ca065a91a08d402dd91010af6372066354fd57b081ef5176076841a79075fd9adfec3959dc1eab0b1076ac196d000258c8c108307bd41da50768c3983919a4006d882bd6d00079dd9dc39c3a599c1d6f0e8003a428ae073d9bf9bd01d20864c2c1075fc1d79075aca0659c1eef)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x10f2079ac7ac1e6106db36bb2628107bcd6b5d218c681072c02fc19600028f70a3d01c7b06d841b3f078e0191fadfa5fb41e6807c95d06fb5c11dcc3721960106706ee950e632a06a33e072c8193e0b76208041cad07a06bbc8cc1dbb533001e72641b3c078d4185f981f2206fa828f17e807995a63c063e01b3e071e01d260ef061b818ee23207ae14c8f1d2a8cd46f0ca1518c828106733b832910b041941db8d76e93b049531064c41eb700a7633069db64ec1181e36001e6c06ce01b36078bdb7e007bf01be40a3ac186822c52c0e9063a01eb20a3c0292c0086431041869063c494828ed7e30a3a01ced071c41cff47d7ed061ac1e7f07ce4632154a632a05529cca81333da6e93b05ee0192a07ac0c07a9828750638828790ba0b6781db0a62c91b0400799450a3a8292606dd1ee8f0a3a1ef9f981c6c0a38c72002d50901062ec8141ea3076fc928b7b5001e63063a803260c4100ca9330428e60a4881b707b62c1ef20a391ee9f881c680a2fc19aa066a0cb02d4842012f70b75428042d508201322062d5098c4281060f81e7c076e01f2ca76c93b054a9cc6810ba764805eac0078e81b24077f497ae07ba81bb20a2e5ec01e2dd86e93b0588c28bd0a3e41b670b76428041f2c7b8062f81d6c421630b041de11291790ba52180447340b3a5c832a0552a0ca8107ae800a2d41afd 0x41f6c0097603041c2b07ed5a8cea15e8ebc1b2b521760b069724ca810ae00293d06aa1ef818b20a1802c41b7000b5422041a73068941a2906c9defd4e45068bc18b707cfc4060bd5fc2bb61fa4ec122a066808ac1aa4014ad3dc182f064f41dc1d6101af19e0196c5ae0630029ba3a70e67e562706495ee418b5066ec29b2073bd7074dc193507c8c18630a5e55dc0290c901060e01f2e53422b060e81f3407d9828ed3198819e066e060d018ae3ed141eaf0a1be1d364ec1a74d93b041f385785264f263e43f0a7532804000e9535043063cc1961071f41f3506a847faea3a56c1066a13cc5019ddedc1a2169e076941d4c820146b077f214b246c106697617a4ec12ef4ef07cc1aa8007cec28e25fb063e43edd52011088c18fc076801a7a075d17f81c76061a018ec47e5403721c01d8e965a041ea1001f377a90a0b41935875d93b041f51ec963190403721d81355b8371d520116600fba74041fc1d325e0060e82c8006ffd40a58cdc419a50a5e8010840810a68d3f87d418240b74108041efd060942d5042010ad40297b07ee8fd81abe547631a0429d8c60100763240419ed0f80093103041f2a5a02ec7a22f811df01de8061e029d98a1f719681065a47c81e7206707013c0dc874804007ecc03a58d410a4e01ab6202dd8c6010609d6a41cf100ec931041bf087d965a06dfa59681) (cond (Nat.blt j 26) 0x41ff006d9802340a3a028e20a4c829f10a6ec1ff507fc41fef06fb59bc55f366dd87e95b056981df4ed86519041b690a0dce9761f94ec14b2077a14008c029b707fadae41ff107fb41be966b0ba753804ea428ae07fa01fae076c818ba20e891f0dec40a2dc7fe5b041865fe532090400a38028ba07fa41be507fb599c28ab07eac50ba7438052a81fe4076b8df8d88292b00da767044d41ff70a79c297e0a7dcc88587dc64a04006f066f41d7d473001e2807888c81cf01cfa4a006c8000a2f01fbf076a4de41ff30a0c429e30a5e828ba0a2d18bc1aa74735bf070961f2506810094211041d372824a8474073dc1e6d4a54730088c28b70a2c428b907ef01da637607f801bbc4a107fc18b21f590a812c03a58c4100e653404bd17a759394ec1076db727f96c147f076fd1a403a595c1075c2ebfa5a8100bc4ba80314c8c100c93270407f5d64e93b04b99780bac0061c45e002e995815be00ee21f550a816307fa00286500feba2041ee51c28a707ef81f7007cd029b606cd01ab6065f03f0292337c0f5065f9de9df0cc929003b615417f7a7d542a0419ec07ae42dc84201da8e95b05086582c11a1068a44b800a3cc1ebf00976130428755828b4528065ada181f750a3f01973065de14e582c147949dd1b903b4197474a963a041fe507d8d09d4c6813b2217530a041b2d36a16c0028ed 0x41b32078d9992ebf65a81d9fec5a07593b0ec1fec31090400a4a81f35079d41e73079c4f8e1f7152817b807ce450a3901bae3a007ba8283c06d9a58b146c1d96e54b051ca9f658a81001e7407ff8dc965109069f658e8106ff01e201720050a48828fc5c1e71079a4282107fec1c276a90c206810f858b41df10a09c00a0c81fec06e818b01d3a001e6f07fec1e670bf581d370a3c41b7fd87e54b04282e005080402009a080a0a428250bb0708773ee9e816a2001f69627074dd5b81b7707ca82821763078d428270a08c30a6a56cd99fb65946415ba06df01e200a1a81978018941d3506dd41fff761078cc28210a8855b01f280708d9d5d87d654a05fe81cf80a7b81e62071d01efc077f97f09ac037195c15bb5b7071bdefd8ed6c96e000a7f829b507ff8282207d902a2e0a3d428ef0a4fc28e006fe99f19e94956b96ad6b11f029a44e00a6e41de04bf6c2a240a98da5fa4ad4ae189d435ba116c419f8864d93b052ac1db50028f30a3b41ffc06fe12f429fc0a6cc1efa07bd938018784b05c00a8ac28f20a3b0cd93896074c593254e814ad4ac07a9800a3c028ea07bc53d16d41ea533406bae1f718e810028ec0789c1e250065323052fc1f7e101de057207dd018e2263002a250a4e028ec3c5078a41e2307f9430a2f57dc03721c8107ed81f7a162267526073f80d87e65b041d22))))) (cond (Nat.blt j 40) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x41cad6685e45a06bb07bcd8b4467f2068dab7fb190a41060d800a2ec29ff072ac1da307bb599178909d8c281078b06802a108201060a57c8007206e275141f7f18283a0a5999e99f01da86a80a6071c01bec00ec65706ebfb26810a1d01e747b6067b3fb1946410a2f41bef00ab56fc02b60690730a28db9c296c0a1bc1e3942907fe41e7f0a8e42ab2077e42a7e5c2aa30a6d8296a0ad06d1e161906106cdc1e79069acaf81cfd0a8a19bca4c1e6f516ed964390428b444718032594c10700a48c1f29529942c51b0418283b71bf96c1d94e53b041e6800ac018c1b42869321f714e810a6bc29630a607fc81cf60a885b80287c0a5941e32422079e02a320aaac1df20a9dd00a9f01986e9149a668301e6834f00ed965041b2f079c41a634fb87dc94a0428a00a1abb59486410065321041e762803719581dcfe65a041ef6078ba50b186c1d94e63b061f650a810029a50a4e41f1806207fa01cec0a7ddad828720a4ec283e078a0fe01e6e0a8a02aa1077a02a6d182a72706c0721063e00ed955041e3da64d53b043079981a384f006ce01e3e5f80a1801e72532610b044941eef014781fe4073a029f36b20a1b829370a0e81e243f4079a82a240a9f41de40a9a61f7256810a9b429a00a4d01dd71abc954219061f655281258dc1e61068ce1f6592815f3c964319049d81ecdc01d0c4201 (cond (Nat.blt j 29) 0x5cc01d761a806b0a3f81d700a8cc1d660a1f829ff0a6cc3d8282222a0799801d5098107f0b95428041d508201074cc1a2987d952a040318c8c10a487b658c6412bf1bd1e407dc94ae54b0c6c10046b80a6b428760a7dc29ab0ee07fe88881e3e4770a6a4283a00d875504c801ddc0a38c1b75079941e6106587657b0ec13ff0774b9123732063c007256828fd0aad42ae50a7d029a80eb0a6c01ca9073c4c068073e418ab062a41da90aabc2aad2fc0aa84031d508107490bd01cfa0a2b835d4ca0136600c9757045d02a2300da757041d311028bd07fcc7ec1afd06dbc1e3f064cc193b0c287d6794b40fe72d00ba9560418ea5c1e3a0029ee0a68839540a3dc1e3d2f107594bac28ef0ac4260750703e16b70710762ed078e400a5e1d91b99d89a8802a1508163f00a9546059d02a50860166307df488003c28f2073981cb66fa2a3071f02a2c0a8a828680c1ce06e263c075801d366b46b60a091aa003661481635074a5fe5b8d7ec4c59c18841cbd079e5e942873069dc00a1982972342ab80a8a18d81c7c076e01eee7e47e00a1c98946067b97fd7b428ec06998036610817770dc8548041c6a4a93305fe0a0e99ed51d8428123931ac52bffb18424106a899d007bf0a1b4286115e8daec2079d41e6b06995abd7eda8400a181ae8296c1c28ea0aa881cf00a2f801d908810a88c1c75 0x1072bdb840065c81cf60ad2ab1028aa0a7c82a3106ba028ee6a0a5c973a04d725078b761f98ec1070b82968002a640a7e04edfb44c01a3767d7230a38c9bc03630a3c12142a53e81e6a0d7d81e2a061a818663b7087b01aec3c00a3b428a56f866677b078bc1ef572106b959ec03610a18428ee4f84029ce074c050c2b320a7d429ef5f21844f53028e0087a818280a3b19e9bddc801e2e0028603603c03f725410a3b13d8025951810a40acbc29f20a7b0b074b57bd3c890a2f4032a54c100a95420428e30ba9548042a25064993cc70c29a807888183ea5c963a049f8007eb3b65842416ee42a961a0428e26641236f6002e81ae1fd963190400a4f42e54ca014390a9a400780a4ec2af3075842a320a7984a5d8df6f30a3fc28b10a1d4283523d06ec42cc1e7900764260490a4c828be0b3c965319072594c24132cec96539042c50854c2c10b187d962a045611e5a8a58b0c6c10764208042d0800ca566ea0a1b02a828a807d06f0a3d81ba80abe81baa0a8a429bd1200a0b08d02968075e82a3d203fb26201c94e63b07b250864100ec95507b254c641074f41ca3213952ecfdd094c42814e30af07b00f6e30a195ccc1d791ab0a30680a3bc1ba10a2842a220a6d83e4282522d3036ab0a44b91a50a52829e62e50a4a403fb194107a98035b8428ed87dc32a0419429280ab802862)) (cond (Nat.blt j 31) 0x13370a7a829aa07ec81f2806ab819b45677e0001c43a01bc1d715029ab0ad8c2a360a8c0b2420a8e0296f0a48428e50a2946c01ee9060ac8ac895488f0ee6213e60758c29e90a6a41fb107c9c1aad066cd599efc00a2c8a201c039c1b81d7000cb951042901db500e9650041d2e0a6a02b600a8a8186e0a9a5cd04772075985ad5bcf8c292a0a5fbf9908641d87e64b04297a73953806bf81b2c561061f0006b074bc38829a50acf41dab0a8c02a2a0a88428b773b282d41a7106ca41e7b074f50da172592816e767c7b65a9001a438019c2b2f075e429a30acec1da90a9e82a2e1710a8a19fd9b4ef56e10a75c94b041aee069a81d3a07e981ef2064f81bee0e532256967976c67373877a6e50029250670be0650acb41d77074ac2a780a8b05bd638192710884183f0a48c276b074fcef19f01de107c941efd4800a1e029fc0a2c9cd850b06b019aa81a6a854932b041eef0028760a9d42a2916c4cb0a8802a3f0a4881902ec297e0acd803b658c10e03b8076f480a7e428af73300dc85204032a15c10daac1af3a5c964a041d3201d074fc032594010ac901d6e073f8186e061c81f74077a81d30754962b04297506afc28f907bcc1af7065e46dc5061a40701cfc074d04e428f8671ed96329041ef106bec6061ac00a3a8286e2760028bf0a7bc03721081063e1ca17f5ad97f9d294ca81 (cond (Nat.blt j 32) 0x617250a8106fbc1feb07af40258c0c1852931b057b1ca1fdd7a9ad9af5af1b8401210a80adc01dba0a7902b7c0aaec2a6f1b27e40a9b429fa0a6a0293a0a3f828be071064801f2207888398186400ca541042f4f932950864106ab01dea0689029ba0be07f981eb800dc857041e2b642930b041d3a072e86851e4283087c942a041dbd5e92395e81e9652c31b041baa47b07881df801428c3e82841da30a6f42ab40a9a06ac2a627bd5786ed0c2a6a0a684293306a0a3f41efb6a552a534172679665076ad7e57e949403a5954107ac889928d18d3addf06e0cd41f26002843075ac3e029bb0aac1faddc5e97b6194e4107899c9003b007f0f607d0ad941daf0758c2ab00a99069c293d181b81982a3b064fc2a7a101b310a4dc300dc96304d8c1df8063060640062c41d4bc8007c0f307a0ad881dac0aab42a611a40c1ac18c193c305075801d6e07ce818b4062c10857ed87539041d730a4ddac003ab28307a0f10a6d02b6c076e826b03ee5e906c801a7c075b0cd819700a0b8cd40243fa596010780ef076075e01d380aa9c70a8d018780a9cdcf8e075c01de600d8757042dc35d50a010ad8bb61d0e410a68dd8bb618c641081d6607cc9ef9994006ccc1b250628d5a003a30720e9070075c950a6b02b640a8dc2a310a8e429700a48828e60a2986c41eea060b08b089948c3bd8881d64 0x10ea0a8982afd0aac47d02aab0ec077b1200cba510450aac829e90a5ec28ff0b246607d8d5d95f1ab430a7f46e998598aebfa5681061881efa26e4ab07dc01f6e226002afa0aab87c430b00a5e41f610a4f41e610fd0a3f429e73c1927078b41ac3a458039c2baf077e41e6b079bdbac899fac89df8c7fc9b41e6507db41961f594a814a90a0981ef862c62662b00d078ac4f82a210696439c1db10e50aeb41df70779c19a70639c1831241e71079b57f419217eb7e70a5b418a90b018029509010a5421805eac1aeb0a08c1ef5652930b058882a1482016ad5d89c03f3064801e687e4062b81e6c063f1f89b91b9da9c1f6807db01aec06ba818b4dcfe96a041f65067d5aa61318ca812360a29807c2fc1841da9060a44d829f93ed0bd076fc2aa40a9f82aee0a7c429a36b47637f10779e19764ec1865dc3b05cedce40372180107d881f3c67e6e362a634071981ffa07bb02a2a63362c7660028ec0bb741da51320b90ae841deb0c1d7f0a7d42aea644152065ec18250829ed73f0767000abc428eb3eb702e981310b80ae801dea00ca9430402a55001009654704e5e5bee96817ae00fdc85046c01db50aa0fba5280402a5488100965270418b200a85220773ee9681065c1bd029ea0096535041d795f7075cc2ba1077bc2a740a9b81e357b30a3ec1a81a2d069940372140107cb8abc1ab4))) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x1060a406960a8e81eaa0adb44f41e704aebf65681063dc1e7f102a3513b079ac506326416a0afdc18e30618c1e7107abc68018ff1a43b01603fe7b30a8dcbf0c8c78bf64c4241669160666070989a819ec074e9fe02a24017502a3707abc1921401ea1063d41e7d0075422044e0bdc2bf4401e680a5420805f0b0844842be9078cc1df5064edc9070a1841f3307e654931b05e8c1d504201061ad9064c2c10a7f9ca1906810998898d8f41c250029fc0afd1988da01c6c3e500f302a2f079fc2b6213223a1c1ea32330798c286b07cfdbf8186b07a9c18f9201e79063b41e756f5062cc1e61642bed06c9c1b23063bdf8dd881e350649c2ea10a010a7e81afa728431a056c02068cc1f7f071bc1c6d23f3e210023d070a028f523e23f9642109048610c281071a0dac01c9182a2907a8418f300ed865041e72063981e6e2e90af9bb6190e41078e5100a542204192e062f02928732062a1ee81e6606ec9f981de6064b0183e067901e7a7757f4726062d81f2406be801028f20040a3dc00c2aba0020aaec01660a8a42be1102a7f0a390ee818313f6077adff41df70789c18fd066d429ab0a7f430a89dc9003258cc17a507c88282e07db9eec1c2c7240a8e9ee40082a7d3b80a388fd05902a277fb077d418fb0a5842aa97bb0aba02b2a73c0ab88292b07eb41fa706dfdc91cdc18af00292e163 (cond (Nat.blt j 35) 0x10a6d0ccc1eb8001b41bc1c4d6340a9c41ee10ae905d01ea70dc96580460a6d0a071082c2807ad829b2060c01e3c079d02a6c1b206780186833206fc86cc28a2001ac40a9bc1ebf0ae885c81ea51429b3242c2d0a7e5a7613301711730ae8018fb064dc1ea71ba3e61764347e90a9b4cc8ce7b64c424167f0818f0060b8182207ab800a8e4296f075bc6d09fc7d81c3b175001a02a6c07af02b7f16f07a88036594010a6bc507a942c290abd42ea54a010ba96580429ab079c41f6d0a1e41eaf0a99d473b32a16b16d333063dc18f532c67aa96dc3b045c028e000362a0a99c1eb70ade85a81ea10a9b41be707fb42b3006bbc29a70a5ec1bf5328063b418f506dc76a7b1ac107fb800630650a9941eb50ade05a02c31131063ec192317607aac2b2e402a617418a12c2a7b0a9ac406fc41bef7f9778065cc2a316050c18ef079f41f7306dc46b07a9900c63130428f61ed276068f81c6001f0a5d429730614620630a98c1eb30add85d02b2c2418f906fbddd82c2f12f009653705fd819705612a58e810a8b41bb52a10650b30a99d9061f42c2f079ccd00432020402e9944100dba510403699501160079cc2bf1078ac1e3b0a1841f233f00ee075f41cff07487f98c8241069981a6c069b89a81c3806107eb89b81c7c4cfc406c18f907a84bf02a3b07acc1963081dfb141961063b41eaf 0x15230b1a81c2e0a0c82c6e07af8dbc1ba006e89bc0db03ed50a014f13710a9f4b00fba54042070c818e862d1c7c428f6078a000a3841fb3079d4ce4ddcdc19e0db7fa4c424152a931a0400a7641999b41c280a0b02aaa0b1a01eb807989de58063881c2c0a0f170b1881ef00aedc29e8342a781c1b7a6ea3664ec36c1828190a442c13690a3c4206d94436e1240a48cdb000a7c17e989cdb29cf246c10618939829230018a806d88182d36b07eb0292036900795ac989018bf01107ba82bb10a7882a740aef42aa407bf13078f12062f1aa0025948c1009752705dc42c6e16e0b0d81ea00b1801eb00a2b81ffa07e80b073d8729afdabc18bc11c864c2c16b3624a7c942a0405eb33f0768c1c6700b07b902a6e0a9f9db42bb70b1a85a82c32341e7c699842c3c07ab01b700a2a81ff607df1d4a4c2c1073c5d4a4c6c10ba52080697250a810c26b76ac5e633a075f81c62001cf5779067e52ec04770751d0881f760a2902a7807bc01e301818b067c009652505d982c350717e677777b0a3e5ddb61b8cac10a862180400710c1e2c0818ac0a9d1d8d063707bb02c32335178063e8196006d981b828a07e30bd001c02c3f13f0b09c2079c4f6360a9cc1eeb0a8fc29b507ae5e765334175063e4193f06d941b0287f07dc41ebd064075d5a90a959fc1c67002a72081ee80ad8c18a0060c82ba9)) (cond (Nat.blt j 38) (cond (Nat.blt j 37) 0x177a0a3c81eb8064b06d81ca00a291cf41bfa7600a831080400e54e740f0b0edc94a0b2c401d9080100b7424041cac06ad361b952c12e7fe542190404e20b2d82aaf0b6077941aaf2f507ac4b941d2507584287906bdc00af9ca4e1242c356ff0ab80026191c1842931b05c942cb30065421042ab3063b7d5084241dc9f54b043063d42aa90b00ae0b2841aa90a3a428e5073f6086542c14710030065423042c2d0a5e018726f71ad060b018290a3d01c700ab89c9000b50b60b2942ab91a50b1dc1f290b1b41ee70afb06f01eef06807add006f0a7f41cc1e79066fcde81eff0af982aa90a7ec29f7063c4a0a394283107edc1d2d11bd9b981828063cc2cc1e27076e549d9068169ba885d90281618e800b24b50b30651d1801fb40a0b828e20aad81f260afa46e41eec341b029fa070079d819bc37707bf029f8063b82be30a7d0273443e7b679ee9ed42938062061002c42d4190607ecc282d0aad41f250afa06e01eeb301ac29f906f079d42068941a79074bded5abc00b0063141fb2076b82ab407c902be71b707ba8b06a0a7e01b828e00f7079d019ba37507be829f6063b01c19dcdc13d8dd9ed0df858cdd02aa252a861a054a9d0681078901db0427610a042aab002b029af06c6737c2ab007c802be31b307b9870660a7d01a81e70066d8dc41ef60a7c818e8070c82bbd0a7b82c7c 0x553254a81004b95324ca81004b15320ca81004a9d52a4ac1004a152a58a810049952a18a810049152a4ca810048929c0121062b00120062ec00ff542c91b0400fd542c61b0400fb0619400fa7f7003e41966003e1d9800f7542910b0400f52a0003d0aa401a75a70069c7e401a52f400693b6590a410068fb6190a41003b329950a41005f8cf4017e36f005f0a9c017bed953190400e50ba00393b5508641003899b000e17bd00380be400bf7ba002f9cb400bdd6542190400bb063ec00ba0618805700a2f4016c0a390016b565005abb654c241002d3a5508241002cb25508241002c261508241005888b8016166f005803dc00ab0a6002aa55084241002a195084241004f83f61d201004f0361d5201014e47ec01351e5002a3700ca9670400a8d4032a58c1004c44b400a8e4036e1841004b4ab400a8bc7cc00a8bc032a14c1002c2800b97520400b0c1d8400b0bc02619541004a00361d101004980361d081002c29064002c2800986430400a9ac032d50410029fe3be002c23736002c2200986330400b088025d8dc10029f800ca9230407c0255094101d00954230406c01d508c10194b50185c05d1002bf532401500542130400afc13342ae1064942abf063e520b0f9ca02ae92c2cb473030a637077bc90648c183d060e81de7078842aef63d0b1980260c4c10cbf01dec0b2b02ab4) (cond (Nat.blt j 39) 0x5d801be4643c91b044f9d90994210c42014744a21e5079a91e401a10b18c1a7d1a50a5b42c611651a00b788d944a018ac069d419e1066f820a9bc3e049038490689c2ab7064b9cf418bc07be5d881aa306cfc1d2d06acc1920070fc2c39159d9284a20297b0abac390017f067806802c62069f0690296c0b784d901a740b8dc6a0d063f81c3ca6c954a042c370b08c02dd088100b742605cf9ce990a8147c06ce81d2872a651a05ca98c6810aaf840064320059b8192674a653a042ae20a5c82ec00a8dc1ff100b7436042dcc82010019b11740b8adeb82c38069f02c36069c05cc2db5061fc2c6013f0b0d02a6a0a4d0283006a81907cd0025944c107cb41df70e60e50ba8628045e41f7607641080419f706dfc1b734717b1841950b041f3672a841a0418b50b09c023c46a008ed1c0023a475006851ec02354a1008d14c4023353b008c45f55a0017c230569008bd5a4017a569018c373fa6281018b9788062d23c008a767b25a81008a15c8062942c018a0ddc062737f0088c197b0088f61bb16c1008854a8022106ae4022006ae8022106afc05ff164007eceb001fe06db005fc5a7007e01976007e159001f6325007db617b0ec1007d12fc01f3465007c56dc01f1d85e63b0401ee36b007b93d401ec33f007b41c7d007b81c7e007b41dad004d295324ac1004c81dfe004c56bc0130 0x10ac8401be0b9d527f80b2a828680b1f86886f42dff3a21650b28090b2d0df0484306b8819fe0a2a002194cc1069ac1b1fac1faf626168001902cb01bb0b7f4e806f02c7c1c2cb237a0ffc96310904dd42c7d0b29c1a610a2c41abb1c28af204842e723dfd4916006a8428b30b1d42bab582e190a011750d2e81faa728631a045901cf9001e6a079e8deda902afe42fa95dc3b04fb0da801b60b1e02ca21b50b7dc1a3c0a2b01ab600c96430428a967c427ec964390483780b1d0032595411383ed0b9a86ec2c7d0b9e929c2a3b0a98c03b19541078d01e366a7425067bcd070a01c2c0053103041a7716c07a16fed65109042c6a0ae8018220a8d92c01e784260a7a179aebfb1a810ade1dc0036a19413f9006b02dee062e06b42c6d0b1e42b390ef068ccdb19d02ca30accc01ab0b7b418b70b1e05dc6b02c6e06aa050ace03ba61084241068c4206ac419eb067a02ab3078bc2ca10accc01360791370b1909ac2e3c071902aa0421950b046f01eb362c006a02c6a06a906b029741a70b7a418b30b8fdf88806ab829b0074e02c620b0b82b780086420042df0268071ac1d610c1c610639829670a18c1b028a507d941f693610f90a8ac1c2d4a763606ea436190a01079b81de216147507db01a2c0029711a40b798da46942c67069e42c650a9cc4a0394d068ad6c8b801abb0aaec3618ca01)))) (cond (Nat.blt j 47) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x41e6b00651010403a590c10b0dc40b0cd8842b3f6a063e081d7d076cd7e9ab818bb0ae9400a9982b780e6062e8507ae802188541002e3007da05fd4d42bb70bb8c1f3e2090bb842dbf06ab81b26074f02b36381a2a0aa802b7807de8a062e001484001516210a0403218d41a63c91b056915dd498c428107aac2e48f968800b8a81f620baf41f38009521704025440c10bae4293e0b1d81aec06bd040a7902b2e06ee97d86076802c02a7806889ed5d298ca8107dc5ff01dbf00a202e26067902a2a2ba0659c7c86802c6e0b7d4607907a6eb4f60c2c741c1aea06bc82b3adc951090429e106edc19235f30b2b41b6307b064b1ec82aa70b3ac00b8902a281f00b1b02df316c17113306fa01be606088192b06be82aa674a863a05cd02b3d0abe4014c4001019fc1c3d0719c1ba716716e0bc0b865480400c2eba0aad42a2524008297e007b02e2e0c2008d818401eb0ba887cc2cb50b2dc6d87a82e2c0b2b42cf50b6b028757c1825382ab70aacc2aaf0aab40190c941071b82e801d90d81069dc2c6f0ba8438042a380c8141c6e0b864380400aac81c02860070e16d81c829f4963c52b041d67002cb00a1b87902e7b1ec0b2b870aac01c68069c82c7e0aab02d187fe0b2911882070d81b30067068060d9390000dc956042b2416c43c07e801e744e2001ae5070a8dc54a0618b146c1 (cond (Nat.blt j 42) 0x10bcc02f2e061d98d01ebb06a701d1e340081cc2b3206f737002e710a9d49a82dd082010bbc02ba40a199cd41ee20a3f01c2263e06ff019770abc82d360a8e82b681a31a25600a0c039bb24c42417fc001c820a9d01a40071242eb306f1020a79cc00277906300186e06a841ca70aefc6802d31001b41b8600ec540042e690b9b41ad16e606afdeb889d206a51bd8186a00ec944043088d0186b069f9b981ca40aee81bee345b84c02bac002e677740a6d41f7f0a9fc2a7b079f419650b1ac2c63602e326353ba0779c2a9b899c82bb9076c418ef62e001a829be0a7805fc37e406fc02c6a10186972b5c00690b9942e6906735b8888c1c3d2029bd0a9ac5f8439000a865205f881bee0b1a002dd518106199ca14001981941ab862b0aac81f7c0bbd41f72681eb60a9a07dc29780b2c01b2606cb82a78065b41b340f0fe95109042a7106d8c1cfd1f109db9b065a01df90ab8c18360b49dfb800618c1a76072881cf60aee01d220b49803194cc1001841801ab47a30b8f802e1910163a5f60a9f580c2eb306599c881a736bb071e42baf06f8c2e18ca0112412a0ae802bb01620b489d1710160b8ec1ead0889c183e069c5ae41c770779c2bb306f842ba10b4845845c1c01d782e3a070c82e3e719250ca816b606abddf81f710a9c46a14f82be0402e194a01642e1942010b865180403995041 0x10b68068c6d01b01c72002c02c46d4267d074b41b79067b82bb30a6002c06d02eac0aac02b6875dc42a42cfa061e41b7800c9642042bb12e1002b82eaa0bab952360a8801b74349f02aae0052107049d42cf10b9e07c4b0ba89a2a221a99db81efb0a60a4d42cf3070e5afc1ab90acdc1b7f0b4cc18a70aeac0214c801727083bcce55e01e320a1a02a6400a9a10a442c10a9882bac078b01fea428531a050a0c428196531090400ad882b34082d260748028780ab1e006de01ab2002942b3f067882b3707d0a86438041d2a06dd82a400a36fd073fc1ce10709419e00aec47b07e419b1074d41ce5072c47941ba500284906cc81b680bcec2f39066bc77e3102ef47ab76306ad1bf02bf00709020af9031a4002802f3a066b81b3f060a41dfb072cc19fa3f006dcc00a00b9f1eb82f3722822706d9829f2075b84a5176206ab0fbc1b72002e7b07bb429270c99c187e06ac5be41cbd0789c1d27070844f42be10ad9498c2bbb1a1065dc1ef3074c42d7500c652304007d0a7bc2e7907ec47a02aad076a55f819776f40770b0802c750ab8c2e646e66a4001f02f3506d8829ee0b9e019b4073e29f6592810b1cc187a6380aff82e6207ebc1ebf1e60769dbc81d42ae16a26e4002e761ff248c82cfa0dc9648043b25920100a96420419af073cc2cb30b3ec2ce70b1bc2ea80b8f82eac0b9882)) (cond (Nat.blt j 45) (cond (Nat.blt j 44) 0x143f0650639ddac1f41980067a42e360b1c82d3527f0b4e41baf0086513041c7c06efbb6a14641067c02b6b0b6bc1876062f81e6574a631a0420002194d410aac02b360b0803807e41dc00e90bb94d21c00dc962047ec9a42d6800fd9630440b4b7e594424100d9655047d428b70b79de988c81f330039035c7dc19fc0b4d02ef50bbe42db00b9b47e45c880bb802ba00a7d8ab8019505c17a407c9c2f018e207900f182ebe0b9b42b7a07ac81eba49e8c18e107fd8206ea81a81ba806cf02dbe0b6a82d700b4b02ac2bf2079060f01e02942bea076d82b40382ebd151063801feb07fd42f700b50b60ade5e881eb90b9b01eb10b7ec2af30af8c19420a7ccaac2a01e01dc00bc90282a0b6882d2a00c6542042f01b7f202bef061a028270ba6518042d01e36002f0a0bd0bae5aa41d3907706e947c0025908c1070f82df60a888f00c954704032550010bbf82b72286b480af0aef028241021af07fc01fee076a01aec06b6c2dc00b8182e42efd074d47b01cc1c3b6a506e842df30a08c3075ac03194dc10a0802d7a0b98c1ea80bd9c2ae80d807de82d41aea066e02bfc0afe01ba61af075c00102d9a8c1b770710a7a47b86e429e5071ec1c350bd988882ae706cfd09803248541077d81c2206fc81f78079901aad06ba01cfa0afd85ec0082cf3001db61a51fe0029c025505410a0902f61 0x10ace42af307ce41a212e90b49c2cff220062bc2eee084842b735a80fd479079fc1ea706bec61001260a0e82fb50abc8ba01bf8864a92b05cb11d059000710bc80283826f6250b29c2b3807cd82d240a7802f240af8002d950410bc9c19a677c0a8d43f4187d0adbc1e2b066a19b43e41af90acbd9d82c6766e6b30669c2c2567707dfc006099cb87c41c62004801b84842f776ed075f42ec1be92340728c2e3b26a0abac88c2bab06b0beb89b02c23078e58f15800120602e280bbf02f200b5a82d6606fa05e82aac34523a0a3802aec101db2076a01d3807f882ab20bdb02b220a0da19324ac1074b5de01b3106fb42c630b0fd9320ca81076d807be0aedc5cc1a670ace42d6d0bcb800b5981be40b8903619520106c9c18f62a206fb42d6d063d42b37085c5ef000f90fa0b5805d02aa60b5901bba0065416041d3f076ac1da10aaac2f630aecc1d2706dac19ff159324c681062801e7a074a919c1a210afe98cc1a200853108042db9ed653190400f5066d82aad0abf47f819a64640749c00f40b4f81bbc302dfc0b4e85b82aa006ed02075f01e7c077d02aac0abf07f428aa066941b20074981be6463002eef0087433042d3c06ee8a0b7e82d3816c0a9f81bb20b7c0015040410bbc589c28b30a2a42abd0aaa41e770c1afd063b1c8c1be30adec187a37e063ac3699520107eb01e72) (cond (Nat.blt j 46) 0x10bfc02b2d0b5d41ae2581cf5a75c92b041be8061b41b66068ac1cac0679478c2b6c00e0a9c42fb5582d730b2d450b1fda94207ea42cad06ae01ba0262223070cc1ce5065c4186c500542d722e3073e818b10b4c0207de11a82d7e01a8c2cab67c06df8982e9fa5ac1065b800bec42cb10bfecbdca325482d6f23d23a073dc18ae0b5ed19d8cc2ca96e006ad1f9c2c710b0a549d8c68106dec18ae070b804019ed0bb902a6b2018b306eccc8c2d6d2be067e803258d010abc02bfe0ada82b604350a198286c23a0b8881cf4073e018ab19f91b89af428680b5f0306bc48ce97258a810b5dc00a3547621a04ded9b0293f417620a040066dc19392210a3c428ef230067ac183507fdc013124029d900100a6545042fa60b5902eed070881c240b5a02d2c065a419220a8c02b300a19001d50081065851f818a200da765041cac0aee00369d081060e82d3da75c93b042b3c0b1bb5fb25a81066bdaec1fb10ac8c00bad42f262c2be60a8f0a7eb07db83101bf006e9018a4081e7007a99bb43ac19ae0b1e0008306fc42efa0bad01ba30b4942a29735282a3b0628c2f252419280a0f42b390b1ac6e419ad6b907eb42afd0090af9087e90bc902b282712332f00b5073a01ce60b5b01a2b0bbcc2ba626c060d419220abb01bfa2371220b0f80202be31dfa02f7d0bdfc2f2306498283b0bed82b3b 0x14cb902d7c0750b6c8b9c18f12a90acf960aef8f32000d96360403724cc10afa01fb80b6f01d3c074e02c380bf91ccc1aed0b1f86779062a697218e81a53c91b041c220b53108056006310304a882ca400390c2e0201ca30b0cc1d332419e306e0b6ac18ea0bfb56bc28e10b28e93714e812a00b5f82dba066a0369d52010bd801afd071a76bb21e810afc90a9d8681c8e965a042e24a4c853a0400bd14ae41d2c7c19c2da40638c9ec2b30202bbc07eb01b620b6c02c2c00ba5460419bb0aa8418e90bf94bd02bb547ba4c963a041f640b881c953c418665a60b1e3fa584241067c800a9f9b063982c280630b68143819f072f0a1a81f622b7141d28062fc7b820aec9aac40ade029ee067c400620b5fc4062f81d270b09d33419ef72e2380ae9c28692b607d848e42ef60a9f5a063941be547c0adddac430aedc1f6507e9c1bf3061bd9a551cc8281061bc2a6a06aedbe02c6c18006ea89b01c3d065ec0402c24281bbc66707bb02d74067b028662b307be80325958172a07da48d5e067ec2ef20a9e56063841be10670b5e419b40bef4bdc2a750afc47182b736ad14206fbc1f610aecc1ba826a070ec1979002fbc0afc19a030a9989a5bd02bb207e88186a061addce1cb246c10b19c00b6a019766ef06f8800a9d47f41ce7074942a6322706fad98400bba47bc19e7072f079000bba0283f))) (cond (Nat.blt j 50) (cond (Nat.blt j 48) 0x12c28630100b7f01c7a0a38028e40baa02068d819b80a2c028360ada8297000f0b7ec1c790a8e42dfd072942a02de50a7cca067b82c7706a9c1aa900e0b7f01ca4066f01bbc2c2df63600b7e81c780a70b7902c2e007532104383023406ba42c710acec98018f20affc1b28079f49e420a7c429b3067b1fb80068c819b40a0c8293a00290b0b7e41ca1067981c7f06ee42cbd0a5ec836a06ecc2df333d0b7dc1c750b784025940c10b1c029b20a6e82c6e068c42c720b2901ae6a76c92b0440052102041a2e00652150428390a29c2bb57e40b9ac2c2722e0060bedc2df4071f019ba07f0b6f01f42df20b3b02cfc0b9a81aa80b1f01c7667c067941aa37e7079802ce80029770c2cb70040bed42df2071e819b807d6350b7c01c6e0b6e81abd07fa819b20b6f829760a7981c7806ec82cb60a6d8c9d442810b29e9d7246c1003c01e82db73280bcb82ff90b0fc2ab5072063f41bfd60bb0ab81d3f063d82b6355b067bc2bef07efc2de30d2bd607de42e3573a5265bb34025840c10b290058b9c2d7f0780b6d4ba818f42ac0ad8590af852323141d3d0700afb41fbd06294426e0aef430a7320805707aa819b20100760b6cd42e8063c8aa82b3f5c2beb081f790709c2f2a0aac41b818f906fe4b942d7d0aefcc843101d3f06bc02ca12418ac702a7f2a972d0a2f400bca42ab006d063e01bf8 (cond (Nat.blt j 49) 0x1002f41902ff50b8c82e300b8a81cba072b819ff081bf2072e02dfe0af9838402038a30630b8acdd42e2f072b470ae0adf40258c4c10a5ea164c428106bbc2eeb008510504382000531020594e146c1002742fee0b8ac1cb3067c42d99b82e290729c2df373d0b477b6e60b0ac38740aef428fb7762ac07ed41f2f0afec296f2762370adac2c3907efc0702fed0b8a81cb2067c02d419b00b8a01ca60b8902df264df830a7c1cca442c10b7d419e9201caf0bb941be92370a5cc2b690add5be01af70b21c1ae50ae8c2e7f006ed73790b3682e28072c19ac19af067d42e26072902feb0b8802b02df80b7c02cbe082df40a0a828f00a5f82bbc0b70afb82ba852b064d954819e206981cc02838006e82c82def642fea0b89c1caf067b42e250728c2cbd616378067d01be10b884dac2ac2df7072b41be75419e7182ee3009510006997246c10a5bc3b029790adb6197246c10b1e819a90adc02ba4068f41ca606bc81c3a0ad441e42b6606a8c1aba0aed82c360b9e82b7e6ab0753108041a3b3e60a19dfc801b51b6501ca806f882b42e22072a819ef06ef02e20071f82982df20b39829a410cf42df0070e0035d900100d86420419a53690a3a88e02be6064f400aa442dff0729c19ec072941bbf0b38c29a1066fce37006ee42dfd071ec7102e755390a99cb901a38082be50aefcc7ee281a37 0x10a1a1bd82eba2e10b8e01a700829a818406fedc99bdc38b1501dee0618c2922069841aa86f801e1c2f670be982a750b9a4abc2b250749c2ba30a5dc2e795a90a09693254e810b5e018280bad01aa65a501c0a9cc5077a42ba10a694606fe006c2a7a102f640be8c283a302feb0a19910a9c81de80b998ab02b22074902ee00b0f82cbe07aa01e640e1a8b9d4c6582c10a85318040602a6f0b98caa42aff074842cb90bce54a150adf42a770b8d55b02861325062f81ea50172a80a9d82ebc0b0e81ee007df830beb42fa10bdfc02ea19410b7c419f50a18401fa5542a60a9d02eba0b0e0b841ebe07df0b37100d9535040254c5c10ade0297c0a9a82e3e0b4cb72590a410bff42cb3069e82f315aa06b942efd0b3f42af90b9b42aa73b50bccd488f0acac2cb50a0c430bf88283907484021d4dc10a0f1be019f0078e81de0062ddba01bfc069ec6c90949d5bbc040a842a6f0bad42c3307ae42b753e20b2cc2eef0b8e401d440412750a7c8b8828f200872150429f300721020406e20caa5fb802c2b700b2b87ad00c29741c1b390b798aa02f737ed53a960a040242a600b8d09e82af0073c8de42caa0adb8383807fc02ea54e01079c42d0c42010bdbc1a3843a961a040142a3c0b8c02ca60bc993d4036a59c10ada42a630a5b4c941be0076c42e215380a0b4bc418aa078ac00cdac0082f7a)) (cond (Nat.blt j 52) (cond (Nat.blt j 51) 0x4700764320428a90a2ac2e733ee072d4036190010af902bf00b9d02a2400ed653042ead077bc037194c10b3801cea0a865380402361c1c56f038e92720bcf838eb0a2882eb46750e3bc1c65082cf20b3b82e7c07a98dbc1cb023d0baa02c720018f606cec1e6b36e3aa0baad9b40156e838e72700bcf10842f3a00965150429fd0baa42e790ba9c2cbb0b3bc29ad077a41ab60b75108041cac076b82e6a0b4e028a0063cd9c41e32943c61b04006b0aa88af02e760acc82001d333ba3030a95318041849a800680aa9c20bfe02873282a7f441df50b9ccae42b2f074c42eed0b1ac2ce90aeb429b107090bd03069e84c41e710019c2aa6402f700bebc28662b80bbb02c6a07bc02bac3f90b3a82e702e62ad064c0be8292a0a6a82a2c064c400660653c2f6f0beb82bab0a9f42e710b39c2aa50a1bcba01a770610b8ddbf429af081df307088adc2eeb0b1a41eef06be42f310b4c42b2d0ba842abb3e90acfc2ce90bfd8286d074d5606dd1cb41d41df5070c41ab043a72f7242ab00194ad82aa40bba82c680a9f0e077c81c212f11c2f6e0beb428640b9a81eee0b9c02ce60b3a29724c6810ba510804b80b88286e0a1a829fe079b1ca801d44001063a01df10ba710805be29f24c6810b8e407c2a7e202f680be9c283e0a9d81dec2b00bb902c6207ba02e6a0b3802ba40b38954028661418e5 0x10e1e02e508601009bc6061102cec0e3e81931079c019790738838e4065f403254d414353b20a0d41ca10b6ec2db10bcbc2009b82a4bd029a43f507a980786e837255201076c82d26226064b400a6709a82917c4d0a2e420bcc42a3b319c41b7007394a0e4901a6a5ba071f41b78079f42dbd067e800a51b76c60bdc038b430386c0097541042ead0a2dcc5ef0e3f038fe6b30065211040194c4410e0d82ebd0bab40258854106b9c2cee0b3a82dbc0b488296e077f01c780649c1ae9073808801e660bbb01de20a7902d6c73236c678581ea40a3e1a94be4cbc1abf0028070a2cc85eb0e2bc26af0baad7842d2144007f5498c1f460a2c97a82a3496c651a041b68101cbd0838fc069896c81c7506dc01e750b6d419f2001f532620c1cbc0bba02f281028b0157a038ac071c42ee20a8d019230a5f01e7807a901e623ae2f63b8421650b04e8829eb079fdcb42d6f06dbd9a01e6f0a3ccbcccb02cb1001ec98020a2b82a3006d942efe0bc997981eb00a0b02cf80b2d02db206484bd01c72079d81c6f01007a097942ef50b9dc1cb90afa42b790a8a42eb3077d42ce70e2d42eb56a90a8bc2a2d0bbf4282b0b2d42cb30b6c41b75069941ae3073c42c350a38c1c6b2f400f5e40bd9820b38838b40bad0ddcc2428ac0b9d81cb8073d82bf4071a801a91aa23c382f655e300eb65104382906af49) (cond (Nat.blt j 53) 0x420b7e019b10b5902b2a0acc82ae20bba02f623a70a1902df00190bc0be0740e1990c4025d4dc10c2de80bd8023b90aec8ff41e20078917c41cfc078e028623740b7b82de00bd88d8400725c2f020779c2cfd0bd8c2ee7198b0ebc007158d077982cfc0bd8920880bb9860bae070b280947576c0150b80ba070341de50b3ecce0386206c8cdb440aec4ed82baf078941dfd5ee073e41e670acf41e350aefc29650b1c41c763fc0ae941b6a76bd8fec6a07261486410a49c2ca133f001b49482dca069ec1de20b3e02f3e0e1b42ee24f56280b39820bad17ac2b3a0a6c018f30b8f8f9df801fa8075b09e42b2e001b02ee13ab073d41d330acc41ca7009e901c2d42ee04f36240b1f02f200bac818640b1e82b2c22746f2773a97662ac0b6b0ab81f7400706a0e0f0f845078bc28bd073cc2eb1002cc1a4600c9313065970c6c10a8c82a640bbf02f2c073c02b34002c02ba53a0077dcec001e108194a0af0ad2740e1ac8b828a007dd02b32076e82c7c073b82cf0064ac1b250bcd81eaa07a98e90ebd78c2eba37f0090ae2730e39c70b3bc38fd0bcd419a0064d0197c101eb53af3390bd081ca5072881ea93a30bae4eecee0df81def0fc06bb02d7932637907ac40063209c82b460b3b838fc064cc307ad01e8ef429a807aa8fe4ce0efcccc1e720e398197f0bcd0e802db00b6f0be819292f9 0x400c2502b7b00374b9400da076dc00c607fc800cc2c182900342f0040ba9401070a7d800cd181938003258bc0081b01abe0063ec08006a3ca0921880640b2f41992c9ea40142ef4005302b690050f531998010b0f466400335e0055419e40040bde00103c02cff00406a0660030690b4bc0101a14ac00c3b0bac0102ef40040bbd400c2ef80020e2f0007d6839d92839220cedc2074982ee40baa028f00b2b02cf62be23972d3bb066e42c700023f30b0d41e613b542a01707b202d6606aa4506cb8de0186d3763770b39840749029700b1f02ce00b2c9dd81b6207e8002dd490100a732404ea4183407e8019aa0140785438850b58c1aa6081b2b061a81fed0aee42ebf0ba8c1a210a3ac2b650a6ec2ba70b3c42cb7070d418b3063f98e418370b2ac2c7b3670a4ac0077503843074802ebe0a3a829ba00c9635042de701a))))))

theorem ok : empty (outer blk 54 700 55 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 54 700 55 CC8.ok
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
