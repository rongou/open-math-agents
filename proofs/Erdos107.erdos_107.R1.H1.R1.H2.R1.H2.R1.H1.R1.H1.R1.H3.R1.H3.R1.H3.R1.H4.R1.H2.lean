import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,false),(3567,false)],[(3038,false)],[(2237,true)],[(1674,false),(1675,false)],[(1674,false)],[(1110,false)],[(2219,false),(1178,false)],[(2219,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x41fc036e1c8100294032e1c810028c032e1c01002844e402ea1d8100380036e5901002f8032e5901002f002ea5981002e802ea58c1002e002ea5841001b4036e1981001ac036e1901001a4036e1881002cc036a18410050ae00b98650401402a5d9410040bc0098765040000000f042e40261d8c101c00db8540400b500987550400a100b965604007f00b965404007d00b965204007e00a86550400ef00fa9450400ed00ea9450400eb00ea9430400e900ca9450400e700ca9430400e500ba9450400e300ba94304000000cf04036e11010021000bd07600a98440400bb00a9841040000009f0402e1d1810018002e5918101e00b96440400b200a96460400b000a96440400ae00a964104006200e654504006000b6541040780299514101c00a654104068025951410180096541040580219514101400865410404801d950410160098735040000006f0402e58d010000003bc100a863704007200a943504007000a94330401001950dc10000003fc10065433040000003f0402a6098100000007c100987250401001d949810000000bc100765240407802a5094101c00a94230406802a505c101800a94150405802a504c1012009321504040018c84c100e005321304030014c844100a004321504020010c84c100600432110401802a500c100000023c10032103040000011f04000043c1 0x11bf1b70db87580401fe0db96580401fc0cb96580401b10db865804022f0ed765804022d0dc765804022b12b0db76580400c6b00261d041006bc69c36e1d201007b836e59201007b032e592010068436e19201005fc36e15201003f436dd52010021e1006885e836e1ce010078436e58e01006fc32e58e01005d036e18e01005c836e14e01006e42e594e01005b836e10e01006d42e590e010021e4005c45a436e1ca01006c032e58a010059436e18a010058c36e14a010038436dd4a01006a02e594a01006f439d94a01006ec35d94a01004e436e10a01006802e590a01004d436e0ca01002cc36dcca01005e82e58ca01006bc1d94ca01004d44b436e1c601005d036e58601005c82e594601005c02e590601005b82e58c6010068c1d94c6010048436e08601001fc36dc8601005982e588601005ec1d948601004843e436e1c201005802e590201005d41d948201005cc1d94420100f00fedb50401803b729c100400edca5040000005f0403b728c100600edba50401003b6e5410000002fc100edb930400e100dcb830400bf00dcb81040240372a0c100700dca8104017900eba8404017700eba800401750b500dba8004017300cba8404017100cba8004006b00cb98404012500ca9800402c0372dcc101124036e9c0100f00cba7404034032e9c0100500dc8760400a90a100db8740400a7) (cond (Nat.blt j 3) 0x1edca609040225edcb409040223edca409040228edb94090403a7fea94090403a5eda94090403a3fca94090403a1eca940904037ffba940904037deba940904037bcba94090401f8edb640904032dca6540904032ba96540904032927498654090401e9edcb3090401e7edca30904036dfa9430904036bea94309040369ca94309040367ba94309040365ca942090402f9e6542090401b9edcb1090401b7edca10904033dfa9410904033bea94109040339ca94109040337ba94109040335a94310904023498621090400bb9852109040273984210904032bfe32109040329fc32109040327ec32109040325fb32109040323fa32109040321ea321090402ffca321090402fdba321090402fbe9321090402f9c9321090402f7a9321090402f50be98321090402f3e6321090402f1c6321090402efa6321090402ed96321090402eba5321090402e9f4321090402e7e4321090402e5c4321090402e3b4321090402e1a4321090402bf64321090402780fea9880402760fda9880402740eca9880402720dca9880402700eba98804026e0dba98804026c0cba98804016a0feda780401780feba780401760dcba7804016e0fed8780401f20feb8780401f01e80fdb8780401ee0ecb8780401ec0dcb87804012e0fda8780402a00eba87804027e0dba87804027c0cba8780402230feb968040085fc0 0x404e2eca94190404e0fba94190404beeba94190404bccba94190403be4769876419040263474987541904046cc96541904046aa9654190404683b39865419040328edcb319040326edca3190403ad98653190404aaea943190404a8ca943190404a6ba9431904043aa65431904022d43e98752190403a1986521904047efa9421904047cea9421904047aca94219040478ba94219040231432987421904037598642190401fc9854219040426c654219040424a6542190404229654219040468fec3219040466feb3219040464fea3219040462eca3219040460dca321904043ecb9321904043cfa9321904043aea93219040438ca93219040436ba93219040434cb832190400898c04311fb3ef987321904042ffe6321904042dcb6321904042bfa63219040429ea63219040427c963219040425a9632190404233269863219040421c9532190403ffa9532190403fd1a998532190403fbe6532190403f9a6532190403f796532190403f5fe432190403f3fc432190403f1ec432190403effb432190403edeb432190403ebcb432190403e9fa432190403e7ea432190403e5ca432190403e3ba432190403e13e3a9432190403bf32598432190403bdf6432190403bbe6432190403b9c6432190403b7a6432190403b596432190403b336b654321904022bfedcb09040229edcba09040227)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1011bbb72e9241011cffb6e5241011abb72e5241017c3fb2a5241017b919bb72a5241017b3faea5241017a8d93f6ea5241017a119fb6ea52410179bb2ea52410179372ea5241010ebfb719241010e3b72d9241010dbb7299241010d3b7219241010cbb72d5241010c3b7295241010d7b6e55241010b3b721524100cf55bb261d5241015990bfb6d9524101593f29952410158bae995241015832e995241014fbfa595241014f3ea595241014ebaa595241014e32a595241014dbae195241014d32e19524100fd3fb72ce4100fcbfb728e4100fc3b72e8e4100fbbb72e4e4100fb3b7298e4100fabb72d0e4100fa3b7290e4100fb7b6e50e41015b3faa50e41015abb6a50e41015a3f2a50e410159bb2a50e4101593eea50e410158baea50e41015832ea50e4100ef7b6d90e41011813e261d90e4100b953da61d50e41013bbf9950e41013b3e9950e41013aba9950e41013a329950e410139b25950e4101392a5950e41013890b661950e4100e8bb7298a4100e83b7290a410149bfaa50a4101493b6a50a410148bf2a50a4101483b2a50a41013fb2ea50a4100a9d2e261d50a41012c329950a41012b8fe661950a4100dbbfb72c64100db3b72e864100dabb729864100da3b72d064100d9bb729064100dafb6e9064100da7b6e50641013a3faa506410139bb6a5064101393f2a50641 0x1012d5d618ca810138dd218ca8101c9aa532c6c101c890cb2c6c101c824cb286c101bf98cb286c101bfaa53186c101bf2a530c6c101be24cae86c101bd98cae86c101bd10cae86c101bd2a52d06c101bc14cad06c101bb8cae9068101bb10caa46c101bb250a986c1018b610a986c101b9a0ca986c101b914ca986c101b890ca986c101b820ca906c101af98ca906c101af14ca906c101ae90ca906c1013be1ea58681013b61ea4c6810118214a586c101ac91ee0ca586c1012ad9ba1ca506c1016c618a506c1010e214a506c101aa91ce0ca506c101aa18ca506c101a994ca506c1010c598a1d64c6c1016961964c6c10168e18a4c6c1010aa14a4c6c1012cd8ea1e50c681012c58e21e508681019e0ca190681019d8ca150681019d14c9906c1018a95098c6c1019caa532c2c1019b8c86e82c1019b0c86d02c1019b2a52cc2c1019aaa52c42c101998c86982c101990c86902c1017c6196842c10169610a842c101982506842c1010da086502c1018e8c86502c1010ca0864c2c100ffe0ca442c1011fd7ca1e50c281011f57c21e508281011ed7ba1e4c8281011e57b21e504281011dd7aa1e48428100eddd60c8281018a0c85902c1016f95098c2c101890c85502c101888c85042c1011ebfb72ea41011e3fb729a41011dbb72e5641011d3fb72d241011cbfb729241011dffb6e9241) (cond (Nat.blt j 7) 0x407f265d864a0407f0865cb4b0405efb76ca4b0407ecb65ca4b0407ea965ca4b0407e8865ca4b0407e665cb94a0407e4865ba4b0407b6060b2a6e5928101ed216e59281016cdf921d6592c1016836e7f8ec1019f372bb0ec101a876ebb0ec1019ff6e7b0ec1019f76dbb0ec101ff2a53b0ec101feaa53acec1019c372fa8ec1019bb727a8ec1019cf6dba8ec101fcaa53a8ec101e99953a8ec10199b72b98ec101fb2a5398ec10198b72f90ec10198372b90ec1018fb72390ec10198f6db90ec101f8aa532cec101f82a5328ec101dd195328ec101ef2a5318ec101eeaa5310ec101ee2a52e8ec101edaa52d0ec101cfa16e58e8101cf212e58e8101ce952e58e8101cee196a4ec1015d21ea58e81015ca1ea54e81014cdd921d658ec101585d8a1d258ec1014ba15258ec101a99cfa1da50ec1014adcf21d650ec1019fe19650ec101591ce21e550e8101deaa538cac101de2a530cac101ddaa52ccac101c861968cac101ca19528cac1015a61ea54a810159e1e994a81015961ea4ca810158e1e98ca810148dc921d258ac1019a9c8a1da50ac1013bdc821d650ac10198e19650ac101991bf21da4cac1013a5bea1d64cac1018f61964cac1013d5bda1d24cac1018e61924cac1013821524cac101ba99524cac1014adbba1e550a81014a5bb21e54ca810149dbaa1e50ca81012ddd6190a81 0x407e4edcfbab0406e4dbfecaa0407e0dcbedab0407e5edbfa9b0407bcdcbea9b0407efdcfda8a0400658773eea2810018f7ecfa98a040063d72fea628101f9decb73b6a2810019397b0dceba8a040060cdebb73ae62810018ed7acdcea98a040063af2faa628101fe5ea373ae9e8101e9b73aa5e8101eafb6fe9ac101a936ffb1a8101a8b6ffa9a8101a836ff29a810018aeedfb96a04077adcbea6b040778dc9ea6b040776dcbe96b040774dc8e96b040779dbeca6a040770dceba6a040775dbec96a040061fb63ae5a8100187cc8eb96a040768dcea96a04076ddbea96a040061db236e5a8101a86df2a5a810198b6ffb1681019836ff9968101cf372b996c101ceb723996c101cff6fb25681019a61ea59681018db6e7f92c10018bada9fe4b040062e32a7f92c10018b6ba9fe4b040733edbfc4b04062cdb9fc4b040062c3aa7f12c10018aeba9fc4b040724edcfb4b040062aaea7ed2c10018a8ea9fa4b0400629baa7d92c10018a4ca9f64b040721dbaec4b0406ffdb9ec4b040061fb2a7b12c100187cba9ec4b0406f9db6ec4b040060ba997b12c101bbb727a92c101bcf6e7a92c101bab71ba92c101bbf6dba92c1001824c65ea4b0400608ad97a92c101ba76dba52c101b8372b992c1001866ca9e64b04006192a7b1928101e8ddb6e128101e85d76e128101dfdfd1976e1281))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x546bc26336918076f5e3075062b018bc0770e2064ac1c09d8b2e8661061d9fac03990c4173400e6535042944c832150e011e90cb85280432e14e0133b5f2ea96109058432610b0405bb0baa96e43b05ff4192206726d007532607b6a59241ea9641907aa5902413733bf0b95328041e6a5790ec1528641a07236a56817e30c8532806e1790ec100ad18b49989882b8193e43e0096433042ea58e01112eda954905b0ba95380400c8643807ae1906410c865380573643300753208059f8c990428101cc16908d401d8c98154186c061f170a2060d832e18a010cb86380475af66152223669f98eb8c95042810762108059dcc88072a3d00619c1877481f418e6060c5df1dbdcfc192f42d3fb0cb953804cc8da96a0432874e520c9c32e196017e023001cec193b43f5710cb94280432e4ca0127752f2311a50542108059f4027b116c83b4077300e94330570cb94380434bc2fc012fd0ec3acbecbf49dd6b9edd02270a97350c8632805401bf003f72d01060e0183e0fdca7804ecc18670fdc878041a003f6e9416fe6e200dcba105ba57e52e11e90d0032ea581062e85c48e49bc7f47edda1cac18fb2f3eba9549041d8c82011f1532940b05eb07f194e506c10753108058c6502c10c2ac1ec2ee59790ec157f01c9432194a010c863180594a506c1b86e43b041d4842016a701fb7b6ff2ac1 0x41d5086010b9421804cdcbcc32e1520173f85ba32a0765bf8ec10c852180418c07e1260060b039c18fe064903a11e81c4192e0e9134101a380f9007532404ca5d6ea4e8162a01ef8183c23d061bc39018fb064ac3984c53841867473064843951dc1b8019484c1ea9621904bec1d0842015e60098421042e508201061a10009432005d0754328042ea4ca016f24f320317b0796faea9543904ca800c8542804032151014310c8430807aa58c2412a501ebc2d418ec063f02dc48818b6eb8543904ac4193aa58c6413b4426310a07aa4c424101ea97f88a418260b00639c18f70b20fd062c401d0c8c167b67300754360419a316d74895e7cde58c01801dc18407a70ad0639018f40af0fa4aa7ff060c01961ea9643904193aa590a413b600654210472ff086432804219042016606327606eed96fe4b042e4deb236596810609419216e90e8101df9eb897b50a4062ec18eb0a60f1064e803a50dc14681c673b7270b94328061ae4ca816b70c86218048590c281001d82c168caec07a77777ef3a807d062d018e407f066811a9b462009865105eb5ffc3a4187d526431a055c89f21ae50e8185b943a041881dc906336c6bf01dc97981e018af062d41e50ac1f508c032ea4413fa076062f81e4390192d061e01c89e0d0621ea0a85dfa42ea596012c182708e3ca3a13ed065e5f0a8463060) (cond (Nat.blt j 11) 0x156622c22a7ff4a23a40fc6e74bcfea410905bc9ae863e106298b9c32cc8201fea9649043c02e58ca502c152612b1b200182667a12c0658c197312e179067805d490638c1876061a418391e110dfccb43dc3b5b903894b43c61ae90e81eb86319052d44ddfe17b400608c4a41960065c04ac5c85d8196612a068e81a3873f6202b856853a66e7f700cba4304dd54c440c2ade9a1ae8ca810a8442a524c1a6a5150041d8ad35007ff125064f0196c127172068d19a8d997f1cec19260f20f957a36a1418ec075110903d407fe124064ec19611254b7065ac4985c419250f51290ae4af4c19f50af2188c1a621c1a3373a5fb53b6690f73710054212058a114040f00f7578215430a04150c42010f1071420009cfae190e4112d0a501fe03f81935064ec3fd2c43bc2a0d0a91234a94ad0fd065944803a42949c42f807f70fd064d0193a0fe4b00ee0a7302a02fc2ea58a010ba96180419ec1205244aa52647e0fa065883f45a01a6e062e82e54c6010f70ed098fc1a292ed0e50a10ba0018e036633e0096321041ec18290f607807f07972e0096211041e7aa484241864ba3b041a380c8642804025908c101fb03c81929064e43d04fc19a60e307b00ea4370419a706f064b83c92903d91f13e92813f003f6e541063c53b41873064061ec9a4a7a877476e06f2a577c06285b421630b054858c2c1 0x13ba00dba64053a436d94a011261b300fd5db8e9d2941afb6a7481a38066f418a8061d81870067a41a600fec878054c0e061e54d86064d0e90dc8eba6a048bc1b4afeb940905cc6996d0ec13b11ae121060d138fae7d0ec117401ba81a3a3ef7683a137b168151d45b8dcffae55241ba95409048a53d437218a0116946a01efbfae506412260dc863804372196016f166417c1640018bb061a01a710699cf9c1a2872c0cba4380402e9904153306180187873e37747506bad9dc025508c100984310418e4065e403ae114100eb865058c5dc85d1c80025900c13644660648046f70609482380f00dc6408045f373ee9a8137e56001db98b6ea790ec1b65e43b04df432d94a014ac1770ea01bc1ffb72ff92c1dc6fe4b0439d972d0e810dc6528045c803b4067d5be5cb4d98d88d065a051aa1a21a04f4215884068f94f848832a58e01081866060b85988accddba84f45c44cc49405602c5f819621d3f13a83fd500196500dca84053c019601432a59601061ac58772ffaac123639bf418b10019f01a51c68c193d00dcb840419ed6f172533e065901831dcfea8a053b487325f1233fea95490418256e142c6f90fb4e22f2062b50c0d0c83208049063a43e0384588a1bb13400182f135065b0197c1371a21a017e067ac19e900eb947049060b003fae9414e800feb950403fad14172b5ea)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x1fec610904db1fd528818673b4004310007fb0c42410082ed0649036d482010f90053202058fcc951f7d90c8241003eea5bb12c10f51c18ff952c41b06e3b25681003baa57192c1a95ec4b043c3fb104241063e4031904c1a95c41b0594b106c1b8ec65a054a02e544201fec6439051b14590c281a95c43b07fb10c2410080a75707280ba9528042e550e01a9ec65a05f83fb18c2414663b8002e54860117400954210401118818273a4374061edc9819a0a96c32b072a58c241066c85bc588fd819784f20ff0018a4062b06841962065f469558c0fec964907fb250e41ec9f64b04193e43b7aa0018b3068d81b3e17227a1a96fc6ec5343018ad26e1fe06a8484be1f70ba6328045a403298d41061ec187f965c43b049bffb250241ec9f43b0549c032a4c41126001826fec94190401084041269161c96521904026f062a019b60a8062a8267b6753c28818ba001b321666f017d26e4b04b21eb065a04f818733780cb6328049062d8d7baca9e43b053f83f800ba6528055eca65390420129019784aa065896988b08c01bc611cfc03f9914127ddcbfe6b046062c40cb8e43b046f418af2340018ac0fecb7806e32a5a81b7c652a049db19790ec1736016a1ddcec1ec59c15995932ea5524100fecb4043fb2da01062b0dfc187a37d4a12ad47f064edcd8efed9710ec1ba9c43b06e9b10ec1 0x101fd019fc06bc41afb06bf41bf173d78196e065b19a5ce5a06ff41864a96421905298a847f08ecb8819a3709063a6a59042415e52bf5ab58197a068c54060e819622b6260652ca1b041a22b85ca4b0436150a01b8c643a07b1be92c1d8ec65a0407eb06bd14060ed1f88cc1be65fa1f62afa9652190419ee25fd8326506089ffae3299681067ac0060e819ee14c36e13286c1b8c963a04ca10428106890000a91030465be141a22001aeb06afdcac18321fb47327b0086322041a20b8c943a06e3290e810b3432a10b04beffb284241964ca1b0402ba06ab019a2076432804791db2e5281b86ca4b04a9c19680019bf06dfbf2a59241ca96419053b018af27a1e0064f761ba52c1d86ec4b04326073e00ec4370459180198819b556e5ae46406c22c108b419f4018fc19b4285064a01d0b062a139d3944066e1c1fa1b856d1b91e51e873bfec43190518aa5b10ec1229067c48a801c03fb2941064901af8201d0192812c064d86cc19e93b7112c4f8d08ddd5246700c6323056a819ee1acca963190407a91ad0609dfec18211ae460066bd9b8ec64a047f8c1ed2237bc7b8066a96019b8cd04b12b019af7fb016a58d419aa067c4192206bc8032a58c106d0695aa0042100040108408100942170418d49c19b37928d17c7e14b4d06c8419ff066a94ae506810064101047952c31b0654b186c1) (cond (Nat.blt j 15) 0x41a720698d6f81875ca9610904aeca940060ff2a590e41469069edccc1bbb1001d0c841066bc01d50981320016066e41b3c56023106ff1c992c9cf018343205300678cbfc197b069f84a04847fc8848894e13d81a30065941963470ea6fc3b0616d8ca81603614860101ae81b730a8066ac19b506ce01b3406d806064154f02d90ca0106fe5bec0250c541009431704ff4fdcfb41e89b01c332e115bdd4a428c19ae2f87fd2680f906aac0066c5ad81b6f0a406cd02e990e017d6e41a71068e8b635066981b2f070ec1c396c010c41c1520241bae6703f03b23a8062ecf9018eb066e46d3fa90c241fea421904186d061ac38659690ac1068c819ef5eb2fd066f81c02066a1a8d1e418b650bc988d7ec1aa14c053020e0a0a96c41b04398bc01a7b5a92a98f106c1068f1785ba63a040581c32493e018795b0069a01a31009641304197c06ad032e506012f6066dda2419a16b800ca965041c72a590241068a4ba978819ad52818ba56ab29948641068d48f90d8ea95a0763a996810bcea6fc4b04183f018a4196c0698c1cc0070a084ee5a6068f85f403b728416731818018a6763dcafe4b041c2a060e51a032e15f25ea069c2e328ca810168194a906c1068ad2001c2200942150539c18685fb06180196856f00fa64504b2bb00a410304bf4ae15eda065f819fa0689c65b32302c3614ca01 (cond (Nat.blt j 16) 0x59859bc02150c4156a061f01cb600a93110418e6075420807fb28c64100863200419ae1328ec106bd54a18c68106bc2a58c42416a5428310a043dee0f286c10002994d4100a96310439d4f81aa4001a28068b01b3a22c06ebc19327ef76ddcafe6b057d97d0a7a806ba1ab0c3fcb8ca54a0550a982c1256b07001a24005421104db42e550601066b29908424106b8ae3299281765954a63b0552e98e81b8ca95a0402e15181001bf6067e419fb2670ba42180402a109c12c1ca228d8c19bb066e41abe57c069d05070e81ae285b932a0419bc06780021484814e2b8ca63a041aef0648028599c07a0b8c965a04700c963305ce02c54e819ab0669d3bae1728ec1ec6fa3b0428c2b0026356b5211018a2061955fc50019ed067bc600a96330418a0733109995b55fc02a4c8c1b86ca3b041861004065cc2a41aa200187006acd3f53fc01d0c9810699098699484241066b02992cc18f2639821a60b041c81ae00166ef06ea02f419e0067a9bf4f06add1dce0065211072a588641535295bc9801c2b7f57354e132f067c820608c8f08bc19aa13006ab40069cc1aa623c66862006a907472158a0182c0e0fec6319053a41f43610c60100d8544040566077ca95439041880069d01a385f64f2ca93109042e498c006184446c071a899418bf062e418b57fa2664f80f13f01a3326067a5f07346a 0x41fc1fa12e9868174ba62a047d8192b008421004be95b41b7b6f312d01ea81c631780f17fc072902f01aa10c1979065dc197d066841b2d3b54f23f606adc288186800a9613059d5a945a01b65002e81a7d069fc1c260ef7fa0637a8071845d81a7962a4dfa12060f14c00150c801072a45fea643904192f0c1ab34340cb6428047ec4c0d5613ac068c8006bb94b002590d417f9a96431904ac41b2a590c2410087541041cbe7f4070984b82a01b2e182b1106943a3e10d75218047981a364ef75dc94a041988610c28106db43fee324ca81068a54d80066f018e93e4c68c2c1964a32b05aa41d9086013b935bb8e06da000a9069b81bf50be7e9482e90ca017b65f8072d01a6b06ff002e190c1072dddd41c2e1632e87f706accf841aa2301a7a0723c18af1200650b72fb86b642a040219088106cac6cb85439041d849c484032590c1964ca3b0469419b1061c8488e65ca42a04ec040018a80b006bb5044ebd6066bc02a4c0c1421a30b05b8ae3290a8106cec006f901bf03b47a03ee6fa062f01d9f9170ff063b41ae906af01b2a35793ea58c24144e428630a041b20001b2106cc5d9c1c201357e906a94ecc1a74079068f01be50ae7b900ba646041bec06306280019084410a7cb862190585064ea0680f97be0629994a8c6c1ec9fa6b057803c48d8ec95a0655328ec1001aed06af81ab1))))) (cond (Nat.blt j 25) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x418b56e10019737b8066841b73278065fd7f8eec1b6f0709887be071d01c2a070e81b7b1622802590c017e72c1d6b062dc6ec606ec46943dc6b46d01ab4065e15c419bc066e90d803ea594106dd54c325ba92c143d0fec988041af71a30819a30669c1b711a7015b41ba33e91ab069886cc5f8ef068c1b7f17a3a800197b06db41c2000dcba605edc1c6d13b7e11418b11b50759402190c0106dc40190c88106dc9ebc9bc19765f572317908f9469c6981a3e1a400197d06dac6845e819a172406db418e8001d656bb6ef0ed06e9c0065cc1b6306fd4197506d9c032e1941065a81d2b0678002990d4106600653270402d94d41009653504196a00a6323055b003aa594133606ad17bd78c192d06cd568c39c5e11cc19780649598c36d50a01d95ea3b04036d95014aa00dc956056064f837150a014a6c54e63b040060c8183e0e52ff3fd069cd8d81b2e0e0171c96ea3b057e41a68001b610669c1ce2072f15881b2e32d341b7232a145bedf29968106cac8e97950dfb2e18e410658418ec548632a04be80072a019a3072e14f8ca4906db802a10941072901b29073d402a10dc1073c9dd81aaf06ef4abc1c32066d41872060e9fc02942919f1d6e98a811fd064c836d086010bb06dbb2e398ec15733f20fecb4805be2d328ca8101dc01aa906edcaa41c2c0729429819af061b018347ea 0x44800210c801628431a041bf206ac44894a0c428100c06884206e901b74075999987881bf606ecc19e50019b00688198cfe0e201a222dfd41acad47e56b461f006fbc78c7c87c419fa067e01b205714740c1be5140194c841007956b4af8bfd3ad5cfb27e92c14b60019ac1ca067f802190d811eb06fa87b40290c8c1067d01cf006bf81977067e98f4fc81afa46e067c81cee1eb5676ef0064323046f01bec0096436041c3f071bc1b670dc9658055991d01c01b2f65a1bb001b32070e5b7f10729c4273061941d647eb438063ac18691aa068b818b100ca644041da26f6075a01db2075f01d3206f91aa99d018200678525f06fa06fa98e81b682aa965a43b041bb91aa4687717791a906fdc0070d987ee0729019b106e8de0669d100b6435043802061955b42c019f80019a17e6066bc1ba12a6066b4f0a25ac62c3e962e133070d167ec101be006af5c80dcd1941f018e265b0085320043ef2e14864106e941b74067c58b8dd40065f4197e7e3066b01b7e2a3066a8c07f5a90758d8a4f998ac4c002dd0d01075f82f41c3049fa01c26065e86fc93f8144881abf06694dbd1872e3a9ac1581d27b7ca64a043d86cc9fc1bb60e0008432104dc001c1d3e59ef819a706de49f81c2c39f901c7a00dca630419fc7ed00dba60050ca982c107067b0600019a9066b419ab06ddd3906b6e3294e81) (cond (Nat.blt j 20) 0x117207201c9d48fb2e10e4106ba53528430a041c7f001c2906190e56806f8819a006f724077801c3a3f2093d0c8d48019b6067d8189bd81c78001b81be106494fd17c41c394f51cd381e57fc193906fc5c8c1dbf0729c1ce30fec8680403b2e1412710638c206cd8f112981af006801bc1bc81901c34d7ea96a0406fe076e819ec06cccf4a3066e00060f4756106eec193306fac1d210686fd076e41cc1ca15f53280db650804036d948121bb5ad5f941b30067b419eb067941aea4a0cbea96a072fea5a8113f066ccbe01c2f213a4182d9328ec123a2d790c06ee0d380075a01bae06206ed418f9054320804f9c192c42806f9002619041073e5bd41db106b071e41cb5061fc187d4f14e7481c69658432a05b99ab819e206ca64ca842c1066f51e01ae21391fc6ff070a578d78436d90a01643b64c93b048cc45bd5e706ec4bc074e1185001bb45e000cb76504bd52fc6063856ec3590ca01d6ec84a041bad0fed65807b7f2de810035d90a0122b2c3fb5d6014b0edfcb6a05936e4e810ed642804006dec1ba23f6061b12d8186e4e0681bb2075d07c01bf03c18e63b5065801d2106fb81ce86e4065c0197206b8401508401852a31b041dad06fc01c3c06fd81bf42ed43f0658add7292c1852a10b056e0afc1aafd7ecb6a079ff2da814ae0ed7528043f9d4a0175ec84a056a610b286c1 0x10be0bb2a946a0789531eb071cc1ca3210d81965072ac1c751f61a01c0258c9c1068d802a4c9411ec53f078a01a2d1ea1ed0863208041c01b31962ca1b06df2596811e233f1a0001ced0ef062941d3b0b8327063e4187f48cfc2a82430064fc1c6f1ea733110b00070991061f8cf81ce20a973e077e82dc2d0a8918c1dfe30790021d9041071ec4f0193166326913a071a4fa869458469079c024187c3ccf029c1cea0ec062881d380b5324063d81c7a42d064f01c6c06fd94901bbf141c681691be26f064d819fc067985e03e1ce002150881268066ec1baa071c45e86845e4210c42010fefea31090402c18783380a3429064e01c7e1e9173738077d02c41c76072f02d5f981d6b070a05e002a4c4c172f066dc3d0786d5328ec117d0fecb58050c14c401c1874334072e01fdcd01df00ad0aa278439077d00194c8c11b90e962b075a81ce10e3061e41d2f2fb063b41c7106bd02f81a23fa9643907ea58c641071a58dc1d50c201064a098c1c3c07081ca05ccfc50b068bea4c42417bd001c3307972e077a81bec066a819303ff081c645fc2cff019fe066f9bf81b04b8006fac1e01cb109a6e7173067dc0061b1657007706fa82881bfa076f08e01c3818cac1962075a41c3672c072c01df9072981ca00054202041b214a8c2c106c9f2e10824106be3fb28c2414a507016e071071881b21)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x45068b88d81922076c41ca6075d05ac4d41cae5350db521804015084c106f850cc02d509014643346f10018fe072881dab075c0af81be1070b01beb268075c81e78060910cc2e50c601065f5c9c19a5078b5b8d4c41a35069941bf467f76576943e071841bac06dd07bc1caf33923333226b431235001de0073f81d2c074884801cf4062c01d32062d81d6c0e9072b8ce0192a0e63f60bb770078b018cdc0ad11d41e30787d9d301ce4147b07b42461065c04cc1c2a0fd5381eb06fcc00e50622b31021908601062b8db81cf20b976e078a839d1cc1e2e707d0a52d16e073881c7c124073f03f818b46740ae47017456a06decdb41dc58dd76d9281001c347c18ac36c073c02dddb01e280e50e22b0471078b1a1f2214ac1e76073801c7a404881cfa0fc062c81d68334064981b6b072887887841ca446e568085ac2b09e0dac1c7816117007b07501e062acdac1cef0b676b0789c390384abd1c01e2b647c4752a073e43ec18b10759cccc192506da81ca11e11e00728c6f848598c1da2328610f0196b070954cc1bee145e07b436150601ec96439045e069c1b2895ca42a045ec0070bc2c90e02f5a2ab46c0629cd9c1ceb7670788c3801e27547b43526073d43dc18ad0758ccbc192106d981c7d1bd1bc071fd1a558c02190981079c0a071c85dc7805a924406018a5365073a42c1d941e21 0x4032e51c12fb06be81b24701e37079941d75181a2b063fcef52071a9cf41c7729de4183f16f064f41cf93e33e43e006bd01af266b639d8eba6a041c3bedfba6a058c43b594a0165db43a04006abc1e660076434054b01901c28077e0bd41afa063c56441e31078fc1dfa522341c360c1ba83a20754108041a2e068a83480076b4ea148118c1c2a062070981df606be01afc063bc1e2f078f418353792836194a01d8ea96a0763b29a8106d943073ba99710ec106ba01ae666363962b5b324ee00062a818b4060c94a53f69b254e81337fec954904cdca962c41b04006d8c1938738072c81ce80609818b0525001da337e0708159c18bd06cc819f1fca9549041926060a93dd6e94e94ecec41ce665ba43a0401c2078d9506fe41d605610c19f6067b81c2706ff559005f34bb070d018e701306fdcb901ea6068d9db81c60077a4dcd4fc1b773712363b25a81cb864190436190e01001a79078c0f06fcc1d7e075f0192a27406fdc1db7072b81c7d070e07079801ca12682e0007543404b8cb909d3b2a5924106b9c9e12fd4f01d904201060cd4fd4e81bfe06dc1de4b9c9cdfec1ca70ca8ae1710ec14af06acd7d8006fa09c89cccb89d01ab2001d7606fc4253c06581981de01ae9008d41df10648c1ca7076c01d7506fc0b8c6068ac2232777468067f4193d6e953706fe81e3322a008d01df0) (cond (Nat.blt j 24) 0x1070f5aa19d16d41c755b3cb9521907ae7f12c10657b4a6eb95a058b403fa9901071d403fb594166b71d001cb6076b01a62064d81ca12033f4774061d81d30076c02841c65078dd8066f9fc01b3106881ee01a5ee81dee06e08fe01b29070dd9c16bd6b4185ec01881974071cda66a6dc001cb5201d7a077b58bc1dab066f5df41b41a61064d41ca01c025d50413f2772061d01d2e5a45a5770061c9ec819fe7b6067072b0691fb9ee01ba1076b818647b0cb931090418bfa6db93a05976e4e815aa5a87036994a013f555c065b8fc41c6d06c8d466a001da506c0799c1e75067143067e419b7064c5099fa4fb8fb01c7e00eba91040071b8306a065079941e73078070f01d755740778c1c605ab06dd01a33067d419af6af677eca954905ec1eb9f981b215377c186c072901d2617c3ed3bc5a35a5070ac18b83bb4b8001a018c1e63076070e81e2c07684453306cf01ea1066ac19b33aa4b606ae41c3e0679c19e37bf5a50728c8a01c68cb86439041bad06447f0d8642804006af41941801e74073070dc1e29075f81ea432406607b994941a7625eb9f072801ee25a1074b81c290042103041c2417b3abb86c43b041bb5061903618ca01141c38092c418b106da8ea95fdf07188000ca933072a7d0ec13a857c701c3f001b6e06484f8c18ad071b1df4006ad41e6c214cc1d7a06b070bc1e21 0x419c1882802a42841cb2001cf40bf0728c41403b2a4c15c19b957c066f478c1b787b9079c81b74078a41941801d790d8653804d07cb01f8f072bc29800bc072801f2f06afdfcc1b767b706306a841d26073a41b347bb0a45bf075ac1c205a7001cf20bb071fc1f2e06af9fc9fd14072841888a41e71141b6506d8c1c7100ec94505a9d7a16992909901caeb85ec4b050074d0fe402194801006f100b7071ec19b257507ca81aba7f0071fc19c607c981d7a5e5075c8fb41c6b071a41c653f042d0db63280419c25e906ec8fe818f74f700e071ec1c7d0b5071e41e6b0674f6063d81c373ef06eaedbb24e8147e0feb6580400739c6dcb0b2071d819ad57007c941ab57e906db1eb41e6606da01c7a077f59507075842e994e010c2062995c5b5e407a0700728c0241c76071e17069d42c01c74079981bf4069ac1a6557b5e347a5b33ee072901b241c05bbcb6521904bd41a690db6538058c004dc841e3e00e9641044071c41c730ab071bc1e613e40d6dc1a66069816f91d4fa41c7fb8ec96a040071fc6b8ffc2a41c6d066902077d01da65a54233ef06c62c064d81a643ee001cbd3ca076dc2a01c6c078f9f076cc1df5069a41a2706794193d3fb0757e17bf7f7072a1ed5dec1c01b38779061f41cb5061ec1d371ad7bb20274ff90816d90856d10880064f01ca7077d01d01e6106cc41b2f))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x444ec5bd07a9c1cb9068a18910941a266200738c1ae64ed0e00b2962c31b05dc4f800083bc1cb32c183e06b901d9d9019ea2fc075b95c4028183d0ee072c81ea4067072d81a256214220688d7f41ce0076c470bb0c2bc2f5dbe5970cac106c8000c3b01cb020183b07bdc1b2f076bc182d073e4182b5fa23b070801cdd7619281181dd5a400ea072b86060e41ef506cb41dad060ac1cf77a7060a57e01c66063072cae1b0cac14bf070f5d9000e8072b04060dc1ef306cac1dab060a41cf57a50609d7d81c64061072c019fd5f7072e9eac1bfc06f73d2f553c566076a4fdc1c3c76300ec435052f4dfc3618860101e072b41b1ce83941ca907ce01b7f06eac1ae87e27fe283074cc1cee0b237b32b0b9330063b17e17cd6a820758018b4379070a41a785ab568076002074c81adce43901ca80b137a063ac1eb3741cac3795f3072d818310758c1e6c0b85f737f32907cdc1ae77fd32a32f5f232b0bb33a079e01b7a0ba53c06db9afc02038c1ca707cd81ae67fc701cab06a066b819be5a12431bf1425f1071e41c75071c41ccff01d02901d41cb55245f2064901bbd00306df1efc406d9969c1a419ad0e20729872003b2a4411bd066f01e7506dddcd81ba7681ca95ed07ca01a7a070941a725f04b3072cc2882bc1c81aa45a7001cf50e00729051836419bb57e066fc1b7a7bb079d01b76 0x100963230418b163b0f92fa1618ee86c15b2001c41f2d00b94350419c1b32181d2f070c41aee931ba0b0650ee86c106398190c420106294457e0ef642ba1b04007dac1b3706e9578818a3864cb3b055ec3b01b64569001a4032e5101069a002e50cc100199ea9df802e90cc1069940064073a41cbd621930b041ca29652109041de662a612ec3dc1c63865cb3b0407c1c0606cc0cd41f6f0d8651804371946015ff06a91e814b81c69943ba0b041cfcfecba090406c1f7b07cec1df3141cfa068d41bfc06ae4463e5fc061bc01d8c901062c9db2e4e81018072c4193a061b81d3a4b55231c1ca77b2017077bc1f377f17f306dc41a37061ac186d63a4b4072a9186ca32a04400cb323041ca07e5ecafb3b041ceb01386cb32a04182e070cc19282c041107cc41f3300fecb5041ef207c803c81a367b07a806d993bcf9003ae8c8106ce41863061841d22073a99a41ce600ba4310402ea4c41060a5ef41a2d0648c1c2e06bbea572d2c100b930304193100b931304182c157ada521930b05086cc2c1077821b2d0a81060f52900621940b0418f562847e25cf42e8018500ca876040141cef004073c000c1e22002078d400f3072dc1e81a363c186207bf81ae80709c1b364ef060c0bf064ee5bf063b81d6c067c850e0652931b0420b2001a834f20f1072d4d061801efc06cd0182e070941e01a34) (cond (Nat.blt j 28) 0x41cbd062c81a2a0798800bd079d5b8018ed075a94ea1b2d0e810728402e500c1066fc2dc2a83ac00ba06f881f2a07df01fba06b8836a586010a96f773b6e76fd076fc1e96d13414c84075e01ce406fcc18ed6bc077ba92109058aea4ecc2c107fac1cb85b606e139002e42d81bbe0a66f47386e407c99be81dbc07740d52fc8ea96a0403b20d0100c8323059c41c6207ecc5d41f7506ab41c7406cc4510192b0639c18f12f76b60a0841c41942a41cb40c1fa95b8439642931b041a44d00542f01d56b9890006fbd6678637074a5acc00af071c00372e941067f81efe6f2076d1af060dc750804922a067cc18e11f31ff932ba0b041be0072fc1d141403b18d01063f400aa0ad07fb01efa6ee076c1ae1ba01ce90746ad075a56d818be067e81b282c1922669401c81bf700dc7520435d8ca012251ee0029c1baf0776e57296b507bddbac1dad06807d9c1f7307ea402950dc107e985a01f6806dd8371d4a010621c1975140219490153406ba9f995081d63071941b22597575001fa306dbeea4c424157300284197106dcc1da34fe862ba1b05006bf81f2f074fc007e0a207f07d8402590dc107df81fa006f16063c4f7644cc2dc2881bf7381f2d75cb94a061b2e5281074ec3f81c3d06be89063d01bb075cb93a061b2e4e81ecfa96a07afea5a816320fe00ec6360403ad8c81632ba0b040 0x41ea76e4069bc012507f901ff21e476073c081df9077841b3206ed9be56cc18ea6e7067b018f607a98012112473f5be5b8069f41b2706db41bab5b211b981eb9064c401201235bd1e2067296dc1a7c09cf81b6c5b106ea9b943064c01eb8001c3e0ff0658c906df4197b06ab5ac81a7b073801c2728b301c7a0629c1fe16b11e5063c5a9819f30a1a4784e1c3467081eb7063064bd9dc1e21001c3d121063b9aec185bfdafc6cc19e006189af000fd063b41c6a6f5063bc19f106e9dcadba802e504c1941ba0b041b7d004310305f6f557706f801bba079f9ae80070841e3817f2e192e86c1067812b4b06e30281acc1d2d003d83dc193b06ffc0310c8c100ec4340403fb1141071bc187c07ce81fb66a60db6438041fbb06aac6e43906d41dea076c818b9069e5cb4037219813818f800c93230403b24d011403618c811403718d810dc3208040070ac3ac2f41a7272606780283606f981f7b062f1aa418be673064c01c3941b90f6ad18d07ddc6853fdbb400ea0bc069c5c9559c5c419b3632910b041d25fec910905a92193246c1021b2a4e811d58c00709039419b90a0bc1bbf07dd018b56a2062dd9b0192906ffc1a2507316b2486a6195885e83a4192a4ed06c10763108041b65863cb1b047073cd0cac42c1003801ba0062d01e646a0073ec19a25397f886cb53a041b61064fc007d173)) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x10e40786e4cac42c11f1075b5cf419a8004ec1a23075d819b906ef41873174072d1bd5881bd81a63864cb1b041d6b01cf01f41dbc1bf004dc4e04e81df707f9c1ab8078bc19f01c507fe8283806da018f20758c18ae063a01c7277a7727ba077c4196c078f9cad00629865b511cec1dab00ca322043e18c9aa828219328ec10a1a86e18d401341350c7a81b6576f5b207fd428210a0dc2c0283507f901ab51003b2cd411f607fd83a83c598c01330a0cc1c6d065941b6376d07f881ab30eb074f81b79061ac19690b15ac07bac1a236236f4004bc4c81f7e101ef807bd83fb69a0173b077a83fb29e0106c99a06380013112f1f107fc57b105a038706af57981cf006eb41aab6e2101a6b065cdb8419ab1f50c1e315ac07bc86ea4b041bb843e067d97d46d0013006484187107af5bb02871450004b84b01f3c078c95f41cbb06cc9ceb1faa5a810770fec7580568d69c1b7063f0ae0bb0ee0bd066897ec193c065802f01ee2067e97e9bac012b57a077a01fb80c1d6406ef41dec5a47a95a55a6071d85074a01b6f0054100042981ee8067d80129077981fb6077f818ed578067bc6b430a09c1b37074c81c61077a81939feb943905e995fd68c19e806db0193c6e75f607af8012712507f9c1ff5077901fb400b9541041abc5751e6063d1bf02078996855d01c000718818f36e00748818f7064 0x418f906c078d9ec41af3075901c210786c28750cb864804372192016ea062dc88c6e803619501b8ea96a040371958167d073dd3a53481df7072c819f612616612585cb93a05973a2230dc852805cf419f60fd25aa1d7618a8175cb63a04bdc371d5201d7ec64a041bee0d7432805d81d32e4e81071c8371d0a01003c1ddc3e03ea14ae86c16a80d75328075fae168154cb93a043fb5d20137474d862a041c7467f00f07df48bc282f0668419ab0e90f10fa6720bc003f650ae82c10678c197f066a4fc8a945d835d48201005a41ae506f9c1d2a06d8c1cf80a1a41e040fa12d0fc06784197d0c286f0fd0fb087f9b81db04c9af05e4016b065e818ac065f9c981f20068e18e1ca4016716a06f9419bf066841979074a01b6106df5990ec9c95cb0706eb4197763807bfc3e58dc1a37728001f76079b03ac18a84ed5bf5e35f64ec12f06f80197c72f066f81c6464cb93a0437190a010058859458c573649007ea489428250669dbd41c48a4282b06bec407889bd97e81d2406f841abf066fd7079957801b026bb0e81e9771068ac1bed001ca1064d019a6066f9617b072edbf1ba41a360a2b250ae86c12419019c195bf079c016007fbc1aee06b801e37079f4301ddde001c7d068c828a8070e019306e5064b819a207fb41e819641825ba5bb072adc736004f4192d064bc1fec06af431e3735) (cond (Nat.blt j 32) 0x1076880087801b30002079f80082820004080642006edac41f270a1a81b3b001cf91ba0a1f028aa27c541af6067f819ac761101b2a06da01b367e407a859dc9c19c4283f071919d41da500fea95053a5db81ba306a8c182d07cf49e5991ee9ef01e6006bbfaa7d0ec16ee001cf61b74819a973e067ec28210a1e428a727907ab81e760a1981b370c1e7e079e0183526d67400eb945058d01d39079fc1b3c62963162d26377906a801f3a62a066e9eddee41e3d06bb18addf80073d019f9079d02862075881eac0669dcf028770a2949dc1f7706cec7079b9eec1b2d061f41c67fba9549041d35065f01a7e07ce197290e8109ed9ed198c19b7060b589c0076941e3906ba2ea7d0ec10ca9328040073b86bc1b25070ac1d6e079b8283e07a9819a1736067cc28710a1fc9c4283a067ec6901aaf00c964104197606cf81a7807cc840debdec41e3b06b9080ea93280401ac070a019fa06c898f18ec1d2d0c18727fa108ec01ab075a81aab0709c19f7067bc19f906c841e6a0a0e81ea2069fc28f5072c44074b01e3800fb9450418706fe7f865dc43a05ea88e00a9cb43a058d819ad63706af5ea1bec01a6081e650a0d41bb606ed01e690a1060901e6d7ac06df01e3f064d801a506bd5ebc1e6c66223b63c06eac01a41a70738c998286607fa80372d8c107206507ecc2c81ea90610a28c1d32126 (cond (Nat.blt j 33) 0x41e81f720a0b7ae7e92c1065078bc00c28000c1ac00c1d000c50619400850629801c1b41f310a099f00407f0030a70030a7005069b80101a6f00306b800081bb70050c8ac18dbb94ea3b05c07806906d06aad70600a0c4183a06500206f401e275fe073066441dc1d01c01b6460189300407a0032c0081d4007606e081ace0788c572406f06927f0633d2e1706aa00081ab710bd43078001b029ba078856506101aa0141f74061d4e07c8400b00b10a2126002c829c2a04a000ad0af0a90a70a0163002b01fc5c400a50ad0a7171002a018ea001e6e57a92c1002801e57c0007f1ec001f819a9001f47b400a372c001d42a108000a7074965a32b04007006aa4007f1f3001f83fc007d06ad8007c06ae400700a0962a41b04006e07e962a31b0400781fc001dc7a4006206e88006072500185fd00065077474001d818d6a0006b074f40641da1001a54fc00686f00019cce400640ac00189fb800617f701f1a501d6b30162ad01173b01b0dc751804049fec035bcc07403b618c101712e01600dc8620404002590841001d397b7001d387a00097002a59541007681c3a006641df2005601cb20050a38c0156074f401c1ef700707bc00181eff00507cac0101f390030a0a800c1ffb0031ea7f80020609c008c5a10021e7259f800da8c0181eac0061e47ee0051e306cfc0107881c600031e1 0x400830a0cc00ce07b00306a0031c1fc009107d00459354f060066c028003ae19c1))))))

theorem ok : empty (outer blk 34 700 35 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 34 700 35 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1178 : CC8.value h 1178 = h 4 9 10 := CC8.value_turn h 4 9 10
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1674 : CC8.value h 1674 = h 6 8 10 := CC8.value_turn h 6 8 10
    have v1675 : CC8.value h 1675 = h 6 8 11 := CC8.value_turn h 6 8 11
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2237 : CC8.value h 2237 = h 8 11 13 := CC8.value_turn h 8 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1674, v1675]
      cases h 6 8 10 <;> cases h 6 8 11 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1674]
      cases h 6 8 10 <;> decide
    · revert c11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219, v1178]
      cases h 8 10 11 <;> cases h 4 9 10 <;> decide
    · revert c13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> decide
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
