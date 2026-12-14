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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,false),(3567,false)],[(3038,false)],[(2237,true)],[(1674,false),(1675,false)],[(1674,false)],[(1110,false)],[(2219,false),(1178,false)],[(2219,false)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x106300cba610400f100fb9620400ef00eb9620400ed00db9640400eb00cb9620401c032a590100500ca9600400d500ba9640400e34c02ea584101300eb86504044032e194100f00cb8610400e000da8650400be00da8630400bc00da8610400ba00ca8630400b800ca8610400b60ac00ba8650400b40aa00ba8630406403a6194101700c9865040542a402e6194101100da7650403c0369d8c100d00ca7630402c0329d84100d00c97650402c1f402e5d94100a00d8761040200321d84100607c00a87610401029c0261d94100000003c10a4009876304000000cf04036e1481001a002ea15c10019802ea15410019002ea14c1001e40261d5410019402e595010018c02e59481001d8035d9501001d0031d950101800ba84304006d009874504006b00987430405c02e5918101500b96440406002a19141001ac02595141001a4025950c10019c025950410019401d9504100400ba837040000011f0402ea0cc10160098735040000006f0402e58d8100400a863504000000ef0402a18cc100f00765360403401d94c8101000654370403801950d4100c0065433040000001f040261c9410000000bc1007652604010019509c10000003fc1006541704048024c84c1010009321104038018c84c100c005321304028014c8441008004321504018010c84c10040043211040000008f0400c840c1 0x4372e5a010021e6004d46f436e1d601008a436e596010089c32e596010058c32a596010031e90021ea004ac6cc36e1d201007fc32e59201006bc36e152010021f8004906b036e1ce01007e036e58e01007d832e58e010069836e14e01004c02a594e010068836e10e01004b02a590e010021fd003d45f436e1ca01007a436e58a010079c32e58a01005dc36e14a01002fc36dd4a01003fc2a594a01005c436e10a01003ec2a590a01005b436e0ca01002d436dcca01006dc2e58ca01003cc2a58ca01007a01d94ca01002ec58c36e1c6010058436e14601003ac2a594601004f436e106010039c2a590601006f01d94c601004dc36e08601003842a588601006d81d948601002a44c436e1c201005f432e58201004b436e1420100e00fedc10403003b7294100a00edca30406c03b6e80101900dcba30405c0372e84100000017c100edc930401003b6e5410000002fc100edb930400a100fba950400f500edb800400f300dcb860400f100dcb830400ef00dcb8104013600eba810401340eb00dba8504013200cba810404c03726181002ac032e610100d00dcb760402c0372dcc100900dcb710401c036e9c01002b4032e5c0100600dc8760403c2dc036e1d010023c0302d0036e1c8100a00cb87204020032e1c0100500da8740400c032a1c0100000027c10f200ba87304012700d9873040) (cond (Nat.blt j 3) 0x403afe6532190403ad96532190403abfe432190403a9fc432190403a7ec432190403a5eb432190403a3cb432190403a1f94321904037fe94321904037dc94321904037bb94321904037912a9843219040377964321904037536265432190401bbfedc9090401b9edcb9090401a4334fc987090401a2332ec987090401b3edc96090401b6edb94090402a932c98764090400ee32a9875409040330e96540904032ec9654090401a7edc93090401aaedb930904022aba943090400e198543090403249654309040238ba6420904017bedc910904017eedb9109040177edc41090401fcba941090402f89654109040171edc31090401f6ba931090400ee2ea98721090400ab98521090400b298421090402ec65421090402fdfe321090402fbfc321090402f9ec321090402f7eb321090402f5cb321090402f3ba321090402f1f9321090402efe9321090402edc9321090402ebb9321090402e90a298321090402e7c6321090402e596321090402e395321090402e165321090402bff4321090402bde4321090402bbc4321090402b9b4321090402b794321090402b564321090401650fed87804016e0feb87804016c1f40fdb87804016a0ecb8780401680dcb8780401650fda8780401630eda8780401610fca87804013f0eca87804013d0dca8780402320feb9680402300ecb96804022e 0x1012b7e5950e41012afa5950e41012a725950e4100c8bb72e4a4100c83b7258a41011bbf6a18a41011b3b6a18a41011a9183aea18a41011a10faea190a41008dd1ce61d50a41011e7e5950a41011dfa5950a4100bc3fb72464100bbbb72e464100bb3b7258641010ebb6a1864100bb7b6e5064100db7eea50641010abaea10641010a32ea10641010c109aea190641007fd0ee61d5064101187e5950641010ffa5950641010f72595064100adbb724c64100ae7b6e4c64100fe3aea0c64100fdb2ea0c64100ff8fd2ea18c641007b50a661d4c64100cc6ea50c641007cd09661d0c641010ae5950c64100a93b72486410088cfff261c864100a83b718864100fb8f92ea188641006f326148641006ecfde61d4864100ccee994864100ef2ea108641006fcfc661d0864100cb6e9908641006c26150864100fcf1950864100fc6595086410108bfb0c864101083facc864100ffbfa4c864100ff3b24c864100feb724c864100fe3ee4c864100fdbae4c864100fd36e4c864100fcb2e4c864100fc0afeea4c86410021e900fb469ceca61cc864100faff98c864100fa7ad8c864100f9f2d8c864100f94ba2e98c864100f8fe58c864100f87a58c864100eff258c864100ef4b8ae18c864100eefb14c864100ee7e54c864100edfa54c864100ed7254c864100ecc4ee614c864100ec44ea1d4c8641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1010956d61e50c2810108d6ce1e50428100ed5ca19028100fb5c610c281017a0c85902c101798c85502c1010b3fb72e641015e90abb72a1a41015e15bbfaea1a41013ed09bb729da4101093b72e56410108bfb72524101097fb6e524100ffbb72e524101087fb6d924100febb725924100fe3b7219241012cff2e19241012c7b2e192410158bf6a1924101583b6a19241014fbb2a19241014f14cbeea19241014e94c32ea1924100fb7b6e5524100f9bb7215241014ab2ea1524100c8d4ffa61d524100c854f7261d52410158ffb19524101584ef3b7195241014fff2d95241014f7b2d95241014efb6995241014e51bfee995241014dd1b7ae995241014d51af2e995241014cffa595241014c7b6595241014bff2595241014b7b2595241014ad3d93b2ea19524100e93fb724e4100e9ffb6e4e4100e83b72e4e4100dfbb7298e4100df3b7258e4100debb7218e41010d7fae18e41010cfb2e18e4101393f6a18e410138bb6a18e41013812dbaea18e41012f92d32ea18e4100db3b7294e4100dabb7214e4100aa5397a61d4e4100d9bb7250e4100da7b6e50e4100fa7eea50e4100f9faea50e4100f972ea50e410128baea10e41012832ea10e4100ce3b7190e41012991f2ea190e41011eaea150e41009cba6150e41009c326150e41009bd2ae61d50e41012c7f9950e41012bcf96e9950e41 0x101ae9ac2a1accac101abaa16ccac101ac69ee58a8101abe16e58a8101ab612e58a8101a9aa2d94a8101a92a2e4ca810129dae61d258ac1011ea15258ac1011e5ad61d650ac1011ddace1d64cac1011fdac61d24cac101add9524cac1012c5ab61e550a81012bdaae1e50ca81011b21650ca81011add6190a81011a5d6150a810119dd618ca81011bdd218ca81011b5d214ca8101185d610ca8101992a12e46c1016de992e46c1019fd952e46c1018faa0ee46c1016c698ee46c1018eaa0ae46c1016b698ae46c101aa28cae46c101a9a0cae46c101a918cae46c101a894cae46c101a810cae46c10119d98e1ca586c10109214a586c1010ae10a586c1019e10c60ca586c1010fd8ee1ca506c100ff214a506c1019c90ae0ca506c1019c18ca506c1019b94ca506c100fd58c61d64c6c1018dd9524c6c1010c58b61ca4c6c100fba14a4c6c1019918ca4c6c10119589e1e5506810118d8961e54c6810109dca190681018f0ca1906810108dca150681018e0ca15068100ffdca18c68100ff5ca14c68100eedd610c68100fe5ca10c681018b94c9906c1017e55098c6c1017dd952e42c1014ae98ee42c101898c86e42c101890c86582c100faa086502c101880c86502c100e9a1464c2c100f920864c2c100e8d6fe1d6442c100e82152442c100efd6ee1ca442c100df214a442c100eae0ca442c1) (cond (Nat.blt j 7) 0x101dde9f6e128101dd6976e128101dcdd76e128101f92a1b252c101fded97252c101fd6997252c101fce597252c101fc5972e528101ee9ec2a1ae52c101ebaa16e52c101fadc86996e52c101ebdeaaa2e5928101eb69ee5928101eae96e5928101ea616e59281015f5ee61d6592c1015936e7f0ec101dfaea3d0ec1018ef6e7b0ec1018d372bacec101bbee1bacec1018c372fa4ec1018bb713a4ec1015f9ea661f98ec1018ab72790ec1018a372390ec1018af6db90ec101dd2a1b70ec101bfdd76e0e8101af6e1b24ec101dbaa1b24ec101e8595324ec1015b1dde61f18ec101cfaea310ec1015a1dce61f10ec101d91ceaa1ae4ec101ce2a16e4ec101aae996e4ec101cd2a12e4ec101a9e992e4ec101dbd952e4ec101cbaa16d8ec101cd9cb2a1ad0ec101caaa16d0ec1019f6996d0ec101cadc9aa2e58e8101ca69ee58e8101c9e16e58e8101c9612e58e8101c8d52e58e8101bf2a2e54e8101beaa2d94e8101be2a2e50e8101bdaa2d90e81013bdcae1d658ec1013ddca61d258ec1013aa15258ec101cb595258ec101cad95254ec1019f9c861da50ec10138dbfe1d650ec1013c9bf61e550e81012fdd6190e81019e69f6e0a81019de976e0a81019d6936e0a81013ddbce61f18ac1013d5bc661f10ac101ae2ea30cac1013c5bb661f0cac101af9ad2a1ae4ac101bc5952e4ac1 (cond (Nat.blt j 8) 0x10018717a2dceb97a0407a0dcec87a0407f377edceb87a040063b36a3f9ac101dffb6fe5ac1001835eb8f96b040060cf2e3e5ac10018e4ea8f96b0400638b6a3e5ac10018e0062daea3e5ac10018b9dcfb96a040062dfabee5a810018bada8ec6b040062e36a3adac101d9b72fa5ac101d9372ba5ac101d8b723a5ac101ff72e3a5ac10018aeda8e96b040062b018a2ba8e96b04073adc7e96b040060b769fa5ac101fcee3b25a8100187f734dceb96a040061f763ae5a8100187bc8eb96a040061e41823a7eb96a040061f2a3725a8101ffe9f725a81001873c8db96a040061c41876a8db96a040061bdfe69f6e5a81001872061a2ea325ac100186b061c2a32e5a810018697f3a7cb96a0400619dfda1f2e5a8101beb72ba56c101be372f996c101bdb723996c101bd371f996c101bcb73ae968101bc373ae168101bbb73ad968101bb373a5968101f9f1f6e168101f969f6e168100d872b61968100cff1f6196810188c183f987c65b040060ac1826a8b965a040060a69ee596810179b6e7f92c100183f965fe4b040060f6597f12c101ff2ea3e52c1016fb6dbe52c1001837965f94b0406b5db9ec4b0406b3db6ec4b040060c7597b12c100182fb65ec4b040060b6597b12c101fdaa1bad2c101a9372fa52c101a8b71ba52c1001825d65e94b0400608e597a52c101fb2a1b712c1 0x14a513b2068c684032e9c015d94360ca84380432a14a010ca8518055e47e54a1906810085411041d15006f0b315e965219059c8c063fe43209069f194a810086310045e8f2a442c0ca83180407634e20f60cba728043f69ca01174eda7539054afa594c641009653504a07407531080587293b006801cd97e003f72d01061a018790fdc8780418237ff0feba78043f729a017600fdca780418e01284ae4300e642a105a81ac196256e5221aa67d0754108041b0181980e8419d50617223f9965e43b05ef8076500a875105f3d8a429d4ca015772752a55fa2ff2fd00a75240429d48601193cc797a590c241e964319048550c28105431080571cdfc00a7542804e0a742080429d08601425310a04e93a58c4241017869f214e810c8532804029cc9010a73208049006532304defa58c8241264154c829d50e0100a7544058c429d0ca010029d506010c6bc400193f76376753063f325410a04eefa59042410a7210804d84047c4200f00a85328042a150e015ed064ec05ae0fa7328048929ee50e815b82bd2bb0fa7428043e9d4a0117d121a75b94b0403a591414b70754328057d407baedcfbab0407b8dcecbaa0407bbedbfc9b0406bedbfec9a0407b2dcbec9b0407b0dcaeb9b040061c7b3ee628101eb373b2628100186d7aadceb98a040061dfb3ee5e8101e9b73ae9e8101e9373b25e81)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x10b87c021d5041009754107b69d52412a40654f800fda7205a4b50630a206200865300402194801582d152c182153d14cbcbf431d4ca0107607a210e3b6a106410f4328410a04027d0fd5ab00e963505abc1a0ec81d8c99bc41d90ca010b80b90bb0e1528631a041c4877f75ca84a04ddd5e4c218430a0400a5965e93b041e802594941965e32b05a9cea81ac31d48601778e96210905da5d72e52810086212072e7f8ec10ca821804db005654ab1ed37d7ed6b60a4007a839828d5907b19650ca816b401ebc1ec18e27bd07f1a60674a80e401eb8192d6707b4064d41e53bc02a595814b41660790638018f107a064d81913a05f9eac187e3daa5fec03ae14c100ec857059fc03194d81282a550e014b80d1d81e4706da7c653a042d82b806a31600ca853807b6a152411bcda8e95b057859f0fecb959019942a1ba7c632a04aed9c007a106d062d15c802150d411b91b715846d07001dfde941a94915e84e01ac1870062c8182e063315c06e06d9706d0b206f0085431051afb6a10e410ca85480432a10a012e86690086320055218ca81381d5086010754208056f10a18c681428310a041d807740608df0600629c18b806100543260401d50d010ae0075424041d4c8201181d48420173576123eda8e43b069f20ca810ca832805c43901dada8564721245785c187e062bd8063d0037219c1 0x12276f10c8652804fe03d83a5fbc284f903218860100db1c8dd95cfcea0de8d98414891591dec9c0dd867390639049c0060d1284dadc884801967065e04845847068e4b9c03ae114116e14186e6240e216f069edd8dcf41d8c82013773630c8632804881581ddc9b0dc94ca502c1734062fc4880060bcb885a83ed6994a0ce0dd1cfc5ac2bc2c800ff6fc068f432a106010b3008541204021904813c4ede84186e0043100056844accb42d42c82cc06eb6853606f76626660ca754804186326123f63157f0f60da851804642632a0e40af548631a058e42c049c2b02c80069a02e80218c8816f2061c0db4cf58b53f43c8ac51dc90da85380436a152016fe36f0d75328042c8313d15cdc021504c10b963300ae9d76a128112e3f77001390ee73312d0b62b0008ccaad8e51cc07fb153a039839d8a06d05d84062a018673643326bf4ee0b02e6075432202b3fa584241328610a040060e5fe039018e900fdca4053a15e83886c054fc2d7c1391b941f82b02a83067d0183223022e07156e4f00bc0e50720b107c581fc2802901e96f01ec407dfe9631904284017a53e5e6232dafe98a05be14a44c006b510314cb0f91b8407f26b40bd0be0649419360bf0638dfe06ad5dd3e450cba75804390329cca010ca752804ca0f81af407ee060bc182e7f40b94f50087641055c97a06986f803f72d81) (cond (Nat.blt j 12) 0x5f9c1c09b0031d91010676fd1a908ec41941f8190187873106101d981cd1c050c74218040062addb57f0c7ad0bc3e4177066f819ef1781f806b88290606badd91dc51c01ec4d04d5bd0ef050c864280590a4c6c1426310a041b806682f80e87b10018a65f706af481aa172066e419ea1731f33a93ab3c1d82943881b274e5061c126ff4d141cb4d5c789ef966bd333076410807ae5042410018a35f47650b43bc16f066d819e717023800c865204032995810c8653804032195016745f65784283a232c06f00c864205d90186800ca64604b00ca54004329502010ca5428043f7152017e32a407272477ba75b93b041d08420117b0b374c862a04e971f6a16810fdc748040061cdcd4290eb04fd7a8dd818c183d56c32000c86440432190e01666a54b93b04c9e952e4ac17a70542108046a83210ca016f075c864a04dd4329d0a01329d2e4ec1c7da84a0431d0ca01001867729062a01e01865067a04cc193806306a88df803ae0d41792cd307c32100e96430403ad91c1098e56ed4f4fb4d9cbc4bcc1c81e0617e0a3132001863062916d0bf85f98b19901e44bc19760669c4c06c01934078062f8187e3d0b00150c801063c4a2ef0ad2f10864328043f71d6016836a14a011380086512044e451afe965109045dc29d4420106a47f33feb931090406375e107507f016a86997b002e50d41 0x43b40063c4f1bd069f81a760e11dbe93f0532817608eb0e906a8182722d43e19efc1e4bf00063c04383806f066f94fb0688c1a341bd542812069d48f48009643507fa59064106099ee8be49b41d899c30af22a0a3018f818ed2c2f46e436f64f866406db9d981a7c1bc066e01a20068c46e9207d06e06f069c88e8506bf98d86d9fbc18252a67b9062dc7c49b0fc89983b02b81e82881e08a41dd532d8e8121dcc92f3018f018eb242ec1b6c764069e86e819b60c86308046d819fd068b86dcf07a06b06c23700feb950419ae065901935064b01924009630107fa5886417b3062c5ffdfa482a02661eb3ec2600e60a807407c07222307154cb93a06152e4ec176c0dc542804bac00638c192a1af067d81a271b0208c0f9998002190d81661feb9319058e3fae4c2410c864180402610c412370648418f9641930b04407e5221ae128018b48a5bcdaed6ecda5d00eb94507fae50e415b353b579064989feb4309042a4fa80062e1de98a469019eb067f069489418b6068e419bf0e70e25a95a50e90be07227326d26b0feba580469560a16173f05418fa063c9ee4d25bb9ad99e0d90ca060a73e83ba37c7e17704a0478eb9431907ae50c241526431a04598186c216430a051801f804f1006432004e7e5326410a050945840062bddc418f06786b00e03e817b0678819f317c2641fc0e319f064)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x7b2e50e41ecb643904a8fb2590e412fb2e10e410688c19ef1620086422041be527be964219065938cac10f326800742120418fa3e5007521606593f8ec10da752804fa7f965a04052c00843040589d6fc8a7b641a04369c420132d6f111cc42150c20127bb85c94b049e019f11230c014dd819f0122518430a04006ed49ac0210400112e3259681372068803f80214404101dd03ec8a03f09c406636390fecba804026f00fec94059f019bfa590a415ffa590241e96fc4b07a5bf92c1065a06093e03bdb88ef00677365065f96bc9841bb7060f818323ffa5086414a24ec2221bf36670032e9c81c96e43b058e119879c19a8019ccd84197a5ab23d321069c83fb29e01358c8219042014f508643180439ffa504241fe9431904182b060a721790ec1146d94fc19a10dc8528049b85c43b040372e1015fa0179c18f0066b7a5bd0ec10018fe1ea068c41a21069883fb21e011ea26a06654189b34ac9998196d064e0cd17d88bc443fa590e4123756f57d0bc475060b08807c518616e50e81186c07ad7a00063e879819fd068b41a3e1e766333122c00cb8560454640c8b45f818334385e6224a7cb54a047a00063dcea8ec878c19fa3b0464233220060b69f2e16811af1e65e30018f53a83b063e32c065947841a28068b83f725e0166f7e20ff4e70065313047be9f2596811e25bf1770e5 0x43840623063069c594e9001a3c061e8487ae7d0ec11210095321040258c84157f5a3069b431d8ca0137a183123feb94190448d9ed69449019ac4f126e4dd011b06226489907209b4006ffd3ad2f5cc4ec419e873341ce4ccc187300eb935043e43e95e95f818680dc75280402d0c8c15a00fe4680cb942804884d23f652931b050864c2c126601c90c80de8401c8c3ab73fa62813780dc86580400b206c8827387364b207b730066cdc9819ea3a66f8066f439c5002c4806ae419bc066c82067ac19e93e50da9c9a03841f42cc1f90ec9a95ec5b82bc980006c81bd9df8395bdcafe9b0773faea81067dc1b246f0061e432994a010ca6538055e89a09ec7c88ec197b5722e576075ca94a0402e20aa37e0745419ab06ca81c92070c018bf062dde52057434df03fb25a0107259b94b7e327b2e152415fc5fa0854108041a2bb8c943a072e390ec1ec941090419732332b2652941b069ed94a8101bbc19fb067b0021948811b723c26f22f065bc00643b5067a89c41878001981c24495a0ad85067ac19b43b22be00ec94707b2590641ec964090418a05f92ab077067d48d08a8196a63f06e0688c06e63e60c187f478001e4db418c4065e81844d8336b283fb262012b86ac066b8ac5d98007736b061dcbfe9b041977784cc9b09ad4f002590dc10618158d5941af506b95e0dcba780403b2e5c1) (cond (Nat.blt j 16) 0x16370fed758055a35fae128179f001c953298e81001ab2064f4c91790021d884153d068d8183b5e5060f57fc18e53b93b364907621080478d8f98b18b9d3298a8175ca62a04192153c00dc74204ba1d7298e812ef0fed748048d01a35fae1681014d419fc067c03298ca0118ae486b82b6d8eb65a040194c0c15340d85308040069d41c6206dbc4c41ec4c01fcfa028d23e0068c41d143be069e5506d586067ddaf019eb1fd5fe0cb6328041c3fae50241eb6f93b04efcf9d7073068889d4d994dc5941a10cc59c372152012b1001a70063a81b6a12c07612b07a3e307e068b01bcf3bb070f4d401a130729d4069d01af33e13001d4c9815e65f875cb92a07fae50a41063c43fb1d6014b13a357d37d064f0371d42010dc7548057e5adc182352b746d436a10a010629210ae46c10dc7428071fae1281001a65070c81b3f12106b12006f3b8073feb95490432e54e0106ec01a819ff062008763104eb432e54a016432e4ca01062a403a54d413f40cb9318041c75feb9219041a616e23a62a751a4a64a20cb9438041ac1b3e5948641063d4dc8db1c75cb93a048f4a8c832e12d1c187d17c5e55e774cb92a058ca442c14f50fec74804a2a9c7eb85a0614ae46c1005cc5f44a4fc40641923f943209050ca442c11790cb64380432990e01feb910904defadbe52c15e0652b91b04a8323ad9681 (cond (Nat.blt j 17) 0x402ea54c10a95328041b3b06dfc1883cc2cdde4cc41ca367b072f41bfb0863208041ec02994c416ab060d4218c4201230342150ca0108543180419bf6b60e05bc0fed8ea65a04025948c120377ea5b943a042ec1a7c0e03360750e1001cb4066ec2f41b76641ba606dc01dc03fb2941ea6f94b07a9bd0ec1f943109041a6f0ac3310e40be01fd42f801b5066dc8b920bd0a5001c2d073a168c3cd5fddb41be4769196a4500ba63304196567c26b66e006532104c89bf4bfc8912c55fc187f061f58fc3614ca0143442e420068dcd98ed83bc1a7507006a01da418792710054324041ce357e39d90b06f981b62067701cf806594196306985a899f10c90c0ff8ed04065e4192222166c06057c2fc854b63b0423e74a31ff2b200ff0ec81d018088860620eb2753f4063010bc1919fc1be34ab47f4ad2ef2f90dc540804f90196f548210a042675001cb142c0703ad75cb63a054270063df5fa596811f971d36a0a8100cd85fd2914a1480bc8c996e819a33a9001b3f00dcba405f89d913e08ad5d81cb74fc56e061801874066a5cd9ce01b36071f1ed0cd0ff8ff109038803299501150101a34965210906590842416392b12f12001ee0ca6428055a5cd47e7e59086413e43be08192f6666362f70ae2a7141ae23a1070e87d800639cef4199d3298e810d7432804637e75ca64a042a80371d481 0x4186f2c1d35241a2a068a15c5584606bf939c03b619c1315b1dc9dd10ca9f594a81097692e55a56667001ca006bf7ae7f12c166350d010f93b81b252fb6be5ac10618c36994a0100186b075bc1a68483895069e8eb160d86528041d2a2c1c700619803f2e54100c9655057e101a306e995067c470c1824d86ec4b055c41af206bf840019b7071d81af37667684263faa7dc43a04306bf0a5f3635edfcbaa043e01aef4b80138d2850cc9001d66068fc90b9317c85f4f00c965304182924e88c068981b620748725904241060f0953c071914e1a998c90c002e190410a8210805cf9d820ad906813fd0da8328059991e03fb69e0101ec81abd06de259710ec1001d3c0af379962c41b07259486410db6528054c419ecfec4109057905bc0066902f1acd8ac19b201c908e4371d460136932b001cf0060a003b25881130100060b81cee070e0e3f63b25a810c182512e00fec95040060acb311fcd23c6a17ab070881bad07047546f3a71300bf0819bc13256b0ff7b36fb0e000182a4747aa07084c23b46e3a612f28b47e0085424041ce90709de941b67008532004e801b3e36c073c1af8706685bd9c89b8803298d0100a65350402e505411f400b653504328c82010695f70760a32c19ea0e90eb0ee001af9060881c2e6780d85428040361950147446a7a006fdc32150a0123046337b1240b3))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x41c2c077d0f31ce958819245fe331073a018ec341b75069841c32632063981ae306c9c0258c0c16f7965c32b056996a02a148601072947fae170cac10a4063d81bb258fd48841bf2628421630b04fd40734063f97e0cac18f436a3f3098b01abd06c85ff9bc1901c8d80cfcd298fd402150cc11696720188cdaf2590c2416703ab001cbd063840372e54106cac1b3506cdc1b39c96f43b048e99941f41b7d57d4a5071ec7d01ed98cd07a001b2906fc01bad67a42c06cac182a07957a57c660476071e99f81ba86b035cb01b3d06edc7b0b312901e801460dc9328055e0183e47406ed57f19f01b3b06e991f5ab8006e9c1b267eb06c89fbc1aa400c98350403258d41965c93b0403254d4106fa41ba6673573a7dc95a04182206a841c51b99d81ba06a8142e50ca0106cd01bae1e3fc96409076bb2628147906f007981b2f5f247301bddc9c19f3639001cac381b3d7835d482013e606bb81af625b84e8036a086016ec5f475db94a06e53b0ec14f606cb7b6bf26c179d76a5281063a00072943618ca01630067a9bb8efc1ae7c96210905ae43618860100187b072856cdbcc03250d4100cb9370418fb0a1061d51074856dc183bb85ec4b04bc1506c9419e406c8c9b9ba3617b12c14eb3b259482410610d8520804ed9acc1abe001874074d15069c5b3b57c3a194a01296ac1a34068e81c79 0x53e02803b80241b62070ccc00652110490aa070d81c2506fb97b1dc319484241521630b041ba1072ad398dd5bbbb658c24179f4f310197b0d79c1ee9f6596810e8012b52e81b604af00014840c11325944241070b9485902c106bd0fb41b38070a44952999941980774074881e25071801c64065f92972e50c24106463736a001d20078b81e2c071a8543b0d2801c647f8078d81a81a02881b63736067069e41924101941911073bc6241da21c1f8fd41dc272e6c8e57880078ad0e91fc1e2d0718dfdc1a50073fc19c2841b627350d75218041941a77078d3258c42410648418818401d48481073ac369c8601101d7d081e4fc01c9cf41dc1b380d380197766106ef4006ff1cd19233001e254340789c1c3d4797f106306106cd8606ce0a06075dac1cf907b06cf1cbc1c6307706e3ee07e07006eedced98c0433478078981c3c07891f709201ba97f006206076a00c9431041cf7063edc06e901a70079071847f32e150e414bb1124f2e14824173106cc81b3407106a00fc9350405b3062bc1cce26800ec435041a2800de43cd6c4196d001dfe070d01dfc5d47e8689081bbe0f20c196c316c00219ec1dfd070cc1dfb593761569064ad894ce01a687e76508189cb85b932a056982062b8193e4b30159c406fed8c4ffcbfc9630907b258c2414b5742ac0564227fc9643905b4b30a9001df6) (cond (Nat.blt j 21) 0x40065bdf9c1d81e730691e63d4e9ae40325914100c9433041933175075cc43d02a8144e0a80307090ef9aac3cf2e50c6410a14f6200079bc1c8194788e3658b0c6c17e2294d5ad0aa019305ea0e2066b14e84c1a981d303b9533153bd3d14a81d01b7f061c9bb000633ce894d1acd37e12a7064bc0150c881070c18b819aa53852a6a406fccedc36190a01c964319053c01c3fb0c4241d85ec3b0761bb0ec1434061aced148c2829f614a8101b1cde81a690678c1c29627073a0e00c962307f2588641ec9621907b65886410698d4b422c00758890678829c1bef066f98881c6c066d1608dd44393a11d5ce01b428d891b06aec1c6827b122472065d019a80b442d1211eb066068c91dc00758401d0c9017ac73406a981ab96ec7bc0001950841069a81a6e061a81a70c96421904f942bc3f69f719681a7d964a053893bdcbc1ab47c5ad3912e41a2f0019b65fa0719019ac39df8db420d7f13813b418664e14ee72e06acde16a4e34b8068b805f7066a41a6b140073e0c77c36b066d01bfa066a81d38081c3e070bc1c26060a9fd1191cb9df81a24067b1ba81ab146b6e407d46842327125c0f71e1068a11b40066cd7dc1bf9078b81e307733a206e6736790a84328042a150a010618467296f96fb0743208053c01c60532610b05fc7b2584241fc961090428d3ec3c40fc9631907b258c641 0x41ca20739c1b285671ae01406dc5eb81cb0074bc1966119b9b8019a6168066901a7616106e945bc19a206da55e95e019700d9f81a6606cfc18f8061d01870738170175568073c97953c41b045b5ddc3fc5b00072b81d2d66c06681b91de818ac062a85ad599789516c0019a5441b6a07299fa41cad0ac076ac2075e8fd88d10c8bc0ae01867061bdb9c1b30170068fc1a63601b6c66d0f06e106d98b91eb53c1de41a694e516616a47201006db559c1cac7aa0ab076a87101930183bd9e81b79064a81a62070dc1b3b009540304025904c1061a8186c072b8cc159018fa062c95881ca17e2066801d680fa16800d06da82a01ca46eb6e95394bf072b41c7e63f0618c1b2c4e1432610b041d41d83e15c059806bb0a62c1b6856209206d981b607a7140072981cec07ad81b6f06db41aa27b07ae72e06aa15c15bbfb108641fec6219041bff0709c4996e14f1b162001aec0768419270e6070b81ca3144f0acbf25906410f256a160075815814bc2071dd8e01b254fe00cbb2e15064153a53601acc1c7f061dd3881ca332ccb85409054e018ee062994d81c757b6065d01972074f03b95984f0007c079e5fb41bc7b01a7d6ceb9517d560064edafcacdf0086420046071f01cfb066d9ac1ac8f8cfed96439053f41f430b0a7d962a054c81868061e81a6472400f888801869528431a041a62728)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1210b48d44075dc1c7a2e762d5f73621a4ec8f96b048df5fb21281029d6e12c162d075d4193da7cb84a048cc3729d6013e22332e65ef00662a2ff53d5e0620064e97b89c5d32d8e8123022d231001b2f2677e20074321041ba0007542605be1c99f901ba300463f003078800081e2b001dbe086984c81b39001dbd0be06307bbc1b7c072e10068f44881c6acb842190476f21440d4841cb306d842076ac994c85be19f81a41b7d2f506dddef81a7a7aa4f617b1774a3002f01dbb381a3b120071a03cb85219041cb106cfc1abe0750c1cf80af181dd69990765a4074ec1e056f006006df475775f0505e81b7b0b37bc538001b24301d02e82073dc2b850765a5601d568c1cb211f06df06576076e41a390fe071981cbf4246fb3255ef06dd05e4da01d795755790638d5a05d1b0019b206c8c3781b7b7b8101970155d41db82c1a380fd071942e5ba819b0172066b85ac5f41b735a413f5a22e5065e81cbe4235ee367685e15d159c1d7806cee9ee54e810020c1db6241a360fb0718dc06de5ed82dc1eb4079b01a6e6a606e94f06480187a06d9ce072f0cf95c819280638089c1caf07313d0019af082d81c7762f17a4202e2001ca5681db41c1a340f9071841b73075a837210e0100cb847041b6776c07b899c9db819aa069e84e4021d4c41063ecadc010c40c16e8523069a32594c641 0x1072a17981a0bbd1c59dd98c1c3c642b91b0418e82d7dc3f69d601181ce0b84c93b05ce1ce97987ed7f96b058dc3b5d0a0174db63a040076881ce56ae6680668a972d92810feda580403729481001a81d7e07385aa81dea3631ea065f8006dd01b01a41ab3061fc19818a92ac7fb061cd81f466d2433625a0623076d4217d06dbc1abb071f1eec18bd4654b52b20642b300acd8e01941a7a6418a8061c81b706a84fc072fc1cbd2722a55ee289cdee865f81cd270001a8187d06ac561d8dc7c99ac1df65c1901a796018a7061c41b6f5ea00da75204369d42010658ce076c4d6a70eca75805e3ff2a132362c197a9899ed89bcabfae4c82415f3d7eb94a04726a001b6c2a407bd0186b965f93b049941c6743c0089dc061a41b6762f62762b5e562126a2aad7ea84a04999d32e4e8174ca93a07ee4c8241ecafb9b04006d916069aca06a8c187927c7eb0618c5b41b3f06aac1c6c31ead0e50d4a88984a8d0001b63067c986c1ca9541a6a241aa2061e09edfa81862076881cb507294bc85b01b3e638071acb7aa43836d4346222a100da842048fcc1ae00d864004035d9181260d7ec96a04afec9109047001b3d5419ec481de10da7428041ca2381a630543208041a7a061c09cdf88183a072d01cb20dc96580458c1b3507189683e58c82412a87a042a06fcc1bf547a277062889e210b246c1) (cond (Nat.blt j 25) 0x5c0a42108041d2a3b60dcb658052b81bed5429d4820100a7522041ee06f06e200532020402a14981332235071f55062803fb6920106767d0ed752805d76d8e81003075f00081f71001bbd0b20b52f506de01f65061c018640af063c847fe0608939018ec0086430046073901be807cac1d3d0dc964805ed075a96353cbe0e073f4ea483e14a24aa074f8929ae019b02a82c1c75061d8d001bba0ac063bc18b906edcbc81bb5072f01baf06ec5bcdbbc1e69074a19b5994d981d2607490ff18fe132a4e815037210a012f52b706bdc1abf4a907e06de41b7706f001d6c06edc2b02bc1ab60a9062d81f722ef060f81b72008752105e9555a46300aa481cbe06f88294842016ae34c24bc88073dce8c372e960147b4a30da75480429d502016bd6af06d8c3b695201b85c92b04186b074cc19a527d071aae0b246c100183506ee99f41af527d063dc0078800372dd016a706bcc1eab0dca658049b806e12f74e12e7471639001ba9062a01ba62e106e901b7e06e81af9dc9aa98f01cf50fdc65804b9772bee6c175ca93a040068d018a406e886b818b6077c81cfe6ba7e6073c41cef06de8add8b01843b21960186ca93a04006e88ae81829062841ae1081b63473072901caa7e3062cc006e841e41cc1aa80670a54328041abf062ac18b52b80609c187f341e676af6a907a941b7906dcdf8418af (cond (Nat.blt j 26) 0x1a8dc65a041d69075d49ec007207fdc7061e41fba07e8d707f901d90c6015f407fd0ed15061b81a3606dd1e49bf05074c41d39660a7cb65a0403729c012a072227f062801d335f1568a8cb65a041d766fb2ed001b57c01ff20754318041f7d441fbe35c841fb407fbc18695f84f00c42108041805f41928064e00310c90100a43240418ae06fd0196e070bc182c0f6a4cb63a04cb40372900132e0626fa1d48d4fc036a1501374070f03694ca0153f2eba5cb63a075fae96810dca548053b40772061801c3d064c007c23224e4474063d4006ca9dc01fa70749d9b02061d018a6075f80060ed5e01c26141be95e01a6075f47ac7880075fc3b8183a07db83f818a05e6060f01fa75ba061811146a01d214e03e70a52830764218056fc1fae5be535075edbbd5d8306f9c6907807a400738ccd5bb90ebfa58c241076e47a40075ed9343e818385e2061f018365e54bd301c7106cf01a06094f819b6575176076c11bc02c1b7d19b8c035d51010d7542804b8435d08201066c98bc7019cc9d0ef10c40075d460f45bc5b0060d81832060c1af8af8307b6e64ef52c32d75da83a055b96d0192b116d96e000075436041b754b34e1627628066b58a98c6e42c1002fc3881d2c3b84b162506ebc1bb3075b4fc00075bc2f8384d5b6060d03b8182c061c01c25060a81baa063e81cf106fd41bf3 0x13715fcb8c642a041e74001c6b06fdc1d26a7b932a0419fc009530305b948614c281420079c2e3250a81005ac1ceb07ffd7070d0ecc6072b41cb1072cdae01dff63254a853a056b91e002a15101076cc7c41bb80a27ae066f1d32d4e811f26b91f300a7546048766071ed6d018ea067881e30002c858d23f5076062bda85afd8bc18b5141db45ab06d3ac070cc36950a0163663553c00cba52042e41ead073a01bb307d11d95cecefd2fd532e0e810a1066c98d4afc19a8004fd8ac18b10dd841b797e143807b081ded1eb0638c1a2b5b3002b41ff7062a818f44e35b2073078917a58e401600aa77107cbc18b3062a43d002e9d5c17be53606dd01c3006fd8029508811e70eda428052fc1f757b22ba00da744041a6ded8f96b05bf81af4538076941f403b615010e60743108043b550a0107885536d8e81628cb631090400a1075ec1aec1321353e4065061f81fb20a0982824066624581ff307fa50079f199c1d7f42b3ec42006580af41b7e071f5cc9bf19c15ed19c49c75251b3061065c14c83766734070c03b69d2011dea4013013307de81ebf076855e00369d0812a63650fcd7ec85a041c2a854c93b04012f12c2b772c46106de1bd81fe3071dc18e4064e8cb41d37074cc1d3f061c17f41dbab85c93b040214c9016a62fb0085212041e2fb8c632a07b1be4ec1dc6f93b0763b19681)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x5cdc006db46d86cc1ef17e70789018036194e0150a36006cf81df7738329078a41b387f207df803b2e541077f001b3072ec6c03fc1efc4a96fe064c8194cedec13941f2807df3fb25524133e072ac032e54c1072a06e09141d2961600e9430041aa5068dc1a356a807a969ed8ca81476b65c93b0418e5331001cb51ad1aa0f907dd81ef64a3074a41e65181d2b6f81c83357aa4bf241efe061d8b061e1caa9ed94e81474077a81d20073d1a9003e5914131a88bd90a41ded176b64c91b04d6ac0a3079b4de01f40072c46a43d46981ef247f6c1ca207dc81d2507986e325928107499bce9ed90e8100cb64304cb9e8d2e01f3b00cb845041ef60da6438048061b4032e5041061c1c80bbc36994e01077801cf6073a99eb2dbe52c1ec6f94b059dcbd0ff81de216ba64c91b0594b246c16a007707984db01c400e913fb250641069c41a23674079c518c18e92e8001db9069c10fffb250241005d85e41941bac063b0f07ee01fb67f606e895c0c841c6a070c0656654dd803699501771077b01dddbc1de246e10307c901de63bedaec96a0418e6068f08e89181c7014017317607ed5fccbf818e906ea41c6707ecd5b558cdcddbc1dea07576d07780032e154146b06df802150881078f41c2b074c8192b07fac18bf073d019a30a0a9e941b6b1418b5120b54c93b041b41a38a7b542a041b776e9 0x1b8c953a041aa406a981ef473ab65c43b0440608cb853981b1394032e4cc16f5ec9f43b041e32007ec1e69378060b29f6d9681064b4193106c7710a006bb6e324ca8107bf001f536c06cd41e66060bc01f4063a81b6807cdc1822060b81e3907995de8dac1e6b06cf81834079841b36001bad3640623302d2f41d3e071cd285bb56b5e8c1dbe0ca943804013f16006eac286b07da41831079a10b81f2307998ee41cf9077f81cf1073cd0881f377e37e57a37a9176072cdddc5e43b1d4a01176179078d5ff80361948136078cb0037195814b8072d81d396e8637d7ea65a0508dd3618a815bf073815c9532a4e81081c6b2d6941db60036190e0175d864a041d6976d001cf21e81e906e844d87a9fc41e2e726061a4ce12c51d51f1e8d1e5ded284dc82861735065a419f30096323041ec19f45b9323071e0423a072d0025908c1cb94219041824078edf81dd0fb436b7076d5698006fb55e440608c1e3a7730ca9328061b2a5281076c81c7710197d032e4c424122e076310804197a004a81ce812c6fc060fdcac193f0a26b80da5218041defa5b632a04be0032d8d41064d01926076f41df90738019b0067b019e82f9cb621090430a0b49e402d9094156f22c06f880060e42831062b5ce88adaa4ee4012507e89bd4183806cf1e81286597d0ec106fb50b1ac01dee0679dcebf2e50e41) (cond (Nat.blt j 30) 0x5bb4007be5bb800a0d002ea4d4100283200ba93304007be802e60c41001d7200ba7370400a0b802a58d8100286000b863504007bcd2c8007bc89c4006fe802194c81006b4035d4901006ac035d4881006a5de401a81a0001ef7009832104007585e9000758001d0c9810068801d48081008c41d3c07df54a81fa907ff41f79079d81e7806dc5d4bf061b41bb706acc369cca010a82f607b008bc1d3a07ded4a01fa707fec28a307dc81861060f403b2e441061a83a9cca01079c81ed9078fcb640904369c820106cdc01790a2901e77079d41b6c061a81ea14672434b87e8060e1ee92f01e6f7b007dc1fe81ca4fb94109041cad4eb763008ac5dc1e730a2881e7506da81868079fd194707ce8ecc18240a29027234f24e806ed1eb81e6d060d91d91dd1e52c05001e7406da4186706ab5c941e720a2841e7e464181f390a28c2475478466101aff4790018347b6079ac32a506017ab0708c192d068dc1e3e0089c1eb53af061901e7b0608018284b44ad474008981eb41723ae0609c287d0a1fc18f940307ddc1e7a079c01e6e7ff06d951801f3500fecb5052c91c12c11851c91c51ccfb92a91d1bf41afa008848905c018f73ac0a1f41861063b41b63079b93e81fed06dad4d4d07998ebcdd41cc2a42affb250e41ec9fe4b041aa506a841b27068c419bd075b01eeffec430906e3258e81 (cond (Nat.blt j 31) 0x10649c18f3081afd061c03b05d81d7707a981b7b061956841be71a307fc400b307ee82836780250c8c165b943a056bc5c05c83a81b6a078d43c400a0cdb0a0d4286b0a2cc1de90778dae45c9f84186c079a02064fc6f4407edc5c0186106da45bc35ae0798000653ac0bc16306e801be81602b4001de1064f46ec0214c88107ed16aee3190e8116c56406684183d2b136806e9d94f246c100b0638540a0b550a0bc28650a2b4293b0a4f42b02a29ee50a810618018630c19ae081de26b216b061941e61078dc4c44f4196c4600ea00282b4c28ab2418bf4bfb250a41066b16a41aec1737b00e5fec931907fb24c241571572065002e450a4dc2c828a70a0cc2827062ec032e50c138d0ac00eb943042a475a912b1611630ba0bb06cfc1b3b06f841aeb069dc1fa90bc07898b0be06d841b6307ec5fdc2fc20e206384dfc4a969038168c3841881ef20028243028300a4b01bfc0e40e212337e00ae918802b95a400ad50b002b4060f002b646100ad418e600ad018e700acd78402b20b300ab978c02ad5a600abc3b25960100ab49f000718d58c0071883dc01f61f2007d54e001f45aa007cdbfc0070f4fd00076b41cc01f0364007bdf8001ee3b5007b431d48201007ac78800769835cc8201001da47e80079ddcc0277476001ef600c875304007bd1ec400a0ec02a59481001c2b0a3001efa 0x12b40a40ad0f00a907fb819306c3b694a017b2f96310906976d9281063ac01af062a400a1bc1dc28710a29c28ef0e00ba07fcdda41bbf078e018ed063a4acc1bc1f41f74069841c81861075cc18a617d1ae0db64380418a707a8c00a5f41ac19210741730a1b41d428ed06700b9545043f829b51d98c1fbb0c37254e011243291c1fef0ea07cb81879001ff606ea01e3d1a600f96550419eb0638c36d94e010019418fb06e0a19c1bc28e70610f90a5dc1f60064a41a45b5b2029b007fcc02190c8163d541fb506a08187407ca41f2f07fa83fc00ba07ec01ff10a5d418c18f906c16b0a1941b428e506dec68419e762517106a941bb70a107b98ca82a0c42010c1fe806ff9dfcb9ae13246c1003ec8532910b041eba01a07ce419220625028620a1e01bde063d019c3c8296e078fc90a1070079075060c81870063f01ab206ad8aa43d41e75141df6077c089c7a81ea7074981fba0054200049fc1ee806fdc19bb061b4b872e1082412a10084320041bb907f8450c400296a079c41c41d41f5a063c018c2e41afe07f80183637c074897f09f01fb6066e01ba207b941bf450186a2be27fb83c91b041bb7528310a06590c424101ff81e37481f31063e9a316063b1f0a0e0180283a0a1c028b80ea0a598186f1849c1afa7be08ec8706df01e6d4018710f31770028377c186e063ade0a0e4286f))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x107e9418e706bc8bed38c196601207ec01d230ad064f41db507ba82a41a3d1610f40a6f5007b9179442fa0659423c3b01f7207e913881af1001ee1201ba406ee81ee5093841bfe34187c7ac06ea018bf264001aef241eba067f400aa3c1fad064e829ba13e0f10a6068e81d20341ee15e207b8c18b20a8c81c7407e9403b6194127b076c41ee61028734bf00dca72048f81c2c06e901878241bf80839c18b85e407f4a867b067f80071bc1f7e0a0d41d802c1fa9076b83d41bac0a39c2984e829b607af5cd4193a061c819365be06ed01ebb07b8c288193e0659036a10e010ba06df418bb07df01eb20e4dcbf94b046a8cb43a052e0036a0d0106fd0368c8201641b90b05ef400a89c407e881da707f064bc29af07ad96dcb881e29071a41f7a07b13307eb019314e2539068b41b79060e0183a01ef91064e8acc29a00c754280400786020a1c0300287d0a50a10a00b00ad07e8818b1062d01f418fb066fc1d6907aa018b60029aa0a5804b81d96401e7b06188e07a064c003b2e5810a20a1ec28c28fb0a6ac0372e581071b01eb3075f81cea073b019fc5f5060181af073706c061b018280043203041941f6e07a9190b242c1062bc1982d46945f69ed90a81063c41f7c1a5a8db65a04182f062981ff0220001a690a1d41f428770a2b428f50730a68c1eaab64c93b0450ba074e818ab634 0x1061dc1a731b45f71b507c816a98855ac00a2b9ba000e817a63a6e70050a5b8297e0f60f80e4065f84943d43f40329d4c1064ec193900dca7407e5948241064fd8d9ca400e0065e829f01740bc069c090a3b81ff1066d97b01fed07fa428aa065c96cc03fb29c1065dd8d85d01ee01c207bd84063e83c01dad064dc193d001feb069b82a2d07b06cd9df57dda061b81fb507bad7d43f419fe53d063e81fb9066894e17e036150e0106edc1a6b061e01876002f019760b8144069b019b207fa4196e63307af41fed0a7b028ea5af1710a2915c829ee0735e307fbc282707bcc18f7076a81962063e01fb7066805bd8897917a9bd8186c5f00093203041e6553f5f50092101057a9d8c1bac0019b10ec0608c18f20ea064a400b416c0ff0b8741fbb07bd41de0074b81aba304801da00699887f82fa0818f10ea1350ef065d8c844146062c818b12af063a01c30001d7f074b41ab90b70659caa41dbf07bd019713240649c18a4065bc3a15adde1d72d928107f8d90ee46c100b64350590ee42c1062b4aa9fd03c83a41c3b7b506aedfd9282a32cca8106da81a780798800ad143e41a3f077a41efa0b1581fb4065841db907bb859429e107b981ee806efc1b295e91131c2063a8bf8196935eb9dc93981ba907ab0186c0618527ee004b418a400a7534041c770ed062fc18bd06ffd0003b43941f73) (cond (Nat.blt j 35) 0x458c7a87ac1fc1f3301c12f104e999860a0a019f10a69429b50798c1afd06bcc1d7107adc7cfb2e4c641078f04901bbe526310a044885f44c43cc6947a41aa54e742306289dc400c2825067b99127063804f829a200da6560429b112b07e816b81fe04734ea06be41d6d07fe848429791f1017401962064f049061e41ec1059c4fc1ebf4e906c98313507fac1fb106ef81f697634eb06e8a1b28ca8107eb01ab7015085941ebd4e7078f01eb213f107881aa03819601221281e863f00d064fc48419395031e11e9069fc3cc19ad3d0122062eccbccc802a50d414e51b607eec4c400f42ca4848018b900964310457b8081bb407ecc6d84bc0401daf3f90a7fc1f260ef06684c0c6f0192a1275ae0054202041f6700e1331c19af1b6729064cc3b4197f0a7f41db51b95b1061d8187507ad9d913801f74078d5d940341dac3f60a7f01f230ef185064c83b0197e2419fe0669940649c25b732807ad41eaa4bf06ec01e34061d54add901f73001db9065c419270a7f42885064dc3e41931308067f43e818b307bb02a327ead7eb95a056d96d02079d01bae07aa0ca4d952f45b01fb377300a12f0c19ab1b20ec00ecb9304192e0e8065e85067e829f85277241b45ac07dbc1eb11e14bb078c000839c19a10c8067dc1979127103d818af07ba03ed58829f762d13c4ba56907ac01c255b262b7e6 (cond (Nat.blt j 36) 0x1241afb102065d01969065f01af9069e4283a0a2f428ae16b1a0071cc1f3c3330619c18f143201d78307de4a84297033200fe965041e2906984187a0c19657f707cb01ba901b641b601b407aa01ba6327063b01f2b0e200c7544041c2f06391ec41938060ecad406c1dd9753281f39077a81ba406ed0332c063a9000543210429753706aa321061941cbd011201bb206bd030804dcf5aa95f803da441e20181bb006bc81f6f37a16e1b117006ce841691419e80a0ec5884fdf8028ea0a2d05a86d802148441071fc1cf1067d41e7707ec839cda81ab500b842504dec3f10dc28bc1200fe0ff0019ef067c419a50a7cdef45a002d444cbc1e3c07dc41dfc06eb17901fc288280192d064b8432b072b00391550286b06b8183200d7534041f2d07ffc5b8287f062b0182f0d72108051d44e029bd0718428340a7e41f6e323073ec18370fed5280419e80678019ec00eda54045800369d441081f77079981e41fc02835d50e0126d00217200206ad801852c1d21076ec282c13306df44a80284d40244c80201a3c0070a0f4018283e0050a1c801028a20030a7fc00859000600a6a44b829b90639c4c5c28282c067d454f21f007aec23337a712901f113c44c8713d67e24282b067d04b41eff7fd062b83078d01aaa76ecb941090401c2829067c9d12b0639024ef1ed07ae04c0513b079e83f02a2c 0x400c2241d2b0040a4b00102060f40101e81ab000407917e005072e00145fc010287700406f07f9000c1b81eb400206e0779c006607106d07254f069e86081b2a06c883ccac41fa5065e03b01aa8068a0ef4006506a07106c0aa50e069e46147122062bc1b7962e06884287c0c1a27068b41830061c46841b7706a9c5e41fac079dc19ff0ba0bd0bb4701ae062c81cf753c0be0709f72fe4ec10a0ac006306a06f066305481a770c4801e6d060ac1aed062b4ee81aa51a81a4065841b610828701740a3a41cb50749c1ead07fa0ec84d51b84d84dc006206e06944b069d80371d5c10fe079ac18293b806a8c193f1a21e8078cceb418ab00dc750041b6c07e9c1e72067e8ecd7e82e02d8196306590197a36107388006406606b06007e881fa0065f01be1101f640a2d8186617006884286c3b607e981e71067e41aa1854b90b06152e46c167f0b8001a0185d781bbe064e81a7e3b3067f81827081cb8064855ec6941baa0a0f407019c189d06ef41939069f45bc1e6d07de828b6063d43bc1fa2842b90b04ec419fc663070f019f467c432b90b041c3d0e467c0628019f55780a1c02e4069d06065c0828b506085acc197c5a707dc5dd1cc5ce81ce276273c065d06841c7c7670a2f807018de))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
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
