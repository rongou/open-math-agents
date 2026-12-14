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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,false),(3567,false)],[(3038,false)],[(2237,true)],[(1674,false),(1675,false)],[(1674,false)],[(1110,false)],[(2219,true)],[(1178,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10b964180400e90db821804007f0ba82180400730db72180400b70b962180400780e10db870804006d0db75080400f10ba94080400af0b963080400670db72080400ab0b962080400a90b961080401003fb714100000017c100fedc10401003b72c410000002fc100edba50400a900dcb860400a700dcb830401403b6a10101b00eba8404064284036ea00101700cba8004006300eb984040240372dd8100700dcb7304034500dba700402c032e9c0100a07300db874040201c4036e1c8100600cb87204010032e1c0100000027c1000010f0402ea1d8101b00cb9600406402ea598101700ba96304007200ea86504007000ca86504006e00ca8630400cf00b9865040000000f042880261d94101600db85604050036e1501001f00261d54100400b9656040000006f0402e5950100400d7654040000002f04029d940101a00ca9400406002ea510100000033c100db8420404c02a5d1410019c0261d141001940261d0c100d00a96470402c02a5914100900a96400401002a191c10000003bc100a8643040000011f0402a5514101200a6545040400299504100e009654504030025950c100a00765410402c0261cd4100600654370401001950d410000003fc10065433040000001f040261c94100c00c321504028024c8441008006321304018010c85410040043213040000008f0400c840c1 (cond (Nat.blt j 2) 0x40278f632109040276e632109040274c6321090402729632109040270953210904026e653210904026cf43210904026a943210904017b0feda780401a50feba780401a30dcba7804017b0fed8780401a00feb87804017e1e70fdb87804017c0ecb87804017a0dcb8780401610fda8780401770dba8780401750cba8780401af0dcb9680401390fda85804016f0dba85804016d0cba8580400868801691b20db87580401a40db96580401a20cb96580401ac0db86580401a30dc76580401a11360db76580401ba0fea9480401b80fda9480401b60fca9480401b40eca9480401b20dca9480401b00eba9480401ae0dba9480401ac0cba9480400c5e000c5e40085e8012a1730db87480401710db85480401270ba85480400fb0db7548040086ac012116a0db87380401680db85380400fe0ba85380400f20db75380401360b965380401740ca94380401720ba943804013c0db84380400f20ba84380400e60db743804012a0b96438040085f400ea1330db87280401310db85280400bd0db75280401210b9652804013f0ba94280401290db84280400b50db74280400bb0ba74280400f70b964280401210db83280400b70ba83280400ab0db73280400ef0b963280400f2076532804012b0a943280400ac0f50db87180400a10db75180400f10db84180400a70ba841804007b0db74180400bf 0x100a9fb7218a410068cdfa61d50a4100a8ffb72c64100a87b72e8641009ffb72a464100a8bb6ea4641009efb7258641009e7b729064100db7b1950641009d7b72cc64100ccfaa18c64100d9f1950c64100d965950c641006a8d9a61d08641005a26150864100cffd950864100cf79950864100cee5950864100da7fb0c864100d9fb28c864100d97fa4c864100d8ff24c864100d87b24c864100cffee4c864100cf7ae4c864100cef2e4c864100ce7ea4c864100cdfaa4c864100cd72a4c864100cceea4c86410021be00cc05c0c8e61cc864100cbbf98c864100cb3f18c864100caba98c864100ca3e58c864100c9ba58c864100c93258c864100c8aa58c864100c803de614c864100bfbd94c864100bf3994c864100beb194c864100be2994c864100bda594c864100bd3f90c864100bcbe50c864100bc3a50c864100bbb250c864100bb2e50c864100ba83fe610c864100ba3d90c864100b9b990c864100b92590c864100b88ac9950c8641006ebfb72c241006e3b72e8241006dbb72e4241006d3b72a4241006dfb6ea4241006c3b72c4241006bbb7284241006c7b6e842410049ca8e61c842410038e6108424100ab3f8c8424100aabf0c8424100aa3a8c8424100a9ae8c8424100a93e4c8424100a8ba4c8424100a8324c84241009fae4c84241009f2a4c84241009e82e660c84241)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x100ae214a506c1012fcbfa0ca506c1012f54ca506c100acd2ba1d64c6c1012a59524c6c100aba14a4c6c100baa10a4c6c100aad29a1d6486c1012c50ca486c1012bcca190681012b4ca15068100a8dd618c68100c81ca14c681011dd5098c6c101294c86e42c10128cc86a42c101284c86982c1010f0da21ea5028100d9a1ea4c28100bc6086582c1011e4c86582c1011dcc86542c100bae086502c1011ccc86502c1009a51921d64c2c100b9918a1ca4c2c100b8e0864c2c1010ed952482c1009850f21d6442c1009f210a442c100a920ca442c100cb10da1e4c828100ca90d21e48428100ce7fb72ea4100cdffb72e64100cd7fb72a64100ce3fb6ea64100cc7b72ea64100cbfb72a5a4100cb7b729924100cc3b6e9924100ca7b725924100f9fb2a1924100c97b729524100c8fb7215241007fcfeb261d524100fd7fa99524100fcff299524100fc7b299524100fbffa59524100fb7f259524100fafb259524100bcffb72ce4100bc7b72e8e4100bbfb72e4e4100bb7b72a4e4100bc3b6ea4e4100ba7b7298e4100b9fb7258e4100b97b7218e4100e8fb2a18e4100b87b7214e4100affb72d0e4100af7b7250e41006e4ed261d50e4100ebff9950e4100eb7b1950e4100eafad950e4100ea72d950e4100e9f29950e4100e97e5950e4100e8fa5950e4100e8725950e4100dfea5950e41 0x595324ec100b8edf298e8100b86df294e8100afedf194e8100af6df290e8100aeedf250e8100ae6df190e81016dd952e4ec100f9ddaea4e810149152ea0e81014fa16e58e81014f212e58e81014e952e58e8100ece1d6a4ec100fc21d2a4ec10169d952a4ec100fd61ea58e8100fce1e994e81015b8fc61ea50e81015b216a50e81015a996a50e8100fae1e990e8100e855f21d658ec100ef95ea1d258ec100df215258ec100ded5da1d650ec100f855d21e550e8100dddd6190e81015b59538cac1015ad9530cac100dc61d6a4ac100eba1d2a4ac100eb21d28cac100faa1ea58a8100fa21e994a81014b0f9a1ea50a8100f921e990a8100f8a1e950a8100f821ea4ca8100efa1e98ca8100ef21e94ca8100ced4da1d658ac100de14d21d258ac100cda15258ac100cd54c21d650ac100ccd4ba1d64cac100dc14b21d24cac100cba1524cac1014959524cac100ea949a1e550a8100ca5d6190a8100c9dd618ca8100d91d218ca8100d89d214ca8100c85d610ca8100cf9d210ca81014964cb2c6c10148e4cae86c1014858cae86c1013fe8cae46c1013f50cae46c1013ad952a46c1013e58caa46c1013dd4caa46c1013d50caa46c1013cd4ca906c1013c4caa5868100e921e99068100e8a1ea4c68100c892fa1d2586c100b8214a586c100bf210a586c101394c920ca586c10138d0ca586c1) (cond (Nat.blt j 6) 0x54b32dfa5ac10189f6fb25a81003eee3b25a8101a8763ae5a81019ff23ae5a81003d6e3aa5a81019ef236e5a81019b9bbe61f29ac1003bee32a5a81013eadf2a5a81017c3b73e56c1012df6ffb1681012d76ffa9681012cf6ff29681017a372fa96c10179b723a56c10179372f996c10178b72b996c1017976eb996c1016fb723996c1017876fb29681016ff6fb25681016e373aa5681016db73ae1681016e76fb19681017871f6a1681012baa1f256c1012b21ea59681016b372ba52c1016ab71ba52c10028ee1ba52c1019f3197a52c1019ead97a52c1019e2997a52c1019da597a52c1015fb72b992c1018ff63aa5281018f75faa52810189f1f6e128101895d76e1281001bee1b252c1011eaddb252c10199ad97252c101992997252c10198a597252c101981972e5281018aee32a5281018a6df2a52810189edb2a5281018961b2a52810188e172a528101885d72a5281018ca996e52c1017f5586ba94a0405fb46076ba94a0405f985ba94a0405f775ba94a0405f562865ba94a04057775ba84a0405b185b964a0405ef5a4876a94b0405ed428875a94b0405eb5fe965a94b040090a805e85fb5e5865a94b04046087a964a0403ff5fa875964b040524db9ec3b0404fddcbe93b0404fbdcae93b0404fedbae93b0405ed654e93b0404f5dcae63b0405e9654e63b0405e7654cb3b0405e5 0x10c8652804025949417bd4801950c4175b4e30c86428040258c8412e30c86328041d508201075421807ae18c641642931b05098c4281ea931090405b215c81cb0607b6f20c85438049654b4a4a42ba56d4b86c8d801d0c901016bc78803f72d016fc7280fdc878041d1bb595f05bb5b35fa1bb7311e2137602ec90c86538053d03214ca01184ecb0c8643805491810b0cb854804fb85e93b04024a2ccb0c006e46e00321950172912f1ba1b11b323200e9435053c92076432807ae190e410c86418047854a93b07aea4c241eba9319059064c2c132207541080400c854080432150a0136c46c2a2eda9209054d08fc1d084201015d95f003f6e9415e26f90ff1aa1a322200e964504ffd3881d50ca0101abbb6ff2ac101a9fb73eeac1015bb6ffb2a8101a8f72fb2ac1015ab6ebfa6c101a93b6ff26c1019f7b73ee6c1015936ffb2681019e772bb26c1019f36ebb26c1019d772faa6c1008dcfa98a0406b8671dceba8a040119bf73aa62810000000fc1cbea98a0405a466adcea97a0406ae668dceb87a040666dcea87a040664edcf96b040667edbf96b04013beb8f96b0406feea8f96b0406fcca8f96b040523dbfec6a040521dbfe96a0406b9edfb96a040634dcbea6b04012dcb8ea6b040630dcbe96b04062edcae96b040631dbae96b04062adc8e96b040123cb8e96b0406e6ca8e96b040))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x1432610b0428006602732720b50a30bc0b37ae7ba0b41297a00a55bc4bd0bf0700a60713959d0ecd9422bf3500b64c063f0b27ad7b90b312856636200ea93504182e77eea9630907aa58c64114fcd0858c2c10e307521080499032e14a010a23e00a60a700cf4288388cfd4858c2c15ed0af0c852180616e8ca8100bb4ac42b006335615af7b70a67a17ad0a70fc77300a9635041a4ba432e10a010074326041d0c820108ba029429cab005fe532610b042dfaa5842413a3006d42ea59601634431018a48ec8f0c34e07e0a507c7777a307d0f2769060a4b57107f0656330fea878050bc8981b81fd68974a51616ea4e8138807f0cb540807aa150241008ddea832194201ea9650904182200a9636054a14d4ca81a41a81ad3981b41b81bc062023323207500965350559c1c9b6294267ff1fd076579391f19e40321948100cb86104032d958175ba93a05154ba93a0590c75328043218c2010600cb5428045f4018c80415e24e90fdc74807ae18824107e74c862a0405f22241f000c8644043210ca0106373e76a0640b907e0054326047cdd72192810cb7528043f71d6012ef4f386ba93a0612ea4e812f91aa5b60c74328041508420174ba93a052c832dd0a01017947e17e8185a52d6df95873373f642b802a1d5412711f24c60075434041c41d4c8201e94320906590c82411705c01f21f1 0x553218e8103faa58a41fea963904e98d801d8ca01ec3fc1e41f006a82a66c3b8aa0d126062c03edbdd3bc1f863d7c070fe0a200ae848f23ad96814806a52b72b80f87f37ff0f9383dcd2821214ba44f01a90a909122062b03ddbcd3aca89fc9ff83e05b5f9170610ea1d4841941e82ea58201297ac3e420a407d0e50fb01a88ad550e50f57f07fc0f616b7e2065fea9309056a3faa4c6410096301043ac1a000c800543220590ac54067c27a0ef1dfa9fd83c17e17a8ce403a551411ed383ac3c975f50ba96480406792ab00eb865043ac37e67f20ec7fc47f06e6a20b41a62c42304ad08543280579406ff32347d6a0019d43a1f8dfbc3a481ef4ec1b500fdb9504688187e4f74ff4f32b95b6060ac1ab23659681da9fe6b04e97236a5681061a82e550a013315610fa63862273cd96fe3b04066e57c0e17bc7e80e217c1377ae1018785ea4eb4f97286a70644b77f23033273256c0321510179f0e307e0602ec72b00183c7306ce019ac2f9ee5f942fc5e52f93f1eac2ec7061223091c99d4be09e56e43e402226f326c0ba9638056dd15a10f7008652004ddc9b3a59482410b752080406650b87b37bf0b912e7a5060d5fa5bd89f09bdbb83cc28c43e05a3682905019909dc2ddec9ef82e04b5e90381c67d4ad6818347e800ba9360446f427a6ec0b30f10a126d3be0cb85380575a0) (cond (Nat.blt j 10) 0x1fe94109040372a5414b041fe72a390ec100d85a8deebb2e1924123ecb8e43b0447f36a54bc7be1406a07b737fb8c943a04bbc97f123bcb8e64b052e7fa5906416a10a9643804000ec9430433791006336797b07b279bfdca418a96736756f9cb8e94b04ae03ac3fb2de01351b0dd0abc42ad72b0dca878046d72a3a52c1011a4dc4ab019202b867a3752ae202e990e011150dca6580436e99601386c000db65280437194a011f82ac00896e9b252c17203ab00187bcba9109056c556fe1352a063e0db653804e80036e990100ba653040620324061d8186007d4f90e8061b018646fc063c990feca7804bfc5fc4bd8fdb959aca2a90b83a41f9ca6e94b0432d90e011dbb5b9c1e2e9ba52c12a26c32d94a010cb6538058c994aa46c112aeba9109049017dcbf001d4c9816bc0af63a6346faeb6f94b04c1ae0dc86580488b23ae9a812e10ca65280432994e0162b122432910b07fae4424100ba9130594ae46c1852a91b0590dc85280401064251c06bb12e060a4183512f0fec8780468419566b824183efeba91907faea4e414bf0ae6e22e610599891087aebe52c10cba43804033c53e0cba65807aebe5ac101ac8b9049418201a20e700cb75204182b1251786af00feba30403f6e9c100feba5045ddfb9bf4ad0ab8ab132b24f512c13c062d880610be0f40bf10c547348c03903f715201 0x772ffa6c123900dc65405532e4e816a00dc5428040066d46b6e9ba4ec1b54e93b052806cddd59f08cc03bb55c901878625064b1e997581920063c1eb03bc3fb2a2015ae17d7b97b16324762af4c9b8388b8f23aa5a810e2feb943904e851c8300feb9504701aa802ea4cc14ab4a51bfae4c6411eb421930b0594a4c6c116600ec5ab09942e4ae819a86e64771a042353f4731ff16ffeb9309059d8372152013f3ca5e93b0723ae96810f5a54b93b0432950a0166b222732764eb6f93b0432d8ca01002f838400a37781003b2e0c177100fecb40403a30a077d61dd43e973a837f77962c2282243818610b5432804a0fecb58041b421ed28cd56817a81b9f00e80df0e94a2a006d789e17a4ee6d7299281b75c94b052c590ea46c1060fc18230543108053b51e7fa4c4241b86e93b040379689dc2190ca01fe9643904067237276c1fb57b0fec98804de9dbca7670639c01d0c8416b66bc06091fb4029d504109b5896ab0648930df00dc83a5ab9c2f03ff019b1ecdd9c7c8fe9900b7534048008764104029d904156d6d5bd59d7ecea474a73ed060a8006a76700cba9105cf818be064f9ed07a05e1ab9f9df9563e77621fb1f11ed5003fa51416a33818fa2d70dac72a3992c12f25c03e473f7e80c98c9a5958193556a2615f63a4b7ca65a05284f9c1824015d0db7c965a041d904201562)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x100a963307b2a58e41061a99c0306094fc462ecb8ca65a0418f61e41e5061d944ca940dcbfeab04b845d8042f163066842a99e81d81a81829060843915060d0e9cae818252b42b0203efb2e18e4132c259ef2e3996c1061e81871292d3b2e10e41732fe963090418b7548632a050a18c28126000e819cc18700e300ec9630403fa5941673243cd9a72a3996c1061d0186b0085431052afb2a10e41ec9630907b258c6410639d5218c681418630a049c800bc3626a963d53f54a963a0418e5b7ca54a04012f07606259fb599818636742f90e709fc58d89f11c0bec2d03a0bcc03fa067a81d59d43fb25a01ec95439044b1f4dfa99c4bd83901e1abc19e67e016f669064a998c19f236e0603978f2ea486414ac4aa26f1ac6b84b8eca543904426723e6310665330eaeda643904036e998100fcc1b9a16a66463e060ed1994c92d91a01d0c4201ec93109042aad5324ec12e80db5428040372950100db65404c9502bbc54e93b05acc00678c6ec19b9636060cde952c032234e26e4775460ca6e93b0428c04a6634060c419e396421090574a7238eca6439050f028003e613d637064e0bc818f86315bb1aa7be63f4a32bc0e809aec8d88dd2f52dd61fe17b5403e56e163e2bb13c063b003b2d9c16331b77bc7e4063c818f6063f10dd29d0e48cc68dacc3fc8a803ae15411daa9db773fa5a81 0x1061858a8bfc19777680b9b7c542a042e8ef82ecdd1db400ba63280568c2ec182e2fc7650b676b0b837201c8018733b516f6eeeca932907b2a4c241eca9319055dd5c58f4ae0197c0ef2350f0174b7c652a04dadbb806e906398dd9adc4dd3cc06e80639418b82fe062e818a4262068e41a674490819375620696ba16913601dddde09850219cc18a3062e5e9948d48418e000b7434048e90ec59c318bcc182d060bc1831064bf2e398ec1061b01accad8718b5b0148018bd4e857253a27106982e32a5681061a81a4edbfa950e41008ec187d062cdcd41a818680673275590018b02f6062b0a2c18fb2a5824153f064b850cbb18733672a7996c10189418284f2a798ec10018a7792fc192a5310a207b3a80a33ac0b3ca9fe6b0715398ec176c008c81a29068ddae018b5062a0bb918419bd2891391262018a413aeca961907b2a58a41656c96b14d81925064841933ca8e63b0418202e2113c6df21528150032a15c1073014d018ad063726018f5a8d09930638d3ac076122a068841a2f061b1ac10e419b500ba6560418a14018fe4eb4e94b3062a818a82232c183654bd7faa58241fea961907aa7f9ac16ae3a323910ae57d1fd42ea4ca01ea9f63b040542961b05be82ea55201ea9f65b040068c893803994d416a67efdcafe6b04ac0495bdc032a15410ba5428041840435067c419ff) (cond (Nat.blt j 14) 0x12fa4f406b901931377065b41a662018e842800eca930403faa5417213f43f21741e00c193c3701ad060f0182eca6f94b0478c07ed4ee4e41bf065e002dd4d817783e95eeb5ca63a0588c04ef068fcc06094bbcbcc196600954300402594dc14eb06aed2e41a29067ec1a35222253a52fc8ac32dd42012ee0cb7538043fb1d6016ad5e75777ee0629018323b22f15ed3aa7a32ef063d4371d0a012a7c7ea96a071faa1281842a91b048001a350ba653805fe8b913881ab24b0064ecd80bc001d50901060adffdff418a52f00d86438046c8c9ccf49dc7bf63aa5a81ea6f94b04ef0edbfaa442413c6fc7c592ea4681528641a0404a84b0063e4196672706073973544ef8ee81a24062b87c42b4ec86f825311c006aa455b25ac2f22f3084908a48a84a84ac9c000dc864804bb4dc190a4c2c1226012e1ea9eb0da848078004b672f2ced018a806ab9fb12a8eb0032d95010cb53280402d50c416fa72a37b3b5067ec7a0a8c1a230742b72a82ab77410cac186d060ed02e90aaea6f93b04eb849723a9968101bec18f82a42a67fa2ef5b12b827800cb74004bd43fb1d2012fdc7ea85a0404ac7270b40639ccb5c94eb1d8c1aa427c7296f7063d12801936067f0187c1783beb7ca85a04e242ea4c60106b2ae4ff27f2f906ab1dd458c18eeeca921906e1724ec11754fb0b7114f6594c4241 0x100d854404192e4ee00874310401d50c41084320804d066d01ae85cea96c31b04e3223c2e54ca01145b81d4c4201c954319072a54c64112100018c4041fec3109041a33a96ec3b04006bd54f019b6066b8d06485788eccd8c1879061d5a8019b000c9545047065ac032a58c1ca9610907fb2586412e1d8ec95a04cfc36150e01060f5484197e0002a584c106bac03fb2941feca619043b2e32992813bd063f80063bc18f523f0fd06688196806598eb01c02064c8bc01ae95303a7061b59d019a40e04e9063f43f0ef03a8006f06594eac1af85281433a62a24fc0688019b06e55fb0aa0744f00fec8580404f4066c81870009432104199ff019c0526065f41ad9681af406584e9d3e81963067f81a760e732a1419350f700eca970418f77f0142065b4e84cc41867061b4186130197e1f54a91f02241be1f1014813d8bac19aa0dcb758041a7762006094182953c4233fb1f001489ff8c9838c193d3a34ee4f6064fc1979067e8c06ab9cb5ca41a78432069d86b9fb403250d411d3f53cc7b8f8419f70669c371cca016e30075321057f1d694ca8100a6537058c1f7a4c7ea93a05391301fddc893e41ae93773270618c18bd22268ac1b0818ed3ed1fd1fe1ff060c5d32822801fd888418bc2af060d93e10b0fb87987a7b2a44241009410104894dacc94182e1f25353e47a7013dc03fb2981)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x11f0062853e2953b0ec1001b7a069bb2a58c6410a43f60a300dfc2c019a408187d66b381c9a9c1dc00af0668d58c437e06ddc1a38d8ec64a0403190d41066f828419211c281af01c41a7117b065bd0bc0068a41b3d33517ba9ec65a0418e7666077061e2a57b0ec100197d53d06d98de019e80a007f067c1a0668c1b715b8068f41a3b06ce82a4606c14ee1882e1318ec1d84ec3b0418a8ca9630904c6418736a306207f10506a88fa10a0720da05d492800a500fec65041978494e01b615019e3066d4dcc1e018f806db16cc1b35581a38068d9acd006ebaa5b0cac1069fc87c1f250b0c6c13e4424a54c32b065530cac1fe6210905416ea95e62b0590b9521804433f00dac19bb07206cb4e06cdffb258e41441a7f068fffb18c241385bc51680ba421804fec1937736ec9f63b069324ca810019bd1c1970066d419f306c9c594f550062062b8006698d901a41b30063a42e90ca0165a6c1968d8eca4a0419b25c1a7d4c210c4201d8eca5a05a8019c19b800ecba504196a06c8402ea558106f00c63170418295318ec10ba5418045847fec96090403b24d4100ca933044d1c98fac4dc1830b8c954a07b27d96c10019fa0678c1af7d8ec94a05e942c61b06553186c13e5132064aea5718ec1380061064d41820a43c61b0763b19681fec6109040066c8196e32c4402150cc1062c03610ca01 0x13418ec00fade06ca81a63068b41be462b069f434a20921f6067e17901ab2064c10f8590406690eec0068b01a7e0e15e36019f77f400196676d069f43d406233e806f841aed006421105a068e41bbe06fb189c1a29068fc1b7206c981abc17f3bf1f2feca6390419f35bf1f0cb86219041aac06a901a64008632005d91dd818ba06acc02a5854100a9313050d3fb28c6417e1b86ca3b0402a440c1528631a041971a96310906e0f286c1428310a040063c41a2a3ba06ec41bbf067f01af906abd9f19e99881a393b406a8402150881091b1ce45fc39819e40e81e3001a280e6068a81baf06ef419a90669d89054a40679478bfb29824100a960305df1e8ae328ca8106af001ad1b17a21b000ecc19f50e4066e01ba1578142283842fcccccd06c46b1ae41aa84667a1066886bc6c00281ba0067d0ec82dc38c5099d18e82a829db06bb400e23b11032419b65763a9482d418e3771062bdafdb851901802a41aea6801884041007066d15d01b7d067c4ebc2d01ba85ef06dc41c81a740e01b542142217fb2a5a410b508194e07b7800be066c81ae266f0650d85428041c41b403ab0688c1aea00eca920568c2e019b532b1a116d0019ae3a906e8b63a5928156d067a82b57a01a62069d41b6a06b069b42e403b259c12c1d003b2a4012c81ac3f83f9fc64209055ea9fc6b044069e58b80318c8c1) (cond (Nat.blt j 18) 0x14eb4e76f6068b41a270688c1ab31311246ba2346a55318ec1104f41a384ebfca9609072a7d8ec17ff22d00906406a810c01c6fca9621905cd421138819fe1360f60e97fd0f822b010b87065cdbb1bb81b63062069f84d41a7006af18f41bee06a93f2a586411351364e512f068c84c89dc4ac19b26ef42806ab10a9acc4a9312d13722d12c010b01971069f04cc1c2566c069b18ec1bb722406a881abe7b07ac4e306bcdad9ad048c1e93b939003f259410659830648c8ab2a7d96c122a008bc9d83b96b80428701a7812f06a803a81a33070859a01af5069f81aed06bf40190c8413ff202cc2a02f92f819394bf733068b0773b0095420051e11e41c2847c3f5ca9310904fd5ed41ae4cb85439041e763aa568112d0a3952c31b040069dd5069c50841af6fca9639052e01b81a253f8064c9cb849c2dc2842b2a5b18ec106ea86dc1aad0065323041bf50708c1a3e06b85cb9ef81a7d0d84218052c01c623f01803b18d41120201a660d853280763a996810edea6fc3b05b9419b6001a77069c02e81a23063d87b84c32b040215048106bd40637d85ec3b0616e4ca8114062106ec829c1a6a0b4067f41a62063c03d6e170cac1a95c32b04361486011ef0f9954c31b0406283ed06f901bf206f998b41a2f069941a7f06cb018054a41143e51f5064c87e08067e87dc1a6c0dbf47fc02a4c8c1 0x41b29067d01c263ea3e3478155a419fc3bd6781f3256f19f8f88f80f8419ea4e10019af6b41a952f067d41b2c67106a8c03fb2d414be3b906c9c1a7446706a901ae71a57fb067b019f206ed81a7c0b547600ca9640432a592013819f83032990e013af1f03b714032ea4c106ab8f84ed0efd58c3b2196013bf6716731ec17dd8eba6a041e19d8067f6771eed8eb65a047b85e81b2e67a001a73675071dc19f11e806fe4de41b200678c6df63b29a8117e00feca705a9479cfe99ec7a7fb2a46413b35b84b3069e019bcdcbf96b04ea001fb07299a890a99e01abf06bec1bf4071c8187552118a6764782d143910dc5ce53f01965095a0ae0de0df8ad819ba4794b1520067b019be3b13743c6c8ea0dd40071c403e59141063e419bc4fe001bf756b062a890ba652804067f06ae93f0187006dd41b2506b9c183a67b40db128d5a5df019a3019c81ab94fb00fca950418ac5a1377066ccdc4ac403b2a541071a81af306fb19b890619ff2a4864175ba92a050bfe59486412e9563fca9319043b2a1e0146b72c4a44ef064e0aa51b13cc19bf066c4e90d9ff2a442411a437a0eca65804006abd3c4186506bac1c620096437041be3068d41a2d4ef1f00c1a23067edba329be4ec1363001afb232768fca9309052a0afc066306fd01aaa06b981ae2434070b59d01a01aa4341c73065e4673a1dee09)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x106485cb93a04700dc742075fb21681200081bfd001bfa1ee001c39195cd3b01b3f4eb073bdbac1b3406db92f18a41d41970068b41ae906b9d7b435d4ca010638c9887b13b819419b75bc56e5357f74fe4be00db742075fae16810fed74804006cd01c346f26be06cbc1b690087541041972064f1bd9bb5b8c1caf07f501bb306ddc1b624b6061a8186277e068e5fd0806c9989588c7bc3b2dd601062f479941e37d100a92150402a4c54186ba92a053c53c91c8186e7ea5e363ba91a0419f006a996d16c93cd6b0506694891274cb63a040070b1ba9af01b706ef6b606cedddc1a327ed7bb06f8018ad341b61078065adae01b019e11e0393b93bdf9c1b76067c819ee06a913c419a306de13c9000d7644075fae1281d7ec96a056b7fb244241543fadd601842c91b041ab4b7ec84a04032e18c1ec8f96b04007089dac1ca70ba9538046d41c47cdaf41cad6ab06be8906581ac4036dd48106ed01b6406cbc3fb5d60106281eb9da83907fc1a25068dd5e75faa5a816687e50d74328043066c81a6b5ef4e21b9065d15b07cdd32e4e8101c8138435d8ca0106d981a72065c52fc01ad0696b507295a8c1b2e0709c1aa15334e30819f5067fd21f6407dd9bc7e47d0f9019ed4e4006b01aa0532067e01b2f4e206cac1aeb06ba59d1ffc1aa614400a9611046a4206735301ad419f606cb59c81aa6 0x7fb2a4e41060d818305764f41022893af06ca50cd88c0067483c01b56e819b906e9b63b25a810e006c9c006573d73c06de4197500dcba5041b2d06a0ed068c8183257206f941d290096427055bdc9836194a015993a9cb86319043e55cc00600e907495c8c1ca713fb24c64127f3a64c2dc2bc19ab01e2439c1916c419b006db81bbf0e206bfc3068b078cf060b11d95b41b213a463bfec930904071ccc39470620e006bf41ca306ea81d210e106bb4ac16bc1d2b069a5c855fcbd14ddea14a01abf06af41abb76a081cb20fe3654fb32a06ddc06c3f87a8a86993a4ec1ec6f93b0488c3b29920100ca63304059572d716a41ba40bf073ec2ec2adcadc841b6a071f41b6263f22006bfc18fa069ec2a41af727942f201d379652109041ae62a93a5631ba0b0452a22ec52f7a0520074b41ab30d86318054889e49a8c843dbfaa4864106db448216ea4a810100b9725073d566f306ec41ab77fe53f360376111d499c03ce7266fa06df550b80a472463806be02890a01b63063cc1af0066ac1a7406cec7e56881cf6073b5bc81bb0409b08066fc19e70075426054f12e8dd51d09959cd6d836190a0136754cb63a04d94182e931ba0b043618ca0153c863ba1b04020e06dd82c41f41aef06e5e55bd0dc7548041b3b06bc019a3063ad5e81cf6068d14d95d9fd54f5ffc1827067cd6bdd72e4e81) (cond (Nat.blt j 22) 0x5375e06db02e50dc2994fddd81d7806bc8ba401d0c8c10075436041ae606b881cf85b54b50e32418bf52ba91a04372d4a011836d4ca01074981f80214c801070e2e3290e81b8c643a047183edbd1ce89123001a7d0aa34900ca9130418b7132070a89e81a770fd06da81bf706d882bd0b41f14d5db01d6e06ba0afc1cf047006af81aba06baad7190e81b5ca43a07b1be52c1ecaf94b043d5cd2993246c10fc2bf652c91b041bfe23276a26a00288506b8c4adddc2a01bb60e46ab065981b6b00285d904a81d66101ae02b706fbc1ab67320a706f81db01bb5719f01b620db64380419640fa7390dcb65804007e069c5dd449c2901bbd7695f1075b419f006aac1a4032ea40106055eec3c55a15a401d8c98106cf41f81d884201073f0400ecb95042ad567506d841fce945c9d3618a813a25e8068c4076f069ac1cb10786c1f81bb74158d1d94904857ac1d6706a941e95f15cc18c3b0cc0193a06f981d3d0fd0ed33fb248641068d4032a48c1241a2e5e5061c8186e061b1d2ea4a81534632910b041dc1bef06ebc2981e614b246c1854a92b041c35faa16810a8630a84e93b041cbf23a0eca84804006e0745e118c9803fb2541068addcc2ea4c201414e1ee01bba0f50e1737072ccc80cb94ecdd695324ec16a40738dab01b34331ecaf96b04006931406f5bc06edc3c82f9cd01a371ee 0x5efcc8d69c18a053c42d484e1eb4187e42f062981aaa7ec073cd306be418aada5e93b0418355a1065c50d19dc5804f81be263e6310609d0d4610f139268438a5cb63a0436950a0143806a841b686380115a31aa1f90e406a801b2f637065982d2172cca811b5001ab93d00e6073904b1b9419b206ed5ee4bf5684187a536427304c9e9c1878429065b01830639069d0fb0024c40414ea67106ef18ad0bd0b9ed98a2992e4ec157a426061f81aa2076ac03e55141281af01382ad07aecaf95b04372992017e31068c7ca172e8e81069e018e462f85ca32a042ac6b400be1c806ac419aa06eb5ec4bd55e418726bd072f04914b8ffc4a9dfc1870421060a15d01964427061e01da3163d8eba5a046810a90ac1a7562c06db81b3c0ca632804c880102ec50669c1baa7ae072e44855d93950b18b800ba7b21019a606ea5eb41cb812052a076a436194e01060a58b01aea06bc138dde84940081d21001aaa0b60b7070e01c2506fac2f45801d7c12c690ec1af82a806ba01b7006bd82a958d606a944ac1b78081cb563112a0fd1294ae4b6124002d84fd5070dd92a706a904a81b7706fa01cb6070901ae9073f41d7b06bd51f769ba52c17782eb06ba81ae606df8306b881ab80da6538041bf876377b1241264018e2062f09064a81c3f001aa60b306df04f12070d162a406a8449c1b74070841925))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1fba9319041c3a6a2001aef06badbc9aac03b5950154dc93a043b550a010049dffc1c01c419f306fd9fe818bb06ff81d2516d5e25771c1b3867a4786b35271019e92dc98cf85cd1a3fae486417e700ba9230418b7062c51a19d019ab66b06af51b818bd236472069001b41b95d003e50d41067bc1bf27f6062dd6fbe508424106e858c418f0001a8481fe41ad6f01a01b2e067b41bf07f4062d55c41de61a64c19dab5485234380c141bb20f886cba3a041b7d062b8346406bc01a2e063b98bd0c2e50842410f3300068067a81bed06fd418b866406e8c1b7f4685dff800660677f506bc01dee2419e906fb01bf45b80818676635b322e66c06ad400657f40660bb067a01beb062b1fbd6dc1de106bb018ea063918a18a96a03cd18eea4c4241a93b31b041aa2864cb3b043b4ce58aea4ec42c1863cb1b041b6401f0f67ee06ba4180036195011b75655b0067841be47e816a12c06fb01dba6685f806eb81b3406cb13cd7e5684cad3e61b2e528106ced0cae42c1a91b90b0464fa0ec85280400ef65a06b8c3c1667cdcbf94b056a9606bf14fc19bb06ef9f885905881d340628c1be6076d01ced135ed8f96b05bb4c942a50bc4e9ebc18a0431060d93b17c8306cbc1ba706cb53c84c15e93944813cc1993d93b418f44f54f713c85cb43a046bc00eb06afd5583b01cea1326eb42e066e01bbb 0x167e00606194032e19410050b64f80050618d5ac0181c29005070c80101c39003075a80081d77002b82bd8801a31070d018f9060e1f070981ba82456bb071cc306cd6a4f2c2c1064c92a99cc00ac0ad741c240dae41a2f070c96cd7f81e281e81c1bf4063fc183606ff1ad81a29063f418af06fa14ae9b2e4e81002a82ac1a2d070c16c57f01e261e6141bf2063f4183406fe9ad03063ec18ad06f815cee9be4ec1002a02a43068ac1c2e060c818f35fa06cbfeea4c241064b12919b400a60a75c1bfe0699c1ab75ad5f8068a41c2c060c06c9bd818f12cdc97a4206cb4cb9ac018695294a4452071adacc00a50a6068a01c2b060bca3715e82d606ff41a2206dfd6b17dc6c5bd41e21063d818a421abc1b7b06dcc18b47efa6cb94a0549c37194e0106d9d8f94f846b0ba6f94b07eea4424156a533001c654ffa91cb0b054c4007f07e3c1bf606abc19335f0077f01a210709018e906de018280d98c72f7101cdd891bc19fb068fd6946a9bb8186146e181af92dad7b7f2568130d001f01f419ff070897b81aeb064841e326a206c8d9a4187d001ec1f019fe070857b56881b63081aea06481a841b22668061f0007a07b5a15ec067f41c2006090698b06fc9ba81a3b06d89a90183d46900dc652053f019f606aa81b73063918f8d951aa50b2c2c15bb46800fc942051d44063a2a4f2c6c1) (cond (Nat.blt j 26) 0x50071a419ac074d41c3900e9635041a63fec950906e3254e81071a01a65061570071b8183e535070d01d6207888182200ca835072a3e4ec106207281c9de901c744272003298c4172517a06380d849d10892981ced412801d356e10709c00fb1b1069073a81841979065ac1d2e071f95d5cddcb4e062b470699c1d76075d115c1c680759990094303041839482190c2015384f5530076421805dfd92a4ca8175ba64a0400f5062886ac18c1ce4070d01d366c1965071e1cc480629ffb259241b8c963a04197107498187672507aa83945b46eee1b24ec14aa13246c1075a802108401068d08618c2814b5451c8182e77652e28e003b8691c50193e071c5ca81c2d074bc80c5a0e0759c1a32068b1032753f1c1c3d073a01cbf6f7478065c2e1324ec16b2074981bf8003b03ac689a192064f01c6f728068e01d6707596a324ca811cbdc1c38070b01d360a963280482f3b8c942a06e32596814e4072e5ab4196a0039c5f41e66077a8d064dc1c6a6f972307988196b06a85ab1db92b42e990a01285160ec9f43b041a31070c81d60074c2a3250a81fec94390400e2405e01de520193207195bf81c2107496e324ca81181d3a6ba068940250c8c1fec940906a3250e81002f45cc3064b41c606f94b93641376b6a64c93b0400bb202eb2ea4ca4106a8b2ea4c241070f0192306189ef92d4193d 0x107106157853506206309bf818eb395c1ef801370a31ee0a64ddc82364071e41bcd847066f019ba071074a401ec0a2063907b4294649dc4307d071d81d78066077076c01a7b069d41a41e4dc16a01941ca64ba7bc09d8019394b3074c41d284e1066e41adbf01d700718800a71ec0638c2847ac2911dcafe9b041904075076b819c1c74075d9dbc1a7336e0634b87ba069e41dd6981ca4061d15ac19b30dc7528041d67070cc1e818b72612a4ca81281d6c2c19c007d1e8062fc290280d070c41a6876c070ec1daf071c41d73069e01a72071ac1c690719c1d0dac18418eacb8f93b0568818707edf28ca812ee071fd5981c7740eec03f2dd01076a019b97b40fc752806086a42c11818b075ca64a0402a10941643a90b041d63218430a05d0018b50731be0760719c1d690c1c3f762069a0d85621eb6e3298e81071b81a69209071c01a6d069578071d8186653d071816070f01aa5071f81b5cc018eb064a468d28c9fc1cf84b14ab6dbb01d60070c8012612507306c301c3f09d881ca9064b818af064a81c7572f071b41928065e16944006ec1c84941ccb070e81c3c070f81a650699c1a6b06b071901d6606718cf95d818641d3071d14ec1c6e071b040dca858055f818ad065d9cb6e9b24ec10639c19256ff5a2073d01aa3429071e89ec5fc0062bc6e01c01c3b441c610758c1a6233b)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x41d63069d01a6a0698819f4247a953ed7360678828578c2801cf53270b30096323041c7259de9fe0ee51ec2958c6a42c1076a41ae2328238b83c91b040585b42ec5b82dc9067b1ac1ea81cf1066e01873066f8fd4577756b06db81b765ef7ff01516c2230bb2019ed7721b7182b9dd8206c9d3d418720a606d9c1cf03763e8061813f81a3f4e5076981bb74be3aa3a90142220ba0b916c142a819ec7714f30a507b9c27f35f0073bc19b8066f1ccc30130b42210b90b816b102a4a067bccc818ae182b1dd019e96ad4b54e30c1cee5f3066ed7b32ea4c641567005a42dc7fc1b6d06ba41b3107380196b2774e55661b61e137c1b5001d76407f82d86c819e66aa281da9076cc19705b9070fc1ceb2fb27d92c1065fc1c38101d73069074142801db006c847065cdfb89d40075d0e074d41d341660b41fc06791aa080769c88c025d5041063dc18ee073a1e85ddffb2552410710660095323041dac101d7407cb85c94b041afc14281fa594a506c1065b49bc0205801d6e1f6063b42b80260c8410768018f1063a01ce277b06c06d066fdd9019bd075c818e206dd509c1d787716a1069841a371b7fec9419041b41c96bc187d2f3528431a041f95cffa58c64156d7e306700213b0a84f200206ac801ee0a40aa1ef0a7074a01fd415dcc8066dc60c6cc1d41aa5072981db2076901dc1801878 0x41dab0ea0b65fe077bc183d0dcb74804206ff5a78007c7687b95387a0069d1c0018819601b312107b06fa41c2b0e2076901f220c1f3a3fb00a6435043981a72077ac1a3e47a7b7006c41e499c3fc1b3907bf81cb206f9c1dab071a81de273e7653030729856f3068b41a391018f0006c01e09983f81cb106f987e81daa071a41de107cac1b6a060dd373d7642c1ca562d642a91b0436f1068ac1a37fec94290418ed0098c3ec1c7c076cc1f600769c1c66076f81aa5070063b019e747e767641a90b04010c40c13fb008531304227266406bf97ec1deb003dee13246c168ca104281077a00546988f03d01b81bbc06ff81df17af0e4063956f02076fc2e81a36076e5ba02c41a96dc0501b019321a50f30f10f723b06fac1de006eec1b251e5b86c92b041bfc008642006e1324ac146af9642190418be064909b89c81e2442c06bc6dd324ec126827326ad7ec84a04034192b17e0ec2340ea1e806ce01825071fc1bf60ad075bc1eac071d41b76854c93b04f941ba1075c82c49a81db60dd886428631a04017b063079a81bb106bec1d75070d01d6c06fa53fde801a3b76775ba63a05d2e98e8123123222d234008b83981b70071bdcf14dc010c808106ba4196d54ba63a060caa42c123d181db61ccb400c38c1bf200217306fe4007681a0bf063fc5c88a03814067c01db36b43451bc181da3) (cond (Nat.blt j 30) 0x41aff2f9078d2e3294e8107daffb2952410131f02a613e08182c204a41f6d0ad06ba81aec078c43c800b60b7487bc4f4a9418211c4a01ba9061d8182b22f209078e07e41e300998019fb0b22fd0af002d81f4197c1ee0b5444f0a90182a22e1c7e01e2f1849c1f69101ce31fa070901ab21f9071993d0d986c0214c8201078d9ffc1ba7061d0706db41d64072d1a9c7fc7f8ad4bcd0ca99724ec12202fa007aca844e4e081827078d9bc04a42a800790b12a01381ea1330b235ff0212306e901871060988a83101c624f007dbc1bea072b54d01a783627ef0a2070e158800781e90b0302c47a09fc4dc1825229b85c92b04214842017f9070ec19a106e943d0fc1081188eec9fe6b041dfb63a065e01aba06ab81a3efe65219041e260ba320805fa418b706ad81dfd09fb55d54f01c2e535421420004c49e50ca582c1f643209058c81ec00c4b8032e1541006f81def09fe86100065a81ac28c4a86f42941dae076dc1dee00b8657041d67074fc19e67b80659419ba067f1f95985bf99e802710a3436fec9629041aaa068c1bf0026f12707188284707ca888c1db3071c81dea11d99db43072a01dbfb8c964a041cad635067c8183f66c62b6fa4a9009b41988841c2b07889f81ebc19697bf48183e009b019419631b61241281c1cb706fb01c2e0e5220070a81da707b901cad06eb8ff819ea 0x100309f1ee004443ad700418bedfba5a04008f061bc0081db10042942aa00424cbafc96a0400c19e41f80050636b400650fec01921a0cba5439040102fc1a33003601c3800207217d37e0045c183700460bfc94209040095073d8017806d345605dd14c1ac2e4a0b70e996ec94a05284fc019224a55e80768036a86ac073f818325e7071fc6b0183d1b854db93a0403c21700b525017422744d065a8196e062e1aa01a296b8060c1ab000b52bc48e16f1460673cd22640c173508270071f85a01be0065a6e97252c100dba540578d788182d073e5aa5a9da8dab1ad5a9400cc7e70023c1a70002241c6f0040e80609401039dd840181f7b00a0e3068fc0243881a3c0080a9067e401c7e419aa0061f8063f801419a1004067fc00c1a6000206cbc0081d77007cc19a158584aa41b73070a4182f060941d6a2c4b01f6e06eb4187a241ce8670141cb606ad47c52f41ab1102d82c81938)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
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
        exists_eq_left, v2219]
      cases h 8 10 11 <;> cases h 4 9 10 <;> decide
    · revert c12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1178]
      cases h 8 10 11 <;> cases h 4 9 10 <;> decide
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
