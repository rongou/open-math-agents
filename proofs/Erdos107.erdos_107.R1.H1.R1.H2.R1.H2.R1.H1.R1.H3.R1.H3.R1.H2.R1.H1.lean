import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,false),(3567,false)],[(566,true)],[(1435,true)],[(292,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004a40372e9410049c0372e8c1004ec03fb65410048c0372e5c1004840372e541003fc0372e4c1003f40372e1c1003ec0372e141003e40372e0c1003dc0372ddc1003d40372dd41002bc02a61d41003c40372d8c101100d98650403c02a6194100d00a9863040340365d94100b00d97610402402e5d9410028802e1d8c10028002e1d841001f81ec0261d941001f01e40261d8c1002ec0372d4c1001a0036e548100198036e540100190032e550100188032e54810018002ea558101e00ba9530407002e6154101a00b98500406002e5d54101600b975004006100987570407c0261d54101000b96550403802e5940101c008765504068021d94c1015009874504058021d914100400b954404000000df0402e55081001c00372ccc100a00987370402c021d8dc10090087635040100261c9c100000007c10098725040000000f04021d8941001dc02d8c901001d40298c881001cc0298c801001c40258c801001bc01d8c901001b401d8c881001ac01d8c801001a40194c8410018402d0c90101f00a4324040740290c88101b00843240406401d0c9010170064324040540150c90100000027c100dcb130404c0210848101100742120403c01d0840100d00642120402c01908401009005421204028018c848100500000af04010c85810000003bc1004210204000000cf0400002fc1 0x47c83b6e5601007c03f2e5601007b83b2e5601007b03ae55201007a836e55201007a032e552010079836e54e010079036e54a010078832e54a01009a036d8ca01009983698ca01009902e98ca01009883658ca01009803258ca01008f82e58ca01008f03218ca01008e82e18ca01008e02a18ca01008d839d8ca01008d035d8ca01008c831d8ca01008c02dd8ca01008b829d8ca01006902e54ca01008901d50ca01008841d90c601007fc1d50c601007f41950c601005e82e548601007f436d08601007ec3e908601007e43a908601007dc2e908601007d436508601007cc32508601007c42a508601007bc2e108601007b435d08601007ac31d08601007a42dd086010079c29d086010079425d086010078c21d08601007842d908601006fc29908601006f41d908601006ec2d508601006e425508601006dc21508601006d41d508601006cc19508601006d0318c8601006c82d8c8601006c0298c8601006b81d8c8601006982d0c860100690290c860100688210c8601006801d0c8601005f8190c8601005f0150c860100680298c8201005f81d8c8201005d8190c8201005dc2d084201005d429084201005cc25084201005c421084201005bc1d084201005b419084201005ac150842010059810c84201005a403fb6d41004c403b72d410059403fb69c10058c03fb6941004ac0372e9c1) (cond (Nat.blt j 3) 0x403343319876539040373dcb8439040371dcb743904032e32b987643904032998754390403a1fedb92904037ffeda929040367dcba929040365dcb76290403222ffd9876290403202fda987629040375fed952904033ddcb85290402fa2f7987652904036ffed9429040337dcb94290402f1a987429040369fed64290402f02ed98764290402eb9875429040363feda329040361fed9329040329dcb932904033dfed53290402e19875329040339fedba19040337fedb919040335feda9190402fddcba919040331fed95190402b82b598765190402b62b3987641904032bfed93190402b22af9876319040327fedb219040325feda219040323fed92190402ebdcb92190402a82a598762190402a398752190402fbfed32190402e3dcb321904027d98732190402bf2f5fedcb090402f3fedba090402f1fedb9090402effeda9090402b7dcba9090402ebfeda6090402b3dcba60904027026da9876090402e5fed950904026c269987650904026a26798764090402bffeda3090402bdfed93090402a5dcb93090401e5a98630904026023d987630904023b98753090402b3fed920904027bdcb920904023823598762090402adfed320904023198732090402a9fedb1090402a7feda1090402a5fed910904026ddcb91090402a1fed210904022598721090401a998621090401f40feb958040 (cond (Nat.blt j 4) 0x101181da14ca81012c10f9da10ca81012d151d8ca81011ef2df646c100eee192546c1010ce1ca546c1010c61d2486c100ed6192486c1012950b61e508681010ae1e4c868100ff086e5428100eb6192482c1010a10961da442c100ea6192442c1011f1058c82810118d1e7fb72ea41011851dffb72e641011d7fb6ea641010f51cffb72e241011c7fb6e9a41011bffb69da4100ded1b7fb65da4100de50d772e5da4100fc90cf72e1da4100fc0fb77261da4100fb8fafae61da4100fb0fa76e61da4100fa8f9fea61da4100fa0f97aa61da4100f98f8f6a61da4100f90f872a61da4100f88efeea61da41010dffb6e1641010d7fb69964100ff772e9964100fef72e1964100fe772dd964100ceeea5d964100ed3721d964100ec8ebfe61d964100ec0eb7a61d964100eb8eaf661d964100eb0ea7261d964100ea8e9ee61d964100fa772ea524100f9f72dd924100e90e86a61d924100fe7fb65524100df6a61d524100c86a619524100df0de661d9524100eecfc7fb72ce4100fbffb6e8e4100fb7fb6e4e4100ed772ea4e4100fa7fb6d8e4100f9ffb698e4100ebf72e98e4100f8ffb658e4100eaf72e58e4100ea772dd8e4100d98d8fe61d8e4100d90d87a61d8e4100d88cff661d8e4100d80cf6e61d8e4100cf8ceea61d8e4100ecffb694e4100ec7fb654e4100de772e14e4100ccea61d4e41 0x69b2e568101591db2e56810158aa1ae56c1015829dae56c1014f93ce5dae56c1014f15b21dae56c1015aa1daa56c10159661e996c10159958e1da616c1016efb6fe92c1016e7b67e92c1016dfb6fe52c1015ff2eb652c1015f72e3652c1015ef2db652c1015e72df592c1015df2d7592c1014c661e952c1014c94be1da552c10169fb6becec101697b6fe8ec10168fb67e8ec101687b63e8ec1015ffb5be8ec1015f7b6fe4ec1015efb6be4ec1015e7b63e4ec1015dfb5fe4ec1015d7b57e4ec1015cfb67d4ec1014ef2e768ec1014e72db68ec1014df2d368ec1014d72eb64ec1014cf2e364ec1014c72df64ec1014bf2db64ec1014b72d764ec1014af2d364ec1013a21db2cec1012da1ae54e81012d1d2e54e81012fe61e98ec1013812f61da60ec1012f92ee1da54ec1012e61d254ec1010f619254ec1013e72d764ac1013df2d364ac1013d72d34cac1013cf2f64ca81013c72f60ca81014993bf2f58ca8101492e358ca810148a5758ca81011e1d2e54a81013fa5ed8ca81013f212d8ca81013e9d2d8ca81011f661e8cac1013da6298ca81013d25698ca81013c9d298ca81013c19298ca81011d91ce1da54ac1011c61d254ac100fd619254ac1011c11b61da4cac1011ae1d24cac100fbe1924cac10138a1658ca8101381d658ca81012fa1258ca81012f1d258ca81012e95258ca81))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x406ebcbadc9b0406ffedcf98b0406fdedbf98b0406e5dcbf98b0406f9edaf98b0406f7edfba8a0406f5edfb98a0406bdcbad98b0406f1edcf97b0406efedfba7a0406ededfb97a0406ebedfb87a0406e9edfa87a0406b1cbad97b0406afcbad87b0406adcbda87a0406e1edbfa6b0406bfed9fa6b0406bded7fa6b040664661987fa6b0405e7c97ed6b0405e5b97ed6b04063ec87ed6b04063c639987ed6b04063a637987ea6b04063887eda6a04063687eca6a0405b997ed96a04063287ed96a0405b5c97db6b04062e62b987db6b04066dcb9da6b04066bcb8da6b040669cb7da6b0405abc97da6b0405a9b97da6b040622c87da6b040620b87da6b0405fe5fb987da6b0405fc87dca6a0405fa87dba6a040639cbda86a0405f65f3987cb6b0405f45f1987ca6b0405f287cba6a0405f087cb96a0405ee5eb987ba6b0405ec5e9987a76b040661edbf95b04063fedaf95b04063ded8f95b04063bed7f95b040567976f95b0405b0ecfb95a0405aec8eb95a0405fdcb8da5b0405fbcb7da5b0405b5987da5b0405f7cbad95b0405f5cb8d95b0405f3cb7d95b0405f1cb6d95b040533976d95b0405ac876d95b04057ac8db95a040578c7db95a04057687db95a040574c6db95a040572a6db95a04057076db95a0405bfcbd965a04057c876c95b04056a98cb95a040568a7cb95a040566 0x100b5321046d42d88420100b652604078c88184a016a4a8d2bd4841ccb3b30b76208042dd8860100632000497a84a800b7644057a4bbc024c80c117fa4c8641a86e93b04b5346382a43d3f81c81c15417a85e93b0406bc06a0ba874804ba5e85285294018c84012783a64220097653059c72bfa628100fe98404a121a8ed96a0403fa1d010ba8628043f9d920152976ed93a05dbb6568162b1c8b4c762a053d8976ca85a04900af003658dc100d9655040364c8c1d953219053c02d94ca01748532a06a17b4ec1b6ca85a0404213e337d33972e5695b900fea940460f823e20934c2e40fe9858056e438c7a50b40443f2a1e013c180ff4efcce5ca959403f2a5010b87328043cc40fc9858048e003698d41140000005f04ddc6bd5a769950e4100edd6fc2e1d520100b875404addcfd7f42e148601da32109066168cac10041a56a1018998e9044000013c1000007f05ac0cf8cd16b8d90ff81c32bb6628153356f44fcc8b42e9d52011b03b057ec76d95b0729f656c13f80fc76480403f29d01003fb2ea015fc0fecb8804bc43fb29a010feca78043fb2a20100ca9810400000fc16a4330dca76590772a1964106000ba8760402ea19010ba7648042e9d8a014ec3e83aa268ca6d93b056fd6af64c8424101cafb6ff6ac101ca7b73eeac101c9fb73ea6c101c97b6fea6c101c8fb7eea681) (cond (Nat.blt j 8) 0x17151267a94e94af43527d42b42f0f542916762b0fec878045d82b1880c90b53a37236c06c2486b66b46ae0736a84b44b200b6534041d43808c76a14ca41d9521090418ad3214e813ba0623aa748521a041d7217a4ac1004981d9c0b722b00da94c9b99ae01948420107607f0650b8229182d073792006202fa5265780ea0a252007807907a00eca81041e828818210065210054801e9988da3fa4c824115acc2a83b42ac2c36a1486410b1b4c852a07217a4ec1003f16aea1b64ec10a1012bd1c5ef19e57dc2d469cbb42dc2e02f0dcdae59a42fed7261281984a32b04cb5fbd8cc02e1c9010b872180402e1d18174b821a05fbc000fea950403aea4410bb0e94a64684227b35ee63e0ac17e2e40ae0af0b30b236a0a866016a2704b401af4ecdbc42943a1dad2ad1c4fdc8fcfb42dcfac4a57b43faa1e015e206e2e60644fc33432e3946e011ac1ab1a88184bc105200a31f4a86ed3b042841f99648532a0405e92e32403654d4100d9525043a99cd9c59ad047146f47654c824148de82dd04201369748321a04036484c1a83ed2b055c001e9a8ed95a045187002b50f479f2a3656c100b6524042d9486010ba852805098521090405b92b32d9f59958f4194c8601462b4ca83a07fa54ca410b7641806a1ba56c10ba864804ce5920c8681fe9210906a0fa4ac100bdd2fd394d1818a54c84241 (cond (Nat.blt j 9) 0x54a9289fe001950941a96542905ab90ab2fb6a681061d018270b97548042e94ca010fcb65805498350f806cb6ed3b056f402382a64f00b75328065d698ec10002e5d0013ba974a32b04d8c0368c8c101cf4187073f3d2acbb545549c32c800b8740055b8fa804a92eb4934611694a573f56773747f1eb67fa4b762a046d0de03f2e9201cbeda7a053e87929db656c117b01290b98d39db880762108055e41f0badce5584186c73b061b9cddcf5cfc03f2dc810fcb74805c3ad3a7121361fe9521905c532e3a56c171774536164b532a040739060d168d4ad4a4eecdb45b84fcb94afd9fc61d3c55849dc57377330e8061994ec182c33d45356dff2da81985321905676b532a043e8cf166170149c5a8aec3f2e1e013b6524cbed98a054ecccc182e3674eb2712793e74f31396793650608d7f4a983210907e4c84241321910b05dae0ca815f30fcb76804f9b2fb61e8100b721004bf03f2c860136d00ad93a04c5ca9bc1ba02b5b893b8cc8cb9ad03f2d920100b76400402dd908100b86400592e14e8164b852a06dff2d2810a400feb7604399dbb6d681b54d93b043f2d520114a843f2e9e011744ea76ba85a0614ea4ac10029d902010a7641804f8592d486815ae33201bdd79dc9cfe57943fb2ca010fecb38043fb2d2010fecb58043fb2da010fecb7804484480cd5cbdca4fc5bec3fc399f 0x72dfa4ec1a75d93b04ef87dedb60ca81a7d832a049c03b6d920100a72120432e8860164b732a06eb60ca8176f0edba68069add528101ac93a1ad93882b018e3441b89204060d9bf802dd88810fcb868055d95c8fd920b01f716f57a5a01b0324013ecaac7d818214ed06f56363f4353f1973a60b042e608601218730a040063f5de45c559c00666ae4ba0a4062ec906284a0a04c7c47895e9480d89c882a4b0aa47e7ea5b637209e804fd280fa85857902882cc06ad4b9062e880628121f04ff3610a80a91e2060fdc00b76510422fc2f818063d571321950b051f82a54ca010adf53210904fd8eb006a74b3062d02e5cca01061e428cb1e933a0a10fcb7180402e1c4814744f60a05ac3687e0061a93a86e1d986e42943f2d8a010a900b8622042ad9f029d886013310b222557b0b3854a92b05dae1528173764b832a050cb2e3a4ec1163019f12a092818752dfc14f93e12d802a60d413fd7657335ea4c8424152a26e193e90f9d6e59281063965928cac108752180469dd6e4ca8137c019d52bd14a10fcb7280402e5c881061b0fd548c99dab49d5e9df9c5f43f2dd601060b0182e06400b974205cc6a6150a412c18323c7722008754404cee1ee59681fea5429041a32e3a96c106800b8542053fc1ecbb4052c7347b83e840dc85e8066947577577376f76b573446b000001bc11727bc7b6)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x48b02ea1ca014ed52b0619c70b80ba2119400cba7480432e9ca0174a952a05caa546810618832dc86010b20b4b7d932a050f80cbaed9b06ebb662810cba87804023f062a55bc3c03c432e5960173c4f2954d32b06e5bb4ec16ae0158c197d060edfcdfbde9c99529c187f5ad56b23a00da63705fa03b02e89814975a32b0540cb975804a2ee63c0135755a75e520c949c1f95ddd8ec8d88dd59c724fd4193c7b908753280450d4d03a1cd0032e5d013c18e340e7e94ef0018780f75ba4b04ac0ed95da74a0477e55354ed0e6015c09ac8c9689f80019509c1064d8bff2dfb5ac163400da643054fc1873621064c96f4036a55810c3c56d039529832e60a0152f07e0e00714e7060b4053c76c00da976054a54ac0365d5410bc0ed954804025d50810cb985805386616992c17ba00187976300cb8740418f16685bc5b85b65b443c43a0f623d22ecbfe98a056fc18bd5ff5e53b322b76d36d3675ed2ad0fb2770e60e739b95306085fe45858a59cc9850a4b752a069edd4a812a9403b6e920100a73200432e8ca01ba6d95b0402994d010a6531804298c4201985310907e54c4241bad853a04c9c07e87e40653208056f589c8cc029d9081a6b753a049ec32e99201016b4cd440b73218045dc02dd4d01621003996a8cc83845fc780298cd1a988594c2810630cb62180418e04726ba1a85f80e0 0x57ec036a5481770064b8ba42d426700b00ac0068958c1979060d432dd4a01521760b0402e6638061d02d819eb060a1a88192a064c018a6062d819e50639818e21ac5a00a81776e80cb7548059fc03659501065d1108ef10899a82bc5f40063b418bd635061c43b660a010ed9808043b66120153898a210a048a55bd995c9ffa8c82413b4964da2b06e5ba8ec10edb8480432e5920184b962a072e7a8ec1962da1b0612e4ca8177c932a10b0402b73cfc86980062dcaf8196f5fb43d2bb439064ec3b6e1e010660edba78041bd9b5ce5aa58951d4183f5350818ad53306b27106932b003f83fc3f486a542814a9b8d932a06eb64ca810e9327063239065fa1aa54e81821950b05efc32e086015e60018ad77b5b11b70ea07366163d4e12e266500d953304acc196466a4322b017a0660feb8780432e1d201690b0d062a01870061908b59b87fdad832dd9201382c86c06c6e1bb56c1b76ed5b0432e19201cafeb7a05920c828153e5640fca648040365454100d9211069b2e0e81768b83ed2b0401f11c9a98d89ac2994ca012ba6eb061dc187567f26c0ca764806e17b4ec100ca874069b2e16812a12aa013e93f0029d89010e97f700a74200419b000a764604029908c10018737615770b064182f7af00da765055b1440a9c9e56d89d8fd018f60feba7804036e9c01298a1bd1aa19902e832e6) (cond (Nat.blt j 13) 0x402e1d4815c3b6dd60142a0fb061c83e9fc885d8c281001a3536233a43406580182e66417d12622e10261e1e3432063c946b2003b654a01068ccd80ce10c83b66160100a985506a5484241064ec182b429068e06a01a201b31b46a9061f418e506684cdc1a62ba321090402e90d41b8ed95a042b970c18ea063a21d6e92c10681b33f76573fd603f1784012a064d818265ec1e35e606e0ed9658056b7ed95a0560f387b964a043fadd20152a062d9c0019317ff63523b16e0f70a5068b818ed061b42fcc07b3661bc32d065c59fc19b33418bb0fd068c8186f1e16e906806342500d9856041aea6084241247f42882941e832e1ca010cb8758055cd5fd9fccbfe8c84241061c195368ec1854da3b053d032e15201b8ed65a0400649dfddfd58ac5903b418e30618c1c4cf01a240b50da732804196600a9737046c019a7321673062bc3c41a261b57173f3060a45f818636bd631601867065acfdc03b6e0810edb8580403fae10148f4cf8860698018b217e1216e592813e70e65ab0e5b96da3b04c88017a964da3b04c800067f839018b95b3546846b018a121fdc47a772300a6303043814858c2c117702dd768ec14f10edb74805d2e4ca81001a25954a32b0442f700193a2f066647e062981838654a32b04680bd45e255368ec13b87ec002bceac18a30fe87580598802eb63d061e42ec19f0 (cond (Nat.blt j 14) 0x151c8818fa0b86218044e87e7f654c241015b4fb9aec4c81a6b3eb72b069fddfc186b13400fa9ca90f0e899a819be73c065e8fb5d9152a4ca810a93218043aea1e0100cba93050a99901afc065b0dd9689daea128176ba54a05beb72550a4100954250612a4ca814f9baec95a05ec01af0fd95429045ec5d82ea08601fd3210904ba7b27f4ec1ecafd9b06a324ca810eca8780406f83bb0d0a9cc8cf21aa4ca8100ed81a6a16f1bd53200a864204016d0cba54806ea364ec154a832a0404eab85d93b0432e18a0163c061d87f000a1a7b854a056a0192874b832a042c2ddb656c1b75d93b043f429d4ca017a6ba7d95b04192b1bea6b854a0400cb8328044a0036e0cc13b056fcaed85a040065f431819041427315af3b226c3a43a11dfe4813a00028c84c1065ec1883b6e8e01dba2109041869069b8decdcd19cc86a42c1069d47941a3d26700a83200402ea094108eacdf4de9fc84cc0065d41865069a8ddcdbd18c1a721e2068e81a803e98d41069ec03e90d41061859dc6c04e4dbc19b96e11eb063f47b04fd43fd5395232418e520192362922054b932a042aadf6596814e50edb548041e6d764ca810790cb52180418f2a652109047c53dc0060f0036e4cc1066ad0e46008754204762043c06aa01a079a16e5d2811e60097427047a972109044803fc0067d9ae2a6150e41062940 0x519d7a5e9c193747207a503b2e9a010ecba780418a935fee992e4ac15e2a4b852a043a9d9201dc852190403aa1d01a6ec85a07abf662810fea648040141a3643c5be77c186bc7b01a705ba776065d03b21d20166b7ef3aa325fd9321905197b3f66281001a26068b10e16e9de1ad8189ae002a1d081306a879d6d4196f6677eb3210ecb7480437bc2ef01f6b35b77710c1a290688dad4a2d1f44e82b0d2ee0ecba4804bb88a0075ad41f9fb4422f2300819e9008b9fb0186868ca99468122c01ac81ae4430687a56b0193e76c100254c8c163f6370659c36e192015ac47617600182b6ab5af7697717e73f756b19ab402e1d0810db874804c811ccbfc3b2d920112f1ec0a10cb762804006af10a121e15a46aa0747640da8648051cc3b6992017e01a6572068c8037254c10ca8648041bc182206690197c065e86a4031d910100d7644056829db256c157b1696ef779469061d43b729e01a6b932a05db6e1681ca6d95b04dd8329886010a853280489e14ee42c1007d6eb654e811783a101da419a757f854932b04fe41a763f65787367b006aa819fe468061b9dc1b98eb82ea15201384f19d402a19441067a0196e7262c01d908c16753a570dddca45b86d95b0418fe185a44fc7f94b0dee14ea42c10b853280403ef067d41aa372f4613734225cfc8a067dc1a6f5717a914698bec3b2e1e01))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x10166624e30ea083cc9dc187406581bc0c941a78019853881ae77af22606bc52fdffd4c51dc3e43e81ae554187906dcdfcc19eb401aa1069fc1a7d069dc1a7343e061fdbc4187b3ed009532507f654ca4142e068c4fb551a91230a51254f0dca8429051802ea106011d9214868143fdca85290490ba85380592ea0e81dc853290524400764108050d9060c828176ba83a0772a0ca41001b2206c802e9fc14881ab6191a81b3e066e002618dc10608419f14b206cbcde93a02ea0ca013fd954d93b072a364ec11f96680a9067a9b8004ab62d7eb06194187f4ae06a941aa1069fcf8418a906ec8806acc1ab14fd0e677b0e500ba874051887c5381c91af01abc4bc061e8c473261ebafd9b051cd1d0ebc3bc1c43c43b29d201dca85390533a706737db6ec85a043fad9201001afa06ac01a7e06ddc9321904024c84c1db93219041a7506ea01a77061fc18753b7069bd28588df84183b23a0666fb6b3874c93b0418703f0fd95219051a08dc03b6e54100edc95040364c841bafd98a047ec3194ca014651e10edc8780418e3a85b93b0523622d7d86f83ae9d201ebfd98a05d2a14a812ddb2e1681c6eb85a043b1d920100c764207b3ee9e810fec6480407ae33806990186c06188e901a3c46e1ef2731f14720eca648057947c7b2ff66c1db8521904de03fb29201c85ed3b0693214a81001865 (cond (Nat.blt j 17) 0x5e0b70b300c06de81b30062f81e91cc18b806506aa886a63ee277114f528d7475094a14c84910a1fb9f8100018b73ed11a949d81bb70645232bc67f0a86418043fdfb1498e7def0006ed5484ae99f5e8ca983f99fd494e52f001bb40615202b967c06dd818b40a36a2267061c81ab0076062e91bc5884d7657f4ec10636bb32b32347e06a94f1458de86e1b4cac12750018b114f9c1b730a067f26406cbc183706ec5e4fd2b667906a8c18f10065420041c818b646b0c4f84c418019f232832028cfd9320904a77d272002bc3899d150a9001b6f062b41f19ec9801b2b060cda06f4f9062cc18ed46852412c0b40b56770b82fe64ff42e81a75100254c9c153142806ab91dce711a42ec381f882f02f960ba42a063063aa9ae14e81001b6c062a81e59e08f41b28060c01b018b07747763640bc3220be12b011901b6b06c85fcd4954981ba9593d4ab99c41e19dc8f018354f906b062bc1a7b3bf268191d09d54b9ddc9e85849b19cc2a4032e9c8166c522fecb939042a21ae4ca811270a8621804bf4067226306d9819b6e48424106c841829060bc18e306bec38524b8dc953290654f64ac14402e4c9413fc06aa01aa44602429948601066bcff453f84f80a2c85ed2b049ba93214e81db853290400af07c00ec87405db2e4e810740029d042010c7410804029d91010bf0e163b4ef076 0x106eb4193f0648418753e5065acfe4feaa5d50a4142e06ce01aa65b05ae071b41c2032b6360edb65804a8c73f063d3320e8754804321d52012ab2706236397b72b1068ac3b721201762b62da1b06132d8a8100af04f89b84d07d50cc18eb001bba061a81bf62655220097633055e05081b3f7f97f33f2068f44629001bb806fd14815dc1ba21402a5d5417eb0989c1a61068ec89dfc4ef41af3062cc053c062b81aea32c071841ba053b53a3273f5001865060f58b4cbd4e5ecc0573064c01c3d06df8fa4eacc8c032ea5016235370698dec5db419bd37f3a037e001bf2571538009654504be823b52623bf06afc006fc15bc18ee069d18918b89c8eedfc32ff6628106ba48b48e58ac8dc006ed0ab4036d4dc14aa063bc0366150106ec01b66062b14e82c01ec1aea2f3281bf2065c818fa6f6071c81b2406bf05e05e45f0bd819f2573db32109051a5edc590af831d8860176a854a05ad44ddac6a16ccac10f20eb0085212072e7b4ec1562a8b932a054dc32a08601001be50725312ea6ad068fc1ba7063942d1acc9e029c18eb064949a92801b3d06adc1a6f655008643104fe87f0a8d1402ed956946006ba12bc319486010624a034c2b22b06ad277dba84390432a10601141e831d90601841920b041e5a95db2a0e81066f8401f941c12b9ba85b92b06a0ee4ac10ca853805932a0e81)) (cond (Nat.blt j 19) 0x1638063801c262faebe62c12436a14a010da85380614ae46c14b21791730dc7648045ef1b6a1681dceba7a043b7192010179d7a818b70dba878041bba073b5fe04f01bbc067901be016f5b1f953219054cae46c16e8ba8f95b041c3763974cb53a05576db53a041af573b5e7062bc1a4013606ed819be5e0662334237066d13d9d881bb40739c1bba3272e500dba8104de12fdbde14aa46c174ba53a05d2e14a81532a91b06e1768ec15a5001bb306eb41ce006ebc19b70695ea0660087435041a267ea12e1a41385bb00dba9104036a4dc15b6065c01c606a606e881cb57ae072fd51b10eda3280403b68c8150ee5929cca81a64b93b0403a9cd4100a832205cb8cec03b69d810ed7648047301be62255b406b90c892904f419ea00cba74051a17fc6912d9eb5bafb3f69e810b63108042d94c6013aa3ab0f3da8f95b0400fe063916ac1b7c072bc1ba2066d97c01878a32b91b060cae46c106ef1db6e8e8174cb83a041ab86fe5aa061c8c001b790668525a30eda87804036a0d410f7062f4193b06dd41ca8072a81b7b06dfca98ee1d2ea0e81dbaf98b04036e8cc1ba8d95b057bdd2a14e8174cba3a05932e8e814600edc748044819294ca8157e00da5350449b1bb69681ecfdb7a0449c0574062c04f836a1d20100a7640056f85b4006f859841b6306d941b69281a790e306df55a41bb3 (cond (Nat.blt j 20) 0x11be0695370da8328041d7600da935059a83a41ae0068c01cfc069a9bb0df92b403b6a5410da8718041926068f836a1ca0106cb4feedf68ca8106226073c0da8628041b2d47206a76e768ca810740da721804369d5201065f9aa8193206ad81c7807d00dba3604c86e42c1073fe9f2cca81101c8e356f09a8f7bda75b92b054a87ac3729da01416679452001d677f800954350579002ea15411e3a54b92b0418e70d7621805db6a128176da54a06a12e4ac173b0759570da8218054804880401ce5068cd8cc19836a152015af23d854b32b053f46f8a6a70ed754805d768ca810c75218071f6a16810edc7680418fa668a8cb93a04372a1e01006629658b01baf06d9da062ac183d7a74f55b25761018f9064ba8f93b046c59f9db6a168107a00db90e02a4a00368c860162707291891e9819be072e1e8002a1954178ef2152a4ec1063c82948b058dec8da43b6dda014ed73f06db48c2e368ca8106cb0db56a403e54d41725141ba5864a92b0592e8ca8137442f737b6da32a048b50a48b10a0023746b00a842705cb2086a42c1368002c41c6206fc05080197b42d01ce8628063072ac19336630649c036a190100a865304007198025d954147e6240629419a3001be8067c01bec071f028988d7d419e6066b0192e5f2168714a06f85c81fda068898f8036a1d010da764805db9106fb019fe 0x1641d7217d06ec018a4183b64ca0176906f9ee5be8ec119cc83725960135bfd5809a48060961764ca8140006eac187f075b5adc1a290719529cc36f7bb00d98310418a006288e98a065a94f65b2e8e8196dba3a0765be8ec10ed8548040372588106cac03f72541283f721e0185db32a05fe8601ab419ff070ed1f432e996013647b0069901c62071801a2285cba4a043b61d6010c8521805e94193506c8e58ee82c1321ba0b04dae1f6cca810c87218040067d81bea068f01be0073b9a90fad19cead4d41c3a067e9d72e92810ec8758043721d6013796ef7770edc758071f6e5a81339db9fa3b041868ecfdb8a071fb65a810fec758040073c81d7336500ba63504c99a91a8402ea59c106be01ba84391f200ba835055a83c00177071801a3e070d988c7945e3e548424176da83a042e83bdbc80070f41a3b070cdbf43e8fbd376ba53a05dae14e81eda5329040294c941532a90b05ea1486a42c13ec0cb84180460c19301bb06adae1764ac1006fc59c5a1db2e0e8106c8ee0f64ac1001c31068bd7d06f46f00072f99b9bc01dc806cd10899c42e03b461c192c069901d20069b8e892c41a3406b902e4c8057f0075e449c1b761e006b00da3220485380c1a4926776306cd51e81c819418294d0a57d823b406d0af06e42656d7a57fd06c4f906ee43dc1cc0072f01d59bc2d82dcbf84941b74))))) (cond (Nat.blt j 31) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x13ea1109450a366a0ec865804bc721b68ec136e0719dffc0063f1f80fa018aa3e9001dd08403658c4107e063f8c8323b596816630c85328058805f50a80068e5dd41c3d72d069fc1cbb4fd078c81ae5071adfec1c73071a41aa50679c1aa3079bc1ce14f85ad0ac34f9818f7090d01ec7d80c8ed96a042c01c3d0b1101927ecbfa9b056ac3b2dd60100032e610106c0cb8658042a6e1b68ec10a9001abc071801d6e72400dcb910429436e59601060a028d6cc0321d481072dc1a770029dce5c801a72072b93c01e2507189c981df9ca321090403298d4106080fa4fddbf02981e293ea3af5ad075a002a58dc157a060941d6900a863706a0c842410b9832805c067b83b726201c95da3b05fa01d2806ac01c327a8070d9f981c3e3aa076b86e6592e8ec17e100c9650041d7406fe01bf206fa836e6160106fb43b71960137c062f018a606db8ef7ae7e9ac1071841b4ef4d072a41ca7069a55ccb7e70edc85806172dd28185c964a0402dd09c100dc96104a721ba0b05dec197b0c97218043b65d60197db32a04000c87540418019743c185d80eb1f064063001dae075f41a7f065ec19a156e54cb32a04dc96db3b042f83b71520173c75db32a07176cca81455883b148601521f2596817f6617d5fe006bf068c41c6d4af7e700ba9810419ea7701a64df88032ea10106eed2dc32e4ca01374 0x41dea06dd81b3806e898c59981a3a563470962ba1b055e0399fa41bb3078c5b078a4187b7f7380071c81dee96db93a0403658d41063ca4cb6c6c17b4070fc1b33932b10b041d6a001e7242a1aa071b41825076fc1879075f41d79071d41a2d076c41dfd071ec1df7777075cc1d75075dc1e74067fcdb402a4c8810688036e4ca010095321058f1ebd89403ea4d41eb9fa3b05dd01dbe076e01b2c625072b81a2e0eb965804182356c16c0ba078948dc1dfd7eb0ed87480418e253d22d22e087540804182f06196552842c1070d8b460963da1b052e5518c4281549620a0460edc958041be4069828c72c2c1061bdd7728e81fba620905eb407ae2889613258a8101ec01930fba6219041869068e41b488803724cc184c932a040078ec1e6d76842d06443b7600ea42e0653f3061a818640e977b5f1762076b81dac076981afa06ad01a6e067066072801cf0072a01a16fc18305320065437041a01e660a3068d41a41881c7100964310725b68ec1c94da3b041cb66de98a00cb870041863064e61ee4ca8118306498fd41cf05ed067d8fbc1f418b447887cb54a054981ce3466001da87fe0ed9728043a1c86013f6001c67965da3b050f42901dc7fd484006985df41c6573506a9c1ce3525078e81aed071cc182306ab41d7f060b4b949073ac1c7d1f15e642f0638d6f8fd13e0fb529019313e8) (cond (Nat.blt j 24) 0x43e9d920106685afc1981e2156b5ff1c8081deb074dc1d33060a5f94aac1ce32a9541c35006060942e41df8070804dba9109041c3346c06006ba431d9020100800fdba5076e8c8641065ec2d0dcc9077cd51401fc0eb7648055bc1e33ebfda7a05ad418207203a926f01fe7f68c86410af36e6b40fda74804f843f6a1e016ab071828cb646c1077a6ddbb4ec10ddaa14e817be2312395ac17a064ac00a93684697f2065e81bac7f5077a01bf06b800a5322057d4de002e94d4132a910a041caf7b145ebc03fadd0115db2e9681060fd09dbb4d96a1764ec100fd93304037937a27637c01fa4197106e8c1be707bc83eea1e0100fba7405dbee8e810fba6480418372690fb7648043dd9020126a76cba3a0592a14e8143864a910a04dbda981ca026c367c6ed95a04dc400c1bec065f88e0036e8c01001ead465061981cc1db206ee81db407b9c028c854107ab87901deb072bc1ca7954fa3b041a66060f81cb8681eaf541e2000db9760436dd920100b76370507ba06dc4193f064e419377b70649419310638c036ea541ba932190402e1cc810739889c7a8d907bc03ea4c01070841bef060b4182b060bc19a10609c7b0029cc881fb932190403ea0dc100da7330418f9c6db93a0403ee0cc11be00eda74043194c6010c63108069dae0ec17f55a97ff1bd1e7001da0068d01d7c7b962f7a0 (cond (Nat.blt j 25) 0x10fa7548043e6152010600758c3b6ea60107a881eb6e98864106dcc8101d7d075ec1b2106bf41d6b0759c3b2612016fe17aec9fa6b05de40079f81b70079a81c2206c901c6073007ad0186a6fb065d01b7a07990445053e063f925fd50325d5201061a03dc1ef73254b23ae5e8112258006db41c3d72d07ac41e670619dbe01b77079841e63187206cdc074fc1bf324a2d6bddb50e8c7af06dac0079e81b6c070f1cb01eb00799818666f7079881c6806dd81e6000d9855058e18f4036a604100da755041af727b3f6a681543b259601074e77258864106fb32ff6a68154b962a05d2e58a815a57634300ecb84805e901b60001e6f06d841c3172107a941e3b060edbb01b6b0fec9880725bb4ec1136e5886415fb0e66eaebfda9a05d940078d81bee06bc01d72078c01e3274c962a043bc3fb1d2010fec848071fb69a81c8eda7a0418302ed0019f8073d01f28cac42c103b3f6a281ecbfdab04fe81930001ea57ed3a97fa001dcb6c3a41e2807cec1e2a07c8c1e722018630fda98804e9cff4900da953076a4c864107d231a6d953a0592a54e810fda6480400608c1e6d06ccdad003b6a5014f2001b95eda321905107be52c42fc1dfc07cbc1dfe07098182b07af01eba072a81bfc060a0df81d03e99420173d481d41c6fa86d95b068f5d4a81074cc192f07ba09e01c73065cc1d003e9cd41 0x1064c4d8c984d94d90cc0d9de9418e56e34660f6832910b044801d7e001eb34334a943d072c5fcc18bd068fc1a65070841c77063801cbb07f981eb1068dc032ea5411ae64cb93a069f2e4e814690bb67363b0065402041a3777566932e46b1060cb8538056b1dfa152442c143e075dc3e40073910e432e44201075d405fc5fb33846a460005a81fa461da01cfd192065941ea707aac1c63072b41b656c3a615201081c360c1a26001ef316807aa418a973a06ee42a82e86a19b04dc1ebd73b0730dedc016707aa01c6006d881e78071f9db81ef2062a1ce41ea4072a81bb807e855765073e833d60a90b907a881c3407680806707d068087d01ebc07a075f01d6c001ef116607a9c18a77380b806edc19819c1bbb07cb41fa051d901cf900ed63504d0600b2a32b21b0402e8c8c11e00edba58041ce900db325040666075ec1bb10eda9580419c1a0300c8740045000321d1011371be0660ff12d075c44b81d6100ba103040070cc1db7069068064cc1a8cdc187a001e74079d81e7a00d9632041da906cb41b2906cac1bc1f3d07cec1d7700b984005ccc18b107abb2e7b5ac1711a81b7d0ecb548041b7a7be004d01e6f079c41e7507db81f705260649c38803698c410a5075a32db1b05cc01a61073941a81921069062b1c881c69070ac1ba3065f41c757390798c1b2d00fa76504021d5001))) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x698b2c6c1c8db97a04372996011ac064dc6a0007c881fed1aefba32090436e99601c7dba6a0419f337dfa65429043721d20137d065fc193b006ac72fd07f9418ea06790036e6181077ac1f2307da41ee9073c418f607e941ce7072b41c2f069ec1a75063cc1a35069841a6d13e060a436e1ce013653284a232d074e81d6000dc876041a371606eb064de9f1d4a8100da73504ca19c05901a39069b4193b47606594caded4cb4c8c01a507b901cec0f77a3074e1c063fc1fa2063b91903e43a41dfc07ec41d3c3d0361068f03073f0192836800dba320401a30f50f86818fd063b81fa0462063b03dc39c1dfa07ebc1d3a13b07b881cea7a1074d8d38cfc1a3a401f7e073801822074d1b98029d4901a3d952a041a6c069c81ca407fb58c53e47069a159002e9cd414a87ec6e278d8e9fb65681074d01daa07bca9fb2ce8106eb41baf7a832a760a058f5ea1baa92e14e817ab012063d41a6662b07de05ed0e83b418e40ef0bf07ae92c01cb87fa0639c2f41eb807fac1ce2063e98b1e803b83a54ed7a4467d061a1f901cf6067f0c9c036a1541327328da532190419fc060bd3d54d19e41ce6001f310ea0e40e51780ed3c18f20638c1f75437063843b02f01def07e901d2f13007adc1cbf776074ae8f5cca8100ed73504cc81a2d0c1bad0699c1bff071e41fb006449e43107acc1fe6 0x5b065e01aef060b402150d414bc06ba01ca207cd0286707cf01d6407d881d74066b81a6a3a30db8548041fb93a576cb53a06932d4e81eb8f95b04ed4de06df73ae1e817fd0edca4805b872b6e1e8101448196f4b407cd14a8024c8541074c41873064f41abf06b941f310a1901f2907c941e75079cc1e71079bc1e6d00932050418ef06ae81c7206ad8196206aa818fe077981dee00cba70047dc1f69070a4f8c1d7506dcd4dd4f00321d08100ca74205d3254e8100cb74005d2e8ca8106cc1bbc5a8574a532a05fed4ca442c13b974b853a041df50a036d02e9764ec1ca5d93b059e1d3294a81074f694ae46c1001eff07c841f25064941f69072f41c35070c4186f7b56377e106efc282a06acc025d50016ef0649c1fe6078881e20070a02b41c26065b03a59a8ce5ed819fa7bd072a8007ff07881f2307bfc1efd0a0c82bde33400fda32041f3a077f81df607ca81bb6fea32190403a98d41066f15064e5ebc192007da81cf6072e01c2c00ea981041d2107e95ebdec1f941eef078ec1bb90af0a0907f8028c81410750ea8548041a792ec17b6e8c241074c05f8206fc01962268264001df76f407ea41c272231bd1b40e720eacedc1a69072ec31d4ca01001df56f207e9c1bad07cc41f7d077b41ff420196300fba3204196e5e80ea1a7076f01a68067d0282d962db1b04ecc69ee9950241) (cond (Nat.blt j 29) 0x41df9077b5e06ed41bafa6b832a069b2d4a810f4201e71001fae438eafdc7a055ce9bb6d681a6ed95a041de706ebc1ba974cb52a0692e0ca81b52d91b043b41e6a001fc1f419ba0758c27294ff07ed56941afb07dfd5d41b2b06b8d7ed6f01dad065c55c01df353c00ec41ac1bb807e07c066e53f81b2a06cc0283a0a0f01f7e076981fa00a2cc1f76076c8f90186e06106306206ab81801fa66ef5b769db614e8100db857041aaedb5321904c3b61418a8066ac1881fbf00dca7705be0194cb01abe5b76fba4cb82a072fb65681071a87201e62001dc1d419b20a0d53dc1b236e85b007dfc2833075d418b7077a41f6f0a2881f77075fd4c0688907e941883b729a01779a4c752a04b0bbc7ed95a041de406ae096f5a6cb82a041c65648210a06e0b646c1078ec0065e8fe41af8060d86a1b88fc8ff85fdcccc841ab2001f6f075dd4a01bc1b419aa06bedb813bd5941ab906aec1d6d07d9c287a066bdbe9dfb2bb61e8152c57c00a65240429884201076f2931d8a8152cecfd97a054ec376d060b42c17af6e3e56c13ff001ab4067c8036e9d41ba4d93b0579d4f4182a6e47640018c19a006bc5ad93941ab107cf4287007d941d6db8d764a04f8402e150011e2069dd7e8182900db7510419a2a4b753a0419eb764766bad753a040301b793a53727c0294c8c100da534041a6d07cfc2872 (cond (Nat.blt j 30) 0x1073981a3e078c10c4282c5ec428067855fc406dd1dddfec2e03729920106db5de41ce342a57d0b65aec85d93b0400a0a436e9d20157e427c6db85a055f909d6850a50a800a1803983901a21566076a81a419ba06cb9dc15dc1ffc5ec06d88fe419f343a0b30a2d41e3e1be07bd15881fe65bc0b40779019260a4c419f206541080419ef074bc1ded07f8da06db418ab7377eb3402e9cd8128e981aa8066c08c0f066b82e803fa5d010668485b400fda9505dbf6568100fdb95047bc03edd8c1660063908815871dba4ec162200fec74041a395a24ee0019e6074881be006f902d9dfdce87e91a18f47f40075fdd95f85fa419e5077fc1bbf77e7ec63464a832a04312707a9000b7067d14e41d2707ee41de107edcf9c2b96e818b76e87a563a737001d7c066b01b2056906d901cfe074881de000da834041a2d0eda748042b02c0419ed5cd18dd4bdb95189d2e94a811f6a52d91b051a40073f4032dd8011f052b068b80076e55a95ac300ecb74056c41bb87ef03b2fe62c1061cd5a9cb118d49e953646c1068a589400a0982b02a819e706ce1bf41fb4075c0f7367ba1a407ae94a02868076a818ec077f94b01fac5a207a06be01cf2076d01fa407ea819ec7375757bb068d9ef5ec9ebdeb692d4ca8106bc5ca58b1aeb2bb6de815a9568065fd6e01d5631ce019fe1419ba5630605f1fb6d681 0x11c28e307cf480648028e70769c1fe5078d41f7706ef5980021509412c1920066c6152e4ec106fed8d9780ff10a1daa0ca81c7db85a050a84c10901aa742275db93a04d981ea43f10028a1067a400a1f968000a1fc025d8dc100287d0a1ed40679428b907ccd5f418f60759ddcc1a731828270a0cd4e01de54c19b47ab5b2075ad3c028bf068ad1981ba7075f41fbb07ec57dc1a64b9321090418f642c06fcbae3e4ec106cb428e8258a98b432d1881b73641e7d3802190941065d41ef05b11800a1e428774019e10a2d41f2f579063c81d63069bc36e0ca0106ea3ecc842413e600fb835041e78069f81b724770002e4c8410c006e8c1cef0e106ded0dc00a2fd932cca816204386233d0d9892152e4ac1069a850ca8548057e15c9a001d38076d97d97e59a01a68ca8db5b057d98869b6cca816215ff0609800a2b419f943406dd41f27075ac1f3b074d4efc1c29070841bb507cc41f3706ddc1c2d7615ec0698400ee07fb81fe6077d83b01a29067ec28aa077b01db2074f01d3406e801b7a067e15b81b3a064b81e600bb070a030a0a01b6626300db984041b7146a43242d5a712706cf41a3d0794300b806d842e55f9de10cc18bd06dd48941a6d435003b03a81a2756c07fb17882e81dea064b019f606de01d32076c019f9077d01fe407fa828225765f206da01bd5f5dd8707fc81e24579)))) (cond (Nat.blt j 36) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x100ca760051cc196a07506adc2981a27069f92e42930077c0282e079f81fe0076e9ffc329d52010eca76804329d8a010ca7218041efea75b93b041d270ca6408045dd8841bbe46c06b903b69da01062a01c631def818aedb8f93b05ba1bc7b3f6ea81854d93b043fb1da01c7ed85a04007a070e41ee5a7db32a050c40181bed07e9c1e01dc19f80a4841de107ffc1e6f06fc41dab0778c1d61074f41ab5071d5f8803721d017f30dc754804190193975cb93a051b9b941be2ba7f95b050bc1aa70028fe069a92941be60737028f807dc9d064d41da659ec8286647c101d384a206f90371d8a010739d8060064d50fd188372a1a0106a900741e7f0a5fdebc286f5744c1da706f52c0699d2899a12531067803073950c14c01bb576ca84a041dbe078a90c94d02976535001a654a007685eb41aad4048402ea15c1076d81ff40a1b15c4032a1c015eb3d952d32952ccac1663076881a949c19bb079e8297a07e9002550c4106a067a98064b57a803e50d41462070a0cac1cee06fb9536cca8106e8d0a039d8860107e901eb276db84a050a1dbb5528100b8427041b61070ae086e42c14b9a8d532a054a000612828e607d80b0648c1d7406a813060067841a3847306ee943f9541eac06ac81ba606df03b5d8a01322072d5780e00c079b8296e075c9df81a7e0a1b036e9da0179d066f81a35470 0x5d32cca81064b8283c0a7d81868a64d32b0406ed72f001e2f07ffc1f55070ec1dfd5a20a5bc286d07af41df90a5c428f306fdc1c6f072e41b250a0c44cc28270a09430a3dc28f57f14bd731066ac9064ac021909c107e900077dc28f106c8c1cb7077ed6801bf506b8420a69c807e840070e01e7406a901dfa57f06fe01bfc060e82b0296807f882b4296c078b0286a07ae8296e064a0031d88810a7bc1fa10639699318ac1064a42c41f6800ea6440403e991016ad00865470419651291818bd729001e6e069f81df457906fc8032e9801072bc4881def0a3a41afb070c41bf5060cc294296107eec298296507894286307acc1f69066843a9882010fa6208052c44969bfa56810ce728a6c754a05f8c2833062dc19206a6001caa203a9c8601077a428e306bd41be7077fc1fef726064f41be972106185ab7d832a069fb61681071dc0077f01fec0b206a0b306b8c03650d41065d5b0600709c1de956e06fac1e63068c8182907b0a4dc1fb107c065d01f65cc842410a4e8283807aa01c2a07790293c6ac2d1f4338a0a5d01ca407dba9ee0ca8138006099aa85a329f652c106ab01aed6b400a754005bf418bb6f507cd31d764ec1062bc3b1d52016a7a6b732a043c01c7f071f4c6ff7b5775071b5be4e12a52d6fd0eca5480400a807085db81f650710a4b41fa7072065a9bf11581bfd) (cond (Nat.blt j 34) 0x1401df01290f20a6b828280f3067ac29b2079c828b007c80286206c801e3c079801eba1f60a7dc29ec075f83bc1d3007f981b39067b01a3406aa57969db64ec176e076b418b8073e5dae8ca814fe1630a4d8706e801c3a06dab6a3e4ec1066b419b807b068a01f15c800a6b81e6e0a2b01efc201b2106bfcc077b04943b829aa0a0903bc19e70a0f81afc078e01e3c1f20a0d032e9da0106cc802e9d881074a81b6c72463b0a7993e81aa306ccc19e607f802932076a31db64ec1081b7b070d41b65066a428c192800182c0ecb7680418ab76ffecba99052c41ac7d42901ce0073895d4294cac28dc88006be050779429a70799c28a507bd41af5078d41e390fe66c071cc6941b670a0b41d25069f96e9b91dbc32e98a010fcba6805ab9db0029d8881062d01d70060981b2b76a001e310f95b60a8071bc2075bdaf4193f0a89c00a2078c03e16d41e323f06ec071899e029c1c6e07aa83e41a79061c028f80e20a5f81ff80e3066ec3901a41e620a2801c720a6901b2966f066f3a4c8424100e9535041945bc03b729011ae071941dc032e90810a3f01f3040183f061c03bcf060cc1cb407d8029ab4ad00db322069b2cca810eda62804806bbc5075dddb6cca810f5b85f93b069b21528106d80286a53907b900064ccd0a7ec18f100c642505bac031d918106ab8283b012dd5a9db2cca81 (cond (Nat.blt j 35) 0x10a9e000a0b41e37281b6e0a5fc8cc1b3507a9c28e3064965968cac10a7b03b2d9601066c81eeb0a1c41da9164070841bfd0ecb72805c9402e1c881066dc19be0608c28b900584506da41fb6321760b048b41da5078fc1ee70ecb858050981e32069d81a7a06ca81a607f207588bb7f698c241004f48a81b3712606cd029e20a0f049c19ff06437f1440688110c18ed6a7675a8d953a0400c1ea40a1d13e01cee0a1c01d66781881e720a7984ec8a01ba4072b8192d6ee0a181cec1d3a768062a419fc00207a8c28734f7073b4286f0759428b7741841b31079c429e513a6fd73b767063a9bb419fb072b418a80a0fc1d3901506007a8828e006cc01cb8079c17d426fc73a73b0a2d818e95fa5b401f0a7841ea10a2fc1f2f6c1b3400a7651041e6e5f3064a84dc1ab73c29324c1b601200a6f02836121067e4287006cb81cb606d9c19fa530281ba077d5b26ea77b064d45ac036e95411fd0a98c28b3068a83294ca015f576cb54a057d5db2e9281074b3b2fe56c19854209042d45d01b3600a420205e9832e88201073c8193c007ec1b2854dc04b819f1081b3e0a6e41ca7077d4186c079957a9cd0283106ab8606c9418be141c3d6fd0c0079d828b406c901cac4b75a3073b800688c1e750a19429b72fe33826106a9e95364ec1069bdcfc28a800206c844a81e3706e8c1ab1068fc0141b23 0x429b91a67a8060d019700aadc19f5077cc61c1b7a064f48072bc1879070d4500cba33042064f41c3e07be82f81a267e006ea0a001a01bac07b942921079d41c650a1ac2f72ebb4ec107f9000a5fc1981baa07b8c28ff065b372990a41060bc9b81b777a30aac83a14860100e8754041c2e0a6e019ed06dcc1872079f81961072a13991fc29b2067b819363029f807c9828ac081a2a261551f81e70064f42866001881ba607afc28fb077ac28b3079f45f89ac2aa71c19360b97218041c3607bc82d819fe7b806e83b2bf4ec1a64fd3b04c825f28ca810ec97580400a3b42aa10a5ec1e6d701ba007ae428f5265079a41c39b97d64b065ee8ca810a0f7f6990a4107da11e4ce41bf832b00985806df01b6a060b029ed078dc297307ad428f107bec28a10a69c5d0297b0a194283f0a0dc29e70a0ec182d076f4187307b8403b6e9413f7064c4361486014b907b9c28f70a3d55b6172d9281070c01eb685db64a051be1725d281066f81ee2067ac19260a9e036e5d601472076b40441b75079b0192f06cf01eae0a3a8192c0a9841ef40a1e81e6a0a6808e8182506d8c30a3c0186c571064d019f300eda9604076d7f60a9f01b3f00e06dc8506ce02831078ec29a323706ce41eab0a39c19291829f11c1daf0a5f45a90c5cb029e9066fc19e60648428e100874200419b8008754604021508c1))) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x1066942aba0a3dc798283907cf654e982c1078b261698ec1067e48614c281002981bea07c8c28f70a4fc1a600a8dc1fa70a7d478800c841412ae6784019b30a8d028b40a2b81e2a061e818e04429660a5901f26068c019783c1bb7066ac1c14a00299094100d87540539c1cb200ba655076e990a41a64b32b07ee990a41ba6210904cf3b6cc824107ff06b01bf20076212041f2ba64db3b069932cec14bb0eda658041c7e075a81be897da32a050e12e01c69001dc1a3166a0a29832ea5601077ec9fc19a400ba631042a2406ee41df607ab01eae07ce06c46065e8032614010a1cc1ca707c8c29e50719c1c7f0619c3726160106fa01901be4fba6309041f234ac061841c714f90029ac1820a1c12a01e780729000a8b42a2b0a89c6b01c01bb40a0841b41eab0a6fc29af07a941ea1065d43b261601079f019eb081ac1a2c07c801ffc077c81dae066fc19e00678400a8941b81bb207a941be1061ec29b307a8c19730a8b41f310a2dc9dc1def1aa071c41c670718c1c6d071bc18610a2a53d4183a060f42829009630304006c06ec01b7707ba429250659c2a7c07a8c1ea507cbc1ffd0a6ec6a09d41860541bbf0c292b062a41e310629c1d25067fc2875065bc19620a3fc1e79741a337019fd062bc18b3062901efdb7da65a0404c9cc1a81bae06df029a307a9419680a6fc1ee70a48c19f4 (cond (Nat.blt j 38) 0x402429b20080a6d401c29b60060a6dc01429b80040a6e400c29ee0020acbc02e80bf0708c2a34102ae700a93210402a58941002f01c200a8c4b941be707ce42975066dc2d01a6607bcc1ef70a8ac7e1706c0a99418fe07bc41c2f06d06fb830a3ac28e50a2fc28bd066a93841aff063d803b2e941066c14f8297c0a5e93d81f3c067853dc1a66066b819af07407a2b90110a3bcb8c2e81bfe541a82a6306b06fb01ef1070b41ef5063f01be507cdc2973066d42aea0a49c1fa10a8bc2c81a6407df42923078ec2a291f607b9c3072f41cb3072bc2c41a7706adc18bc0cb8528041a6d063a018ec0a5e0007b94f0a3b4b842e01bfc4c1a02a6106906fa829f10a8b41f350a5c41a6206f8c19b3078e41ef30a89c7d01be207da41be1069d41be50ab07b9c2d803b2e10106fd83b214a01292a81d84063ac1a61066a57d83ae5d6010a5d019bb0a7063913c41c44a81a7cb9eca6a04182b07307506c002cc1bf706ef4a0a3a0e0a7b01eee0a888af02c818e7dca630904df01c7dfeca30906df28ca810730741419a3069dc1a3b00b75200429620abf2152d4ac10a3002b41bf106ee01f2a0a59819a80aaf41bb70668c40a388ad88742a36781bbf0a7b01ee807dc029fc1e90abc8187c069d02b01fcddc296c0ec9748057b3725d4e41005682a336c1ebf0aa06fb81ee5063b01bb507c9c2963 0x428eb076ac28775fa0c25f93b1001981ac1a41841edf0a10790750a1dae1364ec15fe0628019e8067902b27da532090694f64ac16210a2c57f81f2b001c419da060b41a7306dc81f2a7b55fcfdb85290428afeafdb7a04b801830001981c81901de9479066cdbbc078185b077641d9606506806c06d7c18d35c1a3f066f818e11b623766932506f9c1b6a0c1f380a1c08e1fdc032e1501067b5fe51a9a881f2d6a0279072d41cb1201de72419b10dbac44a0069a52ac51828fb1c07c1d14601d5906306606a06b741851548d41be53231b40ab881de2077819f9fe11a5cf4de01f2c07c901cae6a167f076c81cb477a26b278072c07077988066c031d842016e90063100051f41a664a8c6edb5a0432d4c6010a3dad4f64ac10019419e30699cabdfd8006071f06468a401b41cb3076fdda948681066a1b891dd289bac28640a3c84fee9764ac1062b4041630745906171aa0036a5d0100dba93071b6a56810a9ac292766c676076d42a37076e59c5fad9b59cd9d00153075e0021676200e7003194d0100c6c1b6400b6c1a3200a06306ecc02c2ab300b38d7fe00a301d7300a0a780028707d9c0241c2e008076bc01c1db400607f940142abe004070b001470dbb40201c29007070dc02029ab00b078d00281fab00907eb80201faf00707ec001828ad00907ef803029af00b0a6c002829b1)) (cond (Nat.blt j 40) 0x10b70a90a50b00ac0b106107ea41fe76f4078d470acd41e33078c5bbc18697ae3e9073fcce9bc8dec1e23c6db83a041a39060ec292c0a1f02830078d8700cb93405394c0cb32180418b300b832704b63827c6d8e5e901db9a8db52a0400ab0a60aa0ac0b10b60a70b90b00a00bb07e8dbb81e2f07f841a26582ae30ab841fa1062bc183b2818360a49c2877853b92b0502018ac0c864180418ae073f46068c9fc4dcccc9515fbc029d048107de83b69060128ba4db53a041db2001f6706efc28ef4800a70b30a5062b12e818ad0709400a307e07f0a20b90a70a60a40ae0b20ba0a8078381833c86d95b04321886010086421041f786e36742818a84b6062a41c217a177c7ef7f577d77f7a20c8321805fd7e54c8241532b90b041da9c8db53a04006b0b00700a707f0aacc28f707dc4962700b5325041da60abdb1b6d4e8164cb52a05ae400a20730ae0670ac0a500cb872041826067fc1aa306e841ba236007d881c232ff1b20a4c019fba6c853a0418782321764ac17e3521b90b057fc7075fe9b6d4e81001d01b41c01981f02a02981fc1c81a6e067b418f00678018a800db85505ec419ef181b7c5cb06ff41f34067d76d48424162800b83230402d4c9c10a2de9b2d4e812f3001d819c1a81c81ac1b01881e81f028019960a2060066e818a2067982b29069a019e74a12418ad068b01a29 (cond (Nat.blt j 41) 0x4191f481c7b063065d41a23741ab71d126a341fe807ee82960101a6606cd41e7ca74b83b05db01a7e0bc060ecda9b00feca4041f32063802a4dbc2e800e80f00f60f50ea0ee1240fb0f30e20f21280e70f412a1260fe0fa0f91220e406f94282f078d4032e19c10acc01d625ec00cba9105f7828b5601ab200ba84304b2640a3f0707ed0024840c10a6dc2939006541205ce01d6207bc802ea0cc1065b16071c81af100dba77041afb64a321a0572c2d5de8cec00f50e70ed0e30fa060fc1bf67e79854109041e6f525068e76e950a413a100a5412044002f42ec3ec38c39c3a43883d83c43d4d0659419f30638c2ba43c1c6b98532090428f106dc4197a248068d4df832e9060100a8412044060e1f81068c82817e05290a5f2e8f64ac1003d42aec07e90800921050400e10e90b30ec06da81973067ac1e64064ec1be906fa82941faa07ec0297806090290407307bf000b90b10be0e00b20eb067a818ba064c1506b841faf068b41e63a7b864a0428c182207df9d2d486810a4941ef90a1070003842e82f42bc1d340a2a81be206f8c00ee0b60ba0ad0ae0bc0e006af40214c941070f772a482410a5c41be006efc02a15081074c0192c06b9428192948681002fc28c1bb2068c01bb006ac000e20e60be0a266306ecc1a2f06ebc1aaf001c419ae0800e60a10e80e00a60b40bc0bd0a20ad 0x400840c18780042c1ff2004502821005139064d00144956f00184dc39d9060100712d07ab001c4c003b6610100512a128073c40144ec49aea4842410050fb0a4c80183e8292f0090f900a93250401c48002ea4cc10050e900da9330400c3cc3f2ea4c82410021400e80f50f00ff0f812b0fd0f612e12c0fc0fa0ed1240a7c418f8064d0292706fd81bf7075ac2835078ec28bf3ef06000b8642041bf9367062f018bb071f418af079f9dbc1d26062fcdc818e4374a6ecb5a041c21003ac3a84904844a44a03e43d43c43dc4ac3cc3b43d83f039449c3f43f81942b345f00a0c81e3806fa0d9c28ba141d661829240a4881efa))))))

theorem ok : empty (outer blk 42 700 43 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 42 700 43 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1435 : CC8.value h 1435 = h 5 9 11 := CC8.value_turn h 5 9 11
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566, v3567]
      cases h 2 3 6 <;> cases h 13 14 15 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566]
      cases h 2 3 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1435]
      cases h 5 9 11 <;> cases h 1 2 4 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 5 9 11 <;> cases h 1 2 4 <;> decide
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
