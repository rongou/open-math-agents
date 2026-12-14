import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,true)],[(3567,true)],[(292,true)],[(871,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x421908601005801d908601004f831508601004f02d508601004e825508601004e021508601004d81d508601004d019508601003d03f41d8c8601003c83ec1d8c8201003e41d8c4201004ac1d0c42010039c1d884201004a031084201004982908420100490250842010048821084201004801d084201003f819084201003f01508420101500fedc40404c03fb6d8101100fedb40403003b72d4100a00edcb30402c03fb690100600dcba7040100372e54100000027c100dcb9304000000cf0403fb6101001ac02e61c41001a402a61d410019c02a61cc101300d9863040440366184100f00c98610403402e6184100b00a98650402402a618c100700a9861040300321d94100a00a87650402130098765040191009876304010021d954100000003c10087653040280261d1c1008009873704006a00876300400680076535040000001f040261c9c101500876200404c01d949c101100765250403c01d9094100d007642004034021cc90100e00e6322040300298c90100a00a6322040200258c8010063c01d8c9010043401d8c8810000002fc10065321040780210c90101c0074324040680150c9010000003bc100763140404c0190c5010120084212040400210840100e00742120403001d0840100a006421204020019084010060054212040100150840100000037c100000af04010c8581 0x40167e532109040165b53210904016395321090401ad0fedca80401ab0fedba80401a90fedc980401a70fedb980401a50feda980401a30fedc880401a10fedb8804017f0feda8804017d0fed98804017b0fedc780401790fedb780401770feda780401750fed8780401730fedb680401710fed96804016f0fedc5804016d0fedb5804016b0fed8580401690fedc480401670fedb480401650feda480401630fed9480401610fed84804013f0fed7480401e10cb73280401bf0ba73280401bd0d973280401bb0b973280401b90a973280401b70b873280401b80cb63280401b60ea63280401b40da63280401b20ca63280401b00ba63280401ae0c963280401ac0b963280401aa0d863280401a80c863280401a60b863280401a40a863280401a21ab0f763280401a01a90e7632804017e1a70d7632804017c1a50c7632804017a1a30b763280401781a10a763280401b50c743280401b30a743280401b107643280401ad0b943180401ab0c743180401a90b743180401a70a743180401a50a643180401a308643180401a1076431804017f075431804017d065431804017c0cb421804017a0d942180401780c942180401760d842180401740c842180401720b842180401700a8421804016e098421804016c0c7421804016a0b742180401680a7421804016608742180401640a64218040162) (cond (Nat.blt j 3) 0x6e61d964100b9bb72e5241007d4b9372dd924100c98cc6a61d924100cbea61d524100beea619524100c80cae61d9524100aebb72e8e4100ae3b72e4e4100adb72ea4e4100ad3b72d8e4100acb72e98e4100ac3b72d4e4100abb72e54e4100beea61d4e4100aabb72d0e4100aa372e90e4100a9b72e10e4100b86a6190e4100a8bb72e8a4100a83b72e4a41009fbb72d4a4100baea61d4a4100ba6a61d0a4100ad6a6190a4100ace61950a41009d3b72e8641009cbb72e464100ad0afea61d8641009bbb72d464100aeea61d0641009abb72cc64100a96a618c64100ad6a61c864100993b72e82410098bb72e424100983b72d8241008fb72e98241008f3b72d4241008eb72e5424100a9ea61d4241008dbb72cc241009c6a618c241008cb72e88241007a7facc82410079fb6cc8241007948b372cc82410078ffa8c824100787b68c8241006ffae8c8241006f7fa4c8241006efb64c8241006e7ae4c8241006deea4c8241006d6a60c8241006cff94c8241006c7b54c8241006bfa54c8241006b6e54c8241006ae614c8241007c3b72c4241008ae618c4241008ee61c842410089e61884241005fff8c84241005f7b4c84241005efacc84241005e7e8c84241005dfa8c84241005d6e8c84241005cfe4c84241005c7a4c84241005bee4c84241005b6a4c84241005ae60c84241005a7d4c84241 0x1435869532a0404bf465879432a0404bd431869432a04047c748632a04047a548632a0404784a1547632a04043b987a31b040427862951b040437879531a040435879621a040433879521a0404aa431879421a040473527631a040375321ba0b040373321b90b040371321b50b040371a32b10b04036f932b10b04036d32a530a0403ef863950b040367321950b040367329520a040365329510a04043d517630a04043b217630a0403a6edcba990403a4edcba690403a2edcb8690402b13a0edcb7690402b1edca7690402afedba7690402ad37adcba7690403b7edc97690403b5edb97690403b3374dcb97690403b6edc87690403b4edb87690403b236edcb87690403b0eda87690403aeeba87690403acdba87690403aa3b5ed987690403a83b3dc987690403a63b1eb987690403a43afdb987690403a23adea987690403a03abda9876904037e3a9ba98769040338edcb959040336dcba959040334edcb659040332dcba659040330dcb965904032edcb865904023bedc765904023bedb7659040239328dcb7659040239eda7659040237dca7659040235dba765904033feb9765904033dba97659040360ed8765904033eec8765904033cdc8765904033aeb87659040338db87659040336da87659040334ba8765904033233de98765904033033bd98765904032e339c98765904032c337)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1461b76d95b040461a76d95b04043976dca5a04043776dc95a04043576db95a04043376da95a04043176dc85a04042f76da85a040433a76cb5b040562876cb5b04042b76cba5a04042976cb95a04042776ca95a04042576cb85a040427a76b95b040536876b95b040534876a95b04053d987a65b0403ff76a985a04052e539876985b0404e8dcbea4b0404e6dcbe54b0403f176da84a0404e2cbd984a0404e0cbda74a0404becbd974a0403e976d854a0404fe876cb4b0403e776cb94a0403e576cb84a0403e376ca84a0403e176cb54a0403bf76ca54a0404fd987a64b0404f0876a54b0403bd76a854a0404ec4f7876954b0404ea768754a0404a4dcbfe3b0404a2dcbea3b0404a0dcbe93b04047edcbe53b0404b9986e53b0404e9987da3b040478cb9d53b0404b3986b53b0404e3987a63b0404e1874953b0404ad864953b0404f846ecbd632a0404f6b8d632a0404f4b7d632a0404f2c4d632a0404f0b4d632a0404eea8b632a0404ec97b632a0404ea75b632a0404e874b632a0404ab987a62b0404a9987a32b0404e298a632a0404e087a632a0404be86a632a0404bc95a632a0404ba94a632a0404b884a632a0404b674a632a040479874952b040465864952b040475874932b040461864932b0404ac471879632a0404aa859632a0404a8849632a0404a6749632a040469879532a040 0x45d88a82e1d52010b87218049d0ae98b80660dcbfeab040661cbfedaa04063cdcbfe9b04063dcbfed9a040638dcbea9b040639cbfed8a040637cafed8a040632dcbe98b040630cbad98b040631cbfed7a04053bdc7fe6b04053bcb7fe6b04062b66c87fed6a04066a87fea6a040533dc7eb6b040661d97eb6b040664d87eb6b0405fedcbea6b04052bdc7ea6b04052bdb7ea6b040637d97ea6b04063ad87ea6b040638b87ea6b040636661987ea6b0404ffc7eb96a040632c87db6b04063063b987db6b0405eacb9da6b0405e8cb8da6b0404f75e6cb7da6b040623c97da6b040626c87da6b040624b87da6b04062262d987da6b0404ed5bccb7d86b0404edba7d86b0405fcb87d86b0405fa87dca6a0404e3c7dba6a0405f687dba6a0405f487dc96a0404bdc7db96a0404bfa7db96a0405ee87db96a0404b7c7da96a0404b7b7da96a0404b3c7da86a0405e65f1987cb6b0405e45ef987ca6b0405bb98cba6a0405e087cba6a0404ada7cb96a0405bc87cb96a0405ba87ca96a0405b85e3987ba6b040572dcbfe5b04057347976fed5a04047776feb5a04047576fe95a040477d76eb5b040568dcbea5b040566dcbe95b040471d76e95b04046d76eba5a04046b76eb95a04046976ea95a04046bc76db5b04057e876db5b040467c76da5b040467b76da5b040534cb6d95b040461c76d95b040) (cond (Nat.blt j 7) 0x15898d8c5cb76ea196415f05f6ea10e416613e70cba748069f661281569569d364ec1b86d93b061254ca817710cb864805aac2b54cf61b94ec1014fce941e8fd559cb67556d1b3308e589d9a4af49c52fcf014e1588856c56453e3a407929872b7223f43ec3b81b23be674566641a4b30ec81b48e02c10a8ea99a1898248af09c12f8e0178cea86d93b07b654c2414bb2b786a932a05a902e188601216530a04053153b5633803b6a54137c372071000004f04f6f93e33af1a73b566b40183b6550a410fcba7804e9c8b4294ffcdfd6e58f57ec02190c4142e62a112c803654d4126386a953a04400ab612a4ca810ba864806df6a1281eda865904052836c0fcb98804cdd4b54d4036ea441124000007f0418818dabcf9d8c419100fcb878043f2e0a010fcb848043f2e16010e500b9822048e002e6108100b985207b6990a41509a59985a64b046c9c478630984a32b04ac59942e5d5201521630b065d68cac108752180403b862242250cb0b0bc0b40b20b05200fcb728043f2dd2010fcb75805d6e1928157400b87220402e1d08162623a3faa965429058eedf6596814b2d96ea3b0405601fc2803698d41eda654904a4661a023430d2a02e663a003fb2ca010fecb78043fb2e2011fc3a63620a42fc00da637057c400000fc1538000005f04cac7cc019509c14e4eda630907b6994a4143c (cond (Nat.blt j 8) 0x42ad7990a97b1898e37c0ba754807b69d4e410fda74806e369d2812a66bc6b23200fe53e32c0e80cb984804fc44ac3a25d698ec1ed97539043a3f698c64156d365ca810e76fb0e5fda31090421c84201972a31b04066f62576300a974304ff9080029d91c106007c5b73fb5f17fd7276eb6e70bc85ba74a06d765d281b5da74a0432e6160100cb8540403b69cc13e10fbcbfda9a072ffaa6810cb521807a9ff8ec13ebb5d982a055a0be365f8cac1fda6309042e5c86013a5003980299514123d0bc0e9c5da64a04cf1ad006696a95a15ab5b376943d4351f94275af3418832e1d2010f8248015fd6a56c56dd6f5ccdcc4036e1841b5d864a06df61928116c16a1685b60626b06a26623360e20cb754806df6196814ac0bc0bb1f2183442ea1d201683c40078dca8759048bc032ea1813e800bdcaad3ec1ac0755d16a15e82f8f802d4fe95703a7d864a040695c95e0ef82cdcf1b0bc57e4284113f84c942e5a05a61ec76557c3c03b64d414f72f36e15331dd0600a8621806e1b4cac1543872ff66281d86e32b07657f8ec152c01aad5dd5c4edc2b108540b556b3f13002a1d0814265781d3c0bb1ae800c840414476da955f478dc269637733217dde259a432e9c60100a871204917f57132733b54c424153eb86d53b04c2c2dc031590d0ae57056a3b00a53fa0cba87804ffd5c5567f5771bd 0x163d66f6a100cb8440432e1060172fb4da32a0403b68d412cfbcd7a9b7da64a044cc3c17eaea74cac184a921a07b648424100d95250592a54a81dba950907b6a54e414293f11290ecba9d53b0400bc62f6396610eb0f35bf5b53bd3b1dba95390402dd088187a954a044903a93f807390b80f463d17d4a50b6cbfe98a05ad8b4fc47cd86e93b05c9c4816b43d5d2a4ca81120426530a042dd0820101fb42ea1ca01282b407310b00ec62746b66746d1c032e610143c17417007813b07f464fea6429047846cdab402e19101d86ea3b05bf55f44a4db4b96d361ca816f201edc4fd89d8bc41e71e51bf62b0cb8758041f432e1ca014e35293a13697350a176b5e3131132133004f04f5ea029c38d7f91898918b04884d4bd0ad1c90ddb69b98ec1da6ed3b044cbb698c64113b57773936537b68c42412cec0a0cb9828059982a31b043f832e0860100b842405d82e35d52810fd5b30ffb75d32b041d85b85a803f98d41d75e32b056b807fd302d98c50844ec3e130fa2b70fb6e10f95576002e66f677a07912656c974a32b044bd0dc2d17bd0cd8a5cfdc8dbfcfac3d1b74ffc4e418019f69bf8ec10645aa01a8c1d97b50c57a57cd79d895706912a000006f044a84ac199fe0a8870654221b01802ea5d81dba753904fe982a6169d2c198a754a05bf0df8067d7f3444941849f421d4ca0177006f)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x76eba62c1060886b06845fc6800087c868d5b4c9dfb5afc690ec5f85dfd0d4fa58dc69c05765b477001b844080087bd5d16c9db805795693257e96bb1a03ad7bd77b4313e56331a3004e5ab1ad9af9aa9ba1ee84b83902a87b4187f061d95a1599580c914c9ae83fae1e016c806f4eb22316a00eda850458432e9ca0100a87220427f8062f44d00735d86ed3b041f85b45bdac19f99a10d05c85d44dc4e04e85b19981f403fa4d4101cf9581ac9aa069068dad8bf1491ab94e14f8029d94c1061b4187612513016c6a317d07fdca8659045f81801e05a048cc42487a932a0418e37f10fda878044f8c00fda95072ebfa6c14f4b7d932a0403f64cc16fe00fe9370769b94ec163a672da6e32b0509c2e9886011641670049003b699416a06a85fc16c13a3ac42c7ba062e1f9832dc86016633b3da6e93b07b58c42410ba631804f913a04c007b16ad66f0f377f0a906f1b252d67f1637ad6a32e91642a92e367b52552b060ec186417173d0fe67167900da86704036a180100dca8105206a0641340ef0cb871804b1cc00a9322057b003694d41b86da3b050f9080014c80417b976fed952090518115970199d9c5ed5d96e369928164a932a057ad0f44ed464a953a04027b163514d57cc484fc4bed6019b0187516e1364ec1b84ed3b06e134cac15e56213e17af01df99a0036ea04166113c0ea 0x126c061d89ad3e09a407e385b964a061ee59681ed963090418722664f426826526701ae5c849cc03a98d412fe2e60c87218043f6dca01a9721090402e5c881012841d1bef6e7a8ec101c27257d7377610a17fd76d56926a1ae136e3a9ac12f0a64ea3b044d5bdd1f4057a7345662672f077c00edb85041f4183b26f2705f77b900b864205a803f6d920123752b2724796f312ddb6ea3b076dfa8ec1c7d865a043f6dd6010c75218051b80062cde9d1d50e4a0b98218065ce982c1218730a0400fdba98043f6e5e010680fdb9480418aa33200ba942054d7b6e98241edba639043f6e0a0147246a00ba8220418650c9821806086982c101c98199bd018e05b65b057436c36257a7de7590655ae0623aaedb950904a17b6e54a414ec4ee06193b6d48241471a74b52b05234b01c8418418bb56f64d9d85ab50181d1895a95b16948c02e5d081062f5bb95d0d0ca86480402a191017ee1b314866800db935040524648869ee192814217a9003f6e1201cafdb8a0612e4ca810fca748048a74b32b05af418350018c02ea18c10ca87280432a1d201391bd18cc060c61ee4ca816b8db9e53b040062a06f83f6ea2011b74e9edba95904dd06cc02ea1c01767188014e03f6dd2015756e75790fdb988055c818a2062ac6e3b6e54e411a31ad36d36b63d0fdb878047ac3f6e9e01437edb865907b6ea4e41) (cond (Nat.blt j 12) 0x1779c8d754a047ac02f96237bd7bf37d2f247167d0639cbe8becb8cb95477b2bf4b106384dc5ee57ed8942f402e98cc10dba9480436ea5601695a75b32b043bddcf5938cac1215b0369d52011ee0a7541805300c9844055058c2c194a721a043250420101eb57bdf9d7ddec418e30638418bd2b4c95d64b04f0c9851804c008751006569c86815a50c951080405f17ab7ad36bda6eb3b05da0b98afd0f99a818b42e72e82b02b2975b32b046b1d94aad1f418ad33d7a57bf064c53a402a5c8c1c97d32b076dbf8ec10c9754805cfd4e449f69f8cac1062c25ee98a81c5da74a042882e3236e9e810036e5ca01c8db97a041901880064c4ae439c1863c7d864a071f659281177964ea3b041820cb8e96b045e18ec18ad00c754404aa31f65968100389dc96d1de1ec81ecac46a4ac8192a064816f03faea6010707755ad06f296c490638c18bf062f418b7062d54a4a959f713660a814be0740cad0a8d0a02dba9950a412fb016d16902909ca12e98a814f5eda621907b6e58e4132f3c321d5201015e5eed6bc03b6e5410712a7063d05fc19d5c9ed802a5cdc15b176b7750b5061cca9caa018ff76d73706106b543f6e16010af07c26a48c964a32b065968cac126c060fb236592811432a53272ff2c32e5ca013005ab76576f0af061b4a84a8818ed76726b53f24c949e899cfe616e99281 0x4183d26c07dd9eba7a07fae98e4100fecb5043fb2620100ec9750457eab75e32b071d78cac1dcfeb7a044008e14a8e89d72cca810dc754804062b066cd9bc182963f062955d55cd5fd89c198b904b036a086014286f656c56656aa75b63b06632dd2810cba84806129d4a81064800066b5ffd984256f56d06012600193c06090183866806088cd58d8cf8cdd2d8021d50810cb8548042cdb80192a33d068a88e469419aa63600da86604ac45a819a733d3333257792243275b532632462d0c8f4c8c8d818f523ac8da74a047d98c18a98161019958fd0adfec3f41843e007f863a060c8ce1af019263390689819a66627fc63266472e217610a057d5da4a330eda610904ce12b818765642330fd068d01a32984a61b055b4197176a1281063a8192456a5ac5aa0cba94804326152015fe73a985a63b048bdd4e982c1218530a0406b2063f019a6724007621006a58842410096425041a2d7255e97eb7f106094eccebceb5fdc0321d1010639045a2063eb17659281c5d984a042b55c00065cc2c4c9daac18f532806707e0097525051f801d48481a652109040065bdfa54bc1a1f8d895fc4c8da9c18f132462d7e70ab0f8721804021c8501008721204e90cf839cbe4b994b91e0c88ba8bb1a0d972180473f13b10a00db984804036e600100fdba50418f22e47e81f1574062d803b65d41)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x7a54842410019af065b592a14a8123ba85b93b041879648532a040069ecded9f432e992014a67343f06f65fa2685f836000c874204be83721d20100ba867043f71d201728dceba8a0773fae281feba959040064b002e9d94106aed8acac69d484241063c801d948c19652109042b4ebd4a1d6ba6b80087544044981873065dcec4643397ba65a0418743bc7b00cb96580432e5d201963ba0b057d4012142e061c0eb9a881a302a1432061d818e60ea599e0fe0fbbfa98c2410d1ed1cc032e60013ae6000b0eba630907fad8c2410f501090ba16a81a2a3a33a4564065c8e941a722a10fb428061a819f042c061c0206998182227474ef98b018267de98518fa0182c40dbc0063ed08cb9d6a43e909c1869202c418bf64378fb4f95b12a11ee418290af3b73ae9e8172e511b004212e55a70689ce80e85584196f3a2069bc9f83e10941867067b50a4186d118a418237a300eb63505d72e8e813e30609cb36a0018f60f542206190ff8b89691cc1d72d8a810688cdf019e937d425061a40369d9410aa065d02a167ac560621b30b0418210da6218059528cac1364105725286ba6e32b0403776fb06594de01a656a1060ec19e337033d653bd4bc19b363d274064fcaed33790b223d36f3617f97b536336257d75ba32a042d8365d52017277216634390cba65804037260810dc9848043f726201 0x58918ab6a3a56c1061c41861dcae95b06a16e46c16f50dca8780402148401a8cb32a04494064a832a05aa02a418f4063ca152e4ec10a7da8e93b0436a1520100fccfd988018a6068c1a900068f4ce1eec192d1c014c8441064b8f4f2574229263dbafd9b042a5486010a95318076578cac13af062e80065ec1b63005210504c2d0e90e4fe01aeb7b47b206498a064a09a13b15b81a262b100ed95304822223c26600edba5076ebfa6c15ad2e300fe95504df0bc7f9484241671067df1f699281279da6e52b0418e927a67f3e03bd001a6a262001b390c0195094143042f3ee6f00750670c03f907c001b36b952109041ad7ac19fb2b94ff73b2ea66b3b107532f0699c02ea594100ba9670402ea55c122d00a96420592a58a814f6ba52109052ec18fb5818b52a11db0710fdc87805b2818307bc00b950305ac402e54c41621950b0462c18b986cb32a057a80eba953906ea794ec1649532a0418b400bd01aae7290658c036191014819b4062d0dfd9294ca81ba9530904e9c3618860186ca52a061b2d4a81fdca53905486cc2c10dca988041824a95cb3b0407200cb93280402e54dc16a6eba950906a56d42c1d8eba6a0577f7064cc3721920186cb53a040566985210904e9daa41a7106bc402ea54c153453e7ec776364521b90b06a1ae56c100b54250402a19081116895e0025509414e3) (cond (Nat.blt j 16) 0x106a8449d39ea6150a41654ba3b07ae8842411640dc854806172e8a8140361486010feb9880763ad9681eb6fa3b040533479061c402ea604100cba840432e1960106cf803726101dceb98a07723a9ac1dc9ea6b07ae7e8ec1068a41a23b86ea3b06e5ba8ec112a0db9658043f71d6014b175cba4a041ab4011adb9c58e6168cac10dc8728041aaf0c8521807b7215241001a2e06ac81f0e1244b6069992d51d0182e7fe7f4076067a8f7767f04ea06d8d8803ed0626065a019a8341aa40bc14193e101c21928cac10cba86804006abd2cd2c91c41cddcd7f41e4b0f8281aa10b900ba53504193a06da86b95f08e9bf9fb003721c01066942982a418294e506dac019484814340f842c6260b10e40fa0d86418042dc3919254868186ca32a06a56ccac106398192e0badcaeb3b042e00068881aa60700053213052a52a01b611a54670697695732316f56f90f77e700cba7005f8803729c01065e5ffd2ed7dc032e98815f0068d81aa0578664636ba95429057ed7cd08553018335f1eb9542906552ccac1b954309076bae6281dcaeb9b0418ba064898897954cb3b06a132cec15ba218430a07727acec1139a8c932a0406380aa85b932a049c552e4ca81a8b932a0402148481068d18a832a08601575edca84907fa550a410fdca68051f00063fc18fd00b943506952e4ec12c03a54d416345fc (cond (Nat.blt j 17) 0x54880627060f558d1941f01f82e1486010638018b806c8992e8ca8100cb98205fe01b7e06ca81b28062e0ace172dd28185cb64a053f1d2e8ca815774fa070bcfb432e5d60153497ba32a046f4325c86017fa001d92ec1835067bc18af06be4183306ddd7f41a6b0689419f11f40fa1dcdcacd4c16bc182100eda63053c06d08b9b89e8819f606bc81b2006be8ff8aad3c71765d2812a44390db9858076ffaa6817f9ea6fe3b0518019a443e001b2106ce53fc3d01c12d47b819eb067cc19ff0699418a906ac4f1418e306df4d066d4182f067a43ac1f41963066b419ab4fd2ac5ad5a9571067c4ab5da53ec45bd2b100db8700419f826c06b9818f0c5d874a041af377b4f727a271062f480019f0067f12c818a606ab85189c07e8706bc818bc77a279001a7906bf41a6106c4b106de49066c4182b0679418a506ab41aef5f368182d0e707916f29b5eb1664a01313e300a6423053996a019ec1819fa067b87a56c8aa3b6e90a4176372b0669c19a52ac4f55b7965ba4b06592e8ec126b1f50c75328041aec062d9dd09cc0069cc1af700cba64041a320654aa061f81ae81684795ec4d43bc068e81b7200a96370419a906094032ea5011284281a55e25e006a9002990c413260bd74028c84c1065f8197c065e802e90d4127c2a253f065067a4d12a743721d60186cba3a05cdc1879068e41aeb 0x41b75edb5309076d7acec1db5fe3b04cb83fb21e010feca78041a2606889fc003b298c1a64b32b0459c32990601c8ea64a042e548601416530a07f6e54e410c84108049fe12548681015e81be6ba6543905591bc5594006ae04f838d4a018fc062881b24068f02881e01b8183e065e81820063066d819fe57018bfdcf1881bd81a6406ca9799906db840682802dd09c197cb32a05d278001d41ac19777fd13b0e0060067edce5495606db418fb66706ad41bed07d06894187d5a31a5067e4bf10c90e179d6fd5848bc2e460a287cb32a0598818f806c801f803a90d4106d8f717a92c14a20bb00dc85005edc1a6f1e75e1060bda002b46ec2c0006dac4d42e81bc195a07a06abc19f52f65b9733065c5fdd3fd006d9c18f553b2290b3575fea210904371d460106d8c18f106ced932cca815b4063e0187457a06be16740321d50107f00b642506d93a8ac163785dc64a05886e82c106bdc6ea2b0617259281dc9eb6b04032588c10dc975805d6588681001b3c581b7a1260ab0602c19e606a80b9d6a01a782f5121063a81d94c60100a65310403a94d4163b4725a772106784193f7e562f4ed061955ad1b419210608c1bb57b5531654ba2b041ad2807dc6c002dd49c11f5721ba0b0549a1f6d9681068b4361c860177c07a07506d06a06f85cb32a041b41ac006389ff139827ae1be47a6ae1e1))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x16662fa141bf006fb8197e85da64a0578d7882da5f28ca81075068c01a78a64cb3b045ada940073a4186c07b2a0001bef16b07c06cb402e98d41069e81817c56883aea6201072ac1c79065bc1beb06e845881a01a419d8ec19a773973737916116b06184183d06b941ae33802cc84c1068a81a72061ea1532cec100eb5350419f2d86eb5b07723ad6c16e47381f4feb21090402e54d41741a7816a0dd82ea550e411f77a71f606edc4fc182b13d1fe001c70081bb6060a87f44f04f8f17f4407a5771954a32b045a3617acac173372117016616a2a217c16b001be062e06d13c071f84d5b70197a72a13e06ad98e17e0032e148145b9c1afd065de952ccac1081841bb07a077c16053e72e172065c0e001bbd62b06a139071ec4c9864197772713b06acdca44c41ab506bec19753c1bab403a990601d8ea64a04f06ddcc0dc871804186013373472c53aa84b32b0437ff648521a041a680a67a20019390718c7c05384ec4f036a192010dca84806a1b2d6c1001c3f0607231f20659402a18881a6b932a046d01a6177b01d00eba63043fa9920100feba4041b7b6255e5064bc3bbb7214e41dc8e95b043b7fae54e411f11610c8621805be54c41a39064ee1ae4ca81001ba75048c1c650fc0ea6218069ad4ca810648c1a750649c1c3a06ef41a77069bc1a651783723b76bd6b3063dc18eb 0x418350719418b57439839c1cb516e143bc18e32fe00a95330588ddfbfa54c24100fea95040072c43f00254c94106ca01b26a6b953a041839065fc9b41927821950b04a83ae7d4ec11ef1ac32c2a422826e147c08983729920187a962a069b2cca8126a2f30019210ca96280432a4ca01267ea9f53b049c363aa5a810019a400cb87005eb41a6f067ec18f187b532a043c41afa060b0006eec19ab0a972180403a9d9410ea7218043a42b803ae9d810eb7218041b784756303e612733d066c9ed1fe1ec9e999f01b28070b0196c069a01a26067d003b6984172b063a48e6592d4ac1a64b52b0402e54cc1063c21f69928107084b17806decf7290da964807b72a56416e710c06bb41aeb236a794ec1ca6f53b0454ec42e0002a5d0812a80dca748045a7c932a041ae7dc9e53b0406e50d52a40ba97b532a05fd81ae401d254ca81061d81ae2a96b53b0725b94ec17f26fa00eca95069f2cca8196cb32a043b29d20174a962a0400075211041d2d0075415041d2a0ab06cf1106aa819b600eba61041bd8841c6d064b4182d2ab1f2ba65419043b2ea6013a76a3b652109057a1dd803b2d8c106b8c9d09bc697cb65a041be40dc9748053bc00a306cd0906a881a0807198197e064981924060981be806e98da81abe2fb008721604e84388be01c31070bc3c19a58dda841af732106b9773aea681) (cond (Nat.blt j 21) 0x17a506b9c1a73063a4e82572dd281072801cb4063e01938064d836ea120162327d06386a16d8ec1753b60b04de8ebc0165065f832ea62016bb068fc1ca96bc067941b7f0cba978044a01bf47221b10e30e977e7621f60dc9858041b6106e94881c9c37214a0112e988424100a642504186e67d071f81cac5aa064b838c2f0d882e42ec06b5068e41ca36b606aacea4019484c10bb004f02cc1ced41cb41b7f72106f8c1d6006d9448580098531040214c9810970ae0b81fa004e41bea0600b0073a8d72a06df1bf8ec81d637246e45a72a7068e81caa10032e158106ae41a770b6064ee952d4ac15c1b005a4068dc1c3d009543504186a070e018a2066e04d41be67019ba6f60fa7f44341fc063c018f806e801b6006d929b2d4e810a1a64b53b043e5d0fa1418c322b0ca9538041845064fc0feb9509059064f4adc024180aec1bec2bc001ca312e06efd50a5072fc03b6d8c16fe06dc1bc81bb4074c402614d816ed0b206cad7e40254c10127efea9509053dc014c404106aa84577066b2ea548241068a5f9f73aa6281071e10987b82e418e2063a81b72060f01b36071b01d018bc60acc1be42b401b95d844983ac1cb700edba30436ea62010a4a985109041dc6d8372146010a001b8931e806db018bc067d81d29076804841bb20a70e606a881a60068b9de002e94c4106d2b62b5 0x1072ec02d90c4106bb81ce4073f01a7a56e3c1a3e6a8061e83b4182006cf01afa06ba019be631b50b04cb43d83e03884e5306a941bfb069c4d0f01fa0da7218044881cf887ca64a061f2d928187cb94a061ea59281edca6590592d4ca8100b942704a33606efe486d42c1063c036a48601a9cb32a040076a57f01a6d00976530419e2721950b0480da9728042a58c601eda96590400a87218059d81e20066f0029d0541963b50b0402a1d1810658c1cb90068c19bc0607c1a7e073a01ca61836e1073c019720803070068419ba79012706e80192442106aa9ef0884032614816277c19fb1203723a9066d4e47f0fdc8580419ea005f85d2993acec106dd8017c2cff01aa57b73a312206dec19b565bcc1a7707385bd01de1067f41bb7681ceb14186b3655f0072ed79c3e446f5a63b30b04da41b22975cb3b0406f0179073a2e9950a410619c1a73072f5bc1ae419ad6bb37936c001c7c177183f41b76066c146ee069c81cbc6ef066f03dd0b8da45d5ae003f6069fdec419af1f600c984204ded7b83f7212010f4067bcdf773fae681005c819ab3dba41a6d072ddba81db7074dc19f306eb419e3071d401950dc107588f0cba95804ed419ad074841dad00a64350402994d4100a86330418f2063e018fa061f0183c071e81cac5e15b8063f80325d101662066c419ad0dc95280437260a01)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x10fe85480403a1498100e87350403a58cc1077bf613a0ac10e87548040361d00106cfc1caf0d75318075fa59681001e240c5a43c4509e85e881b2a001e23075fc196b06800986350459c3bc32a14e0100865360402a19441073072ec196d009863305ce81b26172074b2552d4ec1064e41d690749c197156b65cc0594198186b37e0053203043f02079e81da83433b02b73af00ef419b550f808008841c2c4c3c43faea201006ab63ae5a811c3b832d4ca01070a0007a66a07891be0ea4dec1c2b15c8019bf0cde8bd018e100abcef0f00eb95506e5794ec1072e003ad4cc106594d53f001ce64f6066c81d59941aec638062e81ae8070e81af8075a01ae65aa077d81da81f706de01b3606c9019fa36a00b952306552d4ac1133162068883f4192a066e02e8df01d3a070881c20132066ab65b94ec1064cd5ad40cb962804183606090da01c3c3c6c6a32e5a812c03b728c1781ca6ea6f53b06e9b94ec100feca50478443afedc865906a1ad4ec1072ac033d377dcfebaa0723ae5a810b9000372a1010f12f51a10f387a621a0407706e006490af1bd83b81ca852c6abb86e53b0772ba62c13390fdca7804db8e90006482e5b94ec10fc2740ca964804df4adc19722c1cfc2eda7d964a04bb81c273f22b5001d32076e01cac072a9b62b075d818a006ac0f8c1d002dd94c1069941c6b 0x10cb86280437218a010b93300bd0aa062fcfc42ec5b50f80075a01df0074e81b2c079c0d881ce6777768071a81ee9064f9306dc1bd03801b24074a89ec02e98dc1071e41b7b0768403950d4106da01824066e139028c193600dca72042dc1ce1136a3952c136e076b3ae550e4107e066addc01d790728419e31667714220b3438001dea06d981cb8260068fb65394ec1075fdd841d330718c1ee24bf06dd41d7b064969532cec17a806cc81cfe079dc1c7c0da832804192d4af00dca8604032a144146e3fc0c372a1a0137d332066801db402a32d4e81a85cb3b041c7ba6e532a050947a41db03b606680025509c101f06dd81c81c0d84c77e079e81b3e064a0192e2fd427101dee06521080419fbba95219040081aeb701bc1b4cf89064addec1b67076dcce4197b076ac1b73064941b3b2fa325077dc3063a41cb13ee146071d41c654203f233106b001aea6c1b81b0cf48064a9de81b66076d8ce0197a076a81b72064901b3a2f9324063f81df6db5e53b0418e7072bc18b70739418b100ed53304fac02ea4dc1064d772b94ec185ca93a041c2b06ffdd354ca81067e01de43eb070f8ca81900078dd6681e647b46ac7b5078b41bb306ffc2f01b3d076d41de70778c1de16002194d01a983109041a2b7a706dfc0214c4c100853230403a14cc100e85310403994c410087540040394c901) (cond (Nat.blt j 25) 0x4484e075e40076b81d7c141da207af81883cc19a22bf06dc19c99079c8e990c4df81d2a069e81cb01200e90ed0ee0e14344e90feca880434623ececa95090419aa004a43cc1d710ee001f3607ae9e0ef06eb01cfe06db1fc023a237a074981a760be2660e8203914a08a03f513b3001eb50769c1e2f2ba17b07cd45f01baf7337a70ff06d8c1d6912e7ef063fc19791ec0fe1c02e58dc1070e81be62211c1ef852624b075c8c132135226077e01ba406bb83ec8b01cfa3b11ff06dc0880484007acc1e2d076941eb1490f03f41b610759cae1f072dc3728ca0117807cc85e41f3407ca01caa07ad9a0eb00cb860041bab72f065e5e8c1ba7073e44a819f507af02c8f7e00e3a96cb3b041cba4cdb96210905484a065cc7983e01c351fcedc96590618ed42c1931b50b04032a4c4187c931a061f25928106b8c49c1ded06de402a1ccc16bb073bb69f94ec11f20f41f300196e07af0dccfd81c7e07c980219094106dfc1ea9468369068f43d81c7b0779cee02d03b49a81cf32683a1001e3a321b2e4e815ff000002f050ac1ea60bb06df1c8019e6063b018ba062e0d981cf2073c01c78d84e53b04df42c01db50da8628050caa1b2cec1072ccec9df81971429001e7cc86e53b041f803b2e4010e20a9063982be1b254e812733f5fec9509040065841b6d060a41b73079a41d3d074dd6101c71 (cond (Nat.blt j 26) 0x41c7106bdc1bfb2f606f9418a1066f419b706fdc1dfd0dca628047fcae0bad28c1e3a3fc001de307bcc182906cad29019e17e74a62f406f8da9c5844c81da90ca8548058e819fc1fa4ac078e01d244ad001eed077841f332f206fcc1df907a067a41ba36a516607bc41827066d41d4499244b076bc800edca5044f81da66ad10ee118cec03ec1d3c581aac27c243cffae596410f9077c4fa2592d4ec123c131001b2d2ee0608c1bad067c419ad22000ca870041df006fe8cb419ba1bb22c22e078b019340ca9748041aad239001ee607cb0b28bac1bec077c81cc19e213f068a82067b81930066a87f41e30077b81c6c070a81bf816532b1b906bb889c1bb6063c84bc1d2c1f7641ba24e9784cda9c1e2a23b069f08c4007cac30769c1dad28907ba41b43f8ba81beb077c41c81b7b3b13a90f4074d4aa89d761b952c13f70f2077a81a701b71b61f3001db707ca481c1ee706b0fc00c86550419aa7fc06e981d7207bac1cf0064d02941b7806ef19e81841a2607f06046b073b053ae2a10f1074c81ae2066911d1f8cee03c01cf6466074c03bb69bad6c106aacef53911ac03654c410740668019b2065f0036a4cc13f27e60772a2001f240076212041a21066847d01c6307bbc4f0c881ae57a806eb418e91ee1760748d3819f8006690207928007aecb806841f3b1a2134075f46081925124 0x52b13880c86e32b06e1b8cac14bf4f5001c2707ce81d25060d82bbae54c241428001bff062ec19f7061941b6707b841be307cbc1f38072ac1c3506ed419f94e031b067f41d790608d3881df30c707eac1d23060d02d032a18a010ab50816d075805b95062c10e89001bb307cb4186306d952f819fb060853801c2f079fc1bfd062e419f5071ae152e4ac1070c8cb41f682f0234201d3016b690ddb67400a864604197da85b92b053892001df906ebc1f29060fc1b614ba067ddff52f01ded07aec1bbd067cd5075cc6070bc1ca506fe418b5067c41c2b079edaf41f320ca62180549c5d92168062a90b81a3e079b81e2c0e1ae54e81069d41823010c4b074a80079ec183b06cf41bab067bc032e9c81164062981f244b5067c9fe12dc1eb606ee10075b81ca006c981c2a3257f206fd018b0067b01f2d22c074d8f301e6a241d28074990bc1a626e7ba6e93b04197b0feba780449fad7e4ec1531b90b04222d4ff001cf3060901f05da8eb5b042a14c601001d2e06ad9fe0aecba5f8c1821853b90b047fc2a14ca01426001de9060bc1b3106dfd2a819e77ed07aac1bad0678c50758dfc01bf1077c41bff2fa06fa418a50678419bb06fec1e21079adab41f2d00a7641041a2e07dd129cff908369ba56c12bb4f600182c06cb81b7c4a706791fa81ea806ea819e000dba70041d3f06fb41ded)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1141dbe4bf6b90689019fa066b9be3657acec136a77d0669c1d71075b41a654765b8cac10da8748058dc1b2d07abc007ae0c8c18aa134075d01f742b3072902901c26072881a3433543c07780f101d6eb95eb3b0403ad4dc14604272fe4ff4f243e001c232b0071fc1a31439076f41eb50728418a7401f71141865a86b32b07aea196414ef08cecce869069d38804671721b120007ebc1e3d7211bb36e07ac4d90d945f81bff2ac071ec1a2d435076e42b4371c860100c87220418a14ba075f41c39068e61e94ca81eca9539053890dbb7294e411ab52a16a433964b32b053d0cc92e45ad3a139c006898187c0e13674eb4750f7068d0c853b06881cf8073b8cf50cc9c41b60a6cb52a053a4036507ce01f3600ba9640418ba00cba95041c38068981a240ecb98805dd8a8002e94dc1075802403009f81f31062d81c35076a4183d06089a9dafc9075cc3a41c6d067f4007ac81f30061981eb0062d41a302ed075921524cac1079941c3307cd41bf500da870041da808fa50d019762fb076881af607a881a724f24324a82e5073b81d362ea2ee001f7d07ccc1ec6d818222ea075849e81f2d0618c1e63062c81c2b070c439c03ae4cc100eb93504c92e57b4ec1069b81d32563074c01e7e06bc818346a0060801d786b8cadb98a0403b72901071909a419f432a1760c1d2c6e8069c373fa6281 0x58bdadc196d637001fa806d801b3c008621205bd002334fb3b533b6f0076d1bac1b3862a62b62c6b400b98560419695f3001ea03b31f8072d01ca407c901df609ce13a41df8068f02901e6206f069d84e8bc41db264007a841ca3077d4ec9d941c3d07ec418e7501df74f86f2068f41c65062f41d6d0c1a7d069ec1a67562426062a003f6e541069f81dfc061f4187b062901b680769958c1eea061dd9c4187a001ff1072841df3481df5068ef657b4ec1076998076a03b81dec071d1ab81de2071a01a304f56ef07bc81ca4072f8bb5cb81ace8419be078076901a07077e01df0a87d32b06a1b4cac10ca871805c85d218868106e88329d0601507b4007e901c7e072e1ef41941eec07ec41c7a077b0b077b81a34062a9ee12076881de6071b818be071a07f502213036a5c6010da9748041b7e749621a04321c420176e0c8741805c6508281874b32b06a52ccac107aeb1f6a5281001e6c07f801ee20be062d01c3e2b507ea41c741e407df8dfc1c30070a01c01e2e6c1a620ae1262bd075f81cac068f01a3e33f470077a018b0199101d78a96b32b040261884106dd0da0cdc6c40070b4ae81ca9068ed18c1de7071c41f7b24a4694303275284fb467001c7c07bb01f7a72043e077801ee0072a01ab033b32d46f069a01a604a9473002a58860107de018aa071a81dbc327075f8adc1ebc) (cond (Nat.blt j 30) 0x1101dbd0a18c021d09413eb2ac4c1ff3063bc1ce00bc06ab83e81864077e024aa63947f07bf02ec18e5001fe53ea2ab482ec206ffc8f828652ac068bc1aa922e075ac4e09981ea3001fe43e92aa441ff1063b418fe072a08f428642ab0a198283a2ff141f7a0ba0f8077d842634296e806ad81a6c22d5673b913733307a882068b9ad80067ec3e836e5d20113a33307c98008f98a9ce0b70f5077cc1aa907fb818ea07f9418fb06ea4be02d95902887c01ab306aace993d12f803e52a6341cb6078a01fed063a41cba063e828620a0d81e2a078881df852b725069c01a66072a81c7e06398ed5b90329c860106dfc1ba7331077c47c42067cc2b44c43d8bbda95ce41ebd06cbc007ac8f8ca90b072d01e2606df81feb0639c1a6e063901ba6077c07c018f806990ecccc01c76776071b81fe20a0f81db613a73a185fdb9509041aad06aad0d818b8078b4206da55d018b5001ea474a862a0418bc07be5a80007ab8efca807772071a8283a06fb14d0562c062d5a80cc81ef8001ead7353be27f181caf078841fe6063881a69062fddc41c690a0e58f8b976db94ec16fe06fa94c992e4ca81a7b932a071f6d9281062c01ef332d00ee4192f0609c1b3a237077c17e53fc1c3262f6316306b8065b9bdc1b3e6f46386ef001ff93b80f718192e060988d81def4fe070c4233e6f3076ddbb81b3b62e 0x55c1dac1a390f313c77f6eb06dd41efb001cfa079b10a4434a8c1be407206fb01e36236078e01d2a07cc0bd41b3e07cb01cfe070d821385b0079b81e3c56f7a0068e03c84eddf9ba81b7407be804280cc064f41ce733e0a0c8cc01c350712a206fac1e35069d41ded281cb3063ec1d2907cbcbd01b3d07cac1b750a09c3e41b6d079b41e3b56e3eb52977e073841cbb12052b47c065ca6d53b05eec1e7206d07ba818fd0648c1bb86e707d8002e706e0a0948072c5e0a1f41df7070edc6c1e394427b477b7b37ba06bbc1ee9076a41c3101094b981b4193a40032ea441641faf078dc1cbd3f8701c391c1cb107afc0258c0c1eca9309041fbd064d81e3f0739c1a6f0a0cd3a940a1e41e6755607ccc4072b41ced073bc1aef0798d8e7b6a54241064bc1c2e001eed265001eee7b2001ff927200283e13c001f6f005321504007dbc028c80c1001f6d005320504007b94fd8adde2c1e33072ec1a630a09d2f8838286d078ec9281f2707e841e29072bcfab71c842410fec728054e81ffc063e01a753e47a7edba659041de4073a01928061b01bb23601019e0caeb98a044fdd9a12a58a81072f8aa803f02b1605078b41cb5068f428214b8ed521090470a1981e34c74d52b040321d18107bf81cbe078c01ff5063c41a78063b81ce20619818e7077e81bac06ac14cc1caa22e6e3067f0989cb80)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x1007520007b6e88641652a10b059b9ce13ad2afb6e84241068c41a33068d71f6d96814e1201eec768972ba1b0403661081db9ea6b05e841c29dbfea6a0419b6077f0044a3882c1ebf101bbd5ae066fd6c028ad073a41ea30a0ac19b6066e1cd019bd0629c1cb506cde61298ac107ef9b8818bb0638018a707aa81cb00639c19a7c4d972a0418e100a201ce606fa81bf272d00da942041cbb07b8402428ab0090a2b00281c300090a2b00241fba00807eec01c1fbc00607ef40141fbe00407efc00c1fe000207f84043708045a07f1019ac062901f81ffb072dcad02871079c55f0cf41ca777100dba9404036ea1810a0010cce07c5c8073f81e74181c60081e70579073e1cc81bf67e8701e601cdd40432341ec1d3307ce4bf81b6707cd41f775561232f71612b5078fd6b01bf50cb964805cc01af0275074f85fe5ad4ca810c962180400658c306bed6f81cf9079bd0b8907748c9018325b8381db10798c213d076bc1e3b06bb41bf172d001962079c81e6a06ab81a62073c8ff5cb0de81be8010b07075074b41f332f806d841f2f06de4e072dc282b065850063fca981bef078e440c3f41daf079c55c81af706bd56f16f81cbf4a006489d2a54e8107bb81e7607c9019276eb002073ec1e6d42a14e2a406f941cc1bed078dc8dc1e39074ac1f312f606cfc1f2d073fc1aed139079bc1e3d 0x41d26068c41d3a06980286c064a4a081d4193406c91fd81cf4071a1c8000a307a07c0a0501d25242871068c01ba92828a9068c41a25074e41a3f6a5074ec1ef57a6dba621907b7298a4106adc1b2106be41af507bec19310788419f7071de58ae86c1101a346be364edc96390613258a81001d81ebfa988641079981a7a068801f3230007b072077070074078068a01ba10d8754804b074c81eec0a2801a28067f018ff0dba65805cc41c3d33b436067bc1a81c6f079941e67072d402e8c8c100ba6230661368ec177442d079e81ef0feb6219041e390dc9658041a68d96eb3b0658b2c6c107ca213658a81001b81c019c1a41c41a81b019fd067f97bc28ec077a89c81d2807b8818f507bf81eec07b901ebe5ed06ff01d206ed063281ab07bd72833072706dd818fb775069d81aa276200db63707f6d8c64177107ff261698ac107097b6cc42410852108041921a72b31b041c7ec4da72a06529d4a81063d400687de06707aec1ee3073fc1eb90a1b419f5067a403b6e8411818fc0c721080428b3070dc1bff078c41e3306eff21f68ec152207af9da41dbc06da8031d490176339cfc19e7078b5200feba505cfc061a0616de07bbd45be7b306b841eb507af419ef5e00a2f428670678c1defc4d872a050069d81a72c4da62a041eb97640c8720804029884c187da65a061f6596810768c1df7) (cond (Nat.blt j 34) 0x41bf606fc1480722b06abbb2148641149ba8e95b040643a41a1e06506a683b03c4a0a2ec1d61073841ee92c19fd062b819eb06ee41f73072f41c7506ad41bf14f400feb95041bf206fb1aeffa5486410dba748041e7206e805a214ae46c107e9c021884c174a852a06a0ae46c162e74da82a0407c38106110610e8067881bb007da81cb42bb06f981cb807b821d2a4ec1071ac1b7d5f85f707ba654acc6c162d06ee84079c8ad005980bd54e783941daf5e507da41da707eb49266201bb76bc071a41cb5072c41ee700b9323041eba07490ca1d214ca815a807ba41ea9feb52190614b2c6c1d85eb3b041b6c74d852a041f7900b48e4470b90be5c02e5954106a841da732a5aa0a38489fae548641eb9621905d3258a8107299acc19a96b5076e801c1f3500e0b35b9010381daf00f06cf00381da300d076f00301dbd00b076f80281dbf0090ea0080ea0070ea0060a39401428ed0040a3d400c19f800223c002a02842a829c1a37068e028b0075801e24068b1b0a1c81a666ac0a2b81cfc065dc37af06ec1ea8da81aa206aa81e01b2a73b67f67e6a157507281a8ffae58e41002a02942841fc1a350a2b81a36068a81d3e641a646aa0a1c01d6007be989c5068e4029949416bd7a736706af43941a7d07506c9c1aff07c841e697380789d3e81c7d221f2d9681343e1d5201241a73002842815 (cond (Nat.blt j 35) 0x42e4d6bbdb9fe5b076ffa62810718836e1d201002bc4dd40ae542b090b30b513b6e20788bb6e596410a11a2067b48f41d33063a53841e611a442d00734321d020100c3c287f6d4864100a0a100edb51040284d04b01f01a2e00907c07bed952190401c1e5aa40202a41dfc0080a80788402029c1e2c0080a606f9c01c2941bea0060a406fbc01c28c20628c019aa00141f7400407df400c1fa400207ed400700760ff12407b12307d0741210770730a3c028ee075d100778819b6341ba2073f01bfc078811c01b7e07ab01e7c079a85ac9963b51b04747a4a916c0a2cc1a363f5161078a418b100eca850457655e70feca4804dee93258a81fe5310904a981ba373f003e43f41d41c01dc1a83f81b81983ec746a06fd81e76874b52b0428e7075b41b77164241dbb066bc1cf50798d28c1b7b07a9658ad46c11653ee078887811cc1a2f0a3a003b2d4c107500feb55058a81ef607eb8d8293658a81001941b01a01843e01a83e41c44076d81abc07789414d957941ff0744841b746ec0739019e76ee077e1bc5bcd3efae7f96c1feba65905aa5bc01ef2077f0b9c19fb475001881b01b83b5e0f506ae41bf5075941bf906fdc1bf16be067901a24079e41e3306fec1c79149068848b0b6e711307bd4006b0ec06106d743d01d640a2f828e006f99bad9fc1ce4073801eec381a20062c4d119737 0x10020c29869819400cf101abe0041a3076d0010806da401028a200406407d7c0101d8192d00407c0f7065c000c3c81eca9000c1b81aa600206d064b800f80770f70f6185ec1ec1e85e8506a485f81ea307a941ca507fe41e3f064c9fbc1be14c1d67075dc197452516306fb698ad46c1eda9519053e3fad4424106b8c1de6003341f770020634c00620f20f117806e0720ee0e307517507106017c0f000b532004dc4db32a041e7b079f41c7d07fc41e377e72e1294ca8106aa7b694c641dca95390419b2065310804b87136a4a81129749210a06a4acc6c1002681d800e70e516d0e6103079d01c743a8078b9bfdef81aa100a9842040641942f1e0642c3945a01a018fa069c49b818f5064901b2e075a01e6612f002ed40660632859859c19c3918758c04401bb3301f67141d77189079ac3063e41a70cafeb8a0418f3008164065165482e43883801845a01918b802d4c941341bb0241f64edb9519041d73c4d862a044079983fae1201079ac1c6b37f00ba8420418f7074b01ba63af014402dd7c01a3207f9c1e2b069e0283d002e42ed01623c2c01c6472b071a1d2a54a81068dc1a7006c9c04170ad))))))

theorem ok : empty (outer blk 36 700 37 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 700 37 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v871 : CC8.value h 871 = h 3 6 7 := CC8.value_turn h 3 6 7
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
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
        exists_eq_left, v566]
      cases h 2 3 6 <;> cases h 13 14 15 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 2 3 6 <;> cases h 13 14 15 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 3 6 7 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v871]
      cases h 1 2 4 <;> cases h 3 6 7 <;> decide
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
