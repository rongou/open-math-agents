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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,true)],[(3567,true)],[(292,false),(871,false)],[(292,false)],[(581,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004c82614ca01004c021d4ca01004b83194ca01004b02d94ca01004a82994ca01004a01d94ca01004c831d0ca01004c029d0ca01004b821d0ca01004b03190ca01004a82990ca01004a01d90ca01004983150ca01004902d50ca01004882550ca01004802150ca01003f81d50ca01003f01950ca01003bc31508201003b425508201003ac21508201003a41d508201002e81d8c820100390194c8201003b81d0c820100000033c100fedc40406003b72c4101600dcba5040500372e8c101200dcb97040400372e54100e00dcb85040300372ddc100a00dcb750407402a61d4101b00a98730406402a61c4100000027c100dcb650401402a6194100300a986304055000987650404ce0098763040300261d5c100a009875504034021d954100b0087653040100261d14100000007c1009872304010021d89c100000003c1008762504006b00c542404006900b542204006700954220400650085424040063008542204006100854200407c01d5090101d00754220406c01d5080101900654220405c0195080100800b6322040180258c801004008632204000000bf0401d8c80100b00853200402401d4c90101300943200404401d0c88100f00743200403400003fc100543200403401d084c100b0064213040240190844100300a32150401400002bc1004321204000000ef04010840c1 0x47b661884241009e6e9084241009dee5084241009d6a5084241009ce61084241009c6d9084241009be99084241009a7a8c842410099ee8c8424100997a4c842410098ea4c842410098660c84241005d83fb72a01005d03fb6ea01005c83fb72601005c03fb6e601005b83fb6a601005b03fb72201005a83fb6e201005a03fb6a201005983fb66201005903fb71e01005883fb6de01005803fb69e01004f83fb65e01004f03fb61e01004e83fb71a01004e03fb6da01004d83fb69a01004d03fb5da01004c83fb71601004c03fb6d601004b83fb69601004b03fb65601004a83fb61601004a03fb70e01007943f150a010078c37150a010078436d50a01006fc32d50a01006f436950a01006ec32950a01006e42e950a01006dc36550a01006d432550a01006cc2e550a01006c42a550a01006bc36150a01006b432150a01006ac2e150a01006a42a150a010069c26150a010069435d50a010068c31d50a01006842dd50a01005fc29d50a01005f421d50a01005ec31950a01005e42d950a01005dc29950a01005d425950a01005cc21950a01005c41d950a010058832d8ca01005803698ca01004f83298ca01004f02e98ca01004e83258ca01004e02e58ca01004d82a58ca01004d03218ca01004c82e18ca01004c031d8ca01004b82dd8ca01004e032d4ca01004d82e94ca01004d02a14ca01) (cond (Nat.blt j 3) 0x1330b98765904033332ea98764904032ca9875490402fba9865490402f3edcba390402f1edcb939040324ba987390402ededcb6390402ebdcba6390403232fea9876390402e7edcb5390402e5dcba5390402e3dcb95390402f6a9875390402e5a9865390402f72f298765390402bbedcb4390402b9dcba4390402b7dcb94390402b5dcb74390402e8a9874390402b7a9864390402e92e498764390402addcb54390402e098754390402e32bea9876290402bca9875290402bf2ba98765290402a3edcba190402a1edcb91904027fedcb61904027ddcba6190402b52b0a987619040279edcb519040277dcb95190402af2aa9876519040273edcb319040271dcba31904026fdcb93190402a2a987319040271a986319040269dcb531904027ca98721904027f27a98762190402f7ed842190402f5a9842190402f3a9742190402f1eb642190402efea642190402edba642190402eba9642190402e5fea32190402e3eda32190402e1dba32190402bffe932190402bdeb932190402bbdb93219040229edcba09040227edcb909040225edcb609040223dcba60904023b236a9876090401ffedcb5090401fddcb9509040230a98750904023322e98765090401f7edcb3090401f5dcba3090401f3dcb530904022b22698762090401f598642090401ededcb1090401ebdcb51090401e9dcb3109040 0x404a287a632a0404a095a632a04047e85a632a04047c84a632a04043b436876932b040434879642a0404a3432879542a0404a1423769542a04047242e879632a040470859632a04046e759632a040478428879532a04047742b768542a040474429768532a04047e427768432a04047b932cb1b04047d742ba1b04047b642ba1b040479642b31b040473a32b31b040471932b31b0403f4987a31b040471642a31b0403f0872931b0403bf862931b04046b428731a040469428631a040467427631a040465421ba0b040463421b90b040461421b30b0403e53e0876930b0403af862930b0403ad862910b040439421760b040437421630b0403a1edcba9904037fedcba6904037dedcb76904037bdcba7690403a1edc976904037fedb976904037d375dcb97690403adedc87690403abedb87690403a936fdcb87690403a7eda87690403a5eba87690403a337eed987690403a137cdc9876904037f37aeb9876904037d378db9876904037b376ea98769040379374da98769040377372ca98769040375370ba98769040339edcb959040337dcba959040335edcb659040333dcb9659040331dcb865904032fdcb7659040335ec97659040333ba97659040363dc87659040361db8765904033fda8765904033dba8765904033b336f987659040339334e987659040337332d987659040335)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1015e61ffa9a810159765fadac1015d761fadac1014e772fa9ac1014ff65fa9ac1014f6e5fa9ac1015b761fa9ac1015ad59a61fa9ac1015a721f6dac1014b72e769ac1014af2e369ac1014a72df69ac1014bf25f69ac1014ff21f69ac1014f6e1f69ac1014ed4da61f69ac1014e61f729a81014de1f6e9a81014d61f725a81014cd4ba61f2dac1014c54b261f29ac1014be1f2e9a81014b61f2e5a81014ad49a61ee9ac1014a549261e9dac1012d32ffb5681012cb2bfb5681013a772fa56c1013be5db6d6c1013fe1db6d6c10138f2e7696c1013872e3696c1012ff2df696c1012f72eb656c1012ef2e3656c1012e72df656c1012df2db656c1013be1db656c1012cf2e7596c1012c72e3596c1012bf2f6e5681012b72f661681012af2f6996810138e1db2d6c1013861dae56c1012fe1daa56c1012e261e996c1012ed2da1da616c1011ff2eb612c1012ca61ee92c1012c261e992c1012ba61e952c1012c52b21da552c1011d772f98ec1011cf2db68ec10129a61e98ec10129261e90ec10128a1d254ec1011c619254ec1013bf1b550a81013b6db550a81013ae9b550a81012f32758ca81012eb1758ca8101396a6d50a810138e9ed50a81013869ad50a81012fddad50a81012c2a2d8ca81012ba1ed8ca81012b1d2d8ca810119a61e98ac10119261e8cac1012cdda950a81012926298ca81 0x4add846f47d0cb875804032e1d0154fec7f479c32dd4201eda320906df659681b96da3b0765ba8ec10cb965804eef2ffaa68100abd19cc949fc4cc1b93a438c1b54d57e4e8d58c8ec01d50c4107133a00c43f46947147b4a360d5d7ed7e4cbcbbcbb4b958e56853e4d856b51b53c4a3921351330cb762804fe87e87a832d88201db8543907b64c82411a1b54d93b052b8032e15010f9cbfe98a07553a4ec13b5012e07985b070cb8728055acac45dc5010d10f919892a234000013c12d7bd7b4b8cae58b55d4cd4d4e515184abfb6550e410b86428052cc59f6ea54e4156617202ddb656c11220fcb7680404302760fcb9880498d0d50f4036ea441430000007f0400000fc15324ea5ad2ec2bc2f653e3c3f2e1e010fcb828043f2e16010af00b98220402e61481eda65490511a498a642a06616992c112aeda630904f2295ed53d4b5085210806a5d50e41527631a042e5d4a0100ab94c0bd8af93c88e070a607e07c0fcb75805d6e1928100b865406df66168153647ea9854390402f85f80b87328044bca9d4a4adfb6990e41eda63190448c7ac2e1d0a01015ef72ffaac1015e772ffa6c1014fb2ffb6681015d772faa6c1015cf2eb6e6c1015c72f6ea681014db2ffb6281015b772fa62c1015af2eb662c1014c32ffb5e81015f2632e9e810159772ff9ac1015af25ff9ac1014a323fb5a81) (cond (Nat.blt j 7) 0x41f03985bc3d000a63324ea06c0b14e832e4f60d3c83e85c01dc38c9987b9557a43e681da635d4a816cf127002919c01a81accc13a0e99398cb13b0c98f00d965404036615010af00ed965043ad4ffb5950e415661b81ba071074260168b87d65b04e0bf573437547630a04025d50c106d829540a06e765d6810cb82080403b65d41b8d752a07b5d50e41001d9989c74c892e8da17a98e52e0bf92f93e0036e544107306913d743895a5e1419832e54a0123400975220403698d4106242a012e41c58f57601bc19595b107010e9d8d0bf52d4d8d7944e42f9595a2f32ff3734f32e72c2d565af1af3148c824d0b10bf37138f2a941149f00b742404ae1f0b721080524c04be4b606e63a51506c0625958b6dd50e415ad06c2f94b133f5e11350ba1bd2ef2fb36f6304ef00cb7540432dd4a014fdb5d984a06d5368ec13f342100874260582be00cba9604c5a500854310661298ec10a50b3365527630a041d8c420127b0ba64280432d48201eda310904e2a83c21c84201b5d972a065ca8c6c101c5ff2e84a032e5b04a4628000005f06a5950e4160e1220a7b87d95b054b65d6992c15785d3c8ce802a615410a1954a63b056f13f01d909d8c281b8d975a042e5d0a01ed9743904044af51d4c8d6941f8ccd1ccae432e60a010cb9858047bc1b66168cac106e07c27607106f00d2b947132f5b7 0x44d402ea1c01854a93b071db656c1357ac3f1d8a01db8e95b0403f2dd01fe95439072ebfa6c1001a87a48f48fc395bad084fec9ecfd58d51487849b4032dd581480321d4813f167b0e4ea654390459b6e7a9ac15e187b965a045883f6e1e01db8ea6b0400627620c8732805991a918b96a36d7a8ec1db5ea4b07b6d50e416736710ff3e76bf3f53ef3e537d47126f0fc8758040321d5010c87528058983f6ea601663edba439046c10a08f03f6e62013614fb6d482410c8520804d2bf0beedb963907fa8c82412039832e5920100cb964051ec32190a010cb64280723f6da81edb643904000fcb840449ccf402e1d48100a6b30b1dbe985a0402e5d481177123fea6439042e4007b0cb52180549cc4281527431a07a90c4241014e13f83842d8ee0ea0d818a8fc1163462e3aab5d864a04e0b2145f6d76992810a91301745e60e2434d86ea3b04b841c7fa8c4241014ccc6290bc28494ccc1a02c4fcdbccc9c2e5cca0133e06a33cb5da94a058ad3cce8588d3c4cdc3f07fc3b97f47b42e614a0100974310455b526d069475b5d982a0650e982c106b528430a0400b4083f4cac2a446253354ed37b5fd0f60e81e72ff66c6270720ed52b6210604331f90625f73370633ab603a43dcea419819cb841a01a41a81dcbc41e01ac1b01b400a80d898df1890cd13b0de97f13a8cc13c0032e6101079))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x51f31db6d6c16a94ef0feb9880438831d90a01ea6fb5b059f99f19e803aea44100db95504bfb29f6d6c100db755071ff6d681ea95439041bc3f1d82010a22eb3e537f0fea87807b6e4c241ea85439041ec1e43f6e96010fdba7806952e4ec1a76b95b058d03f29da01cafdb5a0401614bd0a048b8d76bb4b317a00394991799be9be06991b9d991f11b10a90902a42a82adac1bb83faea60123b4b3eba6439042dc9c82b0b512c060bdea643090549c5d149d0c2810b10f00ac0b316b0b423e85b642a043f6e1601002fb6dfa9ac10780fdb75805d6e5928152475b642a042a82b42b006ee17a4b07316e4153e93fb1765d281221008d96e111dbb1b905e048dcbd2b92913d8800c87440401d908014f60c8420807a9908241b5d974a047ec00b12305b20745f84ca90617d47e1b00c87428040321d08162877800c7545040321d581017cc00000bc1738452817e0032e950115dcd8bc029d5001eda543905ea89a440029c8996a1e9daa9aa019c199e1731681727344286bc47c06a62c2524cd5fc2a25002e95181168089b400a51700cb732804416b0fdb768044e59db7e93b04c853cc073e0fdb42804b9c7003f6e9a0100fdba404b883f698a01001ec4f1ac059cff059861d7c09d8813d23e001e8fec59402e9d14100dba4407b6ea4e41edba959076eba62c15ea2700cba87805daea1681 0x16fc3002e9d8c1dca7659042ae9db6d6c1edb765907b6e54e411330fdb72804ff0ec832a1ca0100b8722043f29ca01cafdb8a05390018dcc8b072090a35f93e92b6e4c82412223ae0a02236b40a3005a18e59ac92342297f54eb4e9060d5df5bdd4f59a41adbbc4ac2f43ac3b01f8eb4eac3f69ca01eda76590429d90a0136e227ca7d95b0729b656c10ca762804329882015f000581463547963b1bb7b84f74e74a52f1260232769127edba769051b802ea1dc133b2600fdb828041fdb98d8802ea14811ba73f2c8c48ffb6e98e41173547631a04ba616e992810c8540804215042017c4832365d681417630a0403b6e5c143d1b80b974180403ad3a70c985280488489662e9d681761754a63b0404b5737230333525060953943b81fccf4fec8c406286626e62a82dcd3176992810fda64804369906010da642805d802b418347f65ba00dba630558c7a4029951412b67fe7a84be32c3240f00e76f20780fc874805abc3b14e4fcd09cc4281068ea631090401235fe27e62663806d7c8272187bc00001bc16ff6b77a377a4b97c01950c4117d6ec7d3c0194ac019890ea26c00db957042ec3e46cc7dc32e192016a80bd0bb0bc003f97bd8847a5ead28c54f30e76a56a36a1287a0b30d07c3c2c0fcceb51eda9309042b42ac2a524d4559a165c00fc00fdb52057b17f958161e71bc1e67a84a0) (cond (Nat.blt j 11) 0x4032a1501dc8543906ea3a56c1062f92a9f069065007e8186201eb95f8485ba829d5e89d167a87ac06399bf1df17060b018360a372629cf84804897a9089ff8cba9543904fc44c0fcdd61e00eba5507ae950e4161feb54319051a06a869df7003f29d01c6db84a072bfa6281eb8420905f007c1e955d43e09acd7a1062f418236e16f31b373720f872b6e6281eb95439051c4fdc285fdc3dd5af1f6e5a81073eb9643907aea596410a964280401e96ba00dcba10418b57fb1ab42d00a64200432e90a0100ba761050b018ae6e077a53c1365686e62600dba988054e5595dcddd5dddb9dd9f1f6e968106d0650660640dba728043fae9e0100a972206e9ba56c14802ea54417313b73b92a0e954319045c83fae1e010dba878045b36ffa628100edb8007aea196410c7621804036e1581ed854390418780dccb2a3656c10032a18a01628431a0432a10a01eba84390401aeedb950907b6e5464177b6e55241db9fe5b050dcef4ecc321c82010c8721805ec5ca54c681643950b0590e546c172a430a041d0c4201ba4e53b07f94c424100680186d731edb9659042e590a0173352167feba7659042d69dad52c10feba8804c7a44f8428ed9643904ebcdca8d96b042a190a01005dd9a1000edba5059f59bc3e44f42ac2b03f6ea2014b60744f2236060894e13e93e018627aa72456a7b613e676 0x147e3731a606290183c063fd7a002ea54811a677f00a954304c94c44de0e9d091081e99e819a98e18c89d90c3fad90e41ba6543907fae98e413e547fdceba9a04365d0a010d97218041874060a0cccdd83725d60197cb42a065d32cec156f725016d1089dc18b8027a0668c19a51a21b74295af0a51b816062f0dba8580436e94a0136b85a642a054a9906810c98218042614860198cba5a04027200edba70418eb0b706b00eda9704cc8cf018ff0b9062f018ec6803aea5410a2009543504032a1901340329d8011fd76cba5a05db2e568176ca85a05db01d17e3aea14a4106e4bb064b403a54d410abe954309042dc2d02e01d884201218430a05cbc32a08601a8b932a040062eccb418ee6367e40620de6771fa56c10a40019818b932b063b18d1f8803fb2d410fec7680403b1d541062a0032ea1810a1063a8290372a1a015fd061ed300eba830403b2a1c15b9062d032ea5e014e84e64b6eba853907b2150e41ba9320905800cb85605df9de9e0710fdc7680456a3b54e93b07153a4ec1dcfeb5a05dc80dcfe98a0772bfa6c100dc85405532a4e8176d01006f0628cbd418b8072078062d97f9eb003b2e9c1baea98a0403b2a5c15790c76208041bc371d8a014fb07200dc97404187b724c24106394d854c93b05db0400198187a2ec062bc1a4b85eadcb5bef1b6e968129da8032a1581)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x12b906481619d91aa89801844ac03f295012b41372b60ba84280552ea0e817773ed7e7061b444b953d3e300c956e1aa018266e806599690ef96d0fc03c8ad418fc4aa1364ec173f066c5be418a56a51751287e5061bc3188420123a53a1252af2b02b13ea2b97743e0db6e93b0403b5d54100db76004183300bfc1a280b21b0132fb9543906552e4ec1072073b95431904afc1bc1b8fa0ef5afda852dd2d418a7062ac193d0609cf9c182512500dba95053d858550076424056a55e5baeea150e411653b25b8932b10b04190c420100db93105eb61532cec11018227e6c6da85a0449970f8060b4183fa54db3b0403bd6b5064cc2fc197f6e7061cd9df73ae62817a476dc85a0403721581a6dc85a0568c1821060c5fff5fb216810e443b3ee628134036a1501341834caeb98a0695324ec10feca580402e7065b1d6993b33b20f04e266c067c15a0026191c16caa5db9543090402e551410f712e0a00a762180435d886011e976ca95a05e89df85c1f9372bae6c17e76a50dca878076bae62810da842805db6a1681a85cb4b0460da82180486150281076954b30b06a132cec17600002550cc1a8c942a06a32d0a81edc943905695db72568173a954cb3b0406a652006b77802552d8ec14c02e550c167f954ba3b06552d0ec10bd066cc1962065807d801d884810650086212042a1c8601120 0x44c802e54d41068b51a469d5e59f4caea1ae56c121c80187e43f068a9dc819246fe23a248f07b0ad460698018fa1ee00ba85506a12e4ec12b2628430a0418e5135dcae95b0403786f94636773253244ab577241988170175dceba7a040376739065bdbe4187743853f064b41a2376b063ed4f418f7063f51845fd5c55d5e066ddbd5bddec58957d41e058cc99b6754a9323322615064185dcae98b045e41c418e000dc76004aac18a743aebe62c112200dc9bcd295884181db2e16812fd570985431905dac1a3f07776107a5ef067f5d9418f100dca72043729da0100dca74043f729e01061cd6fcb9403729581062b9532e0e812a154cb93a05db6e96817e146f0dc761804187a831b90b05edf5fae968176a831a06ea3a4ec101edded5db6e5681d7eb95a041873029f2e1681a7cb95a04b6ec00cf1afc183d6ff065f56ecfd54ed7ae6150c2417767419343fd524063c819e87300638148818be063881a244261645360ee009853704026151c1064c019346ba2af061e0186e06198183c060a803724c41c54d93b071b6e56811f31f4061dc7b8329d0a010ca621806152e4ec1c7db85a04eca8d93b049061f8187c5a42b70dba768049a69d2e4ec113e4e47a02e43ecdb8e93b055a5594183f3369fa56c1217430a05fec369c8601a7b832a0403295bc6ac060a9bb0196a5a83e25b83f40f6) (cond (Nat.blt j 15) 0x128dd7b6ea4241edba91904de419bc064e950ea42c1543a91b04de5b0f537b0c72108054c6a42c106581ab97d85e93b07fa4c424100f98937b7690639d2a01c41a737bb065b4c062dca8ca95e063b5f841ab5063a4ddcbbdedc19eb1e22301790697a9066f418f30b14b11ef5e1069d48b07a01a8bf48d419316bf1e91eaedb910906171d8a81781abec6da84a0436a0ca01068a83b91b048c58a0c428195431090403be171061069761062fd2801a6b7b3065944062bc9ec9f4bd818e136f3701eb7a1066d418eb0a900edb93052a07996e1cf87b062671fddbafe9b045ac03bb16e78199cf818bc47d069a1ec019624a61e45b673c6ba368367149e019dd27a1b70e7620804bc85c1dbae56812f006490184db803fae5411671f801ce13a85a9a06206991eb0193e082941e419c1ac6d004a11bf5b10f8169656bdcdd3a51d5ad4d8c185ec41aa5064ccca85b93b04182e7b4289c43cc029d89017a515ca14c6810a72108048590c28116c455a018f80058c35671f4e953109042e40065ec18f5531b90b04c0b7006cc4fcf4771b55a70ee064a6a32e5681067ef72550e417a90608c1a6d068e5aa4cdce55cb418ab46ca76d95b069db256c1062bdd4af33d53fda8e95b072a3a56c1065cc18ed0da8628043a43fb29e0100b54310550ee46c1543b90b047fecb439047c04f19c44f43b839c0 (cond (Nat.blt j 16) 0x10e07b8064d93dc19bc060c01b247ba26716c681926728431a0459018611a517e20369d8a012efa7dc85a069f725681060884f7b724c64113a066b6a1724ec1b953109041f0006ae81822066b9ec82969db2d6c1064cc2a45bc5845c01af106bbeea14864113717013f0ed76280401bc4900b47ac064a93ad7d019344f42326247ae06ae0a064b0899ee1f885a4780197023c16512b33116a139feb5439045ab61bad6c1a86cb5b04512b062fdbb49d81d435c8420100b9313041c4035d8901060c01ec4d04bc5b4192a06b9859c59807fd06bc5e9c1f8594192907aa7d862a04af41c1fc81c40420242ade8c19214e206ab5fd419a37fb06bbdf8c6ccec4ca49a917f15c8594c28106f0095303044e8cc71f6e568100ff029ddfc18fd4be06aa5fc419a34e72255f77a11af2060818ed2b922e2bb2ad334006b8400b953105deddfd4b5ecd2e57c57cc3721ca0122c12900fe01aa57ed065f5dec18f94ba5bf0a34ae065fd38c8857cdeec19ef7f306b9d7ddde46ac1ede0649418fb063a4ea4ad4c8498892b77e93302099419e9065d4e982f82a54b4e901a048832e9ca011f93a614c424100a872204cb1ae9ca94c681064ffb64c4241ca5d93b0403f151fb01ae0774063c92cd7063d0e88be9f881f0031d890123a4bb00ba933041a7c7e4065d16d92956e818fa1f85ea7703652a2 0x41b6506afc1a21067f4026148011284686f858d0c32e996015a720357a495e007e0060e0614df95e55dd1fea630907ae98c2411cc9488bfad8c24135784000ba63304187306dcdeec18334effea631907ae98c6411f73faa6812ff062987f3fad8c6411fd5bb1f930dd0d0158ded968832e5d601061b41b6d060b4dd56fd6f4a068b4b2188403ae98c11f51f81002d8c4c1ba631090418a036f1f81f401cfd5a87cd5a07dc85d8c281063ea98ecc2c10018e67fc147c1cf0dac6014e8186506d9418250688d0a07b16dd6d57e4365cca010689018e47fa0097313065d2e8ec11ec738367631ba0b040dc75439041abe00cb7520404665327a7064fcd9402ea5581066c8ef819fa06b993841a6206bc1989593b6994e413fe066fc19bd6235234205b73ff87cb95a07236e568106a014b01aee26a060d98f019e40ec06a64609c98bd04011801871edb9319047d818c8f005292676397e10ba8728041895c8043c5149c9958dc7bcbb55a427212ef061010ec6c1f809b8d8d45262646361ee2ec1612a11604c399ef8193c4fd06ba01830066f9ff81a32060d81b2a185f4032a1d012ed2f90b2065845f430659c193d064d459cfac588d8c19b3060ac590d0680a8c85d93b040179dc7eb5b045dc8d004367d352123f6311e92e713c27c1ab060a558c4ec4e49a41ae3060ac1afd3801d48481))))) (cond (Nat.blt j 25) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x10ca642807ad9082417e200eba65059a419bd2a62a72a92ab01494182e7f26b475ba64a065ee992810db98580436dd4a01859742a057e17d80063b018b67ec0874208053bc019080c1060f18a01b7557b0a8555d11b8182a00dc9800419fd06185ff4499ca98c681edca63904927a060849e7ae9882410c9752804325d0a015efeb97439057b373fae68185ca62a043f72160101d72d928106da55bc18a87be0fdc98804372616012725e397cb64a041baf06bfc9bd79367ae9e815e526c06a538dcfeb7a07add50e41013a818b706285edd0ec021d090153c26f060b836ea56010dba928052b8182806780186e06bc10f41ae4067f019e2066e18e3236e9e816614b900db63507f6d8c2410a15e6edb310905b801a6ca75b64b0430087212054e09b5ef96d00061dc1a693a77ad0608419b90705435b80952108053496540061d4021d488198a752a04329d4a013ab00c982407729d0e415ad0c9210804e8a4a9d06813a3012d9fecdf11f5b062b41badfdb63190418d8991d509818e83b1012d018a17f5066b4186bc54db3b071761d28100edb33057db63ae9e8165352377d5a8060feb310906569d0a810c52108069cacc6c1eda7439071769ca81015d41b21063881901a325a000b9750041afc00db75404036e540106785f9419a95b1453a1e0fdc75804371d4a01069e54e0e8c180183b 0x4361d0a010ae0a15a5061b9bd371fa9ac16f75ae13c12706b9d8e836e5d601a9752190617658a8167d01fc57d01827064e61f2d9281060f800638dabdccd8ac032e608100dc9840510b34f806dfc1c235fd071a41bb506cac1d4842015fd6a077e63207206be14edba01b3800b653104193930192d6a5654ba3b04032d940187cb65a0432d94a011a4652a31b0418227fe57f00c963304bc2e5ba8ec1dc6ea3b0763ae568187dc65a041aa100192c06ed1c805f5ff1f9a5b2e8e81eba32090403795725ed063f403b2e8c100edba305bedbcc3721d601069e818f8d8eba6a041ba100d8654059b01ae40018f306dd402d90cc1064c002d90d41062ac1a6366c6e9069ac18f306584c9818af06f8802e98dc1066c129fee990e414a52e807c07a5a5d72d2c10dc97280436802e8c4c17b45be5bc0018fb5b7063ac1b6d067ec2d86008752404361d4a015b96e7729631a0561836590a010018e606da0192e0d864280418a37e9759642a0765bacec144037259816e00dc6428043b61d6010fd875807193acec1d8ec96a0763fb1a81ecfba9a04006ee8192a2ef063a969818ba06cf0025d95c10d975280437259601628626985a62b0616590a81a62b31b065932cec10678c052b063e018e27f80635a247c060e10068b032dd0a01edb7439041868634315f0186e06e8569c2d05060a8b1333d0) (cond (Nat.blt j 20) 0x76ffa9a8147f01a931f65928106bd9bf8c8da901ec05f25b80097525041c6906a0c87518065d68c6c15b30a1064c01ae8065d81bf86f1066f8192e6b25bf5e00b376472e5e2499e5787236e5a81dbfea9a0579d7c7723a9ac1d64ea3b076e7a8ec106bff17590a8113da972109041ab546187b932a0400649c1abf065b41bef7eb6e876506b9c197d06ec5cf41c7706894db01925070f8032e1c0176006b81bc01a3c067881972065e07772061308061f86141bf82432590a017c2942a0196d17b24a63b0a463dedc9639059cc3d179dba00066e54b81c3006adc18e37712c1ae3065a41beb070c81803cdb9d9a1ad56f1cacd8c19bf065d56cd90ee86c1068e190ee82c1065b41c3806f8c3e14c45d9db580cb972806592e8ec10a207f141bf105431080419661740875218048550c28163207b63466b5bf001c326356b1701b6378006ab8196c070a5d99da170ea6be0659819b60709c036e608106ae57065bc1ba3062ed8fdda402e9d94106dd019ae072b81c2f632061c002d9514149a06ee41b3f1c183f0dc852806172d928106fbc1be56ab754ba3b044f97f831396fc167165973ba1b040065a019b619aa458da9dbe818ae1320019ad061a419630e006ecc1cb9962ba1b041a2606fe4196606de818b2064d81bb806de019b40709e58ee86c1963ba0b0401d8c4015ff061e418a9 0x45dc0067f81934066b1b068d16e0197416629d0a81070c419691eb067e4fb019a900dca9404f945b168c79fae9d0e4113d13a0658406631e83e95297726e91803260881065f4f883f720a013e016d001cba066841b39065cc1a2d067dc192d28e91aecef8183d06fa41c2b072e018b5974a63b045a480658819600659837260a013e4754b63b06632dd681070bc1bbb6ac854a63b06a12d8ec10cba858040062b41a25067bc1925008742205ac8ed4183406f801cb1065e01b30065a81b6c06cb019700c9842804f885f60a98c6810f176a0a81001ab2543760b0466a352408fbc07e2065d819e81a517a72992a631a042e9d4a010cba928041933018b53cc6c85900074e4187d0678da9d3fd2940321c90106f91ea8036e984100a6313041b2a7b8063d92c15e819f6060b801d50cc1063ac1bb14ab06095dee9950c2416ad2fc982a31b0432084201018901b27065941afd4f77a306c94182167f066b41c373a2105067f41cef575067c52881c2300a6543055f16f53f419aa070b01c7b579097d8b060c01a70679061d11f06f99f1f8019400658c1afb4f57a106c8dffd9f419ab070d4e8367ae9a81a6543190419f9073ad5c419ed47e06e8c1c78c7db65a04036e59c10a00db971807ae8c424106a9c18bd971a30b04321c4201017e41afc5eac7db64a0418bbdb6ea3b057ec03fae941)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1072d019f206ea81c6a5a4064981d2b064a01c6c06b981da6069a01c7c067d83aea5601064a4d0719c5067a41ba50dc95280419b206ac2572dd281743b61b040067bc1ab10c98328041b95ec03261501066008752004f527610a054a0c4281dca61090660e986c101a910abb6d8c6410660627f44230edc828040067881b7a068a01caa06799e908988a08bc31018204275be06e888a9f90906ed82072b03955d8e01a801a77075dc19e106de5e8c89c8b80298c541a63b31b0488d091ff41b7f0678d6ec89df84606de5fe58f81ab106dcc1bb35641b76f93fc061ef23699681c9da65a041c7166206fd5cc19e5dec1a690c9520804036614811e55eb06edc1cb10768479c0069c01d7022d066f81a7e073c5bd0fe41aa61ab141cb4072a8fdc1876071b81c2272d7703fc3fe3fa427610a055d2986c42c1973cb1b041b290019fc071f9dd1da42e6e990c641001ceb6ee3f1061c01bfc76a0698001950cc1066dc1a29064fd4e578d300a64310402e98d411f506400ba43104fd41a22065f01a3417406dc0d24fc8685db81d30539156b0376776509980fb1ec8fc07f8fd0fc41af83f306588006cc4196b1a11f13ef7b1001ce576413d1b21a1ba754390401f03f11437260601068841937066bde068dd6ec197720516f06dac1c35065b419fd5a81651ec1dcf662990681eb64109041965 0x1068f41bf5068bc1ab30739c1af3077cc1a61067fc19fd67906a77c071b40325d501068882f818a24a106dd82fc80e0067901cee071e90fddac38438838c006a841d2307a06a063fc1cfd068ec1bf3072cc03b69941064a0196e075cc1a2c06ac01ce406bc01df0062a81a3c068f81b78074a81d2807491fb41810c5d82c1ed63109057068c0187e47d06fb01d75077a019fa067e01b72edc643907b718c641672063060b9cc6d82c1065b69d2d8ec106595ca74a04197b729da41064f9d0ed82c10fdca9804369d0a01060a7f98c4241da7e63b0418f71c36a14a01478a85c64b044c0372a0a010982108060a9cc6810019af42a065854a1cc6810dca8580489aa1318ec1a8cb32a051fd0a40064d81a26074ec2916c58064f0206fd819e24610a9067d80064d51b01a67073a50063941ce3074e81a2106ee419f3061c41a2506cff176a1281063f8193c0aa730528431a048c832548601066e11e819362c19e206ce82e9d0a01743a60b040069841ce368a073adeb81ce5073a418bf072f418e9067ec1bb306ac41db1061ac1d340873108043f48067b865a9064d028419be06af019ba0ba732805d0e986c106fb3b69cc641c5da74a040068ec1cbd1018b9072dc1a6b071fc19f9067b4183b06ea419b7066d41ab50cba958047064b061400f6068e41cbb00a6435041ce27a50738018b6) (cond (Nat.blt j 24) 0x1060b81af10689c1db20fc264068951fa1298c681066b818ea069f93943f0a80326106010af124068fdea41f01c6d066c44942984a01a3d06ed53d41f41f80737076c41a78070c01a6a06bb81d226ad074d01a7c06cf01b6c078b02ddb073c81cf0066b819ac064d01837073801a667873087a82c02a614c100da852041c72102ac2a848019ae06dc819b20a3064d81b38068d802ea10010b0071a7176e1281181d6a001ae9073f42c9aa01d2f58192f072ed906cdd50dd86c118210c42017a1101daa069c41c290698c1b6507894dbc1a75069a418b74b6070941b31068c41f83e1ec03dea0ed86c1075a11cd0a0c42810019a80f3077c81cac0f8069992cc1c220f1068c03c8072c06eada881d290ac401929072d530fb7a7069b41c250739547625fe076901d21441ab3074d41f01931074bd7fc19a1062f41a71531760b055381c2607080187c06990196800db633052d83f260a012402a615c10668c3b9ea01ded072841c7b071e43cf2369d681063d0d77827d7ad0619139262e9d281689bc1a2b5e80f9c8dba5a064a94c681a54b63b0769798ec1071ac0101bf6068e880a1064c01d7b069881bfa068d01af8077e018b2069981cf2c9da85a05dc01c717717a00eb06e067a41a2506df41a5cc6982c1005075d81f99d01cfb00a65350418fa073ca5d698ec107294192b065c41d76 0x400748172fc4fd0d4071e0aa44a01afe0768049c4a41b3c06cb81841a6406af01def075e8abc4941da8061adad463dad134f407180b062e9ffe5d68cac14f74f94fb32506ffd3e01a694fa0157c1afc075f9bac1d7206ae93d5acfae994e41065e41971075dc1cfd12e0132f84f906be81d7c06ae04d902a5241c74201d76065e1ac402e990c129abd3bc18b5101da506bec021d49813519854f300975210407ea4ed061b8196c0087546040076806cc1af61b200c2f14f212f0098521047a86dc8071b09f41afe06c895068e01af2075d01ab006ce03e401d50c012a2075f41d7b06ca4183e1b76a8ba6430905a9939818ac146bc6b8365486010097523040365d5010052ea4eb00dc982041c6506bac1d6d06aa5a89a8538418a71fd06eac9d83d43d03d81b2939eec7e48c802ea5d811fd1fe972b31b047fc02c1ae8075a81af8074b02c419b6065981d640ef075c81d70060d41d3411a066f019ba6314ee069e818e84e7070d82cc1bbca85b63b041a63069842cc32ea0a0107012b1a5078001db8069fc1c37069c48077843068a52881ae50759c2b81963075841af5068ac1d2906a8c1d04081a77063953901c3306ee41a61068fc8d42b04981bc19b71250669ca812953ec00778002a18cc1181db6069f41c35069bc1c94a18c68100a8757041ae10758c2a8193f074f43a01d6b))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x41a620618007b8501b6f076848e01bb1771077f43fb1d601c7eba6a041cb9c7dba6a041cea076801af6072b9aa0192c7797a9005210205de432144201064c89940372618107ab81866076d419b7076c4196106ce41dbb06bc41825246f418646ee6ba060e479a6168c6c1859631a05793b6e8c6410609725b68ec11f100eb9650402e58cc100cb961047a01bee1b306fc0006d85ff4bf81aeb0728d9f41cbf201cad22a06e8ddb81929072ac1ba156606cc41db306de41e2bfea62190418f2c5d972a0430818381b606fc5de078018e71be001a2e267620001b3d077941dfe7aa7737ff067ddff4006cb01dae06dd01ae6071f81aea06cf01b7c06f7f80064313041905181cb9071fc5e01da7066a418a66e206fac18ff6e177476876a0638de8845602f8c5da62a046ec9df593acec12f40020c1c7c06b881c7a06ca01daa06b0611750769019a60628c18fc644c91d81c6a5fa067c807fb06ca4197d076cd3f807cc91494b701ca034ac47f81b3213006906c981da806b901d282312419a41fb6bd06f988e1af13f018e20c9b5b00975270419ef23b068ec074c8948c9681c7e06cc07f08bc71f906c901da606b8819a26bb6ba4fa06381506cca1f2e92812ae381b6912d12c12e06d841df4471071941c37413f819ed1c361c86014fe97ca42a053fbb7290e41069b018fa0708a9932cec1 0x1073c41cf9077e419fd06cdc1cef76f07a8418f5075c419b5075bc1e77061c819f37b0075e41869077d5ba41975073dc1c819a506cd41b3976c224060ac182c101b210619419e3065a47ccec41db77432d8c60107aa088818e2cbfea6a041bc07f306ea81dbc06f7c186e079d0186f06688187906291eb8fdc2071881941a641ee1e91ef001ba9061941b33073ac1b79077ec186d274568c8db65a041d62069d0798032595811e60619818c7b20a58c68100186906de41ba506399ed01e7906ddc1e21063b41d6700c8654041d64079b81869067a9e9c1860069076d81b2c06cc818f826a264dc9ea6b04884187d56c00dc870041daa00c96540432594a010fdc878041cf3074e49b8dc07b5fb14f89c09c80077a819ec077981b2807381ae81966073a01e6a06300ba86504197506df41daf078941b250618499818bc4c1ee206efc187a2787ab77f5542818f14f6dceba8a04186c541a6e061b488c9cc032e59811418370c025951412b61f0070a1f9c8e8daccfc0079a41e63781d7f00a9637041b68077a81c2a2241f0061c8ac0006d9c1de907987ae58c641a96310905eb08883008f41bb67a107ae41871331079e018b3077801afe072d9ac0193c072f99065b01b64077981e3e073c819fc181bf2076901da2064c818fc0619c39c886a590c641c5d964a061ee59281ed9631904192c) (cond (Nat.blt j 28) 0x1066e88a41c602a03e772d33b5b2066a8197a3623b7064d8006dc41d290ac077b41933066ac1d2b066ec8a01c3f07aa018aba975419049d81db8065d81a2c7e9001b6f0749c2a81deb064c419ad074bc1e78dca63190419b6070901f240c9732804f8019a5065d4cf4ec819310029c19ba06db01d24070881f2206da9bf9fac19aa070f8a06fe001d0c4c177b77c0dc874805dd01ef277c77d07688326d725064a01e60776062c01c68064d317661281074f400609c28c1bbe06bd01c3c077b3236e9a81066d41de3077c41ea7069631a10b05c881de6edba10905da08e4197706aec1d39062af176dd281064881e2e001b63073edbd41f81ea3061f5c281c37077a41977081bab067fc1e357bc22315a809fd7065077840078901a2606fe01ef87e1070d01b62073e9bd01f419b006ea01e2a07a89f99f9c18ab7ffa64310904195ff419dfac1973a9852190418a601ff81e81dbb187d81bb50779c1d2106a070073cc1b3f073ddbc4197d073fc19ad774077ec1e7f061e4187a1f72a00769c1da1220067ec700edb65047f81959ec1dbe06a9049e994c4241065bc7c8edc18a21f8572829531a041d6cc95d63b0404c1b3a073c9bb01978073e81ba0078881bb0079e81874063c5efc1ba2078b01d7c061d4c073f03c7d965a059fc0441bae063bdef41ba0078a81872281d24dc65439041ceb 0x40741ba8075801bee079c0a065a419e207588e0e3078901ee8082a9d901e261c0701ba7074fc1bed079bc9065a019e10758438819f10718c1bfd078c419bd2a206fcc1ba5065c419f32a9067d432e6120107290b8018bc07abc7067b81e76079e01e221f5070b01b320f87428045064e8ac0193c85c964a043060f4196837406da8a84db0c8e5d6e92c12a4002f419ec076066a01df82a92a000186006fb41be7079a4a8c2f019ef06dfc196b0639c1ba1074e41962066fc1d6107aab72990e41067a019f02a906ba0cc82d0182b07290ac019a000183e079c41be7079a41e6f505070d57e82e819ed077ec1b7f074dc1b7d06fd41eb60698c19320798418e533d061981b69065a403b6e5413a1075c9cc818a1eda621904193f062c81aab06ca41934062cc18bf3b0062d418e00b5001be2079901cba705901a60078f800b6067941ea4067a41df706dec1d3306f841e6306de41bf1062b4193d3819b5074d41965070dc19e706384ab41ae32a6101e6b27e85ca64a07a990c641278065fca9400b3067981b7606de01d30077d01bee062a8193a066c81d320658818be062c81936081e3a6b50ea238068d000b2067941b7506ddc1d2f077cc1bed062a41939066c41d310658418bd064d41e71067849070cc1eae18f8432e5d201064b06a974319041d5042010043102040066c01d32079ec5)) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x1063fc18a006e8cef018fb065c018fc3ec0f10018770f3068981bb8075c01b46075c819f2065dc1ba600db980041d77741e33062e818ec07bb9fb01e7300a6531041a20070c01de231fbb21f696c1077f41bfb079f41976063c81977070ac1f35077b4196a73f065b018b1065b418b306dff235d4a81063e49bc9b80241a190ee067f41a21078bc1c29078f41bb1063b4197d06dd41bff063e4197107ccc196808182c76f069bc196a077ec18bd2e00019d80ed067f01ce806ec0197c067f81c6862d071b8b8c1f640cb9328064c6e82c11019fe2c1cae062f418e61818f6065b81eaa2ed06df0dd01d7007d981c26078e81b727ec731ba0b041bfb079c41e377e4066dcb9419b53e607894ad402e5d5013ff0018e707bb43063a018930e806eb41d6506fcc1e75070e41a71265065b81df50679c1a6987c965a041d6606094ba02800060441bf1079cc3981e271fa067d41c3107ad019f906eac1d63070841e3506ea41e7d34196c3019e10679419f32a60759419750719c1bf7067dc18f118ab41ca92e50638440c2767072bc186433d065bc196037b065881b712a837332a24ab000e57c19f406ea81d6206fc01e7230196b067901d6406fd81ba8065d019f62ac0e1f259281067dc18ef072fc19e7075a41e7b3c1e251f8070bc1bff066c41f419af077fcffcac0cec193e06580ce072a3 0x53126068e41c3107acc1be9068d41a250769419b5074841c37064c41a3706de4bb4197e075bcb9c3067cc19f106a0bf07984c981c7700b643104ba95f81c6e13d62b36d62d62c00607ae44901a3706f9d00688c1da3066cc192f065f01a33070d41c3f079cc19ff00cb87704607499006e881e64070b81eb007bfc03a98d417e5062801d6d13a066ac4c4edd0c419ff97ba32a04ebc325c860143a579001d22301b7e070e81e6e2c19fa37a068881da407ed43fc1a32079801c2a07ab01be207beca07bd41d7e00cb9800419ad141a2d073e41c2f741ba0b043079d81e2a064d4197842c4370c974180588419f9067a4ec419a5061e908418f406df40063e86075e83ec2068a81c2c321069f0c8c18390679800fa068b41bbd141d79066a41925065f41df5063e41eff063e81cfd1c1b79070941ea77ef00dc872052941aa2076a01aee0758b63a596810758c1afd964ea3b040063d41efb063d82067e41d7b073e4306dd41c2107a8c1c69067d5fac1c67069fc9cc1d3f0788c1dfd061a9ed41a772af274075f55bc28dbcdc841afb0020f5078d81bba075c81c2007a88197b065b818ed06dd80061e1fb81e750f4078d440689c1bb9075c41c2f071bc1ef063406e0688c1c3307795f3dfc4d079ec7076b41d73067cc5065e018bc74197b06e9c18ee06b9c1b650c18ef075e418f1081977) (cond (Nat.blt j 32) 0x147f329a64b31b060a50c681829641a07b6e50e41ba964390450019c1bdc065545dbb7219641edc95390418f506ce804c194e49706f6c1f690789c1df50fec728045bf1f6a5a81734c76eb5b0457b41c1c7c12707883b6a54e4101872606454939d3523c1acbd5de018700719b2e7ad6c1072ec1c6b076841d27078841def06cc41b3307afde85de5de85a8381e9c1b17cddf2992d4ec100ca865041ce52f8eb5310905ebaa1ee52c11201bc00a98220400c18c1c69009541820008502dd90a0100649ec00141efc0096c18f2061f4021a070e80201fee00906be00201b7100706dc80181e3d005078f80101e3f00307ea000c1fb10044929c0343072ec03c1e7200e07be40341fb000d2c1c3700c0719002c1c6500a072880241ce90080759001c1f630097653040141f6700407da000c19a3003065e000819a2001f3607cb41d34070f01a6607af81ca41312ff781bb01fa00a9747041d7371207b9c1c3d2c1825072841ab9075e41977068a4193e141a27079d43ec02590c41a964309041c7b5a787b942a05ca8007efc4b0e07b8c1c391c3b21d601070d81eb8071f98074b81baa060801ab4075d0187fc8eba6a041873071ec00c840c1073061cc18ab0c85218041f2d079a43b01d79068ec1bed076941c6307bac1933741b35064d0dfc02e58c41064e0ce43a81ab800807aed2068a41dab (cond (Nat.blt j 33) 0x440b9075bc010290edc00c3941cf10020e406dc000b10ab0ba0e10bd0af0b60a6063a56801c81e69281b2ea54c64106ea9fd434f72a546417ad7f2002dc2a03801fc2c819750b40ad0a60be0a30b857d06f079e0187c064e01ebc1c1a41dac7ed4930ca932805ca4c42814aa4ed46c1729430a041e26436510a0400a30a20b80a60bb0b157706907981fa1b9cd9445eea54c2410ca9828055bc7369002941d82d829c1e41ec2d428c2c01e82a82d01fc2e02dc7095d01981e6f1b8774401e3d3627e5062f41b7f06e85985fd4da1719ffc1d01ce964007e0b00a20a9079573065078f1f9021d47a27e6002a42882cc721ca50c681ba943090400b10a207407607a0b20710a40ab0ac0750a607f0659c2a42c10c5942c156e060079a4186d064a41ead1b276e078ddef9c2772a596417832a5ca010ca942805aa94b53b041def550594c2814b3729410a06a52cc6c1001a02a01e41ac1b429c1d41b01f02981c42a4c437566601e611aa766feba95904c07e89b7403fad541078b5fa803b29d0107bf8032a5901dca95390772a5424106db44f98c6542c17e07b7dca86590729b94ec17e8321072c83aea0a010019c1f9d07d06e06006206607406b075064cc1f01854ecd078d85fdcec0321c88107ddd04818397ab6aa3285019b80cb94280552befeb531907fad4c241db5eb3b04194c420152f 0x10040c1846219430a0400c3f81a620050671330a900554e4a900606a0da9218040103f900031240da9728040091128380081ee1001a04b019100fa0f415e067540372a001074edcb8973a0a82108061d2d4ec16b30025c91ef0036d8631b50b0403111235c3cc3c84943fc8060e0250c420106fb01e02a1d0a010da9428041d32eda9659041eb5003483faa5ad4ec10030f17ea008581d7700a0bf3a592d4ec100a0bd3590ed46c1008302ed90ed42c10070b91230070e000b953304021106cd401c3a01a2d0070e4065dc0181f3c008301d3d0072c1daa006281e230050b7073a00102f01ceb0040e806f8000c283b004079e00))))))

theorem ok : empty (outer blk 34 700 35 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 34 700 35 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v581 : CC8.value h 581 = h 2 4 5 := CC8.value_turn h 2 4 5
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v292, v871]
      cases h 1 2 4 <;> cases h 3 6 7 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v581]
      cases h 2 4 5 <;> decide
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
