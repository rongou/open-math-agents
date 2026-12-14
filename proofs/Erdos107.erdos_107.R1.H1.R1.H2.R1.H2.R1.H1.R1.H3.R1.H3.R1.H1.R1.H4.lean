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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,true)],[(3567,true)],[(292,false),(871,false)],[(292,false)],[(581,false)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x11260b863280401240a863280401220f763280401200d763280400fe0c763280400fc0b763280400fa0a7632804012e0cb432804012c0ca432804012a0b8432804012809843280401260d743280401240c743280401220b743280401200a743280400fe08743280400fc0c643280400fa0b643280400f80a643280400f608643280400f407643280400bc0a632080400ba07632080400ee06432080401003fb710100000033c100fedb404007800fdcb104007600edcb504007400edcb304007200edcb104007000dcb8704006e00dcb8504006c00dcb8304006a00dcb7704007400b987304007200b987104007000a987504006e00a98730402c02e618c100900b98610401c02a618410018402e1d94101f00b8761040741880261d94101b0600098763040480372d54101000dcb53040680261d541013008765504044021d94c100f008764704034021d914100b0087643040000009f040372ccc1006008763704010021d8d4100000003c100876330406402550d4100000007c1009872504006500954230400630065425040200218c88100600763220401001d8c8010000002fc10065321040540250c80101300843200404401d0c80100f480150c901005005431104028019084c1008300150854100628015084c1003005321504000000ef0400002bc1004321204000000ff0401508141 (cond (Nat.blt j 2) 0x4026926ddb5421904026726bba54219040265269f954219040263267e954219040261265d95421904023f263c95421904023d261b95421904023b23fa95421904023923db85421904023723b98542190402352398754219040233237e654219040231235b65421904022f233a65421904022d231965421904022b22f7654219040228fe93219040226ed93219040224fe53219040222ed53219040220fb532190401feeb532190401fcdb532190401faba532190401f8e9532190401f6b9532190401f498532190401a5edcba090401a3edcb9090401a1edcb6090401a61aba98760904017dedcb5090401a21a798765090401a01a5987630904017e1a39876209040175edcb10904017f98731090401b295431090401bd98421090401bb1bfb5421090401b91bd95421090401b71bb65421090401b4b5321090401b295321090400ea0fedca80400e80fedba80400e60fedc980400e40fedb980400e20feda980400e00fedc880400be0fedb880400bc0feda880400ba0fed9880400b80fedc780400b60fedb780400b40feda780400b20fed8780400b00fedc680400ae0fedb680400ac0feda680400aa0fed7680400a80fedb580400a60fedb480400a40fed7480401340cb63280401320da63280401300ba632804012e0c9632804012c0a9632804012a0d863280401280c86328040 0x7aa61da4100cc0cd76a61da4100cb8ccf2a61da4100c97b72e564100c8f72ea564100c87b72dd64100bffb72d964100bf772e9964100bef72e5964100be772e1964100bdf72dd964100b8bb65d964100b83ae5d964100afaea5d964100bdbb61d964100bd3721d964100bcbae1d964100bc36e1d964100bbb6a1d964100bb2ea1d964100ba8bbfa61d964100ba0bb7661d964100b98baf261d964100b90ba6e61d964100b88b9f661d924100ae7b72e8e4100adfb72e4e4100ad772ea4e4100acfb72d8e4100ae0af6a61d8e4100abfb72d4e4100ab772e54e4100ac8ade61d94e41009d3a6190e41009caa6190e4100ab0ac661d90e4100aa8abea61d8a4100a8772d4ca41009ffb72e8641009f7b72e4641009ef72ea4641009e7b72d8641009f8a8f661d8641009f0a86a61d8641009cfb72d4641009e09f661d94641009bfb72cc641009b772e4c641008daa618c641009c09d661d8c6410099f72d4c641009c661d4c641009be61d0c641008b26190c641009989ae61d8864100a9bfa54864100a93b654864100a8aea54864100a82ea148641009f898661d4864100a87b6508641009feea508641009f6ea108641009eee9d08641009e6a5d08641009dc8d661d08641009d6e9908641009cee5908641009c47ba61908641009bc9cff9508641009b49c7b5508641009ac9bfad508641)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1cbd982a04047284b632a0404704a954b632a04046e98a632a04046c75a632a04046a84a632a0404684a154a632a040434439876952b040432437876932b040435879642a040460433879632a04043e749632a04042f879532a04043a473548632a040426768532a04046c424768432a040468832cb1b040467842b91b040465469542b91b040463942b51b040461842b51b04043f642b51b04043d461542b31b040436852a91b040439842a91b040437642a91b040435439542a91b04043342a631a0403ef873951b0403ac863951b0403eb872951b0403a8862951b040429842951b040427742951b040425642951b0403a0864931b0403bf872931b04037c862931b0403fd421542931b0403b9879631a0403f9429631a0403f7429531a0403f53f9542831b0403ac768531a0403f1428531a0403ef3f3542761b0403ed427631a0403eb3ef542631b0403e9426531a0403e7421b50b0403a3872950b0403e3421950b0403e0321950b04037837d876910b04033a862910b040379879520a0403b9421650b0403bb542610b0403b53b9421530b0403b7425310a040363edcba99040361edcba6904033fedcb76904033ddcba769040328edc9769040326339dcb976904033eedb876904033c335dcb876904033aeda8769040338eba876904033633bdc98769040334339db98769040332337 0x4043b43342d23f000003f04af0a989c0a810d144a400ba8740449460ba7648042dd90a01a76d95b047a3b654c64100af03e92d95b83c0cb8053fdcbfeab0404e4cbfedaa04053bdcbfe9b040539dcbea9b0404becbfed8a040535dcbe98b040533cbad98b040531cbdb98a04052fcbda98a0404b4cbfed7a04052bcbad97b040529cbda87a04053398cba7a040525dcbfe6b0404aacbfed6a0404a8cafed6a0404ecd97eb6b0404fddcbea6b0404e8d97ea6b040520c87db6b0404fe523987db6b0404f5cb7da6b0404fac87da6b0404f8b87da6b0404f64fb987da6b0404edcbad96b0404ebcb7d96b0404f087dba6a0404ee87da96a0404ec4f1987cb6b0404ea87cba6a0404e887cb96a0404e64eb987ba6b0404e44e9987a76b0404bbdcbfe5b0404e0876fe5b04043e76fed5a0404b5dcbe95b0404ba876e95b0404b1dcbe65b0404b6876db5b0404adcb8d95b0404abcb7d95b0404b0876d95b0404a7cbd985a0404a5cbda65a0404aa876cb5b0404a8876c95b0404a6876b95b0404a9987a95b0404a2876a95b0404a5987a65b04047e4a3876985b040475dcbe54b040473cb7d94b040471cb6d94b04046fcbd874a04046dcbda64a04046bcbd864a040475987a64b04046e473876954b040465dcbe93b04046f987a83b04046846d876953b04046b874953b040428864953b04043b) (cond (Nat.blt j 6) 0x46887a82e9d0a01561ed93209069d364ec1013c0fd984b42e464ae01d42ad79d2e8ca1b2f8701d85a90a12f93893a9700dba61043f2e9a010bc37433a2ec0ba8548045cc53e5408942e190a010c698fe8fe1eda8e95b05c0e3005c02ea1d2013e1565007642604299a864a93b06df6a1a810ba862807b6a14e410d92a54e810028bb654c24127b0762108058a14c68102df69928117100b7422043f2d0a01011e92e8f803f2d520147d2ad0fcb98804a81d073000004f05d4a52e33d6b9284bbc3f2e1e012be4ea32c000007f0529f69ba56c13e016e5300641c288ac8ae04e82e990a013b123906beda8659061aa54e810a90710fcb76806ddb656c1005a0c903f2e9e013b6e9d9641bad954a053ac29d90a0116a23006a015f8dd4bfc029d944100a76530402994d0100a6544042994ca010ba752804369d4a014e25204fa07800eda7504584bf43f2e9201e95320906eb5d9281d76e95b040414e4ca09d16b0ef08807f11896d04903e110c41403252bb0ad1fb582e5d5201394dc9c96a8ee87f91816c8488f0875328065d698ec1003fb2ca010fecb68043fb2de010fecb88043fb2ea0123e3052fc2b82b20a41f24ee37b6990e410b8754804400a6545043dc0210f04d1c3c427807a24000017c11391f1eda63190405344a9251fcaec4acda4677b6a54e410ba8648043bfb6a18e41060 0x100864220432d90a010cb8428072dbf96c1b84d53b052df59394ec1b7d642a0432dc82010cb721805ca10c2812aa436510a07b6544241004bcdb7b618c641578014b440fe37b63a649532a049801dc32e1ca0136901490cd14a83d17f4fb0ce19c1280b90b814999e07a03a03c45c03d48b03a432e60a010e6327010d98e4b0aa6353b437e37c37600dba9304b8d4ac32e1d201126364cbfe98a04db55bc7b5500d8742043fae920153d14ffc3e47e55e4aec2b89e76ea546411be74a952a041bc32e9d201124015dd0b58c001d908813aa2ba3744ba6793f600da95306d3654e811b8fe953190402a1d0810680b400a7640043f6d35d8a810cba4280432e992010cb4208050a994281ba6e95b0404ec2fc52842e4e80710702f00ae4f60ad0e3653d0d8834200600f60a907bbad874a050d45fc05d3c94990b01b93a8be81bcbb82ac3857f53c0cf81c4cb94e8df01c82b13d13993e0d5a27c74340790f4324082f9b0762ac0e6036a190e411e80600e406400d953504194c42012bced93109041889c403765f71780724f653e00b7644042f4edc6fc1902dd082013fc2a4064426310a046cfa54c4241d86e95b0405e72d3b93e90801892f8bb818cb881fc2d4025d954106307f4e74b94eb3751b30ba57b5716274274250fcb628041d0f981aae9b656c100e97550419c02dd8881232eba5ec1))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x100b76460530cb7608055ac0254c8c100ed85504bdce8d4ed3d76ea44241b74d93b06e1364ec16600a2ba7d54b04c9402a19141b6da84a0430cba868044806c048800ac1a62755235ab00cba8506ea3656c10cba76805daa15281016c029c684ff82989c13f8a4265b443c5b8065320804b8c41370cb762804ae8b983cee1764ec10028c5f50896c10e16b003b655414a71a11210bf4e32b50e037b0e1b86d54b04484cc032e18a0101aadd6b52684f60cb85480402e194413f407c0cb8708042e1d0a013fa5a812606106243046a0087641058cdb0f2b86ed5b04bb86e95b051f4dac92b5dba9539045d83d82d08f02d4cf0dc02d82a590a010a86428043d4c8bb6590e415c2dc84201785d8ff87998aa4c6810ffb7da62a04580046e1b656c1628596f1490014c81c14f926d39007631080510a8631804014c404138194bd21ea592814d5d96e53b072ebf66c14f1d96fe5b0406725650661600f130d5b33e557356f3bd43567c57757f0065310050f0d5e25bc1ba00b7653043d47b432dd0a014b0162308f17f899adf6192817d3b6d9354ec17032e192017ee1b54ec15b4dba86590420cedc3b0916100d2c5e8066856d704d8eed5a54ec39c025d94c1dba96590569fb658c641b7d964a050bd6d43a50f4b841807f592a54a810cba878043f6a1e010b81a8fda6319055f404a022c5ee (cond (Nat.blt j 9) 0x16b6db6e95b0692d94e81018dd8fd9c59a59858e58bc5a04c08a86edd99d913952bd2b4be528d29c4c84cd6a58f569c3fae1e010b50ea07223847613406013c1e02e22f400b854405acc90ec0770aa07900cb76406df615281b7d954a041d42c97d0d80fe81e15d832d882015b15af07856b079d84e93b05ae2db610a8107937d07a07b088d41fc280284007b17a22a17c01a8cc955f58cc8e4aec8f402dd5101a86d95b05ac459948502214bf2fd2246bb6b90643108055b8ed29ae15281b6d754a06db615281735d3a4ec1d75e93b06db5d0a810b753180432d88601005310307b6144241081b45b07f05b8022506f0cba628058aa14681014c8ee84e07b0492614c424122106b13974a853a06eb61928100a742204490046f5fd4a553d2e9090e59b47b4bbced47bc053c2e846e5fc1466624a40ad6040ae163d86e53b04ecc7b7f94c42412ec0a1014e4b95a9d1ad7e403b654c100fe955054a53bcbf51fc5d549f61b952c12ec0764208045f81c879c59f657a4ec177717b86a954a04490efffa4c424113f165374370120c7d862a041d9042011f00c7210804015040410cba72805caa546810b9001e5cf02f86e10f57ad6f579d7bd7dc032e1d810cb7328041e9e59d9825291bb2b52bf6770155fa0bb1b52a453278036e14414395e71655b95e35eb5f327116bb7d953a057b832dd9201 0x1edba91907b6ea4e41dbaed9b058ccdfd0b402ea1c810a25090ef0a322e0a12f000cb7660432dd52010cb6548076dfa56c10a40fdb76804289dae1528164b852a041f407243762285e85665fc3aa76c22919998422a225172476853a91b04abc2e14ca0136201da558ca957ac1e41db1f6a1a811e800ebc8eca8c07b76a8518edba85905d79f0fdba980400001bc17be16e52b52306d06e65e5f30625eb3a17dd8cd7ed6fd6fb7273aa1ae56c1edb865904184e0ca8748043f2a1e01060701b5094f861ee592810ca7218058cd0ae9ed90a81a64b53b07b6d90e410ca6428072bf6da810179cdd5cdd3ddec99e5523275437f128dca865906a1ad4ec10ca8728058a8ed805ef5ed4313b73610fdb85807b6e0c6417b727000ba83304dc806754a50c985480402a614c126c7a84f54ef00a86550570fdb988076eba62c16e40fdba48043f6e9a010fdba7805100eb957056d96b8d903f6d52017250c3d8880db4bedb953904077412eedb9659053999d13f1ded9910b158862663666e6dca7659047edb951904fb8f929ee592814250ca74280405ad33b63f67100db951049a76b95b05aec329d920133eca7d95b057cc29d4ca01012ed9a52fc3fae62014f077163866a00eb953041c0becbc71db656c12c3f6e1e0166d0e1db8e95b045f166ee4f20c76428055cc02e19081cad864a043f6d9201)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x138036e99c11443352e6061c4186f5f04244200a00a10a26b46b22b23365882ae07d2f363b6e996412e60650aa00b865304062334fed3dc398f0106aa07b4302e27f233132632a060cd888ee8ca10b818a66b24fa4f6edba76904ff4021d5001062b01bcca42e9d52010e22fb77d46543f985a63b05180befb6e986410b9752805d4e986c15374ed23106f07101cd8df020732ba3293225fa6ae4ee3f606a00036e98c13ae14fc8c9d7e002a615413ef4eb0b9854804021d508100de9cd803b6e94173773f060982ea1d60127e0ba872804c80183867f63d2b15bb67dedba909041a81ac9e019f6ebfa6c14c4eb6eba56c12783ba0eb33a73877e06d1e15fa06f1d6f801d90c4100c7644043b1d2e94e810c74208053914c6a42c1261011d801d90d017af3f576ba54a071b6a12816ef0db7628051b97e90f10b83188420167dc6d842a043bc073f0e5db6fe5b05980fb9ec042e4da6e53b04a859f52e42a54ca01222018f4fadeb57d5094500e953504883fa54c24122e4e912c27047d17f12fc7da62a0403ef26b779c7da64a0406fb0620feba8804e00edba70422e43b33198406ea4fa6f02bc5b46686666644ac4a83b00fdb658076eb996c12b70c8754807b6d8c6414ee3320fdb828043f6e12012b73ea3f43ee0c984280402e6088198ba54a0402320fdba88049a5fd1fc9987b6ea5641 0x1b76e95b047bc3fadd20132400b874204389bdc0a4b753a069add4e810dba428054dc0061f8e9018a01ac00fc4036ea04100dba86048d01f4da5fa403aa6ac57a0018bc062c0dec327732a062a15ec0372604166a07e3af0018be0a9531804193d66e062e418ad3787e0062cc026191416ef66b66917d687acda01bceb1b76ca95a056b0cf11d9ca01b418a77e07e23bc5ae234309f003729c017e328cc1e95e8d6a5e84cbc676a2e5528176c1c32a10a01853b90b041802a14ca010603213b10bd005afae54c241062e8c3436a10a013aa32d528100cc96909c9988cf4eca9f2e1a812271bf5a14418ac06280dadecc18a65353275292e5009310304025441c12fb6e5424100b953504036e4d81eb931090418bedaeb98a0772bae6c176da85a04372a1e01a85cb3b0406350e7642805dba616816ef3a31fb00b853504cb4cc035d90a0116176db95a05db2e5681edb931905cc2a16e4ec1831b90b0432a152010da85480772ba62c10fdca7804dc86a41f6e17a4ec1da8e93b04bdc03aea14162a831a0436990a010eba62806992e4ec1017f8cfd881a8801d909012fa12f061a8183e329771061904b1ac4b8ca845fd4f4a8c2dcb913bcdc53cc02a188811e416d00cb984057d448e9ae552811a22f472a641a04da45ffb6190e4117c011850fc1b1fa5b9f1f61928117001cf55b5dad5) (cond (Nat.blt j 13) 0x16e1061bcbe57acbbd10fb4c036a5981da6eb5b07ad4c4241eda950906592d4ec109ac12f0186467800bcd794c062a419a4535063dc90dc8728040372a18100321d0a0100c8744057e0321082012909cc428100bad4d56f590e542c1643951b046d61e990a81074310804321c860100c8724058c6542c1ed531090485d0c2810c821080729b54ec182a631a0401b90ec0003fb6c4113a0019307c183900db872058d8196b4fc062f8187e0628802ea19c100ba9860402ea1dc11791e1064d8b999ed7edc7659041f46ef6e7a56c1db9fe5b046dc036a1c01edb531904681fe05f018701b61a11a31771785385e41797a40ca72080568e9f590a8117c2ed4380018fa2b9c7db96a0402ea59814f900edb95045b8fd06f4073f4ed062bc69818e2cbae98b0418e75fe00ecb8504ff4032ea0413018e900ba8730403b260417fe00ca9810403b661813fc3e70648c6d446343ec061813c05c8522e3a02fd00a872204bc53b54a488c18777750b01ff00183e54f952c018bf44480519fe97d818e53b07f80638cfe818a433f113a8580186617d1b3c76db5b0488068c88436e9d2010ac2f900196c6e90649018fc6e34b1063f818bc383f76ffa628100edb850418a93af7e37f55f106380eadfccf94bd46b91e4d32b0618439878c6cdaf4ef402a19081061a0fc85dcbe47cb7e95b04981dae14e81 0x1307e8baffae546413770b428de94f31f6a5a8100da96406e590c641063d418ef179d8eb96a0773ae62817ab3bc064b5d863cb1b061b2d4e810629d4cac42c10019e65b946557f26ea5442412e036d068856c819747a83b272873206393b6a54641061733eba9519047b4efcb5b806589bd0721ce0df5fba96319054064857bc037261012b25b6d6c13018e30ba729430a0490680019be5b3064f5cb50f55ddbbc3b2ea20100ba95505ca418bb067e16a4196b5af064adbfc187537606d377eba965907b6a5964100edba40478d654bdceba8a0418bb0e3c7da94a042c5ee9c0600689579036a4ca0107c0c8720804185ca544281431650b07b6d44241729310a06a4ed46c10019af067ad5f0193e5a642e6f2369066e43721920106800dc872056e96f818b6481834060c0182e760c86eb5b0761bad6c1a96cb5b043fb21e01063b03b2a5e01ecafb5b061b294e810019a54246e80da972804cf802ea58c16bc576063d0cd018f6430066fd5c01932000002f05ba54ce1f29928187cb94a04187b00ecb530418367607245be6b4edca6590403fad541a96b53b0436a50a0187cb64a04372a62017ac5a6a94b53b0590ed42c1643b51b054d5ca50c6810872108058bc8650c281a9cb42a0436a4860101595afcfbd4a5a8432ea0a0100ba95305aec186d561062e53ac18e13fb066a94ec18fd)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x76a794ec10dba72805caa4c681001a614e05fa7ae06581ec1dc829590f4066d1e91ee0fecbec9afae9d96410a607e16c0668402a5d0816ba0fc0f8742805e956e4193976d0cb964807ae58c641b96e53b04f8cd8c0068e9ea52e57cddac032ea1014317a27a6064e01f510a10ec7b03f313306098036e55411635e90db964804193a0dc8748040321d08106c0fdc74807fae59641dcfeb8a040068c5e801a6d5fe06781e9019323eb4b00611c02a5908100ba965041d4183c2a42390d9642807fad4c641d96eb5b0406dde0192a4aa5e477a73c06f0c1cc1a675f8066e98881a35245060e0a808125c86db5b04000edba104980c06798bb400698d7d019b65fe5fa065db1f6e9a81c8dba6a0419280c86428041b5a8418804d6f01a3f5f0066c928819e7064808ec2064b16a15b83f49e005f5065ccecc18fd737068f97bc19b15f9075497dddc52856edccc198197100c765304f2765720fdc878042e98c420e50e37910df8419636407305702fa6d9f0e3e3d8eba6a07faea564100fecb5041d003b219411437190a0164cb53a0719394ec15713200371bf96c1dcfeb6a041872b64e53b040068bd78019a25ea066063b979819a6067f51c9de16902b58901876341a418b2064d836190a01299bcde8e2ed017991c16a8291cf818f0760068b56f819a05e85e40658019a476850f3aa56d46c1 (cond (Nat.blt j 16) 0x116600a98220418ae6ba1660608019b27f6060f01abd06cc5395db00254c8014b237116f40f12f5ff0e50da9628043f019ba066d2ea4c4241060d4cba9530907aea54e4177b2b80f7522feb953905cc037218a0111bc658acc6c186cb54a043802e40061bbfacc4241864cb3b0403ad4d410b50fc001b236b6245ac006c8818eb671068cc4ed5b859856b567916a16b16e16f001b21063a99c01a320096433044d402e54cc112a829531a05cadac59d449859859c4dc5ac5885a80063999b01a2e4fe1327e6630065e9eb818245f2137001a7e7ed4fd6377af0e27eb065f5f859c41ae5241aba66b068b5fc4197f0609d0e0506bf01af47377296af3fd0710700e40e50732a80fb124729531a044a858ddabfad4c2411252f1203e021d0c601003e5fa53e58cdeac721f9c197966d067a41ae106a06111f84321cca011360819ba444c02d9bc9ba84d40069e13ddeed0c82fc3f4b6a7001a775d3d9ee81abe0a973280419fb00974310419e4703f83d1f918b9e9832ea120100a984205f8019720b706b0679bb69d96411250678d08c1a25064ad0b0196d75e9de8588c19ab583d01929060cc02e58dc10f50a2932b50b05ba4021d0981182d83d036a5d2010f40b96f767d0bf631b50b0421d08201429310a040066ac36a592013e8963b51b05cc5bf4fc03d4369d0a0136f931b50b069d2d4ec1 0x153506de41ba10616e0065b81b2d068b81a26067d08f47c8c0764318041aa96efc6d854a0419660658819607a6c6db95a04db9aacef09c01a29edb910905cf31b6d5281dbfe95a050b7617a4ec17310a853180431d88601ca8d95b055b87001af806285ec52c8b00a9655051d81b752f9231067a019fa529061a819f8061b818a62364783b62a83b3222064e14a003654cc156952900db53705f890569862b31b0454740ca8628061ae55281cadb98a04df400618c19f13ac5637bd39006be8da8cf8db0df1dc47b908c19b1f658a81008a019bf067c41aa5061dde9d4801b6c381af856d064d468418e96bb6f5069f4eb55e07e4df43fb29e010d1b4d9cda4cf9bf9be3f2a54e4139e37864615ee47a87560062001ae9064c9ae01a7a06399bc85f889419ee009864305b85731ceca953904dd4036d4d417b50ca962804797b6cc424153a700eb864390488c00c18345620dba87805285ecc7f06c00060d019e256006090186a060c0182e67a06780a064009653004ba95b53b051496a53c5de1eb0ba44f1ba8025908810b116b164d96eb3b05ca590681550594c281a94b31b05ca504281125060819a819b4060f80671063fda941a670609419b70609d4dc025d90011190eea54c6416a90a6068945cc285cc43d03cc3fc3a419b9019b97534063f1a881a64ba96439044cc18237e5)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x1176dcfebaa043a03b0bac6a82b83a80730066f818e40702fa2f800a8533042c0bd418fb060ac3064850c56917c438cb9c02a54dc12e82b5002b9cb419bb063841b59bd39c02ea15c1066a818f806fb52f96841be5063997b81b9cf019ae7f40e006128bdb72ba56c12f376ca54a04371d860129c7fb7752effb932090773ee6281dcafb9b043721520185ca93a040601bbc0657330669dbc41a6f063bd5e1facad818c19a56e5066adbec1b74065c41af1723066c418b76654bd06f9029818bd2bf151d9cd432ec4b306c281acbbcf42c069d4af0cfeb9109043fde89401cc419a36e3066a4af85779063ec371d8a017a04400a22bb06ee0185cbc19a56f50668419a77c400ca85306a32e5681618e45840441bb579cb019a06ea069a1c065f9af819a46f406ba9bf019aa062c18f92d818e8571062d8b952b36bfa62810dca768043f69da011908b6bae1e8100feb95041a69d8eb95a069b615281001b6506588371d0a017237bb00eb9840403ae15412a9065addb2d5281a7cb54a043f71da0106ad18a9d32e4e81001b2f56a06e94e6fc065b95b419726e2065d1b9002e5d5417b306ae5bac1979061fcb62d4a5062dd5801bac06c06cd8197b00dc8740773ae5e81dceb87a0771fa56c1dc8e95b049fa9b1d52810c8532804aa8ac0ab10dcabb73fa5e810fdca68040062b43194c601 0x56d474818e4556a8cb86a86cb5b041939069ac4d2a2d4ca8123d1347e47a80a82108042a1c860127b0019270ad3418bf5a5064e41869061064fd1bca983c16c02a1d0a013606395e162e22e06e9d4bd4b9e984bc193476014bd01ab6104b048402a54d4100da98404187a0fe1d8841830002a4193506195d064ed1aca898d8952c7a312c064c69db2d6c12f006ac8b3332fe0eb32433c5bd768067d819222ea0e71023211c3fcc80bd819e217a061e04897fc480182e00cc04324ca8530904196e061d82d97f40060e432fe0da862804bcd7f0bd17ec1a6e0003ae55410f92f0066f05d018720fc5f90fa5fa00192d060f55064cd18c389d8419ef063d4285a8d3ed606eb802ea54413f13242e252306482192e4ec100606ffc38418f207e3283fd7b2064a8183a0a653180488cfdc744192f3310be06ea84dca953904bd8af83ccba89c8186ceba6439057c8b5f317f0ac28917b001bfb0bd063b81e8c90fe5eb83f425fc381926060d9ea03a8192c43c2730c9d81aa610cb96bc2ec1ba72e10b70f00ef061a97c57c82ac81ac17a245f8a0f10f51b30f3017ecd0649418350bc063b41e4c8cfe1e9c3a4192b43b27200dca77049d01aa406fe5eb1ce019e632000ca87204cad9e53c56b02e01ba400b853304bf2ea14c241eba85390418f406190be17ac57fa0a5ba86439046945cfb7219641) (cond (Nat.blt j 20) 0x5fbc1b7d206b842a1060f4182557900a8724049f81a20a58c68100196a06be01c210dc871804ac0187d060856881839a7d964a06a32d928106becd819d807e606ff5ec01a3e06591bc95a95ac19281310a557b186b09941b340019030629c41a62b201c131069b93e418222ab1018c02a1d1012b00a842080407e32752b3279001bed6019ba2a5066b81bf77aa068e0193e6ec564565064881bad12d0658969c192e1bb00eb9650432e5d2011f0061983fdd7e006dba9f2d9281a7c964a047d89d3b72596412ad0fdc988053bdd80006f99ee41b352bc06fc0e12411e8c1a31064ddb954f41e0499680db49a41b01b4cb50f4afc8e079c186306bbc6073a8b964a046cc07b706cccae81bee304881bcdeba86590418f27a0068b819346e253a0751236627744003721c0133b43e06bac995fbdfcc1a69184069950f499c1b2706c941b878c1bc9981a3f086a07d0698183f00ce07dc32a59201067bc0064d81be96c8d772bad6c11f506c848c48e401ec43423343206980006f9840fa06714196b0fc069d418a55bc1b9381a1ec4376d249d86f4cd5fb7f729964106aa10c90c0006f91ddc1a25064adae54c54c818ef069cc18a357e00a8653043dc02ea19410c3e019a5069bd0b49890bca888ec83317e3a8cb96a049bc00f40f6064b4193f06f801c340b6531804186e0b2063a95e41981964 0x16ae0a86208041b7f3ad0063200069b2d4e81532b90b040060de1ae54e815f40019ed066bdcf45f819b5065b5d070d81ba706dfc1c730086431048060c0183406eb16f570ca8648057c4cc8f8c63a13e40dca728041b623643b1061b02dd3d81abe0c1ab8b86e53b048807f818b706026c067ec8a49ccab405647b2dcfe98a049c4aac0060a81baa066b819666c1c617f406a8819a87365ae5af065b01b701770ad067e01aee74187a062c018a806e06606ee8182c001b7f066b41965681a7b0a11741767f306a8419a906cdc1c606b51a17295ae54c42415a54ecc6c1953b91b041abe1b355ef939d3b49a819f4067e0ea81b3c2277e43ac2a91fea84cb3b041a3d3c4067f40218c4c106e91c8c1b383a73b72c1a2e069880214c80153d2041c606bbc0066989996dc83ae53c6b976dc83a0610a442c1428310a05bf802e440c106cc81aea3a1a83cb1b0418630da8328040068e58fc36a192010a7420804df29f61928106cb00065ecdc1637a06cae9db6d6c106dd9ab419ee63a001a6706d162070b1a84516deb953190654ed46c10ca95480419e037606c378004f019c1975064b432e612015f20709dee81a68065b9bf15d15d4193206cd81bbd06813d67c7f0071902a1cca01061649f819bd067a41ab300b9513051d91c01874061b01b6006cf829d6374eca865904190ac8e4b427e289))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x1843b91b075fae1281eb8f95b0435f716fba7e95b044dc0061d81ae81e7061981af45f6a76b54b06ea3a56c10feba78040061881af0067d9e917f03c078c19f806e981caf068d01a13cc1bee069066778341ab6069e15910916c9cbca95099cc9ddc1b36068f01a2206eb018081c573cdc6e95b05c901bbb2ab4312ac64a853a0576ec3683ef74da83a041dc3006fc1cab0644ef06fa81941a30241ab2560422067f84060f81aec067c9e817e03b01a387019f47a272b536156b8189ae5a901b2a77a190a50a073e8a83b91b041d401bd072a41893b41be8063068b8706ac14f908019fca84b93b04183b06ba419ef77d5f50e9068d59067c5dfdca14cc032e9c815aa781a3e7fc6b56a006c99dd80214c8814244230ca832804f8aa0ed46c106f0019ea778706dc1ca34e706f89a060b99c41aa40e45f9798b90807071ec1a3a00cb95405fdfb714c641863b51b05ab99e40190c4c16ac76e33a0703fda74c53b04006791dc98a06c41c7d593857cc1bbc50182866b069f81a220be00cb950047a76c95b041be400a7644041a3b06b6a76a85ed1660dc764804fc1db2d4e8106bfd4c6e42c10019bd1aa071d8f4ba44fccdf0372992015eb0738dda98801941bb430182806ad97882d83729d60100ca7660403729c813f06f43e906dbdd841af9067fd9ae18ee42c1853b91b0618ae46c16e5 (cond (Nat.blt j 23) 0x51b1c06ff08a41cf5539065c01b28073e41af6062a01b36068f1fa99885f44d81cf306ce18e1682ea14c6411ab73306424372a1a010641b41a70dc7608045ede063fc18fd066ac1b6f74ca53a041c6400d754405bd7eb95a07fae4c6411a0067063fd0c0006ce9f071a93071c818b006c88180186206c801cf106bb81c6e062801b2e068d1f898e84b88841b74069e81a60064806c4a50406fd01bf2496d56f81dc363071b72c7773ae9e81606b4680c063e41c3f06519742e1c1923001b7212c741a78416cc1d56f01b38071a11071c018ae06c81e071b01860063f8800dca60041bef1ae441bf1068f41b25061d41cee06bac1d3206bf4187d06cac1a317bf6371fe1961b61a61ab17e0da7328049063da9f2d4e81070ec18468b5fad528149193fad44241063f508c0068b87e5ef189c1b6c1265c1a72296b41bc1c66071a818a806be8183a063e29b2d52811a8060ec1afd061b41ce2061dc1b25068adee58c402e1d441067b01ce706b919ac193e06c982070f072d0009d1d32d4e815691a2dcae87b046a86c81ff73fade815e5b74e93b040060c81c36070c868861771aa1601a3001b29381c3900c6544041c60061f81af0381830063b85fc0371d80106f841aed072f8186d06bec1a217af6270688c7b9ec41cb806bf41aa1070cc1c2f070b4029d510117e00c7544046945b05f818e5 0x578c329d8a0106cef1f6e1281064e8192cc7db54a06e13a4ec122506de80069a4316b071cc18f3141a7323e060859b0d101ae7a74b93b040071c418f1390e0fb41bef169069bc1b3d721063ad0b16d0d001a66341c20069c01bfe168063c1fc16e40254c4c177b267074cd0d8fac1cb806fb41c27074901aeb23a7fd062e41b67069b41d26679219cdbd50981d2806cb41b2706bb56ed6b81aab063a54f96cc1ca75ee06f943fadda0100a753204029d4d815ec06ee98a403b6ddc15f65ee62a731a071b5d0a814f3010bc1be6061f16cdbb4406c8169c013f0719c18e7069ac7803d01a3d0699c8c9fd5980442e06f9418b106cfd29c32e5520166a6eb06cc87801afe06b916c72b6e1e815a85a406a84ab9790ea0013c069908bdfc818ae06cf01cf906cf81a6206da1fc19a19068901b41ca0071f01cff062f9e801afc06cd81b3406cc01b2e065d9a8c18a4061c818703d1c87198f431be06706ca0206b8978ce9da001c737818819c0101b6606b071d9f071f818bc06cb81b01b34071e9df8d15006ff91c01801c20062901974073f41afa22d062b01b3a06981fb99986844e81cf706cf16d47946d46e86b480da7548041925066c69f2e56811b14741a047211cd8192206dd07071a8806224a1a9070064a10e4006d8c1a01c73701c7b062e41b2b06906cc41c7777b2a9b2e5681301bfa)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1257c84071909ec1d675ab072981c601a806ac01c3e063e81cec0fe060c17e41cac5315fc06ca14cc1b6e77413763e7757a676a853a04006b06ab11d50a475f000dba72041c61278075916a01cf1070ad7a49b81c3d0719418f706e941ae90649da9c1ce10708c1b7b06de419bf7a3ca8e95b057d52ec6cd4d01b3e0bc076a419700bf7ad0c76208058a10c681067f01bfa239628310a042dc006546f0718068018f206e801aa8070d81bac072a01928060a018e0070f881445eb48329d820106b8c192106ca4193d067dc1cbb06ff41b795310a4234c6db84a0418e81fb065a88d17e48d47e8196e06eb14c57fc006a941c3317d0729419250609418bd070ec500edb81040254c54106046a070849c01aa700ca87405e23f063916fc006a841c2f1790728419210608418b9070dd306be41be9075949b0182f67a781a7f4683fc06ffc1d3606bf418eb074e01a7745d9c96cf06bd7affa62813d91d7914557941bba66d06ff10fdd2e14e8106e945072ed9a4029d90817b500643030418b373206ced1817ac3290c2010184623f7073901c33069ec9981829063941b73074d81ab706ccc1af9072cdae97e97ec182f06fa58997f924d49405bd5b9074d41b32001a6f241a790709c5c41c79063e5fe4990182767259180fd41bf7070a418e306dc41d2e06dcc1ca9072941e29ee152815bc1f2 0x44075c000c18640035e9002061a4006bc4ae87942a81c6b18b064bc1bbf0659c1d2908aa97d97a81ba55d6001d7914a064b81bbe065981d282b900ba870041d720a84b2467071a41c7b1e32b6732076898998a11bd8911c13a8d857c4196b46906eac1ce1072ef6e7952c15f1317cd79c19ec066a21ee50a815e806fcc1a35067cdcf9aa4e001aec00db98404206585a06ee400a34ad06bab6fae628106b8d1852801d7c5e106b94ac018730718de621411806f4ac8192f07485abc2073855998c41b3d065945c9dd589d8c11f9291dd99cc1b7d7a9568002841ae24ab43f071d06f0abc1ae4071c98b4db19ed1b91c800a00749c1c61717fca912a90fc1c731bb2ae06b8c1c71074e118836e1ca010db8748041c77076b0197b06de5106ecc193b073f4a62a2c18615fe4664e0065941963065fc19e306fac1ced6fadb9e53b05494d67400ed8650419e9964e53b041cb4733ca8e96b071f590a8167c068aa086542c1a8b932a0432a08601001baa064c81cb453962406cc0193853b13177c001d01c3506aec9d01971075b01bb106adca881865417cc032e9d815a100b7651051f10c41c651ad0718df857f91811b4183543c064e41937065ccfe8f9c49c1ce1c7d964a05b816f1bf5bb4218c420106ef58ed580ebf1f6d928106688006e071a41bb5081aed101ce523f0ae001b41aae47742b) (cond (Nat.blt j 27) 0x106ccb73aea6812018f459397ba65a041bec0db97480658ee86c1070f81d743eadc9ea6b041b23ea631090400b40a207406e24325d5201457cba9d4c64113727a9ec11437255201001c02981c54881d285e6c8dba7a0400ad07d07907b06d07f0b107c2ea5d4c6410d9754807727996c106bf5999b753ba1b041be206ef019760cba6580437260a0100dc982041a2307497ae98c641d9eba7a04007b0a706d0700a507a06f063071201af8244d0c2863ae84a732a058cc36610a010984208041b23064ec1ae9073cfb6d8424106bc9063b001f42881ac1d81fc2841b41a01a81b1e06bcc32ea5201007531306e9d4c64112ceda731906529cca8198a754a041d71da7eb6b04329d5201531760b041af60feba9807fad8c641074aaa12d8ec11003b7290106b901baa62d753b61b04006751807107353900ca76507b729da41073801af0c9da84a043260ca010c94208041ab31bddca61090660e986c1002070b00141a802a615c10056c1abf00406b8001ca56600720187a0063818a2005357b00106008754604019d06aec035f065d003c1e2300f067a80381dfb011072b80481d21011074900441dfb011069900501a6701306ff80481bff011070800401c2100f071d80381ded00f4e700e77c00d063f80301aaf00b06ac00281ab100906c980201b3300706d800181c35005075bc0 0x1003082f46bc00c50020fa065e800e20f70f80ea0ef0e01240ee075e41d7356d072066fc19b906e8d8f41966fdb6319044302a1ac000ee0ea0eb0f00f51220f20be0ec0f60f90e306b0ed0e8063067fc1b717b5062701dd763b381a7b0982108041dc19ea06ff01d2e069e29d6d8ec198cb54a042986b02bc3f72a6010669c75e407b5e506d9c372a0a01fe6310905cc6d82c182a731a0769f98ec1001842cc1b23069d6a16d8ec10dba8480400ab0bb0bc0f4783802d03883c42fc38c188193706d00ba63304a066cc0369d9c107c06fb81b3c075b86801f419bca7cb65a0508727ad9681066801c74071c83fb26201062243b29d201feca639065f299681002e83b02dd50b60ab0a80e8061065cc18818c1a650759c192e98c4241a63b31b0418c1b33070a5c3f9975cb3b041c6c0dc97480400a10a00b10b20a34029838c1cf006ef01b34075f819b600cb98004036e6001279075801934fea6319041975065dc1d77598c6e82c1975ba3b041b2b1cfc41c65002c02b42d03802ac1f42bc2f4280a0acdb9e65b0402e59501)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 28 700 29 CC8.ok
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
