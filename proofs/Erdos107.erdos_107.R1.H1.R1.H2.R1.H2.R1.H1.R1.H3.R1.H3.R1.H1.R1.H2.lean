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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,true)],[(3567,true)],[(292,false),(871,false)],[(292,true)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013d0a8421804013b0d742180401390c742180401370b742180401350a742180401330c642180401310b6421804012f0a6421804012d076421804012b065421804050358c86010120c63218040402d8c860100e0a632180400fe0c432180400fc0a432180400fa08432180400f807432180400f6064321804000000bf04318c8201003c4310c8201003bc190c8201003b0190c4201003b831084201003b02d084201003a829084201003a021084201003981d0842010039019084201002fc10c8420100000033c100fedc404006400fdcb104006200edcb504006000edcb3040780372e9c101c00dcb95040680372e0c101800dcb7504007300c876304007100c876104006f00a876504006d00a876104006b680261d941001a5800987630400670087655040065008765304006300876470400610087645040000009f040372cd4100700e98310401402e60c4100d00b87310402c50098735040087008000001f040261ccc1001ac029d8cc1001a4025d8c410019cc008763504006528021d8cc10018c01d90d810018401d90d0101f0076431040000000f04021d89c101800c43240405802d0c90101400a4324040480210c9010100064324040340190c50100f00842120403401d0850100b0064214040240190848100700642100401400002bc1004321604000000ef04000037c1 (cond (Nat.blt j 2) 0x1005000004f0400c00000fc1009a88bc7faa61d8e41007c3b72d4e41007bb72e54e41008a47e261d94e410089c7da61d90e41007a3b72e4a410079b72ea4a41008847c261d94a41007fc7ba61d90a41007b261d50a41006fbb72cca41006f372e4ca41006eb72e0ca41006e372d4ca410078a61d4ca41006d3b72e4641006cb72ea4641007b46f261d94641007ac6ea61d90641008907a46e261d8c6410079c6da61d88641006d261d486410069b72cc8641006d86c261cc86410068bb72e42410068372ea4241006ec6aa61d94241006e46a261d90241005ebb72cc241007c06d469261d8c2410068a61d4c241005d3b72c8241005cb72e48241005f261d48241006805ea61cc8241005b3b72c4241004f661904241005e85d261cc42410059b72c84241005c261c84241004d661884241005f61d8842410059a60c84241003dc3fb72a01003d43fb6ea01003cc3fb72201003c43fb6e201003bc3fb6a201003b43fb66201003ac3fb71e01003a43fb6de010039c3fb69e01003943fb61e010038c3fb71a01003843fb6da01002fc3fb69a01002f43fb5da01002ec3fb71201002e43fb6d201002dc3fb69201002d43fb5d201002cc3fb59201002c43fb55201001e032d8ca01001d83298ca01005983190ca010058c2dd0c601005841950c6010058c32d086010058432908601004fc36108601 0x10048152e4ca81003fa152a4ac100caa1d254ac100ce4ca21da4cac100484c9a1d64cac100c921d24cac100ba61924cac1003c83be1524cac100cbdda14ca8100d98cb5da10ca81003dea4acc6c100ca4be21da4c6c100bda1d24c6c100aee1924c6c100bca1ca4c6c100ade18a4c6c100bfcbba1da486c100bb21d2486c100ac6192486c1002de152486c1002d614e486c100b921e58868100b8a1e54868100bc4b821da482c100a96192482c100a8e192442c100a8618a442c100ad20ca442c1002a50994c2810029d0594c281002948594c281008a1058c8281002aca8bb72ea64100a8372e99641009fbb72e4e4100297b6ea4e410028c9eb72ea4e4100ab3b7218e4100aabb6e18e4100aa09d372e18e4100a9bb6a18e4100a9372a18e4100a8baea18e4100a836ea18e4100b8bb71d8e4100b83b6dd8e4100af899b72dd8e4100af36e9d8e4100ae88dd5ed976390402b8235069ba976390402b627bed876390402b4279dc876390402b2277eb876390402b0275db876390402ae273da876390402ac271ba876390402aa26f23ef9876390402a826d23ce987639040083f402a526a239d9876390402a3268237c9876390402a1266235b98763904014e06800e1f900986550403c4e40385c803d700e780341c403028802c7cc025d95410091f100976530401c7c40187c801400001fc1)) (cond (Nat.blt j 4) 0x4026176ca85a04023aa86b95b04023da76b95b04023b46b876b95b040239a76b85b04023776ba85a040235465876a95b040426cbd874a040424cbd854a0401fc422cbd754a0401fac6d754a0401f8b6d754a040439428876954b0403fadcbfe3b0400e3e95fe3b0400e1d95fe3b0403af46c76fed3a0400bd1e5d95ed3b040424d86eb3b04046642b876eb3b0400b7a95eb3b0401e7854eb3b0403e8dcbe93b0403fab86e93b04043cb76e93b04043a3ff876e93b0400ab95eb93a0400a995ea93a040434c76db3b0404323f7876db3b0403b8cbad93b0403b6cb7d93b0403e8a86d93b04042ac76d93b040428a76d93b0404263eb876d93b04042476da83a040422a76cb3b040073a95cb3b0401a3954cb3b0401a1854cb3b0403fa76cb93a0403f876cb83a0403f676ca83a0403f476cb53a0403f276ca53a0403f076c853a0403aaa86b93b0403eca76b93b0403ea3af876b93b04016d854b93b0403e6a76b83b0403a0a86b53b0403e23a7876b53b0404c5c6a56d4ec100ef9daea0e8100de21ae94e8100ee9dae94e8100ee1dae14e8100ed8dee1daa4ec1004e6152a4ec100ec8dde1da94ec100ec1daa14e8100eb8dccd8a1da54ec10049f65b8cac100ccb2e74cac1004ba952e4ac1004b2152e4ac1004d6a5accac1004cea56ccac1004c6a52ccac100492552ccac10048a152ccac1 (cond (Nat.blt j 5) 0x4e885a12b0400b654404394033f22c3603340ee1b2ed9542907b654c241ed953190458c194c42010b764180402dd9101ed9310904acc2dd04201270013cf2ffb6a81014db72ffa6c100cf76ebfa6c100cef2ebfa6c100ce72ebf66c100cdd4bb2eb6a6c100bef72be62c100be7aebe62c10138f2ffb628100bdf73fa628100bd76ffa628100bcf2ffa628100bc76bfa628100bbf2bfa628100bc32ff6628100bcbb3ee628100ba53e372fa62c100b9f72ba62c100b976eba62c100bab73ae628100ba36bae628100b9b2bae628100b813b32eb662c100b8b2b6e62810128f2ffb5e81012872bfb5e810139372fa5ec100a8f73aa5e81009fd3832eb65ec1012fb2eb61ec1012f32f6a1e8100b8b61bad6c100b82a1bad6c1012db72fa56c100af361ba56c100aeae1ba56c100ae2a1ba56c100aef5dba56c100ae6ddba56c100adddbb2568100ad5dbae568100acf1db6d6c1012932eb656c10128b2e3656c1012832df656c1011fb2db656c100a9321b656c100a8aa1b656c100a971db656c100a8eddb656c100a869db656c1009fd2be1db656c1009f5db725681009eddb6a5681009e5db6a1681009bea5b2d6c1009c2a1b2d6c1009ce9db2d6c1009c52861db2d6c1009aaa1b256c1009b69db256c1009ad1ee1db256c1009a5db2e96810099ddb2e568100995db2a56810098ddb2e1681 0x6d3654a8146b0cb764807135d4a8100cb874044a04d05c03b82dd48201fe9520904582d35d8a814632f10a6210807b64c8641fe93219069add4a81233d75e93b042dcc82015a614c8241b4d853a07b61482410c032ea10107e0ab07f003daea3656c10cba6480592a14a8100ef4ef0f90aa12a0e992912c0936a7c5a0a13e203c819c3f2e9a01ba6d95b042994820100a6534042994ca0146952fa4b752a04956700efcec0ef4ec4a851f5284dfc3f2e1e013625d2a05803f2dda011352d3dd71ad0f94af00ba874041942e9d52012bb210f42dd4ca0116614c8641953210907a54c864106a56406b3ed4a306113b00eb14b948992dd4e81063184bc03a53b23aa37e00b7544053b42d94c2010b75308044acfcc3f2d92013c194c860100b764004e3e4a75d93b054e91e6db69d281466e93210905d2a0ca81da8e93b0403a837d26a37e372dba9539045ddf4c18051a3193ac72a910c942cd048a9e1aa4ca815310b8621804bdc037a26636e43b654ca41065320807b64c824127d6dc7da0fcba48043f2e9e013330a7621804ac8bc292e18a81524008f8d98dc83fb2da010fecb78043fb2ea0132b0b50b10a50ba874804d502e9d92013918cbf42ea192012a60c3c003654d413d340036a3e036623600b6534042d94c6010b6310806614c4241e953109042ea14e01da8e95b04033636136e))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x42dd08201da6e32b06df699281011f51e518ccec2d14dd58d5ad4d55c47fc7ed59c1f5000b7651047c07c81fc32dd82010cb76280432dd86014f14a33b93713a10655f65eddba9209044c82f54b83aadd764ec13790a753280572adb615281369b6da85a04217c13006f0e8011bccc43a48fc32ea1e010cba76806ea364ec176a832a04046843b32c1f00a552c42a52856479c0b807317a5a41606c5d94ba7d95b05279000ed75507b548424100d952604557406c2419df1b00723620600770ad0afd53e92b056f56cd929d4e81ba6d53b041f004344373240640085425054bc032e918123223436033a00d932504025484c1ca4d93b0565af5c29b617a4ec10b85328040b4d752a048bd59c042943642f4f60a656228916400cba74076e9d0e413ea0714f83f67c4b05994a12f81d02d9482010721af0cba618041b4029d848100a764004da12b8b0cb640804c22b010b90c0bc90850981ad3c8fc032dd5201604941f55a53b42a47fc5ac4fc2dd5060100b8751053fc18c1c82d83b41cccb4c9c2e869d4c4d0b75218042e148601eda8529042ea15201365fe921090403a4c941d75e92b076a3a4ac107db6d753a05d4ea0ac10ba8328041d12f003f3e95210906614842410b30ba85280403fd2bf3f43fb3e73ef1a34eb4e717f612ec1dc7b52fcef53dd6b16a968968019484201470432634 (cond (Nat.blt j 8) 0x164ba52a04ba1486a42c1853a92b059214868164b853a07b6e14a410138d3d0ed93a92f96f0185827471d78b905f54009532704c50af5800dba8407b6ea424100edba50428d7805bc5883194ca013f516f1655a9321a90b04cb83b5dae8ca811650fdb768071b6a1681dbea87a06a17a4ec1012dd4d1380ea92f9044ac8d46a006321005cbc0194840157c12f0e764b862a042d94ca01db6e95b043f6d920100ef4f8431d886017245f872a007641304031d9101012b12c8dfd2cd29c518a9c3f6e1e0143e17416817513a2b813b62013c3be3b80d0b84fc4e0a903f6e9e014371bf136166012a52e92c0df12c52905984e04e44e83f6e6201edb95390402ea54c12a766263e0bc3b71458292e54a811ba0fdba480404b44aa4ab47e4a33765ae57e57657247412e2a40ef705805b84c85bc4cc5c84d0963f6390b93b4ed952190402a1d08113b0cb8748046f4032e61011a0212e91aa9ee54a81b4d872a0429c842013bf012b1add285288db91d84e04a84ac4b0ea0590aa17c0eb8594fe9aec02190c410fd2b112527b3fded32109044b50f8a7432e9d201435dba84390402a1d0010a8621804e9ae1b4cac12832e19201b7d864a045fc5cf61b8cac12a418047747636346b13a3f313927d5e53ef12d0ff1201210f30a6530804ff86b05a0580fe192a4ca811282a10ba621804dfbf8c84241 0x7fa5486411a40b34770b400b864204043556257356969c816a58ec3802dcbcc3f1d92010af2ec78032d9181098b46c41b42e42e82ecd8452370671242750078403f2d08100fcb7604784e010bd5914f19cc2e82d59942c546f0c4d952a045c44bfb6e486416f85a10b462b527edba6390500b006733226406500ca87604053742a56857e0b00b13320ad00e9535076dba4ec1db4e93b076e3a56c10a300fdb420592e14a810670681b500fb745052a403f6dd81edb9109043f5d920100ba91304a9e14aa46c132a2604828a992e4ac132361626d00ff14a54c188829c1f8ae828828cc901fd7d9923e40f1ac17a5f458572e5a407a7a41b00ca6218076e3a4ec1a6b832a0405363f852552c5f20a307a2c5d921b55e007e07f548e81f0bf82897f8ad8280c98031d908140029d908100ca64604032a1d01ca7d95b04e66122b0e03e92dcca81edb7539076dfa4ec116ffe93209050ac04fb52a3ee5220740790752c8c01c8bd01e03f6e9a0106f5e70095323055b05cfb6e4ca416a167b677537a64b93b0692dd4e811660ca7648049fb29b656c112c0fca64804a9b2bf6de81014893c53e0f917a81bc198a881a81acbb019c1b0bc82d46ac9d818906c18d0abb6e10e41385a99e59b54bc6bc31d9060127a0df1717879bfa54ca41013f8f8059d9d94b1988dedba92904d00b76420402e19001)) (cond (Nat.blt j 10) 0x16b5c7d864a0431d04201017a92b16d09a01a0ee85f4cf99880254c9410f11e976ba52a04c907bc05b65b14a95b95e713406812526536d6b532b06095fe0e58ec5abcd9c194edc2f81b9a8dafc8c1222f3fad4c86417697fcc4d862a07136d8a81c4db53a04cedb5219076ffa56811f01831d8820100b7622054a4fcd1dc285007c0a34980ca76280593a647e33256ea3a56c1170016b96996ad1f96f04a54ca486c16b30feb988042c7ae4c864122273c7efc4db93a041b802ea48c123533d6a50053213047fb13614e81ed85219058a001d4c841eb9532904df03fae1e012f76793315e76dfbdf899b57fc6f8e3291b83e54690feb74804c981b44b7136e0e81cadb87a06192a4ac14f5eb832190429c1ba9dad4ac116106f0feba7806ea3a4ec1532a91b0436ea1a0174ba53a076eba56c1016891996915d6ea54ca413735e517507d1b32bf0feba480403b6e9c12351a41bb2ad1ba016915dd5d97b11883b59e04a402d9490122d22e00eb75405ba88b88c003b6ddc11e62e77200b6210807135d8a815e9015a55e95b10f039c38838c390d90da82fc185ca5c9dc85ee16c1ed031e21e45c29692e14e814310b80e51a00b70aa27d2b5226010e95bd59d5b83943819c02f1f6fb345f44ece6602f87255ae0c7640805bf1ebc380d842f1c83b6e10a417254f86321b60b30722f067a3c4 (cond (Nat.blt j 11) 0x1018d14b0ba0e98acdf899e09c5488f81ed071617dce0180fa86b45ac600ed92307b64842415a007e5bc210eb932090763ae5681018ed8bd49d8d0ab9ef59ccb8cf945986a0e849b13f4eedebf1b614e8106b07c13b65cc9a22620036e4cc100b9325041b42c6e54c824106a0a85b507757907500b921307617acac1feb21090406274ff3792a67b566b2bb3bd0ec00fcb74044f45fde9b1b6a0e81471b6e4e810661c25ae0705720622330643201ed018dd88d3ed8e4a89ec599c4e83a0add9edb8fa54c82410c7321804031d4d01c7fe95a048b95bc6c8e4b71e86ad3a93d3a406305fe6a062a4f66340b227d77e6f1b6a568100da923045b0ac00365954100dc96604037254c13e900dc87404ea8321886017a563b3ad12e06500da87205be836a1d2016ef00e95250761ba4ac165c84a11adc69836a192014aa1bb6a037c532a90b052ec04e826f77e6341271696ea70501896a16e4ec11b767c464137853a90b044dd5d459004e45f466e66c26b23513c772281b858c84eea0c82416004e26a05f616012e0619b19364ac100c7646059a0018c800177a27c777571003210505dc4da83a0403194d01404c1d20c8681122065290b95210906a0ee4ac1c6db95a04036e48c1014b94b00361908124037191811f71ba56c16b9012c96e89b8dd9af839c7ab617a4ac1dc4e93b043e1d2148681 0x1061ad7a09157c87019fc36a5d2015e2062a818a82262270dc864804321d0201636dceba8a05d248428106195eeb136cca81c4da92a07f6cc42415e901681ad1afaea54c641378ba9310906ea54c24132dba93219056d802ea4cc100b953104cdfb6cc8641feb3209053d13c803ad4d414e17a31f63f33eb6275e97ad060e03c400edc648043f719201dceba7a04e8cdfc69773fade814e401a81acda95abda98784cb940da754804029d94410a277b0a33e90fda87805dc08fc36ea1e017236f16bd6296213756237a377b13200fda9504780db96883060d4182d2af5aa105bc5fb13614a8126e006748532a056b5efc41e800c7622042a418ee00c642504067a67956666e2f63234244ea33c33d4a63244a05f62287e822722a2260c067967866d2f53220a15f52260d08d3a4ced294c8d1fc89d68df9c8a5eec8971f699281019dd9acbccc80784c86e4c842412f607c2652a7c6d854a05ab5e9c056067467e2e77e80a51b40951a719ac08c4067d67966767353f2e67e70a41b300da87405fd1aa8369d92012f906b06c06d0617ef0f90b37630dc7648057c02a90e88b45f018c9eeea14ca414f934036a190107100da862040372998100dc86604bedc85290438c03fae54143b0eaeba843907aea0ca410da841805060c8281179076410804052f5e32204234330dca878042ef72bae6c1)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x5f85b959afb724c241853b90b0612e4ca81062929d324ec10a85328069f6e12813018314273f9fe9530904073b72d6257386b53fc27e00b9533045ad676a0095425051a519d3d4182d0dc8748069f65528163f061ec0620691804dd0f8aec18f663a2353e12b986b932a061ad4ca816b67644fa4f04ee00dca72043f729e010609918803ae4d4100eb95304deb321090403fb2d410fec878044071c86e32b061b2cca812b75310109373fae281531b86e32b04ad005f15e96a52e20ca932804ea53d16e9ae1cd93892f838c393ae54c241feb9539059fb73faea810ff0fdc87805aa805eb6f36fe6290618418652692c88178d2a5adcf85f946c14941936061b7b69d0e4162a00da870044f1fd426ad0791405e86f03bf6782a10ca864804a910ccaa403f6e5415260019246f86ed5e5623060ec98d28ceed3fc18672a50a2060fc029d91010649c02a58d413ba6730a9621805ab89b5f802a4c86015b9074c7da86a0769bf8ec13784e32a10f12665e1c8db96a071f659281964b32b0406ee6f95bb6b16ef36b06000ba93505af13a0dcbaea54e41eda953906ea550a416d900edba4043f6ea2010feba880436a5c601313b4eb0183563f5f35002e8c8c12b1f6a5a8167d52b5bb7e77af45aac8661749621a058b8321d06010c87108061d28cac1719420a0418225bac7da94a0406a00c1873 (cond (Nat.blt j 14) 0x56ecd8c19236a30e60e501ed1a81ef9ecd407d4dd98d7e838dc4ad50c002ea55c100ba53706e8c8424100b953505ad8bec2b1da3b72a4e4100dc870055e018a60e45b40679c18fcba864390440a107f5bfdcaeb3b052f0886ca32a043c407b467607325cf032a1c6016f300ca87205ef0032ea54136473ba86b32b059f0690361886010ca964805cb82d429763ae5a810a30a20018681617b453c019b5e85eaddd5e80a88ff5a9dabc197150197d6ad2eb067cc18ef42e5c35d886015a676b854a05daa152810b44600684fe56852852c76cb84a04186f061cdbf4ce891b0679eb9542905fe002cc84c106f4ad13b5f7060dc4e94b6a172cac1dc9eb3b0402148481a8c932a0436a0860101da5dd15ed0dd3fc18676f553d5676f900cba72057a8b932a059cc19bf062c5db2d52810ca8218052f7b72a1241fe95429041810ec076e77676263a064f89bcfa99d108c1d064a447a4a6061807fc309ba9fe90c4c9c9a13e06ecae1580b9cbc0063976d07326e3e9151e47f9297f6e54e415600732e3060f9085288193c6722b73f90b7621804bc13d54f5c955dcbb4036e1c012f82e306188bcd9d06a418ac00197e00a86440418a600864340419a216a00a8642059b0192a060b037299201060b51bcbb1bc422b04807646302653ae060a91ba9b2e16816bf009530304a536a6cb95a04aec1927 0x146652e0be0018770608dbb5fd41829068d8182a5cce4d941a75069ccd9818e377d063851d06b10e52841a6b008642504de10ac18ac6b0674068ece80021951c14700c7532804edc18f6d84e93b055fc19393b25a9063c520ba86280436a18a01529314958d771fa56c15660cb854804dcc32e18a010dc7628059f58cd9dc9c41877feb530904c86e42c10b784cb32a042e43214ca011774b1dc8eb5b041938063a29f7212810018e2062db1d364ec12e9064c48f1d2a18a8167c0dba74804067863a3a916876c062f806b77bf7f506b066f44068fdd9c183f0aa13b4ae5e5579573063847adbd4cd4192b57500d76440418bc57e0e6eda93090406b47e87f20682e94646ee3330f76218057d4da0333b5b75af5e116747a6b73a400b932005db9d9818b833d0e832101ac41942b8306439ddc19270ca874805bb807e37ed7e26af7f30ac2e443f7b17af6ab6a75bd062c43d43dc3e03e418b50fc12b5e97f50e2064c5685bbd60dc8718044a018ba14372a620163b579061a418251dae43c9cb5f521b30b05c86cb52a0406aa7e83029cd3bb7294e41082c57bd265301eedf99c983c9788192a6b26b40da964805c9c3b2e9484241621b294a815407b87e26a47b17ac7b77ec48285af8c8d82b943437576e06280cacca9776a41c885062ab1f6e5a815615335fd479db5fe3b076cc84241)) (cond (Nat.blt j 16) 0x13726b94e922a52118197d063fc1902adcc5aa6d854a048bc19ea062f80061e42cd3f5adc8a01961398cc036a15010da852806a32e4e81ca8e93b0419794a5063e4369486010a475cb32a06972cca810d75218075fb2968101cfc186e0a91fe4e67a327a0e457d064dcdf932109053c819b8066c9600d75440450da832804195898bc9c88197063c5b5fae16812fae3e4ec116e2ef5d9800061b41868061edce418610a34a56e1065953b5dfc1c419a94e077d0dc754804031d944132f2a5068ad5d4192f14cf87d82f12d44077063ad8cc4ae172e4e8118037298012c196753f4eb280066a01a285720cb832804ce9a85db2cca810730fdc768040371d881065935fb21281c85e93b04453800edca50432a0ca014e200183a00764260419a400a75440446efa6db85a069f2e1681064e444bd3fb002f69f2152810dca768040060adc8c1b52dcbed68d9c4c86482c146e1e1063e92a5581ed963a14e36b65fc62206995aa018e6062d9ca1ba0192c062da6e93b0436988601a6cb32a04c0cb52180402e149c1821b90b0444ee4b20ca8548042c94ec197d0eb64a832a0405375f96bf7ad1c36a1520122f0b7233a8cb32a0481ea065e772ba56c176ca54a0406f4060901827786cdaa018a84a82ec57447b7a80cba868050cd486e42c100b5425042d019730c8b138d9214ca812270032a14a01 (cond (Nat.blt j 17) 0x1853b92b05dd91995d19f019e4069b8192406990186c0e663863adc8e95b05dc47b002d4c9415b60e52418681c2a14c6017b30a85218054ee486812774eab85e92b04c8818e9b614e810678c0a85b92b04c84fdcc2e62168419b90018e27ae062d94f95a81a64063e8a0d76418059bdeadcdc19b757f01eb018b4063814f018606a6063e8b065815a01a62063e02e802a14d812f32f1158add954cae42c108627b66c27a066d09e55f00062f5ea418b153956566d066d58ac183b2c62e0a7d864a055e819b20018bb7a753706a877254ca41068f018f2068e8f98ab56986ad9f05f829d906010a741080418360018b77a3533060dd9f5cdc18f1a53b92b05cf82c01a34a84b93b041a37063b57842b1ce46ec32a106012a72e8648321a049bc9c00062b5df818ae067060c82b16f02c90dc1aef065c03a1494197623d53206106c00ba837044841edf84ae1f1845bddcae93b041c42899f82bdd728ca8133176106b06c4bb1af066bdb0620610018a9065c818c9b43729d201454b8f0018a77784ff7bc0e252c6e623773c0fd0615b6102e0192ca7cb95a05d72e4e814630018a477506294db5e4c1929f2cca8174cb32a048e0369c86010639819f2a6dc74a0419a3daeb87a0769fa56c1b85e93b0429d486010cb8528052b00061fddac18730b54b76f3065dd3fd3c9ebd1b81a3f5a90658d9 0x100dca64050fcedc066306be6932e0e81c6db83a043f72920163446c6624a672c42f43b018fcdbda94ab92f18c4187953800193c064d01820063b01b203316645b03ad7282819a006aa01aac42a63e25594fe1dd1dcb723a4ec1dc6e93b044e4320c86012aaa6c753a04aad8a3fae0ca412a97e3434426dcae87b047a80064b5fe418e542363706be4032e1d8153d16257f067c0add6b02ed1a0399ef0fc1dab73ae1e813650be2a42a6001934063f8192a7f60648c5811881af407906ab01aa65a606a881a7c06588ec96c95cc03594d012ba6b96f3068858065bc9f0c2f26f1065cc196d3a2fb9532904cedb98de58e0ba07ccb9d8f0a061a8ce8d98bcc19e42f5486bcbd0463a068b81a26a4d853a069b721681140064f4ad1936a0e810da853804acc1a2d853cb2b05deb5bb216810feca78058a00063cc18f87eb063fc4d41ae906a8419372b03802e4c8c1065881a7ca84cb3b055e419636e52e73760cb984804b956901a7c2019f262e2ff2b710187a06a0618035d042012e674da83a0419b610064ad9dbcad6106482c1a83cb2b0402e480c106690000dca7005a8a9d32cec16dc061c40063c9ef97f1af95b81a70061c83b04a10a9e89e77200cb870051ac1ab7064afb724ca4115de9a4423fc4fb596f0cb87c4a9c07bb0638c18ef5f9771065bc2a0c8601832b90b055a5ae41927))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x1069cdba41b3662a42c069f72e3a4ec146d783ca8d95b05ac48b9db53ccfd91f818635b60ae063dd0e4ec00065b01978441a721784fd06ed41a36068f93bc1a6a1dc8938c6097d0c9528d1c49f91f418bc726069b9aa98d9a16a061b000618c196b065dc1a6919c850c05dd3893b81a3d069c46b57a81a3b3225af5f71265e14be4b30629c182747d4bf469101b7e46a7e36cfd16a0182947c00fca7404df05a14db2a3e4ec1001ae2211a1694a6ba069c97d95f459daa96dc00659c197f060fc197d00ed95305c881a6a1a8066c819aa63106af81aba06bd032d952012c031951017725e3068d0bec024c84c15ef4b7475061feea48424146053d2fa061c018204ae49185dae0ca8146100db76004036e9801069ac1a695a65ed52457452b4656a15290ca7218069ee0ca81001967065d018340658c5a05f81b28063a19c8589f064801b344b374d955919e09066a019a076e06ad01af306bc41aea1ed00a654404cad6e81a2b5e70f673b061dc4850add0e643aeb83109045b43e48905a6dd7a4ec12e00fdca6804f859c0329d52010ca8318069d6e4ec13e32bb001960060b018f806cb0cf59c01b2066e66a1764784ad43646b501abc5bc06ae01ab43b93717344ba58d564311b0ccd5ad8f018be2b93a006288dc8dfbae48424107d2f61fb6e0ca41c6db85a07ae14ca41a6c853a041825 (cond (Nat.blt j 20) 0x146752d069f01aa806ac01ab81b653b06fcc1a740657605210645234e106006cc18c81b2e06ca81a225ff412f12a1806eec280f4296b447d39edca832904627066a4bc6eb6e35f81e9ae14e815e05f1064c8fd03063d818fc52d0a753180479d2b418614b8001a785b5db921090444b64ab6ed1315b60019ac06a89ce92ed1913f5d8149c1a76064801a68063d0b3f05b30d2d529d9912a92ddbd1bb17cd6d69ae14a8112f5bb0019ae066a8efd0fc1b6c52506aa1cf1e91daa14a8106a8d6e445be061a5b8daed4bce74a521a043dcbc6da53a0406e472c5af5a90019a9066c4197d066941890e81aa31a952e06f981a67069bd4801a7b61ccd3d174c1afd2c1cda9c1b2306aac1bae3fc0b832180589019f4c4d753a04ee0cd12c90ec1b654a02ad4ac063dc18eb735edb920904da56a41a7ca83d92b0598c690032a15015b00ca521807697a4ac1c4da53a043b31b6e96816ae060f16c5ae9c896955fc0065fc1973398069945fd4901bbc068f41a794f6069c5ca53a8d241af75e84a506bccec17ed2a90e10c01aa11422a5203b418c1880065c8186a1b45a23466b6233772096859f1a88fec9001869065c4c72d069d5bad2d55a818e10b623800853210528c19e46a04f647a3b3063e80065bc197b0619c1977505ed4801bb8068e41a75069853c81a6d29c953989141aef3ac5f74a672b 0x418e1019067e14063c12301a2e6cb064b8192863c57c0c1872b95321905da5fcd8d17801a737a14a60638c0068ac19f65c18ee068b019fb64a49324192c63a061d81afa00a865504dc818e73a52363e937447312400dba95049fd1c7facc864137fd85eb3b06ea14864137f06bfdcb4ef43721520185ca93a04009ab48dc18b0066b09e40401a233818e50679c19e5062f5fcc1ae736a56d32d4a1062cc192333232b2f806badca41a2b2e47b7008068801a72008070dc0201c38008070e40201c3a009068cc0201c3a009067c98800201b7d00706df80181b7f00506e800101ba100306e880081ba30019f3062d419e91ff0818ad7e333a4716650018b4066f07f89098ecdcd8807f40066ec19e7067c418b320307676f73906da598c19ff46f37406b841967733dcea87a0568de80ddded8e95ec10fce9800679419ef066e418b1066f861fb4a966566146d66d4f100ea95205db003faa5413700fea878041abc72c065895fdec8187843bfeb5329050c800678419e0062b019e2066d019b91f64f807906ae81ab206a991c4b4a45eb6600a65218043194860106d818e819f666636b4ea953eb2b05d9d38daed1d93a0284019504011819204f037fa85d92b0440ca8538046b03be152c86c107b3a642a0018a46b66f06bc26d0637ac435009c8af52f9aec0066a819be066d819b206f)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x107c5670b557372c063801b640019390a4069a41edafdb8423fe0dde48b42d1cac0064e028db81ee01a818f2060d01941aba001a730699c1a69069bc1e419370a20776bf1dea59f1f85af46775273069060ffe54c864106ad89c4582931d4e81eb8f95b044ccf8c0069b41a6b064cc1a63069941f81cc1dc1d41f506b9008543504190183a6ba00e97550403a59541c953219041c6667c00e85340403fa5d010fe764805ee9ee0fe003fb25414b900eb8570528d289da1df1ea89999bc18e4a4cb53a07ae1486417b23ed0feca4804ed803b729c11256f8dcae96b048dc0064901a3406006606206f6aa59ab0c3b73e71363e800ba855052941829ba5321904306ce040b666fdafe95a040064801881ad26a87a03ae3e5062e9ff0d06a8800630689c18ff06a068bd006406106b74700dba83041afa4356a4419a818a606ca95a96a81b3406c912a3136a0a817bb3f64e500eb93305920842810668528aa0ae46c14fa0018f906884a068ddd068a4191b55595695994eb59f089db841a7d066b5eac187f4be06c8dbed38d998267f4b06ea063b5bad8f9dcc055d5c1a362540616889819ac5a33ac35b841afe7b64e0065f93e044f206cb98f8ea1d2d4ca816ad00db7400418e606cc98ed995eb19ec01926818115c88c19a906cad8ed6801afb532b91b076d7a4ec13a300db75705aa036dd9201 0x418290019a006aa01ab40be0e20e90eb0e40e57d7c1cf42a1fa97b18b1bb0de4a064981baa7e63a752606299aa18d9b95d294ca8174a852a04183e06e99f81888606ed01bac06e901b78525133060f32a364ec156a7320fa0689dba95f7697a4ec1a52b91b0713694a81002ec2f5eddee403729d8143d061e01874381afa001a7f06aac2d02f82e41aa40e259bd5b8c18ff06e8d0ec3e9d92015a151ed1ed8d98da0b6e37aca7fe95a043f6992010a752080769ba56c106eb003729081a4c752a04aad0d4206490186c4f61a71d3d429829c00b67ef061841b2376f852b90b04e8e93214a811b7002dc1a7406a802c02ccb6ea7aa33e6b8063d01b7866f1ff0c18743601fd06bb81ba6852b91b046001a7e065a82b82c496e87275b62efeb95219064cac42c17ae7ac06cc81ba206de85de14b2c6c1a4d852a04000dc876045b9ea0186c36b0019630a7069ac1a770a80a00a50ae56e57c09b856bd7bc1b7906da41b3d5286a9060855f55c54c15f98c0381ecdac1ac80069a81962069c82b41a740a307e0a00a20a60a50a406bb02b829c1a9eb1ab818ea06db96b97b9ba81d1ba0186a45f409e80361500106e849070c01b7706ced7b1c913ad98c03b614414eb6870fc064f992a14e815786b64f0caeb87a054e55064d02fc3913f5a8c298c42016a85b9cb7e93b041b2a4b762b731a040076) (cond (Nat.blt j 24) 0x44882566198b0c5aa07f63066c06fb81be606ee9694187e7f25ad1b813d06698b98006b941ae706bb04a81f853b82c03a6158172a065981bea00edb9105588193300eb952047cc3c83cc19282e52e2073060a01bb6001ae30ff066ec1ae112406ba049989c75a500fe984041e438999802ea14c1061b434710fe8748059981920065f14f87bd4f43b8006bd43ec19b70f312206b9188c35a143c064bc4a44a82fd3caa17acec153c1ed0ec53b001af306af43c43f83e41ae21200fa0740bd721064f41be143a212a0c991b42066bc3b53c14ec7b14e83ac3b11ac1beb7f94a90ee0ef001ae80e50f0066d01abc0f60f80f90ff0bc6206607fe1d78456f9061d01bbc7f67205ed064e81bbe3ee0736242ba062d85955f03294ca01068e4252116862706fa55e1fe4ee94e53f019795b31ab65f95a72060006b983b83f41aba0f406ba45062d15e8019500016fd064e51d81b96ecadc2e5fed6f8032e9d816f55e906f76d06ef90ec1b018baeb8540904006ad81ae20ea0f70f00f906d0d65328042d5be4a4704e100dba81040372a0c146f4630729c1ba550182b470061ec18ab10ad01875065c419bd00d7642054c3ee4c864106ce41be77f1064ec6f86f5f940a85c93b06a172cec100dc931041cb9003bc1aac0ed0eb0636f0064b05776a85d93b041bbd43b0679c0361d081a4d762a041bbd 0x1004081b64060a40101a2f33fa54c641003601b35060a400d6062d000c7069ec0101c66004645bb1361ca810020610a600406bf80145c5adc018c060e0019100edb8704019d00a76240401596ad004603ae1d2010034419220020648c00c19fa21a840181ceb0074018640074c4f16ec0184ed3c4d932a040156e40119f800c1bec0020709c020a06bec4d019f0137060b8183067e06bb019bc063e01b3606388fbc03726101060cfb7254e410a6421a4c952a04fec7b000c26a2004060d40104999dc0103e908c00c3e5ec40104c01a250031300689800819ff0019e406bb01af812812f120126630730065b03b028dd898d105ae195a819a8141822072e0032e1c81060942066a418e33b54a85ed5ef0a07f31e24700608c6ed7c1fd57f199c19a5001aea06bd819e212d12612c1290c1820115a019a662e396b12b95c01e828483bb76072e2fe2e80bb06088bd0ed9f88fdc78721764ec1075001ae806bd049019e012b)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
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
        exists_eq_left, v292, v871]
      cases h 1 2 4 <;> cases h 3 6 7 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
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
