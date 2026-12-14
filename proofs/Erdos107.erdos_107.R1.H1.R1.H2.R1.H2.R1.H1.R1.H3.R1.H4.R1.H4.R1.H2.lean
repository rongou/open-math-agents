import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,false)],[(3294,false)],[(2509,false),(1131,false)],[(2509,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x437258a01004f437254a010019c32e54a01004e437250a010018836e50a010018432e50a01004cc37260601004c437254601004bc3726020100e00fedc50400a100fedb50401403fb2d410028003f72d41001f81ec03b72c4100400edca704000000df0403b72941001d003b6e9c1001c803b6e8c1001cc0372e941001c40372e8c10021000f506e00dcb950400f300dcb900400f100dca970400ef00dca950400ed00dc9840400eb00dc9820400e900dc9760400e700dc9740406003261c4101600a98750400e100dc9660400bf00dc9640400bd00dc9620402c02a6194100b00c9765040240325d841001a40361d8410019c0321d8410019440098765040063000001f040261d8c100000033c100edb53040000009f040372d54100298037255810029003725501016008765504050021d94c1001f803725101001ec03ed9141001e403ad9141001dc02e991c1001d402e591c1001cc02e59081001c402e19081001bc02dd900100000003c1008764504006a00b654104006800b643504006600b642504006400b64230407802d0c94101c00a4325040680250c9410180094323040580210c9410140084321040480190c9410100064323040380190c84100c0054325040280150c8c100800543210402802d9054100800b641304000000af04010c84c100300b640304000000ff0400003bc1 0x4026efb4321904026ceb4321904026afa43219040268ea43219040266ca43219040264ba43219040262f943219040260e94321904023eb94321904023ca94321904023a984321904023823cb643219040236f543219040234e543219040232b54321904023095432190401ac134fedcb090401a7fedba090401a8130edcba090401e11a0a9876090401a412cedcb5090401bd17c98765090401a0128edcb409040224feb640904017cfdcb20904017a122edcb209040175edba209040173edb42090401f6fe432090401f4fb432090401f2eb432090401f0ea432090401ee1f2b6432090401ecf5432090401eae5432090401e8b5432090401e69543209040162fdcb1090401600e8edcb1090400e6edca1090400e4edc51090401e0b643109040135edb21090401bcb6421090401b6f4321090401b4e4321090401b2b4321090401b0a4321090401ae94321090401ac54321090401af0fdc9880401ad0dc98580401ab0dc97580400b40db97580400b30cb97580401a50dc96580400af0cb96580401a10dc984804017f0dc97480400a90cb974804017b0dc96480401790dc95480400a30cb95480401750dc98380401730dc973804007c0db973804007b0cb973804016d0dc963804016b0dc95380401690dc94380400730cb94380401650dc98280401630dc972804006d0cb972804013f) (cond (Nat.blt j 3) 0x100be8a8bb72d524100a83b729524100bc2a61d524100baea619524100cb4bb261d9524100cacbaaa61d8e4100ba2a61d4e4100c9cb9a61d94e4100ba89cbfb72ca4100ba3f72e8a4100b989bbb72e8a4100bfcafaa61d8a4100b889abb72d4a4100aeaa61d4a4100be4ae261d94a4100af0993b72d0a4100ad2a61d0a4100cfbfad90a4100ab6a6190a4100bbcaba61d90a4100abfb6d50a4100aaa61d50a4100aa2a61cca4100a8ea618ca4100b94a9261d8ca4100a8a61d4ca4100ca3fad0ca4100c98a9372d0ca4100c93ae90ca4100c8bb650ca4100c83b250ca4100bfbee50ca4100bf3ae50ca4100beaea50ca4100be2a610ca4100bdaa5d0ca4100bd09b261d0ca4100bc8bdbed90ca4100bc0bd3ad90ca4100bbae990ca4100bb2e590ca4100baaa590ca4100ba08f66190ca4100b989fe1d90ca4100b93f950ca4100b8bad50ca4100b82e950ca4100afbe550ca4100af2e550ca4100aeaa550ca4100ae26150ca4100ada1d50ca4100ad2d950ca4100aca9950ca41008b86dbfb72c641008b06d3b72e864100994892a61d8641008a06c3b72d464100882a61d4641008906b3b72d064100aa3fad90641007dea6190641008e47e261d8c641007f3f72c8641007e868bb72c8641007d7b6d48641007c261d48641009ebed908641009e3ad908641007aa61cc864100796618c8641 (cond (Nat.blt j 4) 0x1012b90cae86c1012c190ad46c1012a90cad46c1012a10cad06c1012a990ec86c1012a192e8868100fea61e886c100fe21ca546c100fce18a546c1011f10ca546c100fca1ce506c100fb618e506c100fae18a506c1010b4fb21da486c100faa1ce486c100f9618e486c100f9a1e59068100f921e58c68100f8a1e54c68100f821e50c68100efa1e58868100ef21e54868100eea1e50868100ee21e4c868100fddda10868100fd5da0c8681010e90c9486c1010e10cb2c2c1010e990ae82c1010d10cae82c1010d9906e82c1010d190ad42c1010b90cad42c1010c1906d42c1010b9906c82c1010b190ec42c1010990cac42c100df261e902c100dea61e882c100de261e842c100edcdda1da482c100dc618e482c100eccdca1da442c100dc21e55028100dba1e54828100db21e54428100fc90c9442c100db8bdbfb72ea4100bd3fb71da4100e97aea1da4100e8cd8bae61da4100e84d832a61da4100d90bb3fb72d64100babfb72964100ba3fb71964100b9bb729964100b93b71d964100ccfb65d964100cc7b25d964100cbfae5d964100cb6ea5d964100db76a1d964100daeea1d964100da4ca2e61d964100cb0ad3fb72d24100c9ffb6e924100ca0ac3b72e924100c98abbb72dd24100ab3fb71924100ea0c88aabb72d924100cecbeae61d924100ce4be2a61d924100a93fb715241 0x10179dd7725281015e61db2d2c1013bea32e5281013b69f2e5281013ae9b2e5281013a61b2e52810139ddb2e528101396172e52810138dd72e528101385972e52810159e1dad52c1015961daa52c10148a61e992c1015854821da552c1014912b372f90ec1016a617724e81007fea32d8e81013e261e98ec1013da61e90ec1014d53d21da54ec1013ca1d254ec1014c53c21da50ec1013ba1e594e81013b21e590e81013a5da590e81013a21e550e810138e1a550e8101495da150e81011c372bacac1015a150facac1013911b372fa8ac1015a2d93a8ac10159ad9394ac101595d3724a810158d53724a81015860f724a81014fd4f724a81014e250f2cac10119e132e4a8101195d32e4a810118d932e4a8101185532e4a81010fd4b90f2e4a81006a64f2d8a81014a94b990ee8ac1014a210ee4ac1012fe1dad4ac10149250ed4ac10148949990ed4ac10148250ed0ac1011da61e98ac1013f1d0e98ac1011ca61e90ac1012c51c21da54ac1011ba1d254ac1011a619254ac1011aa1ce54ac10119618e54ac1013ba10e54ac1013b1d0e54ac1013a990e54ac1012851821da50ac1010fa1ce50ac1010e618e50ac1010ea1e590a81010e21e550a81010da1e58ca81010d21e54ca81011cdda150a81012e150dd8ac1012d90d94ca81012d10cb2c6c100f8e572e4681012d190ae86c1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x15feedcfa6b04006edcfeb6a0406ad87fea6a040669d97ec6b0405f6dc7eb6b040665d97eb6b040663c97eb6b0406a3d87eb6b0405eedc7ea6b04063dd97ea6b04067dd87ea6b04067b87eca6a0405e6dceba6a040677a87db6b040675a87d96b04063197dca6a04067187dca6a04066f87dba6a0406b9a7dc96a0406b766b87dc96a0405e066987db96a04066787da96a040329665a87cb6b040096a403148002d4840294b00254dc02159801d5dc0195e80156ec0116f000d6c4032e618100bed8dd7da61f2dac1018d61f2e9a81016aea32e5a81016a69f2e5a810169d8be1f2e5a81018b61f2a5a81018ad7aa61ee9ac1017bb72ff96c1015d3b73ed6c1015cb72bad6c10188e1dbad6c1018861db6d6c1019aea3725681019a69b7256810199ddb725681015c31f6e5681015ba9b6e5681015b1db6e5681016e32f6a5681017c61db2d6c10159ea32e5681015969f2e56810158e1f2e5681015869b2e5681014fe5b2e5681014f61b2e5681014eddb2e568100a969f2d968100a8e5f2d968100a861f2d9681016ee1daa56c1015e261e996c1015f372ff92c10148bb73ed2c1015e372fe92c1017f3adbd52c1013f372bad2c1015bf6d7ad2c1015c13e372fa92c1013db71fa92c1013d371ba92c1015a93cb72f952c1017b95976db952c1017b69b725281017addb725281017a617725281 (cond (Nat.blt j 7) 0x10a7630805a6c6ac7ffae58c24151513e6d661c5cce8046578371d920100654300469d3d4012e63e63c2286c02590c414e32f9139eb95329043721d2012335807224283f263e2c1e45f9cec1ad2c12f01b02a1d0e012488d606da76fe5b0548119802e548c12b3181bc1c0281ce5486810c1c4bf09981cff9484241001dfb259064107a078008c08d01d538006f93ff1210707324a722b0097653045d01cbae550241eb954190509019504201167061eb94109043721ce0100a76340429d8c601321316540a0429cc42010002550dc147b1ef1bb0a764380429d0c2012ab436520a07b25482410001d90d814f11f90076431047a11d002e551411b513f00a6434042990c6010a6543804298c420195431090401d59460b500fa7640560fa7648043e9942011ee1be12246600c95450403e00bb000006f04ea57d506f200eb965051991c8025d0c411e90fa743804ea76cb5b052d4fecf8c3be9d2d4ac1282a590e011e9a96b52b042a1cc6010a8732805ce588681739642a05bd8ab3ad88424107421080403b100cb96005b8d0e06f03e9d8e01a76b54b0402e55041c96e54b07ae59064146b0764108069ed50e81fe54109043e9cc601739541a0406a60a0dcbfeab04062cedcfbab04007cdcfebaa0400a5edfc98a040078dcfeb7a040076dcfba7a040074dc7fe6b040620edcfb6b040 0x1075321805ae001be7771bf1e006f0ae00fdca5043729da010dca73805e8800000bc17e84ef0fda98807b6a5524123f00ca87004372a1e0100a8732043fb21e01eca865904900cb952048c4895ef01a8371d8a010a50a976a854a04f954b4b856854f437150e0127a76a842a05daa10e815fc0689842109041a46325006c86ac3982d02d7ae550a41b95eb4b054d82d019508201065421804ae02cfae508241369367281d884201073210804edd784c99506810dc8628041d8c82010a86328061b2d0e81c86e43b048a58c401a4216540a07ad0842410a862180470dc863804cf81d8c860166d321540b06e5790ec10a9532804017486cb42a0721b90ac11fdfe4210904072973700cb97604032a5d8100cba700520b40c2e29dae56c1479480724402c8189ead480371d0e01387a46fc371d860174df93989e93d88d882600a754380429d50a015e006321080655084241eb921090429d086012b8011f52addb8371d4a010dc7538055c52fc194842010653218058e406f61643fe3c032ea4010a307700b9543041901953a11a01989b06b019c1a41a81a0da81ac1b001651621610fec98805ba5b903fb69a010feda78043fb6a2010feba98043fae9e010feba88043fb29a010feca7804036a6041077427000004f051e11a90a0ff83fae62016f506f319bd98448c815db938c198371d8e01)) (cond (Nat.blt j 9) 0x49e49e09d09c89d49c42d403f6e9c10a10619c79818c18a81b85fd06262900954330590a21b607654380418396c4fd6c55ddf13a65c0a40ea5c5ec29c9ec8ffae990641064eba621904032991411e798a653a04bce60e98ac1985a62b04fcfb29042410872108065ca906c1083210804214842017b06a0327641a054c9906c1527641a0419421cc820108753280432dd4a0198a752a07ae9d4e41b75e43b04795bb43e8b95d72d0e81015841bcd8cdb41cc7009883fd4981e8053b2611ac17e5ef4f512800ba98304032a604153d1200feca88041a8333e36806e96cba4a0405362382352322342311a7061a56f8d8848c5e57aa62990e81682e54e5fec03ae514106098032dd9c113b0873218048e9aeba642906e9ba92c1eba654907ae98ca41327640a041d908601ea421090662994a812ae985a63b04214c82010a9973a42b05485902c10875218054dd90a8173e0cb753806629d4e8100eb97506dd790ac1eca7529042a803729d012a40ba75cb42a0401fb6786f06ec321760b04c84321cca01222eba640906e9b90ec1321640b066298ca81007bc7e003f6e9417e47e07226f81e64800000fc1135000005f05f802f93d82e4036a58415ab00fda84041d90c20100fda64043f61ce010fd875804bc94b9483ae90c24165dba4a043f594a010fd653806a5948641a965329041d484201 (cond (Nat.blt j 10) 0x1007643004021d0d014223ee2210776b4060886d5fa9d89c901bf6a7952c1007632604bf059c6ec6ec9510907b2a5464100b9513055fe1ea552816e616713272013516f3ce00bb53cd3c4f165131144d0e00bc0b94bb0fe81944c87203f07e419641e13f206f6ac12c2818f31ad16e0622f61b57c576862a2fe00b950304795aa51f54a72a7952c116b1e6c86e54b050a4a0bc130404b4c01798ba01adaa0fd9e237062c037190e010600dc8728043721c601076431804490372a6201063aaa72d528138b16386cb54a042a190e0112712436087a943a061ea50a81eca950907b2a54a41439521a05086542c1302b5932d4a81013a91abb248424100c9525040064b46a8eed80763108043718c601431520b058f2d4a81eb9520907ad4842414ed010d484281123eb95219050f002a41bae58ca416687e42bc96cb54a0402a12b42f20cae999802a72a05b53a11ad2b32f11e85ad2b96391edb96e54b047ebae590a416631fa0764208065ad50e811fafe54209042a58ca01739542a043dc1b402a32a027f27927b27c278379062d95e5ebc03ae55410bb0aa1be0ab061881905a058c18ba0096541041902b18f403ad5141062bdea0eb86f41806882b98b8a889981981a8906c2e16590a81839642a050e87bca2fc35140e3d46b04937e05d8556078eca753905907a7251322fd68027057627c 0x100d8cd85a8c6f19a4197e661064ac5d019760f4ba6e64b06e9bad2c11350f36e32ba0f53e70f60f74e9311a7ae9042410fa0fb0f80fc77a0fd0fe0f90ff120121062a14dd9068154214c4201107ecba0b9003f99141121fe4310904033812050f8dfac066e1e006488196d12f311804d84ac033636133a3393371fe17a608a58f58bcdb45a49f4196c16a0648448c88803ae91416ba12312c00eba650661690ec143e0fda438044b83a4eec3f6996016ea00654310421d50e01120eda642907b699064113a0b12a9eba420907b6904241983a42b0661690ac14b80c03b25d41061cc18630e41270e30fc13200cacc9c41270e80e40ec7640e7eca7549044903a44b87983bb1d790ec13b07b800c9cc903f83884944b86a8214c8601125127eda75290403729d811e2c75e42b044a46c0eac032a2ff3261631e70af060d02a05999a059ca065e1b81ae037219201266064e0cc52f47ec5ac8d7b6a54a41ec9521905ac7b218ca41550d948681165074310804ca0c59482810a86318040063d4c84bd8bf4182d1be5e5060c47fbb6a5964107642e065d07c50881fdaf04f1a0648cfd8182a22912c42a0756171621c5f81bd10720feb62804a9cc9551e451ddd8e4cb51621b50b047d1ae14e12b081f617bc86e52b0403b21941178c64e52b044f83a84ede6802fa2f6060990a0196e1eb3fc)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x49cdb8419ba1436a54a010b627123c6b81f127ba86cb5b047d803b2a1411ff00ecc9d99fc7bccb43b4af0e064b49c19dda849ec30076322048c0bdc18a44e0148e09dc03b13ae27467d32b064ac9b99d59fc9e4192926d53f0c9d88dcbc4edc2c5acc2188012e92f848803ac32927267b1ef1eb0e967d2770649c192926b066cbb2a552411f10ae18300eb4ea89a9a1cfbc398ad8867b2756b71e9247f05f08ac7e463272700e70ad67900da98605db6a56811eb0da8738052d0488ec0eb89bc36a18e010ea53700197c3a837d265559d89c035d90e013e96b11f61f30076434042fc010c84412231740f7643805dbfad6813bf5599c18b32a02803b2e801eba9659043dcb8d2bc025908c1ed9642907aea50a41065802d13a88c04064c81f82ccf8836a486010da943804ea87202f89d00370000007f05db2a56810ca92180432a50e01eba952906ea794ac10b726d0e33a30b900db0dc0db4da85f0ac05f5a819c84e88d419a7199a851731f20c737617613e2cc1601610ed1631ef1651664c5a419c18a416a16b06216c088a8bd8bc9016f1f900da05c41a4fcc7e0036e67017e064e85eda80fc06a44f8dd09d11c84c06881936061c061a70dc653804036836c17866e0c76438042a05ecaac8c04d4193717814dc49c43721d60146e12c6aa17e064c8186c1a465cba4a0468437194a01 (cond (Nat.blt j 13) 0x419b26f22ec281f9199d89b2bb1750ab06232d71d46007f0a3065f8b85cb81a2700eba8305ad419003b2a1c126313f5ae274142709b401d86ef2e907b46373f2b81725ad273065e4197b2bd0a852f061ac18432a50a010da94280419b30ff00fe8025509c1eb94219054a819384e25fe279128060a9aa09c403fb3f7066a4fc8fe419752b86bf066ddba4b8c2899725067f81a307634f17a52a154329d0e01476708e403aea14168bec8ec9908f51b419f82a623e2e26235af76b4ff7772ad067f80329d48114190842012a7060ec18350cb843804a2fae1086412c8f4006688fa81ed24ea391c166fe2a65640dc430804526256123ae95430905ee2e9fa56c1ba8e95b04623600f988e7a5084241068dae9fa52c1ba8e94b0432e9da012340019be065e0fa8f9c19621c19642a76b82b22a607121bd0b9c19ed2f3064067790b10981a0e53ae9d96410690cba7380440ca8faea552416e946342d248a08a4823201ab018fa13c4f40019733e23e5066e4f84b881b1accab4193f2a2064f43fb662012a000cba9505775094ffc18018473418cc95e067981a35062d44e3950842412600f9224ba9e54b055bc8f83d43fbaea196410cba878050ec3fbaea5424112100ec82dee5790ac10054211049810b95068143a00eb54706572d0a8123300edccc49e9a8c7dd13f9064c49d19eda949fc192f 0x116b16e16c16d001a6246a4655ea7a84b437006af1f8018b406ae8dad8897f82a5486015f9065d418710a7321804af8dbc1932fb52109069db6d6c10a842180725bed6c13273e4062e11e03b610e01521cb0b0613714a81001a384600699dfe84f12d84361feb965907fae54a41069c57d80067bd1850f43a01fdcbddc5dfc19bb066e4bf4ca4bf8485c9419fd401aaf32f069edfe5fddfbdecc02dd8c8132d069c403add94137cdafeb6a052c803ae1941dafeb7a041a6b4647fe0feb87804369d92015ee32c4601ab1a77e42ff1361371380da631807b298ca4112e9fadac10e200ba8700459400feba6804eb9f90372992010080840d4a01a404312f33ab066acbb9bd5bfcbe4193d2bb2b726b01db8b9c62f36fc6fe2f86f6064d8685788c916e0de44069d025260c042f3a92f26fb26f26b169066a4bb1bcdbf4bddce41a322b52f426a07c2720a227027a010ac2a0cdc2a442f16fa26a3a81686fc2f60669819a82ea12e0a30a40b30a507e53853c2ac061e06945850d0bcc042442a5bd0ce9cbc1be49b5becbd419a50669cba51484b53b428836a10e010019b96f92f30668c19a52e70b20697694401d90c813330a4061eda7659051acb80369d0e011790c1a802a1d081116bcdc00067e8c0a0468748c8c8c2b4299bd0bb9bb0193a4a2eba951905f17b533145d02a189c58c0424)) (cond (Nat.blt j 15) 0x1ba9532905be4288edc186f061ec6f41b330608c18776790680620631e11e21e306786cb53a041d94c6c82c10659404be294f98f9ff14a0ed0f905a5fd0687a963a061ea592813b067406193eea54a410650dca948050d8006ac4591e94eeaa5b2d6c1fba965904372a5e01432001aad0699d2c12d41d98d5fcd3fceec7c5506af05803dc186f1b186cba5a041ae906191206c98182a063f81b240787a63b52f40fa4df00a985605066b6676f1663066fc37210e01feb52190418b906a327c86eb5b0725bad6c13b6ba521090419780682f40696ee103f9b701a9d00da85304dc3b63ed6c1064813801a81ac1b000eca87804bbbb2bed6c142594ca52a0613294a813f63b252810d842180404a4068d8f060f81ab9060d003ee194112e0e50e900fba850418d889f813b0de018301be00dc872045f41a75765060f41af37737e306aa0b86ea548641ba95209045fc68111a141ad4f8eea58ca41387345ecc0da9648043b6ea18ca41060c8b803618c601d8eb96a04fd83fb61e010019fe33b1b67aea95cb2b0404765d7d9ed1380db018247aa368069f418301724ec060f019a4069a9ce818327687b80ca9548041a2d2b90e500a86440436a19201daeb98a04914cd403729c013b500a764404df829d0c6016e916f064bc4011b8182816a06b8018e206181e9254b2c2c1952cb1b0618f2cac1 (cond (Nat.blt j 16) 0x13fe014e85881ba26640fe06a9bfae552415a343f6e96e306a8c182b0619c187b3af3ae325532c6c1ed9541906552d06c1067d81932200194c8010659ee54c86411b00e3954b10b04c99502813f50a73208069f654e8100ea0ea5eacea8052e57800dc87405ffc183b4313a40a76328051c02f0fbc2ec36a18a01862cb1b05cd819ea941b10b04052806ae94b018d02681b316a455c90b898c99097f4060d945402a550c11c1c8032a618134182e00ca862045add37b0658cdf0df94a86b43b055066d16c005fd6e56352f6065ced5084241378014855ac8f03721c201060b86adeaaa572d2c130197f063ec187b4db944375521b40b04df21b2d4a815c0373532b41b04a70006ab15e86944f150d86438061b2e92810bc060981ab086ca94a04187f621731321b295281062e18a2ea550241ba9541904c3f836aba9410904193136a36c0d8632805bf21b294e8186ca43a048f6e94c824157beb4310905ad2a56d0ec101fd148a1e950281feb540904070d9e1b294a810d8621804006af81a784e14e60aa1711287b23e706bb41b36064c018a06661e20609135300662223ec3bc48906e14b3d1119e9c919d9558cf361bad6c14fb6019af00d864405e0600138d98c182152d1ff16e06cd4f3b90880666f9563061c418250640651e31e51e401389988182052c062141a87f85b5fd9ab8e562 0x16b60b10168d691d5ed4a97330a4060bcaf9cb41aed06bbc59c18b106ea88b9cfed8659042f9a647c8e766281a91852d84a42e56327eb5fe4b05bfd29418fbfeb410905aaaa5ad0ec13f8421068ac45658ad06c11cfcf25790ec1420763021ea58a810ca962804ef81b32015e41bed06e802d578d1fdca42d1a9cad1c8c1ae313d6736ab0771f82f13f23fb06b8763b25a81068b81828069bbfad442412a73ec77d962b51b041ab60fd20057506df02c42c16fd1eda8cac01d84e487ff7370ac2ed2b506cf41aaf2af28af43f021908601feb950907fae54641632951b04f9fd50842412b7eb9f54b041abf015b81b750aa5b82aa132061f1642d0f50a5feb54190658ed4ac13e306a98f8a5b2d4a813e97a7015a84b96d01adfdbfad4824106d46f6f92a40a4061dcaa8fa5bdd8ccaa419c28103e7015a15a403b661015b146d6f76f16cec0a887c81ab31c1ab10a2061d41b6e06f6f52a7065205bcee81baf6710605e71f306bfceac6dc6066ec1939060ed39e5532c2c13f257ed2c10cef0eecf8fed0842413e43eb00ef0ef419f13be015881b691ed06ab802ea55c15ab4676f127c07c0696ef2a17c5a41ba966b69785bad53aa1ed06be4e946c4186f009542504ec8490862a1c01084041b9541090423e03b8068b913b93be066f81881840060bc19bb321650b05bb83d46e29f618e810ea))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x106ac0946f6b00ac2a333c081ab406ec10f8ce89a8cec0063fcc37938026b5613c18e6017dca890dd2dbeea55241122063f19805d8cc4417e081ae64797bc12a017d419374b046a0095215041c9fe11b000639d5bc3d4cc405f227d474071caea50864112c6ff0076324051a46d018bc071981aac060e01aaa06b981aa806a980255084162a5ad52c14636a40a0ba9f54b04db4263706b32c16d138175569017b01a680679018a8061821f2d0e81466285ac3e81b33173172076001be2063a17a89d418b623d0a97328051ad18832d8ca014e94ee0d8732804021cc9015f26305b600b9637041a61066f418eb062841839932b50b052a0906ae81a7c37867a97cb43a065b2d0e8106c98d89ca58c6812e6631b50b047087310806a4ed46c1009731304006ed12f499cceaa6d50e8133b0da932804afc05b92642eb5819b1061a588dbad2fc05b84304396ec06ab8186842d55ef005b25b717b06c8deec1998852f5d9cbc9dac1b21062a446e90b50619ea32d5281fc95109046b94d45911e007e006bf9ee1e9002e50441066bc5dc1aff0620629418e14f1192dd8a150681fc9410906a172d2c153076da85a051c84f805aa06be01afafb95419041dbb7ee6281069b11bc02e440c10609c4ea0ca442c1a8cb43a0436a0ca010040a9060ddae40062d08c48c8032a5081ba95109042c818344a8 (cond (Nat.blt j 19) 0x1005320305d4e8019881a5aa1a374068e819a44e46a2067064984dd6987c8b4fd0734b71dab07881ad2ec1970071a47a81ab6068d16062b018f27745a012b566941cb0b04186d4b90630852b14bb0ff0646e700bac192c1ab2ec5bcfba951904063e6a4370068d8367e0bc4b6061a82a022ea0b90a657c00ba01bf50b74a16bd001bee63c6a61bc00cb944041a37064bc02e504c1952b41b0478418650b74b1018e0da81a306a237406c99cd0506ae2546d02c150014840c195cb32a041873018c000c840c19832109041b221f60e106490af4c009531404014c8441005310306e54842410ab951cb0b041e43ea54a016ac06a8003f2a5c14ee0fca878046e428828c062548e063b5066966f0fe4ab1ed063ee0ca546c1060b81b6839aa0ad01be046c31ce83c139c192e56c1b8241af80c282572d0e810a04ac1b64aa4ea0e2069ec062306bd1c881aa6063e802e500c1321b40b0539e086502c1a8cb32a046c436a086010188066a014ab01bb84640709c76662447324bf064989c11e99a868114794753018241a80ed8628051dc1a73063cc2f418696a586dc43a0405fd0d9f431d8ca012a806ed11811f8182206cf04dc572a351d47801c232a706ad81af206ad01ab24716b20ae060811d0426c33c33d011f4182106cec4d847290d7632805980b4731be07084a94406372c06bc01ab2 0x41aa806a88300dca8505ca53ed49c00ca8548053feea3e56c163601acdaecd9018e7ba9210905f895c07cccdc1cf1069995a01a607ae7b227c066a81cbd06f57a281d2e06a901aa2069f15b432e15201eb8f95b0418fa14a4499436a152017214f9071b4035d510174ca92a04301ac818207fe0d74218048835fae1281060a806af6aa6b10678dee41ba356b073dc9cc19bd4fa7e525dfddf419437214e0127fae48641853b92b05ffb5fae16814fe4f9f9421090432e10a01eb8f94b040073bc19b5072b01a2d6b5fae56814f97019f601a98780185ed5ebc4fc1a2500d9645041c6a00dc76004c89df4036551410728dea01cec0095327041ce9265065cc19af072981a675b500b9525053aded81ae40689002e480c100b9213054c83cc1b24feb2109050513c019ed854cb2b07153acac1475fb2168100ec75507b3ee62810fec7680401b148bd4c85e8019fe76c770072f9df08e81968066901c7b6ee76276ca94a07fae54e41068e81ab8067e01c2c0654308041950c6017a80a63218054943992d650ec42c1943b20b04381692e5084241caeb98a041b2d06bcd38250f2c6c1066f1ca1c9835d50e010fed768054b35fb296811f8a54cb2b04036a15010da5438040072e419a72f04be4e713a06c07606a6ab6a5064a41b9d377068f56a47d4e5204ba284207987e81b25952b10b0418e0)) (cond (Nat.blt j 21) 0x41b7b068f43b5d0e01061c1f883b5d86010ed7628041932541bf819780196a753c92b04186b061a418650ed75380653b60e817e1081ae7635060dc2d1efd5d0d06194f001b74921cb0b0418290759c700fe942041d7fa4842415705b406184776b1018332e153a4ac100ed8560406f46fa7f406b901abe7de76653856401bcdbe5fcc03e551410c1d6e06b896b5d5af71d90029d510156176553501bc41820068b01860074f8182c5a87b476400ed854043b614e010ed5438043b54c201ba853090418355640a453f4d045266d01badbc01ae27fa07590bf96901b3806cd01b3006d888fd891f8018265a2842cb1b04d73d44e3d066b001ca06ef6e96f06e86ee0aa7f822936d7b01e25a6379330069d9f90cd1fa1ff81d622b2067f01a301a8069b81ac1cb407906c0dc7608055f94d81975065c418fb069216a0bed6841b3506cc41b2d06cfcbf08f1ef4182357f0a30667bb2e6150864173a0dc8528054f430a206cfe10b2c2c130928b66600191ffeb91090614ae46c1001c786e76e1063d0884288d95f81fc06801a660650739d5f81cff069d15d8dc4ca01a6e7bc32c074b819b8067d019fa06ee81d802994d01729344ebee484241069a018327b41d4dc18ac5775326ea16e52c17311432a10a010dca85806ea3e52c163c01afc37a34fd52b01ae1af9ee15cc18305755297a4 (cond (Nat.blt j 22) 0x14b74af4b301da8aa818694ac06706b94fea10e486c106680d9d2ec6e52f4bc1fb8be96c81d26012e0c841bd2f0197f4ba001d677a62a7075cd6b12b49d0ef0aa0bd01aa26e84aa5b02f67ec01d94a9818654a857b071e41b3532f06ab41bb906ca418a500e85420403fad54100fe85505e8003ad50810fe87380550ec42c1543b21b041c240e85ff5ba2f9063d0073c32706afdfe5f9c64003950cc106c8002d50c41e4fb53a0403fad5c101cfc1cf073e068c8e2e607595612406a8802e508c1063ed6f9eccdf81a23073ec1b3912406ef44e41ab33213e837f068bc1a6b6af009540304025504c1223069856c9e951dd98418f72f45b16625b967f065dcbaea5ad0ac15fd2e93b63aa1658ed0ac12e027323da86b42b048ecdf819767b8a95b42b04027a0ca9638055e41ced01cd1cb5cc04069e01d7606cc01db27ea060b818664b163a16e00d873405df53ac360c8601764192c400738c1ce273272a72d06894dc819f7073bc036e5d81069d01d7206cb01dae06ec01db37e60f620eec19fc068f8036e1c0100dc87005de01a347606a0060881aec4ab6a3061812b5a960e550a815a44e34fa217640a052b42a5c86010718e5ed50a81001cbb0e5060cc20ef069b418ab001cba7283b336a2630e43a7060c81ab07fe36e075841ab6060881d70068d81a3c7ea2a81fc5e06cac003b61d01 0x5ee18c8b632c51b041c27832941b058cad46c1269f718e81ec6f54b0418b767ada8ec6b048bc07b54f0066dccd4cf42b41967636078acde41aa7061fea1ad52c1d86e54b050bc56290a72108049881bfe00a7324069f658e8126267333f0029cdcc9cc98098407ae064f8298196062f2e9076d5fe0ff93a53bc193c4ee2ac01e9deb4193d0a5064fd8b818cba018a76ba00a7653051890dc1cbc26c076cc1b760dc85480403219441078807075881d60069b10d832990e0115fccca4aa93941a350679c89ccc41a692f17250699c5a938c1d3eea54241fba52090593294a812365795fc2374ed1ba3ac01e94da50c0b80187f43b431101935062cc1f41937626072d418c1c2106df41ae306aac1a614bb4b71b807022c77923a23532d5fb2c65782364ec201cf762c2372bf32c01e9019342bf062c81f01936625061f81cb406236842f5e44e25e838182487a643a04b9ffaea5641009632504a06ff41b7906afc1a3d4b74b32362317ad7735f74bd4bc329621950b061e988681155c9399086d42c14e1625a6cb42a052d0adf63b29a81001929a64b52b04a8b63ae9a8101de0acc18a65aa5b2d2c12bb7f70649c1bc19295f8061c4fd4035d94c17e02f64b24b1066d07d0bf81bea06da01a36a95cb0b06a572c6c14ae2245ea333152f0cbbb5bed6c17a70ed64380593714a8100186a56326e))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x15e51240b20da7218069f2d0a810018386f00feda3805fc441200ae0a87218061f2d0a81019f428c842012b2a3d962a040077f41827060941821360063fd8d5e3dcac186f06b841b2b06ff41ca10cb8738042e818bc0fc06de94c1c952bc8dd6ac65296e87e86fc76d661d2d46c10a83208042a0c8601327410a056e01a7601ffc1820066fdc94186906aed1801b3d060ac1e30065f41bf7071ec3dcf8d2a81aeb071f4b312a1daaa52d46c15b95eb072d18cad42c12e20629f67ad8e815b0729641a041a71004310104ca5042810d93108048fc8ec0077bdfddbf4186106cd41823078a0197506acc1bef071cccc83bc1b6d5234a206b8dbe01e37441a69067b5cf4010c804173d5b1281ae46ba4fb0da97280436a5ce0147d009732106a52d4ac1a93b52b05ce5086810da9318048c4c650828101fa5b9402a1cd01734065e0c5d082817380a83108053c60e5886810018e2323063d9c6c1b260d6ec1976964b52b054a1fbc069906ef81c62065d829021fc078a819be06963c01f9df99f95f88c801ec18f365806a8509b65b952c1076a93f81cf406ef13d81c604fa06ba81b2207788032ea001065cc18bd0a10bb071841dea07694b913f81a71067941ca73d491fac1df4964b51b049ddcdc1cfc941b50b05cd03fb25e0114a96086542c1062378a8cb42a04f1be6a1eda8659040 0x4a6a74f5522337076941c610ed16f06fb41bb92e9241c37133fb543090550ec82c1b543109041d3400fba55041cf95e042812872e4bd666864cb2b05bcc1aa4638521a046ea172a4a811c6078a0b00186f3aa065a53b4b841d7f51da41bad062e5dd4197d1f05ac0054315059f81d7c06ec13e57981da82d6b9bbc4807c402e48541071cc67284b71b666095ca92a06192a4ac10788c6a85cb2b04ad50e148681462001863075e1d881ba6075d8ff4fa41d283f486a954a04af41dff0dca8680610e442c12b043e001df624dfd3bd2981e6b5a50feea196413a94a90638c0061881ba4075c8711bf5cf01ba0079a4df568d2c8da818ac3e2426425064f15fc4e81bb86a20f72fa00eb525056c07956ba58ec86c13e73e806dd9ef15f9a90fa818e001ce41b7d4234eafb9521904eb803eea5410f200183c060f418600f2377064d99b1da43e84d01cba067981d5d881868062981e6d072e01c3406de81af8066e8bc51f41d7a075d81996e58be50ad42c15de8418690da963806592d42c107807600c964105eac1df07ad6f90781d7cd895e849cc1cee06ab0bf41b260a25ec6fcda7ec6b05594369cca0172a941a069f2d0e810dca728040077901e2a060c9ce0187c06bb81c2a072b8fd9ccc183e3f436d73f0f04bd47406c917a873e142e5604ad73a942a041b216700cba838060ea50a81) (cond (Nat.blt j 26) 0x100ba947041c263b04a806fc81e7c5704241aeba95429041dff735736feb420906e9084241065b657290a810019002150c814b706277d06f906d81c3407b954b94e9eb9542090450758dea84cb2b0418fc638420a0435d8c20101d77806efc1ee052953506f9de2681771b1070bd4954b20b041aea625318540a050c6c82c10da831804cb40062d01bf660a9c019484812346036150e0145dc41bb8063f0e991d8de85c0fb41ba406f801d3007ae5a063b91854893fdcc905b50a86308040194c0010def5fd1181dcc1d2406f99172336d1c03ed5141064d4742414006ef01bfa1cf720721069d81d3836b0a76218069db6d2c136876f060b01d20064c83b618e01421cb0b061b710a810018a8062a4c76706eb818f27ae06ed81d2e06ef802d080c1921b20b0654ec82c14e67686f7316420a041ab419eb8dd400629119c736b06dd50c880a854380418be17a06fe18e150a81954cb2b041d2606ed8889385d8c1b26ed95429069db656c176c00187d17506fcc1ea2063d418ed76a371001876061f05d01bf207a841c660f200c87510420718418f3062f5da00061e81ef017206fc0ed50f81b6c06ef01ea1076a81da8065d1e9d6dd4c01b3e7d0f5dd01bb87be42a100372a0014284e973c5ba073b41c6b06ebd0b50b8015080c17335f512c1dbe40061c418770769dc77106ed4ec819715b4 (cond (Nat.blt j 27) 0x5c06b85d0019260aa7e5070b019704a607cb55d8c4ae1e455a37706080a9c182c4ea3ee060e87f81c7c06fe01c342f90a8521805028aabb6150a41071c81daa074a802d480c107e954b21b041b320609a506c82c10c1b2b060a435d8c6014bb3727e34af001bf1071841f260086537055e98852b5881f841828a7d853a040070f8280b2ef06a7bb4e03e4060c07d01bee070a9db9dbdb2af066a81ab606ae81c15e12dd2adefc028f07f1b9070f47ccf9c1bed070a41c31853cb2b049fddb1db4636ffed854906e57ed2c10bb0d8521805eca172d0a813b30018f50739c1d691090797b406fec193f4751b31ed071ac1c371ef2220ed76380419b2064d250b2c2c15604a806ac4185eb81a5dcc1a8ec01ac19790018f20767b106fe0193c7f862e4721ea070801ef9078f01aa406cc01aa200c954305dc8dbd1e419c1d650738c1bf53ac3ba7687674b076f86dc52a05dc15803065c032a54a0173307a9c057972e2f92fc001c81b12c41c4ed41bbf070bdf9c87a8141cf5073cc4064a51f01b92881ab5076b41cbf2aa7b000652020529c29d882010018ea06e7a906fc01ef1575070b057a546b065a87881c60064d0ef9edd5d81ea272e53a952b21b041cef06e31389594e069084210806e5508641001a899c691c99320262472a3e8065980063946f41c3b0697a406fac192f3b97b25707f9 0x418675ec066ac1c6710dd0196f07be41dbd065b44a51f01a3b061b81bfd143a4182553d071bcbbc3941c7f060ec5adcd08e4fd81e7b1ff1e496cb42a048d5cea58a8113213377e001f36064f838c9069c01864066a01bfa083981822071b0bb03881c7c060e05a11e57a41c2a060fc18a4062a598c5ac0064fc193d1fb0e2201a6f0618c19a700cb547041d34076e04e41a36477234072c99a01932a8c543a041833062904e4213a13b13c6f306ec40064e81936141a34071a02fcba01a6c0be0618019a4071e0183416472d6e122e10015084c10054217040064c01939064e0193707cbd3ec18380bc081a69060f419634f9070a56c939818a0068c41c652e50bb066841c75060c4585ca81bf357813406acc1969074bc1db31f50ff176062b1bbc18ae12c174001930064d82e81c640bb0d6543804186c1f3071dc8b50841cab4f90709ddd4ff5fd01c3b065fd2d4c673437066d5de4ba4d00c985105db721681a6dc85a041e6e7c035d8c81fb95329048a8e95fc83fb58e014bed6ec85a04036a1d812b60da763805fd69db216c100192a648881ca00ae7e9070c019743fe7f7071b16d41ee20665b67e54ab018742b418237e8070bd3b4fc4183d070dc2b818601e7071ac884fd41bfb07cc0de95e4f11f901841d31074bd02ae0da853805de92ddfadfa938c19664bd077a0b9650ac42c1))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x41f7a0668819be0dc65180418b706a8d9a41d2306ad650ed46c107188192a0609bfa90c24107bb54dcd2f197a92c143700c8637043fb18e01ec9fa4b0407570607aa5950a4177c0754218041fea072c81cec0d87518065972d2c1065d8006685b065f99d402d08541fa42109060f2d0a81068a800c1f75005071e8014197f0dc8658040101ca300907ecc03d10729c0381fb600f065cc02a6154100d065c81d2100c065c402a6114100a071d80241ca3008072b801c1d67006077a80141f3300407ce800dde800c18ac002777001efc0658c196a065997d41c785ac2620ef2f80ee541a64201a7c07aa81870065d819b4077981ca8071c01c26065f018643ff1746e7130383c832a1ce01060b41c3913a09bc08f44ecdf1ba04c19dc007d8019680ed4c1a7a061b819b207090c0f0060b0607aa01de4069881c762f60ec0729818621726e512e5f3071b8eb81d602604a3070d01de6061a451dc8dcd4e810b65ed50e816fb07ab42062b45b59b01bbd56d3ae16f16a00193f065981ef85f15a80eb441a78061b019b0071b12841a60061cc1c22283b8182a562144c418bc0cba72804021cc98123c07789cc50a5be01c727bb065c01ca23f9065d81d3c0778002550c8107a8c688dd818b812a1a3062e84bd9c400658839cd069d01868066b01d3a065b81a3c1421a16f86fa0019610e6301a73 (cond (Nat.blt j 30) 0x5bc1bc4c5d8828117c0d97318051b800e2068cc1a300bc068bc1a290e50e106088d0779ddb002d440c107bb8b07cc81f304419524e59328ac10759c18ee07acc1e330758c032c85c100ca21305fcd1499b01c2ba43b21b06906c82c1066e418dabdd95bc01b2d541a17008532206a5d4ca41651b20b041aa206a901f3a08753180565519c00bb0b60c1ec40029c2c02e82d41b157f610025d9401079a9751090400a40a70b3068901a210ad0a80b60b20a1881d64076e1cf41a802d0c54106807c8c1f21964ba2b055ec96429065932cac1074d818bd07a881d327e4fec642906592c82c100ba203058ea90ed46c100ba4130419a746546882c167c06be8365d460107dac036595014c36594e013ed503654c601069b94c5902c107c950ce5ce906c1002881d81cc19e9067ac19f007c067cc19ef0a562a61442410dc851805700a9643041da46bc5d2069441ef007bba0e594a8100c964305ec81e62071f01964964ba0b058abfa908641517640a0403a99141069db25ba92c1d96ea4b0418c3bd972d0a81062903659460100dc8320402d944c10fed83804197d641a3d063941d31060d5d7b8ec6fa4b043a363b19681001a418c18019b806f062066f01c81c1e6aca42b51b04032d4501a42cb1b0432d4420100b541705bd1f9ea60c8641a96510906597292c1965ba4b0436194601 0x765bad2c1001da206a804e81aa406ec019aa060d070ba07e99dd0c143061b01aaa1e4ba652190418bd001efa079d94652ba1b0418bb004d81d7e06a801a7c0096532041fbb0cb6538042d01fa076e00ba423043f1ba818650dc8308041ef4839520a0594ae82c1001e7506ca594ad06c1061b018b2001a7312d12aa98320904f076a01d4c8201062b82004a01d720819e30ef381e70001a6f0f9069cc4a44981a6c1270d8653805d882f4283a07ee9c985069f819780779018e80f0a962109046c41af9006521605ca02b81ee8421ba0b040069a849048848c1a3e004210705cf4029085410b70ba1bee9082411ab728063841930076f53b0187d0ed873807197ad2c14f238d001a640fe069a03f03d5ce02cdbfc1a740b6965b41b0469c1e630532108043841861068d84003e03c83ec1a650f70f90fa0fc066e81dfd061d401084081060dc28a6076b81da856c58c2c18c2ec2fc1e3e0a0b01a346fb77e0d87538043b61d601061d41a6e975a43b053a82be596c86c1cba430907ee90c241ecfba9a05bbb63fb1a813e0c64eb2b0400ed0f1068f81a3b068d01a3a0f00ec0e70e9076510804287b075f402590941077c1dd41f3c07ce9b06f71d075c818f907af81e3e075b818207a58ac82c17e886c82c16773419e6072d9bf54dc1a3ca65b21b041ab70875108065d6886c107cbc365d4e01)) (cond (Nat.blt j 32) 0x1001b75230a98421904022ba96421904022aa65421904006dc08a86fc0225a9732190401fc07edc0222a975409040222ba6540904006d941ff0001b672210f6001b630a0a0006d8c7fc5f001fa168007e86cc01f9a96410904006d807eaa60c4241001b3f1f8a9821090401f506894006d81e80006d8819ff001b3d7f4001b3c06988006ced2b801bb064d80078dc2f001be0e700791ed4006cd81871001b3546b006d418f1006d032dcca01001e2f56a006d82194ca01007941d94ca01001b2c061a0006cac4fc01b0179001b290dc83180401b10d843180401b20618801aa08652180401b907652180401ad063cc01ad06684006bf97fc01aa064b401a9061e401a9065d001b10e2006981a6e00688210c420100694196b001af65af005d4032e5c01001af2672001def00cba650401717f8001aee00dc85204017000cb65004017000d865404017f0e7005e83f00173009764004017800a6545040176009654504017406190006afc3fc0168008643104016a7e80059402150d81005b401950dc1005ac01950cc1005a4019509c10058c01d94401004f801d904810058c019505c100584019504c1004e05881aa716113f07eb41a200677ddec18001d94c810b8060e87077a81a04061c8ea42b41b044077b41a73a65cb4b04006aa01d3906885ba0380390013b06a9dc76306888196b6e7527 (cond (Nat.blt j 33) 0x40071c0ca81a2500c965ce98ac100c9c1df900c8a5d690ac1001c6a324064f802ff069940071a4c881a2a001c683210698000719cc801a73001c65839752a0400718c9f400718a0e5d0a81001c60067ac02f2078b402ef068f402f5654ba1b0402f1067d002f4078f80070dcbce616886c1001c362f1984a21b0402eb974a21b0402ea964a21b040070c4bae60e886c100b965ce886c1001c2f2e798a641a040070b4b966298c681001c2b2e398a621a040070a4b8662908681001c25839641a0402b40639402b30678002b2066f402b3547621a0402b1537621a0402b4543621b0402b2654ba0b0402b2079e802b1079ec02b0079f0006fe0abe62994281001bf62ad98a210a0402a6067e402a10679802a022d009fd39c02a01e100a80c9d8428100a89505882c1009b01ea000a841ef5009fbfad95241009f3fa995241009ebee995241009e019b4009e41ef5001bbb07be8027707c84027607c98027507ca4006ee09d2a6150a41009baa5d50a41009bae9950a41009b09ac8c0026d07ca4026c07ca8006ebc9aea614ca41009946b40265067ac026307cf4026307da0023707ddc026207df0026107df4026207e98026107eac023ca97541904023cba6541904023a239a96541904006df88eaa614c641008d2a5d4c641001b7907e90006de48d6a6148641008bea5d48641008b819b3 0x11bd22a16206cf81b6e36e37600bd452ea0a6dc6bc7b47fcaccaac6808c42a869029fb0a7e42c49b4e32e06afc296f0a0c41fa9071c49c4032e85c132e32f33507698cc4cc9946e82c11b822a08cdc1cb31cdcc1aee2a73384203393ff008d883730a5f801fb0a62af2a800a410304a985ec8b07e49f029f60a7d02b0ca49a0906ae82a7f0a5a8282c07e901c6c26c0a6d0ca8cac1da232d32e1b508cd08d063710a5f000a417e072bc312036f6bc2a30d8721804cccdbccb93a07a0cd06d06b4fe84b8f3fb16d1b600aa81b650ae653ba2b044e0ab06cc1d6c020f6d0a81389fa58b286c11f60098029ec1f22a627e07d27f17307717707f8802e90941a42b10b049f89810a019a500ba6210429a71f22a206cf400c840811a7a62cb1b0658b2c6c1feb6219042884b41d4c42011a7073a2e994c641383729960127e23b070f01c7883d962a04c840375065bc0373065c0037206afc0370edfba9a04036e27d00ce3b1fedac100cd81c6800cd41c6f00da81d3600d9c9ac036632500d948a8036432b00d8cbf00362065980361075fc03602fa00d841da3001ca4360985a64b04033a975a64b04007284cf2629d528100ca25f2d4e8100ce01da6001c7b337065a00332260001c7b335069f00071e8cd01a2e001c793330699c0071da16590e8100bfa5f2d4a8100cb1952e8ac100bfa55298ac1)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x42b05818bd906fec1d2b32e079e5d728868101b079b4890390f2632a42a90e30fc0adfc70759429b70a4cc28790a0dc1ff1072e41faf221fea6429055941cfa067f5e80911886e82c1584f1732c0729c2a750a9c65d6e92c1076e01843f00681ca80e4974ba2b041db80a8e81a2517f0150f60bd0a4fc827e2a306c9c6ba64109047e428a0301a23117072945fc5f41e42a34072d25d32cac11f90d97438041cea0110ba23953c067d03c82e41b231f60a1f7ee990a410e100ba625042939a64cb2b0436590e0127ba21b10b06e98842416b30a7bc4ba993acac10c016307a3a6174001dc1be6067dcba83e1d4e01754cb1b041cf4072e00150408107297fa8842412f51ead96ea2b041cbb759621a04bd401762c9dc2ba317b0ef0a484182d1889830a8a42a27964b21b04ca4694022417416c37a0740542108045dc2aea073c87981b352e1068f01d2e7ab3252e30a0f3ee8842410640696a52e62e70061bb2720b31ad1a90042103048901b751691e4074ae592e86c10a3c81d240acb570a6fa5932c6c10a7fc5e0ad81d50420113200be45b02b86a088cadcabc92ee0a6ecd8c52341b506d1b41f20ab8c1ceb36b37509f06e1bc27f2b143b43a06dc41a45941b2d2b22e07a4063001b81cea0a8d06c08802b469c29720a0d01fac071d250ae82c1963ba2b0418a03310a9981d247a1067 (cond (Nat.blt j 36) 0x48077801db60cba658041c7b2be2b22a42742732231b517207b84797fae882413b60ae4276360a8d327ee9a8152e064d42a21074a7b7f25681a21cb0b05ae553728a8101f0a4ec3d029392f11360a4f41f403ee994107a0ff0fe2ee085421804e80816d11350361042011a316e381a71542aae1f91a707888abda074e89a029fa0a2f01d22581d703a2154c5882c100bd8606df8ba829360ef07ff02a2a102a6a27e28b305887d021d506010aaac6d965c1d372650a7dc1cffa62cb0b041d6c00aa81a601a21a0069b01c3b1402f20065211041b792e50a4c43a81ef72890a694800641030430a9905fc1a3d069a45f5d532cac1070dc027608543180421d0c60100d8744044dc7a42aa130d074b48ec29ed073d4e0758c007bc002e884c10a5f4029884010a4a0384af8215042010874108045c41a3f0d8754804371d5201173753cb2b049e801d0c50136c1e0531610b042a77975cb2b04365d5201074848bc29e1073a69872c2c1074d800af9c19c4a03bcac09bdb079e48c0800b621106992c86c1274075bc29e10a28c1ffb0738c1fb907d9c8acc062570074942d41ea50637ab06fe5d32c8681072c801d040810a9ec365c420197cb21a040060079c88a43a0029905410e82672ad1200a5a52145b44bc1f6100a621104287c075a01b302d6223569068b428aa6e606884360c420113e 0x106f9038c62f217b07c90adce0a4f8223b1403651e50b0dc29390b0d42af12c72360d874180492b6076a0d0be0a9e802d880c153e223060c4f9000ee5078828262e7241df80a6981f201afba6420904d9522270b0cc29353a5d72d2c13ec0ac90e301832006fc2c310a4cc2aeb15894361cc6010cac01da23bf060b25cf2cac15382a2002922075a02ec1db6006ec1aaa0ab1e56b93ba075fcab429210759c2e81db500c33e0e607ff8afcb22033a1ba1a70a98829240a388287c07590283607d88ab02b45bc1ef807698021cc8810d974180470c2b65cee8ac10ae3b63b81e15fd06a98007bd02afe0ab99ce590681759643a0418263e0315420a0400075423048982a02abf01e439078f82d05a41de61ff001d41f370a3e425d00779512f62a32331f552e438222001f360a3e0296e0a5c05ac9acba41c340bd074ac8a08847fca8c1de40b25c617c06c075d820a6c01d3a0fa076a0022f0abac5ec8c0296f27f3ff075c767ad968107083d952a041e370ab8c8ac21d0c2010a0d01b2e0a9e8196f00296907cc428f3266070bc88c9f81dbf48296d1e30630a6fcb90296b16606a902150c2015271310a0c80361d5010aacc2a77075bc1d6d0a10f327a0eca6480419a800feca5041d31fea6219049d8fd81d7007f83d972a050dc84281972cb1b04006607ca028ea0ac0af8c2962073c42abc)) (cond (Nat.blt j 38) 0x10ac8cf4b20b2ccdf02aed4112aa0ad941fb10a7a4e842bb30aab4296fed8fb6b041de0ec9fb6b0594f2cac11868e1f7196812a93ec0ed8718041f661f75b51340aa00ec952045e41daf0aa00ed95605d800482ca10a9ec1be70abec74aa0b2ac29e317c0e00a59c38429e1076e4dd02ae52090b08cd0aa949f46b01fa90a5acde4bd4021d510106bec2f90b01e36087421804a882a01ea9076ac1df90dca7480421200ad0ae0aa008841fb329ca1d3718a8100c36e0aafc360c820100d8634042bfb0b1e42a7306efc2af307e8429630a6ec5d029b923f1e72ed078bc29bd1a01a236f0a30af0ac9428250abbc1dbf0a8bc2af10a92ec0ad754db2b043e85c46cc36550e01d9ec75a04ba02a7aed7fb6b041dad621cb0b0403b5d50154dc62a05cc00082c6f00ab46b43f06f4b0064213042ae907fc41c750a7cc9a4b901e2518cf068c5d85b050abec31bd0680670a1e46e82abf97ca64a044e800c6d43e46e880ab9ca901fef0a7c4aa81c732672e20788c4174141bb433a16a1731a10a8ac5a01ae80ab0ac076d5d4b2c6c10600a7b800f71b8182ae52a207fb429ef2a8071c4994b801e21ba64219045c40215098106ec0cd85985bc5f42a250723b40a89cce06cc69899c5c89f4edc1ae40875208041db0006520305b0a9ac1d730760778400f21b360da8798282a1ee2eb5cd077f029aa (cond (Nat.blt j 39) 0x12e014d9c1e39325f290a81078e8d9c8d03a1c86011f3441e6306583b2bed2c10029751e7077f47c43b65ce01079a000a00602bd2f40c7f81fad382ce50adc42c2e079ace85db81cba1e32ea07707985c9c1a270a6d420ae852901c673a05bf013d4bb56f81b321f1001f87a8accd894e81ea907a8c1efb0abd42a710a6dc29750a4bc1df723d2262a01f233f2b60be07542080485d50281078dc2b6542d1ac0d97218061f6596810c1c66073f02b6b36c65ba43a04013fa90824197ba42a048a42bab001f244b197cb42a041dbe0ae9c0341cd3382bfd2b01f107e802b64dba431904dcdd801cac1b50aba429ab0a48c1deb3334e34ae0b0dc43a03661419f90a2cc2bb90d96218052b04d363b24e8107f940079e81eec1e31a107de8007bf4ae403614d0137b361067d08bf617a92c1164107d05f83941aff3fd1ba63cb42a0763b18e8100cc363ad96812b607e942b693685283f900736200636900532e0043a80033ac0021e5001842cb00aaa81fb806fd8297a0aca82134101e660aba0d8c99800605429f11cc841df30f30b2bc2aa906fd42b294b80b2e4aac1fb70a5e42af3323401b2a0087536041e642b106fe41eba0adc82b661ec2ae1300e523f01e1530b2b42aa706fcc2b273a00abc54541fb51aa1312b137a078a41d50c6010679190e886c16e3eba2109040682ca90aa8c1bef 0x12c2d3426e3cbe81be52ad2a20b0882c2606506ee4ec84653a42b04ed4207bccd18c90fb01ea14bc0fe0adb42d70067c0bf09d01d000a7901e661b13254bb07aa000ab202d3126b30bdc1be22aa3b227f0b08c188a84413d97ba65a0429e2079912e5d6e90a8107a941ce3641ce2002a050b4b89a092f406efca9c9f02bfc7cfe08feba649043073841ce0b652109042b6807d881e7a4b500294029908c10b4a899052f006eeca8c998ae89d52cc1e78d9eba7a042cf0a75b42b041d61002882c3f2243a4002808fd73a4072b42bb00aeb81fbc542bbc44d22507b98e84b0ce881e743818fe0ad802d63062f4bbe5f2cca81066001f82baa0aeb82b3218ac09d4018c8441073946be9932c2c1fba64090437298a01078d800a6b69b2d0e81ba6f43b047e01e33002ba20ace3adbd0ec1072f4e9400742330728490aed02ba00a6b02966078b883760d97328041e6fea6f43b07fa990241268072e4022f071f450aec01c6b003210104df46373141eb50ac9c29a70a5841e293712e8731ba0b041e6a47f97ba43a04006b0c1b7733d22d074bc1c68002b7b33e0c1d2e37c007dcc0b2e45f8cf57a82cf02290c8f81c77074b42b7a37da65b43b0401f52842e53692bf2be33b38b8c2bbc20da81e3c3c8bc30aca029ec066ae996d0ac13a40080b2d45e97982bba2bc1f33393002e994c12e23662bc))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x41be372b00641050428310075321044b800e13c2d304a50a9941e19850884c4b07bc49c8f941f2d5264e80ac9c7f801210bf0e00bb0770b4bce6604a40a9910844c0a07bc07b50c01802a681c7b8f901f2c06facefc318a809fc18425250ae982b264eb1fd12c3651312a10b0d13f0bb84f81962004802f82fc2e8380506027e27f342d2e63f42012f1ec42f7c2a674a30a98c1d81bea3be0083216047b830ac906d84a8d8c4bc9fc4e42c324fa973b21b044ec193f002ec2f0a0b4ad8f02d7c089f01bf327b42c70ff42a640731e9241eb012c4a00a98031ea1ee06f9c6806b13e13ac4e84b4193e0b0c0ba81e661a61418a0002e82ec2d82f01c82d2a258ed1fc2a3f3fc12b141eeb42b6c2a631e8201eaf0b5ec029909c11ec06f96e90c42414f00abfc187d4fe1e927e0a09f65bacac106fbc193a1a80798939c2c2c129003e03dc2e02c8fe0ce41a73068d02d777e617f5717e5161338465517420a049d428240d85108053b0ae42afb1f34fa0afdc00b43b64201294b3002cc2c01a8edc2d392e9409cd42ff2a706fa8ac863b50740ad9c29e70a694ca19a81ef9076b452a90c1e6f07aed8073b01ced073d419b00b3f81f790ef75dc42a05fc400b10b4dd22a510ecc1a0ed429a307bdc32a7389c4bf41be82b0326076ac29e52e7ba6fb4b056066b41ce9073c81cea001bcca800ad0ae (cond (Nat.blt j 42) 0x1073dd4cae82c12bf0b298c92906e82c1fea410904ad55f55b800c2c7d0020b1f800cfb400c4f19d40084f01cf1003d83e82c4ff81f660b5ac1a1307d802bb20acb82a740a8c829ec07ad250ee82c12ae0b1dc847457123c53c00c974104d9c843d43943a0e34b24ea26107fa15cc1fea0d96528042d7b72f00d9634041d2f065b099c364c8601074bc1d2207bce4f2d0a81074d8d843fb616010a0c41ded074a8bc800f10f30f20a93f62c1f380a790fd01eac0aea81801bfd2b70a1803437067d02f429a207f895b41eee081c29073fcbc41e7d5210b19858c032d0b08c1c800ef0f00ee0f10a0f8ad429cfd0907cd829e23f207aa82a6a0aea01bfb47c0b5c02bfa0a5f07cc02d948410b6bc1eeb521ba0b041cfb1f9074a05b44169168975ba2b047d13f93f14dd0868176206fac00ec0eb0e90ea0e70a23ef101f310ae8c297706fd82a650a6f4fb41ea51ee07b9c7d85a8015081010b5a87b8abc7e8297a0a4a1cc40150400122206fa13d888cca08913e001290e90e40e30e858f07f3e72c2d374381fa4ac6680680a9b02da84290a9c07d44e09cd207be0907788c9c3a64b20b042bad52c2ac0a0d45901be6073d1cb84cc7c001270e50e60e20e70e150d1f84360660b4d599909c2a6e2711c1de03250dc7518041f01bf03220054210041cfe1341f10b690f8c733210aa45841bfb 0x1168581d7f0a7d8f074fce8d2c090c2be00af9803e991410b6d8be81fad47c46c0a6ecc075bc1f310b2a41c6042d0069c1b45983991e4cecc9432e90e0146a66206507eac1d3936700ba607042f83f02ce83ac2f100b6505041d3f07ffe9d6d0ec10d97528042fc01a1067160381d770a7b91cc7074dcded1b42a780a8c81efa144fea6539056e8bb02c31074edd6e90e810018cde4ba41f39078d83ac8282ce1005f418c4f44ec189e0d85328051b80214c981074c4be44f428a80a2b02bb47630a0a940a0b9972d0e810d95328045901c31065c81b203fed8ec95a042c795b301c177751a4dc91f90ed8cc19b007e881d2a965b43b04cddded60a0956c81d360fd074c406928419b20e80a0902bae018644d1a36f0064215041d2b43a2f50c28a00a4c90dc1d2d0749917780b2d8bbc380243407c981f2e3a93ab0b207bb000a88c28c1f77013581d292f34781c80b2b0db12c454320a9902a223a52e030371cca010a9942bad73cba0a04bb4361cc20107cdc1f3907ba4ea00481d252ef434368082e81f2007ca0e8ce942b01ee6005b12391367473941ba0b054ca506c1074892a820668c1f39074908626073f4707b8cb981d310b2b4932b00e4310b290b9c28740ae882ba40ae9b657a92c1c95ea4b04ae2572e928187d953a0419ed0a7d81aec009164281cfc33f46b428620073f81f6f)) (cond (Nat.blt j 44) 0x108cd4836606507de529c286b1e134c001f7a4a7363067f83a1cca0107e8c1fad16207cfe5f290e814a413007dd801e20a80a74e928b0a6ec02d040c10b28029ae0acf0ef02bfe33f067e81fb03315c2c384a507f982bf400fba45042bf50b7b01981d763ba4fa0c253d32f0a907ea54ec1f3b4a100290d84cac1d77075e8033e741f7100d9743051fbb5fed2c10a1843b5d4a0175dc43a0401b907f07e07a3c2c307c1d6f0b79d432b07ef82bf24ad0a7b1e841da00a1b02cba071c50f801b807e17707d1ce0b0bc3dde075b8ec8ecd2fc2bf533647c674075c81fbd075ac3c46141d7047f3ee07dac49440b0de906d02c1532b40b04ddccc82cf9006d41ec1e8ec11f0fac1f681220afc8ccc19ee07e919c41d684bc325067c97882cf83767ba5be530068d404a6075bc4acc8003673334520f0001cc1dc80b0a4eb52e51cc2c250aa942c27065c45069075a83b654e01333320082bee32f475067a81fb607de8fac1f2c005b82dbe95dba4a041fb40a3811cc01ae07406f07346f0aa85407590ea0f881e66075b840b08c2c254a0075a552fa12507ecd2891c829e132c7760afac2aa996dba4a041c650ed9658050c401ab07106c441d613a5611f41da10a7e0346c0a9f82a3c3bf481e63075ac1d662f712207ec12b51fcebc29be00ba40505dc81d710aa942cab071890bc01a906f06e (cond (Nat.blt j 45) 0x4b07ef02e372f10b198e9ca073cc6081de45f7588e41de30b4f12d800ec1e50ed7c78c79ca2f0060b82e360b194e981a694e9381841ce61670b0941fbb2f222e3e64a6077f82d230c5d50d01828a64b10b0464bd0190698e5cf2c6c10aa812ec01e30e86c78478995c6141cee4e52858c2c2107edcbb88a9d0075413051e42cfe5f1974cb1b04f802ce1077e002d840c10a9f10c41a3e16e006fd72e843536c3244780038c6fd10e059380513e0a0909c14b54853a538d3892a41ba64250a780292c43406298032550414b8322feba10905532e868100e486e82c720afb81f7400cba47042a69fea6419041fb4282006e0f090b4bf11c8edc2cfb0a1d4be92f02925002ec6c86d4e7fd0a7a12e81ce11b90a0881a382f9152f41db25e5754ba1b065d7292c1325410a042d27076b81f3e002dc6c06b9fe41cb12bd0a790ec51c41de90b3ca5d2e86c1973ba1b05fc44f801ab1b01c2c670a8fdfd82be346c37432e2f242d07fed2cc00c6bc1af60040afa401118800c2e670020b9a001a90af0b03e514da42c230a1e589030aef42a7b0a6f6172d0e814fb4b40b646a07e981e22068890a019fe4ac002b42b8d9c2c250b7d94b6172e928107fb12c92a91a10981e20007982b02ac688f853b41b01d7c3e0382c233cd902b610afec29bf0afe5a882df2182df01c1d790b29429b315fac2d29 0x40083301fff0032000ce07ec400c50021f306b1800890a0e001f20f7069213d93d4ec0293f4670b1bd3b01df93360b4cd2b000681f0244143481fac1f307fe81a6a003d462019c7bd1e52f53d06c02835375fba64190401019c0101907b29932c6c10030aaf00082bfb001807a079dc0ee4ea3c5a02c26))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1131 : CC8.value h 1131 = h 4 6 11 := CC8.value_turn h 4 6 11
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v3038, v18]
      cases h 11 13 14 <;> cases h 0 1 2 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2509, v1131]
      cases h 9 12 13 <;> cases h 4 6 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2509]
      cases h 9 12 13 <;> decide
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
