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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,false)],[(3294,false)],[(2509,false),(1131,false)],[(2509,false)],[(1435,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100586610c8241004ff990c8241004f6990c8241002ac2bbb72442410029bb6504241002e6618c4241003da61c84241002d661884241004c7d0c84241004bf90c84241004b690c84241004ae50c84241004a590c842410049d50c84241002e03fae5601002d83f6e5601002d03f2e5601002c83ae55201002c032e55201002b83ae54e01002b032e54e01002a82e550e01002a03ae54a010029832e54a01002902e550a01002882e54ca010028032e54601001f832e5420101c00fedc50406803fb704101b00fedb50406403fb6c4100300fecb5040000009f05400edcb10403c03b7294101000edba50403803b6e8c100500fec9504010700edc9504000000ff04400edc9304000000df0403b721c100000033c100edb8304006a00a98750402402a6194100900b97650406c0321d8c101900c87610405c1800261d941015780261d8c100e00cb95404030032e548100a00ba9530402002e6140100600b9755040480261d54100000043c100b965504010021d954100000003c10087653040200261d1c10060098745040100261cd4100000007c100987250407802d0c94101c00a4325040680290c8c10180094325040580210c9410140084323040480210c8410100064325040380190c8c100c0064321040280150c9410080054323040180150c841004004321504000000af04010c84c1 0x1008a48ca61d94a4100797b6d90a41007bea6190a410088c8b261d90a41008aa61d50a41006ebb728ca41006e3b720ca4100893e61cca410088aa61cca41007dc88261d8ca41007fa61d4ca41008effa90ca41008e7ae90ca41008dffa50ca41008d7ee50ca41008cfae50ca41008c6a610ca41008bea5d0ca41008b47ba61d0ca41008afe990ca41008a7a990ca410089ea590ca410089469e6190ca410088c6ee1d90ca4100887ad50ca41007ffe550ca41007f7a550ca41007eea550ca41007e66150ca41004e85abb72e8641004e05a3b72e4641006ac6d2a61d8641006a46ca61d946410058bb72906410058fb6e5064100587b6e10641006846aa61d90641005fc6a261d8c641004d44e3b7248641005ec69261d88641004bbb65486410068261d48641004abb6508641005f261cc8641004ee618c8641006dff90c8641006d7ad0c8641006cfe90c8641006c7a90c8641006bfe50c8641006b7a50c8641006aee50c8641006a6a50c86410069e610c864100697d90c86410068e990c864100687d50c8641005fe550c8641003803c3b72e8241002f83bbb72e4241004c44eaa61d8241004e2a61d4241004b44da61d94241004ac4d261d8c241003ce6190c241002fc38bb72482410038fb6e48241004b261d08241005a7f90c82410059fa90c824100597e50c82410058ea50c8241) (cond (Nat.blt j 3) 0x4cc5da10868100cbdda0c868100dd50c9d86c100dcd0c9946c100dc50cae42c100dbd0ca842c100c94cba1da482c100c8ccb21da442c100caa1e48428100d9d0c9d82c100d950c9442c100a98adbfb72e64100a90ad3b72ea64100a88acbb72e9a4100b84ab4ac3b725da4100afcac7b6e5da4100bc4ab3b721da4100bbffae1da4100bb4aafb6e1da4100bacbd3fa61da4100ba4bc89fbb661da4100b9cbc09ff7261da4100b94bbbae61da4100b8cbb3ea61da4100b84babaa61da4100afcba36a61da4100af4b9b2a61da4100aecb92ea61da41009909d3b72d9641009cbb7299641009c3b7219641009c7b6e19641009b3b71d9641009effa5d964100ab6ea1d964100aacad3e61d964100aa4acba61d964100a9cac2e61d9641008c0983b72e9241008b88fbb72e5241008ffb6e99241008dc8ebb7259241008efb6e59241009eca92a61d9241008d3b7215241008d7b6e15241009faa61d5241008c7b6d95241008eea6195241009bc9e261d95241007e08a3b72e4e41008a7b6e58e41009a49caa61d8e41007fc88bb7254e4100883b7214e4100887b6e14e41009aaa61d4e41008fc9a261d94e41007a07e3fb72ca41007987dbb72e8a41007907d3b72e4a41007cbb7298a41007cfb6e98a41008cfae1d8a41008c48eaa61d8a41006e87abb72d4a41007a3b7214a41008d2a61d4a41 0x40460a86b95b04043ea76b95b04043c42d976b95b04043a43f876b95b04043d876a95b040464987a65b040439462876985b0403efdc9fa4b0403ed3f0dc9ea4b0403eedc8ea4b0403efdb8ea4b0403eadc6ea4b0403ebdb6ea4b0403b63e6dcbe94b0403e4dcae94b0403e2dc8e94b0403e0dc7e94b0403bedc6e94b0403fca8b954a0403faa7b954a0403f8a6b954a0403f686b954a040422987a64b0403f7420876954b0403b0dc8e93b0403eea8b953a0403eca7b953a0403ea86b953a0403f6987a43b0403eb3f4876953b0403e93f2876943b0403e7768543a04037d3a0dc9ea2b04037edc8e92b04037cdc6e92b040377c96da2b040425643c92b0400e783c972a040421943ba2b0403ffa43b92b0403fd843b92b0403fb543b92b0403f943ba62a0403aaa6b952a0403a884b952a0403a683b952a0403f1643a92b0403b0987a62b0403ed943a62b0403eb743a62b0403aa987a42b0403a8987a32b0403e543a852a04037b3a4876952b0403a2874952b0403a0873952b04033f863952b0403bb843952b04037137a876942b040378873942b040337863942b04036b768542a0403b1432ba1b0403af432b91b0403ad432a61b04036c987a21b04032b862951b040368872941b040327862941b0403a3432931b040339362876921b040321863921b04033e879321a040333768521a040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x58e1506813f1218e10428100029951010a654180429904201985410907a55042410cb8548042f404b240aa800000fc12e112b643f2e1e010148bb73eeac1013c372ffa6c1013ed3fbb73ee6c1013e53f3b73ea6c1013df73faa681013e372bae6c1013993db72faa6c1013c53d373aea681013cbb73e62c1013c372bb22c1013bb72bae2c1012f13b372fa62c1013ab72ba62c1013af6eba62c10139b73ae62810139372ba5ec10138b73ae9e810138373ae5e81012fb73ae1e81014861ffa9a81013fe1ff69a81012a12e372fa9ac1012cd2db727a9ac1012df6e7a9ac1012cb723a9ac1012cf6e3a9ac1012bb71fa9ac1012f529b65fa9ac1012eee5fa9ac1013b761fa9ac1013af21fa9ac1013a6e1fa9ac10128b73ae9a810128373ae1a810138e1f6e9a81013861f6e5a81012fe1f2e9a81012f61f2e5a81012ed39261ee9ac1012e538a61e9dac1011cb723a96c1011811c372fa56c1011bb72ba56c1011b3723a56c1011b76e3a56c1011a371fa56c10119b71ba56c1011d65dba56c10128918b73ae5681012810f327ae5681011fb63ae5681011f323ae5681011eb5fae5681010e373a99681011ee1db656c1011d3236e5681011ca1f6e5681011c1db6e5681011ce1db256c1011b2a32e5681011aa9f2e5681011a21f2e56810119a9b2e568101191db2e5681011891c261ee56c1 0x156e34036e59410fdb65804d16a65b964a04f4110fdc878051998c56f84594992f01b0180f91f0fc8758059c8fda6a04ff8500188ec43f6196015e212a1340c865280432190e012c7d86ea4b05a2c032a0cb9758056f5c3a92ca1230cb9658044f832e59201a96521906a594ca41965a43b043fb21e014375af284a47a43f61d60100ea4330500133a00cb652804029951413765b000ea645050bd6a65e43b07a99486410cb643804f981d908601203e1d4a010f87538065d690ac1975a43b07a908424147e05321080403ba3a40752108041d4c86014fc00000017c13700cb865804bcc036e19410ea1ae0cb87380432e1d60136a1f037c0cb6538052f7a994ca410753208040593f81c1c000007f056d8cbc5fc5e56a4afc29c032e1c810cb874805a1793f13230cba87805a6c2a0fe03f6e9601505c43f69da01690c86f0188f00ba8510419da4214c28c032a1d8100ca85404329d82010ca762804329d8e010ca74380432950e012a623a3b41e2da7e94b05295196952e4ac106321080419508601e94210904036232e0f63f01be38f4114908994c053800eda94054c54bc036ea4812e30fdba78043f729a01000006f04000013c113b57c2f516513f06d0fdb87804ba832e18e010cb864804ef829d90e013f91a3269b2e16813363220ea3e41b200854300429d8c2010a763180432e10e01) (cond (Nat.blt j 7) 0x42c839439978c03e05ec06000fdba404513d0e63e5185ad7c4d0600cb9858052f002a615411304f12518d0bc9a48dffa9952410ae07f1aa63c1800eb3f96733a91752650ee00ee9798f805983faa56015f55ef5eb1da4ed4b712c150fd0ac9948cc2ac1f18e436791a700965220419c3942c42c82ec03b70be0ae3bd163157b50b58fc29070a50690bd4bf06e18206a0a706b0680e31a742b0af342e01b01bd294063e0630660e40a757e07c0ae00ed58ed784ea4eec58432e5d2014b40a000cb98604ffd8ec2f973ad6003f6e1010a5246f0032e590107f0c8743804288321d4e010730c87528052d98baa5d4ca410ad0ac0a8d87ea4b054a82b82b42a11b91b01d723f6da8100df81d9781098fd05e12c002590c01759643a0432e50e0108753080421d4c6014e7539641a054e504281ea6410904037f0fe0e55ad3750b062775e3578d6cc32e6120106c4b447e2c02a5944122b0fda658041ac21d50e013e7975a64b07b6990241eda64190546590281759641a0421d4420100dd03cc29524d6b03f6a560107c3eb5fd000002f042e0e13c3401d94c810096532041d94ca010c86538041baa5950a41a9532190654e90ac148efc79c3f21ce010fc8438041d508601350e07f81ac1cc8420100d983942b01dc1bfb6995241cbfda6a044b9d00da983072ff6a68100da9810403f6a1013ae5ea (cond (Nat.blt j 8) 0x116cdbafe4b044de5ee90e810139c453a98c86417c5a8046d1f34e56ed23f233133167181d8c82010c7320804c00c763405d7258e812377c063462a0c96438041f004661ec4f66e6185a97320907a98c82410cb9738048d404f2007632007ae58ca4152843c4601e607d1444300fdc8580617258e814a022407253e010dc214c820100eb965050ec78428c5810dc32e60e014a04ea6ba3c0321cd013c320c8201a983219044cc822922507e00c76440431d90a010c76218054b8193ad88424107e0c74218061d2d8ac1010b10c06d81b661690ec16fc47512152f12a063125eb964290401b32310f500c8752054b83f71d6010c76438071f6e5a811f7062068004a43e50910a06b81941998e12e1aa2a54c8241a98532904021d4d8108732080420026a72270e906f071018c9af01cc2ac4a47d07a036e5d60106f0770f906d653a21b04781a987b8b73c962a07ae588641b96ea2b041d884201fea21090403fa1a06263f65d852862a6300fb0a147a4662a026e0c75438043a82d8031d95013dac9b0a1387807989803f71ca010fdc7380432150e0100c8722040321cc81a98542904cc92e8b9828c407f0a40eda642109046539642a0400f70c85328056e96c216590e81b96ea4b0402710bf0f20be0e8009c0fa85c03ac2c441b4c8db96a048dbfea9a04046747d0e84376690a90720b00b1 0x49e53c54dddcc7c803ae98c10dba658043a038c6003d53a93b89d04ac4b1bf95f9db81e05a86d470fea65804cc4afcacc3f714e011b20c4e94f258a811610ee0ef583c03c4076a4ea2706f64e61271285f81682bc1b016907807e975a63b0429004b44e826e6f44e41251265f61666f86787683656990e81166146b402150d010f24b432e4830ab4a86b006bb97e64b0404b04e426a6f04e01211225f2985a64b042150c601085430805bc55c45b8956d97ba64a041950dd8868148d437210a04f93ae5c8641012f09892e03e43e84e068dbb256994e816e75e913952173b4fb1ad5bb0cba658057b15813d9d6c59c5a254e98ac13c025d4c8112d12e124a9754290654e886c14a60fdc8380453c6c03994d8842810832108053d42da0f258a810069c15084201964ba2b07a9884241eda21090419d4e5886813ae011dd29d2ac8c43a029948d6acf413c5cac3e54dd90a810075323045bfa9908241ea6421907ae5cca41974ba2b054dd086810c9731804214c4201317420a04047c4a02260bd4819661698ec1011a93d95f801d90c010c97438045b82e91f0889ab1389bf01d98f8a17606e162085321804c974ba1b049327410a04c9d906810f10118c1f91dc7f5a9d1cde00a98350402a54c414bb6f56f71760fc16600a6537041b43f821d4ca0106738325cca01185905944634632)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x10683a9c85d94b07a5508241738542a040325061c19e54ac32a192012bb3266bae18ca41583f729e01a7c863a069f2192815520a74318052e50d948681550d8842816d65c0060ac9d94d1ff8fc09e4fa1690bf0fb89dc8a55e09e19a09c0fd1891a90029d944100a765304329952010a6520804029950812b80a654280429950e0100a6524042994860100a753404032a190100a7546059c0bc829d0c2012b50fdca3807ae14824120a95bd53cca9029cc8601b86e95b05297a54842410a62108047eb86219068f218a81017d1080299086016bf661954210904d9028c84201a3c852a04052b52952d061347a57855dd4c4ae4e0feda8804ad9d81cf05b45b98f84dc18cb12b1be0781295ba06200ba62507ae988241eba6219044cbae88424100a4213041d88842a83214c601eba64290617299281062067431620b0405204f254032a60410fdca88040372e8415232a972f4ff16016163112a1a17336b37a30b1385fd51ea09d1a20611e9783a1395bb42a1f013b93f9488aa04fc5803a5ce122aa5687a200ba64507ae990241eba6419042817bcc9d90281076410806a60c82411f60ee0abeba4109040214c9811e00a0b97e43b0654a906c16f208521080400fd4f627c7264f20bd0a10a2189f94f1de07dfae9952411e60a20e9a65ea4b04bd82bc1d5ad8321cca013e7003e53b802ea60c1 0x76ffa6281335c7db85a04ccc881ae004791818b46e30ac62f3a73222b41432e14a0133f008532104cddae4e9c032a0d810018b06bf4750feb87805500ca73104031d4d010a52fa5b8062891d0bf58a0e8018002ea15c1eb8532904b0620feba78041f3ae94ca4137e5f66ae00ca5340432a14e014403298d01062e00298c8c13f6eba85490402a10d810763218052fd295bc4000eb855057ecdcd194bbdafc029d0d0106285be99e8b98bb49fd7b8bb16a818744662ef43e06e4604a432a00a7634052e418b2352edba5bb4fb4fd5db2d52810fdc7680402e85a600cba3204b061e9aa41c8187c6f56755f536d43f2e12e96b92e827a5e9061bd184ba90e41a402a1cc4100ba73404280032a0d0143852c52436c3222fc6784a43231a9b2152810643e906366d6e50a04b3325316420a05ce1486810a73108040eb854290572ef2f000187067f068061c9bad9ad7acd8d0d4adcafdabcaf89c16fcaf55ec18654372e042f7c32e1ca0100cb87405d9432990e010fa64380402990d015b82f707174032e9c0142b00a764604bd0029d8d816eb6694752fe00a6422042990820107500a7426044075081b53e932e42c07a5321650b051f8d00194842010a7210807ae14864152477229cb1bc029cc820114ec69bfa56811acfe9410906e17a52c103a54c82412f1472326541a0429d8ca0101e067) (cond (Nat.blt j 12) 0x10eb13e3bd12a00cba60053c0f8e99324ac10ed53d7ad0f80642108053da992e46c11433291655e91667e34a7120e95421904484073f0b57e37e50f53bb326410a043e04e800fa3ad56b7fd7ef56d0f600193137c63a064913d8dfd3b9aa90893d0dd819380a106098895321090660c842410eb061a83a94f82a18ca01b86e43b0432a0ca01a7cb86a04ff83ec0064a9e8dc8da8cfed3b4dbc1e8dddd9cdd8ca19dcdd58cc18fd4ef3784e70f76ed061bc1d44b8ff4df0b3a10600a907e0a278021d50412401d90d017335635330c6321804196777077413500c6534051cd1f4d0a80fdc618041e82a0031d84814795ed00c7544041908ce9d2e4ac100192136c62a063d1398dbd2f832a18e010ca8628059e0fc1388dacdc4db0192407c3750086321058e150a815aa4bc072eba832907aea14a41ba8e95b0432a0c601121638521a0431d8c60107631080460ca843805db2a12819843109041d90c60103aea10a414f1318420a042e800648168d49c1ac0a85b94b041e5c8d6854941a40063a5be1990ef12b8cdccf4329d4e013355f3062f52bcce0cdc18ef32f063c52cc182f5832e14e013a076cb85a066148424100985310614e50ac1009854105cd419ca43922d0c753180431d486016e3853921b04cf7ae484241984210904cf032a10a01ba8e94b052a75b92b040fe953290403a55141 (cond (Nat.blt j 13) 0x5c855ac197b6b14793ed56d066bcfd930a9532804d762101e418e2162566a76c95b043ec5daea390ec147807a01d9ca5670f46fd4753f1066a49062b50c803ae1141060e0fb819760679c2a550a01242994ca013ed77a065fc4fc182c155801c05a42e90ad6e8491090183e4740e93f34f60ca75280431d4ca01a75b43b0406f646e5603ea06689d80194c820106294194c8601006532204f95a8c196d53f3e80ea12b12f0ef16a46d0a60be060dd6cc31d8ca010b25321396f8008532006a2e50e8106c0019767ef76f6ef4675393bb0e63e37b33e23746e33e167f065a54ecf914cc58c197b53f06613421b4690781cfc418399853219042842b43b55d819018605340eaeba8419043bc1ecd5afe953219058a89a5688ae41a18a150681328410a0509c0065c0eed9e419635353be52d6e95330e00605518c1c5184ef0f89da44b8014c85c17e83b43bc7ac36d6bc13c77a060817f0f94d894b8390d2031950a0113a0e90e62bae14c64100c7632043f718e01c6db85a053842cffa54864100ecd9c4193b52d3b65312eea14c6410ca854805db2a16819854219049f0e76300eb99b019365283b156e56427b0764308041b9acd0e0842812adeba821905cf2a0a81002d8195eaca3e90842108041a41b806b542d4ff0cb8708058f1f81cd03e43a81939768131064ece9cce5aa0032e198137f 0x4363476c853a0458d5b4017c4a8342c55c818c03a5494128f1a62c041db2e0e811fe4a56a373cb82a05cf2d8a81821b90b05886e42c10a7621804031d88c1102a15a58cda1cc594828173b921a045f0000c8630058f2086816b862cfe9210904042d4a406381d912f16b85f034be1bb1a05aa1a61ef79816fa7cb83a0400679dc7f67647624ba5ac4353e74e07419e94346f2066f16b90dd699d83aebe62c1435060950b419ef43a0e91b643f0ff060b5a0fbfeb942905544a145a8bfd3897c969a9d6e52c143a43c6e35ff5fdfeb920905fe04b03917894e8bd431d50a011f2003ac19e342e6ec066d96a10c5680391cf92e9773c4b40fc1ffae14a41eb8f95b044f99bbe54842410e90c85218043a94c081c00e6066f90a5b9c19b15a342c57b0bf7374af5a142a3bc4bd16157776ca83a041e5e984eaa16e4ac1863b92b059a13e01c58f214a8152b1e2fe9520904388c61482810e301089b8019aa57c42557a00ba83306a0ee4ac1feb832905df52cd5b44dc0067a42a0c86010c8321805b00c843405f8d6ac00a00a15be0a401ca5c9d1fd5c4fe8eb129403fae541066b4fe1ad819a05723fb56a3f2066d1dc018a2067bc75124dda028000c84041063ac1f818e5167062fd79432e0ca01e95f43b0450b4eb8f43b053e85e55891e0bd9ca01942f80063b5b94c906e51850b4fcc187d76b))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x10657763f76ea0cba7480400654ee417c8ba0f0019fe5e32be5e5066cc19b700edb910418d3b1ea14b8246536a5fc1007ad52f77753d53c872a056b1b81f01dfddc41813a4183553c762a05ea94b0c2a02a1297b0f8802614dc12018b12eb2e1421060b4b8d775ca64a04c9cde0557018077b76d5bb2b671395e9d4a495bd066ac19af7a1527060c41a21069e03260ca010c98428055190f0d841a275f314ef418ad3fd1143fe2bd4c197f30ae8afcc90dd4c950dd8828156c2e6fea62090405d380cf8032614013b977b52143857f5ef0fdc868041a227a052200feba505efc19f94d5ec1925214f2e4a81921ba0b0433ed2e253c921a04df19c803e32ec00c975007fa990a4136956101eb9fe1dc93e1fa81922067c8c8041ae2f8963ba2b04bcccd3fa98ca4153601cecc85d82c1065a8bf51a0bfd0d003ab76d4f37734f5067b662990e813eb2aa065b10c8a9cab4bc852b401dc53cd5cffae9da4173a52057098ba74a07fae98a41feba64905a958bcec804674be470063e9e81df97a019f872e4f64711b60cb8718057a50891c93ec1e1c4f71f41b95e31bf6f1feb9329043072071a8cb93a05e8404634ba063d9de93c97906c994f41f11b65e01bc074068851b4ffddb83a1df13e01d5199fe818265d480db4ce0690032dcc8100c7651044e16e018ee7e8853b92b04600b8325059d09 0x1068b1d9214e54ac173f6eb220064a418335624a77297ab0a8643804021908c11002550d413fe1e6854b91b048a09dd68c9e0a804ac04fa7b806a899d13f418286ba6b00a76428047c44a56849f8006ab53e1ed81aa06724fb66a060995f99c13e81ab24f94ab4f223e062989ac19265fe060d87d0595b91cf1ce1cd1280fcde9025a027d26266c2755362746b80c01ae1b813b6adfe954190407e57c1a31061edfc5facaecfc15cd5c419f9627625073320792a0c3ad5ef341c662884281428feba21904433153cba2a055063e96ba58ae86c12fd01f81f995b1880bed94a363a067c1888ea01b109018f44645ea06a80032594010fdc658043f72120100c98420402a611410fdc80804032600810660699df9559c19c19f3061bcf901ae24bb36d330064fc3ae50e010c196418998a420a0407a8063c92e1dc0d841abf3fa7bc5627e2564068f0be90ed14a22e62fd952a61b07fae9864101ecc1abc32a7b953f62d3674b53f77bf561061061a4ef8ad4ad81cc193f5bb0659418eb7f5942ba0b0472e22e1063c8306a94ea9d7290e8137c3ad33a5a500029909c11ffa9886416665a275c643a04ea40985a42b0617250a81fea4219058ec006391df81908069c92a8fe5d8800688819f30684f17b35b527d5350641819bb5e95e72e234506ac03d4021509010cdb9df15881896c81a70) (cond (Nat.blt j 17) 0x11bc26c7bb069ec19e146a0628e1ae50e81628531a0432e18a010018e31a61a006d90187b061e57c5b8d5b13f97dc5d07981821555ac182906bcdb955b818f92be4740c85428049108d2a16d0ec100b9427041b29001afa0669c1877061d57b5afd5a13e97cc5c0186f5f517d5ef061cd59c182506bbdb855a84d4ab01b256e50ca8528046dc19e14a4c6c127d1b2feb9319057d19ba9d6e4ec117a0158d3d55e8b9dab968419e6065b01876853b91b07fae14e4100b853504f85b943a04194c42015f1a7c852a05ee20c6e42c1fe93109050e8ab9cb20c6816fb001868061996f9ac14e53ad7905841860061914e1fd81ae06b253b1261b37eefeb921904197106394aa818151a4310c8bd43188420177c2e900c6524044919846803f71920172e155b29b2e4a81a6c852a055c4193c852b91b04006b8c18be2a3065c0183e5b85be166089a0ff45e97818e9bc018f012056042e066c0052f7ed06addaa54c8681db214a81ba8521904052c7ea06ad1a994bc183a065a055b45ba5366a05bc3f82640e367a17d638064daa16e46c10fdc628058b2146810018365ae6a0066c8ab468a9db216c15bb0a7620804fc88f8019480010bc1f36736310bd066a45c02fe14ae42c11202a101a840326144106add489f801aaa67c525674060c16a19e94901abc26706b813f0193000953250402614841 (cond (Nat.blt j 18) 0x12f25f90a764180438819b4006421105085942c15f537c5130018795418b16255b7061d5672b067941863068dd7d5ddc0061e14062c18916d8187455ca818e463c72e5b006791fd802550941370775061857cc0061d81bad4818ae6225b4061c93728063898e9cb16b819e22b0221fe9542905de5fcddccdb97c4183f00187406bfc64018ac62072a2b71bb5b2061c11063818e16b01baf09ad0ab87fdde1fc8db4006bf8187306eb8186d3c18ab5ff72906c90036e1c810fed8780418bd6355b10668598c371d0e0100ecb9104ac86d8192b7b1066dc1a315ae5b46355ad061acc72106d8994d63650a7421804037298814c1a3f7e974cb52a04e0feda38047d9486e42c12f6d86e95b04dac193ba3d862a0579019a03305e3862b91b04006198032a5d81061f57c5bed8dc19217a7066b568c186100cba7205bd81c8d30015084c1064a4371d920100dc764045064cc03729801360a6cb54a0401766e2063e80062a5885bcd5f4196d063e4183777f0feda68046daeb87a04369d0e010002e148c1063f99d179018a45fc6ee578065a019246e4067e818f407377aa7cb54a04ab0cb56cd0d94828101d8c2a150e015b416c230005fc2002e81f16f96a95c01b25063f818e806280187e6e806be0182e2e35f65716ea5235735fc6e2179641b6917f1ac1ab1a41f8199d818ae0638bfa54c641 0x429c19fd06766106833a0678c1a400639028018fc670064c1aa19b9de989019f436863c0620b106fec1b1a7e20095433041a210688dc8dca58f06065fde060947d8ce02b41b3f2613a90fec768059c89067a03630067814066b76e94b05000192c6a4776364620067c1c3e11e80734f1d3a4ac1381c00062f82ad47bc067f819fc067e019802a150816c1e418f5669064a5a85dcd7f419ed2a87199dda5d8c369d4e013b13b23a2543910b0550e486c19543109041abb543c91b0456aa07e06970c068b819b67260a6310805894cf8ee29b71528106907b2d9a3ee48424101981d81da9be98b5c801beb064819e0ce17d019e440192262c00eb984047988c47dcfeb7a0773fa5e81b76e95b0432dd8e01066b57f4ec06dc18add3a4ac101e4419ab5fb3ae2e106074cb92a040062ac906f881e019c18e36375e90629c1a1cf418f766f7615eb066ec197706df988d89c01d90d8100a764404029d908106780bf0db988d136f08ca8e888cc19e863806ba000629c18c18bf63373d67908199ccc006cc418a607306589fa018818be6325e40628818c18f266a73c32a5e6066d832dd0e0100ba74705f88187e067b16302a150a0106ee89b801d50d8162c734069a81b7506cccb959d111e90dc7538051176702a14860134b61b81ba81a819018419c18819802990d8154298c8601065f0371d8e01))))) (cond (Nat.blt j 29) (cond (Nat.blt j 24) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x5c7a306b858f418fb0bc7b163767773f0c9060b4c199ecee8dccef81a733f83b33b92e0541b90b040063f42e419356a9065a5b85ecd8f1989a7a1063dc606eb82b02b41bf00b573d6ef63b063e42e8e858f41a2d07907a066e4183b069941be37b563e7ad00a865605b89eb819e806b90290183e0e00e60b0da6e95b04f842f42c41f41f819f907f3706770a0161068ccf899d82a42842882d4ff42d00063e82d819326a606599af9ec18e58fd777e069881abc63806f81ec818f663b0bd0b77ac6326721018281d9d8db99e892950ae42c1067acad8dd82c0de0ddc0063e02d019306a406591af1eb98dd8f5577c2819b40698116a2636063d02d5ea81bbe7b0639630067901beb67038da8b0065432041b3d060959ccec8dac1a6b067a40194c8012b63ef3b50a273673ac86e95b0432d50e010dc86380550ae46c100b5425042f4abbad4842410018e906dd99fc2f40063b82a8192667a064e9ac9e918b58cddc98b018ea0ab7a006f859981c230708437ec66a06706898dc19a59f8fa027e40018ed0a9064959e419396b17a362d067f419b93603b30763b42780018ec0a8064919e019386b07a262b631770066a0182e07400ecb80058a418e70a836f62b067ec19c1a0182906ec5e8c02a1d58100ca75304032a14c177a06eec1a26068a3b23e56c1727ca8e95b05cb8f803fb29a01660 0x16e000ba63704fe5cd066b0063c28cae46c119db2d0e8100a632604371d8a0143a06ae00064f43e419756b56419f96e97f906a850b419a97216ba19ab01bc3061a41a630609c1a3b06bfd9ec19390fa7ef06c94fac80e0070f29b2d0e81001be4064ec3dc19736e72803b654c17b4064d03a81b019f606a881afc6b27f6581a7e42a06699bf9fc19e59fdc819e019360f77ec67206898fd4369d8e013ad44f6b6854b92b04917c21a9cc3f23ec062f8a0608b617a52c13ee7290fd0bb0ed11086e42c15ddb2d0a8123600f950d858a8f614a810019320ee065a9aa9af9fb8e069d9088197e6f67e8672070a8d899c0192e0ef7e466a36d301950820119ab9eec1af30668c18e152e42c1068dbfa508241060ee9ee50e81062d0fa4f88c995028100192c0e806591a90667b6b8065e1bc1f899b01c2420cf0d9d9ad9c5bc99a819280e97be0dca6380437298a0100a763204029d8881068981834062b01ab86786760019270e3064fdacdf8c3069ac19736eb7bd66706ffccdc1bf8067ec2cc29d50e0161eb0006494384193d6b166306484389edc19716e97bb66466a0627a95c7082c418237fb6a16400649060e0064f1ac019706e87ba6636690617a85998819200e17b63a706fa99f09d818aefe95409045b0890029d8901728541a04859502813b20018ff0bb064ddaac196b6e37b563e664) (cond (Nat.blt j 22) 0x176307906b851b450608c18270786f3073075069ec18a9090b9bac1afb06ccc1b2b06cb41b2f45bf845980ec76f540065f04e019b47286ba065e04e4182e067a1d8018326bb6e17626f4060e01e01ae046c101826073075064801c6d060881dc1a706eb6f26bc071d10801a3206d910a9bb0b3b1b94210904bd0c75cb94a041a7a0fa19db13483a40065e41d44d419b172506795cf4182f6b86be73f6b7065d44d8182b3fc068bc1b61071a9bc41b3b068d419730ab7c18a5069fc1863544b44f8b06e8509cbc81a79104fc2f8369c8601169f2d0a810600626e6001976132066b9c8819e273a060b0fe81c67068b01b3e6b4065c84cc182821090bbc1a760cb753805ad1ae9ced16eb0a76c18a1069ec183f071e81b37060c41c41ab96b5071b5bb50b0ed29f2e16813a106f0a75218041a6731b89ef94210904e9dd72d0a810cb8428043c080bf00196f065a44ac19a76fb066edccc18256ae6b47352c48c4d1b940329d9c10a050187a069d01838069b01ab674182a06a06ac9ab81c666a63f2068e81c3f3ff6bc06bb01b2406bc018fc06bf032dd4a016eea7cb43a04369cca01131da7e95b07ae3e52c106406f96dd7a52c10a70b7c75e94b04371d4a010019650772c1871069ac182f121065f5af5bc4182106106aa42d950e01066801b2e0cb6308041a6106aad0cc19af7277f92fe (cond (Nat.blt j 23) 0x41a3f6a65f45672e0f650a8126735489fb018360d8752804b527641a0617259281964ba1b04073677b27b76b067c5dcc1aa35f8069ac1c73071d41bff064bc1b734e700a6213048fdbb9581fe08a9ee18bc18fa6305ed06c819c019490076530058fdaedaddae1f8de9c3721d6010dc853805fc6172e528106c8036150e01227060ad4f03fb60e0100dc832040636136071c1ee00281bf5070c41c2d06fb4fe03fae12010feb8580468419e334186900b9842041c7adcfeb8a058e5cf489588db981c65069d419e5064841bab06d941af3068d57a9d9c00c840016e06760dc8658048c16f81aab071aded5ec55883721ce016a8a97531904183512d63f500066e98a02071f5b95ce01a6e066c9ee019e05e5070a01c2406f905e819bc19d898ed8d08b488018fc0019b9066acf06facf98032e5d816260db8826f867006aa01aa606a903f1bcdcd9c883ec183c6e85fe060d9bfc1c70066984b818626eb7782b60f96ba3280019b7358941be93e4b87e95b05ba01ab86f2060d83d803ae50c162f071cc026151c106cf01b3406ce9c9c02a551411f975cc41c785f9060c4183d47f0dba87805bf81b282ff0c183676a843a04facee80181bfa06ff85c036e9da010dca76806e9fa52c1dcfebaa040065f44e419b57296f56bb071b81a69067a41839060cc19797616bc4216bd13a6e2071d4182f 0x48f000b147876a853a05fc82b40077072941c6f7b77a27607e706abcb9d33818b9062cc1bf1063959f866ec6f106c9c1f8321cc2017f4675060a001d4c001eb9fa6b05b9fe994c24101ec81a387ba2418ae07199184e06da01aa6662061b803721c011b5073c41aef737a985219041ab8062c8281dedf801c018ee7347600075322041bb75656ab064ac1f419f17ed061d7fae842410dc8528043614ca01066b2172d0e810019fe070f8606d81dd5ee9ea81a3200ea9460403ae90c106d981a01c606ae095e1cb0606791c896d48073c80067070ec307775a8de9c1abf6347727b752330183500b98440407707a566b0cba958059a419f6060c8007185c9c9c19a01831067d49c832e90e01066980071f9e846984a62b04eac1809a1667c06e2be64182c729069e01981cb0070d04c9a99dadec0ac01a6e062f89070e01c3e5397ee7f6060b832e98a01064de52e98a8166306ce0e985a62b05c856cc9a94bc906eac2b16fd0480071e41c7b00ec94305b77b263459dc1a4ae5487c943a041826723069c81801caa06be837210e01070b44ad9fdd91ea4aa419ff7a106ac58981a67062dc03b650c1070c01c364f426d0609818227e67ee63d06cc88ea13258a813a2942ba1b0466fa5ac263065d9d72d0e8106e8c2916dca2169949c361cca0185d942a05fbc3fb61601018ddefc19f7779))) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x17fb241aa10608c1b336a8072bc1dc1bb17e6060ac1ae9072cddfdcd57c57ac1b6b577062a5b819f8bc01869103882d418f70629c18a506ed4af57ca17258a810b85ac0b7061d80361d5010ab0b50ac0ad0ae001a7a6e82dfe1cc81b687a406cc1a941d01cb077c5e818bb4187800a953307fa94ca417e1060995c818a46bb679069f1ff8377f06bb81cfe074801a6e060d018a8061a02e880c8530805ca1d8dd9dbadd91ba41881923063001cbe236001a75073c81a797fb00ca9830403b2a501069e403fb29417fa232001a757f7069dc1a65061a41c7d2e45677f9001a620e6242e41cac7a006cb81ae806ab81aac6b6063b81d28068f93cc18fa7a306ef818bc11dc9ec01b601b47ab1e6063d003721d81060bded8db4eff73fa62811af3eb1b1001cff069b5aec18f57770728c025d94c100965370418e9063c41ba906fb41a2706efc19696e56681e16283b806ec4182d6273fe632941b07ae504241001a680be6b6071e82bc2990778074b41d2b06c981aa806a9818f06ae063981d20068d93adba5de8182c063c9dec1bb806da86f83f4371d820100dc762043cc18e87a206cd81964068a9e981be606fd81bea06fb819660bf4600d754380460b576a852a06a32e5281ba8f94b04372a1a017e11018a9146261002d82c82cee9fe52c17f77bf22a0fed7680418a6d7eb85a07fae44241 0x41839075841cf10b57ddb819df8897200659d9bc7070e5eede9c1cff077a0cce5690828100fea65041bf5069cd99018220619c1cf595a642a057e17fff9908241071841aa75f90b407387aebd92c1001aa70739c1982bc1be9060cc185ef036fa06585ce41bf1641a6f660073adda1ff81863074ec2b1eb5ce82c5e841cbfb97ea4b04006acc1b17070d5cb41ce90640ad766060c41ab7060e5e7217ba06ca5eedff018615ea062fdbd85061bc18a3b9ea64a0403219501070f5ba9de9aa41c2f070b6e1ba92c11c3c800607f8060f579818bb6f2061e4187b073942a5376273f068070c5ca4182d06acc183569b7b606c941d370f3074f418a328192906dac1b35064ec3d01f43721ca017b27bc7a5066a08c019f607d070b01c2afea3219041fc193f85c943a0597250e8107e063bd9abae7e92c17777797a00dc652806d97a8ec1dcfeb6a040069e1706091eb41afc0ea074d0187a7ef060d16f418b26e9061c8a076cc1be2069818c41d6ea984219041cbb07f738781c27441aa9060ac1b3b6b006bc41d2b073842f18e418af062b41bbd2e51075b52fb00854260492fc5e800dc852041935070bc2c02a198c187d0b60ae63200025d488112e7a175c943a041bfe064c80069c507e8060b56d818a706edc18a9061adff41bbb0c1a3962a06bac1d25a975219042bdda82c57958f81c2a00e) (cond (Nat.blt j 27) 0x10639c1d3d125179070fc196b0dc54380520cb972806a5c84241063a83ae5d60106cac18ad7a8070941d63a952109041b72076b9da4e9418f218182206fa03070b9fd02065d819207aa133676341884e0006ca418ab12b06eec1dad2a764196913c13f06dddce9ef00075fce8db919f036190e01064a763ae5a812a400196106448213810192b001d7b06c9018a637f063065e81ba6065c0594a8819fa065901d220d85218041824374720137001b22062902a41da4135087521805ff3e9084241066b0f75c942a04d26d063d5dbc4a0ec003721401001aeb06bf4187f06495de81bf70ff06d941b7706ebc1caf075fc1da173c701db50768c0261d4410c97538044b818ff072a41ba306ce4ebd4e4eb5806fac19a97ef063b418e387c963a0421cc8601973ba2b04f6a085d973a0448018ed1dacd9ae592e82c17ee217640a06a50842410d87218061f250a81001dec06fd5c8e1f2592810d87438040361d1010d8430804361086013710f0962ba0b04006cc81b7c075b9b9d98c3f9bf18f9a983e18ac21508601a6431090553258a81668a962109054dd88681001b2c00a643305add9ad8f18dcdcd9fc18ab001ab0073d01bc183c0609c2e1f941d6406ca8186c06a06277131c8c196a672281c3c00fea4505ef419b7070d5ea43fea6419059ad9c57c17a99cc1ce606bf8df018e4001aad06c (cond (Nat.blt j 28) 0x42aded81d7e0f31bd4a1574065f019a400dc760044a87feb84290418b9141950c6011210628a10e486c1d7eba5a055a418a2001b627b0075d01c78071c818be467001b617af063bc18aa067a418730718c1db8077e419eb1b0066fc19250fb2e406c8d188aa2a12e4ac1254c75fae1281069c4006cf81db90a17ac075c0ef50076d418ec0629c1df60788c1be606df81b7c067b019e6066f019b0067a09f818fa061c019221ad07180ad03e0a06780b841a3c06c801aec075881cfe2d2a490798c1c74071b98c4372152010668e14f24ac1122066c81af2ba8f95b043ec18e5062edd32a4a8184ca92a043f035d08601d7ec84a040076c46b018e4061fc1bae066d01b76276066f818fa1eb06ab01e4371d860106b8eea484241077dc1bbc2aa068c81d3847f070994c0a9847b53b3066981b72065d0b0f0065f03dc18b8272070b9532e4a81061d06d14e81e2c0818eb0f11a61a30018e0061ec1df7076a41dea066f068419b40f253a062c83c40074754a92b046a418711a800196f074e41c81d61075ac53bd3ef060fc193b062b44a5dc818eb06ccc5f41c632818b51972418f10c4064dc5985d03f41bb5068a4ac41c25074c41973060d05a5cc2172e9281166001b79076cc18347723e10609419b9060a4182e44182c001da706ee01cbe06f00eba9504183b062a41db1074d4ee4fac1937 0x5aa50fc03219101065d8197a1e1066d019b27a3074f1da86f02f84a019a41b7001ba91ff06eadfb03b1aac19ff0649c18f306f9c1a27063a819611fc00dca74048f41d0ce45941b3676a854a056996b41cbd76a521a041d2972e4a8107c00dca5404007ac01981ba506091f983981e374912a22450648418ed070ac1be106efd006391f4ee4a1579077c41ded574363060073b56a4032e49810705c1e44d773fad68147bb54e92b04006dfc1881ba106081f89fb41e2706fac1ba312b071f5ed0187b064941836071850cc4a81bf1062a8197d08196f1e1061a01ca70728c186d16a00196a1a41b51a6066a0197afeb962905dd81deb1af0fec858040781b7d7be2897680be6e07ad0085432042d95ad5c07063e01d950e010788449662950e810065423041829fea5429050a8186306698196276f17c73617e643a21b05dfde84006291ee81e2c1e3067f80076941ca90729c1ca54f316d53f7b9067f47880079fd506dd1ed41da4078a01de90648018bb078a81e3706fe81bea06eb819f00679819fc4bd062cc784b067d002a19081071eddb81c350c6421804031951011c1db906fe418ff063bc03721d01fba84290449d4f81b2f46e6c20728c1c7d4ed4c0062f018e14f2cac100dc85404006da418f7062c81e2c06f8418aa070bc1e21067cc372a1e01079d41bf04b3067981b6a7e97ab)))) (cond (Nat.blt j 34) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x46d01ce00ec7538052d49986a46c46c0197d0bc00dca85046a88fc8f00071c4182b066ec8c088c1ae57ec077b418f0004582b41bec060b44b41c3822307d00dc872048b81ce526106b9ccfc1a670659c1bed17506b8c196f43e072f4dac3af617a92c1002a81be9061a04a935ee07b801df96ba07bb1ff41e230085436041b623363ad068f11065907801b81e6e06fa85c90b03841c3c065b03dc1d9486011351700cb9428049066c019ae066d07181a3e2291370dc8718041abd06ca41b67072dc1de50e87ef069d5ff9dbc4e997250a81062bc18b2063b837194e01b65ea2b044e800a2122077c4b6b206ceccbc1a35284066dc18ab7f5066ac32590a01077e86e02e4193c07990e943880321d501062f019e7062f9fe0006eb81df80ff1b60b7064e85a01c28201fffa990241ea6fe4b042b83abf908424106294325c8601b97e42b0400f9079ec1a34063068e1ea55f41db2001e01de735306daca243c403215101181932079e41e77068c81841a3600c87510431d8420107e0ca86180419eb618420a0598000c3ac1c81bb17f20f2077841e63062d81e3706ecc4edfcd90618419350738d18c187c13a2ae6f4065edea1dbc1cb36c5e9eeed53a8ac17b8383b0294007014b0c84218041ea50ef00854230418ec0618818f506ff41e33071841bf706edc1baf1370629c1939064c41c6d 0x1066b8197922a0b807ad81de6066f85e41927421760b0799084241f642109041ab90c974280418b0062c418f876e773078d81bfcfeba609045d9086982c10cba428040070a05ac18760eb070a818a9074060f82141eeb064cc4b019a606d068981eae070b11b819f40688019ae13906b063d06cc1941927064a44b4186317f068c89a88fc027d0610730ea070a4186a16a0798c489899bd088403a6154106a902cc20712bb066f81fc027b06dec55ff3f01e2066f49e00070909e9e0087547041d25064fc1a7d061c43981c25062905981bd8a8a981efc078d5bd81f28694a8b28192406da419a1065b41d61072ac1c61070fc1aab061a41aa10b057b3dfd81b79009421307ae5086412a20658d89c187b5fb62e078941a3d56c0bb073cc206794ddcdcc79c9e93a46f479479019b11889c006dd819622a15632aaeb42109049c29dad0ac176a842a058dd898027207bd41e66079893ebb23e52c10ea066b46e49b89ac006fe89c04f41a7445484021d49c1077cc2f01bfb060f0194182f859642a0520619818795ff27b07bc41e2a6eb07bf418f0060ce617a92c106390d065d419610649c1d35071fc1c33069fc1a750a456f00eba91040194840100ba8470403aa51c17e61eaba421090403ae90415fe23d06d9ee7a90a81533068b0186a5ea271066d02a81df40dc721804d954eb1fa90a81) (cond (Nat.blt j 32) 0x16bc4b7321540b042a14ca010032d0bc0081f00181de100507ea00141fa900507ea8039c073d403d9067b003980678c035772d00c59cb402d50679c048806cdc049c00ba94304041c00ba923040381c7e00d07d9c03c4ec03818f300d06cd00301b3900b073980281d31009075980201de5007079800181f6800507da401019b3004068e001019eb003067f80101c7b004072900108a0028e800241a270080719801c1cbd006073c80141d25004076c000c1e2900260007a941b0185d067c49b4197a07be41d2906d841da7065a8906bfc18f7063e0193f2018b67b71af7b8103223eb9742905ee8f01b26b07a8df067bc1a86062d1ed46b655298ac107691ed5ed8183d065dc196706bf018f4066e419fe1fc074986cc1ea6079e81ab052f52a1670cba64804c078853e1edd886e82c14f854cb62a041a3701a0655819ea06ce821d08601066d019f907bc5cf41d2f101c6d069dc1e75070ed4a14a939e5d298ac106eb8700afcaf002be4c02bd0668802bc66200aec19a1001c367ef00ae4197d00ae16a002b70ca76180402b50ca721804007ae8f8402b200dca720402b000ca76204007accbc402ad405729073ec329d9201072f81c7406b901ab406ae85060ccf9c3729920100654300419f4067b038802a9305d84077b41ab13ac00ca7660432990a01001c2217307989c8c1f35241e6c (cond (Nat.blt j 33) 0x107f0ae62a5540dba628048071a41a77442832079841aa75f309bdc72f15400a307c0af0a0c41e3c73606fe81c266fe11eb5a9c1c76071f01935063958aa54681073cffa544241001e42b0282e7330708c1f2f76963a952a057c98cd8807072d9bd8007407b0a40af0790780a70b10aa0dba638043ac029d8dc124282a078e41a7f5eb070dcb069bcc07185f06cd5bbdda8ba5bdc507cadd958ea14a8152fb85e92b050c5482c15fa6f0072c0007507e0720780aa0736eb078d41a7b7a24ff73a852a041c68066d836e90e0107ab6eba55281001b81e81f01d029830699d707ccce071c4c6e7092e8389be582b877e4fb001c41a41e41b5b06e741f3200ba86704c071bca06cacfe01a650dba648041c365f6063d41dbc1dc84da43f02077a0da01ea00c1a386ff001841e01ed0ed1b50e90e0007607207b07a07d9109da941a37076f039d50e010648c03b1d5c106cb87801ca25ee175c54e92b045cc7a80077077a8400e9425041bef6a05eb6e00728400750706fd46efe94219041a3000194185806d4c1c819c1bc1cd7b032dd8a0111bf9bad3f8e8831d8820142d0065202050b97e00741a41a81bc1a364af185063d41c7413ae150641772065410805dc00681b01eff4a663b6b352201906b07bf803aea141092901be56b13b54636ae72707b8c362107c9405c1901c01b1af9cd8e9c1fbb 0x43ec3b81c6d0799c1c2b06fcdda950e817a806cb81aad4e006abddd50acfbcfc4fc0fe035d486013310039c3d03b43cc18051357ed07dc1fb29ae50e81a76d95b043698ca012918400e70e90f00ef0b4382f03a03b42c4707d884a8607e801e50e168c1cbea6b942a069ee50a8143919e80f064e43698860118d76306ac480a273d328541a041f6267f6a1003a02bc38820a1a81e75441f6b76f070b4f576070fd0070bde941aaf072d400bb0e70bc0a50ae0e10e30b6203a5f9556bf073f81eea072b95d41ab512006f98036e9c8177b0feda7804507de01c2a070b01eee0da6438076bae1a81eb8f54b0400b50bc0e10a80e40bb7bf6b9072a019673c1b5da55dc28330757e87e46f4073993fd4840402002e82983882882fce14407dc81ad0a95d42831072c01cb206d86b942a053f02a1886016f042b7e4067c002c28c2d82f0cba6e95b04283d079a1d881c20070c840a64318055a01c214fa06a842071b41ca7777063c01f3d073fc1823381cbb002802cc2b42e41e660959c1c2006a80283b760070c1ac5881985edd8b9507391c9000a60ad0b207f0ae0b80ac075079941bf90a0e9cfc2832078f41cef06a801c2b0a863180454ab0a842180436ae63e7ea62607431080400720ae0728c1c6906a8800a70b30767b106799aac1c7e002b82b41b9fa5fb5fd000a30a007b0a20ab0b6))) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x41ea67f56b8071c81cbe07af818a1268371101c3277216616e3ff27706d981c6c07591acc9c03290c60126e843b91b05df400fc0710ed1370fe1350cba76805f901b6a6af52d276074f81d6053326b5313fa273072f09b0007d283fc4a81bc4a04ccb07afc1b25072f428ae0624a106eec1e793058c1c2d06da53fdfc036b406bd81eb306b071ce992e4ac1061ec1aa4001ec3cc4a481220fd13347f381bb976d2c1b3f311bd4ec1a436990a0100da644053f83690860111e8d4b41ceea4cb52a0437290e010038c4b43e8183a4f40725ae6760049c1ff3061165001cc1944803f84844a43fc4ac3ac49c4914601bb14772c1e6fa63b92b044e01c2206cf93d1df047640da8638041ae906cd76a3a56c146453b43743f06af51bd0e41958064142b81c38001843e84803b83f04943f43ec49c1e6b13506ffc1b3b4f17790da6318051e40218c941771074a41f75673542a41c350d489d9da8d4e1be90d01b3106ae91850da9b2d0a8101d0f90ff0ea0f80799c4c41bfb06cdd3b69b2d4a8147843e73f06cb9dc1bdc00690ed0f10e11210f70eb0f60fc0fd0ff0f50b80f40b60e90e83831950e0106ec096bf079984bc02e9954172b7b5006321205da81c7239db298ae42c13370085325058e1dbddb82948a8ccc21283e206e919c01aad32c06abccd01ab17773f3171003d03c150f90ef0b2 0x5f9c1eff07607094a8ceb0407ae41ce706ca41ee107da41f7106cf02071b5ba50e8e951cceb4016116416816f17313e16d16912b1670ae5c47e60c1eb806ca01f7006cec1ce607b801ca47e5739075a01f680a106d901efe07507090a88eac186b07ce0182206ea11c91d4eb0fc835d4ca010059c2b06814f01c6a06e9800b913e17016613906613116f50186807e4bd5e5381eb517f071a4d081a7d0e80c1a9dd05781eef0a7002e04f84c0195334b07d4bc076801f3a0a6068069072b968c1f74004f05b42dc4dc2a44ac1904bc4d85b85905a9230a07acc5f41c6706e8d4e4b07c4bb0660da63080418655e206fd018730e54e3067060a419836a19201638210a041eeaa82b91b0435d90e0173da82a075dba56c10fed73804013313b12e16212d16513a07aa85d01c3e0dba73804183c5b97b35ef0bc061941a710190ac13113d16316413a12413916012b1c183b5b80714b006fa828bb06be01c1d9d30a38c1d3806ea63b91b041ca107abc1f67071cd2d91b8546a007632405e9819e100431030698ae46c14a947d06db1dedcd5ca1eb80160126135128720072cc183c1af06ddd1a000a612a4c4a04c43d04dc4e44cc3cc4984d04944f04f41ad2a81be400ba653041dbf0666fc4c28b607b9c1ce506cb59e490a2d028b27f37700cb642804b072b93e4dd803190d0100ba647041c78) (cond (Nat.blt j 37) 0x10a4f82873062e03e81a606350719de8c32d4ca01085cc862707cb001bc0b46c6fc6986f9da85b93b042dd7d836a0ca01531b90b06a0ee46c17ff00863110401701ac1a51ae1b8242b86b41846e5de470d7632805dd81ffa06dfc29335eb76da85a059876a3a52c116362a841a06106e42c10069c5fc6cc6b06806c8377107794293006da1dc9dcc292e074941eff0a0ac1ce3062a92e989c1d40085e4183e0069069921ac1aa0eb17d1b117e1a10608c180afc1d233e807bf41ce10c1be509dbddc01de31428293e9062a1f07dd50bd2c80446ac69468c6a45d45e83a86806906c0206f901ec18227c1d2207bf01ce00a3ecaf8f9c1ef406e801f3a06084183507bd9dd55d81b640608c2d8b88f802e01eea4a606d953840406a86906ac6b468c5ec5e459911a206085e07484406dfc18250a3e84d0af4f981ef307ce418200729c6ec1c3706d8002e9d54172206d84ef81b633e609db1dcc1b624a3060a52b129401641a03c1fef07fac1b744ab005f05e05e46ec6fc1ef207dc1dac18a30a09002c69968402c30dc6438040305ac1d3a00d16700a86320403459402a1888100d16300a8612040345a41bf900c0ba06fd002c2e43fae9a010090b70eba6480401c2d43ae98e010050b30eba6280400c2c43ae98601005885944fc5a45c05b84b05a05a85c44a84f42898061b01f391a8141b65 (cond (Nat.blt j 38) 0x47ec3d1d1e61fd1ff0795c1ca534186d0f82897a46c306f8d5c81d736818b5334060f2d508424156c6c18690618801fb1fd0741b40a31e42150728c29760769450ac062cc18b80d7e9932d4a8106db018770658cd074d800f01f90740751e20768d30728430aa062d81863243d1de4183d438521a04183e556a01d34003b86bc7d01a41ec7b86b46b87bc7807dc7e01da10a5c8377e4470f27773c1c7f5b676da83a041d3c062cd0bc1f7c064fc389dc41cf05bb060c08908b01d7c335070901d2a07888cb8380cb4384183d001cc7cc6f87c06d86b47d421418653c1c7d0788c183377e062b4bf96d01d6b337062c81d7f003ac6f551ae3840ef071f2d4c842417a006082a32d4e816001e94521f306342d0818a90a1bc6958994a801e8406a47c87981887c01ac6d41e07ac39c80da853805c42b1ff16463a842a0402e14941670061a9cd01ba44fe6222bd060dc590183363a921a058ea0868173bda8e92b0400e01e91eb6c6fca1e40650c1f371003a551010e356e5fd4f952106dfc5f05c01836001881bc1c478818c81340a1d45b94b4183517b007906bc7986807841881f34009843105ea81d390da843804a0da831804be9fc0183116b4fd638421a04182f060a000878536ff006b85e86a521be1bb0b70a1d9e8420a0e9fb428347a5629772185d42ec01ad1ae1e0446f46e9e84f0a0 0x10030920a19800c1da500306206fd000c7d57f00081fa2008c82d83a45dc8e04c9b22423c2df1f728c0ec07b9c18f80f4060d75fae9a810f600dc732045134101b670f373ca52a043c01ce2060ccd9c1d6a32d5281007bc81ff0a0d0283c073075c805c2f590bf1c29c8dc9951a06a81ab6069998aa14681079d2146e42c1002072e800c2ec2e42b02b45f80088c01dba001bc89049914c8c02842e48948c428bd06fd45a81bf8088fc306c12a46266406ac1aec1f46f81f801f722c06e226076911a8187e008b47d81b88b910b71f00ab0b10a50a2ec5a01cb55a2364060b1690c063943b94cae46c106ab58aa5068111fd45feb54190763ad4e81008987c48a41e81a07f83fc88c18786b4686dc1d41926007f489cb0a50fe2291f02280a2d45881caf57c33e060995f860e806aa01a38a84b91b041950c2015eb7ef120570004310105fbc360c420106906b00607407e0bf061840108881ca94ae46c10020712206750021ed063dc0))))))

theorem ok : empty (outer blk 39 700 40 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 39 700 40 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1131 : CC8.value h 1131 = h 4 6 11 := CC8.value_turn h 4 6 11
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1435 : CC8.value h 1435 = h 5 9 11 := CC8.value_turn h 5 9 11
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1435]
      cases h 5 9 11 <;> decide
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
