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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,false)],[(3294,false)],[(2509,false),(1131,false)],[(2509,false)],[(1435,false)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x101edcb21090400a9dc921090400a29862109040132b952109040137f432109040135e432109040133b432109040131a43210904012f643210904012d54321090404803fb70c101000fedc10401403fb2d4100400fdcb5040000009f04600edcb10401c03b7294100000033c100edba504006700000df0403b72541001900372a581001880372a501001e402e61d41001dc02a61d41001d402a61cc1001cc02a61c4101300b98650404402a6194101100b976504007e00c876504007c00c876304007a00c876104007800b876504007600a876304007400a87610400727c0261d941001c1d009876304000000ff0403725541002b003ee5541002a803ee54c1002a003ae55410029803ae54c100290036e554100288032e54410028002ea55c1001f802ea5481001f002e61581001e802e61501001e002e5d50100000007c1009875704007300b965404007100b965104038021d954100c008765304006b00b954704006900b954504006700b954304010021d8dc100000003c1008763304006000b95350407802e5494101c00b952304006100a43250407c0250c94101d00943230406c0250c84101900743250405c0190c94101500643230404c0190c84101100543250403c0150c8c100d00543210401002e5454100000043c100b951304018010c8541004004321304000000af04010c80c1 0x45d7b6e546410089c7d261d94641005b05d3b72d0641005cbb7290641005b7b6e90641006cc5bbb7250641006b2a6190641007ec7a261d906410059fb6550641008e3ee550641008dbae5506410078261d50641008cbae54c641004db72e88641006844f3b7248641007ac6e261d88641004e3b7148641004cfb6d48641004cfb654864100893ee5486410088bae54864100882e5508641006aa61cc8641005aa618c8641007eae54c8641007fff90c8641007f7ed0c8641007efad0c8641007e7e90c8641007dfa90c8641007d6e90c8641007cee50c8641007c6610c8641007bfd90c8641007b7990c8641007ae990c8641007a7d50c86410079f950c864100796d50c86410078d950c8641003803a3b72e8241005dc592a61d8241002f0393b72d42410049ff725424100494383b7254241006c3fae54241006b82e7b6e54241005ac4e261d94241002e3b7290241003ec2dbb7250241002c7b6d5024100693ee5502410068bae550241002982bbb72c8241003c7f7248241003bc2abb724824100297b6d88241005e3ee548241005dbae548241005d2e5508241005e7ad0c8241005dee50c8241005d6990c8241005cfd50c8241005c5950c8241001bbf72c4241001b01d3b72c4241002dff7244241002d41c3b724424100583ee544241004fbae544241004f2e550424100197b6c84241) (cond (Nat.blt j 3) 0x1edc9549040376feb954904037427fedb95490402a0edc85490402fca9875490402bca98654904032b2f898765490403292f6a9876390402bb276edc9539040366feb95390403232f09876539040268270edcba290402b326efedc92904026cedca629040267edba6290402ad268edc96290402f72e4a98762904023cfdcb52904023a262edcb5290402a5fdc95290402a323eedc952904032efeb952904032c237edb95290402b6a9875290402e72b49876529040234edca429040277232edc9429040230edc74290402aca98742904026ca9864290402bb2a89876429040227ed954290402f8fb954290402f6eb954290402a09875429040265220edc932904027ca9873290402ad27a98763290402eceb953290402f1feb43290402effea43290402ed1f3ed943290402ebfb943290402e9eb943290402e7ba943290402e5ba843290402e3a9843290402e1a9743290402bf26498743290402bdfe643290402bbeb643290402b9ea643290402b7ba643290402b5b9643290402b3a9643290402b11f898643290402affe543290402adfb543290402abeb543290402a92a2b9543290402a7f6543290402a5e6543290402a3a6543290402a1965432904017e1a6edcba190401a4edca61904017fedba6190402311fea98761904017617eedcb5190401e117cedc951904026cfeb951904026a (cond (Nat.blt j 4) 0x10128a552e82c10129d0cad42c1011fa552c82c1010a261e842c10109a1ce542c100f9a18a542c100f9218e482c100f8a18e442c100f8218a442c100ff21e55028100fea1e54828100fe21e54428100fda1e50428100fd21e484281011b50c9d82c1011ad0c9842c1011a50c9502c10119d0c9442c100db3fb72a64100d88dabb72e9a4100d97b6e9da4100306300cb9760403a63a9364edc97690403a433fedb97690403f1360edc87690403efeba87690403ed3ba33bed987690400d700cb9860403e93b637ddc987690403e73b4fb987690403e53b2eb987690403e33b0db987690403e13aefa987690403bf3acea987690403bd3aaba9876904032232afedcb59040320328edcba5904036b326fedc9590403f62fc324edcb959040322edca9590402fdedba9590402f62feedcb6590402fcedca65904033f2faedc96590402f5edb96590402f6edc86590402f4edc7659040334fb97659040332eb97659040330ba9765904037ded8765904037bfc87659040379eb87659040377da87659040375ca87659040373ba8765904037133ef98765904036f33ce98765904036d33ab9876590402b22bafedcb490402b02b8edcba490402fb2b6fedc9490402b4edca6490402afedba6490402f52b0edc964904033f32ca9876490402a4fdcb5490402a22aaedcb5490402a5edba5490402eb2a6 0x10078e1f2e4e81006861725ce81016d256e98e81016ca56e90e81016c256d90e81014ea61e98ec1014e261e90ec1015a54da1da54ec10159d4d21da50ec1014ca1e590e81014c21e550e81013c21a550e81014fdda150e81013c52b3727acac1013bd2ab727a8ac1013b52a372794ac1015e2e5790ac10129373a98a81014ce1db14ac1015e50f298a81015c2552e8ac1015ba54ee8ac1015ce50ee8ac1015c650ed4ac1015bd50ed4ac10159a56e98a810159256e90a81013ba61e98ac10159e50e98ac10159610e98ac10158dd0e98ac10158550e98ac10139261e90ac10138a61e8cac1014ed0ea58a81013c52fa1da54ac1012f21d254ac1011f219254ac1012e21ce54ac1011e218e54ac1014be10e54ac1014b5d0e54ac1014ad90e54ac1013852ba1da50ac1012b21ce50ac1011b218e50ac1012a21e550a810129a1e58ca81012921e54ca81012d5da150a81012cdda18ca81013e550dd8ac1013dd50d94ac1013ba552e86c1013cd0cad46c1013aa54ad06c1013a256e90681013b50ca986c1011c261e906c1011ba61e886c1010ba192546c1010b218e546c1011a21ca546c1010a218a546c1012fd0ca546c10118a1ca506c10108a18a506c1010fa1ce486c100ffa18e486c1010ea1e550681010e21e548681010da1e508681012bd0c9d86c1012b50c9946c1012ad0c9906c1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1018eae5fa9ac101a9f61fa9ac101a96e1fa9ac101a8d9c261fa9ac1017c373ae9a81017bb73ae5a81019f61f6e5a81019ee1f2e9a8100b96a32e5a8100b8e9f2e5a8100b859d61f2e5a81019ce1f2a5a81019c58fa61ee9ac1019bd8f261e9dac1016d372ff96c1017ff727f96c101aab6e7f96c10199e1dbf96c1017e7727ed6c1017dd6cb727ad6c1016c371bad6c1017cd6bb727a96c1017c56b3727996c1019f169f6e7996c1016a373a99681019e2e7a99681018d61db6d6c1018ce1db656c10179727699681018be1db2d6c1018b61db256c1017e261ee96c1018a61daa56c1017d261e996c1018961da996c10188d7c21da616c1016d7727f92c101982e57f92c1018fae57ed2c1016bf727d52c1015a372bad2c1016ad59b727ad2c1018dae57ad2c10169d58b727a92c10158371ba92c1014fb717a92c1018bae57a92c1018b2e57a52c1014e372b992c1014d765f992c10189ae57992c1014a94cb72f952c1015d54c3727952c1014af6e7952c1014b3723952c1014ab71b952c10149f65b952c10149b73a9928100886a32e5281007fe1f2e5281007f61b2e5281015f261ee92c1017ba56ea5281017b256ea1281017aa56e9d281017a256e99281015ca61e992c1015c261e952c1016855ba1da552c101782e57d0ec1014c53b372790ec10139f6e790ec1016eae5790ec1 (cond (Nat.blt j 7) 0x1974b62b0421d08601225d6992c10c97528043f65d601752a61b0468c21484201e6421090403021d50a015eb65421090420c8420100eb81950c0dc04a1cb032e5c601009754304c000007f0400000fc1000005f04025950415200660875438042b44d7b6995241ea6540907a99506410a4719540a04bac3e1c420101b98e851acdccd26f4231b526552d6f359871ca9d3e73ad0717c384e2730fdc8780431d90e013ad3af0c86438043f71c2010fdc728049900321c08100c87220453202745ea10df83f6ea2013bba86b54b04824a2b42cc00ddcfe46ad1848fc1d9086013680cb98480498c32a10e012385205bc87a950a061aa552810fda8780432a18a01da8e54b04aaf9508424107621080406b136c67318032ea4011873b3210d4fb4ddc5fc90a923d28066c6af36a00eda94059a1998036ea4810fdca780400001bc1009765304eb43f6e620142e3e63701780cb9648042848d429d90e0101993b73eeac101a9d98bb73ee6c101a95983b73ea6c101a8f73fae68101a8773faa681019ff73eea681018e372bae6c1019ed8db73aea681018d372ba62c1018bf6eba62c1018c373aea281018bb73ae6281018b372badec1018ab73ae5e8100c96a32e5e8101ade1ffa9a8101ad61ff69a81017e988b72fa9ac101995883727a9ac1017ef6e7a9ac1017f3723a9ac1017eb71fa9ac1 0x107632080598c32a18e010f70f1eba951905d00e88e918ca546c10f60c86328043b61aa50e8166ea7952c101185e983f51ad7bcec432590e0127452e218d0c903d11d01acbb96e54b07ae590641299d1c2b00087324043e1cca0106c1aa0696c07a043b4a30feb988054a01948420162d2fd0ed46d0cb974804ca03d11891f82b9b0aa0a3210804c84feb9621905cf258a8183c962a068f258a81383f720e010fdca3805184fd448431d902010c874380432a1ce01eb96409051be1ea592810feba8807aea59641010a439c5a4bec60ab110e4076d428319c16d13c92a85d1123c07f7b10e44340e61682fa0a90aa4364380ab0fdc718043f71ce0133c2ee00c8712040321cc810764108042b8dacbb7f95042411f80cb94280432e50e01421950b04cf41cc842010120803fc06f00fdba404407207146100cba9504ff83b032ea1e011a500fe11e8ee9dd81b432e5ce010cb9728045c01b81bd5b82d09a01c03f06901c81cfa9950a41729541a05ce5506812ed739542a0421c8420108731080421cc8601319540a05ad832e4c60122700eb0ed003f6e5010a80fdb978043f6602010fd9828043f660e010fd9848043f66160142d12970280dfdd6f012b0fdba98076e99524137f43500dba65055911f05c032e9d60198ba74a0662990a811ef98a620a049e261698ac1983a62b058e0325d0e01)) (cond (Nat.blt j 9) 0x42dc2cc00608d2f84d54906b9498294195a555c045e832a0622f216a17a1347225a43ac3aa16b0770c2d82c4752026a0b44e00b50ca9638040060844cd49028c18d84d5b8194c86015e53277c18291774e50b413106372506190cb4e958b431cc860100c7634053a42ccceb96329061f258e811380b34e5421eb5210904713fa84b52b0432190a0100c86440432108601421650b0400630a687a963a0429804ae1254f60757fc620061e93882e55721950b0492e10a612354183616b1ed37f12e0c87218052e84bcdd04d44ddf0a20ae13f87a942a041a807ef2be1664b46f477a772321650b0432550e012fa0c96328055b41fee5b90ec100c0fc4ed06c07e0fb353ac182e3818326f95a552326f2655d6e4859502810654218048afa5084241eb4210904bbc488dd52bc29d886010c8621804ca86b42b044e05b97376076321805d94c85502c12b80c953280400f14e20610730f000dba95052fd59c1822000004f041819b0cf04b0d060958e13d88e16b0195042011ff2e5eb94109043dcee129084b8145981984c28f254a81a76c95b05e0a763280430019448ccf01d4c99506816733aa1ad0ec10039436ea1e010641faeba954904046c4b44d4e946603301204a054cf12c97e9fd4388a8001d90d8144eec4a83b51ec198b0cb9638046a81886a03acaf04911e1a89a804e83b45722420 (cond (Nat.blt j 10) 0x100c983004032610016792c3fae5e0112597ba65a045f833f71a21a31ac974a62b0469001b30065435054c88a3ae988641eba620904c531620b04210c4201013d54d57cd0e46b5abcb8c021d51010c9754805aac183eb97e65b05c984f03ee5ce98ac166d08743080421d0c601435210a0550d886c1ea62109040061c14ac68879ddd57e56f55cd4d41883c94fc3d02c829ccfc2881c58d4ddc2bd20fdca48047903f72a20122515ea5bf57be93254e810b50a763180479818818c290c420100ce4fd42a1d0e013ea281b6a3258e810a83218060e550a81169f2592810c964280429d0860106e002ffae590a411af1a7013ec6e48e4fb46e804fa1715620e10a10760715ac06062436607e32e061a03cc5c028848558018a31ea74a881cc5ed9b14a1a4018c6e050dba868042b03bc32ea12012a4eba9509058700061919a17914e1063408f88fa02bc5e45fc00618d99c18ad775eb921090460ca8648042b18fd0e41d90c6010763108050c5482c102ea18ca411770c86318045c08643921b0490018304eb5330b2060e45dc32e60e011a64f45b87341600098631043258c601642854a85c432a1d20116a5156255d615d9daecc5948281436521a041d0c420100ec43254860116f34e001826138109a549c6c5d2f55290a817d1370b40be52326d0bc0b74e34f10b8eba9529042c432a59201 0x1062e0c85902c10c9721806e9b90ec197a632a0405b76b147b0c984380661298ac100542160575e02b600eba6505684193f76b076eb6410904fda56990a810087436044532532761b046d40254c9015a642806d062c1522f22601684fc418ee5b92af5a74418ec0751f30b100c97340403250c0118894329d0e011b00a35a22261ad06907f3fe2230853218048bdd4e98ac122a1fcba7e64b04057a5a67f8065f8025d0cc100c7433055a00325d1010cc2c7ec9224085421804301d79f421760b05f12357800c874604057e062fd6a8a815e15b032ea16016277351af085410805f985a64b04efc032614010c98538058853a62b055c05f80321d1014f90c84208053004210104057456843866e5a027606480032a604107f5fd72ba9521090654a986c1527641a07ae98424172348019040c10076102054dd842813b00ca64380421d042010c97108043254c20152e00974110654e98ac173008532080414c8420185c943a053943f72160116853a010955b498c18ed5eb062806fa5d6e92c1975a62b07ae9906410875218045be54a906c1eba410904052e63406456623c061e4032a5c4162b1e50095424040255098100c954204032551010e2064e4192b0fdc54805e89b89b811b19b0bd8b9160ca75480540c8754806a5d4ca41ba7e65b054a0021d4d010875318044c43f721201173)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x58c459c490ffc1c59a4cfdb9dcbc63250fa13900a621304ed1313447e060d88dc1c93d8df14dd90a81054210807a9908641018e0589be07c03985903fcfe81b1c91f80b999911d0ce819e46e272a0e70fc3989829802e9894113400cba610524432ea4e01eba21090402a58c414af00964300650e886c17a70543108042150c60185cb64a04c5d882810ec0c873180589005ff065d1c94e8c32e9960112246c066e8895bc9aa8180da90993c04cde8ba908424168ba0186592e8ac1766859643a041fc06265fa0b41326f26323286f80659448848fae98ca4100632030528021cc8201243980190844146627f75ca64a042dc9f570fdc75805ca1100c9746043250c601437621a050c5882c1222397d0f0bb017bdbb401d884816262fc6a422c0ca64180402e99141eba6429059ba6eb4b042f0ad46a802908541973b42b065d6d0ac14e50c9731804817b317640a054dd886815e80853108042ba17298e81017857b5dd49ec192e5f92ef5e742b4296e7065e59ddab52e52dd2d52c655298ac15ba0700ac26a0c97538041e15537641a043254c6010a4186841842980298c941985a63b041b8326146010a585a641a056f4716e2805e45b85f02e6065c01c83c19b81923067c4c9d9068156900642150656990e8100a642005993ae990241066bd0f4321cca015b607d85ca62a048f885d90281 (cond (Nat.blt j 13) 0x16b56ed066fc78cd9419f800da98105ea9b903fb6a20137f3b91b3eda6219050b8884ac4180bd4bd0a064901a2a5cc864121d9d3dc18a94b1063bd4cc1a83e02ccab8be50a508e5ca906c17dcd14b09b8c9504281fea410904f93a9904241532641b05ca59068171cdc0154d08ec18c64662f23e62ef33f01b846dd094aa172eb068fc19ec33916a003210204b8ccc85f1f9a5ce90ac12f018025950c11712ec0ccec18383e223700c965404046a4601a0f254a8167f2aa01ae8ff87c5ac81a3277836e332762060b9ce13a1ee92881b7fa908641101b4b4402a5944146672c068ec321d4e012a267b2a42a60000000bc13b30f8753805e81ce81d4842010c754380418a600c765405cf254a813ba2ab00aa018fa994ca411832194e017211843edc8db96a04cb406ab66b3ef1e272176932306780edfae595241184ccbf1ed057284b87aa12f75e839642a05b6fd0ab0c96538045b3a994c24101a99998fa86f4698ac90a85a87fc5d16a806a56653b13e91bc3eb00ba76505be818282fc069f57caa60c86412e997ba64a04d062d16062a0c90019508c14eb008732604ac3ae5c864100c972204c8f1f6e9a811091ca0c9542804025d50413ff24be006e6060b8ed032e9ce010a8732a41b040637060ddbd5794af6e5fa92c1061f12ea5ee90e811fb0c97328042c8c9d50681075eb97549040 0x52e9198edff9950a41fea654904ec13b8006a91cfdbfd63b62353b53fb64d99da55cd10fdc86804efc1a7947e4e64e447876e5818244b0065f818207b8ba62109043f71d20100feb55069ad50a810c96218040325d081a96b52b0589d1e508c3f729a0122e77623387c964a054de592d4ac1076420807f9508241942b50b054969b250a81001a7472f2253a62558ddd5ddcfac1ab83a542573d069f5fddefc72a657b095321804fb0c988d0acbfad4ca415ff57f3e75f900b543504ebcff0b94ed4eed083faea5641001a6f78d32d14e84f99dc8453e0cead081fcbfae596415f332101fd8bc12c10069bc18f401dbde9de94ff52bcea007262424c84201060a4ddc6b9937d7e36fd3b93f31ed0b6451a7fae88641448ed6b10a260e90ac100c9530043f714e0147d061ec37a15a73f70b42f006983c542a0539800622780630122023753b93767bc3ec064e0184ec8a2772c18908806fd1d4c51062adfadd959b4b94dfc3dd90e0172c76fdc5a04bd818e70cdf0be0fc55b418a5064bd8e7ae7d52c12fb01be4dbcc811fd0cd5ec187f3ada62b51b0402dddddd4236e73f47f3ed37801ad8a77606885ed1db1bb8ea8f906f803fae941439523fea621904fa819263f83753762b543442e3fe061c8de658ae86c1964ba1b041d40325888187c962a04bb83f718a012ff21cb190681252c80)) (cond (Nat.blt j 15) 0x4182f064948f01cc8acaa418697a947f0609c186f4290fd0a82a61a41e42d4fc842b0692f02611c5d0406cbc5841a790063211047903298c60101e991f0182406ae4fde5d690ac11a31a2eba4209041e8076b7ab42c6818290a22a006d0f742306085e8d1e48d8186917e1be14029949010622e95384ea060f9fd9d918c18f16e018ee00ea64504ae05b484341f413916e541b273b3297e5d6590e810619099cd30ee407737677a700c985205399800a65450403a995413b0421420a65ea4b0539d2f418e736a060ddfbddfcac83e896351670043211050b41d5086011ec16636172592811665f0060f07903cc01d94c81076531804680c550828112c3ae3a7739621a04077b062fc025949810c9520804ae018401508081005421007a94842417eaea64209044e65ee94a815e406cc0df96e1ce590a812f93a52f801cc9dc9476a460060c0fa82f81a42d4b225242d914ea4e84763e700e65430418e92663eb00ea5470578858d3f868fae99524137b3eb4a9095421805ee84ca5ee90a8137737c37f068d4bca99790ec1076532804030f88184b8c884aa418e46702230065213053948f8072876829d810d81826069ccf81f074feba62905285fec306cd418e1062fd9ad7bd3d52fc8d403254c8123322a06632f4e2062888ec8e08e803bd0672be4690c03fa994101c8ceec29829c0325d501 (cond (Nat.blt j 16) 0x1011cc18a301fe8fcc3c42f11c81b25061c1fc818a24e84def8a0ac065d14f81b764f0253f94894983f0032195010c8652804f8418f85e0066064d0321486013e9985a42b0418ec1ba0c74218052801d4031d9101063b13f9d72192811e0011a81b9fa9380291ed81868062c0b9cff81c019361e53676b06ec1b647d07223d063a81878061d91d44f059c7bc91c07bd29ed42cdfa52fc1b690619c18af068bc3a04e95fc1b7413b2ac0c87528040321d5016f3521760b040326158132c36614b887807a8d883214c6016ac6aa0c298689f1a506da8028c84c117b014b97e01b664e0064b81886c06b8bbd1d404d59d4b52fc00aa7e04b606d80183e4600bf0ab46906c8d4a01dc193c0619910f40a25225f606598187c060d0c34e2d5d9f4621898d485902c100c952207fa9902410fdc5280558003222736750dbfea642904a0b0013953ad4f46b83f7146013c032544810ee1a46ed3bd183e968c043f06d060f13f82810d9ed92b070784f8060aa596e92c100c9650043f719601061bc39c192f07e06bd818310b207c4bf4e51871a8250d4be89aca66d1a00a975c642a07fa90824157d010e419c18364f807b06bcc1e9ec1298182e4300af2003ae98c14bb4e14fb4f11a437e0608d4d44b8197757f0c96528061f2596810875418069948424175c964a04bc4add9910f45d8077d771432060 0x1068f419f3161066ede9549cdbdced48d3b14e53c93e8006eb41bc2988420133d4be16167b523061c418af067bc192d11cca546c17304b843e13e53c4e74355ec433067b258ad46c1001ba906190ce96d84a819ec4bb520061b84f818ac067c919c1c3b7b47a242546511adbf950c641069dd8dc5aa1f250e815384e3002a1cca0126f0628123380018277ff060fcf06674a06cc46ad2dc1b6a174060dcc2019b917552d4a92d2e83c41bfb5a3062975a43b04dd418aa4a36a21001d4c8010753218043c8f887a43c418ba1e806c9119c5ec00608c183b7fb062641b6e00a96230432e58a014b1060c549c90fa1650eb57d4201b00a4062b5c06294029950c10dba6280418b300a652704029509c106fc59fc1b2716a16b4b01a10076522051f92c12c42c01b3f0cee5198c910f8384b8499c85d5028100183265b981b3d4621a843d43c17032216e1fc16c0183c1b251958d4d472c1f0831ad5484962f28ccc54b257100ca8720424a74eb4a84fe0e20744c187c012956d56ec18a9060c6a5ad52c157000182d501b210fea6280403fb290100eca6305ab83f710e0162700a6425054e803fb298100fdca2053d9a983f7082010ea6208040299494152b00dc82504b36f00c82020474782f7477061a43ed0a032e60a014f6829540a0432e98a0106db01a64feb540907fae9964177a4f04ad4a5))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x136f00c9534053e018773744a200187e062c818720b958187663a0fdc80804dc54a15b00326008100c98420549c1bba065b55f53c802a61141006210105d8d2b89071e402550cc106891ec13f4d921f25528198a754a04325086012784f136694ba62a04db418623264ee0cba74805d0e986c10018a52c962d4fc63306ec02b13fc50708d2bea5d502414ed37400a6427041c3f6ed0664b508753280509c0061b418611c56294f862f4fb3fa061943f720a0100c98220662994a8153956c06af01ba90a527e3bd0b80b14e83624e72ac00187d0c2913f85bc1ba806aec193b73162b3f23380aea97210905e802bd29cfd4eec9f00753c82623493f05b4006efdc34dc13c45d1ab94d818a44235ec4c5805b04f53ec1bb55ba620062a8193c063d11d44006543205bae5ad50e814390d81651129c5986167672001bbc060dc193d653b8a405a44e81bb20629c4f0581d9d1c93e17f419395b736d5e913d06495b8d4cc18a107e06d9c19e53fb2403258c813e00fdc6380529d9bdcf298a8173c642a04187b16036b13f062ccdc005b2973b52b065ed50e8106d80fd128a58ed4ac13b9001bb3060b8186e4e5062d8025d954136300c9732051d919ffae5d641061ed5841ba612e001baf061a81c550a521080432ccfd3812fd1c01b01b858d9f418af062c54941bf23e25f14ea53f061dd4f41bb7 (cond (Nat.blt j 19) 0x14713c193d0a842180613258a810dc84380773fae2815f31f500206fd00062ec1c600a1306e80325d5810678019a8065e1ef8025d4cc172d215c128895b500a765104b6a80a65438047a4192100ca75204029d4d0147600a8736041be44e33fab96210904fc93800062c831b1065c159d9a81e15a9a801a6a56c0020a40aa0018ae0760f77c2a81aba0cb76280475664783e5069f419371e900a7653059dbfadd96410ca654804019484016ff00ca764056a55ad788183a5e04ba4b406af91d80062d5806f0f006fd81bf4069b4193f063859dd6dc18af5918892330fa0fb3770c85438041c662e80952108045bd49d84281109e02fdbd0ce018a03640c9852804cd614a986c1001a674690053212047060c064b46f20018ad0628419d9bce53b43a062e56bc1a6506fb100e8062952c0db0813c52652553352e060be629d0e8119f46614187a114a4cca62990e815290085434041aee366324061c13f8cf14a80061f418b55ab064cc1be86cdb01c7933a0a0527002fdba8192869c801c780018a3062ec18a7061eca0e2061fd2a803260c814ff52c06098a653a0599c653306fb028028418b15a7070c41bab1ee1ef068f41be43602f71f617487c953a04ae86e2a5d50641520633fea641907b69906413641e13793780a44780018ac070b1a66252c0bb0c1b81a7e072881aee7b833b526 0x58981c3e061a01941f41c6a075a0199f993f81a01aee4b1636066901be44ea1c02ea108100ca842041e419ba47484cb52a04032a1c016be281a321394ac1001cb9065d01e81c38060f01bbe4e463a071901d620607e04f806181f4419bc620061881ae8630073e4197a5ea57b401cb53c1ae20667680ec074dae5394ac1b93e52b05dc8c56857a569eba765904be445a355cea58a816b0b96e52b04007407190eadeb158c3fb21e01060fc03b219410cb64380719394ac1b64e52b04fdcfeb6a04006d073c019a93d0440072ac1ac196606c060b802a1910162b073b818310dc863804032194c15b9072e57ff71bf96c16acdbafe5b05ba58f254a8164c952a06a32552810dc8738043718c2010dc643804182d5f9eb96309052ac197ceba865904372a1e01dcfebaa040071ec193606481c06fe81c26074900254c9417a14b90608432e18e01065f178018220cb843804197906df57bc1cbcdcfe98a0773ee6281064fd89c1c7d00fe957041a7efe5210905c9c44ee1b952c1b84e52b051e91f11f40064b01aa0760073e08901b725ea7fe5af7f45b7f542109054b48c94ac0071bc192a063d105a1065c96d97981934066f019f806dd01cb34b375f00a654205300a8651042994860100a653405d00a7636041a7906fd402a1518106fa029cc86017377e77f17ed0a76428050a128c32e1ce01)) (cond (Nat.blt j 21) 0x419f273e06ad8ca8398b8469bb69d9641061bd6d0afd4f58eca74c962a04371d0e0100dc7420418e000da7460432a5d2010da4218058067be93258a81062b837290e0101dc01aac070a9ca81c346602b400b962504972b921b50b04369d0e014b9067a4032a48c1a74c92b050c5942c10dca738057d1cea48681001d2606785d9c1c21721203bc1a3b06a8c1a2966d062bc18a567d067ad8dc19f7062c4ec56a92b05c0e842a5cc60100361d0e0100d8744043610c201390dd882810bd962b50b040073f819b9062841a216650629c2f19d419e3075898bc1f540dc8748043721c6010648cf2d6b0032a58c1fba9659041cbc6755442cc72700d86440613254a81140073dd9b819bc628a94b52b049ee1ea50e810b2060f036108601d8eb94a04006bd49ebee590a412bfad4864166dd86eb5b04a0019a9061c599dafc187b06f1c1af63ae5a810669880019a7071ac1afb7bb075cc1cf527f4f26656e7061e41ac03721c8187a643a047630061b6992d4ac10d8643805adf63ae9a810680fed87805932d4a81065e80065fc1be50755a12a657f00197e0738c2901c62071b81d6c06a7ea522061a81a5b06bc9ec81d6a63a066a17d16941c74664158a52818c5289af920dc87280721b952c10a8642805add55715a353a7274f14a557d001cbf06590197a0a0660066b958c1ce84e5071c019e2 (cond (Nat.blt j 22) 0x1181aa10d87328040361c9016760d821080553f20a811c00fed828043fb60e0100dc822060f658a8182c941a05ac42a0842011f9a8dc72a04369cca0137206a001a3b074f403b6e441125073f81d2a078a049818a65be064983ddac1984b66206eb81de31c40ba141a386fc078813182a190e01775fba865904485be0076f7b71e90709400b60ae6f8fb96329040068d02dc1a7c6e0073e019220ff137074901e22120062816e019200f1071f81dbd069b0e0969018fc0ac0a11e60a60aa0a27a6000258c94106e981866077f9af456e55cb86cb54a0418253c1af31e3001d750b3073d01d20077f83f0187c5b4063f03ec3b41ba4061901dfc6ec068e81db96a67bc3260aa74bf9aed4c92a1b8c49950609088d40f40ab0b45a287a962a051074d8a6ef0af2430d86428056060c803432a50a01ba9410904025904c10d8641804a86c954a047071b000a007e1b957203eea54241ba9f54b058995e800719c1a21625621950b0428a1b250a810d86218041e4000ca953045071895d18800673077a6d50842411ef6af7f0068e81d3b06dc01830073b1cf1e91e887b9cf802e59141067e41c3b06af4032a50c10629ae508424132f964b50b046dc642962a0da721805cea50a81a7c942a053001d390fa7a0068c81d33072e018e00b1074bc1a246b0067f99a81a2a070f9591c73477c77a 0x1669072e552403729c016e01836a18a016b6bae628186cb43a043fb69e0106bf80729060ec1afb7a9137066bc412e078f2a1b256c120072706cbc183906be5e9c4d419ada96b43b044ac1e3d06ce81c6e63afb941090419f124183b0a10b2fba954906a56d0ec1060076d21b254e8176c0c4b04940078d01aed63c0741740d8632805dd9da832a58a01129704880065f1cf019ea06c9818306fe06ca98c01b32078c41b28061a01d7e63a13c205b037218a0112b065f419e76aa0a72108058d81ca4a7c952a0721b90ec10feca78046eca8659044f001a7069ac1ae30cb8628041b2a078a41aae1a462f06af0032a18c117f065d5a898bc1c7d0a8632806e1b90ec1001a66069f01de11a2069a818ee345f19f436f373806ae0406a995fae5bd52c17bb13f77117f3a2006801a70336762001a63076f81a7917f5f206cfc6cc18ad007642405cb018ea1787ea0708031d90a011760a95438041a646ec73206af01aa806a981ab206a81a815e06068e9db05e92940321cd0136d36b0eb2300c83218055e9da2a0ed4ac106ad402a1cc016650b0762005dc1db6069c41aa367b67c72d069edb9d9e002550c816715e97ba069b81bf80638818a41347b07f606aabee590641fb96219041cae06ba19b0dfc7dc986506d42c167d5b167a66c06184186907472c941a05caa506810cba728069ed50e81))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x1001eb70c763280401d8c8810863208040218c8810770a36bd068881ee8078b4b85ddc197007aa41b3006dd01b2e0e967a101da4069d81a2a0758018a61c03721c011e81b97bf17f1760614c32d50e0106ad0006b9c88c1e2a77406cb41ea64c1e2c501ef806e240372a001eda865904183706aa86cb5b0402e58d410ff06ddc1af70618c1d39071fc1b7300b943104196a0653e8964b51b05e801de70719418018eb1232b607217b728641a04007889db01e7e00da8720436a0ca010c18aa32d0e8106dc018e4065901d28001dfe768079e82e81eea1ba1ab7b1171168101963a8b543a0454bfad08641001aee076f81d7806a91e8bfad4424107b841a2b6ee3f47b91660652a9001ab6077e59d5d8c032ea141077e832ea5e01079e41e7706da01b6a2eefeb54190402e508c17b467276ca95a042f1ba95b42b042f19b0266b007ac1b27079c81cef064cc1b63061b41b2d306d46a41cbd007632605de1ce81e3a079cc02e951c1073adea44f9e9458c03721d011660dc8708041b6b079a81a6d0095413041a22068819c1a6d9e019bc70934b28f1a97ac15713913700eb545041bebfeb410904f962b41b055021b290e8166c061dc1d3f001aba06ea1a881b38061881e677306e106c881b6406bb01c78061c81870072b1990197e009542704b76d067ed27af7b317d4c4f419af067e5af14 (cond (Nat.blt j 25) 0x123006f98183c22a00a9545041befba9542905b8aea508641068dde6ed139071e6ea550241070c1da5bc8372a12ea54864176907d001e2a6e50b46e6001ba7060d5fcc2009901ea37fa06da1ae018ea06fa01ee77b40609019ac1af6f606bc819b007bb41bbc0a56418e606081ba06e47886f84d01aa00b8082d46d46dc2801c6a0a10af0a21300140b2063ec2c41c69009881bba07599ecc1c2a6e5076c01cfceb9420905b95b98309c8dfbc1d2f069f42d02d418ef4806bf07889b801976008fc1923076b41bb706dfc1ba122822900fe945041fc1d366bd065d1af8006cdc1b2123d141d610669556e56ef4d407ba01e647ae073941aa7008643404a06df9f881d62078981d6a075b81d6c06bb1fa818f030243d077b81a720b70b022923a01107989eb01b7d060ac2be9f721a81069c01a7607ca01dea301cba7f6060802847f41fc718006bf41e7806cccf401ee407bf41e607aa7ef06cf41ce106a8dbd01b7b7bf074fc1a41e6206a07b801ebe7341390659c19a5069c48c801d90d0107c801f26072fa9f6e5a816e9074b41cb706b9c1de90779cb7f30ca9538041f5ff01ec7e436a10e01a8cb54a04007bdc01d8c9010b5065e81960074d81eb9021b250e81064b81d34001af3141e366b27a07c1e380600630ca943806ea5442410fd06af5ac41979ba9541904006d9c1aeb7e07f3 0x1072f418a307094ab41f64072fc35d50e0152b060c9f8c1d019687e42e60654318041f68068a41a31943b21b06ea150a41ed85429041e76feb21090403721581854cb2b041a2d0dc543805db721681a6dc85a07153acac10fed768043fb69a0100ec755075fb216810f8ecfb98a04036a15010fec7680436950e0176ca85a0695324ac1caeb98a043fb29601001ba4073e01d950e017f96c192f06fadae81c21064adfec1f3007d841a770095423041a7a067c137300a072672f06ec82f040670eb061e0186e22626b0c1aa0a8c953a05c982bc1df30ec0618c3b8006e801e68066e01e666b7983210904e801f35066d6e4c8424106182a324ca810ea0e80ab0da821806a3250e81821940b041de8001c236f606fdc1f220e80a8621804192006f80186e23c07c948d436a18e0100a8632042a18c60100c8655042fcc595028115c8003729c810bf06f801834172fb94209041c6f06542080406ec26b6f00a73108041a6206ac9ce148681175078b6a1724ac16ea0a854080615324ac1009bc1be70609018f106ec41bf307bc81ef86fd2050bc16c181c7f079c1b9c19b7233060a4706fa4183f22d1e4068fc7a4476c6ed6e60698489826a80a407b0649c2ac5a47805a8007ab41823060901b7243007bc41e2c86c952a045a05846f9aac6f50c4006d989b01be40608418ee06eb9be85a41e6d)) (cond (Nat.blt j 27) 0x1063d01d3a0ca4308043290c60107cd5af81e6806288329042012c6c001950cc1075f950dd82c100a54330550d842c16f929afc1a3700ea64407a9fd96c16a6530fea61090403a9d10106aee5d2986c1061980325061d81c757fd076dc1a6906fd418e7081d7d06ee41a2d10da818a20648c19277e02e352e064fc0324062e418ec141f7a061d41c747fc076d87181db2063901dbe0754108059b81ca366f00a643305aac187f064db236e9a8134032006fa8193e063801bb4feba4190432e90e0100bf41bb706fdc1bed062fc1c6d00a6413057e57e0306081ae92dd94e906c1063e55b802fa06fa818bc074881a3e07bfd4da5ce906c143b060911dc02f8075981f7f074981a7c062e01ca6141869062b418e000ba942053b81aa75ad4ab0754318041934064a81c76063983721d60100bd002550dc107eb40254c9c107ac01f79073f818ae073f003655141073fc18b107ea47cc1cf3071a41d3f537061841c75070cc1973065b4b8828d17690638403721d81065d91b94310904ab4371d8e0107a981ea449be04881a60dcafb9b04ac01884132644d16a63db2b069db656c107c2e1181e01e81e40071881f6d133074e01f6b073989060e81f01970070b0036a1d0106d0da7638058e14868176e07613f0a8543805db6a168150b0ed7638052001bbd2e3074c5b072e4193f072ec187f23d (cond (Nat.blt j 28) 0x418e6072e81c286fb4b2061e41e169c18a0061f9fcc0373070b41c6d063901c63064d56a01b7f075ec1ab70738c1f78607d01ceb54207aa41d21072e41c2706f841af306ac41a7b7f367107867066f6fa061e018775a607a061fc18317f2061f40372070b01c6c0638c1c62064d169c1b7e5d4073c87cc1cea075e818c1ab600fea45041926064e41ce107dd81d1162e4b55281c1931070ec1a3b07f9de881dabfe641090513b23ac678119b7f994c641531640b059a81879737076061c8066b66506a8ff90c4241001c25064801933062f019ab07dc3fae9da41feba42907aebd92c1feba6490418a10ca42180418a9062a9989d6990a81753a42b05d6990e81f642109041e6a6e50018f6064a418b2072c418b34b74ed066065fc197507edd6951b661690ec163d46f001c2333f062c07801c2f064841d6706a8cce418f40649c18b1062cc19e74eb4fa065f419690819732a3064bccf41cb900cf81c2e0648018b04f9064f01cb6075981aa243e073b01ca406af81a7c4b87be5a0653a42b056ad6c0193f47b2fb065dc0070d81bf633c062b41c2c063f81d6430d06a801f616ea063c41924079d018ae076b81dac400150c5414150d906c1654310905c9dc85bb40295044100a64110418623e5ce946c100a621504f060e41ae96fe061d418f597ba54a07aebd96c100cc81bec0628c1c22 0x1071a02774568077a01974064e81c7e001c6d072b4ecc1924064941e23381968065ec1fb806da41b6777d00ea5400432e95201063c418b5b97e54b041f8197000ebc1c690659019772ae9fa92c1063fc192000ea6400403995141067f819700759036aa060b0eb9a8ddd01baa22d06ad01c60fba62190418e56ea0018fb063f1480193f065c81ffc6b00a1b0266c06ac999c8ac1d380a1c81b2c00ea41c6310193e065c418fa075841fae06b965d698ec177006e988a41a6a065a3fae9864153b0a206cec18e7001c60071b018f72c1fa707eadcd01cf610187e075078c80329d1010aa00a7413041aae721001c69070f4e8c18f4071cc1965076ad3201fa4064e0196b07fd41cf3063d56e01baf44032a5181069a1b9840c64e9622073e8267f6a006b801ce806263f4e6539076f1eadaa1c065881c6c581ff8063001c673a1063c81c710658c607e88f0699c25b606eb4373a1005b50a5441dd4dc0063c018f1073fc1a27061077cc0070e01c6437e071e018ef063c0019504c107e88032a60c107df4a075999e13a81b3407b881c6c064f96c41ba8076901931065901fee953a41b040150c5c11fb701cf2954a40b0655290ac1073e018bb7f85bc72207388029900c1066c445c19ab0ca65280432994e013d2a56b01935063841c3f56d7a600dd01c6e07de418b7071901936075f01ab8))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x17a8072c4361d52017b97ba0738019b00738819b407fdc19646af7b007ca018f6062d419e6d8eb97a0658ae82c17ba07898aa7fa9882412f900dc8320419ec2f7062d41930064dc00729c1ce70680668819b5064f81d3d076941ff2064fc18e549dd94fc19eb089b81960079841beb066941a756aa06995ed5ed01f237ab76a062c019e10788dee0bdc38d96003ec0668419b4064f41d3c063911775068a819c1aae066b019bc0c3e08981d6c071803abfae8424106fb403ea07390193b065fc19b2074e818e23ddcc1a28065c01dfe06506ab019ba3e70a1c4286053c067a01aa60c94108041cb70669c1cb9066ac1a23067f41eff079841d7706fad7ca52e886817330c541080418a25ad56206a9c1ef300dc8500437214e010dc8528043fb61601a98532904026148c1067a5d9028732fffea210906486e82c10d84108041b3284c921a040071d81cb63bc5c192d07f85da819710669019fc075d0192e06b99073944400a974304187e081c6f42f77207276f065ec1bb906a948f00071d0192c530075c81ae277823b7a206ee003b9071cc1cb3064a81fe6064ae596992c10a0d54b81a6006b881ca8065e81fbd29ad1dc1dc57f018fb07fac192c07cf99f0567577607bb818bc061ede881dee007431405e89e942b56fa586e82c1066d019ba74c961a04afc03b4072b81969065f01925 (cond (Nat.blt j 31) 0x10019a1081db00ab68ac41af20a0ec1a6a068804f0042f0aa0668192b006bc419ef0679019f73428b82670a2d81aeb073f419ed52f064c8283c0668480668c1ab3067fc372196011828ad56c069a01a603722683a8070f01ca23a16250640d86538041bb1a9653290402d94d411fc4ea632ba1b049ec0429065e81cf9067ac197b4c197d06ac57901a270a42aa06bac19be067c470a2c89841aad067e55fc1def2428a300754340419e80768028af06b901cf6067995b55b8db0f98df49881c3606db0e881c7c5ff781bac1539c18a807fb81f2607cd19c01b68a9852190594ae86c13c18ce7aa0d85328040424066e419ec07f065d4e2a506b9819e400eba430428ac23b065dc1aa7067cc1cf306794197506aad6f81a2156923d071dd90a2a8d9c1c315fa06e8d5f650ae86c13a006ee81cf006780ddcdf0f801e22675567067f95e0025d50810a1ec1abd653ba2b05fa65321905b063f217250a81fa4210906990842415640d852180432d90a01d8eb65a07adbe92c100fdc1cb1073c4b065a01ce7066e41daf07ff019690a2fc1f7d079b41e6b079a41e6506fd42874069fc1a690c9541805ef9505882c17ab7ad6b909ecc3063e41a6d7bf1c0072b81965065981f7a079a01a7c07fe428bc076b01bf27bc7aa7ac6b87ad066a419bc07999e89ea1eac1ca806146800fcc1cad073b41a7b 0x1068e03ac1b819e20615ae0a3dc2901b2c0a1f41fa607ba01d2406de17881a6e069b01a746e31c30a4c01eb45eb45ed650ae82c10741419bb001a23068d83a41b019bf06781f5ac5b3060077b81e0bbc28f50a206ca81dbe3fe064a5e72d4ddac19f30dc7538041b1d7250a8183c942a05fd419b757f01a841f7668fe804690758c19ba067bc1e7d4660a2fd5a5c0a1f9b077a45d43901ccba81b2b068a41de10a3c01f41b25067f81a31067074dc1a27076e538818e906e9c606fb4b49d7250e810a6480372148149fac1f5e940214c9010a0b01c70066b5406db81a7a5b807dc81f7c069a81ba60dc75280557bc0119019f9068b02fc18819b506e2e5076f018e406e8828fa0a4b81b26068901df2feba209041a7700a420306e9ba92c1085420805eb0043f067d01a270ba7419b00692e0076dc18bf06df5006c8419ff0a3981cc1afb074bc1a21077941df706f8c824a0751c18bd77d7e247c73f7ab721fea6329041a72068f01a6607dd02060e989018cdecdf0ea8df90e81bc03819ae0672be0a3902e01af9076b5bf2592e82c106785d9db0d87218061f250a81010e419ee068842d019aa0632ba06bec19f906d5c1b7706bd43250c20100a4305040290404106c4ef00c94340428e5076941c3f932ba1b0402e985410c93208041b3a069981fb45a407da01b72068e9906e82c12e4735)) (cond (Nat.blt j 33) 0x10a6b82a54ca0106532080419220065320042a550a01079a01e6a2ae2a806d8828602f9070a07cc19682f40659c1aa62694a30dca62804ca08e8c801a6d069ecc98c90c8c036a1901073e83698ca0107db69b250e8100a6ce65aafaebe62c106d8019bc007076e40341db2068f80301db1063a002c1db05b100a0a4a403c1db800e0a4c80401dac066cc03c292101006cf003cd076fc0381dec00d077b40301dee00b078bc0281e36009079c40201f3000707fac01828e5068f001429260040a49c00c19f30026e80019f20fc0ab32206d8c2069c46012801d3a072067c42a8c841a35069a01ae00fb06d881a6013706e981f828a50a28c1abe06e801827074d0180f0fa63477c1a30cba4280419b90e7072a5ef8325d060106084183d421a60b0419bf011f01d76067b41b81dfc1a806d0f70a62fd06cf81a3c075a81a3a068c41a64077b028f2062b540bb0b818a0dc8328042b819ba33462f06e8d7b41a7906a8c0361d5010d875380436150e017245f3737011dc3c819e80a12f806ce41a37068b01a3f0750a3a41e2566e00ba424041aaa85cba4a04029084c16287b976f011cc1d2d0679028e92c2c82bd5cc19828a8065077cc5fc1a28068ec1ab30ee07d2f406cd41a3312a077ac287806fd5fc8406a9c19ad4ffae98241066d5d4e982c176d0019e107a2f1077a01bf276e06fc01a25 (cond (Nat.blt j 34) 0x1065fcaa41eff0a28ffad50a41075e01ae20a1d9280db61932cac126b476a7d863a04c590828123e2b0a85cb2b04ac0007e0770760a1079e4da81f2307dbd49429a80086325041cf20739828bc4220a2f836988601065dc1889a01ef707bd4d901abb3662350a763080418f2075e08e028722ad2af239001cc29a4086321804197a27323a3fe065d0007b06a075071601ba1067f4014c84c10840a390196c0a2e0dfcbc4cf09c400720660794f90758c19b406dfc1b3306dec1b79079c41b3d07de41c2737e07d841cfd2fd06f961f2d0e817fc5b3001dc1981c01916ac1fbb0758419b2501fed2e206df419f94b546c47507fa4e37c0a094aedfd81feb4ae081def06acc1da93ea3774ba3b906cb400760654f606f793d41801df006b07581298dec2824db6f54b041ba906dec19f72b946f1c1f7706d841d2d2c2a544201832951b041d27067b8c84da1bd18cad46c100a7326041ab7a7db63a052cccdc9c0cd4be0006a06806f06c074e41bfd06aa13f0dd01b7500a965504293c3e13b04662ef43f4b106ad01df02fb07dc803298d010ca320804caa546810018c19c181f06a074d01e6207990cac1ab006a992b4c333a6c953a045065cc1fbd07dfc287d26d32e3301ffa7d953a041aa10a73208041f7b326410a04051a070ac19e72bc065b4933420ab0ca8cb004db70184191906da819e6 0x41a30005c01ff0005c6ea58ca41005beea54ca41005b7eea54641005ac1aa1005a028a8005a4e94013aba532190401310a3b805e70a48c05e60a4e00163ba952090405e30a5ac05e20a5b8013f3b5004faea484241004f4372a6201004ac1abe004a832ea1a01001eb3069f0012a4e5001e7b0cb874804007abc1b6d001e780cb86480401210cba8380400ff060c8007aa41ab3001e725a8001ea7068f80079c15cc007a941aa6003c94e800f60699000fe0d654380400fc0c654380400fa5a8003c9a800079f199000ee065f400ed067d000798c32e1c601003a819b0003a5cf800f1067cc00f1066e800ef324003b819fc003bc1a39003d019f800390032ea081001e3700cba80040078dc032a6181003b8032a6101002e8032a5981002e12c000e800ba9670400b000cb8600400e1079003955c800b400ba5430400ae00b85430400b10098543040078e0032e4d8100297900986330400b74400a300984310400ad5b9002b50001e2f00cb9260400a4173002a9a8c00a900a65200400a800653100400a500652120400a80a00ab0a107a8c1bad4a03644e907a95106ec4f07cb48f8cfc1af14ee3742c02194dc14e12ae16636f0c1cfa52200a76340419b036c370079c41ae54230a1d4ab019a0001fc1f41f82a02941ea207a80dc4ab0db4ab81f76006543004fa429ae0a6c0da50a428e5)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x16a74740675370feda38041be8f618a810a762080618b246c107da84ac026b42200981184026946b009991e8026547a0099529402654fb0099149402635a3009896b402615e8009817e8022c5fb008e58c8023d63a008f19c0023b6a0008d5aa402386aa008e1e900237062a8023606d88023306da8023406db806b33e701ac81c7200891ac772be62c101abdab402226ae67700888ff002216ac676008801c7b007fd3bc01fe3fe01aa01cec01a9c1cf10088d7dc0225d76eb5b040223a76db5b0402213b7008801cfc007fceec01fb47f007f69db2d6c1007ec1cfb007dd38c01f906c8001f8073e801f74ab007d81cfc019d41d23019d01d28007c55a801f006cac01bea8c964a0401bc060d401ec73b006e81a65006e69f258e81006dc1aae006daa3258a81006d01872006cd5bc01b206cb401b106cac01b006ca401e00609801bf5ab006a41e28006a41a39006a05b001a6843921b0401a5839521a0401b207a8c01ae06b8801af069b401b4a96b50b04017f821950b04017c831920b040179843910b040178832910b0401a6069d801a5069f401a006a8401a1068f801a37fa006946881af80068c1f2e006893a001a407cb801a352b006896b001a107cb401a007cb8017f07cc4017e07cc8017d07ccc017c07cd0017b07cd405fa07db005f907ecc05f807ed80175fba9529040173 (cond (Nat.blt j 37) 0x5d881a27101bb56f10adbc4dc2be757d0b80ef0e20a889cc82a780b307bf829a26f8078a01ecc841b31070d83b01cbf0648400fa73607bdc3c43d8db17c84ec40b05a0a7dc83a05cc01efc6f60be0f20a9c82a1c8601069898e86dc3a44b01e404ba4b50bd12317000f156e88ec7c100e01bf070c81bf945fa41ca14829f72c2073c44004d02a2017c07be01efe6f206cac1d6e1370e65e15b454fc83a043c006e90ad9c4bc32a55201078fc2f003fae4c107e6f31029d5dc1895cc03728c810eb081bb506cbc29b1075edf948f14f400af8828ee0a7e19f82d42bdf6a80a90036a1ce014b007bc02cc4d40078e41ef1863c92b042bbe0a3a829f80a7d837219201679073bc1ce50a5bc9ac1ce2a6c954a047913bc956f1c022d2641f71e200a9626042c42bad0a5d0287e0a2807c468c5fc2bdb914fd9ec7f01c2306fa818c842017b97b70a92108041841ee807bd029260a7a029e6073802bb80a7b828f053743767e6740ae07f073a9b9c9982ac1f002a1898150c43c56a0ab07ada6eb5b055e98f6a0a810da643804369882010730fed6380699324ac1235bb216810a9e214f24ac12436a14e01a85c94b0400a1c02859b59c828fa0a5985d478c287243007806f072c47ecc0eda6280490a3ac1f730064202050fc2aa40a9cbfad08241852c91b058e150a81d85eb4b068f614a810029b4 0x11e126c216284f5de42d5ccdb81bc41fe0682b7d22c23000ca86205d84ca62a045d81d346f41002d50941087e07b59c82dc2ab9005c5e817a84ac7e05b41fbe6e41386e556b07bf806db9c3c43c99a9991af85b1b8c0076c03f04b4182217e0099421201000affc2b402a548c107afc2c3b0acf4700988abc9e01b00294c94106100a9536042a4c86010a5b48c830acb42931101d35a86cb3b05cc4073307ccc1eb306fac00660a95418057c01e7923f180150844126c0aff0292a0a4b01cef2ad0f30b0b8385ab568c296c0a68835ad5b10a3e81d260610ab8bee48424106107ea429af06dcc1b7206dd00079d83c050748441320130af0612a85d7b09b43c9bf82b7c164148ec2a5486012029260a4a028680ef6397296a90ed0a5f93a93b18a02f44c01b7d0a74318044f69f2552810aaf169c1d205ab01be81e710ac84491d8020a0ec1ff56366ab7260ea7206e373e138002b20267087858ac4ec1d28725283d81b3b00600feb97042ba672b0a6a01e2e0abf82a030aa804e5af18e46b01ce50ca6218041f2b07c842861621722075d400ae8bed4842410abec3f81d2307b7201b1116902d14a480ed078dc30649139c1925002afa0fd0a4342a81e9bfc6c03c01b3511d908f835a30b36d3814a07063f1ab02fc3b01e360a6902a760648c1e2a06492a3250a810649400abe01ef81ae)) (cond (Nat.blt j 39) 0x116a63d075e5cdd8904d17954f42061cc2a3d5eb6a713873501aa18b9dfc28b8003d01ee91a3075d08cc8c81df516416100b96470428b21330abd02a3a0a4b82abe061c16f85b45d01cb206af81df60da9628041ce36670a2d4507a9c2061c819e9061d06f8007a986d99dd5a7c943a0599c3729ca010029fd072b8183817e2360090a023e1ea175061a08ec1cb1071e01d2006807de1daddc82be9077b84f44e86c46b428ac0abb82a340a4a0186a16e17217117000dc734043720c2013e500dca30040210c0816690e21b21270da8728056947fa0ea58a812641611791f7160743960b05ba8027c602c390660e568b28ac436f076a87a521a041ef70ea001eb8077904c150a5981cb60c2c700e927e0054213048b81d2e061a83a81970221071e05cc1b75002be11ad1310a28019b81a612e0a3f099429640ab881de207ad89cd8cc8807f83c5aac196f06acc1970074b5ab0197211ce950a81a7b542a047dc00ae91dd41d32132da9e54b05aa9aa5af000adb45e41eef224761076f44a418261aa00e1e7085e15e4035b0ba07abc226c06fd18b01eed1f90fa1f70dcfc1b7a076ec49c58c2abb0a4f5a90196806ab0196906b065a8196b079bcda0030a949c1a381f3e0b907ab82c66141dba129126061acb1790a1e02aba23200a8734042a1cc601701b771640660a8310805af81a37002c62 (cond (Nat.blt j 40) 0x10b2c829be0abb02ae80aba9db81de4076e9f85eec80f60a9901db70d76438041d90c20117c1786630fed738045c9cf6a0a815e6438210a047aaa0b246c12370141617b507d8c5073d01fbb0a6dc68839ca842ae5076f5ee85f82ae3076cc3cc1cbb6310a1fc2ab973a0a8bd8c01f250ee6ea0e60eb6b9076945b90d8842810076426058f029d0c20172a637005f88e038d01bb5b70ab9c018c84c17a962a951a042cbf0a9cc2a750a9c5b901db76b37b4174002c7907bf8d13a7330a8a01ca07ae07cf02cb862a76562927a22607eb81fb4075f8029d8801073b111b70abf489899899c5f068802a58881245768115062902af20a9b986b86317666351695fc0a1c8287eeda9519041c7f0da963804c008fc41400a38886e70dca538041da31771fb5bc0a084032e76173b163067ac2a6c5f60a1b001af73f0c077d63a07eb01ffc071e0898287601ae16d42a67636071ec02b46418780b00fd07bc911ac23c5ad29e89ce57f81f300abd85dc50a1a028740a9987d82a68071d8032a54416e00aadc37294a0107081de41d7cb96321905ad1cedce5cd003550ac0f9061d0677e07cb02aee16d0abc89a87d81fa473e73507bb86a01d3c1bd23e22007fe068c1ff607fd08d98d18d419e15b100a73240496220c8cc1c755a363022473273572a739ba6f54b05afc1d78221008cc19be235170 0x568400b395f0ba2e32c9b01fa2072e8be42aa21342840a7f02bfa2662781e507a7396ab22677f7b10dca548042a73077d41c727b52332bf0d86318049a1eb41c760a9f001c2a7f1310b3e42ce2702dcb80826907dfc1cb707d9c1d87e83b428252a52f0067dcaf856380bf085e49f9ff19803235077fc1df37b307a945cc00a090287c22277c1791ea0709000ca870805fe428b8077f10071c87d402ff2e723b1e57326210a8431804292c1ab1fe67b1720fb008b029f527f07ffc0542cbb06f447088ac29f427e07ff801bc2762ea00ba867042a702eb0631206b50ae2b707cf81df67f30dca6480421f00ea2038c1ffb16d0a49c6fc3d97ed9d869800a9d02cf00b18c8ac29ee0afb06dc6d47e1dc436a192010a9946903981c646706740a6f41de91240ae956cc894036d0fc6b11b707ce8beca8ca9097ef00ca8670470829eb6fe1b26ed002a5482010e4a6c952a045981e741a127cfeb5209042a6f06ea6cb52a0419ed07bd02b60067b819f1067c001fe0a79de841e3b076a9b9c1fe7001dea0a49829e67a006e801da964a952a0400b2ac3c9a9c6b450a02a907cc0b85ee43e82d82a680b2d029e20af8029e4070ac1dbb5eb077a17a5f95efc2179669076f82b7a0ba070b42862070b000da8548057b07910e1486810ab856b800b29c1f2c6caa05a1ef01f6a3c6a43b8c073ec1fe2))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x42b6e66607f897e81d2c6a2249b4a2b900e0a7b47fdef4d6b2060dc2cfe0b60a0dcd9c8e8283d00a762204a1fc6bb241e26075d42baa0adf01fe407f8029f01b11b50712232220a8078d0af41e3e0b591afc6d0183b4402e504411ee0ac9c7f97dd8ea54a810ac8036a14a016b966167d0749ea172d2c1628541a049982c270b084ca104281a84c91b0401429e41f66a90a0b8371d8a017b30c2b020a79c6a1ac41a07e87e46981e35060981832065008bc186b0c29e21f47b20a2c9f8c182c0a2c01fba0ec6a00b4d82ab807fd84881eba0b2c818257b6078a83e1fa000b2d429e767f0a2bc00a933b3b20b3d41f7a06f0ea2f36c9f01fb2073a912e430480b8420b2d0994b801ea620182a25fa01a01fb81af7bc077c4ac4182f74296e7e306fa002c2a102e31fe07e0b3d01b83a4bc9a27b07ec41ce907de4a07adc79090a59c62bf00a963205daa5ad50a810dca6380457b8060d018c1a2f00e5425042ba1068bc1f35068c41a32002cef07dd18e550a810868c1fb1063a01823079fc00a2a02f1ea01de9079f87a81a2b26c001e7f07285e9c18210a29c1faf1a101cfc1cb5071ec1ca01a00062b91f40b3a81f6f071a81902fcba1027107e9cbf82a2100a9525042a2226a27c1e907e73d072cca841c6b7b5181c7e071a81dfa0a281ee9fddccdee363aa5a817b2a95eb2b0658ec86c1 (cond (Nat.blt j 43) 0x448418a726b54a6ff0add040aed82be80a0b10a5bec0298c90100a6326041e700aed86d400acbcce87f87e89b018a40760b5982a35267061fc182507506936b0a39dbec29690ae8ccf02d75060c41f2f0aa849a121cbd829d50e01238076f46f02ae20c8df69fad6c11b36d7e08cc98dcdc00730b58c2a32264061f018220720663680a391be029660ae802b2c3390b5c8182e07cb02a7e1f726906284994f1ba241dbb0fb3371fb11be42b6e06aa41e7a0aea0ea4eb4a72562723e079dc2ab20642108042bad365060061854cb1b04be800f83aa00ca655041bc2a2e2607fe06e232060bc1e76060d1bd029620adf0188d9028e036338f6f70b1901f72a62cb1b0694b2c6c10799828b21e01e700a85260471b3a63c92b04422d0eda638057fa9b614a813800aad41e6f00da87605e1b25eb306d48d86ddca8898027a67f007a48ec18732281ed079b0ce82afe32900dca60041a03fb29a015fa63322222528cdc015085c100b410305ba42c3607d9040aec02ba007fd18b035d8ca016b322d328541a046c8033307698694c0aaac6c58ea14a8122a852cb1b04035d8c811ab1a9002af32ba6e00b0e57902b3530cb01da21a1077c42aa7a83c92b04467000854300402a14d411a82245f05bf002871a84c92b04210842010adbcc9dce150a81942b10b04021504c10b09aa132c6c100acc2b7e 0x107f0aadc90a09429390a18c1da77290ad842d3b07acc187127214432d0b83a13380cb86d50c4241061b81d207e90a4d818ad001f42a82a6927b060e42a470c2331062cc28610b6f4c942937727061a82b3f0b4e41eb1061bc9c028230aad418380acb41cfe074b02b3b2ed1ed0bc764009fc79018b707ae800a80a99c9e418b114283f0acf42d3707abc2c25060dc29357250a0841ec2ab30a7060d82b2b72c3a5062c1fc040b2c42bbd077c03f47ac2b390f70f807ab09bd50ec42c12720f80b1f1ce49a5af83e43eaa0b2c6c10018ad2773b107ff86a5ccdcdc99c3c03901cf90acd800770a40a98c9d418330a306191ca018ad0b5d04b08a09e8b0b2b4a3f30abc58889e41eb5062c833b60629889d4ac394025500c13e70b0d81ab9008989e02882a61273060c4285c9890b5c883f10abbd8809dc1eb3062c17d8ed41d42cab2240aae5fbd9b4dcc2ae50ab8c1ea9082c610aebc29670a4b4fc01cf726d2bc7341499000ab901ea80ace8be4d0ab889903263733a7dc85a049ad9f01cbf62662567a00ed82c660ab89ad836a0c6011ff081cf300c61082812b6068322007fc9c4cac2db92bc7e86bd1fd007f81e82a3926b060a41e5bf8207aac9bc1dd7e02ae71e16b3002b3233f06c0b5e0db8183407cc88841ea00790a8e09a9bf8296c0ae9828ea1fd26f33d0aa901828078062882d69)) (cond (Nat.blt j 45) 0x41e6100ab42aac0a280187f0adf0b8c074a882d230b684af01877063c5db018e12842428610b6e89b02b2d0ad84ee4287b5999829232bd0818ea0cad89e000b6e42b2c3b85429200ad80287a3ba26d0a4901db0002db80acacedd40a3fc2b3f0a1e4ee42beb0b1fdc9d03cbe81e2e3286b438d30068ae41874063b87061cc2b6822814addfc820023f90adf402f62b527d0a1e82df60acc9df418eb6b408be02bfc2720a3c81e2b001d640fa3252ee0b29c0271074d000adc43074d0036f077e8ad498ccd8182733e0a1d8296e0a3b89b81e270a5882c3a6fd2b900ac8186c0ad841db97620dc76480520b3e018b6063982d7627725fefb2190a410a0942aa32600b1d42be107ab01aef7aa3b22b22b1289c828f71852f007890bf84fe421090721b90ac16a82a826a008f4abcac01fb47fe2726a70639ca9c04286fa03b218ca4123c075fc02a90618c2b38076c018be289bc18b7200190c441074a41df70c2bed0b1e4ea41d2a0a1ac2da60abe48d8e97ae5086410018b43e2061802b35076b418bb06184726c0b59428bb0a2fc28e306b941d7b10293f0a1a45ec015040c1eb54109042c2b6bf07aa42cad2673a7002da123500fac29390a4ac2bb70b2ac1d790828b70a2ec6b428bf06b841dab0a6a428650b6808d000b6a82be6073fce8800ac0a9ac9f4183b062d4183a061b02b2f0ab (cond (Nat.blt j 46) 0x429ab075d41ef276b07be1cea18a810798418ac2e400d3d12b92ba0a6dcb94fd4ddc0310382c600acd0cf0b901eef064fc014b0aee4283f070e90e42e390add428b70aefc287f0b7f002190d81088902b300b3a81e01d7b075e800c93e50aedc2c630b1f5ccc1b703b5078fc1e272fe0063e00061003fa55410050b6cc0102db40043690062bb0052bd0042bb0033600020a8880442be50ac8c2abb0a1c420b5d08ec19c2973078ec006c2b1082b7040aec2aba15ccc28b00a0c02baa001acac0d88ea4f0ac84292b0a3fc2ae90af8cedc29790095430044063f81f7a0a0f01d37074b1cd90e5486813ae078bc9f8ce41eab07bb46c81e24001a0ab4cfce98c0abf829280b5cccec18680aad8286c0a3f02b6c0c2b2a0610709c2e3107b8c2063f01f78074f4ed8bc10a0ca01d3507a809f4be41eec0788c02c2ae50a28c1dbb0aad42afd0670a48428a91e8078e818a12a10a68400b5c4ce4a0aad02afc0aef82c7a0662ab14fa8d89a0c29b20a48028a81e70dc730804187f0a5fc9fc1e38077c4aa0ebc00642a933b3a2202afa0a4901d312b30aac8eb018f81bd067d41f742ec739421a041e62077d440060aac028662b10622a73393aa1be0b5cc9f4df41e283373a91418f607dc8af82aac102ba04233b00096423041df407af01e2ffe54219046881e3f079880077c4b90eb4183a2fd 0x400832019c7064a400c1a8bf800de241eb40033ae005066072c8010fec010807cb0010b1c18418250032828f10020a2c80741c823f801c74406059e0abe82afc0b3c0afc1dbb2f4379065b81dfeb86e52b0400830a5880119682b3f0b1b428f7077c90a42b790a0bd0941e8009a07bec0091a0041a6160b9902bea0af902ba00a2a8286e0a38840b9b41da50c84318041df90af845a4cf0fa0bb42b3b37feb8632904ff0fb4f901da80710aec81b82bac00d4c2e610adf428bf0af9c28a70af8420ace42cf3201da40b6c0fb8f981da33ec0a100c5545920c2e600adf028be0af9828a60af806101ca1079d4d8029b007bd42bfa0aff02d2a2ea431510b04196407684fb01fc02924140aef828643ec070fc63eb144081e7333e0b2901ef306ddc19632e800b3d34429330c1f230af8c28a30af8429393e83792e74bb0afe4db858c1f63))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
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
