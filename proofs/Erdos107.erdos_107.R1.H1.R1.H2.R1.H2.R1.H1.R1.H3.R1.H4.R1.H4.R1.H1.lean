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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,false)],[(3294,false)],[(2509,true)],[(1131,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400670cb95380400fd0dc94380400630cb94380401210cb64380400f70dc98280407432e60a01003cc37254a010190cb95280400f70cb64280400ed0dc93280400eb0dc98180400e90dc95180400ef0b643180400e50dc98080400a300fedc50401403fb2d410018003f72d4101e00000cf0403b72c410021000b9680372e541002dc0372e401002d40372a54101400dcb850400b100dc9840400af00dc9820400ad00dc9760400ab00dc9740400ac00c98730400aa00c98710400a800a98750400a600a9873040000009f040372d94101900b98610405c02a6194101700d9761040540325d8c101300c97610404402e5d8c100f00b9761040640361d8c101700c8763040540321d84101300b87610404402a1d84100f06900987650403419c0261d8c100000037c100edc530407c0372550101d00dc95204010021d954100000003c10087653040640261d14101c00ba6460406802e990c101800ba6410405802e590c101400b86410404802dd90c101000b76410403802d9514100c00b654004000000ef0403724d0100000007c100987350401002d90c810000003fc100b64240406802d0c9410180084325040580210c8c101400843210404801d0c9410100074321040380190c94100c0064323040280190c8410080054325040180150c8c1004005432104000000af04010c84c1 0x1009cbf990ca41009c37190ca41009bbe990ca41009b3a990ca41009aaa590ca41009a07826190ca41009987b21d90ca4100993ad50ca410098ae950ca4100982e550ca41008faa550ca41008f2dd50ca41008ebd950ca41008e39950ca41008db5950ca41008d29950ca41008ca5950ca41005b86b7fb72c641005b06afb72e8641005a86a7b72d8641006c07ab261d8641006b87a2a61d86410059068fb72d4641006a879261d94641005805ffb72c8641005f7b718864100483b6d88641005d2a6188641006806ea61d88641007e3f90c8641007dbd90c8641007d3990c8641007ca990c8641007c1950c8641004b05affb72c241004a85a7b72e8241004a059fb72d8241005b86a3261d8241005b069aa61d824100488587b72d4241005a068a61d94241003f84f7b72c8241006fa610c8241006f3990c8241006e9950c8241003d84d7b72c4241004cfb7184241006d3d0c84241006c990c84241005b43f726201005ac3f725e01005a43f725a010059c37261601002b432e616010058c3725d601002a432e5d601004fc37259601004f4372612010028c32e61201004e43725d201001f836e5d201001f432e5d201004ec3fad9201004c437259201001dc32e59201004b437255201001cc32e55201004a437260e01001bc32e60e01004943725ce01001ac32e5ce010048437254e01) (cond (Nat.blt j 3) 0x100ae8be7fb72da4100bdffb729a41009ebfb6e9a4100ad0bcfb72e9a4100ac8bc7b72e1a4100bbffb71da4100ab8bb7b72dda4100bafb729da4100b9bfae5da4100bc3fb21da4100bb8b97b721da4100bb3fae1da4100ba899bb6e1da4100ba3b6a1da4100b9bb2a1da4100b93aea1da4100b88bf3b661da4100b80bebb261da4100af8be36a61da4100af0bdb2a61da4100ae8bd2ea61da41009c0abffb72d64100ab7fb72964100aaffb719641009a8aa7b72d9641008b3b6dd964100a8bb65d964100a83b25d9641009fbae5d9641009f2ea5d964100a9bb61d964100a93b21d964100a8b6a1d964100a832a1d9641009faea1d9641009f0adb661d9641009e8ad3261d9641009e0acae61d9641009d8ac3261d9241009d0abaa61d9241008a89a7b72d524100aaaa61d524100982a6195241009b0a9a61d9524100888987b72d8e41009a0a8aa61d8e4100a82a61d4e41009909fa61d94e41007e88e7fb72ca41007e08dfb72e8a41007d88d7b72d8a41008f09db261d8a41008e89d2a61d8a41007c08bfb72d4a41008d89c261d94a41008afb7190a41009b2a61cca41008c09aa61d8ca4100aa3fa90ca4100a9bae50ca4100a92ea50ca4100a8bb210ca4100a832610ca41009faa610ca41009f3b1d0ca41009ebadd0ca41009e2e9d0ca41009daa5d0ca41009d08d261d0ca41 (cond (Nat.blt j 4) 0x1011d261e952c1011ca1d6592c1011c21e595281011ba61ed8ec1011c6a2d90e81011be9ed90e81011b696d90e81011add6d90e810119261e98ec10118a61e90ec1011821e590e81010fa1e550e8100fe771f98ac1011ea10f58ac100ffa1db2cac1011da10f2cac100de5d32e4a8100ddd1c90f2e4a81011c10f2d8a81011b90f2d4a81011b1d0ee8ac1010aa61ed8ac1011a290ed8ac10119a10ed8ac101191d0ed8ac10118950ed8ac10118250ed4ac1010f90ee98a8101086a2d90a8100ffe9ed90a8100ff696d90a8100fedd6d90a8100fe54ed90a8100fca61e98ac1010c250e98ac1010ba10e98ac1010b1d0e98ac1010a990e98ac1010a150e98ac101099d0e94ac1010910ea58a8101089d0e58ac10108150e58ac100e90efa1da54ac100ef21d254ac100eea1ce54ac100fe210e54ac100fd9d0e54ac100fd190e54ac100fc950e18ac100fc10e1d4a8100fb950dd8ac100fb10dd8ca8100fa90cad86c100eb60ad9068100eadcad9068100f910ca986c100e8a61e886c100e821e58c68100dfa1e54c68100df21e50c68100dea1e58868100de21e54868100dda1e50868100ed10c9d86c100ec90c9946c100ec10c9886c100cd21db2c2c100eb10cad82c100daa1e54c28100da21e58828100e990c9d82c100e910c9942c100e890c9842c100af8bf7fb72ea4100af0befb72e9e41 0x1016a2636e9e810169a632e9e810148b72ff9ac1015a168a61ff9ac1014f7b73edac1014e365fb1ac1014e772badac1014d365fadac1014cb25fadac1014f361fadac1014eb21fadac1013c14bf72fa9ac1014b771fa9ac1014a365fa9ac10149b25fa9ac1014c361fa9ac1014bb21fa9ac10129f2fae9a81014a959261f6dac1014a158a61f69ac10149a1f6a5a8101492a1f2dac1014894f261f2dac1013ca632e9a81013ca5f2e9a81013f21f2e9a81011e53ea1f2e5a81013e14ca61ee9ac1013d94c261e9dac1012b372ff96c1013ca1dbf96c10139fb73ed6c101397b73d96c10129372fd96c10138772bad6c1012812ff72f996c1012f773ae9681012ef73ae1681012e773a99681013821db656c1012fa1db2d6c1010ee1b2e5681010e5db2e5681012e21dae56c1013c261ed96c1012d21daa56c1013b261e996c1011a372fd92c10119929772f992c10128f72b992c10109b6eb992c1010936df992c1011f7717992c1011ef73add281013851e773ad9281012ff67ad9281012f763ad9281012ef23ad9281012e6176d928100fde1f2e5281012d6a32d9281012ce9f2d9281012c65f2d9281012be1f2d9281012b6972d9281012ae572d9281012a6172d92810129dd72d928101295972d92810128d1fa61ed92c101286a16d92c1011fe9d6d92c1011f6996d92c1011da61e992c1))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x108742080690ad82c122824df0a50b301e4480ce81e8c88899389698ca01c91908da9cad82c147f990824107316898ca43a060f290a81601c001cc80414b90ca730804780056d5694b90ed00ecb6304dd000001bc12c3faea60100feb65041b83d4cbc1bcbdceb52e4a5a42f14b757b2fd2cc1ff0700f32ef07f1fb0674393af47d00ca74204c343f71d2012bd009843404d390c5d82c13819c260c4201a72b61b060f1c86810631e23405614ad3690660ed3270672ef0e13a54b100cb962055ecba12b95c8bd03f72120100cb842047d01943a0b901d07c1c3a44720626ca0ca7438066329d2812b20f98438042610c6010983208041cd0dd8868169bba7e62b058fe621090405354a35672e90fdc85805280cf190e02fa68b89885ca73a05a0bd2b90690b33230ff000005f050885c0cfa9d2d86c17021d042012801950cc10875438045c0329d4e0198ca75a043e614e010985318041914dd90681fe64109040527473385942c4ab5d0a736ba74b62b0421d0860140cb4a0b12eb2cacc998ca73a046d91c94d8ae03f720e015f142be64210904260c86010872108060f29ca81eba72190404fd469325000003f042a0b883f72a6012a900cb98204290a81007a332168eba7329045ad79421cc82010ca7428050dee9f992c1014bb72ffaac1015afb73eeac1016b263fade810159f73ae9e81 0x14353ed1350ec2af26b1e906d06a0873218069ced8ac195ca73a0430ef23c1060a00ed1cc98907f2b428b1b498cb54a04c2c0308ea9d6d8ac100875400421d5020107b087521804c8002615101fe65409041dd486d82c10dc8438046a82610860184cb52a04068254c86010730e00ca7548043729d6010722f80730985438054dd90a812429840e30730740e442e90842410763217290a811bc002a61729d2813c90954318054e1c868107e09531080400ca72180418dc86d82c100dc8540437214e010dc5438055329ca81538742a069d2dcac1421760b065729d28109542180404fe321760b04894329cca0100d5b10b81313a117d3f52633b90b60a00e94a11ef5e13653bd4a30b206f93ca72a065729ca81093210804254842014b92f52bf0a00711ef07d502842881f94a1d0681527641a054c9d06c10dc8528042882614ca0117c85cb43a0400968005a55a14f54f34f10665b70ac3ad1255e03391e312f0aa6da4b747532d0fdc82804ca8da84c0032e08810b90a933106369b5c1cce074a41b60b04c98ca72a044098210804ad20b290681078175015f93b16c0cc81ad3a8e9828c4a8d90290cb0885ca72a042906ec49cc8c2cc3f4f85107807936d16906c4b165421090421d50a011bd0ca7528041bd485d82c109852180405735774e307e1212fd0ad2c02e9d1410f64a81b43ba071) (cond (Nat.blt j 8) 0x10032dd520198cb75a04eec39401d4d031b11626e252a16346a62a62823622c4324f006a00ba62304de406aa4b44b200cb9840589dac432e1d2013ac0dc8748049c49ad44f101a99db0021d0c01008743205cf9c9cb8802610c414ff5e15213a70feb988053e1aa819c69d1e8ab000001fc17214ed4bf00cb9740403721d0107106500cba9504194c82010cb743804371d0e014f572c00b764404031d91010dc84180401d90d8100b7653048f81d8c820146500b952307ae548241eb9521907ae54ca416314bb436521a058a0f894901d0c42010dc864805d005310107b218ca410086312042a18c601ec95109043720c601a86cb5b04032a0c811baea0ca41eba95290432ea120184a951a0400bddcfebaa043faea2010dca87805188066506e0fec988044ac5850c96f1281d149888f03fb21e010dc4318047f89b0b91290b00b952104cfc047c5f812713d5723b00032100050b56dd28c32d952016f5728eb6fe5b07fad8ca414432d8c601316520a07b25482413393375b90874318049883721c2010dc871804e88dcb25b94ac1fe52109040000004f049b87e8046d5e96a70fc0875318044b42f83dd299aec01950dc14ebc9eb65a06e9f996c10bcfeb620907fad88641531620b0550d886c108431080405ff07b62f12653346542b4273e117f3b323d1240fec958043fb24e0152f4ed461 (cond (Nat.blt j 9) 0x14c1905f0c54cb62a04775cb74a050f8c17600dc7540773fad681dc7fe6b06d5398ac11f7007e81e945ef12700699cf96c1ab9dbd2d81959f15901a16e8f6ba5fe4727f45726601f94b023698ba64a0550a83f52cfe5b9cab9ea74a045c82150860154ba62a0432d50e014335e73ba9fd96c1005fdcdd6a5a9dda12bde67553d0615b321acd7dd1ad5ac7431682150c6010651ebeb621090420c84201983a62b0532c32e9920122a005e58cd1cdcc568da85d892a5866f5376d6b6616992c1008543604214c82011e900a654504ba43cd9e55841a2629d528106b5bceb75329043cc3c0553922300ba62007fa988241fea6219043cc6f43d4027714f8c7203c86f03d0016e1f71e152c403b1c995e19c90886a06a54e99e0ea95d0e894d803ae9d41dcfeb7a054c832e9d2012733bfeba632907ae988241eba6219066298c681386d02150c2010eb3f8eb63109043a0371d520175cb63a04380026698cb74a054a4df401e96f856a6646f64786687294704fe0076430056dd0ac5e45e9be52854ac6c980b984380432610e0109843080402610c8117a1a61a52694a123f437620a046f869c7e07b91903857c16ba98ad82c156753f1f30cba8380432ea160100e654506572dd2810b50095436060e9d4a810ec853a62b043ee172dd2811edd798ac1b75e64b045f801d50c81435210a05d4ad86c1 0x11c3fadca01b75e43b0400ba643805d6e992816af0cb75280432dd4e01ea7f64b054c9d86c10ac4fffea61090654a986c1752a61b05daae7a9d68100bc0bb0ba8bd1bd9da8ee83fb21601975a64b06a5d50a410dc752804ed01d802150901a97521904d085210804077832227f7a06ec267060ac01d50d81389a81d50c601366fea6549041f4afdcfdcd61f2d9681643a21b059f43721ce01138075321805784fbea614ca41073210804e946d299084241fea210905f9ce9403b21541066c54ea2b046c4076a23957e2f40e20cb865805ee13d43b9af506fb060f59d58c589cce5bdc021d5101b9ea65a044e059c1d1d2e98a810682620671eb007849a82e87ec7f1ded48c2ea10e0100a9847055f56ad9e5ddc8c9ba57a52e4285b9db8c4f5ea13bc2801f9cc5ad44a003b25d412b25e25f200cb746041a4198cc419c1a01c03fadd20178c27818be854e626c5c2e9882010a206c0760cb4308050ed8868146b13e0b013c067136006e09848ad5d81e84dbf994ca412f576f5e16bf7a04e70766ad6bb2ab5eb06000a985505ba9ca18b928818241f01f15a26702be0b098a621a05b429953a62b05906a6f01a22233803b255414519715398ac1485f0b2401b17695bb6b977a4e10706a756f0735e569b95ad5dd98a51f5ffc891fa15f59ac032d95010cb62080432d8860124ad81994422)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x12be060f5795b342fc18765b30a1585d71d7992c11360e533c1eb01abc5ec18ac46b1f62f4639060ed78cb0bd061d16c46a85ac5a99b5be560a1753b62b0500feb75804cb8b7b332317717583a742a04be615298ac1b74e62b07add08641065054210804ba40279063ac18a44630c87438041867060c01fddc87b4bad8c018325ba00cba84042cc186a5a766337b43542b7ab76d859743a06629d0e8111a8f990c42417200ec7dc21e244b440faeba7429043e0bccbd802723210cba758044180214c901603edcf95b81f3ae98424107206c078161124009b81b0371d4e0113f1220191241255565c000cba64043c5eb99f802697ed0a92f22bc6215fb060845895cd5acbe4ddc2e9d0e012f316476016b7f41b10a40dc865804183a060e15dc1d17f43721d601372061d41ac1d82e994a01509fea6409059e3fa990a41521640b0616590e811f24ab7c7f8972d321640b07a9bd0ec10ba63280407e136b1395f30cb875804abd7d01e0182f56c1657340a76280ba642805687ba64a0438d67281af0e460214c8601143a43a90c5882c1537621a04214c4201001d1d4e98ac10a12b4772f6421090574807b62a50620ba65380579d7a4cfc4b41b4182456172907c1347675e35fd6a90762108043851f82da61698ac12b40b46c20b8242e40fea641907a9bf92c1532641b04895395acc21d4ca01 0x1008753405ef8e965ce98ac1060bc2bd5bc32e9520100eba5505cc65f2d52817a40c875480418e22fd6ab062b58d41f44bc18e66231fc7fd0609c8f05e44d85e0bf05dc25d08601107f1d32d8a81c74e62b04eb0cfc02ef1671a433e07400bb890a612e328329377361063dc2945d432e996013fb3f73f30a365cba4a04183a060c1ce07bc187877a0fb0f90ff0fedcfea6a05afc037195011202b4121eba2109041d50860154cba2a04007e36f67c08fc0fb0284187200b94db99ec494ce19f4bfcc80187f62707d06f121062e17d47b86bc6b832ea0a0162e0feca98059d5abdcec187b063b92b43a9ef580609e16990e8198a643a05aa4df5fd46ecdec99c5d529d30a75328042f88f5eeb7540907add50641eb7542904817add0824140c550828183a621a04bec072629d0a8133c32424c95042812bc3341c04a0eca742907b29d06412e43292e733183a642a0662990a8182a641a04cd4ad8c85502c100abdf8dfccdad2a469c694ca8ab1307926c0af3330d22bfca7e64b04b8404932fc5002ac3350619018b70b37a62e62e7061997b81905d83b0192016350da1ae8a1261698ec185a743a05e80ce4d9002a944d95add0859c5bf418b44731fe2fc6610618d7ad30e5061f16e46c99d490712a653f0feb43805d72d0e8100eb74105500ea74205100eba7705ee05d85f0032c2f663b2bd) (cond (Nat.blt j 13) 0x419676f16ef23f266063bc76bf2f8065d0186b592b430087431057b05d49cd2a9cc0006394d8419c196523a6ef23d14197218b6b5062bdffdbb418ed2f6512ac181506294aa9aec18f36fb065e83fad520126373026a4832a62a46e84f00633584f62752aa3f21394ac12f62b84710019370638819626ec23a0cb843804196e00b86440466b0062a9fe9006281ba018e82f126026372c701802a5886011182cac03903e1d0e0126f46646eb96e52b04ac8033800b865305aac187b00eba85052402a1886010a8431804cb86e52b049a0ab3ad4842414642e900192a448d554a387a964a049c56f00064a018b3061f5fb4193300c8644051e0d421650b0418716bb2302312347a93418370065210046c2e548424184cb62a05a5b60a8421804ea401d08481060d802a191014b74bd0c8721804826aeba86590490cba878061ea58a810018fb06299df818665f06b022567e060a9ab818ae2262296f2009765304194842011a51362335ac5a25aa5a6060b83c44cfae5886414b50a8743805a9899079faea5964183a962a0402fb1f43a433536e062d4cd9acd8f44ec2cc2947904dc18ee62b587c8e064989d5394dc89c021d0c2017e076227e4381b357214673608ff8ed0a99db8ed86b89e8ce4d987a07ac7bcda47b802f93a236c50c2733707614373333341390649138c9b89f46c818b1127 (cond (Nat.blt j 14) 0x497f26e4427062b06dc0250e1089d9c196706d0659419632f9062cc3fb25e01064e818a47b81681693251e12ac76e76432852266c5ac578c8eba6a05fe403fae941feba219056b46ede8c6e11e7257a92c1063b818e6060e06f86fe54ee8ac1372c8eb95a040064ac195dddd85cd5ccc19e0062a419332f072100cb9760419381ca84186862e7b22af2b0066ecac4ac8ad0ad53c8ad9be88feb95290418e953b062d5ef4bbcbe7b25486412bb7a2c8eb96a04ae0ac019b22b9062bcbdbb258ca41849631a040065e4192472c2e9064b1cb89f1ce819b97707fc060f828019a478190cd419b106507306a4ea6f400b95430418ed0638c18af66d24ba4bd86cb21bad6c100feb5504400b652007fad486412e32b000aad89988198818a81b0181b8bcf23ae5281663c94e52b056e018b8001970063ecdddc8cb81bc41929061ed42a17f3065edc949cdb066a1c0616eb062ed99418af27b27e6f5767060d41dd56f94a34bf4a152d0fec8380419a5feb96590418317ef4a7008743604ba41ec1dc18a000eba95050c5942c12a76fa6f80eba8380421cc42010feca880491f4436210a060f2d8a812efec962190698ad46c107083ca62a07b2a5964142d0dca978040062d5b2e03e72bf077739621a05886d42c10018e8065a1bc89808065d5bc018f02f95d2b835ee1772754ac7320018e723c069 0x4626297ba64a05d2e98e812b109743080550d882c1001887129676001dd29948418f3065841bd3d418312a6064c51c01a3422e065ad4a419e872d0bb474396ecc1fb98a753a046c07cc7e17881812cbfae95241feba60907fae98641feba6290432e94e0127d754a62b054ca986c127a2731e3421a60b05c0cba4280406c1b11ed1941a290642234690097541049889c53d418e7064d53a4182527a2740649662950e810648018f07f227a7280610ae4bc42c3a5339064f948018687c39c98db3c7c05c723add6812ba988424143d1bbc9ea75a0463bd0fca54b62b049ae9d398ac1c8eba5a04e2a0feba769040693d019b36f806247106288298ed86d832dd0a0120026b0842108060e550a81542761b0405a02c18f2711ad39818e27e4062e01926512e9fd89ac9b12b8cac1928064c01a384ee066b5bc8183a0a01aa26d062c1ab8186cea6321905afc7b4babadfd92c13727add68175ba63a04acc032e994100ba61306629d4a811e46775a10cba438051c3aebd92c1008491852f018b87ba062b818fc292c1fb0984989bc094a422342b067bc7a419700767fa57242f23b0648818f41bf009753204685cb62a0654ed8ac117d2600628dacc787fad84241952b61b040310eddf81c0ccccd05ec5f05f400dba4b43a4b50629c18f54a97e523a0dc8548047ed08c19e71e1065a01b818e2))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x419640be4eda9842190402150981066c1006190bb019382ad3ab066a02d17e019a656e068b5dc81a31062e819fa12007c1ab4725f43099c1876269064f14a8f909064c018ec26e0a31898029098819ac2ed26476000ea613049882b803ad84010b500ba6110403ae85010019a10639d4948e42843c9eba7a0588919d2d0cc46f42a4b9dce800a30630a26f7014f8196e0b44e3067c82b17c11a84065f8e8c1a2923f061b898419345ee839742a043dc19a71d484eed7dc1939060ec523f5f52e32212be539742a041c4898197407a2341b907c747b17f93b8281f0660650019a51430e20b14e053b064b4a88e812a81a6e0a92680f54614aea954209050fc18e606598aeced43a8ee00539065a429d7ac2bd2f92a01a6c266065e419a376d060843ccf52d521061a4b84295906ab5b9c18e5061ed03911801d508414b443d006421304ae0ed4ae60e5d4a8132c97ba65a0400a27680aa4b9534064c018323e553c067edd81ff146e23270ee4a3061d8721de85b819744fc46c060f8becaf729f996c1078064fc197d06a94e80de01a662601723ae9e810e9d6d8ec13a9012ad9a11d0007d7630a54b452f064ac182d3e0537067d9cedfdcf6bd3220e947e061c7adfd96c1c8eb74a041e7ae7d96c100edc80041a3e2380d875480763ae5e81065a53f41839065cc1a7b07aebaf65b07fa98ca41 0x5ba819ba5234ed7e07c9066b9ad8c80898bfd3e528d3e80067f43cd48855674ec4ef062b598c01950d41062f8192806bc018601360ed0750d69948c197a3e1061e823283293fb3fc3fd0169419791019ad4ea2fd6e72fc066dd28064f72b601e80dc0685bb800e75a106981e95eb43bd3f93a01aac1335792a662b065d4196b3be061dc02a611412bf429313d0936b3214eba7cb65a0418b9062fc18b506a0668c40c5a8b9868c2bc299b8c19b3c9eb74a05ab819cac4df14a01bc1d4012f066fc1ae75753ba0eb4fa4e406aa019672bc0e32a2193a018b306684fc0f88f8c18bdc9ea65a0419702fd57c068ede80d9c1872709d98b0be8806bb88e019e80cb653804fc0fc453f33f43f2ea6310904faccb02c6e9d4ca4132a07652301827262810ba83993d55c0196c061b8bd8ed419a00679019b00be578068dddf01a3b060e01a2412a6fe27162a2742ef0628019665340cfb42ee629882812690701ff267631074521003913cd2f41aa12bb060d9bf0ba95b8197e07b06888ecc2f01a3926f589c189822e87a2065a8186c3ff57a1281612bd2be07f0a643407d5aa0752e90a21fa0ae01526f6250f456d3b20e34f24bc06a802ec9e819b7575068d1de418e10648c1a211275c6a974219050d8196c5303ea0fc2ed063e1cd12fcdc4299d0ad86c10854208042cd09d8428101026a620568) (cond (Nat.blt j 18) 0x4acd172d2742ab4686b12762ae33c2ad012d81a3a1287ee069804c14fd79019ae2a81cc85584ffd7815981896917881aa17e6061a01874064b85d0accad057a22b63bf10b8949d8c6814affea631904aa0a2af33f064f9ec83d4ad43d8ad819fe0019a1065fcab89d49c09d89d004b2068d84916f81a7d7e22b07ea068f04b14ed78019aa2a40c19e83382fd53d3fb5bc562796801864061c073370b0209e91bcbfc9c019ee33b0f43300eb012c448dfa41a3b12b53a5bf066a4a8c32e14a0106798cd9c57e5235ba5602e02a03149d6f01a7b7e006188186e00f65350403d951411c032dd5012aa2ab32d32c101d8c86013310aa85ba63a049cd1a09a49e4cd0ca404aa0fc5b453a595e04914cc183c064d0a949f9290ad81976f632109049ac9b004a85b6066f84894c4cb945764fb0fa5b25382b827826410a91d6e98a816fd2644386a126627e32cf6532190404a5455cc3dc3fd4b93e0ffd7e56bcad54d404a4415815c8186c063e0193a0fe52d068f9fb8789f916d01a3c4f74be16206bf81afc4fa065a81934063b018ea063c1b8889418b85e207b5f81ad42166e5313003b2e84157d28df46b5bcc19bb24fb14f50a50bded41d402610d810dca84804372a0e014ec6f236e3654eb00b752504dd108d950c42413724bf4ed46583a721a0729f98ac1003d52d43aea5201181862574374 (cond (Nat.blt j 19) 0x198a520a044b767ae9681a52b61b0404f21645fe06af418222f016c52c4dff032ea4e0107d062e4fad6b41965060a55e81aab060ec8bc1831621062f442be1ca84dd93a0ddc1a254773e70608c93e02754ba2783e10abfe64219064e9d0a81262013b81e818aa3c02e98cc17f706be16a418b513f5f906ae1ff459d5d81aa7060dc8ac182d5fd2b54a626300954340419e2060c96991c91cdff8ee0472822b263063e88fc04eb13d5f706ad9fecba45955d01dc18b330f95ce5495fd4a06bd9ad569c193f06684182306a941835229060ad7ec187d062dc19a51a93382b80689c9ec48c94a7098520805289ff030dca85804ee004e80745a4065f84e97d01ab37f8060805895c41aa2060c88981828062d019a24b10ca85380402614d015616aa531760b04abe172dca811745255334ab068069006844f55b17cc47ed06f062acef44d57bc1aae7f32e12b02730fb4fd0cba95804cbc19fe06bb4ee8dac19f642b0f3c9eba5a0448c3d83e8cfc04e0714dc4c97b01b018a800b9623056b41aaa7ef7f7069a44e55a01871061f418ab5325ed5e9066dd5bcbbc2e99420120db8dbc01948041859620a04ab421d482010cb85080483c2e0018c80c13cd9022b72a34762a42772b43622a233c00ad1c889d804b70635a513156052a1295e15672e72a72735e5067b5352e33d1d7c4cdccd82 0x59981dc18605f04bc061a02dc372a0a012002e9d5c10e0066a02c16add52d86c1067a5d52d82c106cf57b818fe06e9001d9080177927172b0dca52804c9f297992c127a277001bc183806ce46818e81af9060f86a16dc1ae8061e09b0186e63e06380caccb0306e81d6990a8127c4ea2bd069cd2cd094183f52a06526c014b05f98e01af7060f0ca46995981b41836702e019e2301b375e8061916d41ae6061d89a8186c63c063e0f34af0b4b2424422060f85064853a60b049aa14a982c100532000419375257fd6a1527014a02d01ae417a63406bcc18383251a25b10668149d84281067c4c9578c197b066f4183f06ac418712650678432e14e014ef852b60b054894ca153186c13f43245300054210042f53e94549d801e017c5ab632063060b05d18b81aed060c8bfc2b819b800ba603044752a60b04ac04e14e9f952a60b041a690639cfe41b2a065dc1a33067d51a04c08fce94ea0585f13437d1383a47eb066a50a058004fe17062a06ba4182e2fc0aa062e9f48182806ca56e819721785a7065d8d06df1fa8bf8f42767c0b808fd89d01a32108f819ec005dd6981ab70619c8ec183d62d067cd45b74a3060bc9c1585a742a0400053206045b18981ae5060a8bdc5d14d0182464298196e13f5a362a1b8069d0aac2614c2013253f198db75a04becbe81a700fed98804a9c36548201))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x51b03fb6a60146a3a2062d10ec36a152017e7a85b62b052d800d1a802dd9541060917ec193e001af5476062841b3a00206bb001e95f8064ec7859ec1b3a061fc2060843b119800ea0fa064d819e21e85f706c988b17942bc1b79061e11a0dd41a68061141ab406a881a644b72ae3f436008fccde819f84631341b4133734015b479d7d818b72ab0f9064d43a5790180f7a9101aa12f96290ae06de0ab4197b2e006c94dd01a674b63b02ec541a633f63eb06accaf01a2306d061dc8ac1a3b421b60b04ce85e41fdd4ed0ac11795e32ff1b3731621003d819320e65e174c7a6066f98068819482ac187406dd47917cc1b24062d0aa018aa67a6244f0061f160eb28fcc49421504201742b60b05d06d82c114a9dd84e33e98a542a060e950a8182a541a057a15a4ad405631bd5ec06bf418ad2a10628d9cc18750e43c3bd7fc19712b62ef2ac2e682a741a0579959c1a30015846ed7a81afb062ac9fc18a16710a2061ad7ed39c187307950e0ed064a46cc187906bac032e1c810bc5b700b75450402e1d1c17780ca843805de57e53e402a150410c196a38abc52b3a53b62b054e0053a146d178c1af4062909e0187a66a07b061917d1380186c0bb3470e6064882d96c5d52d8ac143306d917d49e5ccdcc52d837294e01280399094106856a2be27d5a657827e014d86c16fc1af0062809d01876 0x6a4ad46c10d87438060f6a4a81065cc1c80065f03f0196a065f81b7e0feda38043fb6a201a3d972a040372a001065c9df8bc42a10c201061ad0dc8428106bd25cad46c1001f019740f406be81bee734065d819ba1c824a0642cc35cf0e06ac81a68069910952b10b05052700652020520a76208052a76d95b053001dc1d8196f0ef06bd41be9067f4197106dc53f1cbc19b52e6070e41a6b0619c9e3fb254a41ba9521907b6548641fc952190654ac86c1952b51b053c03ea5520173072400fca97041a3b068dc98c3fb61e010fca8780618f2cac17e2d8eb54a053dd2dc3610c2010da86380419e37e1daec98a0429d0c2010feda78069f7212810018c1fc19f0067d90dd6a418b462506da8197e063f818fa77e06fa419fa067e019fe52c3a30cba948046b002a5504106b817ba7f65b05106cf41ae3435983a52b052a0197653013c6781ae9d486414a12b4066d419b70dca748041ab063e97cb65a042d4365d520167001b0ef53aa52b10b041a70952cb1b0694b2c6c10eca548043729520100feca5058d50d02b43fb60e01d9ea65a060f654a81001b236bd62a6a3067cc19670628def5ed54b4a52b624060bf69f996c15e00d98438064f69ca81063803fb64e010019be067066e1d994a4187c063982a818e206cd109e4e9d4a81069e43ed9f402e9c9c1067b01960061f002e98841) (cond (Nat.blt j 23) 0x1068f1cc01af4a62b61b04ae018a906a85381be01baf6376b5554694f58853c62b06a0ed8ac1743b61b054bc036a0c8153b00dc8360436550e0109543080767b216810f100dc930064f6a0a8163e93cb72a06a0ad86c1feca7690402dc84c166a438210a043b2a0e0106b840261090122a132cac1003c0b118a54c0006f8c3bdd8c1a2706acdba97ed4d6616d8ac153346a0019a50e84e61c00ec53d0da84380559036a14e01524626a84b62b047cd4e10868100eee14e986c13bd0d98538047bc19791670bbda7e64b042e400e4067fd0908070f81be106d9c1b2913d4b94bc52d0d85438053b419fa5b4d8eb65a05f95bdc2c0365d0e0183d972a053d819298ac42c1972cb1b041af5001c37069f0193073006d812ca98b2c6c1fba621904372992016bb002e10f81c7c067f83101a600b60776b1070b019f8066d0ca41bb453f772069a01b38081a78065d8289dc018ae43b001c200b70b8071ec19fd0cb76380402e9d9c10b30746ae070a41a3d066c41bb153c76f06997fadd96414b8533065e019b206c9819f432557f070f419260cba9880419a13234390a321080400c840814a674fc98062b418a7062a41b2f2b24342ad7697b7069ee58ad46c1a73b51b04edaeb98a0436a192010da8738041bf106693b69d96412ab0da730804bffb6a596410da97380436a5d201739210a0418a0 (cond (Nat.blt j 24) 0x530c5328541a042bc6bd6dc07e4061e81c6e070981d10a4c981872ba7f64b056d19e847711e9005b81974074f01b362fc4e84ea73106db99e819aa5e77ee068981c7806dd019e2169067f01998192f83654ca010d3071ac1c231e7323d9eb75a056c4016b16d06fbc8516c5cd1b826369d6811a80750a71720c5e45d0016916b7e94b77312be3469c1d060a61710eca82805af45dc5c801670738818a106cbc19a3460067bd6e19b1ca81b6763172e061f5781f9c19ff071c55800321504106eb018367ba06db01b2a066e8bec196c161932a61b04b067cc1c25009832605ae49854a61b0418770eba82804d8a0ca986c16fd2819f530d95cb43a040254c9816a7852a61b05aa9ab1aad2b8fe0369d4e0116707a16c004f16b41c9ec01b200658a632d0e815b4074a499419af06d8419ad0da8518041c55d19daa12d86c12c6443660ca01a8cb43a0419eb1bf0fed9580419b800dc950059e4013406be01b3a5ad328741a04020c85416f613c318410a06569d0e816640254e986c10085311054e1d0681095320806a0ed86c11340da832804ca104281001bfb677127129073ac1a6d0720730728819790532108059b53ec1d81bc01950c810543108057bc1cab5ee070b81c2c0698019e0066f1e90183e6eb4651a41b3060e91ec3f01b6e070a819ac066a81a43fc19b20626ff778070c01ae8 0x4dd9eb65a045dc5bc5e45b81bfc06c88ffcbe97b03ac5c81be001bddda81b6306b8d3a01caf06da41a21067dde9dd4ee86c12205a77ec7e81761750d97538045d8b9654ae86c106ff17a01afe3fb01bcdd981d2a5247f7071fc1be95286bc062bc1c27579072841abf4e4072ac3896b9da80361d501062c047fc06d9019f27a21fc5a37e27e87e44a6171a9753290438c1bed06fae5cae86c1062904943840762074981ca7073e82f53d81be9005fc1b627f206f901bee071f01b6607299d84b075b01b7806df01b7e066e8ab15e95dcab41862313e9d953d418ac06fa018a20bf1855752b4d9eba7a05e8c7dd3d92841b7f4f04ed578067afee984241a61cb0b05df438c06ea17a06de01b3e7ee071e01b3c067d019ea77a193987d13a1ef13a93ad5d419e8005e45e81b73066d57c8ca803ae9c0106cf1fb01c760ba7538051dc3fa9d6014e606ce019e657100ba610047bc19e34e67b7005d1b905d41d3806ae82fc19e60e0073bc1b819b206db819b406dc01b60060e8aa81b6a76d6fe737071f01b3c1f422363e06dd019b073b062a93ac1bbe3802150d01081b377e7061dc1c7106fdc2d0ba11bd38c1875155b99f819e17753301ed7a9005cdb885c81d6006ce9cd41b7263c739320060e019e42a8313b13b81c7a073b53a41bbc066b97acc8c18a8073e4c9c197827c393901c2c))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x1062fc1c6756c0628418ef06ecc1b2746016613a06ae5cea58a811b716016683d942a0458ea52d4ac1439210a0436a50e01001abf072fe572d8a8193cb62a04f9419b7066ec1d6c00dc8300558c1878063981a7e13d1af06ac001e072f072c86fc1b01da306c944a9e881cf00739c1ba706bec1b65520070f41c3b073d951e58ad86c1301dac06ee01bbc06ef819fa5ba63706288dbcba1e954d41c2a101a38068b9ef8183c52a32d481c2652c0ff859742a052e08dd5e14b54e5ffc1c96e03841a2b95ba64a054b41c7852e01cac6f06f418a1067841ce377e06eed6dc187f7a2532070965f2d0e8106e8819f606bd93ec02d885414b90cba73805f896bc1cb606ff8bb9888db5ef93e9cca986c16315330d9732807b1fd92c1528643b1d4a0122e063881a28002b96a14e41af70c27bd201caf53601c881ca606bb93cc1a2c7b2060c1eb41c38072b96a14d56cd07f0001ca45a60ac06bb53c81ba57741af06db419af0668528818750087546041c320c87538059f0361d4e010c1a28060b0036e6081070cc75a301ed81826070c17d968801ab1ac072f01b310709c1ce206b9d3b1db81d32072cd8075bc1af10f606dbdffc1ca90729c1c2f06fec1bf106bf5598e0a65a00fb5315305a14e66a006bbd4b94b018b1246a6a550c641066b01c2c070a8bd44060903bd7d16cc8919f363ae9e81 0x1a62cb0b068872c2c111d4e886c1753cb2b055958dd58c1a2c5fd01bd94b5bf019376fe7f06fd001c2a54561595b060e03b5d4e0175dc62a0407e8076b01a79061e41c75072a41a750709d4958881a277371818277300649d485f898872c2c153b7ed9681060cc3b550e0154dc62a0404bee9d0a413d3edef0006e981a72061c81cfa6a5074fc1a7c072d130778001d509817ed4b6064accec18ff52128d53a3dca1ffc0069b0187606ae818b47f57bf6e6441ba4069c01870073e1a8c1d3d069e8192206ff81a3e076f8019509c10dbf01c39071ac19f35f5533067b41cb166575cb62a0589d3f978019fc5377344fa5be5e87385384b3063f02b1c95ff007bc6e3076801a6d061b41caf069a41bfb775006521307d9484241521cb0b04361d4a013ab56eba6210904187c074c4bc8192276e7bb76d066f1f911bdd3714a81ba52109043fb62109051c59ac19bb5f71b61b37f30003ee9941ed7fb6b05fc03b5d0e011b2066dc006dd0e7e56b7075801bb806cb01ae80e8068a90f41ce8572673062981b7c071b0206eb01aaa1b60629019e256f001d34072fc7ac7b0d7e4076bc1b3113666a06abc1e18fc02ea5dc1071881bb6068a1cc56fd5c1ad43981d3e06dc81ae6073999c418a406de81c6a21985306ac0036e9c0106ca50e81d7206b8d0e45d469898d4a85c1aec19e5066fc19e3) (cond (Nat.blt j 28) 0x1063ac1d736fe22e076e01b35061c01deb06edc192f6fc6e506fcdbf5ce9c89c9436dcbaa572cac1064e0006b9478c186e075b4187776ca95a07eea54a41001ae6063981ce2075b81ae206cc01c740a7078d01a6e069a81cf0073b9dddc57d5f56e0067906077b41aea73c2019ac0dba9880419b14b8292d52e41971101d69061cc032a5881fba965904049c94d4af0002ea59c14f01ba070a0182f001abf062fc1d6755cc81aa36b9065f43721ca01575069981ce6073a01cba069881cea073b01aba06ca01c6c07f078b01de57340669002995001066a53925972c2c100c9651041d92ac1b291ee588424106307600fb965041dcc0619c3b610e012213718a81a96cb5b052a92c019626f900183a076d41d81c6306c065cc1cbd06bfc1b7506fa41a7796ca52a065b2d4a8106bffed4842410dca9880403ee55410638aa5b2cac1edfb98a051ec3b6192016f086dc52a05b991d0006c071d41aab062ac1ca70098541041a2e63056e068a01bbe074c9af41d7706ad01cf806a981af406da81c38077e018ee062c0193c069e0182f076c5fe5c91c009654305bfdd7360d95218040365950107599800ba62705577062038b5ee105e81834fba210907ee9882412061d5ad8f55a41a3262301bf41901c6d06a8c18a3071fc1a27629567068841bb7074adad81d7006ab41b63070c403298941 (cond (Nat.blt j 29) 0x10a74218041a7e6f84fd065881867072d92d80070c41afd063f41da5073bdcc01dea1c2070ec1c396640659418a2001afc1819b2077d81af8072a82f41e6a1a47e2773078bc1db9070b8506798196c6276a400ba651058a58b81f14c14c41dc18a9edfba5a0553728a810a4001af8063e01cea1a076f63f06f802066b81d30070b01da072b077941b2206bd01ca60b9073896bc186b063f819b2077fd6a19f44c99dd6f19842c56f96fd6f41d41e018a61ec001c2b06bdc18f7075fdca81de406c841cf306bcc1bb70b806e074941d234644a572e8a81183853a01e6e1c82c186506ef81bf4078a5dc0a6f0061c818fc62307e1018a406be01ca57298a8100a6213041c41e01d81dd6edab56e41aa2673001d210b4393941af32018620789818f3075ec76ed6207a006bbc18f9077e81bbb073fc2f8310186f07b76d073bc1bf1079ac1c27726077801afd075841bb30728479c206a85ab0fa81d81dbc07863b077073001aee06bc818f2075e8719bb018f8077e47982cc1bba073f8d0bd0095424041cff4e3005421304186c078060fc1e235fd06ec01cec06743d079a214f2cac10708dc881dbc06be41c7d17f7ad0618a57728a81066a0fd41bd5f81b81c16cd6d40060f018ed073a41901d750ea065fc193d5fc070d419eb001cf8071e87952cb0b041cf90ac4bd078ec1bab06ffc1aeb 0x41e3e73e761071c81be607799dc61b2e968107ab41c2f23476806eb41bb75390610fe0749d05267be0d84318054c819e8078b49ac9a48f8e06b901aba07599390b073d01c2600ba523048067b5391eb1f801ab14f46ed00da744049829ced4ac10da4318048f0369cc60106abcc5d88281962b50b04025e9c9d41af4d8eb94a041a6f001e272e0062dd4b81d3a4c1bba076e9cc8197672c1de941c49cc1af2076db63b25281070a4032a508100aecaf01e2f0718c1bb7076ddd881975079fc1c2122673a06dfc1bfb72f4c373c77e06fe5df4197377c1019b327000ae8aed206ed0cd01ba2076e81e2e071881bb6076d9d841974079f81c2022573906df81bb8074b01bfa72e72506ac81c3606782ea54824173a4a531cfc03721c8177f77b06fd819ba26d06ba81ae83aea58ca41274eda95290436a59201078d363ae5a810d86318049aa1b2d4e81073894c6c82c100ac0ac8806ea8ca81b78076c01e24070e01bac076b1cdc196a079d01bf61fb72f06dd01bae07488032a5481065c41da7766066bc34ec6fa06a9c1c2b23c7300a74318041bec066c1cf0422226b269001df62ad2af079bc3881cbb4f14f5141ba732706dd41dad078841c3506ea41da97340659c1e7106fcc7e1cb01b7106eac1cff06fb53f5cc93cc1aa9069fc1aa5074a5ec878ffb2596414f326726900dca700419ad)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x1075e81e247af067881801cb8076a01e6ea54ca4179eb15b44d81b2306bfc1da3060b01f0f1419bf7750707ee0ba2bc06d841dff00eca90043565066c8afa13294a812c0060ac4fca180077dcc8cc901e6c325070841d75079dc1cab06ffc1dff7aa066f44e01c637a856906becb33757306bfc1d7f078076853fc182807b9c1c6926e7a206f9c1ee5074c559ddddde81ec1d2f073b41c61281a296a606c7ea2b806cf44f865700eca87806a12d4ac100eca97046d8ea94a04006ce04e54fe1ea50e813650ed46c106cc9e5280d84218055880077b8be84bc1ebc074a14f81ebe07180995de41bbe079b9db9dc41ca206fd81df67a1481c3a77f129066d15801aec06fe01d6c06bc81af6075e01d26072089f49ec4078fc9c0c0c9dc02f907af41c3f26477806ef4196b067e41b402f8077b01868074993dc1bf6075a81e6c072801bf4077d1dfc19b212d070e1df54f81af04f54f907ae94f018e8065e9f841c36074901af4075d81aea76c76f4049c1c01bf237206f801df807af01c3e26377706ef01be60ca8648049e81e3c27826d242a5d0e017700da74380419f9575069c69d2d4ac1075f1482486d42c113c4fe73a921a06a5ad4ac1da9e52b041960001e3876306ef54fc1ab94fc062b0a0ca9748049a02a53e836908601077949941ab9a4cb62a0437290e01001e332ea076f8bac18e3 0x10c1d71061bc186c975b62b0418681e61ee0119ccbe532d8a811e4547b174ad001e3a06794f1bb3e100d9867c1929060e81f2a072b0ac4d901cfa074881a2a0087542041e6f0bd06ff4d801bf336100a9857041cf6077917885e45c7698842414e6066f419b1066841d673bd1a2521ba0b04cc84bc0362361062c5a079ac2e41bf933c06fbd200da84205bc81f2407298aaccf81cf40648c1cfc068916f81be800dc84204183307c9c5d018b86ec064bc1cfd076b41e76073d52981cf7067b41f21165066fc1e6700b54250402d9484106191d32d4a81061881838078e81dfe3b698a421a06932d4a811019b4064e8273b065e8197c7b4321072d11e81db0001af96e8077ac894ba62a04500ce0ce45910ca5d298ac106bd928c1de694cb52a043650860100d97440767add281d9eca4a046d51d88f003303312418f3423060901ef4071d89eccb81ce4073b019f45ae06ee11ec1e3a0a806fa0cac1bbe073a019be07be059418a9066c01efa0fed848055065d4196907bad2c818bb060841aed725063b81abd620076d41db30638019ad0668c1ba9074d419390c02dd48c1060d41b2e060cc032f060c402dd49c1060b41863060a90e1c86811ef060d498769f98ac1235a8cb54a04ff48dc0079c41dfc32a07bc82804f41cb007ba819217f377c079f15e01d36071a01c26070901eb177f56c) (cond (Nat.blt j 33) 0x53981a63070b57f5cb1b37b381864281b2d67006cac032d5101061ac1a700cb431804183806bfc1afd0768c19bb06284187e752b60b04606d801b2e06fd9e88cf0187a06cf1de53c4250c4201064d8196f84a753a04182c37727a318520a0436a0c6010018e77e1067d419f1077a41977073a5ddc186c061a8037637837706f079f81f3a072f0b84dd01d2a064e41d32068e9c8c5060ec1cf0077a8186407bf43b81cae067a8cf01e74078e01de633d3f0073a1dcc19b8066a019ac061ac03fb1941060d818670619803fa9841060d9cc01867fa631090418605264b74ec1f700dc8dcc1f3a1a706b064d418eb07cd81cb82bd370074981d2e068d9bfc196207cc81ef9079e83a818660c1caa621ba0b0418630758c1d75066f57d4fac5f819a75eb338077e4cdc0371370062fc18e0401a41e7a0e8070a0dac1bfe06145c881933463061901f381a5063a41f34072d8aecdb81d24074b01a346fd065817b81bf8074992dc1d28067f819f007ce81afe6612c1b2e06cc0a46bdbaf65b04300dc98004197606788186a075d0197a43d064b418ff06200db4db819819300748c3941f351a2063981f31072ccae0dad2d01d21074a41a316fa064f41e7707094da01bfb78e6ff2074684ba06cb41dfd07cb41e755e7077d41df707cdd8f8d0749c3fb5960106183b588424106b841ef233f3e5768 (cond (Nat.blt j 34) 0x107b881c2f067c41d3706bb41820070fc1c3d481b71071bc1c2d373568181e6324e9c1c6727e07c8c7a01df14a20669c1e23066f41ebd071aceb81c612e97ac0818b914bac18f37ed6a70019223b450ab8187d067c01d367ab7ae069d8197906ba01eba729077f01eb8070e819be074c01a7a06bb01ebe074c81d76076e01ebc12a071a8eb41c60068c81cee076f079c1df0074f018f03b707da09cc18bb062e818ee2bd063acba6172d0a81a85c64b04192d2be064b1fb80063fcebcec049c1db5075cd12ab061e81ee0074d41e2d07af81c2b067b41d3306ba5ff01c3b070e4e06db41c6b070a4dbd59250e986c1078f843a2071889e41efe7ea06ce90f655298ac1077f419b747c07adc1c653a8070ecb8c19b91e2065f418b3065f002dd09413b52e40b80638df99f959cc1977662064f598d280196b0a300eacd2a7061d81ebc074c41e2907ae802e180c11221bf07d8a10ed86c10085432041f9086182c100b85450418bd068e2532dca81062fc1c9532dca811018e426f95db84a0403a33a2109f8186d07acc1d28078801eb106ff81abc7ef070b01c3e0fa775062d0186777b06cb81dea077a1ef81a207b107bc81bfc7ec064f49b4d881b2c06d8b67ae12810d9431804037f3a00f71b4076f41f6307394ba81f6937d074cc1e0196207aa41c3b070dc186d074dc1d35074ecde81a2d 0x11f9078894a593ed066ccbbc18fb6e02b50f0066e022fb066bd567a2f2065d52e19ec2ec19a30018f66aa063ddff4c61082812e206b00f84f8818caf418ac071f41c3b4701f6077fc1fa500a6325041b2c062e419fe07591ef01aa40669c1a60138063b09b9be1df41e6e079b037ae3f8954b62b054e818272e36bf07af41e6356743956043c56400192e3be3bf1f3077f01809b1bd81de442e070e0ae818a907b9819fc07589ee81aa206695cd419ea074f01aa6077a04d81fa0063f1bf0f8d4ed5a15be572d0a8153b06aa55d4306bcdd4e90ac1067908e10d89800064ac1f711f0077e5d2696f30679c1d3906a8cadc18a6077944cc3066bca854c01eb9007532704f810d0193626f1a70019293b93bb1ee077ddb2676f106394ad418a4067dc1d3d7b5069f419a0067941d3706a841dbf07b8c4c41c713b40719c1a39073d660e90ac1078f1ff819a16a93f72e327c0cbd446ab14b9800649cee0edcee41dbd075ed92b3062881ee8074f41e3507b981c33067d41d3b06bc418240718c1c61581b75071cc1c3137756c281e6735ecc1a7b065f819e3074d41a7f07b844bc1c6f3b2071941a37073cc1de11ec077d41e274a60678419ab06bb4eac50638dff49b819a03ef3f62f42e27a5218540a0418f43bb0da821805aa2a32d0a812e200ed04ac1db9075dd52af061f81ee4074e41e31))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x16647e017523207efd683e9884241203b150e017bf181d2172606c8457a27e912106c9c0361d10100dc852041a3f0fed858040241a6b078f41e4bcc18e27f02000782f2063848ac1fb8065c19fc1aba77d7f200fdc1dcbc418e007c981d7b079c7b27e9ac107cafb1fe9ac10699c1eef07de803b2550100ec754041afb06bfc5e419b8060fddc80225078b81c89f9ca027b3573060e85a01a6407bb91a8bb018bb077e81ef87ec06ad01aa43e0066dc192a2f47677b406be81e3c7be079f14fc192e52900193f3ef0712eb062e81d2b07bdc8901a2d075cdfac1ab3066d9d981e3907bd41b8327d081839572069a5cec19ef73d7ef72972872a00193e07b84fb8fbc88c1e2c070089f1c98ba818b9063e9ea419fa075b01829069f1ef81a2c075c9fa81ab2066d41df816607ec0e7ab069b1ce9ef41e7c2627bc233468064b1cb0bc95e15fca8c0064f4fb419f9075ac1ab506f2e9062e01a2b075c41b27077cc1ca9165222078adf981e35078cc1a6b06dcc1c67060dd747c067ddff48065b419bd004210104fc4fd81fa298cb42a04ac419bf681f3b07abcada569d0681071fa9d2d82c10d9821804861d02810019363e63e80682e2062c41a24075a9efc1e2e0699018304261298ac10085423041e2a7f47f3070f819ee072811cc1b6a07bc01d64067c01dea07bb84f01c7c3bf071c81a64 (cond (Nat.blt j 37) 0x106db0f8dadf63b25681a98542904dac042c1a3201d63069fc1f294a50ad327063d81e3507ccc9801fed0609c1aef067c9e881e7506cbc3115a41969063f4365d0a0106980042942a181d610ab325063d01f31060941aed067c1e801e7306cb41a7d079bc18227fc2b71a107c9d28c1d6523e6ad775078b5ddc2e5d8c19e676436a762068fc18fa010a42a8c9018f306d8819f8141d60069f01e6e06085fd81f30060901aec067bddfc1e7206cb1fecad9f8c6801f264a2075908f4232c06cc81f01eb42355e206795d88da5d8c1a3e761063e404294280a9323063c81f2f0608c1aeb067b9df84074fc1a7b079b418207fa07aad6a01b2f17f07c952841ee906a9c1d6307eb8a800365d5011418f83f43317e20678d5fc19be2aafea7429041b3b2004250a6320063bc1aa407f988a81fab17c239079881fe8581a787e507c881ea8079a9fd11f9695efc8101941bea06ba1ba9ff419eb73c7e107ac01b2e32809fc95fdfcd6a41c7e4a17245ac0108d095090294bfc18ee06a8c5ed5069dc1f2147d07a9d6901b2b1c1e697be238079841fe70646e973b7e007abc1b2d327d9eca5a04cb4fc01fe422800a6525041ae5067a01b2fd9ec75a041be6078a8193e73e5aa067f96c49b1dbcad4371d0a01d9ea75a05da81b34071e01a245b657557c57b00f069c41ef907f2f9063a01e6d075bc1922 0x4031d06f9c031c0a7643804029a0076432040313063c4031200b762304031000b7603040301f7c00b07fac0301fee00d066e81a7600c06a9c02c1cbc00a074ac0241d7e008078a401c1e6a00607dbc0141f3600cb9640400d180032dd90100407bc800c1f2300207fb4043d43c1b30bd337006543004192507f841f6b075d81de007ad81f715c1d7206ab81f3607aa81ea0076b10076f81dbc069e819cd0c192b08f1cde5dd08c9eedef468c1bac3ef06d90e00c07fec9b8f7e0076f42eccd41924581d7106ab41ea9076ac1f35075d46c41901827074fc1b6576406106cfc1881a7f0603b6172067d802c6c02e8cd15075c01b68381dba06407e8c80ed0648c1f69076f81eb407dbc1dbc069e01ffa26d7bf07ecc1aac07aa01daa079f81f3407ad81d74247074f81b6676373c06cf81ab2772078f05060981b6406cd037214601060859621a041a7c06cba58ae82c13b23ee061b00291075b01aa8079e82d8cc018ff0a08097b90609ddbe990c4241010d0f075a82d06a81aa607cc12b0cb81fb92ab33606cf01b62201db4781f7d00dc6500439803b6d841063ec1f61076d81eac741ff22657b7079d819f76b987db65a0443e436e0c043042f0b032a063e41f3f076d01eaa101db06c1ff02637b507ea4698b075981aa207cb12a01e7407ca81fb50be064801e322a706aa0cc9ce45dc1b38)) (cond (Nat.blt j 39) 0x5a6c1e4188eb8e9000790a1063681dc1841d940680780726c18b424f76b07cfc1826074d41ae5070843b29ce01077f01bf43ef12b3e8097904bd38c1aa97b17701e6067c41a79069ad6b86c400600644ba076066074601d41fc1c81c018418b2060901d3306fcc73ee7683f5075b52bdec81d61067c94a6152982c176807cf01ae2660567538068e01a3b06e802779372001c81f5b61f5c1cc1a41d12dc1b7f06fc41aa70608819a1069f9d9c1f3b074c41ae106fb41921071d41aab063d5ea8fd02069a52b019fe068cc19ee068d1590007306aac369c86014baa7cb42a0406da077079441b92641c1ff81d2d56221d8c1f3706af41bed0679c1a7e004310305d852f0036a1501063ac3694c60106fd0fa04e4ea03bcc61d028137d4b80e7066e14e9d0a8101406b55d4c1a81ccc68b068062981def0a1cdfe01d2753c95a643a0418f6071a9cf01f3006ad81be60076212057a4018c84c1069e81a7e066cd2cc1a79081a757390e806390f880441bc19480645827f4063cc1d2373906f8cef9cfc3e81a3a3b776000180c25006e612a06063006542307a9950a4106da81a6d4be09fc5cd81d20063c01f2a063b1de838c18e03be01d4a60a08a9bae92817b266900220ee40085074c000da47c0040660699801c1d3700607ea00141a600091818ec00847b063d00241a24008069c80301cf4 (cond (Nat.blt j 40) 0x400a52c04ef6b30029403a991410029da80006e06b0754ec0714ea0b00690700720a70a606a0a129ea44068fc1835075915a89068c483f5066d01ab100b7541041ded77907db41af306ffc1931063881c33527060c13c4de41ca53e1a8cb53a04e84e81ea01ab5001ac1a139c1bc2b42901987060c819b106ab9ddc1f6b075842064bc18e0070c5498182e1327a813306aec1c7b7a506480006e0ac07c06c06706f0650a3181d9082010fa4ef060c01d3f77506ffc19f14cee94c01a323fc854b60b05e941bf806ae018fd7a2001c01ac19c1902a41a81d41cc1e42801fc1f81e8182e074f558c393a642a041fa25715c1f6e066b01aa977207d981aec06fe01bfc7bb075a8192c072801aab0689819ea001a41941a029d38c1b01b81881cc1c41dc1f81f01e01801e81841f419c182c074ed5c1607db419ab06aa1dc41f6506bac1bf706fedee81d69064ac1c7f56167608fb01aaa069e589819ed067a4f06a941a6106ad81a253b6069901a7307e84fe0fec0067064061641c13801dc2982941981a01f41f0180182b066a81aa777007d901d3a06ba81bf656006fe83062b819265ea561070a93fd3f81ba80609ce913a0ff53a958823aa7b337806ad1e840601f1e062b4edcfb4eb41a264e412a12c12b001e81941982901829074e15b59cc1bf8062dcc101a2b76d00853150418f7080078 0x100308a069d4010e3c18a200475175ba42a0400ca0659400c1ec00cb1c18b4002541c000845900c9062cc18a40626c1f018e80700097002d206900a06400a19f0093c1a00244062009441b4021006b00706900718bfea4209040181fa800507f940101ff600407000406e00506ee40185340142d40101b000c28b20020a2cc0062241daf06b7c1b018c28c2065b81c690660600c1e8006b062074481b81aa90611018cd07ee01dae06cf81c6a06a25fc8196e7e106bc0e3f27f406a8577ee3f865d5631800e00ee0b20ef468003a97c000b5067ec00b806fd000af46c003982ac00b50719c00f2071c000f1071d400b298a653a0400ee0b07b8003b5ed800bb0ec060d800ad98a652a0400ab7e2002de16590a81002d60e590a81002d01a2b002cc1a67002882e5498007f0b3061ec00b2060f800b10609800af06b94007e5a6001d50b404f50618c00ba060fc0074067fc007306ae404f1060f8006f3b7))))))

theorem ok : empty (outer blk 41 700 42 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 41 700 42 CC8.ok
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
        exists_eq_left, v2509]
      cases h 9 12 13 <;> cases h 4 6 11 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1131]
      cases h 9 12 13 <;> cases h 4 6 11 <;> decide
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
