import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,true)],[(582,false),(2748,false)],[(582,false)],[(2748,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10be0cba4380400bc0fcba280400ba0cba7280400b80cba6280400b60cba5280400b40cba4280400b20cba3280400b00cba7180400ae0cba5180400ac0cba3180400aa0cba2180400a80cba60804012a00fedb404006012800edcb50400a200dcba00400a000cba9404012200edb84040600372e1c101600dcb8504007800cba8604007600cba8404007400cba82040380372ddc1001c0032e9d01001dc02e61cc1001d402e61c41001cc02a61d41001c402a61cc100000027c100dcb6704006300cba6604006100cba64040340366184100b00a98650402c02a5d84101600c87630405002e1d84101200a876104041c009876504039a00987630400b300edb5404034032e958100b00cba54040480261d5410040087655040000000f04021d94c10000003fc100cba46040200261d1c10060098745040100261d0c100000007c1009873704006700d642504006500a642504006300a642104006100964250407c025908c101d00864230406c019509c101900654220402c0358c9410090065322040400210c84100e00743250403001d0c84100a340190c8410080054325040180150c841007006421304000000af04010c84c10000003bc10064203040440288414100f0062105040340188404100b0052105040240148404100700421030401400c840c1003003210104000000cf0400002fc1 (cond (Nat.blt j 2) 0x1da62109040277ba621090402751e09862109040273fe52109040271fd5210904026fed5210904026ddb5210904026bf952109040269e952109040267d952109040265b9521090402639852109040261f65210904023fd65210904023da65210904023ba942109040239227f642109040237225d642109040235223a64210904023365421090402311fc64321090402300fedba80401aa0fecba804022c0fedb980401230edca980402280edba980401a20fcba980401a00ecba980402220fedb880400f90edca880401fe0edba880401780fcba880401760ecba880400f10edc9880401f60edb9880400ed0fedc780401f20fedb780400e90edca780401ee0edba780401680fcba780401660ecba780401e80edb9780400bf0edc8780401e40edb87804013e0cba8780400b90fedc680401be0fedb680401380fcba680401360cba8680401b80fedb580400af0edc9580401b40edb95804012e0cba95804012c0cba8580401ae0edb7580401280cba7580401260cba6580401a80fedb480401a60edba480401200fcba480400fe0ecba480400790edc9480400fa0cba94804017c0edb8480400f60cba8480401780edb7480400f20cba7480400f00cba6480400ee0cba5480401700edb8380400ea0cba83804016c0edb7380400e60cba7380400e40cba6380400e20cba5380401640edb438040 0x1b987659040331a9875490402f4a986549040321db876290402ff32ba9876290402bcdcb95290402fb32798765290402b8dcb9429040323a987429040369fed6429040367eda6429040365dba6429040363db96429040361ed8642904033fdc8642904033ddb8642904033bba864290403392b6a9864290403372e32ef98764290402eda987329040327fed6329040325eda6329040323dba6329040321db963290402ffed863290402fddc863290402fbdb863290402f9ba863290402f72a0a9863290402f52ad2b998763290402fceda43290402fadca43290402f8dba43290402f6db943290402f4db843290402f2a9843290402f0db743290402eeda743290402eca9743290402ea2a598743290402e8fd643290402e6ed643290402e4db643290402e2da643290402e0ba643290402bed9643290402bca9643290402ba23a98643290402b8fd543290402b6db543290402b4da543290402b2f9543290402b0d9543290402aea9543290402aca8543290402aaf6543290402a8d6543290402a6a65432904023323fa9876090401f0dcb950904022f23b9876509040239987520904027c65432090402affed21090402adfda21090402abeda21090402a9dba21090402a7fd921090402a5ed921090402a3db921090402a1fd6210904027fed6210904027ddc6210904027bdb62109040279)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x14aa43b862a0404a843b952a0404a643b852a0404a4943a62b0404a2843a62b0404a0743a62b04047e543a62b04047c843a52b04047a43a762a04046f63a852a04047643a752a04047443a652a04042142d876952b04042b875952b040429874952b04046f3ec864952b040425873952b04043f3e8863952b040466843952b040464743952b040462643952b0404633e0864942b04043e643852b04043c543762b0403f5987a21b0403f3873951b0403f1873921b0403b4863921b0403ed879631a0403eb879431a0403e9879521a0403e7879421a04043f521a60b04043d421a60b04043b21a650a0403a4862950b040425642950b040435821950b040433621950b0403fc432760b04042f521760b04042d421760b0403f6432650b0404293f7421650b0404273e9321650b040425521640b040423521630b040421521620b04036cfec976904036afdb9769040375334dcb8769040373dba876904037137ddc9876904036f37bdb9876904036d379da9876904036b377ca98769040328fdcb959040326dcb9659040324dcb8659040322dcb7659040334fd97659040332ed97659040330db9765904032eba97659040339ed87659040337dc87659040335db87659040333ca87659040331ba8765904032f33bf98765904032d339e98765904032b337d987659040329335c987659040327333 0x1b97ed6b04056dc87ed6b04056b577987ed6b0405f0caedb6a0405eec8edb6a0405eca8edb6a04056387eda6a040534b97da6b04053fb87da6b04053d569987da6b04053b567987cb6b040539565987ca6b04053a52898cba6a04053853587cba6a04053387cb96a04053187ca96a04052f53b987ba6b04052d539987a76b04052b876ed5b0405b0c9edb5a0405ae76edb5a0404e4cb8d95b0404e2cb7d95b040521876d95b0404becb7d65b040529987d65b0404fb876cb5b0404fc98cba5a0404fa76cba5a040521987ba5b0404f3876b95b0404f1876a95b0404fb987a65b0404ed4f9876985b040572c8edb4a0404a8cb7d64b0404a6cb5d64b0404a4cb8d54b0404a2cbd974a0404a0cbd874a04047ecbd964a04047ccbd864a0401f9bad764a0404bc98cba4a0404ba95cba4a0404b875cba4a0404bf987a64b0404bd987a54b0404b294cba3a040221a4b763a0404b7987a63b0404b5987a53b0404b3879643a0404b1879543a0404f7b64ed2b0404f5b64da2b0404f0b43da2b0404ee943da2b0404ec643da2b0404eaa43d62b040436cb8d52b040434cb6d52b0404e7c64d52b0404e5b64d52b0404e3a64d52b0404e1964d52b0404bca43d52b0404ba943d52b04046a54cba2a0404b964cb52a040463876b92b0404b2743b62b04043f876b52b0404b1a64b52b0404ac643b52b040) (cond (Nat.blt j 6) 0x1550e90c5942c123fd84e52b042dcc4201b7d843a04000a87120432e1c6012ed5ab019e9c65482812610b8710804033936f0076535058e8bc01bfb654ca410076545058d3b6550a4146f501ad4a54d4bf57d800001fc106847c4aa610d81fb6ea54a413f712574a953a042a550e014b900a8732076ea1964122d201d10c5482c10a86438041d8c42010c7310804c948af1f618e810cb863804bfcb00ca1c47047e07643180431d0c601074310804dff1f61928106a0a8631804ccccbd1140338322590f11a9390029d8d0165a6c2dca3b52e92b92af26161c241a432e1d201cbfed8a04aa6eb61d2811205261b81e000d952504ffc19cf8418818c32d0c6010a7310806d361ce811f800be4cbc2bc00000fc12ae2e03ac5b948dc8029d8c814f92d0c50fd1beddb656c1b86d95b0530cb76380432e192012211b30a65208072ffb5e81cbfe98a054b13e120f8fe95209075dba56c100c8cbb509d3dd2cd1ed1ad0ed0c4ca48f400001bc15ad3a02b42a4dba7659048ac3fb662010a7631804029d91010a76438049ac29d08601360bad974a06eb6192811c29ae9b656c10fed8780429948601d86e95b06eb654a813bf0060a87438046b4efc7436521a04c59482810a4310804032317f0a7430807b6548241436520a0405fecaedb8a0405fcc9edb7a04057657f98cba7a040564c97ed6b040562 0x15e566752f1266370cb9528043e4d99453836455980198bd82d05d1b5cf81843eb95d64b0419db98a653a04789b3f498a631a0578c32e6120142e3b05265644302a00cb74180402e989414bc065417620a052a50dd88681095410804210c4201754a21b07b58c4241531620b0432dd5201087531806dd758ec1003a13f4ccc3d189432e616013340feda980549402ea604162c48b88280580f8a61698ec10cb983804eaa62990e814f10853218040254c94100eda6505090eeda6549046a47956ac32e606013784ee52c5421d0c601591f662988681543621b04c0875438050c5882c13c254c42010cb7538054dd88681013a4bfc3817c432e60a010b3000005f05a950e538d484019484c14b44b22f02ec2e256817c0fed658076e988241dba640906629d4a8146e1b4ba7d65b059cd7e55dc32dd4a01236b75d64b0432dd0e01087542806dd358ac14b4087421804063137c07b4b64e452652806963d0097653050bc198ccccc4c8cca42c76ea596412ba6780b15b056e00ed9530403b6554100a97120402a5d08163d789989908f82e1d0e0169ad7b6544241589e91b8035509411e51e32c32e1ce010cb843806e1354ac10a8421806ea3552c14f687a964a048fe1e990e810cb643804032990c15ed015a4aa41f53856e4b9c1ac1e859c02ea1d410b864380403fa55410b84218042e10c601))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x117147c5a63bc0ad6b81603be0ac0e05b0142cc3fb592010e1b8fed6a047b07a95e13c83ee1ce0117c2ca8c4c405a20e91796aa7d00075436042214b40732b95d62b0432e54e01953d62b0657590e810753218055d400e1215e8ec05c5a881fc594285ab02d1691db01d508601ed6542906a6150a410c2a42a87fee1f596c116f0e7124276002bda0a54e50087544048a8046b298a58d5aac4f95ccea45a99ec1a91dc1e02881e9a94eac1e4fe5ac42b59d43fae620157c5ac007643004021d0cc100a7431051e4b9401950dc11314680cb9748046ce997692c11a23fe4344feeda6209048849061066401a0c941a81ac1b01b41b800a256a3a016167206f0610730a366c0feba98044d0fbd2ec28c4a95956f402e9d941ba7ed6b04fef6e995241070107f11d911b6e9d4a411c818d8cbfcb24a30181b893c4d38007c56437a13b66c0696c1b41f44bc1ad9d8df01a8fa92d81f95815b96e0cb03a86a8fd81c41ba616992c147300d654504c0a2ba7d64b06629d528198a742a06629d0e812f833c98a543a042150c6010854218076e950a4155add39832d50e01b54d62b04012253736d12e63f70dbdd561799a41bcbfc2f45f4ffdf0603e90615310620710651ed08752180418d19832e6020198a640a048997b14c15b99b16d066001d509810874208041d00190804106706e753a62b0405af (cond (Nat.blt j 9) 0x117373e6661af7e266a066db9542904c84036e55415605764221e35e63a81fda7cb54a058ed1cc59c3d8ebc5c4ecee3659281fed965904ff4ea429cc82011be0cb9648056e54dc7ac036e194152c77dfdb865904036e54c100cb9740479802dd94c117c3e07224644701ee456c96c2e1bb56c1b96ed5b0403f655410feb87807adbf56c126132d4a81a84b52b043b210e010ca843807b3f66281caeb98a043fb29e01004f47a8cb54a0723ad92812092804a84be1a81be1737a653c3e862e6f243472262a136b94d52b044e29ee50e811380c8421804bff2a3552c1c8ed94a043b2a1e010fec87807b3f6ea81011fc5a9d81db2e56813031d90e014f70065432046a94806a004b15f35b517a4421b11a66f11a8009182e1d520162b3c95b73ed1a21ae0f13ef0be26d6bf0bd6e900a654505498032e550113b5ab07d37176d5368ac15340046272c55bd423b87d95b046a4395ae98b13e832e55201011c9890800db951056bcf956ad6e401d95001007654704000013c11a306369ba90c8f902cd0b1ad18b02c9af850b50b13c7c90f91d19909f82da5d6992c10b30bb5a50097532042d41ed4f039c3842f84016a4efd6956cd78c3c05d06810bcf842c1ac42bdaec2c82b8181b858a57110a432e1d6011ee43a0b547066027a0b20b00b85a24b80b30ea0be07953a0e50bf0bc08531080400ed 0x4056957f5256bd2340619c29f6e54824100b952504e948e98b48f119c00ec5664fa00dba8307b6be62c1060948d8198c8845be583dd90e0176fd95a0405610e75773237a552922c060880219500107a00a8642042e150e0100a854005ccdcd43b69520127a00a765104fec02e9d50100da75405d84036e9d4100dca77049d2eb655281261c76d95b07fb6196415b62610ec76380761be56c1cbed87a07b3f61e8166c014bc2d41813ada8c1d8c947f12dc18295a9423060cc8a49a42cd4dba8329069dae56c14cbe5572d26bfed94290402a5cc8173972d7f87ff00a863004f998c05ba5d92b06e9364ac143a521a05cbc00ac53c5e84003b649414255bf1faba8d21b060c6482c1431920b0402a0c401bad943a05ce804ff0a540036ea1417bf22a4ac1e97fc1ff22c7e75783e60764308048dc28439d90e0100a765305db2e168176ed95a076e150a411ffb6482410a854380550e482c1843920b06e36552811a3007dae1764ac1ba8d95b048b8eb1bc804b77b05691fd4ff1fb1ed6c33bd5f1fd95209048cc8d07a8017d0a84318045f48c579004eb7a0071171671763204801b57bcee45ecef4c3528eebb66281395f90a87acec0895d919b095e65641791b57e820ca15a117ab2866660feba78046effae5964100a86440432a192011786951776d75be652013edde81ad395cf4032e6101)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x10a8742804c9dedc18eb1fc2f94ad7a70a873180692e1ce81317620a04c9c0061d05959cd3fd3060bc18a053d00ba86305298ac92c12814b15d8991f90b8c3f2d0e0152d3660a81581b84a03fbfb6542416b3b4d962a053b90993c002ea08c11f243a821a04991f811faeb6592812f27334800fdb4d952a05185eec05ea13a27d062d8ea9ae80214c9410608d99d3cd3d418746b56b137506e37172fa7b853a0518029cc86017b773b852a05eb818242bb07c2bd07e15bb02801f7b63e56c13b5b4d852a0432d0860101580186decbf98b041f03b2d0e010793b0004bc191fb41940372a1c1534061a49e98f13a15815c17589f05526cbfd98a0597256e3a7b864a043e4b843b21d20146b5ef6a70cba8012a5a44d4f01865276482fd82780be0a75325606f856c209a0a94ac97b96d0a8854aa2e90b90a74318049f89fd78c031d91012e8a7cb84a05a0f612450012606184e2ae00b8653042894b4a803f2e1e010ecb878049bc9c54d7b7f662810ed864804036e19c15ea242d4e62e4ba0b422c0fd984805456167b46743f2290ad2b484b952a072dbf56c1cb9fd5b069f2d92810ab0eaecbfd5b0400f957300fed9304d0757b652452a061b17b15b10eb6ea10a4126b2ab0f56732a7dca765905dc1bc09872fb662812671c3cbb2ff66c10e3caed98a05db2a16810bedba8529050e148681 0x112d5ff018e06f97a0dc9dd17d1eb16f98817990a0e917f802e548c10f01ac0cb9738069db2d6c1332d7b4ac16286ee4700096432042a1cc2010710cb943805ce590681b94d21b04b739410a0405e97a15b31ff0cb9718057d03fb2a2011a05bba7cb96a057f98d14b1d258c6810a871080401d04081719430a050594828166300964120432e50601018e18886a115be7765a82eb064916e96f17a818b3062b4cb0c88ce8cede13d00a9636041fd38d9ad13220b55e34a13f14a56e75e7db95329042e7f6e54a410ecb97804d90d942a4c42013234fb203fb262010feca4806932e4e81a4c953a06e4f486c16b2c95ed2b040ecfdb8a07fb2d4a410ec873804eec01786285f25aa5ae5ba12f060f95815f895b81c4fed95290428dee5dc5cb4394ca4ca8caccd81bd8ec406d0ecb7480458d5c048d098cd8cdc05ef625114f4183f5b7062b82a8eb5ecddac532732832933406d63900b874205f80be4bed090eb8cd42dd486013336a3017b03060f0f89bc996ee4e20a73aa326768a76b85b040060e818ab56835699cf99f94a96c92c8af8309e2ef54cbcc00187e16f060e418aa567312c4af52ec183557557b67d5295a126f3ed12b07b7697250643244af32d0654b913c3e956b0018a95664b400b8634052a418375795355a312400b8430051c11c92d1ae99e018af0a76218053d402a1d081) (cond (Nat.blt j 13) 0x5981fe18a8196566a06e0a60a70b146c070060a1ff8537867c0c021d8c0113b00de83b218e0167b0ad0018280cdc87fc88406e91920609c2b98edfcd89599c19606f93ad1479896650691380a128f902882b01f8ded19c1acf9418237f90cdf772a196413701fd1ff01ab5aac2a43b21920101bd5b94196408e0608c2a9cbd6ec193c46b0c18210ff1b51fd32d12e1ad00d060882a5cb96e9988193b39bd0ea03a86b95b051a46cdffcde8cace9419626e377b1ab10ef83c41e1fd45b401fe31bc9ed0b6347ec5fe6306601bfdb95219058f41844c029c019484813bb2683e1075186e9a80412a1eb07c06a0623bc0633bd37273007d6e007f0a8740805d24c42810032a1c6010d5d1af0ee0db806eb7f962d7e56296396656e70684211e61f11252c6b032a1d2016a26ba0c8631804daced4033b6204607ba33c019b47cda8d8a5f84ce0196b064b8d9ce9c7c51122346d06ad8cee5754ac112507c25ee17f8a1244aa2ccfd9a0d8432190e010929d8fc01f00cb963804fe47a721bb56c1c8ed96a0403b54941963d21b05bfc006494cc4cc90d9fb032a1ce013350fb0ca863804066132c064fccb802ea54c11344327bc7e80fb0b80f6762fd95429043daa2e552811b0018f478cddc1b17e5ec57d4032ea00114bad1e18c021b10f006c1a30f71307b8018ec2dd90e015ba37400cba70050 0x15ae0fb7a062c6a823006077ecb9ed5b04df403fb54c1067b847343eb6780639018b883b962a0402e610815fe5b63211fd01ded89cde5f5b90f63b466f6af0a97438050a819ad0d6d0186c1fa00197a6a1060e4891d5b70f46ad36b6819ac5b55b3310a9f84366170183516967787b964a050a00065e15adb5b5066903c92e4b30d5ab67f060dd9a5ddd88cda439889cf4056754275a94cff8186716f060f41907f4dd430ef234232c84d52b045bdee8077562137367d060d599c3903c1aa59bc7d47dc5b80774620616a07e8dc96c019a70ef1e31381f200197467b060cdba5dcd884d94eb0186f0619c182b065c0d98fd4dcd1062fc3a1d0e01087321805cea58a81474b96d52b05ed40065bd23c19a15a85aa5ac065ec3a52c0026148c10cb85280402e1944157f673060ad8f4cf4e90c9401d0c4811eb1f0242e47ebfb2d9641fdb965905af8036e5941723a8cb64a061f2d92817fb0c8731805166287a963a05feccd8062a16a2e592817fd002ec45783a4064ed8b19a0182063227e00b974207fb2e56410bb002e1995ff58bd8f59c5c4047232da3aa0e6ecaf98b051e03b29d2011ee459b41c523ec0aa0b40a607301a99af0d64182e0b53710669019673a03e022a1ac1ad0d1d8e17a229060b04a8de818221396a01611b50681b976837e0b9543805694de0de806a46ba3be37e2d70b3)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x10639418a913300a98420419ed52e3e347262adba95090402a590810ca964804fb41939064b4192fca9ed5b04ef0021d0d813e274a962a041b58999b0e911ecfd0182e087310806e9b54ac173a621a0400679cae01b819f31615280aa07a07b07c6ee06299ae1f999c9ba9be8ee1b9019dab9d0a00633673242747a26206224765f846d08f90a90188798998a9c6f06f8006799cc4adcb8df959c42a5b8dbb418a56b73b70666ad3236214755f746c00a7544047d81f9e801844fd7f10a002ea19c17a306b26e067c14941dc1e01e57dc9a470661b9a86fd5b04d07e0fa8718043faa1e012ac632ea6fd5b041827c8ea64a049e8a980066f8abc2857c498daecfd9b94187d00dba9104eb9d4c9a803b6a5410eda8780419e7066b47cda88ced7d03b610e0100da84705aa83e4181ee1988e15ff18a83f43aa1c6013e9a86ed5b07fb548241015e03290c60119cf588c0250c4810f70cb931805c64c8281b93d52b0400eaa8cb94a055cc3bf2bb65281009f419ac6a906f6b3061ad9f4df4c6732e95e743b00db963048e038522357aa6366be43b3b47f27ee2662720c9c039a1f2e528156f275273017f1ce5086810ec00731020400696ad3265bf061959dc3f2e5e01066c43fd399865a7a46306b800a9841048909842a50860143343a263a7cb94a045e499c5ddf94027267e2018280645be (cond (Nat.blt j 16) 0x72fb65a811ec001a3a7a50664bf060e5b9d0ad1c8192d063c55dd0b12ec1adc066c419a56b7069edaed60e900a732104d5327760c02990c812019ab001a377a232846d06a80192a574067d018818f246f063b9473e063d818d0a10a597764c6c50c5cc121782d4d01affb550a41063bd4c48b14bddcdca52ed2dc19a127747b0f9061e4285ce548681649520a041acc6990281471066e2eb550e81001a6e8f54ac1ba4d52b041a019b406631a420a040778068b4bf8906391194192056a7993fe3ff3c1a6e6ae7204b24ae065e09b9cd018ec071feda9590419e9063843bd8fc4b41a381a50e80c87308044bf23b69a81063739520a041d329b54ac15e70ca64380400e817d52117f010f418bc063e158bf6ea56410e76374036190e01124423760067cd3f109018f200dc8670435bf5bd4e930bb7b3f6da81001a2076b7a12f1062dd0e018f353d44c4653f13f20a96438041a62dba9429061ea50e81431950b050f09b148c2fd0e54868106188fedce1c8818ba73a062d018b618ab58b83f01a27060faea7f56c11f0ed9fd5b043efb3ee9a811f00ec64380578000b9629090d41a2242e1220e9533063a40776429069882e0ea85bdfd01a2142d67e0c4854c14c8fbd18418e862a068ac3a0a8c2869ee54e81062ec0067ccb902d98c1fc99f90adb99c98f9000000bc10793019af064b418ed 0x55c80081ab20062432e19601006066e801419ef004067e800c1a6d00c064f0040476b0114dee80401af5010064e803c193d00e066b803419e100c068e80316a402dda0029da4025ed0021fb401c187e006069a40141a6a004069d000d18800d3f80093c407e706aa0187b7a3729064ec7d84fdacdabd2fc2a0bb002190c014ba5a20a60627780b84b806588b6b062223606afa9ed90e811418e1219ad8dccfc1d0956353f0ea8438042e4d8c3b059dcf8193eeafdc6a069f190e8163201f85df419350a2197f5ed41ab975dcc4e5aa52d52ec7c1b9c1f05c12961ee50e81a8cb96a05ea407be1ed1366aa4b6682c1dc01fcb8d5e93e0b91a992c81a7f062e818b8062d99902f43a990e010b20b300d89876e1346a407d4b0069eda807adde01a7d46b1fb34c0fa873805da42e82b819b500b9832044062c82ea0e548681317520a04c01edccf537694a812f67f0784ab069e07fea8659043fa9ce011f4771064a41d4bf13bc40c1aab62b6eba7ed96a047e80069a01d1dbc19277390619dbcd0e4a1a172f1a317e32d0e1001a677e807312a67a4a639d903aa1ce0152f6234675ff1e046073f066ac02a1cd011ef37e4f467676c064901c0bdd9f12a01a3f73067273643647d83b621a05ced886810a83108043b2dce011ed317420a0450620b9643806ea588241725739621a045cc032d5fd6b9)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x41aae3a0002b42a02d82e02f82b8753344806cf09281b602e0e94868107206dd1b06e92e9758ec177b542760b0402950c014a312506aa4260c420106ae849c4a000a70a30a84252c3b54860106cd4036d48c10cb5218041b37ba5d52b040294848106ad8032e150106706da59d402e150c147cbad542a0419a7ed5f64b04007d0ac0a80780ae07e06306d9419a17af669401bb7066adec53dc1b7b541760b047dba7549051c5d00a7522051cc1aa20983218048066a4ca950681bad643a041aa3001d82882841ddea0197a068b9ec93a9088325d4a010d97528041ae2069816f13ac029d5041066f53aee97592c16d6e01a7ac75d64b049b9dcc3b1d4a01fdba60905a001e41b81fc1f4fb01bdb065c81a267aa4e26767acdba6309059f5eb53818e5dfc196d6c1b770054212053a0365086010c9421804014c84811a5007542504025d08c100d9744040325d1010075325052b418f46f2068d0036e94c1dbaf65b07b6bd96c1092dc1aaf1806c1c60e9d4a8198a753a04260c820101c00d6521041a330689d68e9cf58ac16e60669327b69e814b200dc977048d4cc74d52b07b3f6de810ec74380407c1954658541801938067b1dd129daf07f1dc12a18f1d98035948c1064e6529d4a8194b752a052b529d7b65d298ac1067f15e1af0197a0c97438052a325354ac1b74d52b043b250e01 0x106bfdf6fb578066c43b818021d50601068f1ce16a81c2e070d36e94ca41070dc2d402a0c8c142e8f58ac12419bdba3d21b0402a0c4c10e98318041d02859e19c01b55fb6e9cca41541620b04cfd3f42610420184a731a0400f91251240fd00ed62504e672cb7ed6b059bd4e046a16693b2dbb4ac1576066753b62b0590048d4f4186a493515004b84883ec3f83e04b03fd4f0186906bb4d6e9566065fc2f0e301aeb06cbc0294c48106307583a421a04900ba84604192eba4d62b0402e90dc100b8433060e90c68153e066e32fb596816656636e632d528120928b003e11c43f04884903b43d00299504106b80029950c16bd53a06c8d806a530060f41ae10af065cc2c42c0321d52016fa56cbada65a0402a1504106bb8e0ec98380403260c81ecfdb9a043fb20e01638c8eda7a0418e51019b15365314ab4fca74d63b06129d4e8106acd4f400e00e10f777083a621a0432610e010669a61298ac1725437c8eda4a0400ea0ec0e20bb43f06b84182b6296e306a8f6e9d0a415366ec00a743205dd4250c42014ef7f03b006fc019a8ba5d62b05d9ffb5882410e98438058ac00e90bb0b4006543505950c42414ee00a4312054a818eb76100843120490c9831805adc00b40ae0e50b50a260f06d8c036d94413d006d99100ba65105d899f92cc029d48c100d75230444a7bad754a042610c601) (cond (Nat.blt j 20) 0x563c3c81a30068a8187a060e01b627760087546041f02e8029d5001069cbf6e98a415fa5b60669c036e98c10a157c5ee068f9edbfb698a410874108041bf26ec00eda94065d2886c15b906bb01b019819bc16b5b55b85baa975329076dd4ca41dc7532904325d52016e40ec754804de85a001792372950a41070b0c0fd5438055e01c2900fdb5107f6d50a41b5fdb4a04036d5041006906986803885d93cc5f85c0035950c106a881c7a06d91df8036e95410675ef00db54304e0618801d509c10ff0e956b1ed0ed54380418a200a7436041ba100ed65404998029cc481102c42c81a2f3a6547621a043960e950681005942fcc69482810e2005c45cd3985a458d0dd88281431760b042ac2fc1b81b0016c4e3176166174071ac1b3565ddc48c036a5581069c9db97801d01d9cc01cc1b325d6b41d42b019e606fa7b67d96c11221235525b900a7533041bb006cb9aa95e8c065f027ee068a96d56a95e15d4016217016d06aac036e99415a60874308056e169d50d882c1068901a2812f0ed9748044bc4983c74d62b056dc4a1a8849cce404b913d0a0067eda94ce3b2ff5ac1ec7fd6b05d32d8a81124004f01d1590032610810ec984804021d0c01062801a819720fec848041ac016313613313b16112c5290f5009843605ee419f95a457e321294c68130012a4ad13013e138160129 0x48a07d87e07f88a81a01901941cae7e55b94c4a4e55e95dfc1fc0321950106d901ca97725f63e544957b109f0ff97570060b818ea214b81aac0a0b9fda6a0403ee5501015cc88489bfb68824106aaa5c6882c106394321c4201007c07c48807b88887c8181ef44841dc1ca25ef2ddf41b3d28036e55c1573072956c036150e0100d865405dd01b6a27adc65429049da6542907b23f56c12818bd06a8c1a7f060ffb3f69a812803b19501007947a07d87b47dd5987ac7e47a5ed154d4dba652905dcc1b332eaed9fa6b0550f606c071dd791db01c7b5a60c8543804800da9510723b656810ec8718054e818b4069e818360ec543807b3f6d681ecfda5a055881a73007bc7b46fcd0d89dea880eefdba5490401e21e81e11bdfdba769041b71a97542905d5298ac10cb9758052063f1d901b24007946f07a079aa5950a410cb965805dede841b21fa65429076e7e9ac1007846ac6ec6d478d4c06cc806b801cb8068e01a32062881a30068981b6a77e28035d508100d9542049958b02060f832801be1b81b0061fc1a3306dfc1add0689401a71b752c1af1bd1b01bf1ba068d01b66066b9ef8977a061f82fc1a2e0f6060f01a261c1a78621280369d5c10ee5f5cbeda7a05bd15b978c1af6076067b019e60705bf1755e25e430d38f6f240ea45dc01a41b41ba1ac5291b21bc1b7072c403595041))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x59a315358ac17fa0a84650a90098c9a89b49a48f57949e09a02d81bdac01a1fb5006cc42bc1bfd12806cb4806fec92a55298ac10c9543805724a2c1d77fecb769045906a4463e661a54d62b041825c9eda5a050fc026c23d2675bf27023c26206dbc2c01a5aa8190189f9ca06cac2a41bf71a2075cc698912206c9dd52d8ac106fd0036e9c41feda76905000cb85206152d8ac10985438042150c2010611f3065b01f46cc3cc6bc1c3a17e7fc13d175009a88d08e98c85ec6c81c3913f161009908e56d88fc9a4984a65ef82cc29c181a841fc1ec1d3e246f930a007299e802d01ba200c9852042d6a614ca410ed9758057947f9a8b71d50a416a00ec753804325d4e01db75429047e47f10b8023926123122b07f5d98586790e54c1be6385c41c2c62962d1a90e6009808c08a08e107b5074d41f976781e845200ca851041a832950e015ed4d8a81af76a0070f41c291c1be300a751204b16d126517620a059e032144201098531806169cc681211858e4f008816948e08b08a01d818d79d988197321eb4288d0a33d9c01a86b769d50a4176e13e0ec9858043fb2160113a008908b07f01bb900a75320458d9be169d0e815b1008c47e48948848a41d2606f219a46e401d4c841067e401d508c1067880321d5010c8743804d9585bc854a62b058d9e9c1ae566e62c43405431080402271fa1f9 (cond (Nat.blt j 23) 0x41cbe072d81caa0a32350ad067814c5d82c1098521804292169d0a810ab066fc19bb06b9c5985062bc606afc6ac7d61690c681072f120a051a320a047b85fc062630aa89f8aa4a855a41bb2069b8255086017237f71a795cb74a0479c3a614e0106b8429402b31c82a12af2b527f2a57ec060a19d418706ed22a0985428041a99f99fc186598ca75a04010c404113c06eac19b5230ca7d64b048959e60e9d0a8122706ebc8a08a41cab0020768802ac2a02a827827e06eac1da70ec0a56e60a01f407e0608cc12e9b58ac15c3902550c601070c44d891bc1bd223071ec5c068c5c4bec1cad009d0aac9ec9cca8c907b060801da00e90a26e323307c15f888805d031ad63a0a06776ed072a92cc1bc1cc1c026144201009e89b97d8a849e439c281b8437e05390681d9cde060e8e675178068f86f456e231a540a048841ca900a9c9fd7d050680770e507e6bf0b9060636671107885e4c61502817e3547620a046e4027e2a4274084b81d1fe41a3d0e207b6bc0766b366c6bd1b46e6070a42ec027e27326e275274064581cdfe04cc1cea073dc3841e9aec2e5b06ce01b3c06cd974cd754c62b057340325d501286101b3206cc1ee91b44dc4e1532d8a8100ec754042b8026926e2700bc06e7f3581b372036550e010746b512d06cc8d7904521a632dd68106ed4037255c100cb7540599c50ac 0x1a64310904195fc418e4233064c048402fe2f40773242fd67131b9c1bff6b106aa41abd061e43dc321d4e010660c853180661690ec11c1d6d0098545041b29149431a20b07690c424147b77b00da64704186006498dc03e402ec06f2fc06b8cbd4bc01bf76a906a841ab5061c43b21d601061d81c367bc6c1b34064a8032191010618cdb52d83d402ed2e12f96662f42ef2ec2e92f16dc8c2c960e4061d01ab206ba058c18f05c18f8181aaed643109041b2b060c5cb403f6994106c9bb3f6a6812a10e20c94318041832065b10b5cdd3f400662e82f42bc2ef2e46616fe061bc1ae3063cd6441aad481bf33ff063ac03261501a853109043254c60113b068b01c6e075d5ca42f02a8b7260e50e095b743a05ca5ad418b1732072dc1c75973a62b069d7592c111cc6982c126efeda609047c47cc2e006380c973180432dcc6017fe0608adcf58ac11fc00aecb9cb84add8d0afdbc4186206ad818e61310688890b20a0171081ca2065881af41307291321ec4ef0b33ff1ee00ae8b98aecab8af8ad8abd8cc80c9851804b6ef061801ab40639032614e01069f616990e8106f88fb819fe0ae07c00dba73043dc6ac1d079c2a82b93a9c90193b0c84318047bf23b59281063c47d002bd44aa0afcae522b02a42a72b762c2af067e018327f6070e99fc1a7856f061e818b66f72342c785a8876a423d)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x106c981b3c2ee064a019647a539de832614a017761251370c985080429c1aa6270137081c2407989daded84e04fc1f89c803680bc33333236a36533a35ca819257a206c8c19610678e16988281275079b09db6e9842411c032a5c410dcb1d0e986c1073ac4e81e49b4032d33f6b23350aa00ca744041a670ca421805a982909c49dc197423a074c806af33c32a3322f9061ec1d49d81ce77270a706996169086816a423826f074c0197200ceccd8cf82c853600b333a330720063edde01c791ad06be5aec3ecbe0afce2be074ac1f4214c820172229ca81e3b06989e84b724075f01ce473507277a0fc0fd7a62f62f952b0040b0134003079a00081e69002b42b8cec1f4f008543405c9402150901070d037690085320041c3721d9c033132d3320aa3353370a93272dc881c326a7063c9dbc1c30079071c1ac881a40f22ef2b614ad41d220854208041e32073cdde01a3953a742a05be81d72072e9cac1a1cf1dc03c83cd4c6982c177b2eb2b52ee52000ccc294bf4299bf20e950a810c9832804067d320070ac1ced17a0709c197b6bd92c106888036e90c10749c02fd0a02f832732d2f932132867a54e6f006cd81c2806b99ae818a8062881ab2071a130c87508043fca6aa06f2cc06cb41db7240369904100da643041875061cc1d391624bc0ed8758065d6882c1a973109050fe1f590e81 0x100dc64305de2617192c10638ddc418ae7707f116317b179070f43dc18eb00e90dfcdece99be0dd8eac3f8b07c73806cc1ca4a077dc1db0075a01926064803801ce60b100c875204321d4601063c818f41e1565762076e17759421a0468c1bb70a0070bee5368ac117b5d4f99066d035240609018ea00db6430403a20683796f206f9146b087d964a047846b95df1fb652815000f53773723a236a6ef37d1340e1074f41dbf07376d06cec7b019797651ed7b47ed16d61a067f4ad8d89fa8d8dfb018b700dfce843ccdf0dd4dd8da4190dc4b76106ce88c55064f019787b96fc1b915eac4e85b1706af0716d2a606ac86d87abf6e98641074ed86ff6d88241360974b62b05fa41c75069c43075dc037d0f036d1d106db01b367607aa768781c74069c36ebd92c1075d403790ed37036b36337b78dcc573b064d9ecc1b6a08a882b81d201b0760705a9ea1ded0442dc1c3448037836a0ed74dc8de81a0be01d7110e069ac1b33065c5ce8193516d16e0c852180432150a0177873b070c4e0b43c00ea37736237237468d9cdac1d34063c818ec071c81b41b81cb272406a0638003b69901062f41afb065ac6b9cbc3b590e010e8751805bc81ea5d6886c106e881bb2fa643190418bd06fe45999f46bd5961d2e8ac10fec7580431d08601c7eda4a04036b33d0bf36d36140d9536cbac1d3872d) (cond (Nat.blt j 27) 0x1681a70005680321d101004241bd816c0064c1cb800806b765008076f0020194cd4020e1290073ee00dba670401c188ff1efc01c8006341a750053e2069c80101880369888100207abc0143072b81cac065c0193e074c003bd3f4641a6d3213290043e77ac004741c250043e90b47f10033eb06ffc0081bec7a400258fb944ced990cef8f907881963064ac1ba72387b113912c1bd07084bf83e019251a71b91ba0f90023ed06e80006eccef0f542c8fb0f94fa42bd73e039ce4183707e0678d8c81ba50659c19610749dfd83c818c6fc3a84706c8507bac3569070ac1c2507b067edbdc19372291e85bfc7eda6a041f000b03533ba3be3ea7370ad3e0060d419e106e8c19657f4064fc6f43a14dd08681646be616886c107b9c39c3f21d6010ed074881e33064a881e3071a8036884c14390719f6990c641859643a04186106dfc19ebc8eb96a0723fada81ebfda9a0402c19ef067a4183d0023aa73d0053be06d8c014e88eb8ab001018fb00412e7a600312d76700472606db800c1cb1002079b803018ed0800793b537f3af3a577a081ab807a88499df4cb003a01273ac0773a53797213a437c07a2819251c8063ad9901aed074bddfc60fd24cc819a7075fc57b4db74319041eb40fd2a22e72aa07353a421a044a4014c408100eb8df048ce80de01d82950860132d075e850648003729941 0x400c2450944e800d31f9004147e4018d07098cb74a040141c819670063803261401005)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 28 700 29 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v582 : CC8.value h 582 = h 2 4 6 := CC8.value_turn h 2 4 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v582, v2748]
      cases h 2 4 6 <;> cases h 10 11 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v582]
      cases h 2 4 6 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 10 11 12 <;> decide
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
