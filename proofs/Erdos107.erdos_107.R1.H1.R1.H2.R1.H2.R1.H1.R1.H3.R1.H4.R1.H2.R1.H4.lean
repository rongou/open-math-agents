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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,true)],[(582,false),(2748,false)],[(582,false)],[(2748,false)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x401620edb9480401600edb84804013e0edb74804013c0edb54804013a0edb9380401380edb8380401360edb7380401340edb6380401320edb5380401300edb43804012e0edb92804012c0edb8180400c03fb7101001804a003b72d4100185e00dcba50407dc00dcba304012200edb94040600372e5c101600dcb950405c032ea4c101200dcb87040400372ddc1001cc02e61d41001c402e61cc1001bc02e61c41001b402a61d41001ac02a61cc1001a402a61c4100000027c100dcb6704000000ff04032e994101100d98610403c02a6194100d00a98630403402e5d94100b00b97610402402a5d84100c00b87630402802e1d841008440261d9410063c0261d8c100d0098755040000000f04021d94c10080098747040180261d1410040098743040000001f040261cd41001b002990941001a8029908c1001a002990841001980259094100190025908c1001880259084100180021908c101e0065427040700195088101100a63250403c0194c88101f00a4325040740250c94101b00843210406401d0c94101700743230405401d0c841013280190c84101100543250403c0150c8c100d005432104000000ef04019084c1008004321704018010c8541004004321304000000af04010c80c100b00a210504024028840c1007006210504014010840c1003003210104000000cf0400002fc1 0x40267a6543290401e61efa9876190401eda9874190401eb9874319040167dca62190401a51a2dcba9090401a31a0dcba6090401ba1e3d9876090401b81e1a9876090401b61bf987650904013bdca62090401aba986209040226da64209040224a96420904022ba6432090402296543209040233fed2109040231fea210904022ffda210904022deda210904022bfd92109040229ed92109040227a982109040225da72109040223a972109040221fe621090401fffd621090401fded621090401fbdb621090401f9fa621090401f7ea621090401f5da621090401f3a9621090401f113f98621090401effe521090401eded521090401ebda521090401e9f9521090401e7d9521090401e5a9521090401e3a8521090401e1f6521090401bfd6521090401bda6521090401bba9421090401b91a4f6421090401b71a2e6421090401b51a0d6421090401b317ea6421090401b117c96421090401af65421090401ad1a194321090401ab17f64321090401a917d54321090400a10fedc980401a60fedb9804007d0fedc880401a20fedb880400790edc98804017e0edb9880400750fedc7804017a0fedb780401780edb97804006f0edc8780401740edb87804006b0fedc580401700fedb5804016e0edb9580400650edc85804016a0edb8580401680edb7580407c3fb71201005903fb6d201) (cond (Nat.blt j 3) 0x1009ff72a1964100aeb72dd964100bd36e1d964100bcb6a1d964100bc0be7661d964100ad4acb72ea524100ac372e1d24100abb72dd524100bc6a61d524100aab72d9524100bb6a61d4e4100aa4a9b72ea4a4100a9ca9372e98a4100a8b72e58a4100af0b97661d8a4100ae8b8ea61d8a41009fc9f372e94a41009eb72e54a41009e372e14a41008e772a14a41009d372dd4a4100adea61d4a41008cf72994a41009c72e994a4100aa0ac661d94a41009b49ab72e90a41009a372e50a410099b72e10a410089f72a10a410098b72dd0a4100a96a61d0a4100bc3fb590a4100bb88f372d90a4100bb3fa990a4100babf6990a4100ba3b6990a4100b987df72990a4100b908d72e990a4100b8bfa590a4100b8372590a4100afb6e590a4100af3b6190a4100ae88f6a6190a4100ae09889ae61d90a410089372d50a410079772950a410088372e0ca41007fb72dcca4100986a61cca4100a8ffb58ca4100a87b698ca41009ff6a18ca41009f48a6a618ca41009ec8b88de61d8ca4100aaf6e10ca4100aa76a10ca4100a9ea610ca4100a976dd0ca4100a8ea5d0ca4100a848ae61d0ca41009ffb590ca41009f7e990ca41009ef6990ca41009e6a590ca41009dc7c66190ca41009d7b550ca41009cf6950ca41009c6a550ca41009be6150ca41009b7d950ca41009af9950ca41009a75950ca41 (cond (Nat.blt j 4) 0x10129e50e98ac10129610e98ac10128dd0e98ac10128550e98ac1011da59290ac1011d192a54a81011ed0ea54a81011e550e58ac100fe10861da54ac1011b0fbe19254ac100ff61ce54ac1011c610e54ac1011bd90e54ac1011b50e5d4a81011ad50e18ac1011a590e14ac10119d0e1d4a81011950e1d0a810118d50dd8ac100e9b2e7686c100fa661e886c100f9e1ce486c100ed618e486c100f8e1e5486810118c876982810118486dd8281010fe086a42c1010f5486a42c100ee661e982c100e9e61a982c1010de486982c1010d6086982c1010cdc86982c1010c5886982c1010bd486982c1010b5086982c100ea661e882c1010a4865502810109cc86182c101094861d02810108c8615028100fd50c9d82c100ffd485d82c100ff5085d82c100fecc85d82c1004b4c5d9028100fdcf89085942c100fd4edcc85942c100fcd485882c100fc4ef1085882c100fbcc85502c100ca7fb2e9a4100c9cc93f72e9a4100c94c8b72ea1a4100c8cc8372e9da4100cd7fb65da4100cccbf372e5da4100cd8beb72e1da4100cd3f6a1da4100ccbb6a1da4100cc0ce7b661da4100cb8cdfb261da4100cb0cd77261da4100ca8ccf6e61da4100ca0cc72e61da4100c98cbfea61da4100c90cb7aa61da4100c88caf6a61da4100c80ca6ea61da4100b94b8b72ea564100b8cb8372e9964100afb72e19641 0x10139f29f596c10148b2f6a5681014832f661681013fb2f69d681013f32f65d681013eb2f699681014f661ed96c1014ca1daa56c1014e661e996c1014b94de1da616c1013cd3c32eb592c1013bb2e7592c1013b32e3592c1013ab2df592c1014b661f592c10139b2d7592c10139d3932eb552c10138b2e3552c1013832f6a5281012fb2f661281012f32f69d281012eb2f65d281012e32f699281012db2f659281012d32f695281012cb2f655281013d661ed92c1013ce61e992c1012b32df58ec1013be61e98ec1013b661e90ec1013ae1e590e81013a61e550e81014d3193b4ac1014cad93b4ac10149e98fb4ac1014bb193a8ac1011eb2db68ac1014ab19368ac1014a2d9368ac10149a59368ac1013eed8f68ac1013e658f68ac1014a650f68ac10149d90f68ac1011ab2e364ac1011a32d764ac10119b2df58ac1011932d758ac10118b2d358ac1013ee90f58ac1013e5d0f58ac1010f32f698a81013d5d0ee8ac1013ce10ed8ac1013c550ed8ac10139992ea0a81013b50ee5ca81013ad0ee1ca81013a50ee98a810139d0ee58a81013950ee18a810138d0edd8a81012e192e94a81012b58ee94a81012f50ee94a81012ed0ee54a810129d8ee14a81012dd0ee14a81012d50edd4a81012aa192a4ac1011fe18ea4ac1012be10ea4ac1012b590ea4ac1012ad50ea4ac1010ce61e98ac1))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x40299514117b1350b87438042e1d0a010b875480402e1d481007643004bb89f002e5d58143f0b95438044f02d5086010b543180655358ac1437621a053a003f742b0feda78043fb6a2010feda9804cd000000fc147f3ad36536333f2eb5c02ea1d010ba8738042ea1d20100b76340402dd91010b76438042e9d8e0142c0b73218042dd0c601a76d95b048dd0d9486814ee017bfb2ff6ac1017b72ffb6a81017af2ebfa6c10179b72fea6c10179f2ebb66c10179578b2eb662c101aa327b6de8101a9988e63b6de810188663b2de81016eb2f6a5e81016e32f6a1e81017ee632e5e81016df2ebf5ac1017a7a5ff5ac10179f65fe9ac1017aa1ff69a81016bf2ebb5ac10178725fb5ac10179321fb5ac1017897ae61fb5ac1016ef65fa9ac1016fb61fa9ac1016f321fa9ac10199b23b6da81019916e21fb6da81016da1fb2da81016d21fb69a81016ca1fb65a81016c21fb25a81015cb2e769ac1015c32e369ac1015bb2df69ac10168f25f69ac101686e5f69ac10169321f69ac10168ae1f69ac1016816a661f69ac10158b2f6a5a81015f169661f29ac1015ea1f2e5a81015e168661ee9ac1015d95fe61e9dac10188263b6d681014db2e3696c1014dd4d32eb656c1014cb2e7656c1014c32e3656c1014bb2db656c1014bd4b32eb596c1014ab2e7596c1014a32e3596c10149b2df596c1 0x10b36d7f8fb83f2e62013bf6216290610620fcb7580402e5cc814efb7d984a06df6616814eb4d7cd3e6df65928100ed965053c47b75d64b0455402e1d0810af1ab2251bf5e752707542180428aa6150a410029c035951416a7169b87d64b06e1f596c100874360421d0c20108754380421cc8601543620b065ce98ac1eda620904047d67d6a5e990e8146e13e13414047d4b10e10fed988057a17c02a8000013c17daed49d0d4fa5bdcfecefcdc43f2e1e0100ba876046a4f842bbb69d964100da870043fb61e01583f2dce010fcb748043f2dda01b76d85b06ddb656c100ed85507b6550a410a95438052e86c9b6f4212e11a8ae81d90c601b7d863a07b654824100d9525050c5482c152d076310804bb80302e190e0132df6a0e81b7da84a060ea54a812755690b84318041ec046114e945c5a84eb42bc1d474ab1804605aa6240fecb480590fecb680565d0a01a150a21a6164141b000001fc167d3a93a107116d4a70ab0ba864807b6a19641010e8d9976664383e2008654504b1a71650f70f10ef5734b306c0b762180402e1950100b8646042dd086010b84218054b8a3faa9842090615258ac1b5c874a042d50820100edcc3ffeda654906616992c113f3802e1d5012aa0b8543804043e5ee0fecb780530fecb8804cd03fb2d6014af3ad3793390e9543fb6560100eda6504fd4000017c1) (cond (Nat.blt j 8) 0x54c5882c13bf0875318041bea5d4ca4101a812c05b08815b261698ec10853218044e54b04e89b8ad1ce938821d0c6011428c2f150d886c10720b70853108049537621a04a001a12a400001bc100ba976042e9d0e011621311f65241322662ac73206606767266a08754280769f992c1975a64b066369d6810b9753805d4e98ac1015854b59d51941e50dd9e42c41e051301610af1e500b9734053f0a9262990e8112a00b9830050d85001d02b51a52c56cdc9c4982b99c51841d50cc3a99d5a9d9ac1983f2e1a010af0fcb818043f2e0e010fcb848043f2e160173c1e400b9812054e6e36a5281b8da95a0402e61481cb7ed6b054b53bd5849ec9de629906810f207623a23607c1fa52639e994f0fbae365d281085421807b65cca410b9731804406207b123317620a04210c420100cc655298ac10b94308043eb9950c241372d97e65b042e5d5201002e5d0e01127141c25d298ac12c21d08601d97e64b0588c0501b4036989410064211050c5882c15a90b50b73108065ce886c1ed9742906e365ce81013918991b15b9b88fc0d00b8736042e0c8601105e83d4db82acb803f2c86010fcb43804aa88b96d97e85882b08b12993f82fc03eb4670bb4af0b15212371e51f90be0fcb538043f2d5201b5d983a06d7661281983a62b053d3b69886410780e2013b03a802e1cc8116f2334e501a6e2 (cond (Nat.blt j 9) 0x10eaed97529059d878c1e8310c42010873108071365ce810f1014f86cca2d388ad06b29950c2414332e71b6017a101f077800fecb205c9c5ddfcd5b5494b9d4cd3dc7d47dc026150c12e21720ba85480478832dd8e017f55f01600cb7438046b7da86a045acef0f8150b843080432e10e01162436520a053cc59805aaeda8429045bfb6a14a41185b5080fe01d90c20113d438520a0405a56ed4bd6f16f90f14af166386c46c86bd3944c84cc6cc4ac02e5d0815e01341687e463053e4f64f206081f9d4913a07991e87a04ac4d884ec1375f02e81711c2ea10e013f313913a667843921b041d0c4201135316520a057a82e18c6011645af016c803b655415b5a84d52b06a1364ac184a952a044e59e98f84c06cc4c84d44ccea10802ea18e0101af92b9b812c01b18813f93a92a88e86985cd6995a05d5de0bd05d8bc12a0aa8b4a417716a0b87318045dc02e1d10117700c985405194fcc32550e0116195da84a0430bb0f417c07b05431080403ad984a62b042e610e01001893805f05ac8c14f85b0a8128003b6a54116800da952043fb6520100da94205ac92882d91d1559da15e05993c17c9ad819419819c02e60c8157f00b9842041a5e98a653a04b13b6a95a9302fc9fc98ca7ef43706c14e94e841ca6369d28107216b0733e4da7e65b042e9d5201002ac3905b01b02150c601 0x163e5e857e00ba9810550bd0f10b31fe0b40ef22d07256bcbfed8a04280c0754208048b96dc2e1d4e0121888ed14dd0868162b2f11f6643a21b06990c42416f50b5310807613a8ac1b5d843a040234b5d874a05b2b8079008242a14fc7c81906e16ec183f2307b1a96542904790036594010fed658041ec69802150cc1061b4cd46b08007542306d5358ac15f36fd22c236019802a09a1fc01e9e808e86c87c15f818a826e2701be1ec1bc07d01ea56cdc665009854704186d17033000975400432d50e014a6007d028c98ddcddede95ec425508601062e81cc8d03c488c18245ae0ba954805000db9510597655281b7d954a04dd836550e010cb9548047b032d0860147d6795295e5b4d952a044b4cc0021d50017250bf1fe0680875218042f4af1d975a62b045f04c50dd882816ba0cb43080654e886c1b4d953a0400632241c7cc18706a0061f1cf94b9e80e2c0299494113c0a6985a62b04c9ad3660e810a533b46d0cb4318053810e148681001b08b1ce14a1488acb2ffb66815fd00cb98404c984a63b0418801e9009654304036595015285727e8061f9eb8199873252277216f00d985407b654ca4113a5ea614ca41ed654290510085430057fd18d8fd8ec01950d41060a432e612012f5d9ea65a072e7996c10087432053ab2ffaa6810087536050e003a989416b3fea6209042e54c601)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x449cb9dfdc1a44d8dacb5e90ed302f56d56dd100842120567f25e20b98218046f0a989f0eed8c418a76bf064f402150841008542304900985240402e1490100a985504252220aa45d9b1af246fc5886d400ff0b55ad246d8afca81fbc1844b8d8c9d8ed418a12201b21b11a76e11b51ff224222003f8af9fb81804b4d8803b698c15bf0e300fea65042c96c96a861b327d2733b2670061f8e989d0697f9950a41087f06b86b468daf46c47ec8807f806b227b0fa2ba7ea704a4cf89e8466e0b05b03a42721a30b937a064edab058858d6f8e896a06c49c4ec1898187c6b44fca97542904a885bce9c6a001d94c011b713a1ad003dcadc9e1f9d912633b26e3ad66b725061e5ec5ee55ac5a45ac25a50ad3d03a51af003d8ad9ec0d99681c915a82e9d0a011687ed7b12767e533926c3ab7b71671ec064bc7859a5a9d695f856c432e60a010cb98380432e6160173c1bd16c26a13a0cb82180402e0c9017b60b85428044e2e369d6811650cb753806e35d4e81cbfed7a075d7992c100186b0e92a97b92c3e0cb58f49a8980dfdeac4ec4f419231b56f753d7a37a55796a31e87eb57707f0b97428042e5d4a0117f539b8d975a0432d486010cb8538054e1d0a8100b532406d765ce81b5d643a04791e98788011df54e5bbc9c5bb4eed4cc021d08812620cb8428055b400bc27c7a85787be22d695 0x11b41ac67d0ba65380428019b76ea7282ee1be1b91bf57828007f066d85d4cd4bd818650b71a43b92ec6e97272f56253e56a1061858c418770700a50610a30a41b31ef2ed1bd73b1fe406f89c4fccf255dc6e02e950e013216bb6950a4123f7e70a623e0eb0a40f0b8d543a072ffb5681cbfda5a0755398ac1da7fe6b05ef8016d32d2ee2e44233bd5f7679060f42bdc9c1865b8d754a049b46b5d986b2e369d28152d7e72702f81f81af1b0db7532907b5d4ca410cb7548041f800a9167327060dc5d8eadaec18336230762bf00b8544041c07bdbe06b81d07f4b9caf4ff0b99ba002e1910106484ed57bc183d1b62651afeda7429041dca265543610b05950c42411adeda610905ed660e986c1b74d62b049135b8d743a041d32dff9ac1d74e62b05eb0013b2fb6af1b5667060ac1833db7542905d5298ac17b523e1f31f577d1a5983a21b046942e0c420106c06bed75429041b007c7b04d4bd418250771643796a92b565bbc8d17dc18b7060857c418375e30eb0fb5eb6983819691be2ad0b98538043f661601538421a0432d4c6011fa1ab6f73ed0dbcff65d0a411e617a0702351ea1ec7740fd1ee0190b9421805ff81c1ba08b4196f23013d3727fa5ea16b00a9845058e44b4bb4182f1e21b51b71b8153ac2e50c601b5d943a04ae365398ac177a01e948b8ad86d44f006e02c032e5541) (cond (Nat.blt j 13) 0x13770c186d216d432dcca0101237306695adcea418ad67d1231fe13a0098541046d002a194416a91bf37f29ccc18ddc42e98c6013266a64720ba87180418ad6af1ec7a1064946bce8ca6fb5e937a2f71e11e200d36e7ec6361353246a42f3064906f06b8e8818ac0fe24791eb12882e90860100ed95304df003fa5541379062c41863060ed68f69394ac1b7da43a04073a76e1cda1ab0df8bf99f91a8da84bcbb43e018a66a800b87460418fd1b51a737b6b9b8d954a0418acb7da64a055ad5ecbacbb4bb8bbdfecbc16ed8ea4868126fb7da63a0400f21b03700628018a6062a018b233106581cc81b0196c49ec9be92b0186e72400742100431d086013f23e83ea0cb87380432e1d6010cb87180432dc86017386a84605b000b732404a88031d51017a6ea6542905faedf550e810f9c7d965a052aed5368ac1954da2b044832ff656814b67fa9a81d54ea2b05f8006ab06484c80186b63b0e11bc061bdce45fccfc187f1ae27e3e32ff6f32f64350a92362c9b84da2b046cdfc9f89a90a8c2e990e01149f479d72a023962b13327e16a23223c1f123b0d97538071765ce811e80c53108040179339061a42ec6a0ef418656351b6146b89f8be437ed7332780a3066e89eda9418fb73b326221226225082a189c4bc89088c0178338061a02e869cef0be04b84d62b05fada8cc90be0bb81863633 (cond (Nat.blt j 14) 0x1531a60b0428ee3694e81b85d62b0432e0c601318520a04006791bd1bc83b2e12010780ecb7380539a12dd4e8198b754a041a8007d2cad83e1d97fb698a413d2b01cc07e107b069f0fdd8bc1e8fbcef818394bb4ad6e762b63f27e060d41a736c2e54860137406098ef93c8794025d48c100b97540419ba6ea6e80c95218041975066cfb6bd96c1060a8a27d0ba53180771d4ca4100b75350769d4ca41fda5329043b1d52010ebecfda7a072fb69e813ad01ecc1b5bcc3b6a52013667f852a2783af006543704573300da623051e8032e60010601ed7e92b826ffda620904190fa018c18400674af4a75eb5e70eda748043a50c601094310805ca75d62b049a5f790a403a6110149365b3e201eec1841a623bd5f50603b54736ad3a40688418315f10698002dd8c0106580193e005321004014c84810054212040150c4810095425057fdfedfe5fd59bc019484c167a4b247a0075325042e9d4e01061c0021d510137e5f747f56d263066cc2a10c60109843180402e9518100a9847042e90c6013c18705b85b65b298ba54a066329d2810e70c943180418e5b9ca74a0403255101b9da54a06e769d2810ecb98804af01872da7f65b055ccea45f83fb26201cbfda4a0727b59681532fed6209040422b7da65a043e4032c6ba6ac3ac4783780018b31e33a312550dd44f0cadae506ab3ab477327 0x10f47bb47d47f1c1d91b1e9c187b46e47200183a0f406891306583fb654a413ed0628c1af446f4fb95da62a051f0ff4036a194115194fec3c0036ea4c17b6873a92b04ba43b6a1e010018330619c3b42b819ed353f419a34ef4f50ed984804f98187c06bb51a10bc1a3e068c1ee9dc8183c061b0187a3f133b585a81a6a4e84ea12206d353c801d0c481a97310904ce019b4061b8d0ed973804029880c185b974a053872fb6a6812eb87b965a07fb6882416a822f975da2b04ce00060f0182806b8d0f8ef028c19e267a6760e14364250a2301a4d068e8600dba61052fd2ed3c432dcc601065d9ce5486814e10cb97380400608c1f41901abe4396710bc4314ef7293b7061a55ecba4509543180656e9d28195ba64a058f9e880068e5ffc2e41e41801aba43566d0b842d3fc3b306194ff54c489018418819fb72b7294eb725066dd5dcb94183b00ba746059c00259514100b9654041a2e060069d8025948410098623041a99901aac678061c99c0adc32e152016485c25d4c60144600cb7440469c89add758ac10dcb938019a277847000ba940058bc2ac1b0ad407f40ae3a83f1064066232060b8bf4ad02a82a51b829d7b10b819c07f30ad4bf6f92b000da75504fbc186a3a60624f27cbd3fb69824141d4a982c163008196022e07f16016162a002a5c9cc065ec1d652dd4e8128194197c2ae))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x52856d4aa01aa15fb369063855bdea5f8c182b06cf1b84aa4227e0a206cddc8418fb3603b23760bc0028a576a52810ecb95805ae9ea87c402e5d10100187e138077066901981912b10c819418e447b47c5b02a35f636456a7a47be333068d906bc14cf41f51c81fa5769d28100db95207fb69da417b307022600187a134069e0a810b818e05f23606b806aa002a188c100a95230418224754765aa56477e0e8060801b2a6f6063a1bb91e4cd4e9de90dade8828021d4c20133827895ba62a053c0612c98a620a054e9882813340cb9808043a9eae52e94e81067f80061c44ad09418b746e46f5a33327f96ef47277d06a9d4f5ddccb83a41f0398887fb694a4107e00186f1290689d08c18b55e7335062ac1a6d062b51b11b5685ebdfdc1a01b2806ca9fc42b83814e419019bf0cb981804ab07e4a8432e5d2010629d1876e5d4a41375008543604dc0ca8cc0025508416e8062e818e20c97548049a84db953290418c5f41c8dc02c09dc3f8ca41d53903b254e010018661203fa062c018a042517e069fa629d528136e1b50698c18ab5bd32b0628d18918d5dc2d5e9559428819b51cd9c03fb58c1119fa629886811b4064c6e5358ac1003ec2802c960ae0f72620aa32100b9751041a40066bc1a2d0f043876936ec97d65b04c809903b25d2012feecfda9a04bf02bc0060ec1af64713ff7ad 0x1632098532804d006b8021d4c8100b753004d0ecb538055c58c418b90001d4c9c17bd098521804306899ef98aa16dd0a810069825d08601062be62dd0e8185b743a042614c2010985318043a614e01537620a054c5d82c15640983108045e60ed086816a6001aab063d42b12953bc18bf0765438052a01868065a83ed4b01ae213b0ecb6380568c1af35c1a7906b8c1b6906d9d388193f063f53a001d50c0100754320418e77ad0649419b71250097545043800365d5012f206b94800dca61055f15c9680bc81af26b8068a0036e18814a30ecb438055c81aac4ae6265764a7063f03b21ce014bd52decfd98a06d725d2814af0018e8069f9ee802e9d5811bc07e4774e1064f41b3b7a34b6063e419ab6f100a754704506ab262e9d6817bd098543804b85ba74a040069e05a01e51c92f1b98d8c19fe13f069f1ee1f912c92ccee523b34b451288288825ee82e1c8601338065d51ea6129cac133cb5c984a043b6a12014a47b806f0018a916306d910f52fc2881c419af070063bc1bd2dd2981aa7060c5fa418b36214a736f5bb0639cab8c0e4060ec7060ad5cc19f9069ddefc63684b033847d85ba64a043b2616010ecb85805ec8cc0eb83e4193406bb5ca64a051fc0062904d5eb90e03d01b36722063f1294ecdec0d982f8198380eb400628c4f4607c066a41ac1a52c50dc1a818e94a0) (cond (Nat.blt j 18) 0x1428001b290075436044a54895b018e66ac6b642e53253d47110186a470314dc18e0068d8512323e4271b1426476001b2706ab41b2b12852156b0679c1f96a41bf3069dc1a75069c41a7b060b5aad0b54c52d725f592c16782ea068d002150d010ec9758058e01854ccfc83fd0c369fd92c1069ecff94edd0a8142b068660001b21065ac5c86c81e419211224fb5655fb06dac183d0780d7547a018615a3429081a715354276694b4001b20065a85c46c41e019201214fa5645fa06da8183c07700b65450554c1aa506c8c7996841bf256b064fc7521063eea5d08241466dc97429054c83a1d0e0106da0183e5ea52b068a830639999001d50801380060e90892b4fc4ad10806063f833790f51c006be4192f060e50843e93cd4f558818f35e74626a706dec18fdda643190419e00689894a44a3062a3725d52413ee0e8753804c550828137408bc03c018a1524003b25ce015bb06485ce5886810b964380418ab010ac021d5181da65429058d8006bed9e402e5d0c1063998f90d41a3a004f01b68432520060ac182d1b2217ad8bc19a7063d418a347e1c1c81c4995d52982c1425068e1f818d98f20ee90a8158260c860106981ff1d6990e81087532804042c060946b179418ef06d893e818270760ecb83804cecdbc02dd0c010620628419a313400b8541053b05080308068bc01d4c8c1 (cond (Nat.blt j 19) 0x45d889c5dc990026b5b2062f42e0ed8edd38018bb26223b98b753a043a610e010ed62f83b521a04991dc00066b41967266063e5fed7841ab35e60019ac1e70c18ec5ba532063e001950c815bf0019be06dd09908943b019741e512217566e56e06ef96e03ac18b00760ea0aa0a806be81b780638080c98538040326148106f9802e6150100b985004ef84802d04859a018b25a5065b1bf9b901ae0065d01a38065b81c6336c16b5bc5a00fec8580419af62342fb5c873a04194db4006db419b723d1be1fe0e5065b45b959d6c599c1bb7062a43901bc28c2841af306dc42ac3b11c019a15ef06d066067071816e419ad0653d8ec1971076068d52414f83ad90e0107185191d6590e81975a43b04025d4d41975a63b04214c82016002e590c1065d3690c42415616d90e8100eb96404f881a330f4292cdc8418a5303ee1ce015ae3fa9a8113c068cd5c6e3fb1a81720480065d41bab5a8574561064ec006cf819a8065d08b86bc7bc2d8193e072225061f83ae5d60106efc1ae306d844f94dd68418fb065841981a2500da64504036990c1069a7aff6a6810c76438041c2e064dd0e03fadce012d7a84cc0325d4815665670fec75806e325d68100ec765042e14c601985a43b04e8a90f486c10b53208041a20b5c643a05ba40065915e0bb7ec96a07725cca4140193a469859643a04c5d08281 0x60edc868183a621a05f801af000486e3690a8106ed002b76e90648c193d4b2070ac19215fa071dc1aa706517506c9418eb27e06cb41b2b06ca42e9d4a0172e6f6ed9f65b04187558021d4881cbed97a051dc1c2f06494a85ac53ec32e14a0106bc019e00719018327340ed943805157432000754250401d509c1975d64b069d7592c1271071ecea49801b27063f488ffb695241edaf64b0432e54a010f1062b818b0181b60127143ce0ee94a8106e96e17592c1b8da52a0418b7379001b2e063a83c03c40b9da42a06e57592c10cb92180418ac00a841a71062d57901c6106bddbe42e1d4a0106ff13a019ae72206fd018ea061811909b899d9f81abe060801af46e6063c90ee12dd4a81062fc9effb2dda4106bc1ac018ea064901a6006f881c7440182406c88261086015af2204f506ccc8d49d88063b432e50e01b9d754a046809c3b5fd96c10c942180489327b5d28122b7a6a74d62b052a8027617000b9746046c0ca87ac88253694a81061e00067b49cc4c48d01b731f4381c6b071a41afd5ef3579d6d81bb70698c1a35063e5a94bd12835950c641f654319069950c641069b81af4543761b0418bb071ec1aa76af6b56e75b62394727a506fac18e14e80ecb548059b02ec7b96b41aac7a24e67f44a71018a27e083b752a043f0260c82017240c7dc1b2226306e8018bc4e14e31757f0))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x173c37227353b3fd5aa859543a054e4032a73c065d8bcc1a387a600cb974041c6b065ec19f70629d61bf1e0201b3f32543a621a054dc01d8808195ba43a04698c85ba43a04c61c82815a206fb8a86e3590e8100c8818a0068c1e918d1995876207495cd0196e071d8196c060a0a46326895ba84a04029d09410629018418a2064805f41892ec5a418002ea14010ba8538041be8538721a04da6e0f58ac10953108049e0c610828102152dcac13b806f88032e15013634364b254ba72a050e1c8681063d402f463729cd0d8c1a2272606ea8ab07a01cae769d6812ec1e54344e61bf2efa54d62b0727b6968100bc08adcc81989dc700bbdc84193b066b468c2e948601066b90e419bc63134c00a75250499002a149c1063b018ea207061a8dd818701a6071a14d019fafed654905db5f16827e06e84506d9418f106195da42a0419c9c4025480810cb920805ca80071e5e941c2b53256062153f3b853e064dc02e6063a17d5b914b89ac19f42796802e5065ac19b30819ad0639dbd57d0ed5b8c8809a802e412b00a75450419a300a8750041c7406180db1d17c12b070f8193452a3b4067c1cf96275081b3c063a182802e1067bdd8c183f17b064cc1865071cc1c35064ac1c255f352c539742a60b057e94dc19303b0064f81ba695b743a04254c8601853a62b04ef04f560f906ee458402ea0c81 0x4bb01a72074f01aa47a80ed9608043b6546010ed9538043b661601cbed98a040365954143d985a60b0432e1c2012b4951a60b0539832e142010875108065d6886c11ca2c2e59020106c854cd9b650e982c10e16e50e8157f00dc019e0068f9afd79c1d6c0738818c19f6072d0c531960b055d84d83b65d60100b97520470ecb75804a9cb97da64a041cff00a640507fb690a410668e5f690e815b5001d3b0063213050c6982c1060a58a419b5068cdad16f1aa15c99d01d61067add8c1ab310a803b6a560112895a621a0449182245b1066d54cc0362072981a782e7060816e96ec0361072cd4541cb973f6a45a9069bce7b906acc18211ff09890b0f100d801cb24d4072e16a01ab2060802a87f819e653b73e00da633041a6d07589dc419ab068b41c5132800db950048a432e54e0100cb9540419ba95d643a0654e982c142b0cb53080558d592d4f58ac106db8cd159d6d9598033767a072a4a2c1caf57f06d77d06aa5fdc2842dd486011f43802e5d4c17330698e997592c17ac071d819a67660668025d50a015f6536074b4ed158019c193506da41933062c418b956c2f1060e5f2e600b9723053b4af50e5c8681b8da54a042d41c2c32507606f986d039c032f0728402a580c10cb9608041ca5575069fdfb41dc7adcac1a3b1230b073f065e419fb063c5f2f61019f5064bc02988141) (cond (Nat.blt j 23) 0x1062feda2190418f37edc8ed96a043fa1d60100fec840400748cfcc1c41da90ab00dba63041822072a1fd01dee06b801d6473562162a0949ca6ad7e806ac88b407f90764b4074d43b6596012818e806fd819b853f653a21b0509e1ee54e8197da65a055f0c959b403ec06cc81d3006dc01b1cbc1dac7e606d33806af81da806bc01a7232706a07688291fd003fb6941068ec1ab96fa074f419e30be066ec3801a81df3417e1545cd98f41b41c41a257699281965da4b041c8280029901c10b96538042e59420187b943a041cc0290c14100a650506593486c195da43a041d90420156c00a4105057b9796576906813bb56d73b951a041cbb001b22074b9ad97a01b6a061e81a81cc0076bceedc3c03fb6541619077881cfe681d76942a60b042b81b3d57107406a9c1d2b000002f0650e886c1281cd8d5894187b0d9643805698361cc6012f606bc5eecf841c7f07284195d6e50e815bf141d94c6015baa965329061f659681001d226f31ec5b64e50e965380403ae06ca0ffed9629041d69fed942904a2c1db4066901da8069e81af0073c01cfe6ef6ab963a21b042e58c20100a630504186b53862963d0729cee41801abb0b86408072e3a9ac141eb41c715d6d56d91f6dd7652c1b7d965a059812e8006ba83698860100a6207041daa073d01d4197a0739802a5d1416e407585dec2e588601 (cond (Nat.blt j 24) 0x100cb85204e9e1ee5928161b8dad446e162200d974505d2e58a810fb072a14c99d5cac006fadd0ee46c17b50ed9748041d3b0729552e58a810d6bc32dd4a01072e518403a0b75da2b05ad8032dd501068915fc0075bc3b659201064e8036e88c17a03a73a806194dc81bbd0e25200c84318056c723b652810669c197b741ca9c96da2b061f25928187c963a04db1991bf2dcf68ac1065a41d2d010d9de4e801c019b606c901d7a070f0dcc19fe985a21b041fcdb91b432e146016a363a37085b964a058e98e01e2b067dd8edaa0006de10c8183a3674e806dd81da4775072d01be072c64700cb9640432e59601060f86d432d90e015640796ea06bbc3b21d6017fcc8eda6a0419235c0074f01b7242c075f81bba726077901c6c76f441c260097640041b6f739060cc2c432e19601076a0182833f4e00af4ed64183a07380182c06ab01ab0365ecbfa9b05e36a50c42410ea54c42412630ab46753c364061118b4006db10981d78066b82f9da4b301b6a06ed0d720072a01e294e906bd01d6a06f0745b265b943a0457418fd070acd8819ed00a62010654e882c1431a20b050e99c0884cf99bd8b4bc82ed8a82d407f7332fb65a810fec87804c87cb65a04a001b633fd76000965410402e5514106cfc1d6d06ea432190e016f406088cbd2c0807531080589c1abd4307ff0738c2a616e58e81 0x4a903fadd601199f1cf0acc8e89c16ec037254c100c985004da83fa616013b400fea9405fa09a81bba26b061d004a706fadea01b2d06fdc196b065b42dcc82012a606f92df190e8107294aa4196f3b0276012901b2a4293bf073881ea006fa1f9c1b243650ecb87805ba8906584b901bb72bc73f14473e06d8c387b643a041bb2061d050ae001e754a1072fc1e7d06c841b274263bc3626e87e41cb89cf5cf01b6106f94193f2ba0e86438041bb4cbfda9a041c7706bbc1b6d7ee6ac2637337be13a076d5d8c1bed2a4134101baf061c7a3f2da810fe87380401462b7011ec1b69072e5fa81b214203b67be6a806beccf1b888fc02dd0d017b906ba9bc41e76076f81db06f32af008743404ab0ab41ba3061ac4b81ba9081b73063c4abcaf0006ba04b1eeda941afe076f01dae73b2af6ae75b643a04ac007b9078d81cb443d5e106bf01b64076e81dac06bc81ae606bd81bf65fd077fd9d43b2612017e46383f50ecb748041ae606db1990cddf859a4cc1b89ed10b4dfc0473073e41e3d7fb77d7e706be4eb82a41af506b06b8c1d650769c1bb77b67a106d841db707794187b061b43e0ea03e41881bf352906a62e067cc1ceb077c41871781971cbed94a0540bc079f01c74feda109057ec1a3714183d5c3210860184b962a052d01caf074bdef860c874380403b7078b41bc8bc032e1c01))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x106ac019644b6001c654eb06ee41e2f078f4182e060d01c6f071e5ab8eccf950950d41de107800b94320418e4078068a81d2a13e060e4599bbd5941aae013a4182c060b419610669c1bb7072e432e1d201060b4182e060bc182307ae01afe06ab01c3806091ae01822151b418f0065f018e416d630081a2a074a81cbe060ddcd9af404e706ed41e39077ad8f018360749c1d21b4d962a07b67e9ac10139018f63b0069881a6837e068801974077a18b2d3698a81b4da72a050e01ae2013841e73065fc1ea50668c1a3f06d857a418f306d9c1cb1078941e27077dc1b3d06cc50075a5e95e9ddd49bc18fb1c1b3337b06099ac81827067f402e1cd01071901af2069901af636f765065c819707f3065b1db41b2e3ac073b9addad81a600ec98380458c5f254e9cac100c984404de8afad7250e8106cc1ff0f9c04bb077fc1e7f065f5dfde85dbc9a5bd9ff81e7b62d064cc1e6d43b37c00ba8420402ea148185b973a0529802a615c16e2068de54e98ac100b94300402e54c8113836332a06c88196e0649002550d416e9776001c2c065c1fedbb9fddac01b242ff012c41b3706dfdfd01cef436381ead7e006081af8fb01b237f6065bcbc81be52ea072a4a98a9c1bbf061dc2078d41b7176d76c001eb57f5065b81bbc06cd01b36077981b2c06cc03ae1d6015ba7f70fb87580403ae61015b9162 0x41ca507a941eb3079fc1dfd2dd43b6ba7dddde62b073955e01ef507785eb050659c1e2b0c7e5c063064074b96da2b044b84c0196e073b84cc59c4c8192e068d80076fc1be500eda9404193234dcce4c18c3d41b04b4053d07bbd94a01c18f3077e41c71073a41d7b074d4cc818bd53618196b071f4c8c32590e0106889d8cde1badce59068137aa64d21b0725bb4ac1074e40071f94e01c7c13f330060c83b2e5e01062dd3077cc1bbd079ec321d4e010fc87580492fc2fb330335071d71fae5a81074d0490cac49b23fada81067fc0071e01e7606498d9c3a1d460113d070f46f95981d3500c76440418b0c7eda6a044f003b21d4132900c8752040076b01ebe31ea01a22068981932064832fb69a8100eda6404cfcd943f1d72d8e81070d61f2d9281072c81a2853d0fb3b1fb592813cc880526079a832e5d60173b076957bddc01eb707ae41be50798d9f94f0ffc1ca900975430402a5d5410cb9628041dbe00db96504036e58c11f84a51b80649ae57692c11e30cb9518051067d08759621a05d6508681074d8adb9fa6b0572a075cb94a047067e01de2063f83b42b7b3f6e28107094bd14bb1fb65281001d771a30c875180432dd4601063e41dbd85cb94a06e5368ac1539421a05be41f1be81cee2bc519320a06172e4e81b93da2b0404ee073d10ac5ee546882c1179001bba060bc1cac) (cond (Nat.blt j 28) 0x43d419ad0668c8a81f230618418b506384049fd5b8c19ee001c21066cc1e69071ad3a41b27001c7006d9819b406fb81d7210eb818bc46206ff81eb807ad81899cc1e6807b9019b206fd01d6e071a81b2006c990e93a0ab1b8d39c02550d016e0431760b04aaca981ba02a4001c6d06d8c19b106fac57ea6e0062e58b802614c813fd06ff819ae0054302049841d694e3743a60b04007bbc1be527e0c18b5854a62b058a41c62066a8007af41cfd4a30719c1b3d070e41cbd062f018a7430062d5df83a150e01062a018b30639c03a1d50107bd41be90659c1daf754b62b04206be81db4074f81976066881e2a001ea107ba41bbf2780bf07de1e811fc03b72581068c81c6206ce019a606f801bfa07ae8ac90a81e2a52c07aa15b41974076c82fc7e10b4bdc1bba13554ba62a05ac805fb066901bbe07181e94d115acbd41bb8063c9ca99a003f699415f574ba62a041da452977f7ee77e015bc1c3d06ccc19311727b69e811a44f3fea742905ef97df27a9d68173f015ac197d06edc1c39da7542904bd14cd5981da07797e8778001ce356907afc1efb077a41ca3072841f6c065e41975077fd5818e8196b072a41c7d073d41da707584cfcdbc1a2f063a418b2071dc182d562064af6e5cca410c9753804325d0e010c9731805dd36e5d0a4136b772025d6e92c1778071901ef6015841c21 (cond (Nat.blt j 29) 0x106fc158005e9079fc1efd07cb5ffc1a39070df2fb65681064ac192c068e8032e55811725758ac13650095212040067d81c30067d11e81db02f60178c032e5d8106a80192807cf8d941c34067d01c2e079e15e9acae75d0a815ba7fded7f64b041e68c9ed75a042d4c8601753d62b05698cc4bbc1c14cc00729019ec079c81ef0070e01caa06e801c6207c801f2e063fdbc5bd5a98a0db54380402d50d010649dbe402dd50c100db7540402dd4d8106885252200db953054fc02e6158107cb4d8c1c25066dc1c81b616d50e81077c97e81923063001ef767d6ec071ec19e3079a41ee7070bc1ca106ddc1cfb30346a252bdee0867653c66f066d4036e5d4106f06a5a9077c17e01921061016c4c881fab0075321041d206e9072f01c78067801c7e06dd01c70070d8186c6706a17f7079e847a5094d53ad1c44ec1cb6062d40071f419b50e877f066adff552e18a81076900071d419bd7f4079dd9f81c7b07bfc3f419a7066cc5a818f2077b418fc001c7a06dc01ef06761dbac5201e786e5079881ee0070a01c6c46300854320529dec1466e54306b5a226f066b41a018e56990e81077a19063e405a9071dd52dd8a8107cf81efa06fe03e1f8019a606688197c165260077a018f77b77607b6b74da2b05391380699fd56cd3a005a600b9750041ce9063a018b3166073b49a819f5063c81bf3 0x1068cc1c6d07594192f077c41eb719e95bc9de97e1bc41da16e41f807dfcd6ef064ec183d06388187a4fd07aa418e507ff41e7f079ec1c63060b01e3f06a9c5b01c072e5062e8806c37f0c9542804a5fcb73d62b042070ccda46f405fe07ad01abc061dc1ffa078f1bbdb85bb8183a07a99e881d7e064e13e818291692e200db955041c3f00cb982057cc1d60064fc192a7751f307de81a2e071a1ba81e76079e82f01ac18b5b97d64b04325d0a01117d8b8c195be002e549c1b5d742a05959bb8183170c99a4265f1065e00060fc19b96ed5f0060c01977325425001ce407ce81e76062c42d82d02b800738c1de507ce41c2b007542204183f0b4064b82c82b005f31c193607ecc1a25071e41de307cdc1c730718c58c4cd4b81fa576506dc52fc193556912b069ac1d21071941827069bc1a79060a5bbc1c276f1081c29061ac183e32d52d06ddc1ebd06a8d9adcedeb8bfc1e2306fcc1b2d13207bdc05f212a071901ab007cd8186b6ed079b01bf8974a60b04d9c1fb906ffed7690a816e207bc8ce4ce14ee90a8107ae42e60ca012ea060a9fe41e76017b41fe3071cc1dbd07cc419305032d50a01064e4193807fa01e6c079a81e66070881aaa064c018aa07ee8193206eb81a64068f81f68070f9e9c182043b00b75410418214a21720cb7428041a3a3ae070e03060c8cd01e201c22fb525)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x1062e165ab019a41f41dc1d01b27066b019ad06b84187d06912907eac1cbb3c1ce707cbc1a7b072d41e39071fdea96bc029d08c1075a81a78078d0ea41fac074c018e00e6123062cc1d01fb5074a81cb00a0f81fbc072c86c06072b81a2856b075d8f841f643ad0c19f6081e7c3613af5cd913b13a12900078dc1c7d069dc1d2f078cc1ce507cb5bacd99ffc06661be4e70e985080574e385a620a0419f06606e8001fa7062ec3a5d0e010a0d01a74072b92a01db0067c803b2dd011b90e98518043b1d0e01067e7a7f71e8185a621a071d358ac1079c00069ac1e27062d01eb9071841ab706b8428232844fc4b14a833706d4a34ad0e983280663b2d681001a6a07291c981a680789018b10a1988072d81f3207ad81ab4070f890a08074c1cb207bf8ccc2826070c81e28071f8a2c19e618254c820137a4a20cb532804286607af81c6e07189ce52e6df590e810cb8328041a686353324b406ad81efe4b20018ac07ac41aaf0698c1dff070e41ffb98ba43a041c78069901c7e7200a181d06982c1072bc1f2b93ba42a04b072a803fb25010fe98380419bc0639c1f60072d81f3400ba922041c290ed9218041ef295ba42a0403654901077e9ca9c72985ba42a041cc23730664a20079a632dd681070ed280000c9834043260ca010c9321804ca1d0681018841964301965069e418350e106afd5 0x106a802c81d6c079b81fe207fc02870076a81cb44b40ab077b818e9075e04f81a78146f84066b419ed069f12cc3e1d0e011383325fe069b41a6f068ed2c1d6e59281064c01dac078a88226060ac18a34b8019ec1e6b072c41da706a8c1fbf07fb41ebb07ad4283323406eec9a48a14a81f65069e41b3107ed51b46dc1a7f077fc9b819b1237066ec1a3752c001faa67a38aa41aaa07cc01a7c0a713a079a81cb0076981aa2074801d6807ef96d42073b01a76320066fc6dc1ce8077f819e906cb01ebc7e21b406ef0007ea59e4d2a806aa41f2f069ec2984e41cff5b400feda3041a724ae075c81e68072b818e30a1a81de8076901dbc066ec19a6074801d6607ef01fea26f1b107fd81a7e069d81fa007d8818bc85ba94a049956c6629086810a0c0282e079c01e24077e8cb81d7a07ad92ac182e26506998bac407dd01f62064a82060949bd2c8b8c187d0018f573b621a041e7806da81b66266019cedd7692c1b74d92b043add9ffb648241079d8187f009620304ae4bfedf650e81061f16bc18bc019b42842863069fc1cb9074ec1e3d066c01ec1e01b2b066c41ae5062844b41b41faf073ac1a7d072fc1f33078e41d3506fad30728c18b87ae0eb5b318db81d6f071b4500b875705dac8e54b418af07ce0dc0021d4481072c41a2b0688c5075e41e7f66736475a621a04d94d84dc018e8) (cond (Nat.blt j 33) 0x107db81aba06b8028ae074f818ec17806ac9d07e90333d09bbccf8db51f01ab6068c000a0cc9b81ab5064c03b81f376e7001fe62e506b981f6c06ae05d81ab06c1fa24f6074f05e426e61ee0ed0a0c81ab401ad41f35078fc19e71f1065b0007f91ad160682e306b901f6a06ad81abc074e828b0064b4196f067981b72075d05d01aae335217bcba834f426b65f85bac1fa007ad8ce8196bd96ea2b04007f89ac8198cc028682e106b881f6806ad028ae065b45c81d38197b4da9b074d0aa81aac3330a1b81db6075c81da0067841ab007fd81ae4073f947a01c1df60a0901eac07980a8419b32b932706ab9ba41ab807df018f91030818e036247f2fc06ea0af002aa4b8497c81f7d0640028ac065ad3b03001a7f069f4aecaf00075b81d7c07fc88062f418377a44e9060f5d069f81fac681962001fbd0612bc06af41f6306abc28a9065a05b41aa732e0a1a41db1074bc1a33075b41d7b066f01aab07fc41abf073e4f77b00a9747041df007ff8d858b403b2dc8100b87500419f23c193e00eb8750418f007a8c1e3700ecb86048a49ec1aac07dc0912a614c641062d818304e20f87538041835069d81a64480077fc19a4062b018b322f75b963a0617190e81076ccbe41a752afe8fda6a07a3f71a8107a941b75009e52f0bb418a7001faf07eb5300dca63041aaa07cc81a7e2ad06ab81f34 (cond (Nat.blt j 34) 0x1256b5cee98a810f006a981f22001e336ed06bfc1d39063e41c7100ba742041fe2068bca07dc019650a2f819e66a20a3981d74076e82830075a81afc16a101fbe06ab18c466b800ba942041caf5a9072ac1c6b063b83b418376a806491b9d8e818f1001afc074d8283e074d1b859a81afa231076c81c6c071b9ada62e9d28100282c063d01e6c068ac607db019610a2e81d6e075a01d38062ad6c1dfc36231ab22827512d078d818265a60ed95480406e6075b01db40a0a99ad8f01c6407199df01b720b984280418bd060e828b1072941bff065c81831182e60c601064e4f841ca8062e406e306bd41d2f075a428270a2e4b3028e2062e018e86281c1ba1067f4193c063bc28b50799c585ed0192a074cc1fad5ab77a141d3506ba56917f96bd9a18e41c610718c19a906dbc1930060e1cc6982c106ff2e369ce81972a60b058f4ef400a2d472018e40c19f906bc41d2b62406df418eb13d7b00a2f819380a2c41e2f075947dc18b05fa0eda6480419e31fe269001e236bd0a0bc51819b7079ac28b30638818b2063c41dab078d41e690e80799c1ae506adc18802e590812aa07ea01fa606b89bcc1ab80629019eda9631090419e0078ec1b695f0060c07dc1bff06ff6df658e8106ae01eb05fb064a00067f01d7906cc41974067f41f39001fe8078c8282a141ef80a1c1a0a2981b0b9c1ae8 0x4321c4201001d03b21c601337073f41ab507ce5dd315368ac1ecfdb5a043b150e01001a740a3c41ba9078bc1b6106f57406cadca01fe7231db65429041e2a07e9801d4848106cc42e5c8601079c81a3c07bb828b2067a832150e0100c8654041fb00a4bc1a770095432041bf34b0067bc025cc84108880bf8cb56e80729069b028e90789c1b397f900a9835041995ac1fbe06ca99ae99508241654a42b041f7c24286a3be0c18b56680669ae5768ac132f01c90366123623218c650828100c864c6882c1b9da43a0432e4c601001a610c1dbe06dd81d50c60107af400798819f6681b2e075a02860068fc70a2b81e36078d01ea816106cb01b28066fc1a636e6063fc021d508107ec41faf07aec2877075b4192700a9757059a01afcc9da65a041b6b06bdc1eaf00c954204032d518122d061b0006ed020a0e01a3d22e1b664f00282506ecc19210a1c41d6708c901ba906bec1af306c94186a07efc1fab22b06bdc0078e9bd0283806ec81920079e01a37481f78065b428e6068e019ee6aa0a3b81d7a357b8b141dbc1396ab67906c925ee99681066d818311b607ea418775f107ac4d162079cd6c4196200b7431041e6076d76b661063e1995bb83b25520106acc06f00a0d018fc079d17a81a33381f74065a428e206c881d3c071d0507f98036e5c41074f437e05e806685ec97cc1960))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x174ba52a04894ba52a054852f4192b4f74fb7ee073ddd8dd90036dd4410a0a13e5da1da81af276b06cd13eddb81ca00028a10a2d4907406ad0197e07ebc2bc1ff52a6067a819e9520181bb366b073dce07ccd48c1dc1bb100dba67041fa85b3975b62b06e5f596c107c062e41d2e0a0901f3a063fdcf81d724f284ba52a04076c0a2c0406f06abc197907ea82a81ff02a10679419e406df81db807cb93f8196f0730a2f81fac073e93f01df2062cc1dbc2ac0678419e36a7062e10dd48681073bd8ddb85bd81fb906fec1d6f072dc18b3b4da52a04286e002879181b01aac37806de41fff06dac306d8c8a4183a068b0182c4fa07bfee7699681062bc00a1dcdd81b7707ff41b69101a828b906aa8294187c07fac296107ca5ac83065d13e13e49f01fa706ab819bc06781d4e58ac10a388bfdd8c283c0020a3077ac1a2806ac06a878807640a2d81aa70a2061e41ea8069c81de6077a828e806ef01a2007c9169c6601aa0069d01b6011a80cd5abc282400cb87204fb0b841aaeb8d965a041d6a33a67d27e67f3647a228076106a901fc1bb95a40a4841e3f06dc41ff706d8c1e3d06db41ff507a941a6f07c8428e5067f555836150e01fa654290428a326006ce49949edcd832e5c6013b72550a41db95429045da1f2e5681061e81ff900dc85704532ec8ed95a05de41f3f676074865c6882c1 0x400a48c3f489018f8068dc3881ead0a7adac41b2e6b3068d81e2f003f01bf0078a81ec1aa1223061a002e9d501060b01f2700ba7520428a8074e829306aa0a5b818f50bf06bfc28600a6d81e260799028fc078e81bec672078b828a267300ba95204988c981a2c4bd00ca850052f419ad0a2919ed3900326158106de418f8078ccf4e4238076e45cd2f514bf068dcc61882814b6735001bd60740ba06be83d4283b06fa41e2307de428fb067915995a4bb029e307fd41fef06fdc19ba068c01d35074f41ced0a6a41a2f0a2bc1b01bf9063e9ac418019224eb781db74e309e9d5bc1b7d06d94f1b9728565060c91dc006e07fd01af90f40a0e8286c7ad069a08951d8183179c9c1b6e07fa807b5edaf95b0407b367f01ecbfb65964101ec3fb65524101eb9a9407ad6bb01eb108407ab07ae407aa13b01ea5e94007c881b23001eed0e7643804007bac1aff001eea069f8007bf41aa20028b24c00a48c025d94c1001ee5007654704007bdc1af5001ef6007653504077a07d99bc01baa75ba62a05dc1fd019e172c77573701de1007b06aec19a507ed81cfe0c1d7c07f81bb83b6952010028a677606ae41e5494b06ee0607d981daa074c13ed307ce14a01f01d360649d9d0e1c19a307eb81cac0a1b818b90b407fe8aac19ef0a5a01ba807788197906ef81fb4073f01bb60a689499cee94a81) (cond (Nat.blt j 38) 0x42fc1a2f078b400c1a819a14ea4ac1003063067d000c19c1db900206b07fd00073069065060074072068681c419dc5f70748c2dc2d41eed1c82b1067fc676ed95a041be2fd9542904edc1b7707b9fb2bf66c106ce43b2a1e010a7d41f3f001901b81bdb060063601b1a497c82c9daea1681854a92b041b702aa073f01950c6010a40a8b86d95b041c6e06ccc32e18e01067b029efb84d92b0429c283a077f02ba0c6482c1431920b05eaee3650e8100207ae0018190029d94c10050a58c0141fae0040a6c80101fc01028e5005241b7b004201b780031c02ea1c81008641c76008182a50860100b0a6b00301ba600e0a7840381e3601007a8c03c1eb200e07af40341fe000c0a4b403029b600c7f200b071b00281ea900907bc00201c401c1cc0181fbf00506c0040a5c400c1af400306ad40081b3c001b2a0a4e41eb506fe449418fc0a40c29630a4fc02e9d84106cb5cc41daa0a2002881b281230a1a41bf7078c429293c1aa8063f818af22a061bc29b728207ec41bf52730f80a10a1ec192423176e2303a606c801e35573068b55a01e374f200488284e06a9c8a4708c91eec00a0341aa61850a1e41bf5078bc4848a0186d1c1832201d610e60a6f42937078b446d3c82064893b818fd0778c28e51e74ef3300669ccb819b90629818a367a001c30cbeda5a04f001a2806e80e849b818ff (cond (Nat.blt j 39) 0x43c828f0002ec2bc2a81a41a02c01ace0a106a401ce3074072f44881ba6477077e41dbd077ac1a73079e41e7b1c3b6a1a010f7b6da54a0429a311e06e844841e6f63b821a0428acb85d92b041da37ef001901f15c5a067d81cb6068ec00b507b0a90aa0a4065072dca072f51c41de5079d41b81ba0077cc1a6d0fc158e148681067d03f01a62954310906a365528100299e061116a85d92b041b780a2903e01e660020ae0e80020af070800613342072d4918b0f4002bc2a01dc2b01ec02dd944100b76530418ef0f0070a02824a86d95b041b7e001dc2a01c574d507d602ac83f007c81007de002e150016243402ea15810a8f01fbc6f80ecb6480402e18c01076d81dbc64b853a041e632039c1b6b503ac1e3963b521a042876075c0006a0a10a43e907be495f90ef07bf41ba9102001d81ac190d07906f247068b8026148c107cfc1a2e06d9930a1c52001f819c1841881b41c8b07307910f981ef6181f6e0e5068b81b6d07fe01dfe06dcc28b4076f82e148601068be14aa42c1068b4006407e79f06a07b06f0660710763e307bcc307dac1f39072857cc3a41ef706e8c20e2068ac1b6a07fd41dfb06dc01ef5076ecf068b4e068b05001a5e083068a01dfa066e828b0001a82a2106dd818e1001a818c1b81cc806c06707da81a2f3028ae06cfcb06f84286afd95209041b6206cfc1db5 0x400840bc4660040ac73236592810031c2e81a7f003181e690030b5069d000c29018f50030a8079900082d41e370025448000a70e10b00b50a406e0b60bc07a1c283b06ed85078841ce7069cc2070a81941a71066069c80502bc3802982c41b42d55073a01e460a0e802e1908100cb6440419f00cb8648041ce306ec95cbeda8a0428f6079f01df60a6a84f419ef))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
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
