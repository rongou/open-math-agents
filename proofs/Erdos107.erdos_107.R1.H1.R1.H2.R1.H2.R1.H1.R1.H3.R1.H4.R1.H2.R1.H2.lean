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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,true)],[(582,false),(2748,false)],[(582,true)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x43b6d8e01004fc3b6d4e01004982e190e01004e032d90a01004d836990a01004d02e990a01004c82e590a01004c02a590a01004b832190a01004b02e190a01004a82a190a01004a031d90a01004982dd90a010049029d90a01004882d9086010048021908601003f81d908601003a01d90c201003e81d90820100500fedc40400f900fedb4040503dc03b72d41003c403b2e8c1003bd000dcba50400ed380372e8c100c00dcb970400e900cba950400e700cba93040180372e1c100400dcb77040000009f040372dd41002f8032e9d41001dc02e61cc1001d402e61c41001cc02a61d41001c402a61cc100d00b98610402c02a6194101a00d87650406002e1d94101600b87630405002e1d8410120630098765040401840261d8c101f0098757040740261d54101b009875304020021d9541006008765304010021d914100000003c10087643040400261cdc100e00987350407802d90d0101c00a64300406801d90d0101800764300405801950cc100000007c10098725040065007642204006300764200400610065423040580390c94101400d4325040480290c9410100094325040380210c94100c540190c94100a00543250404401908481006004321304010010c81c10000002bc100432030402801084141008004210304018010840410000003bc100000df04000000cf0400002fc1 (cond (Nat.blt j 2) 0x1267ed943290402652289874329040263f954329040261d95432904023f98543290401ef220a9876190402631a4dcba9090402611a2dcba6090401e91faa98760904017edcb95090401f6a9875090401e31f49876509040169dca64090401aea9864090401bd1ee98764090401ec98754090401eaa9873090401b71e8987630904022eeda210904022cfe9210904022afd92109040228ed92109040226a982109040224a9721090402221ba9872109040220da621090401fe17498621090401fcd9521090401fa98521090401f8a6521090401f6fe421090401f4fd421090401f2ed421090401f0db421090401eefa421090401ecea421090401eada421090401e8f9421090401e6e9421090401e4d9421090401e2a9421090401e0a8421090401be98421090401bcf5421090401bae5421090401b895421090401b6a9321090401b498321090401b21a7f4321090401b01a5e4321090401ae1a3d4321090401ac1a1a4321090401aa17f94321090401a817d54321090401a70fedb980400af0fedc880401a30fedb880401a10edb98804017f0fedb780400a70edc87804017b0edb8780401790fedb680401770edb7680401750fedb580401730edb9580401710edb85804016f0edb75804016d0fedb4804016b0fedb380401690edb9380401670edb8380401650edb73804006d0edc638040161 0x4037e421920b04037c218740a04037a218640a040378218540a0402fd768520a040374521760b040372421760b040370321760b04036e217640a04036c217540a04036a321650b040368521640b040366321640b040364216540a040360316420a040360321540b04033bfecba9904033927adcba969040337278dcba7690402b0276dcb97690402bd274dcb87690402bb2eced987690402b92eadc987690402b72e8db987690402b52e6fa987690402b32e4da98769040327268dcba959040325266dcba659040264dcb8659040233dca8659040260dcb7659040278db976590402a5db876590402a3da876590402a12b2d98765904027f2b0b9876590402f3fecba490402f1232dcba9490402ef230dcba6490401ffdca864904022cdcb7649040264db97649040271db8764904026f2a0f98764904026d27ed98764904026b27ca9876490402bf220dcba5490401fedcb9549040276a9875490401ebdca6549040230a98654904023f27098765490402b31f4dcba93904023b26ca98763904026aa98753904023726898765390402ab1ecdcba929040233264d987629040231262a9876290401e6dcb85290401b5dca84290401b3dca542904023a98754290401afdca83290401bcdcb73290401f2a9863290402212329876329040230987532904026bfed4329040269eda4329040)) (cond (Nat.blt j 4) 0x4fc32f661281010de1dae92c1010d61dae52c1010ce1daa52c10118a61e992c1010bd1821da612c1010b50fa1da552c100f8b2db64ec1011fcf832eb50ec100efb2e350ec100eb72a350ec100eeb2df50ec100ee32f690e810118ae3590e81010ba61e98ec1010b261e90ec1010f262990e81010ea56990e81010e1d6990e8100fcd0921da54ec100fc508a1da50ec1010c90821e590e81010c1d6590e8100ff21e550e8100fa5da150e81010d610f64ac1010cd50f64ac1010c610f54ac100de32f690a81010d8ddb2f590a81010d2e3590a81010ca63590a810109d0ee10a810109610ea4ac10108d50ea4ac100f9261e90ac100f8a61e8cac10109a62990a81010925e990a8101089d6990a81010824e990a8100e9cee21da54ac100eda1ce54ac100dca18e54ac100e84eca1da50ac100ec21d650ac100eba1ce50ac100daa18e50ac100de4eaa1da4cac100fb8ea21e590a8100fb1ce590a8100fa94e590a8100d821a54ca8100f99ce190a8100db5da150a8100f894dd90a8100dea1ce546c100d9cde21da506c100d94dda1da486c100cca18e486c100d85da10868100ee086d9028100ed9886a42c100ed1086a42c100ec9486982c100ec1086982c100eb8c86982c100eb2486902c100ea9486902c100ea0c86902c100e9a086542c100e91086542c100e8a086502c100e80c86502c1 (cond (Nat.blt j 5) 0x40365094100d9525043fc3852c42d950a013fc00ce45a50a4d8500fd53f012e03fb2de010fecb68043fb69e010feda88043fb6a6012a1000003f04000013c12b12a92af6c3fb6620100ba8740470ba7618042e9d8a010ba7638047a06d0cb04f0df8ff00364c9410b6321804480047b0fda76d94b069db656c1ed9542907b65502410654208048ebb65082410b76218046880577ecbfdab040575cbfedaa040573cbafe9b040571cbafd9b04056fcbaed9b04056d4aecbad98b0404accbda98a0405694aacbad87b0404a8cbda87a0404e0c97ed6b0404beb97ed6b0404eb4fc987ed6b0404bac97ea6b0404e787eda6a0404e587ed96a04047acb9da6b040478cb8da6b040476cb7da6b0404aeb97da6b0404bbc87da6b0404b9b87da6b0404b7a87da6b0404b54e6987da6b0404b3b87d96b040468cbda96a040466cbda86a0404ad87cb96a0404ab4bc987ba6b0404a94ba987a76b0404fdcbaed5b04043ccb8da5b0404f943acbad95b040438cb8d95b040427ca8d95b040434cb7d95b040432cb6d95b040479876d95b04042ecbd965a040475876a95b0404a4987a65b0404714a2876985b0404e5cbaed4b040424cb9da4b040422cb8da4b040420cb6da4b040436986da4b040465876da4b0404b93facbad94b0403e9ca8d94b0403f6cb7d94b0403f4cb6d94b0404b13f2cbad54b040 0x4be81e42e98ca0100ff0bb0de81f06d01f48474004ac48d200f378534000005f04e852d4cac02ea60415a54bc5a95a306a52c0b865380549548d084bac1f48bc8b51bd1b4029084c100da645045dd0a43fc2b80368c9415c3f2dd601d96ea4b06dd768ec1b7da43a06df6596814a5a965329041d4c8601013890f83f2d0a010674ab4af0a20a3596b8ccccbcce4c8c2ec2f45ec3f2e1e0113e46e3260ba842804a1a547307808784468b137187017bcee11908403f2dda010bf016a4c8850cb76380402dd8c8106b0fcb63804017e33612ddb652c1102950fc72bf2d7013d0ca02c8b2f832e3bc5f85b24fa320b76d95b043f2dce010fcb72804eb7da62a06df698e812674450a143700d9545076a3a52c186a954a04600bfc2a400001fc12ee12a0ba873805684c8d8ea50a8130eb7da86a051951876a390ec10ba832804000ba866052ef69b952c1da6e94b050d50a42a550a010702aa0b86218042e98860186a942a0541f700a6324041d8c8601da6e43b050e004ed6170fecb88043fb2ca012af1ad50500eda9505b3382fe0b657f4e4182e1d0a013f9081d401381b614627400aacf195ccbccafc2a42e1d0e014e054036991c11353f5eda6409046c89c02e1c860100a2a806c52f4b44ae2f813645206eeda9549043b41c7b6a192410ba8628042ea18e013ba746f86e02dd8c6011fb3af))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x5394b943c19e832dcca01da6e42b05a0bd6c390de43c403be1680e13ae1ea0e25b200a765304ebd6843c45956bd4e42dc03b654c12458003fa55413b35b96af66513d2c2a5506012c015040412ff950424152aed9510904a0e20e92ef63a952a0432dcc6010b3003a14b14c151201211223a21231240b762f3b43b03b23ba3a413c13e0a31260ba874804e9d0f55fc2e9d0e0141a88763c5a612c182a5502010a95438042c4015080415210f2ed9520904380ab000ac1294e33630bb0bd0f02b30bf4f7367209019f8fd98948813b99c46124243fc48512e623ced94109053ee9d7652c10653218042e9d4e0142a007ece9c4c42a8ddceb42841fc48d0bd2f4cf48dc2d42dc3a8ab42e53c4d8765790ec10a953280400760fc1a80f90a323442c017f15f451f73fb0fe07d0fd0750f61a72bf1d1d42dd08601a74d92b0404f436a313f0b57a5fd3b63b41f442a0ef0f012a0f13ba0a35f91b006542180402ea54c13f60f91aa07807012e1a200b7544042dd50e010b74308066150c241e954309042ea15201da8e95b0404ea3600fcb98804cdd3b599418955b442d3ab62c2fd0b974280534bb69952411a1087542804025d50413ab38cd43f2e0a010fcb858048cc02e6088100b9850042a48fe62994a813f2eda420904dcc2a0bf661690ec10875218065d690ac10b97538049f4214c86014b0 (cond (Nat.blt j 8) 0x42c97ac90b87528042880321d501cbfed8a04888fa0de03214860162d4261690ac1215b8a016dc89c1f9ba45c52f58e5795ad0036614010cb8758041ec3fb616011fc37262800b863404a0b8321804ab5d863a0660e90ac1d86ea4b0559405bc00db95105afc59cfec1d108d9d18bd8cc2886dd6a4ffd6b43cbb698ca41b87d95b05aecadd9303b82d4c86010e9b5d983a06d7690e810cb985804adc394fc72ff6a68116b973a42b0769bf92c13b8b5d973a054bc2e5c8601d97e42b0400670e86bf0b70751aa0b66675fc3e862657c3f233e0087532042802e614e0100a97570445e90610e91623b70bb0bd953a42b042f432e54e010bd3e5012e10a9d52982c12f334e3a300f99f5f25fa06d5743ea57857c00d985407657b52c117ad95e64b07657a92c152452a6b92ea2a20b30873218042dadcf50ac13305cef87890cbfed7a072dff9ac100fe645053ef65790ac110ff8ba2616992c10b9821804dd80481805d42cc28488559cef55ad6dcf1303a50b95218042a90b149d90281d75e42b0432e60e01839520a06e35d4e810cb8308040605b42ac1e47e559d5ec32dd4e0100cb73406dd750ac10cb321806cf660a812b83ee1230ba6528041f4ddc01220b8753804dc4ffc05b45b65bc66c3c5903d94f84c44c8394f8863ba0bc3e83b216a16816c3b41ee0e6143844fb657f92c14f7377 0x614e90ac1004988ed8d4c4ef2281bc56d3ff4ed2634bf3270ba8728056c032dc8601b7da42a0403b691415bd7701b23f91b96b762d4e50feb87805ccee1b50ec1b86e94b06e1b50ac1086321805791ce1886811b40fb1ad018891e1899d85aa1a891b840ed16e6ef73c157a0660f7093640098641059e4227526d06201a811b03ad66204766a673f0ba742805bb002a1d1c15e40b9842804a5c02615181168736859543a04588ef4480cf42b40259504146c73d6780f32285fe62216313446a2b41351360a51330d97428059a438519c03b65d411e1da6e64b0769bb52c14340b4839640a056a44e42d82a02d42dc2c82a96942ac072a0bf286c85819c99e83b48897d11a97f07c72ffb668126b0cb9828042c01c003b698c100eda65044a81a4db84c4d8a61698ec100ea6430403b591412a71b642b1345a11313af0b298d753a042bc2802842a42895f0052f0e41f95eb4615ef5e55e14212fd0b8732804021cc88123d0b983280469cbf11f06c44c10a004390b21334b36655eb074788ec8d553d4bd2eca8432dd420113e0cd8194e90ac1144cc8c405ec0af1304b0b7d865a059848c579c8ddad19a42f17c55fd5f6d97692c12432e1ca010cb873804dd94d04cc32dcc2011351360cb653806df594e81cbfed6a07597a92c1002cc52264189005bb22b5bd22d0a46ef1774e34fd63f)) (cond (Nat.blt j 10) 0x40449fc7c000001bc14f93256e15e553700ba932044b9090ed909825d486010983218043a4c860147300e9834060ee94a812bf6bdfed6549044fed640904faee17592c10d2a004a54b70cb821806e3594a8100b98b8032e5ce01019e05b4a881cddf54d94d0dd14c16a89bc9c0aa888c02ea1d812a316e00a764105498029951011c5508a769ba56c100fe94507fa5502415fe4b013c229001b14bc9a07f13a54b49a8db56f59d59a598d2b4ea42dd8ca011f22741734b2174005901a94b49987e89ed58cc9d4ac9a0a8499cdac9e59cd9e59f5bb45e402d9510127130bf87c0bf03fb61e012961e94314355bf5e75e342d5364ac1d84e92b06db610e813bcb6da84a045ec5e9686db550e810cb543807553a4ac1cbfed5a0401397d4888ec7bc9c0d83fa550a414ff23c2667645634f13392fb27526d27b2ef17517017457b01d5202395341621ed4f03387654fe23b27423a33c33e13726c6667bc62c6261ba242a52f8590327a00da865047a48ad7f5794fa49a006d3f88e08bc4d48dc7ac9b14d09a99a89286f0032dd9014213fb5b12832d8c2011e6d85e94b04bb6d853a0614ea4ac10154f626c3345fe1b24f82323366242292311e55764287b452c13a12f26623363a4f226463e66400cb87404913b0cb76180432dd8a013f93f3135fe9410906e17652c11bd0cb853806db6a1681 (cond (Nat.blt j 11) 0x100a6407053e94f00290c14147d2ed0f937773926326626a6f74fbedaf43b06df68ca8101ff42b41a0bed789388e915b17f0186112226c0618c25d50a0100a754105789fac485ea0187e6627e55743a056e7326605b200ba95005d06982c100a8641050ccfdd0c42e9d4a0198ba75a043a54ca010953218054a42614860100e985405bb5ba4ca1d06814ec3363f80cb83280616e8ca8131ca10801e13f94c81eee358ca8101fb582eb5ec060c5eec376046e3ec6321a90ff4fa53e974a60b048a007eb6f47a656258ba56c1de0186e7745a200da643048f576a9060d890cb9758045a83b2e620122e2326e36bf5ee5f50ec10c973280423277cbd5a060231529001d5af01bbb5bd0ec152700da633048b800727e234b8169ddac8d5a84182e3f743f614e54fd78588d8a5fa14cce0b97528053d8a5342ae00b8754043e801d884014fa0b852180401d8c8014f666662c5c4b44ec0298c9410ec985806d7298e81343fb2d60101ee01a14a402e5d50134025d95412b4533cbeda9a055e9cf88a19d01821762060e36990424156b2780ecb858047d87e47f5ab9aa8c9d906810b973280725f50ec10ec975807b3f6a681da6f43b0471f84f001cfeda64904325d4e017b018baf2dfb5ac10fec988045b8add4eff699024175ba42a0539c9015ed6fd4b04d6394e51eb16ca75d42b045a72fb69e81 0x56fc1d94ca0101340d3c49018606315fd5e5b97d65b076e5d52417ff7fb3700ab1a42e10609d3cc18b80fa6292e52b03b587ba65a05cc03fae6201536995024100feba504df56affa9952410e63b40c9721806e5f50ac197ba42a07fb50824142a0025bf00206088009dbc0117d8fa8d8d7f1798ad01833975a64b0508418aa2a2002061940061882b418683602b1060c9984fa418a8062996c419c59c1a05a18a4a1eb0975328049a48b96d04d423e66a65f81f006a5aa0e10018600f020aa465b10b70ab33e3e75af2686257e17e92af76907917200cb98204036e5d414bf0752b16fd0b32a2fda654904036994c136b0e40b537d01fd0036e98c13ad3bf7630018390a43375fe7ba5b60609c183f4fe75d881b4eb0ea828c60711c295dd1750a8c5007321205af55cc025cc9416a885b973a05ec5dbce94eb46a40060d4394280ccd7e93e9ed990693a673e3a806d5b200b9752043b2dd60107f76e07d44e27d6282f43a07a83ae7bc06084ee96898c8187713800a974705be418a0060e04acafadf650a8100a632107fb68ca41149d4187b00da43504fc616e50e817663a46e81a01f2fb66281002ed7c1ed03b66160100b985207fb659241ed9fa4b05d81b88e91290bd000b65eb66d7236fd53f207d89fbfb69024100a6401054954fc70fd002cd7a1e90dd1dd1eb1eb802990141)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x5889ef1ee0dd939139b69be52c12110eca878048060e818b83dda8306267c061d93e1f98e8c2dd50a014a70018f11a30663f1063edda1a890b0e959c92b8e99699ed0fd0bec029d94410660eda878058f81868009864705eecdbc036a10c1ed8f94b055e4025084c10095217057dd9b4183f637423fed9519052a6d954a04c7bb40a0c75428076a1502414cc4400a51774b473ba42a04182b062a419606753ff3786654a13795793e72ee0054205040150c1410b65408050a550281738542a04dbea17652c1477c76d95b051d02ea14a010ba853805db096283f4cbed87a043fb1da01fed920904a82dd764ac1853d92b0431d48601c7ed85a0400ecb73804eb919fb2be52c12e70b7521805d7290a812b70ec753807b3f69e81004f81b41a1b2fd061f19cd8ac1837060bd2319effb6996410717e997692c1543e1dac18f85294e12782615ff22f3700eb97380402e5cc810fdebfda9a04c0feb73804ab7eca6a057908b725f50ac197ca42a05cebb2bf52c101d7c1844cc1887668060b0187100a975304bc418e85ff43f249bc021d4d012bf5f47aa5d50241dc97549048b43d4bc97a09a83adcf88d0d8cb9c888b983b25ce015bf0f10f801988182a064801826061aca0cb9728044ad3fcbbc3a5cec18e81ff4b1231150e65e994e810875328054c9906c101dccb9c00000bc12699750ec1 (cond (Nat.blt j 14) 0x5fcdeb6dd364ac1a84d92b07b63e56c10c74218042ea10e01c7ed84a056d401296fa4a47aa0615818295364ac123a7eb635007e42f11a018ee22337a063c919cfedba1491be12891a8dc41e02f41e4a2c94f84fe0ecb6180518836dd76b854a05d004902e5190196e46537776d063bd5a5bd51fcfe1b9548519cd8ddfcd90db81d41925064adbb53e402dd84813793786307a47a037337dda6f95b053d41c019df8cdcf1d364ac10b50ec74380401f16f047a3f36e04fc00ba872043b2e1e010659dd9818e85623f25ea6205c186e064803aea1e01fed954905fa9de9d78dc7aebf66c139b8c3fadda01291dc854290402ea1501b7ca85a06dfb216810ba5438072bb66281ecfd98a05ce43fb2960101b851acf91ac53b4f942e150e0157873265ce1486810018b853240f76c3e16ae4ea6be468063b83b2dda0142776ba84a05daea16813f6a150a415d5c9b91cd1cb8ff4f4114801ba07d4286b94633bc6a94e53bd5eb00873230418e84284c18b233a0ba4218054ac029508c100ba5440402ea11014fa00a8541052c402a108c1fed542905cff65508241fd9542905ce1086814a85661cfe3b2bf66c129addc9cfc02ea0c601638421a04c610828107631080406a07243ec0b73108058fc0063d469c1a8fd5a990c0ea59d92c8ea96a8fe0bfc606b1d9e0186a664061b88063fcfd819767e2 0x166800542130418670019344b746b7385747684f276e065e019e34b866e4ab73e4784690e54760bc6fefd954090405f676ba43a041a245a3061ec07644ee4677345703b27ee00b743405ced6945061e57cc1a220098c02dd4d011254b046473156d7614eb4b33ba0e11260e20730638419730754b1064ecf8d6d4b281d9fbc2cc1950c2010762ad19ce16f802dd8d01076fed4309057dae17b52c10a407500ba856041d81dc1e01e41e9ec81ec0064d56bc2b01a287e90688819b673b4e543e72b56706d06e72f469064cc1fc1f82840218c8410a10763208057c407384e243b72856406a06b53c53807c07e06307f008e019315ab0fb4a73b90095425052950e5cf02a50860100b765105c91581cd12f9298eb42d03e42d419af6f04bc105532194e94e11dc800193d1622340f74a27334bd43672353f4a53ac0b3725063dcfdc3e02d10dc19ac066b928c963762f07b0618c192d064a4ed569c8f9eadc6ef4bb00fed9507fb654a41fed9429049994e14baa1b656c15354720c3972dfa56c13b37be7ba31100193722e0f147d3af0649d1f10c1bf54e5cb52dd1fce982b43c82b8036995416fe37a7b677800dba670432dd0e0144776ba54a057d51065431805781fe83819982802e98c601431920b069b650e810089418fab6d854a0418fd57700db7640498cfd8032dd80163d6615b90b8)) (cond (Nat.blt j 16) 0x113700a98450418ec069cc19a6576308f87cd7a1d6e50e8100353c0051bd57500457c003065c400819b81e6006f46f0900975330402614dc1093e98cc346f0030688dfd0182c422006e419e87bf0c19a30699818b9006e018f8063d98e25d690ec100765370419e54f500a985a53d12a018637a5066d5dd54bd6c53dcbb92a4ff81a35068a44945a8498a063dc18f5063c418ed063adcd4fd98d52b439d8ca012ada8d943a057fddec480476ed95a054a93b03db657d0ec16cff5cec02a1063a3b67d0ec1fed940905bd9be0ca8d932a040067ac9f45813ad1fddb16a1df14993b8fd43f05843f5ce819640fe060c11a01a8f0c7321804031d4d0165b8018b6068dd1a83f5731cd94884068918a955ee068e7fb650e412bb00cb7620418ba6f4062a84bdab04c03f04a84d04b44c8027813b4e647a253fd18c194a5947675a37775214e93f00f713c0f8769064ecb801a27067c92a51ac2f471290dbb460ff069062e52e98e150a81009d99eea3650a814b70ba821804195b9ffb654241009c818a7ed9f54b059d818ae4b347d0620a5009c04cd2f90edd0b7321804d2d1c418226b4068adcf95e9db93e1380f9c3b84cc3bdd8019320a0067a4285d882c92e02d094a00c3d81815b818b04b10b85428059cc3fc18a30019384bb76c4f646f065e8506289b8aa1b652c146a060952b82e550a01 (cond (Nat.blt j 17) 0x1b5d942a0432d48601001e8ca83b650a0126e00d964104db3b5be92c1b85da4b0723b596810c854380400760733234e2061881a6700b873204eb0ed819b70075320057809993889a93ad3a80069b81b81ccd5bd067946858cc1a6a131875b94b061ee596815bf115b01a8193506af21ee50a8187b943a043013f5899fa805684b9068faa5950241965da4b05e94d843a1c86015b20c19ac20ff019647b0965a43b047c802f523533f23f0648000698819c62235b1066e45d589c1a6c1eb4311e40a87538055841a3d63e00a9877052c5e5b3067ac1aa8064a50a1282dd7692c11e206699ea9cee50a813f5001a3d0621fe1fa6a206706517053d068b41824060d9b3419e8067801926396c01aad4a600975250418e33370c036e50c122d681978001a3a1fb70bb1f1f75c1894e81821067941a2a06506aa018f767f16d60192306aa819e900a42030418c94a50622c19ba060c13f0183200db947048d018f31c8bffb6882413ac5b0065c88b616e58e815fb3e58f68ac15bac7ed96a04e00c875204f380501a321f31ef5cf694c9fe419bd06889d06a8018ef060adca97532904014c848147967566e5b692c11623418f8066c0036a60417adc7eda6a049ef2fb6a281cbeda4a0432e50a015af37f75cb42a076e7e92c10ec8758056803fb1d601ecfdb8a040247941a241e231491fac19af669 0x48d9ef20c6482c11f5007c87cc7d0006a943bc1aea0ae2a737c0ea639069847f4036e90c1066d95a8d07c067e8b4b13019b27f00e75e95ea57d06bd459c284e064b8186a6223e357e1fbedafd9b05efc4a0197106bf41b36719fcf8ee3690e81068e0f8c19fc1be133196a98ee90a81068c6db690a81b6d954a0432d88601066d8306ce400678c19b928bd59cd3380065b818280cb86280576711b2003918818c81dc1a625bf0629800e306af82889ecdc02f81b2e6ff071067bd8b41a351f1066ad4fc036a11414a5562556f56f95c41ae90751b400dba91041921062c41873060f57d4ed95c47b8036a51c100a94300616a50e8100fed93041af906bb6e3650e8164a24576e86a943a055e56a477770b853280657690e81665002ccd941a305a7565066985e48662feda549042e950a010019b37fb4b20fb1d984688006bfdbc052e2766066995c800b33605ffb86d95b04cec3b5ec800ac5a00cb8638055b18e15a83c1fca152a42c1001b49a42b8ced9b81af900b94340419dcedb066e41a6b5ff5f7067fd3e41a7e0609c182566706b9c18792f6ecbfa9b043fb21e01581abb6bd06bd019a50658d3e948c2e4c86010648aa614ca4153b942a040260c9c1067bc192715d4fe4f50c86538057cb23b65a8132e27cb8d942a040330067d42e594e010b965280594f68ac1064b84276277636))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x16dc003f8be8bddc0711c026150c1b95da4b0539d606bdd7b18e16a4192900a9855041b2d3d6d17e82d1fd93944a56adaf122019b40699848d6cf217692c10b60ec8538042d802f20f82f149606b4c1af35e8634132067f44ad694192506df01b2a3036150a010086541040361950106ab0a06dfc1a30067b96956b97d04a819ae21dd048dad8c0cb965804032e5901068f83ed6ac037219c10af476c65da4b042a11c43b194e01ecfdb6a04012b0ee2e7301841ae95be0076536042068a17b073ba4e07e60fb6ae1050f50aa004a4b98b94629f4eb06b9d6f18a002a60d413b81dcf88067f12f9f903e5ab032e58e010ec8738065b690e810a500490b84ed4b8056832e6120106b856d988848019eb0f90e806bc8eccbf84d819bf06dc129ee7690e817380cb9328052dc182b0038cec41aaa06a981b2d0639818e27246ec6e8064e97fd8818f96cd4c93fc18fc061b18e00369d141201a331af26618699398fc168dfac19a11b01b3c7eda4a046b7da85a048765064e5de7b6be56c1b7da54a0403ab6cdebb6be62c1001ab23a90f706a89bf06f5a9818be5f75ab063d0193c06a80f6f2068a2e1b692c15f75291ec1ed17f771854a92b05dc950aa42c173d1e6085431805a901a432e10e01140218c4c10cb8318047e4a431a90b0400ee3a0069e418b55ee0a65a306c8c4b84d92b041970 (cond (Nat.blt j 20) 0x49cd5956cd6c88ec1b64066f819ba5ad061a96df6a3e56c172f2f02aa23d2a123c067f4006cd8206c981962642cddd88fdae19ec4cc2f4ab49c198c294033817f06de85e983b56e906bc4ab5cfc4b41a6723e06fb17edd842f9fcca0bc2cba4c06eb44069e41a717ab00b8322043b2cca01005dc5f01b7733513b42917954ec84a88edcf9b981aee2aa069901be95f80bb0b926c3d9c81aa806ce9ba01af4417d18e94ee10a81103b2d4e0110c08186c28b2646b24019a400cc85e41b741744262d23af6e306baca9c1a615f50b812723873b06f982d89a4c63763b842a043b2d8e016f573b00b8434053a5cd9fa802e50d812bf00b9730041ba26e006bb13a5f81ab03b2c8601101861864a90b0401713fe6bd068a4186323fb6a42417266ec6a85e75bc5be064f0012e16a16f06da8ca05b083a50fd22e7316b906b849f41a3706ef17ac2b82b08fddae10e8162c5e6664069e81b2c6ba06b9b21b692c127a244801a256685b906cf818e7065dc193900eda94043b218e015b92355e2d96fa4b043b6596010019420059cbfc498c8058c1e41b212e90615f6662696cc1b3806cc85801933067a41a2b13900db9450419fc1d6f989086ac0eda428072fb69a811350fb067f18f2d0a817f987cb42a044d81aa612f44e5b90bd4a54b23b69a814a00b74802f92f84fe06be97bd8ed5068e81a30 0x529432dd82011ec061fc18a32fa068d4992a1764ac17fe2642660639b1fb55281266267fed520905ff801b34601ae06ce419756ae16614b817a0036a15417b266119b989cdcf1ab9780f22f4766a127006af81bb7066d819f2075431805fd49f802150c8127873c0ba0b82640be2f40bb2b12b41ba23700d9ce43c06cd5ebc19716ab5bd31aa98f83bffb690a416712a422b778005b01b33065bdaa56edaa025701ff222006b069c6a41b32065b9a9c4fc9a81ab806da81bb16a85ba066c09b01b2e46363b7ac06ffdbe9adc811cf89a419e62aa0076326056f1fbc9b49f89bc9b89c2db2a1681271272273274066b09d401681a93641a41a615bdc1b6b06cbc196b6a406eb9a956dc19ad13c26963806ff98848fd36a026262a061c5f8c4067949f16e89b9ce49bc9c7f654ca41271066a89aadfb2968126a006841b2c06ebc19bc065a1a844e5a916841bab6a25b4066a98d41b627a65bb7ea0678019be1fb734196d8abd6c4a981a222615b22622f500d810c86801b6706cac1bae066ec19676a01386a35a006ea9a856cc19a97a50095423041b262212657747721f967b5af5b65b5543920b0419bf066ecb9d6e0323e5af2f223f001b3833b16133d17d0b56cee04f0406ca01b2406eac19647a276a778766066e19f59f9af09848e19e55f58c44d56c1ae82801b3e0669838d8b430e11f7)) (cond (Nat.blt j 22) 0x5a88e060d052b37a428966a10182e239070f48989f818fa06ac1ef0cc0cd8c88cc8cccce01a7e08b896d4193a46a33533933a007b81c01bec1f147e1ec3ac4c6c11243060b4894cbccc41a7d7674b506dace06ae59b5ef4be85070f01aaf321da8f94b046f9bb0c0da8018322b17a26ee5f5141be36eb332239339001bea06e1ef1ec451f0f1ea1871bd6eb2c2d950e0176467e060c0abde812c81b682c1ab666a00da84105ba19f0196900da867041bbf0ba865805ae9aa4187d22706aa5ed4ca4bec484af41d59accb401ea06f947952b9ae436b8101ae606af07dc7d19f8006f90798b1e94761e473f67914182b2aa06adc4b46ddb919e01965065ec1a294ad6b8009863505ad80261894100dba80057ec182a1fd6a406b887cc4804ac01e506f8078074724a906cfc0261914106ab1981acc1c3506b881ab27e4a8d954a041bf923f6a1061b40081c2b003060069f40081c3c006e91b01b6506fa019a17bf067d5ae9aed9b81be41725ed6bd7019e35ba44bb136f323c2a0110edeb5dbd7a82dd0c6015ef5ea543921b041a3b011a4ddc6dc1b627bc065f9add9ac5bce2e941bc09f5d98192406f85ae17a819e01019f82af26f0c7543804ab71fb696811ef2fd006d11981b3f06f8819ef23c7b9065edad19a05b0b2e635bb49e9d8c1921066c57b8036a14c11819f0060c099c8f01ae8 (cond (Nat.blt j 23) 0x47ac00b92387c8d8fc87e5d23a4e7181e9cd419fc066d03bd0ccf065c94c1a9871a4070aceb8a4e506df0c06eb2df699681b7da52a04c42e064d036594e0138d0024e317a008c81d0fb47d08d4fc42d13888cc1d48c515dcc01c260708019f70619ce6a15aa5e700a6541043a0c86015b300e8734042e5cc2010ed9738052eddd801d4c08197da65a0509c5e194e902c100a6403046ac1964965a42b056b81d94860197da52a0419250089429d2d4f8079c8a019ca723060e83b660a0100a9825041a6a06fdc3b660e0106c8c1af998a543a04193a53b0e8732805da4ff108818fd06484029500c1b9da32a0419670cb921804e90ea5da86c06e003b715ab86c84fccb1b8800c6f57840081be2002139007e01bf6747ec7d964bf7711e976f6e96ea6f606a8d46aa06edc1a3b065dca72f2ba081abd0719818a7062b4183772625ae5da4bb48981af306bbc1aed6f16af0608cc90bec59c89d88c006fd47d47dc7e86e5a6dc2403b661014bd06dcd606b859d479dbd5bd1dbc2ea1d60117d0df90192006ad81af4321259c0276626106dd88ddfe0cbc1ae66a3069a81c697a8629007d87dc7c87d165d9183b650e0106bc9f80791bc5a95ca92e9b901a7e00ba86004b95bac8f1dae90a816b20e76218048d07f801ef1f206fb41c51511fc7b4eb46c524b606db0f06ae99b861e06ed6a16ee768 0x10020c18419ae003154c80141d14d4adc01477ee368ca810044c18ab0033dc1e9004714c1288010760b06d7c1841806f000d3065fc0081b740021dcf4008b064c000c1a5669b70a7820bf1e600327706036e0047531ea00407f568004062d4010191494ce4010192300307384011272e0040b606cc80194801aa30060b406cf00283c13fbb6be52c10080ee4fc4680070ed5660060ec4faedaf54b040141c7b005072980141b7500806e3750072626f700626153b0052603230070678001819f500506a880147d00101a2e00307198009bb40242f08ec1841f53a8fd47f01f08f5ce1aa41c2e070a019ff066dc18b7061bca0f243649c065d58982e9c860100a9727041935096ed7b41b2f064e419a143a6cefcf91c1f37a5)))))

theorem ok : empty (outer blk 24 700 25 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 24 700 25 CC8.ok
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
