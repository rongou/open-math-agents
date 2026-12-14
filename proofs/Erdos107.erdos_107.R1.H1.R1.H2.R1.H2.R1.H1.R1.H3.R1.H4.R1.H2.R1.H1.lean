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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,true)],[(582,true)],[(2748,true)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004c029d90a01002b432e8ca01002ac32e98601002a432e946010029c32e906010029432e8c6010028c32e886010048829908601004801d908601003dc1d90c201003f01d90820100000027c112700edcb504012500edba404012300edba204007200dcba00400ff00edb9404006e00cba9404006c00cba9204006a00cba8604006800cba8404006600cba7404006400cba720400a100a987504007f00a987304007d00a987104070032e990101a00cba620402c03e6194100900c98610401c02a61941001d00321d941001c80321d8c1001c01b40261d941001b81ac0261d8c100a00cba5404006700987550400680087655040066008765304000000ef04032e910101e0098747040700261d14101d00876470406c021d9141019008763504006f00a643404006d00a643004006b007643404006900764320400670076430040065006543604006300654330400610065431040100261c9c100000007c10098725040000000f04021d89c101e00a6422040700259088101a00764240406001d9088101600654230405c0350c94101500b43250404c0290c94101100943250403c0250c84100d00843250402c80064325040240150c941007005432104000000df04019084810000002bc1004321304024010840c100700421010401400c840c1003003210104000000cf0400002fc1 (cond (Nat.blt j 2) 0x1009d49af50c84241009cc9a690c84241009c499e50c84241009bc99550c84241009b83fb6ea01006f43fb2ea01009a83fb6e601005843b72a601009983b6ea601006d43f2ea601006cc3b2ea601009803fb6e201004dc3b72a201008f03b6ea201006ac3f2ea201006a43b2ea201004bc3b726201008d03b6e62010068c32ea6201004a43fb71e01008b83fb6de01004943b729e01008a83b6e9e01005e43f2e9e01005dc3b2e9e01005d432ea5e01003ec3b721e01008803b6e1e01005bc32ea1e01003d43fb71a01007e83fb6da01003c43b729a01007d83b6e9a01005943f2e9a010058c3b2e9a010058432ea5a010039c3b71da01007b03b6dda01004ec32e9da01007a03fb6d601007983b6e9601004d43b2e9601002ec3b725601004c432ea5601004bc32ea1601004b432e9d601004ac32e99601006e03fb6d2010049c32ea52010049432ea12010048c32e95201006c03b6e8e01003fc32ea4e01006b03b6e0e01003ec32ea0e01006a03b6dce01003dc32e9ce01006903b6d8e01003cc32e98e01003c432e94e01003bc32e90e010059c32190e01005942a190e01003a432e9ca010039c32e98a010039432e90a010059032d90a010058836590a010058032590a01004f82a590a01004f032190a01004e82e190a01004e02a190a01004d839d90a01004d031d90a01004c82dd90a01 0x100ceaa61d4e4100cecce261d94e4100a8372e14a41009fb72d50a4100cca61d50a4100b92a618ca4100cc4cba61d8ca4100cb261d4ca4100dbffb50ca4100db76e90ca4100daffa50ca4100da7f650ca4100d9fb650ca4100d977250ca4100d8f6e50ca4100d876e10ca4100cfcbea61d0ca4100cf7b550ca4100cef6d50ca4100ce7e550ca4100cdf6550ca4100cd6a550ca4100cce6150ca4100bbcbb2a61d864100bb4baa61d8c64100bacba2a61d8241008c372e5424100b9cb9261d94241009daa619024100b8261d5024100b84afa61d8c2410089b72e4824100aea61d0824100bf6550c82410088372e44241009a2618c424100c876e88424100bfffa48424100bf7f648424100befb648424100be76e48424100bdeea48424100bd7b588424100bcf6988424100bc76588424100bbc8d26188424100bb7f548424100bafb548424100ba76548424100b9ea548424100b966148424100b8ff908424100b87f508424100affb508424100af76d08424100aefe908424100ae76908424100adee908424100ad7e508424100acfa508424100ac76508424100abee508424100ab6a508424100aae6108424100aa7d508424100a9f9508424100a975508424100a8ed508424100a8655084241009fea0c84241009f660c84241009ee9cc84241009e49bfd0c84241009dc9b790c84241)) (cond (Nat.blt j 4) 0x100ffa18e50ac1012aa0e590a810119a1e550a81011921e58ca810118a1e54ca810118dda150a81012814dd90a81010f261e906c1010f50ea1da486c1010e21ce486c100faa18e486c1010d21e590681010ca1e588681010cdda148681010c5da108681011ec86950281010b50aa1da542c100ef2192542c1011d6086542c1011cd086542c1011c4c86542c1011be086502c1011b5c86502c1011ad886502c1011a4c86502c100fecfe21da482c100eaa186482c10118d486482c100fd4fca1da442c1010fcc86102c1010f486190281010ecc85d82c1010e485d90281010dc85d50281010d4c85942c1010cd485902c1010c4c85902c1010bc8595028101080c5908281010acc85502c1010a5085442c100dbbfb65da4100ee4c8372e1da4100edf6ea1da4100ed4ecbb661da4100eccec37261da4100ec4ebb6e61da4100ebceb3aa61da4100eb4eab6a61da4100eacea32a61da4100ea4e9aea61da4100bbb72e1964100bb372dd964100cdbf65d964100cd3725d964100ccb6e5d964100cc2ea5d964100def721d964100de76e1d964100ddf2a1d964100dd6ea1d964100dccdc3e61d964100dc4dbb661d964100dbcdb3261d964100db4daae61d964100dacda3661d924100da4d9aa61d924100abb72e5524100d8aa61d524100bd2a619524100d84cfa61d9524100cfccf2a61d8e41 (cond (Nat.blt j 5) 0x55fa632e9e81014cb25fb5ac1015f721fb5ac1015ed5e261fb5ac1014b325fadac1017915de1fb6da81015d61fb65a81015cee1f69ac1015c55ba61f69ac1015bd5b261f2dac1015b55aa61f29ac1014a55ae1f2e9a81015a61f2e5a810159d59261ee9ac1015961dbb56c1016c32bb6d681016ba9fb6d681016b1dbb6d681012932e3656c10128b2df656c1012832db656c1014de1db656c1014d61db256c1013c5db2e9681014c61dae56c1014be1daa56c1014aa61ea16c1014a261e996c1014a549a1da616c1011bb2e3652c1014961db652c1011ab2e7552c1014861db252c1012f61f2e9281012eedb2e9281012e61b2e9281012dddb2e9281012d5972e9281013ca61ee92c10129261ae92c1013c61dae52c1013b261e992c1013aa1d6612c1013ad3a21da552c1013a5da195281013feeb590e810128e632e8e8101286572e8e81013e662d90e81012f261e90ec1013d662990e81013ce1e990e81012e52da1da54ec1012dd2d21da50ec1012ca1d650ec1013ad2c21e590e81012ba1e550e81012bdda150e8100fd32d764ac1013b610f64ac1013ad50f50ac101195cf2e8a8101391ced90a810139550ea4ac1011fa61e90ac1013850ea14a81012fd0ea10a81012ea62990a81012e20e990a81012d9ce990a810109a18e54ac1012d550e54ac1011c51ba1da50ac1011b21ce50ac1 0x44005c95f02a550e011abdba950904523473a942a04067273a542a0469c2e1cca01017a17990d4000017c1470000003f04025d94c1dba9659054cc026191c11285e95eb62407443e4704a24a4dba9549041e44843e4296e1b656c147e0fed8780402ea18c1ba8d94b06ea3656c106d5ad53e5224f600a862204e9c2dd886010cb6218046dcf661065421804790f80025084c13e7d85e94b04dd9daa10a8163a842a06db614a814a554ea5716b0a752180593fcb75d92b04194c86010c6321804bbf1b5d4e810cb7538075d7a52c16805ac43906306f5275bf2fd0f10097655056c4fe11f8f90b90a00ba76305daa1528156f3260cb76180432dd8e0176a543a046df6e950a413645a7b54d92b0432d50e010194cfbd0bd18d1cc029d848100a763206e9f652c1ba7d95b046bccac29d086010a743080429d50e0133a0cb630807a550c241b74d92b06db5d0e8100e97550432dd0e01cbfed7a072ffa5e81d74e92b04cb40209453f0a3aa00f848b4ef50dd08cfc4f9c02ea6041000006f04000013c126adba7659043fb662014e80ee1403655141ba6d94b0494f40a6542804e8404e40ea2b01051641829d88601187c7b655024100ab4800954330490a65438047ba6d95b0400e3b76d94b06ddb656c1ed9420907b6550a4106542080404eedcbf98b0405f2caedb7a0405f0c9edb7a04053f))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1ba9d54b06ea750ac16a33a837000b984604035508c1132341ac4cc4e44b96f16b802a5c8012e53c9f42dc025500c11b632253400a8732042809d42a188601b86d42b0470a632180431cc8601273c7d863a041f81ff2e3f92c1d86e42b0519804b12fd209019b52e84802a42a93a0d889a81aced88913e96c969802a58881009762704ae8ae02c42e1c860112d26f1260a91a952700ba8650402a18c8126906f4ab2f7d95e43b042a54ca01012d8c8938149988d4c13b8032e610107e3253ce6345655adeda6549076d90424113d0cb87580432e1c6010cb873804dc09b89d87bbb69042414a5b65da4b06e5b692c107532180432d94e010cb965806a594ca4101380be03fb6a6014a72f35f40cb9828048a0ce81bc32e616010cb981805ab1281380036e98c1dba654906e9b50ac1ba6d43b076e99024100eda650662994a8116f98a621a066298ca81985a63b04aa8fb8ac021d486012b198a721a06dd758ac1085321806e9f50ac12315ea077011d0b81498036e5041102d802ea60c13265bf5265ae0cb9428050b400b046c47a4ac65a4a86272f4ba9d94b05700a9540040365500117f6375a95795770b10bf531490bc015084c13ec351981d8c86011f3254cc2c87c520b73218046b2df618e814b5dba8659055b2e1b552c1d86e54b0432e18e01cbfed8a04063a942a058ea54a81237 (cond (Nat.blt j 8) 0x16a26bb62a1682ec73a652a06dd7592c10e637a0ecb75d42b053ac03f591411c012b12a7332ad7671a36ae1f71f30cb9838040321cd01839542a04320c860101880b885f95802e802e9914108017c53e12446826c5fe2e000ba641043007621004da12b82e98b001b312112073d2eb17953b53f26963f0c8721804021c84811e70c9821806e9bb52c10b20b50feba78042d889001d90081eb6fd4b04d9821d50a010b7009754104325d02011b10fec98807b2ff52c1ec7fd6b05d72d0a810ec7538040527373167105b32ffb66813b83b21b20a16666620f01682a87683760710a04b0da6ed4b04016452052e56036c0b13fc54a26a44b183b9aecea050b723666466063062e7661774ae16837c317d97a1caa506810e40e70e80694fd2770cb7328053921ea50a810b756d2b10ba0b96250bb0bc0bd0be00da02b463470ea6b71633f80ba943804995013f4fb52953953b0ed16c1ed56b0b8252dd2a4aac416a339061685a42d5b1632af5e30bb0e3cbfd98a042edcd95fe4b0528de7000a95383f426224d900366110100a9845043904f459c44b22a673aed941090459d3d45ac5a03b97b58aa5068101ab18cc2a5086010ed1663be16a0ff0b75438046dc04f0118c0ea08984dd4b03af6ea50a41009542304007e00ed945044c13c0cf13b13e94a9cc12b11e9be1b13200ba943076ea50241 0x658f546c10000001fc14632f56ef6ff2270f76a75a700a973205fe0532e07201db8bcdbf5f946ac88c6a97a5795f9decc0259504132c009864304c781bc1fdd37b739542a04036e994113c00dba75059f83b65ce012ad67f2373330ad3610775ef00db645042b7f6e9924113b3ef00dc97705590325d0a0113f2310acecfdb7a042bf1d750ac10ad53d0ab007d96e05f9cbcfe99d1399fe16a15f8f88321cca012653c8bee9f50ec198a732a04029cc8816be2e6dba310904300a73160450029c7bd6c45dc4bffb5902412ec22e0e983280400a457a3ba3b63e200a7210043a6086016e022abad632a07b5bd0ec1015e4499c80fad9955bc3260ca012e41263b03bc07112a005b45b1dd4bbc79569cad5afddb44e4254c860148cf8188485027476a66e454b8f52c09bdd998690ca1e0601243b812a005ac5a9e9c9cc1cc78d695bf0f9d984fcd68dab69ced0ac144029d4c014526694d4ba5d42b04c8a0e994a8100a8323060e9d4a81dca640904ec2e8f50ac1527640a060e9486816ad098310804c694828100a99ac06d95e1cf84a94dba632905ced8fc036e91414fe13c13b7780f12640647642be087321805bb0edd8c55e4f8d9f4cdba754906629d4e810ca753804260c860100ca76504bc329bb52c100ba6430403b2a501cb6ed4b043b260e011f5004c04bddb06a15a83948e18278)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x11b900de418311fd3f7061d566fb2a96754ef6a74f767d76d3254f37fe7737a37a506c06d0f706ea7b943a069ee18e813af3b13f906e6296251fa07033f0710cb9628041cc3b2e5a010712f76a16ab1442cc35d9c7f721b552c1ecfdb8a04e019b9f07607507807707a72e00fbdbcca859b539d3adfd96de58f54ac15bc5bab9fd54a044701cc1c81d61aa50a810750c862180406784ea7f10eca878043fb29e01dca865907b3ee6281ecbfd5b05ce43b218e0186cb54a04036476e5ee061814072081bca6a601f804acd8ddb57b4183f4c1c53b559c7f01bc183362b62146537d0076320043a1cca010a8732804b98ad92dbb57d0ec163b1611f9fed5409051991a82a58860196d532a04033b7655e5060dcb06906713b4b963f00db945056d12d03b660e017337f11bda63b42b0418d9998d12b873b40a700a87340432a1ce010a83218072bb662813b40e50eca73805794c2fb3c00fa33273c5bc060b802550d817dc62d4a763f7e91b53af4af635744c400000bc100a984605c8caeded1ca5cec01cc84810a73218042ac2a1c86013643663ae00a9641076d50c2415bc5b8438a96b54b06e5b552c12f0db9f54b0402a58d812a8a7cb96a069ee58e81630ca9d54b0729b552c1ca8d54b043b2a4e010ca63180432a18e01ecfdbaa06a1ad52c10fec87805ba721bb56c1c8ed96a07fb544241 0x16712f706088995fcc18a17bd060f0021d0d013fe3f200b96410418bfdba430905989980ee8ee0ec8ec1ba02ac89b6e7e92c163d2280cb96380418ba965da4b06a58c8241c7ed96a0457ad0e70e50ec8758055b08848908883b194e011feecfdb6a0400618ae1b692c13aa0750c865380419c7fc3fb1d601075320805d72d0e81005f49b54dd6d418e7063819e59dd9cddbd8d4f84ffd2c43c03c56eccd52cd2ec8905bc8a40298c88116f0fb7b02fe3240f40f10fd0f50fc0fa7ba002fcdbc9bc0060bc5e8ec818a27ac06f7342332e2765a54b049a96d4467966f4b33eb0700720715273373276ad07326b0a96328065b550e810724b74bb073074001adcc0af94a018333ae7a87b806198623214b81d81b8150c18aa42c26023812c3e887a943a0418b10db9d8fdb948d08d5dac03ac7a62bc2be060c5ed8763247022f23d5fa36842200ba87005b948d5b8c8c8c76900ea8186222e06772c2ba5286ae5247a47b4061f03b6552016b76a5a76b95b053f82a1d0a012802550881061d18b11a98b98e88a6e5b652c100d964507f6e542415a587cb94a057c06f01f9ae0fe08b1ab91619ca8d96b05dcee1b652c1c86d94b04d6806dc80ab99e93d13e01993f1a88df9dd9391de1ea063fa23006806906a06b3fe12f06c63007707a36683b942a05cee50a817280ecb738053b72fb66281) (cond (Nat.blt j 12) 0x5ef47adafc6f46d51bd3c46d0022e00c9832043260c6010fec83804021cc40183a721a04ebd60720626b90612bb7f300824ef07a002272f67633e32ac3ff2ab5e1061a55fc18a646d469641ad81752af0065327054f0c9d902815612b3975a42b0544e6085320804294c820106417fb2d9241ecfdb9a04ed03b261601007f83fb2a60114eccdfd0ec6e57cdab6e9750ec12ae1aa060d0851a320a0426144201007e4032614810c98518043fb2160185a721a04def23b69e8177fb58ca416a3a75d63b04a91e9801f13ad43727913f275feda64904afc9d662994e813e75a9060d41937060c5ff469e62dd4e8108753180541a4531640b05ed8db821cc420172513a14798dbf27b69e814e9cf506c1fed4109040087984e07906ac6b19d401e41381e267400794186417b57f0609d9f65ce90ac10cb9738045e19d56ec036e90c1060a0ac40372e40153300db975054c098898469e61690ec1467983a42b049bc036990411a747f1a51753752622653b52671b54f9db97549045cc25d486010c975380418352e217efed42090599c03b59141ba6fd4b04cec6cbb3ee9e811b21b51b401c6d9145aca955bdfdca90bf418287ef7b100a42110418b866a6221a043037036c00c873605bbc5e83b21ce0117c0f246a288b08bc04fd060a985ca84a815c432e19601574509b16815a9fc9db002a611c1 0x1c7ed95a0418220ec7618040371d5c15646f03b0c54d92b07b3f6d6810ec5438040062c079402e9d9413b03ae3b253f3b76eb0018818f93685f80ff3e15d4cbed97a058a44d83b66120147063e064c5fa19066c8fc4dcc19be7dce9cc0dd03b650e013e13ba36d0cb842807ae3e52c16e577176ed95a0723b65681061af6e1042413750c85438058aa10681753842b06e17652c10e7621804dcc3ae14a010eb853804da5bce14f64ac100ba76005fb6e9f616c17ea36936a01a85f8debcea8ebd9852c4ee0029d8d010a7632804edd5f4ee05bca4f736072100c0638ccc818b17b400dba83040372a1c15e85f200ed98404036ea1415e83a70e52b500b8732043b61ce010ab0fb4287600fa3a8ecfd98a056e7f6550a41fd9540904ed15e7f65082413334ea002f968c18b07f30bd32737f5f10a9062a818650bb3265fb061e5be4bb4bcd7dd89c2a029c4060cc28dbb5bac18e606388183d12a00c87320418384660b57720ac2b00fc2b30fec738042b42bc00bb0ba0b80a41ea3245ee061e9681f9802a615c1a954209041874064f0c84de818a5062c5da9fe1ba92d01bc5f81b9db8fb8add0a88a830c874280488919559cae4023076c3ec2b43202ff2b55ea061d81978dba4109053cc18711e46e162706e6e70b31e55f32eb5a7247a52e46e87f41cc1805f4add59484c257f3e53b1)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x42b5acc19a6066a02b90d01a273e84397af20977d1f21b656c107943f0ec86280418677691a807f6de9c1d72fb652813e07e676cb42a04f9cfb01869061b5aecffcb9908b1d7652c1002bc18370a806598ed59dc29c1c1ea43b610a0100db84705dd419320a30a466b4003b21d010a1065fce85bf81965060b8036ea5411683b542a42d77f067d55cd5d54b43b1d8a012c300ecb8504182942907c07d1eb5f90019f252a6680ecb87807b2ff66c176cb95a076e5502415fa2fb0cdd95c0df06b4bf21b2d0a817672b501ec97f2e5750ec1327004f5089dd019ea5220750a0060a019373a6065ccdd59a0193906088ea81e4ffc1cb657f52c107d1747635f52f62f737756b3717ab5f918c94007307e0609819353a4065c4dcd9984ec193706080ea01dcff41e81c05cc03fb2d411cec1c0679c3b650a014fe00fd94505cfc30795f12f22f337356736d7a75f5d95f43b04c8000678d3ec1e4193037f065b018210723a478dc439d8ca01564001ddffc192e37d065a8db018b7065cdacd8fc1cd8b44d0fd81b01a573ee77b074063bc18ed0ed953805c3a500a654405080374ee002550c41060c1a991004c01cc192a3793f2068065070cbed95a05fe81965367062c8196e6ae62800ed974043b5d0e01065859d0035d5101637164635dbaf98b051f819dadb6e150a410c7543804ed5db2e1681 (cond (Nat.blt j 15) 0x17b70ed0658c2a50c03894c419f24a006698029d9541dca765905daa14a814612237be76623976ca85a043fb1da010b30b10c7521805bfd0b9fd5fbdd6a10a81428003b83e419b2061ec1bc19b04783ff06284197e1b607c0657fddb95429041970065b8290f4fe07443f1109d28f29b656c1062ac0329d8010714390a40019e66f90095425043b5ad019790ea0eb6bc7380f1d95420905ebd191106e061cc1b51cc60b85438055f1bc829d8c6010e4738521a059a029cc420102ea150a411803aa15011babf662812001a759fb81a630ea06684fc019bb6ee065bc18720e00e16a806d7c38daa9ac819a3061b0180f0a20ec760805bc57958b4d89dd4972d0e643a573dc85429050a7ec85a0428d0062767062a4187b0619c1869dae46c142da6b543a04c903fa9da010ea543805b97abf2d6810019ac0e1065e818635c19783e70659818690b70b867f064581e56f5db4656346017e35f94193706d066c9b9419b43b60648419bd6fd0ec7438050840365d54146a061cc1fd0d83061ed0b4900a754405bc10b592400bd065d10f05e897e1064cc1a51a0187106194fb01976060fd33e3065882cc2d19ec18120755b97690ec7638041934068c13b1daa14e813fedc8532905c881a003b21501501d5532e4a8100186b42407442649d32e4a81002d4196c3bb064e8183d0ab0ac67360a67d076 0x1a85b94b044a4194c4201a6b853a0614e486c17fea54b92b042bc18829018c5b4ab018ab276266a7cb85a04022c067d05bc1a26063dd1d53b85a01a6076d737130baed98a041d81913c1ec984ee0703792732a9157c17e01ab806289e836ea15241061852a0b0710ca8538051fc1c76e14ca4176f344800068f50fcaed3b0647d06190183e0ca8428058d76ea1024143a6ae061e032a0ca01ba8d43b040068e10e832a18a012b57a872c068d44f41c41868768161072060801abd0f9ebfd98a050d40218c841dba83290432a0c6010c1d03d01931fae16810640002150c812432a10e01276ea10a41638521a04c610828107631080401f435ded2e44b04dc19ee43d7a94b6062fcb009542704182a7f2469064102a150e015bfdba85290419049c195ab019801f025ddc18ef133067a90e418bb12c6f36fb6c186d228292c81a244b52032dd520100ba75705e8c4985060951911e032950e014ba0640e400ca854069b2e16812692c0069dd7dd6bc4804849bd9f407a27306a243f4b2060817d00067d8d844ac19e2431062cc491badbcd306194880032e1d016f0120edaf98b05c9d1a819fa066b81ac8063943b69da012a947600dca77052d71db656c146b2dcb96a02f4183a46137f730a6c753a04bd03fb29a01caed97a040122066e50a039dba8a060f07dc18aa0fb067d50b432e18a01)) (cond (Nat.blt j 17) 0x431d50a01001aac06b9c1cc192153f7ad064cd98dfe58a419677e9063d50e81ae306ac9efd3f1fac193d06906afdff57c5ea5488192b065c419a1069909f818e506812330bf02ff2bb656810ca743804329d860100ca76204eb1ae5b95a061a43e81b6a12e4ac1a74b92b0403fae9010ab07f0c742180418217fb7f320aeb8f95b071fae12813290bc001aa1068063d94d13ddd0f8273062e81abc7a2064a18e1fb97f8193c065981ab47f27be063a90be9add0e8106adc193175df46b43b29da0160e0ed8548069ae1528163c00db857056b5fcdfc44af6e3e56c1ecbf95b069f2d528176cb54a053f029d0c6010659150e486c1060dc3060cc49bb3f65e810f50eb031d364ac14fc0e932f00e6418e7525069e1eac1aad773063e58a5efd7bc192d0648cf26400b954505eb818ba3ff5b676c06599fb84e93dd7ca7d95b069fb65681a7cb95a054d419310ea7608043a9d86010bea6c543a05af99f1fe900beeafdc5a07abf65681138060980101aa33c18bd4fb769063bd7fded5794192377b7a5062c4fd802994d01069f9d9818ec7b25b4764062d8bc01e49c458a9b21528106e12f00c062e93e01a6b77e06a81d9018ea5fc7b05b2063f9d9818ec7b25e20648018f6a76b94b05e8418ad3f27774b45f95a97617710638c1929064e48d93edef7f654ca410654318058853a3650c4241 (cond (Nat.blt j 18) 0x403b71d8168031d95417f51ee0609558019275b106dfdfdc197d06bf81a7557934c57e0628dc1227a374037250c11b117d5b27999018fc76c842a043fa98e01066bb723e52c1eafdc7a0400b90659d695fcc19797e10668cb90bba9db2d6c17f800b9543043b2e5e01fecb5490405c2d019625a07ec065c9fa9fe818742bf0ea7638047d07d41f9dc568cd8c18f56e96eb5a77771ffdc95409047f1890a9400b1064fd5f5fdd4c94007653705fa0196e7b67e62bb06b9458c031d8d0117200ec9740403b29d0100ca733047dbfb255241a76c95b04029d8c017ad0eca638046983b5d4e010941ac5771f3063a5dadaf55ec00a6064f819345727b8241afe0a8743805fad690186f57706b90186900d75430439dda0036551c1c7ed94a069bb65681a6c742a043a988601001f8192c56a7b41ad7b8064f9f91fa81abd065a0197c06bc818387f466e06cd819200609149c54656340747f6572071a6b753a0419712c1b3d4fe6e10639418bf062ec1b391b6157f460be1a10668c3603a01f14f04f2dd7652c13ff371001ab406bbc1ec19295677b5064ed9ac1821631065bc1965071060d418fd0063210055b886be06cc9f813ec18bc1b3065e1fc1185ec06a418e206cda9ae10e815f917d062df6e3e52c12a35685270097547040365d14106ad5f893fdfb8388cd8ecc3a69d6e52c117a 0x418612043b80a82701ad6a50688c1875066841af32291aa066dd137207452a1700af231063846ac19391697f51af77b1ae064a6a16e4ac1002c04b419bb5f90619c19ed06794183f0618c187306db819f733862c5ae34ed8032a1d010ca87180432a1ca0100ca87204329d8e0133d061a03c5d1f3b95d54b05e7c193d7eb3e77793e91959dd84f9aa1ad0ac13763e93ea0c03b55141064e403a58f50ac12fe0019a07ea1f07640048419af5ed0619d688183b067841837060e418e1067accb13066a5280dd0d90219f947b19dccd93f058c04803fb29013720ff066b57ac18655f15a05fe0a2060dc19bd32adc9420904196000c9545057b41d01f56dc18804a00fc066a97a01836066f01824066d0182e0618819e63277325f0007621204cc01c8eb0183b1e6c95ed4b0432e5c6012bb3b1061cc192d1e7b96d43b06e5b50ac1739737739621a05da1ef8c99502810a87318042a1c420172b719320a04e8ae4f50ac1a7cb93a0400ef0669c197d5bb06084d85fb43b2a6201060d15bd7b41c41828066b9fd81abd0eda87804182306cb819b72f874c32254182d0b6b95db4b046dee57652c1fdb95490419b2576e508241063fdeb48bb72a5524133c1ba4ad1b5feb95490549c03ae61017200eb8638042063dc6e51948bc6c4cf00c86d42b052a4ce8cb4006ab838819705ae0654ffb1d9641))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x41a3106da432e54e013aa067a16856f254e90ac100db9430419b8ed9fa4b040067522776454d1ba98c421d50e011fa6e71af0cb8438040261508137a9fe56c100f95450465ed076543806629d96816f3fea65490403a9d94101c201bb5064d1ba99c3fa9d96410699d5bbabf6de811f05eb1b4fdb8429056dc19af638421a0405d3cd8fed954904036e54c100feda507b7faa68100eda720418625be06eadb829db656c1068f559079caa8aad7896bdedc1939638542a0419601e8066eae1364ac1738421a04018b00dc97304010b00db9730402418370094e4060b002138c03fb65410064e100fed93040101b2700edc94040081b2e00d8c4e01a22067c019e662406ddc1872061c0186e067e019f60bb306cc18aa1af14db5aa86d82989e41a2a1ccac4063a8a8c6d019620e75438057d9ff403a9d5c11b61b77a21b5170064c09002e04d419e3621061b419f33602772550a416a60c7dc79c19fe061b819f41ab3695ee061a819ec06198d24ef42b41a260a2061e819a606be08b81b7306299ac82d03fc5f41e57cc1ec18ea06393723e56c1127004132067817f81b711818a433d066901af60b5067f0186c067c86a4d9d7b01868067a818642c73bb0aba6c754a041fc1af76af27b27c0fc2362655f01e476c854a0418e6002c84bc19f9066f57ec1869067bcce831a63645e90619419e7 (cond (Nat.blt j 21) 0x100dba81049b01c6767f6a100dba91059eaa5b656c16e300a7651041969065bc1c60326075431805bedaf8c8c1ba006dd01b2c5f06a000a9632057cc026189c10689002618dc1060072e56dffb650a41fed9329059e6ea364ec171a9466b076a843a06e97652c1072da10e486c1070d01b6d76d0698419f16b006bfd9e8e6af00dc75504e32026b322321015ec381763767c63a852a040298c841068f41a2306eed9da615082412c34d122b06ed05ba3d92b04e015d82ec40c76318048a1dfd0c6482c128b002e18e948681060f019e622e9764ac177b06d84a8294f64ac1c7eda5a04056e0b300a943205006cfc1ba900a8312045ba4d92b0419bffed9209041834831920b047f0031a420a058e9086811f9001a63068dc81c1b79015902a41bb3071e1fd9fe9ec031d886010763208057f88c01cae068f01a38068d32a350ec1ed9f43b0402a0c88106dceeb650e814b6fed94090402a0c581060f0186200a821006eb64ca8106de0062949cbc00e8543804ba402150d01099c4b001e81bd4d4021d50c10087541041bee00875360403a1d50100c8754041bf806fd98819e1af1ba128c18a606e8c1af200dba610539403b6a50136c00a973105ee4cf8007152c0701e27a0009854005a6c01d50d01243d0346e3bb00ba953041a6f6fd622069ec006c52806d5f8670007654604bd54d01b7a 0x402dd8c8106ec83b2d8e01b6d842a0484c006eadd85cee10a811b77be27f001c7c7f70668c19af6be06a941cf91e11e51e27bd1e673f27e3612a806d8d4c8bf17800071d44901c731255e0071edfd819a2066b9af41aa4073e149186b1641a20064812f1d0f00b87b406cc81c7d7b206cc1ad5addeb019a86b973506eb81b3e718b9e07d073d9f069e8181ae0185b841f1b959f019b453a842a041841baf06d941894a818b31e006ff5b9eeb610a81cbed87a04c004803b12442cc1ca00a45200b47b006cb826b54000ff5bb1200eb402c91071fc28c1c787ad06cadac0197d067dd7b5e8c1c746f606c851b076ea2b51a537837913073377d063d48841ba34e706cccdfdcee18a81061b81a3a65ca8dbddae14a812340698ded5dae10a81069f01bf86b5061063e8ad018a073b521a041a2b060b5ba69b2d5281003e43e96d5bc0394a0ac2c1c7907d06595e9c1b254f90ad7a906c9cc27706bed1989e00369d54106cb81976065f019f0071b4cccf071f819a6060809c81ab2066c97ddae4da4ae88b0536d19ac41a78069b81cec1b87b000db843046e0ccc8bbb63e52c11e9c7ed85a053b4a8005b00f50689019c8a5d2270295364ac16e02692b677076e2b51e51f422906c99ca87e47e8cc80071883c41c605ad0f20bd00875420428c021d5001071bc1cc193b77d06bed3bc28ddfc1afd)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1075901af6071a8183a06de01a28060a81b76073c01a2e07488d381a3a068d003e59541072c01a25060941c672818ed063dc1a7b4321764ac10cb8548048fa9ee1528127406e881b7e23000a743207b2fe62c106fd0ba6eb615281caed87a07b63e56c1001cb11625fe163084b4e073d81d3a06bb01c60060e1dc41a20060c01b6e6f3073e03101a30070f8a733070d08ddf905182d41928005897f45841cb0341a2d073d5bb1bb5fc41b6f073dd52594e810098657041a2d074dc1ae9070f44a84adca12b1bd01b61004f04f84fd7e84a4a073c81d3606ba01c3c060d1db419fc060b01b6a6ef7e00cb861805aec1d39067e5fec1b673304e5073e81a296e86e97ed06dac1a6106be44a6e1764ac10087521042a1486012a706399be5bbc1b3c4a72230a7610804bbc8ed860c8281067981b6cb83d92b058da9b2e0e81004ac4d57c44d84804842e9611b85ce41c70066ac19af071901bab06e841c330cb95280432e5d60106ac41a776a567d0ec3ec0ed06a8c01325ee4c3f94c81ca9066d819b0065f9ee9f803981a2e7620b65438041b3d7e1064b5edc1b3f0642af381b6706ccd1f8ab0ac1cf4e8a9d7652c10819e0060e9bc41aea004c17ac19ad0729819b9766061f4025080c10a16e706a90182006ab81a2a064a9b98029d4d015a20a7532804192c4f4218ac19ba1addb64ac16f6 0x7fb654241065a01da073dfed965904036e58c157e00ed9550418bb063f41b69069c55d4186952a0020768000c906cac010e63f0030749c01c1dac0091a00d97428040201c71007071c80181ca1005072900101d2d003074b80081d65002061c8017d17763917e168069075d41d317ac06ce41aa1069a418e906c9dca01a3b068cc1c7b729061ac1873060b41ba972e752065943c0f7ff6fb181845bc2a108601165064a802a1d18133126406376cca7e94b041a280630eca618059e018c19001786341790647a7068c81d2c25de41a60068d81d7006c881c76061981ba4287589bc58dfe818e43419600eb074b99381cbd06991c8dc90182806e982acbd982f7073f01a3a1351418ac109ac9815c29d364ac1322265c7ed84a040175176631061075b41aff071cc58077f776cb84a041bb2071c29b2e1281073dc1a357a2068c418612f0770068ec1b7f00db853050269062f87064e83941a2c060b29f2e128139d98bd09bc017162c17016c701d6806be81c6e073d01a3277f068b8183e13b09fc8bb5db5006ec81a2a06e98ecc0170072f98adb068ec1bbb062ec40095213041aa2062a81be807490f401ab4381bb0075981af8071b01cf2068c01a3c068d84072cddf41a28060a01c6a00ba8510452621818ad072c01ba706e8c8d41bfb2092f02ca001cbb16a16c16d628301bae61dec1a2a) (cond (Nat.blt j 25) 0x40081ce6005381a3900507c068e80101f0029d94c1002075d801018200061002ea1cc1005074a001419fe004074a800c1d2b0021ed723001e01adf4c1bf62827a067677f076f1cd5aa018a8001dc1c5e48906fd41c795f20819ab11de599400676ae1f30765f275106fd06bdddc18c18a2b8d954a041bff470001d07c5ab01b818fe077a01b7245b3c1ca45f0068c802a5c8810769c1bf1157b819a7066941dbfbad942a0432e0860153500ba827041bfa001bc7b07ada9c1bed071c41ba706df54ac1b7b76f0e954380418f81675ea069a1dbc03b655c15f900db93306ea764ec106684183b00a9322045a69ae4ca81072d41cbfbad543a040298848157a066fc00631b81e27d9f878c198aa8719f986b9fa1306ec81974068b0206df819b2063c15dc0074c9e1b70620611e167d1e27c194aa451ad5467e57e706ec41a2b29db9351ce4417a061f7b67d52c14f306d898e550a81006d1b0627c6f86fd9e9c2a6a7b954a046a4e065d41dad00ba97605f81f881c38a3b942a054e0328c860100ca73404067470ffed5429055b8192d066ad68001aa0749c6d99c86dd33d91ae694181cef0739dee9d8d48ccf881a206e909071c87067f9698196e641950b04457356a6e8327641a0419fa574070d002e60c8152b638061bc1b39001d231a63c6c86cd9b90581ceb00ca976041ce27b54fe17d 0x400c2075800111481e001021e60052019f90040e0067e8011000a84160400c981bec2c0010b0b74ec00429f061b80101df6005073a40141ce40077c02a1c8810060ad065e40142b067f30062366f1076007070d80181ce70067046260060b17a90060ae06ec80142b41bb500506d004070b40101be80030788c00c1e40082b4193701134295550e1c2ac90a66e42297244a8072b81cac5a2a76b85b055d32e3b56c106bf01bc19be066e819f80cb721806df550a81b7d942a041ba5064)))))

theorem ok : empty (outer blk 26 700 27 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 26 700 27 CC8.ok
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
        exists_eq_left, v582]
      cases h 2 4 6 <;> cases h 10 11 12 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 2 4 6 <;> cases h 10 11 12 <;> decide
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
