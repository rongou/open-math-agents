import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,true)],[(2236,false),(3021,false)],[(2236,false)],[(2237,false)],[(2749,false),(837,false)],[(2749,false)],[(292,true)],[(1930,false)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x5e00db9840400640a500cb9840400e000ea9800400be00ca98004013800edb730400a000ca87304007e00ba8710400a100e987504007f00c987304007d00c98710400e100ba9660400bf00ba9630400bd00ba96104010036e19c10000002fc100db8650404402ea184101300e9865040440326184100f0b000b98650402c0329d94100d0ac00b97650402c02a5d941002ac02e1d841002a5b00a87650400a76402a1d8c100295c00987650400a3680261d8c101000cb8550404402a1d5c100f00a875504007800b965404007600b965204007e00b765404007c00b765204000000af04032e11410000003fc100a8745040100261d14100000007c1009874304006500b964604006300b964404006100b96420400620087647040060008764504078021d90c10018c01d951810018401d9510101f0076542040000003f0402a60c8101000b96360403802e58d0100c00b963204034021d8cc101200765360404001d94d0100400b9624040000006f0402e5888100000003c100876230401801d949810040076524040000002f0401d9488101c0094212040680250840101800742120405801d08401014006421204048019084010100054212040380150840101100932120403c024c840100d00632120402c014c8481009005321004000000ef04010840810040032102040000008f0400001fc1 0x4022d0b965480402350b765480401f80ba98380402270b9653804022f0b765380402230b9643804022b07654380401ff0b965280402270b765280401ea0ba98180402230b765180401f70b964180401ff07654180401f30b963180401fb07653180401ef0b962180401f707652180402320db42180402300ba421804022e0b9421804022c0b8421804022a0b7421804022808742180402260964218040224086421804022207642180402200b542180401fe09542180401fc08542180401fa07542180401f806542180401fb0b932180401f90a932180401f70b832180401f50b732180401f308732180401f108632180401ef07632180401ed0b532180401eb08532180401e907532180401e70b432180401e50a432180401e309432180401e108432180401bf07432180401bd06432180401bb054321804016d0b9650804016b0b964080401690b96208040171076520804016f07651080401aa0b421080401a808421080401a607421080401a406421080401a205421080401a50b321080401a308321080401a1073210804017f063210804017d053210804017b0432108040000005f0403fb704100600fdba5040105cc03b6e94100000037c117000edba30403c5b803b6e54100f00ecb950402c036ea44100b00cba9104006416600edb850400ab00ecb850400a900cba84040066) (cond (Nat.blt j 3) 0x7b6e50a41008ebb6a50a4100eabb6dd0a4100bcbaa1d0a4100bc32a1d0a4100bcfa61d0a4100bc7261d0a41008abb7190a4100dfbb6d90a41008abb6990a4100aabaa190a4100aa32a190a4100aaba6190a4100cb0b8e61d90a4100b8661d50a4100a9261950a41007e3b728ca41007dbb724ca41007e3b6a4ca4100998da3b6e0ca41007d3b69cca41007ffb61cca4100ab3aa1cca4100aab2a1cca4100ab7261cca410079bb718ca4100cebb6d8ca410079bb698ca41007c7b618ca41009932a18ca410099ba618ca4100ba09fe61d8ca41009f661d4ca41009826194ca41009e661d0ca41008f26190ca41006c3b72a4641006d4c93b6ea4641009c661d4c641006bbb6a48641006b3b69c86410069bb7188641006a3b698864100ac098aa1d8864100ab899661d886410098e61d48641005f3b72a424100684bc3b6ea4241005e3b7298241005dbb7258241007f3fa9d8241007fbaa5d8241009fbb21d8241009f08bbaa1d8241009e88b32a1d8241005abb7288241005b3b6a482410059bb7188241005a3b6988241007b2619482410089661d08241004fbb708424100597b64842410079261884241008c83f6a6201008c03b2a6201008b8372a6201008b03eea6201008a836a61601008a02ea616010098436dd96010089036a612010088832a61201008802ea61201006902e5d5201 (cond (Nat.blt j 4) 0x40366edca54904037b4baedb95490403b64b8edb8549040420ea875490403feca87549040421c9875490404b0edb6549040371338edcb939040336edca93904033b4aaedba9390403ef332edcb839040330edca6390403a24a4edb863904032cedc76390404a0edb76390403b4ea97639040434337ed87639040432ec876390404303e2ea8763904042e3e0ca8763904042c3e3e9876390402fcedcb53904036e470edb853904046eedb75390403bbe9875390402f4edca4390402f6eda94390402f0edc8439040362464edb8439040462edb74390402fbed874390403a8ea874390403a6ca874390403a9e9874390403a7c9874390403ee3a598764390403a3987543904036698654390402baedca9290402bf42eedba9290402b6edca6290402b4edc96290402b6eda96290402b0edc8629040322424edb8629040422edb7629040336ea976290403b62b9ed876290403b4ec876290403b2dc876290403b0362ea876290403ae360ca876290403ac363e98762904027cedca52904027aedc95290402af3eeedb952904027aeda95290402e83eaedb8529040272edc7529040330ea8752904032eca87529040331e98752904026aedc65290403beedb652904026aeda6529040275ed865290402e8ea865290402e6ca865290402e8e98652904023cedca42904023aedc942904026f3ae 0x1013ea192486c1014ce1ce486c1013da18e486c1014be1e548681016e94b61e508681016e216508681016d996508681016d14a508681016dd4961e4c8681016d5d64c8681016cd964c8681016c5d24c8681016bd924c8681016b5524c8681016ad4a4c8681016914dd086810169d51cc8681016814d9086810168d518c868101685498c8681014d93a21daa42c1012b2196a42c1013921d2a42c1012a218aa42c1013821ea48281012a2192482c1014c485d9428100188febb72ea64100fe3b72a5a41012ccfdbb72e1a4100fd3b72dda41011e8fcbb729da41011f3fb25da41011e8fbbb725da41011e3faa5da41011d8fbbb6a5da41011d3b2a5da41013d0f9bb721da41002427013c50dd4e7b6e1da41013bd287faa1da41013b51fcf8fb6a1da41013ad1f7b2a1da41013a51ef72a1da410023ee013991e0eff6ea1da41013911effa61da41013891e4ef7b661da41013811dfb261da4100ec3b72a564100ed5493b6ea5641011a4eb3b72e164100eabb72dd64100ea3b729964100eb53f3b6e9964100e93b725964100e9bb6a5964100fd13dbb6e1964100dfbb72a524100e8d3cbb6ea5241010dcdebb72e124100de3b729924100ddbb725924100de3b6a5924100f993a3b6e192410139bb6dd9241011f10bbaa1d9241011e90b32a1d9241011e10bfa61d924100da3b72d5241))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x10198ee32a528101986e3299281018fee3259281006f9d6e1d28101aa5d6e5928101aa98f21daa52c1018ea1d6a52c1017fa196a52c1018da1ea59281018d21ea55281017e21aa55281018c21e995281018ce1d6592c1019ea1db28ec1018aaa1f24ec1018b661f18ec1018ae61f14ec101886e329ce810068152e1ce81019add6e58e81019a5d2e58e810199d52e58e81019a17ea1daa4ec1017e21d6a4ec1016f2196a4ec1017d21d2a4ec1017ca1ea58e81017c21ea54e81017ba1e990e81017b21e950e81017be1d658ec1017b61d258ec1017ae1d254ec1018c97a61da50ec10179e1d650ec1016aa19650ec1016faa1f94ac1016f2a1f18ac1016eaa1f14ac10188dd2e58a81018850ee58a81018896d21daa4ac1016ca1d6a4ac1015da196a4ac1016ba1d2a4ac1015ca192a4ac1016aa1cea4ac1015ba18ea4ac10169a1d698ac1016921d298ac10168a1ea58a81016821ea54a810168e1d658ac1016861d258ac1017a15fe1da54ac1015f61d254ac10158219254ac1014fa19650ac1017815de1da4cac1014ea1964cac1015ce1d24cac1017850dd94a81017f263908681017fe638c8681015ae61f086c1017eea30c8681016b592e58681016b95821daa46c1014fa1caa46c10148a18aa46c1014ea1ea48681017aa0e908681017b5928c8681014e61d6486c1014de1d2486c1 (cond (Nat.blt j 7) 0x4072c060bb6e3a9ac101f91b9f61fa9ac101f89de661fa9ac101acb72fa5ac101ac372ba5ac101ad41824dbae96b0406acdc8e96b0406fe060836e3a5ac101aa371fa5ac101ff36dfa5ac101cb329fa5ac101ec1acf61fa5ac101ebb21fa5ac101eb1cfaa1fa5ac101bc2e3729a8101bbae36a5a8101e99ce2a1f25ac101ccee32a5a8101e8a1f2a5a81019db6a7b16c101f9b6dfb16c101cbaa1fb16c1019b372ba56c101af9f836e3a56c101efb6dfa56c1019df61fa56c1019d761ba56c10198b72f996c10199dedb6eb996c1018fb727996c1018f3723996c101ab9ec36e3996c1018e371f996c101eb36df996c10199761f996c101bcaa1f996c101bd661f996c101e936faa168101e8b6fa6168101e836fa9d68101dfb6fa9968101df36fa59681019e2e3729681019dae3725681019d2e36a5681009832f6a1681019c2e371968101aeaa1f256c101ae2a1f196c101acee3299681008f2eb25968101abee325968101ac21ea5968101989d936e3a52c101d8b6dfa52c1018f9d836e3992c101cfb6df992c101a9aa1f992c101aa661f992c101a9e61f952c101cdb6faa128101cd36fa6128101ccb6fa9d28101cc36fa9928101cbb6fa5928101cb36fa9528101cab6f9952810189ae372528101afa1db292c1019baa1f192c1019c661f192c1019aaa1f152c1019b661f152c1 0x57ac3f618e017f85e40628dc901883f72620152743b6f75a50fdc978059b8ef0192ebf726810ba973804923c5be45023e00c5327056edde44ac187b46e3f70e8149c8b260c82411438c2ec3f61d2010ba9648052f72590ca4173600c3903daed14d200ee5c802e1cc6016c3f61ce01c973209065cf14ac1973c62b065cf086c10b8343f7192010fdc65806e3f71a8100ec655042e190e01ec6432905db0150c8201631ec5210907b1950e416ab0b865480619770ac101790037189410762108058a803a40ef5714b300dc965047f1ca188002e1cd01a83c62b05b9003ab3a04636eb0eb63100fba8405eb8e0fb8738048bfb258ca4101d976ffb2a8101dd772ffa6c101d876ebfa6c101dbf6ffb268101deafec9a04073b062ab6ebb26c101e9b6ffb228101e936ffaa28100dc1faf2ff6a28101e836ff2a28101dfb6ffa628101df36ff26281001820dcfa98a0407fe778dbfa98a0407bf722dcbea8b0407bd720dcbe98b040772061d36fb2a28101dc01872dbec98a0407f476e061c36faa628101fc9ed72f6a628101bdb72fa5ec100186adbeca7a040061a36fb25e8101ed663b25e8101d8b6e3f9ac101de325ff9ac101ddaa5ff9ac101dc3a9fe5ac101bab6a7b1ac101ce0183adb8ec6b040060e36dfb1ac101db2a5fb1ac101fb1bbf61fb1ac101fa9df2a1fb1ac101fa1dfe61fb1ac1)) (cond (Nat.blt j 9) 0x1b3ca72a05a9c046f46b520064bd680193a1a40fda85805bd4032e984131907b007643004dfd06579432995201234009654504685a964a048e02e150e010b875480550dd8ac1010e818705720ba974805d0e58ac101ba418734af76f5f90639dd957ac356f429365b7ca94a05da0043c6e7061c52b5db57dc18e57635e91750628adf2a5a812a846e30aa82e990e015f7b8fda6a043f69960106b00a965004a8003a59541771e95432907a5950a41721010cd5811f87743a92b042e1d0e0132627e7e0e96432904025909412e4201e1ce988681010b4ad9de1fb1ea0af1d2a58e810b87418040258c94174a621a07a588424101698699ca3a5484241010a5fe1095ac0ff9f0605684e847c77073862a5e6061060e003b6194162306389d8d7cc2942843f7246010610600620ba9318041882ea5d60100c9311041a17ec9f49edee40314c5c15fc380371898100dc92605a8bb58842416a300c521104ce25d7086c16f90ba921805be82e1c42010fb8718054a19c95e801d440810670ba9658042e194601651920b0403f63f24b573d30d5f73818255f1062c1cc41bcf5354697255b3419f4fac1cd149a26d5ef06228cc49bd300dc525043f7152011c3ee1d2010fb8758043ee192014ee4740ec7687287fb150ca41ec6542905ae003ee0fda81804ca00370c9414ab7330fda8380403f6a101 (cond (Nat.blt j 10) 0x7a594ca417eeb4c653a0599404ef4eb7761260760a20e70fdca88052ed3062a41869061941863060f56fed329ce817f21c2fc3ec4b490b15a622a063f818346e86ea0669d7060a17d9ae0d4b484a963a041e82f3a58c82410e007a84a621a05ae42e104201417320a0403725bc6b20fd87180519404e1065c04943f6192015fb57d221063cc182b6bf6e3065f952e18e817fe7f46ae854a93b06d32a4e814f04a884a952a041b82d82d402e195011330b854180429d51d886812ac077012f12e12a43cdd8da2419690659df942a03f1fac4ac01d0c8415f21f81e4006432107a990ca416aa7c3f6992010fd5e16f36b5733065b4ca63a04c5d882810b43108040097853fd1ecedc193b7bb7b707463d005e018e72fc40c0a000964330590e54ac11eeea94329057e43f61d6012f427e116d0e8190ea4ac17b5b7ca64a04006eb7ca95a05da82dd50e0196543290400f7101a832a596017780b7643805084ba58bc05aa4e63782e87b4013ac6cc19c1c404a347e470282e5ca818b45b45344f01b8065b9fa1ec19f8193d7be66e556b0900a874104184df418af060b4bac02a5898106b06fe964209042e9cc6012fa074317420a060e9886810b8310804047b4770fda8480610e98ac172000b874404191df42e10c2010b84318052743a62b050dd8868184a962a043f69d2010670608d0dc84281 0x1062f6d31d4e81c7da95a04bd7aa54ca41e65210906d3254e81849521a05abc022e00dca91042a14e6d325ce810740a0ea9310907aa5cca4174c931a0436a5d2017dd06582c145eaed3258e8100894280fdd272900a932507aa4c8241067874c93b06dd324ec1ea9210904025884c10fdc878043f6dd2014a5602dd04201666592a8373c202dd8c6010f800187c416320a057a42dd90601007dd7971f6a5a81061e3aa58ca41014ad2b918002e1c481060d43f6dc60162000187f0628d7e4d08eddbdd6d50f43b018330149c18a05fc060c0187c5f6061e818a6063994bc3f4810e443f7216013c032a14810650018773adb4c763a054800321d0810fdc74804323c013e5bbd6bd2a43840061c93f0a062f818603a8063061a98a13a8fe8ec2d3218e812d8c43dc2e188601013f13b4186f5018715eb061dc187b062ed49018fb139064c58c56c48d419eb06195bec19ba060edbadba4eac182d5324ec10f112d62476252e4e616c0c4fc03f721014f714eb4eacfcc61d45c3cca0620b83a52ed061ac394e0f53dfed9cc04f9061d0ea03bc186c062e0700ca840043f7212014f4b4c873a04ea4e9dbac0254c9c1009632704e4470ed102c9c013cc186e3a20e9061b17a1ff018b2843a90b0572c290c0eb142c1a0b5410804010c400135cc6a42c16e4138001861062b4de4b849ac183f0e9)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x42e14c6015737d0dc18fd060854a62b04db85f818005e02a97ef07d6f56756316232eb32906abc1929063c42d7aa590a41069a818aa063984adda1106bc841a3137544d1bb17e97f82e50c6015974bd431068d193b9e64310905956e690c818f86cda84ddc75e00a956f018e70b74308042dd0c6014b9748652a05381b9ba9884241ea9652905b9baa588241b5ca64a041876b7c965a06d7258e81431620b0550d882c106398d12c537621a05ddcd009e04062e81f52d9d2188681ea962190405ac275068dc18b3735170124b7c964a04481ae17997a82e50c201b5c943a06df250e814a73fb067f8010c40410fdb738042d4c42015360b8753804fe418bf00b754404cc03f79950ca41ea95429042e550e01009a169c197e1bc063e81e02066d18d0ba018e8074250e8057e267063c5b0e2063eda8418f9064f418c1a2d00b8742045cc2e19060100b8642041a03f6d9201101aa7063958dd8d58cc6f9c060f42dd886010a05225306b8060b5c874a041a42a0057726016d063a940bb063c19b018f2063d819367a0776075068d418b676475e07d06100432040418ab482c8298406b13c0da9658041838654921b04057323c4019625684576a25b2067a41862184c50b018e4201cc0321d00107166587ca95a041e091b574c953a04bfdae490b95218040237754962b054805b4d008d41825 0x10649c192118193f35dbc2ac490f0ad1b00b54318054c5882c10b75318053d87ee5d50ca411fb23c77500c918ed5c829418fc061f82bc7f6d725d2811fb065be15258ac11001d50c011f54f100b87540402ff1f50b5063d6a5f996c100bf419331e559d8c02a5894176cb5c964a043d02d50c201743921b05b0fa001a712f8637068b89b03b01ab5060f9d00b974604193907400b7434041d01934062c14894e14d3aa5d0a417b573b0da975804f07f0760c18f606d064f802dd91415c02f26290630064323047e530770fd87c964a043c42dcc42010740095213055e8284192600c873205d4e486c106d0065203043f71ce0107e063881b82dd48201771475543621b0431d50e0100b98c0da9648047882a0dac1a76062fe5950c6410e7176c8da96a047179060ad90e486c175c864a043883f71d601066b10d8842810e9b3c762a04183600af418bd7b943b5a91694b306c0e30702402bc5018a60b01b71684b21036a58e011b807e00964310418e6062e85c03815c1ed9de885a6069181b402b91654af064ec3941ab2063ac3f6d8e011c18ba458f01922741aa6064f19e3aa59524100b86560418b45a2301a4c5908281853942b07aa50824100ac97d17a403aa594100ea963072d90ca411b7132069bdc13e063b5bd5895bcddbd3b40261944106299d784ac1932060853962b042ea14e01) (cond (Nat.blt j 14) 0x17b15796ed4ef6bb6b006a9cb945941975065ac41818b74f7549d053ff01a9c6f41884a4184a06d801b3e067901974065a81968265005432105b9c9b1ebdae550ea4ac15760c18b44f4489c6df2952813fb01a8c49c19b02731701ed0605ba3e03a457ce96520907a59486411b52f52ea437521a04bbcc5d482817f81ef1b4019f8226e388f87e91c47f08f1e9c8f55b4067d6a5069f0ae818ac31bb1ba8a25e99ca9b887f55c949819ae207e8ed8888447000c9652043e4bb18b41835b7c643a045067803dd5d0888b90067a3b32670754208053883d8ab001d94c012e91ac060c419e5b5c643a0402671ed3a91ee008ec7cc8e4196a5f40608800db8c197f0ba569063bddf590e482c13e01f0001afd4bf065e5e8d8f5ffd5e48d8197d019c59c19883d499c9844f85c88c5a4fc73c6c02e9d58122d0ba543805bb062b422b06291de8032a1401314f48f45a4eced729d28166a06688f7552a58a811fd26506884882cf21ca815b0019a88e9326016b4f55089c1afb1c025d900123a3ae3aa1cab45c19983c8197e649743920b0418e30199c1aa917d00fdca4043a19b81a652a3123601af70ea236065e402dd90016001d90c8157b0eb065adefdfb450693b122a0f03b32350780649c3b4ea478019790fea8580452204e59508241854a92b0419406603291ab577063cc1a2f6350a20aa135 (cond (Nat.blt j 15) 0x1146fc182b6ed5f10c25ce4c1f01b006ee6ea3e427e36606cecbc8006afc688c6e93e36ef0ba9628041b391a72f8001ae66fe19c908d4506af4680a3e93e16ed7e547f7373eb6f7067bc1a6b1b70ca9758042dd48601e975329041872178001ae23e3066d403b2e9c16ff2300c806dc419ba2773023e4381cdbc0181801be01f0ae0ba0006dd43f2d0e010fdcb480402e10c813b7e9843290403bb11ccffaa596413bc183f72da0106a00ad50f0f06dac19e4066e019b21230fcb658059b49a8aac406800cb535043f72ce01068e4ff488003b46ed372faa1681531389a419ff0ba0aa078fea92090403b10fecb38043fb2d2010fecb58043fb2da010fecb78047e41f8595d6e56ba3432a5d20124aa10bc32a5920123f06cf419b6066903d59a19808f7faa4ca41fea9429049f2d72a4e81525b5ca94a043f6d4e0123b067c41f91c43901f3faa4864100e8daebfaa58a41fea9649049e8aa02a819c06b76b91396bf06ad8bd1aa05d1f81a896983065e12a9b0a12752a72762a627406b067b03f6d520107646b00df9ad5be93f018fc6707be5a46a06bd06ad0bc85c803faa5411362c02e1d4810b87508049c03f6dd60100765000401d95001fe965090522693e73eb27e22b43b762a049f3e590ca410fdb438052c8e9806aa6ef6b206aa4b9c59c4b13cc3388989e801d50c8101cd54cc19f9 0x101e88ff81ba27ee06aa0193806ebc1b3976e3362cee833663e833c4e2eca64290484bb001bad7a03fc06cdddb0cd0937f00e965304183706af42ea58e01963e52b041b7d06cbc1aef5584654bd0ba65480403f99541dcafe9b0564b4069bbb2994a4101f901a7e060c01ab606dcb6a590a41061ed7068d41a69141b2906b97f9884241974e63b040398c94101d981b6d74a336565010a0fb1dc807640c1b2800fdcb405fd1cc1cb10b90981aa6068a1cf01b7d06da9ef06324069d8806499a3b63333345625b01d0001ec201008076000fdcb004fd1fc1cb1ca10a90881aa206891ce01b7906d99ee260f94ac12ff069c419213b10d532f32e5ab53d2ff990ca4101cf1cd4cf019f100e9855041b6206dd41afa06aeba5d50e412f80609d3b41aab194b7a5950e413b1062f81a3a334fe52109042ea54a01da9fe5b040776da9fe6b0419fbfe6532904006be9cc9a738269301ba20fcb538043f2d52010fdcb580402e14c8100b854205ee1be9bd8fe0fc01a6c06789c9818fc06d9c1b347a6e98532907a6150e412ec068f81a7c06aaba5d0ca41063b5d6ea4e812f937c0fcb758042dcbe40727183f2dd2010fdcb78046a5db9cf1bc8fc0fa0f99e813a92981ba9060901b3f77e068ebaa150a41069fc1a372e14818e71a32b237706797a590c241764570001aea29ca08e41aef73333f))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x13a74bd06a9c6c7f9950a413a256e012b5f9128c03ea5941060f01af622506abbe990ca417ef46b06ad5bec1f832661178c500e542705d01f801a7d0ee06494606bac536f065d4dc4ec004a807084183806bc88841aaa24707a069b81980070a9ef81a7f009865304e184ac8f15c007bc069e41be300b8746041ae606b901970984e62b04ea81c82c52ccdec006fec333107460006fe81aa37e5461069b4188900b9742057f01c81af24ac1cbf4dd0047f7b600a654504182e06ba07dc1b38063e81bb200a9623047fc18e10064201057c9680d850dd882812223a236f0658fa6150a4106af04e4ca57d8372dd601011e1ebc187406be81aded5199ef10e1b5ca901aa26ea069901a6c06ef12f818f446e06db81b2e06ca81b280a5062b98d261394ec1984e63b04e8d700e5327041991068eca06aac2e9886011f6062e105d88281085410804bc4d9c1876064801afa141b2a069c001948041ea65329046a2df299681011b87bea5bf96c106a941b407a34b206ea91887b1bdcafe6b051eedf298a810da9728045dba5c842410660db721804cf36dff9ac1063d14c01bf7069b82888d80eca9629072a7f9ac1069e52001a2e7dfc81aac064f0183e06b9019a0062f81bb307b24ef8e95388a3ec36a06ce01af806bd0dc8185d2e18e812203f00dcb7480418fc33d069e0dc81801872a7f96c1 (cond (Nat.blt j 18) 0x117a17967f0ba943805a88df4fd07069a040a83b26a00dc8758055b6df21928106d809edca878c5b40060d13f4689d6ea52810729c1b6e0754308047c87805a804fa0b86538041b6343c076431804eb9289c9bb2190a411661740dc8658050c6482c1653921b04a07531080419331223f007b01ea9ea01b2a43673803fa590a4106ce81cbe66efe9654904186d4320018254ee0e1070d08fc1ae206ae9758a3f5252e04d45b45b81af406b981b2441cb01cb006bc02f41b3006cb03a403994941a94e62b057f16b01b2c3d100dca8405fb4f981cd99c1b3d1ea3bff6543290550e58ac1ea9f65b042ea552010139818725fa06cc03848fc1ae801395ff08d8e070ac1a2b007432305cc81cac2651b806af02fc03995141101af9fe96209045852b0193a067c16a8ea9188edcda0ee0150c420101fdc18224e006898e901b20241ab43c2be10e58ac13b8c84e62b042ea10e013b50dc843806a1398ac17e9dcfea8a0404b97f022a00fe965041bac06e881b7e06de851daf1bd8372d0e013beb4c962a05c904ec96529055d41ab30ba012d01aea467133064b11f804b372123406aac1bf9069fc8901a2dfe96219046c4eace98ea86d007e84b17ee47f0a406fbc192d062b5fd41b33471069f41d01c0af5a141ba506dfc1b7b06ddd1902f419b960197d00b853004edc372d4e016fd0bd1ac230 0x42dc187506e9dc86a42c1b4ca72a0400628470628cd0a777a4ea7b877447077006ac10b81baa13e13d32512b53252c5260629c18b253c0ba53a07d3e74f9310f90f4372a1601635061c482341bc10343276dcbea84a042c800a60b63ed42f0a7032fa59281182bc7c00061ec77b276e46a76a13813706aa8bfc4941d2c23852c5265200628418ac5360b45340770741f05ba5b45764f3187cc029d51416330db5438048b46d72fa9d281cb7e96b042a87ac0061d90d4fc90d19a40061d44c94994813e8187b062994c02b94b81c44c51941cf66e206e5ba5ae5aa528301aaa066801924062f018aa76a843a92b05bf5aedb8c1c2306dfc1bbf06e9ddbddac02e18d0100b86440539402e10c0106de9080f9190ea46c10a3278fe9432907fa48424100e954507213a4ac15e507a06b1f71aa0bd386e9d6e19281072fd8f81ba622b4283e7243f4b00186a5331274ef4f5061ed49428d48d3ec187006643a6b70635af4fd57f5a3126401d2106e9c1b3706cb43f13881b7d1e55a7069dc36dd0e0106d9840764308052edcfddd46804543920b05ae00061994bd0d848c4881a773bafea952905ad02ea54e01430f9543290721ba56c1ea6f95b04d17f110eea4a813b7073cbea64a0405271761a4531920b049941d0c420100183b52446757e57442b6a8009654304edbfaa55241123440250c841)) (cond (Nat.blt j 20) 0x13350b85218045eea1798ac10018e15aa17e56656c063c95f03e95e819ec17d57254c5262fb0f32fa070d01c3c071801ca0062e07c7faa58241228fea963904d4bf06eb81ba0071901bbe075fdd5258ec1fe6543907fa98824117406fed1e9ee6a4f98ac1ca9e62b04ff87d72df996c11be521960b07d94842411a10b90018ba57f067841c33066e41be9070c4be02bd7ed7e55a47111f019bf00dca8604c0dc871805d8c18371f50018b357c13d0dcb71805d2ea4e813a81f2060d005791e8066ec1c2d066cc1be32f24bc071bcde81c2f06e941b733a2060dccf5906482c11f03bf54ba93a040062b55d85a94c94e018be5680e6566062cd4f85a42a41cf1641abc7e4074f8cc41be026a1373f806ad861af13d4f24b94ad009652107fa58ca415f05ee53e0dc87480500660a91e21f0066ccac91c108cde49bd8c6482c10b20018a8062cd406add0d41bb1074e49941bbb7bf0ae16553953352d062b818b95630e15610a4164066cdddd1dde853c4353b5ed0ba0a2105b01b6967b0af4c9c98ad1948e8b46443a23d775242d41bbd0bb061e42cc8f32fa612811e30018a6482b019b177f4ef77506bbc1ab543306ebc1d372637bd16353753152b062b018b75610bf53f0a2162062a0c196fd5effa594a4116906d999e02b1026f628462237211850dde988e9dc866a80b87218041c37 (cond (Nat.blt j 21) 0x10648ca5b6601dc1ca0068981c36071d81c7e073887816a16b819345be13c5bc5b41bf233218f19982077e41c2406fd1f078d01b3a077a41c6e7fe1ac070b86b5fe02b41e88f98e909805eb064896cc6fd69d6b419335bd13b5bb076073841c7f068941c35256d48c8766563b5c1c75071f41ca11be965210905fd14b95e418a8f965439049857edea5ebc1c6b3a40777fb1aa637462423b7c865a041c342c8e88932fa9d6817ef754a92b052ec0063f03d939c9bc1e158418e30728c1931079fe9520905ff80063e81b81cb91b757f5a5064ad6d44cd6cd8fc3e96fe5b049b01d418e006fe81d8789ef80063e0192357d063f81b01c7163d1b55a3064a56cc4c56c419b90718c1b96dc1cb7071dcd290c4372a1201063a1ea01c3e54a963a046c9df4372d520112706da9f901c6806ed9ba192bf452cd9e120ba5408052547620a043edcea58a8185a962a050a4822c1f2fa616810018fa634066c01c3a065776070901daf070b84841cfe2bd201ba44f72b706ec028864c03a4c94126a17a4ec1016d418f7063b01801c6b072ac6a55c55dc18fd5a71255a557d5ab1a8067dc1ba15d4c4c983f8c57f068b419ad070dcf8615258ec10ba854804306eace67367b150c52a2a1798ec14311a31a1016c418e8ea965090458c18ae7ac0640018e60689c1b3b66f6773250b8752804d89485d82c1 0x106ffdc749858dc182d6f54fa06000193b060a81cb652b0e6076f1da83a0ac43ac0064e99cc8b8bb91f01cb952952a060bc1e37071942dc183d13200a942505e801c6c1418306762a9b7ca85a043b8be01c73001937060c8193d0609958dca8197e2a577e2a7071a85b5ca84a04367566f6732ea47800b7644041cb407181490182a52500193412e0aa7a17bb7e54e152457d070f42dd3980064cd4fc1b7c063b9c981bc1c01c53c41822071a09f9ba1bc0bcc18d1e94b11ec05fb064c87bc7b978d6f56dc1963064e17b45ad7ac2981cf1072c41cad072ac1ca50670608595e5064a5006fcce1640766bb6b525eedf841c7d0a87b97830a906e9721f996c106d4ef06e07406f53107581f89c46a071e1e6df064884e41801851a49a09b00064c07b47b02901caf316d56ec19615eb1695e90655d78c77b9071ec299eddc071941cab7bf3b41ba381bf11620746b906ffc1ca3073bc193612f064b5adc626b0dcb418041dc99802d504810dc8616a58e81071f0db0600192c5f50648c1d3b2fa06d56c3bf4ea7fd23107607512e1f6010d91bdef018f6017cffaa4c641066e01e34531017c41928063fdfdc190e95399d4ea4ac137806a284fd49c1b76074d819170c852180405ee0da079071e01ca45b61e21e133f63e6685316f8066d03c1eb98f01c700608119d0a11260cbe965a0405ec))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x15f62f9643e92b041cab4f97a97a57ab13757112f4e70c84318055c403a54941061d5fbdbe41cabcb7e64b047c0bb44d41df3072e8cfd4f3e550c64112913e23001998197d1cba8197f061b08e81b003f72dc1074ec1d35074bc1d2b5f8061d4187100b8732055acfd818b2061b841b36b46b84e15f30d52dd8a8126b00ac0ce41d93d54d80074941d37061954a8bb9dec0660065dd890b90197900feca40418650652b02b22b4181ea9074d41d2b074941d235f2b3ca92a04186a565564062b01868086b418625272eb77801acdab4ca03729d2014b95eb2be4a306e983f9ca2152a46c152f018e819710687fa072f0186c2be1ccec02e1d581068e419f16e97630087543041de9072fbfa54ca410788c1ca1061941cc76a76ab4b45e13e943b06186df254e811f63e3071bb254842410739d3800076a58d0e0627f4072d81866065c4ae0196d00b9856054081c373eb5271651326a9441c7f2b532a6ff018c819690602b6206078881e20527071f01dbd7f4061801b81cba00ec96305a859f5a9614ea4ac15bf5ba1f9434060e9d2e14e813bc073b41ce14ba06c4bdca6e95b052f40142a003a994811407eb0709552dd8e81654a93b04290aadbec03fa99410189c193e55f9c1ca9060e419642ab06581b9c81ed00e9651059f19d803aa54c10ea0c1c712a76f12fc4f9087950a5add9e41c2d 0x1073c41e6233606acddd50d498dba41d392244a1ec62109058f899b727f9ac1478984c62b05ec01c740efb7dc95a06a5718ac16aa84a953a07b254ca4101aa42bc2dc1869074acb077c41def3293ae00a96270658ea4ac100a963704bb7aa7f9ac1071c41cab071f44075ec1d3b074dd52e98e810ff0f174ba63a041cef7635214a70af7670019b96a25e107ad3faa506411a20728c19af579071d4c949f078d5e85a9ec46fd59d6a1d8418ad0738debcca0c99ff41e2c073ccfe15d7d950c6411b81b91ba019fc19b60ad060fc1d21323066e018a50a56821af12c0739418230619c2ed6997fdea4e8029018370a3074d44e5ee418a332c0190ac060f81d20062c19881802909c89c5bb82074d01d304f723e0e123f06501e0628c9c49c0213813e43c07ad4a5a60019b367c0aa060f01cfe062b9bb0585ba1774c8019b50a227026f23d0dcb7080448488d0d802e1c0814a82ff75b863a041e317fd065cc192b063e41e24074844f40248404107716206913ffea910905fd5fdc03a509411e7323073801ce87a21e806290db54ed4f188190e542c113d52025ed4d7fb725515a48f8f16c019d019ab2682670a2060d01cf606299b9002e18c810dcb63805af8d4c1d7e2f6066ac187807807ab01eaa070c91d1886542c1f96210907b2d90641061f50ee18a81138fea9509059fc02e19181) (cond (Nat.blt j 25) 0x436d486010022eb001def2eb001a2d063f01dac077b0507a9c1cf04b50be2f5654a92b045a9dc43fa996013e923b47456e06285ca62a040766b7dca6a04884af004e0127598ccbc5517001bbc1a2a068981d27076841da5077950fc19f14701720739c5a866ebfeca9690403b299c1067fcaabb2a58e410f26230748818a8062f93c0599d17a7b05e1875c62b04c9c0068b01a216ea7aa13f074891ac1ce2072d81d7c076801b6406b901afe075b12972a58ca410629c4d81d351375675855be7b17eb06dd7f1950a4100ec65104c8faa7f1ac17706b04ea01b941d7b076ec4fd5917f166ff01b901e392b8073a81cbc078a81cb83e9073e81dba075e81d74741f28341e2c061074c03a81d760624e82b72a50b200a65250532d8881f234e0062a50d08b0a7ad063ac18a5dcfe98a04bf802dd4c8116fc6521090402e14d810e67e1074e43fb20e016ba83ca92a07b2a58241ca9e65b044ecaf00067f019f16ba3bf078817e41efa4fe072981d70127538128075d81db0105073c04b56bc65f107189bd1ba84b8b6ae12f1c86b62419ec0019fb067c1ae4ef81dff5f807be53f41ca5075bc4994dc49d2073bc1efd00a6325041e20541d24075d01dae006210107aa5842412294a612b2f2063c96add52586c15ec6ef6e519aa6a1718ac10dc854805abe172a4a81067900067a01ca9072dc1abd (cond (Nat.blt j 26) 0x7b150c241074fea5bb16c10001950c01638658543a057800762069e41d666a107dc858418e0076b01d2e352ec032a58c14660758c71403b2594177a774768638b7da94a0725d0ca4107681994196a001df9073c41d7307585ba0031951410ad07898183a43b630001a7d069c81d2f27d27f67a07dac4e88f250f18ac10cadc1d7c075e81966a84c62b05981cd58c81a6b63100188186ab7dc94a04cc82a40069b59d41f66135062d01da0065901e7a6b2679257b8876e7aab7da96a058f58e5afd8cc1dff0769c1c2900ca6430699324ac1062cffb190a41ec92109059ef6bfb268162f001a665e51326376ac075c5ec4193b72b6367a56350f4018069959c5aa81ea575cd01ebf074e81d280f6067906062b17902dd90201418d4ee5781ea58856fc4077dd92484281eca921904c42273d420001a614d407aec3c99b41d245bd5fe074d819e0eca94290418a75bf6a56317a53b512c075ac19e73418e952f2f020192f064d48856dd3a18c09ce172992811003fb294126e0fec858046d1e80073707dfeca90904a5ebb4ca62a041861074f40722523eca9209051806c0984013b54ba92a05fbc6f801c8068d41e7572466167a341d2a066f3b2a4ca41062f41cf7074941eae077cc1db3383d04d43d4ce41d691600dca658041b3c071e819220649074bb5f172e621a90b044dad7298a817ea 0x5cb0253752e6746322ec001ae206bb5cd818f766f077ac1d77075fcbb41bcbbc1cc006b841c246a006367f062b007a906b801b37077cd4881dab0768c1da17e152a734067dc18f56b0001abf07bb819ae4ad06767e2e067d2e20de9018aa061076881da07e0009652505cc819f5063cdab804c3b01d7e53c001ae706af01aa707da41eed00ba646041de007ba81d782e62e800a8427041d6f07695cb81f6507784c1a250a901a8032611417a0196994d10a54f419a413f063f818ee079a01df477e4a13c1f31076a002e995810b20ba52180402a549c12b92b7065b59ce95318ac1061d000a606ad1d2280b000fec95041aa6fec960905ddcb8ea325ca81721960b04197722d001aba07af81d6c2ba2bc075e9c8c1e341088ffb2a4a4100fec650487723717818a6076d8006ab01fd507aec1d692b7075841dab07ee5a8c1f37076cd5e5690ff14c019775a3064bc18f10638c18e1078ec1de777377147406deca9659047c81d09d41d7a363ec943290429039418bb0688d8e7b2a54a4127e2662ac2a0ec9531904aa41869665001eb84750e9078b01da610387fb188241078d45d5d2e98a81572001ef006a91db41eb307584abcd00ca965041d6e0098643041d373003b299417a87a47a076876666223066362f630671062f018b8fc6431904291cccfc0fb818e5061ac1dbb468171950ca41))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x1853921b055ccbec07ec641f32088067b8aed7c1b949ddb903981afa003d01b220f57eb0788428253419ef33507cc41dbf32d076dc1963336078adac01ead0789613258a8100db74404cb96915d8dc51b81965078ed3a023243304302610778418f16bd32048c893003c5fa03c9ef01dfe0a088a077a81feb0dcb628054dc780732e00cb861048d818ae0a2076f95f007e50ef07aac1ea112f130077ec1fff068f41fa50788d4d55941dab119c4be8ed0dec4de53298a810dc94380407e20ec07cd41ea8532077e15881f28076d8c901da8064d81e220cde3723f9ac118c9800e906c99f801f26076b01df607febaa59064107885ae8d9c193b078c52f81db3321064cda901dff0788e1f2a528107a914b94f81da42f93ad180372618132284ca62a04bfc1b2e074f83fb21e010659402a580c10b432d061e9ab8bc432f31007b90e306cbc1d3d076fc1db12ed061e418756ad2f0543960b0432a55201a95e62b04bbe13254a812fc2fa01ed14903a0dc4340006ba81cc1a01ef91debc1ae506a370eca964905aa81fb3079b81de86ab07dd01db4eca620905ae01def0679c1df308a002e82988b82e48420112037ea94c62b04480abc1e01d407ad06b901ef306cec510206e7e77e57b57ab6a51b0070077bdad01c7b001ae37ac06ce81df6525076b81c2607bc9cdc18f8077c1acd8b41cbc (cond (Nat.blt j 29) 0x41dfe0086540066150ca4127d07b8802a58d4163b07ac41afd070a41c27060adfe4fb04a41df5071cc32bd33163c066ed8b41d504201636001c23066ec4a01d2f12606ac40060b16dc1c7453107b881e3057607ee41e325e410025508c1717891073b5690192562c078b5bfdef95b41ca55b93310609dadc1d293e885ca94a04cb04941c7e00182906d801ebf22f5ab5b43ad579079ec1e7906f842078ac19b506695ab0cad2c01dc1def071b44893124730071f486f1001828078b15c81e2607af929d6cceb16849079c81e7006bd1ad01bb606ed01bb057e067f818240fea838059881ea93e40086321058c81dec074b81e38071a826e633406aa019fe07390ca0197000182507dac1df1575571255ce17298e8106ae03721460100182207ae0d885a9643290402a59141329006431205aac1ba9067d589407fe06cd55b81e640788019aa6a06a132062a0f7078c03e7a98c4241071c61f298e816a277c01fec1b32077fd5941fa85b3078841eb157d5a60718cdfc1f610779d5ad5b08316c95d018f5077f5bbd9fb26150a417f800ec967041b9fd4ed81dbf070f43c8c0f43456ab4f40669401d4c8c12fa071b21f299281ec8732905bf5dd9af99f0cd807f5077e54fc1dfb0054326040194c8415ff115b0196f066b41d50c6010807f107cdc1dbd006542107b2150a415680dc8538041df0 0x4187606ee06801fb0061c874c1e7c07ef01e620a2f1485882c17a75a82f5a952109041b3a98521090598c0214c9415f4064899ccba8eb02ea14a0166e16b3a907c8c6b81a372e32ff3b800187017a341e7607ff41fb6078f01e644716391c28ae0a2b01b6014667c6282c21b12f16601019723a9064c01938061b05a883b71a10b607ac01e36640061bc1ba6301ffc07ed51c18e028ad1189c1aaf0799c1f6507cd55c41ab1767776743952b040061b45dc1fb3281ffa63646e0a2afaa5506416241c1e380a2a215254ac100ea955041e70546acbad8e8196c3a3064a89c4186616400b8544043fb2120117907aa01e2e5372bd96c1001b7d061981aa62b973b009752305ceddf01f3b077b4ae4006dec5b818645b45e518a203fcad41f22079f0b301b623dfc4be01a64061803c41e2a06ed8587ca62a061f294a815e2401e78462a96e52b040061801b7700a965304ac1780507bf461c1b3d2f3079dc3e9fb01a3f060ec3b01e2506ec52984e56a4282d07aa56e01e61ea9653904283d07b819a83a96ea5b041fa3078c56b428cbac6068bc1e7d07bbc19b36e000183c1665bd00a9655041ef9ea952090424a1060b8e84aa8006dc01f2f07bfc1aa7069edd8001622e6068a81a7a07ba81efe843952b07a948424137b84ca52a0721394ac1dcafe5b050cc007ed418324b13b6079803a01f78)) (cond (Nat.blt j 31) 0x1077d8fb59accf818a43f7428074a01dbe1ef060c0fc4da81ee6002832062bc6e06e41be607fa418ab07fbc1801b01ea70a0f10a98801ff568c3a213e186a41e750b95418043d01b7c6ba101a6a06a811bccf003726101062841d2d38c8973280ed3f6062f4b987b1e953a4025d5041074e9e84006f886d418ab07fc41e7fea95439040261504168df01981ea107a9c2836079d57e41f3b7b00054323058f8021d51816760659c196f0098533042e54c6012fa3ec0b8310ec6cd8941ebb5be6273a157f0018a407ef818a007fa8ef830ea0ec8748045f5488bf0eec1a7507cd40062881bb91ab7c1fe2062801fe83bcec95439042301fbb5f11033b706ebd480be81ba37b807cf4ee4becbf41f3377606ad4c992f5cc801aa079e01960066a019782fb1f20028221a9061fc6a01bb629c079dcfe81fe52f40818733e6241c776352fa07c841f310bf062bdaac1a3b7b64602f92b87744bb074a40061f9b079f03101e7632c3a0068a81ef009bf07b01b6c6aa069c01a6e07cc01f263b61d8a58817d16dd5e0de80061f5a079ec01950c41ea96439041fe10799d5e81a80061e97079c81e786f81e806da321798ac16a5468069ac1a6907abd6c81f215fb375ec85329055c97b801a106eb8187706ee41fbd0798c186b3be073bc1c6f064fc1ef976c6a32f12e47ae2e56f50629cbb5bd91980 (cond (Nat.blt j 32) 0x57880065a5dd40065a1fd000659ffaa586410019651a70019645e10019636ee001962ea95219040065801ee800193f5ae00193e6ac00193d73b00193cea94109040064e9cec02624e1001c6f0628802604f8001c6d061fc023e378001c763a2001c6a060a0023b0dcb738040071c9a94007199b8c0237478001c680da8438040071b51bc0071841831001c3f0ba7528040070f8de80070f42e1d4601001c3b060c40070e818a3001c393b6001c385a7001c370b87408040070d42e1c8201001c33060f00063ed5fc0063e803b2a5c10018f800eca92040070c4de40070c00372a0c1001c2a00cb870040063c59840063c19840070d4036619810018ed0a4001c2e00ba8560400a0fcae0006ffd6c4006ffcac0006ff97a0006ff55ac00a1a0026195c10018e300ea94504006fdc02e9d181001bf67a3001bf567900283c00a8643040062ec03aa48c100283a00a7623040062dc1bee07fc418b362707ff4907db4206f954dd4d88cdebc1eb907dcc3b12c9ec0ccc19e97be06bb41ef9001bed1bf201f6c07fc018b21b01def4333a0ab06da03ac1af4009642704512307bdc3c59880062d06f86f4286c062c01c41eac07fe81ea06246253ea3fb071801d7c3efea84329041efd07bd43ccff01da93b60c86438047c40372dc817340e64330018b006f9c6e81fea062b06a83d8207d998841ff6 0x57dc03c1cee16b17707ec8292007e98292207e8070a6c509c2830328141f3c077f9f221567435069e820a2c035a92b40660687a1063c42a10d0053d121305d81fb10a3fdaec18b2062c400a2b828685a743806542d84ca93a044fc5c002c1cea0a3f01fa242332417307eb8398406aea1f299681060cc2bc28d0bc18ec0760676b7060d028ab7354292e342a005c41fb213906407f881fac0e4ea6543904806206b00a963304ab02834072801d7c06ad8698183000416e07ebc4d8184297307fbc6077961d328ec1077881ba2066b1f2e5065e81f761f37bd07ac8ebc02a4c841005ac1fac13378307e982f828600a5225060c46e1afc19aa094c95ac1df207dd001e206fac7ec7a4016907e9028f207de028ee0f60a288287e0a1c8190417d76206da81a6c0780b8540805518842810686a706fa028400f30a1bc28730a1fc29f61660a4d828ef07dd5d853a5f1440a043706280dc8da95a041e200c8543804193a6a60650028e0066883c0286c0a7cd39822a00a1f03cc1be417b0028eb4df58187d743961b041be207b00ab4ab802ac2b100aacbc402a942500aa54a002a856900a9d39002a653200a97727f96c1001979ea9fc5b040065dea5bb0ac10019751e00019743f1001973072840065c8fac0065c43dc0065c17bc0065bc1dbf00196e46100196d5e600196c6e500196b72200196a)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x12f9001d340a9914dc28e10a3b429bf0ee6eb0818ff736069cc1a672ed06ff5bb819aa4af06b8c1f614b6071d450060a98d4d801d0c4c10a2fc1dad12a6be6e112c7ad00965470419700639c1f60078d92b01bfa0770669d2b81c72069901ae854b862a052c8008296d00293707ef4810215bc028bb00c0c39d9fc80a29872250a4a0286006393add50a411280050a0902a280aa18a0a29018dbfc18800fd10282376d1432e72428a322223b07ecc1cf506207484293307f854bd4c84bc390282d062d08ca1729d2810712e75bb52f0020a0842a250a70a6b428291c28a10c8808e4180293107907f0638c8b818e40e200219f073f81ec6fcb90014287f781cfd0a4bc1fb507ef41fad06794aa48dc1d7723e0a0cc19ff2aa07e07b8419734af2a50679c9f72610ca41985c64b047b81c46f018ad643c21b0428b01801761a207ef4292b07ec43d951280e22c1fa9067841dbf23c0a19c28bb07d4320a0d42c892f72fc52e654ec2b047078801ae60075412041971654c21b041a22067fbfb084241066c46064f363fb1a817e4b7d965a043c400ab0f90f80c183c001f6b3a943106af42dc00f5078d90c57e0ca41e682f80aa00b0fe385e01fb30eb2500e916c0a5a0292107e9c1faf089c01ced2ee3205782f0062cc18f23e10a1dc1ff1428062d10d5efc8ac282b0a2c4286b0a96d0ec1bef 0x106ac41a61122068ac1b6decaf96b0428680db431806d32a4a81063d0ca0006a9dc8028e12829f31226ff0a4cc1fab07ddc1e6d067c453fb06198ef81aad3310fe0689d38c1a753273296b70a1941b6d00485ae46164063f8286e0a38018ab141faa07dd81e6c070c1c841c3a12810206a981a7a06bd984e90190a1b428bf062a84079ac1c391271206b81458c18fd720070bc19ef0a4c41ba31616f26f52138c19390ac063c53855a41aab062bfb2588241001ca5073fc18ef062b559c0583f5ad4021d514113f063e428bb0a7b5be419a1064b41aa109bf0c9c1af14e40135028ba0a7b03edbe019a0064b01aa0063f17ac286e062981f640c59c3b83adcb1590206aa819214b2060a82a12cc39804c28b90a7ac3e9bdc197f066801aa5067fc192b5ea0a1b418a507d8c21663222ad060a50a41a770609c01650ec0f90a3b070dac418f6cb75429044e80403dc28f6071b829e86f41210076402045883a4207984197b06588197c2f4062c81aa107fe419fb063f0bd403828f4070901c28063d138019ad0ec07fd81a6e07099ad41d48420100c0a3c829e21ec092f87b41c2207fa01e3e00b076cc4c0021d50010a39028f00a7883c5bb9b8db9831019f6079d01a7c066b41977ec96219041975066fc0202a655380a38828ee0a7803bdbb0292066f069f819206a47374a6069d01f01a2a0b5) (cond (Nat.blt j 36) 0x44a01ee7066f419a408283b063d018254e9062fdcd839418bb4ef36506b9c007007ae81a3c071984a8193d07ab8ba81864466006081c65001b828a20a3d018bf141c6e13c1356ed685e019320a899cc8680287e181aae0659819ba064c41a240769844f606b8020649c3132001b44d1bb19177064c428f30a895cc428a1062f84071b44ec506ab41965064c034f506afc19b90688dc065b560649418e357d001b1b17f17c0a1e01c74155f84ec7181d6807f8082e4001ac28f10a88c4c9cbc287f062f02071ac4e4306aac1963066dc1fbb06afd20a29c28a5062f5a0be4f543f070fc1c7313112e13a57d4f0200079f17001a44c1ba15173064b428ef605f05e428750a885cb45ec28791c1961066d5ac0192c07ee41fa5067fd30768418743ec065a44b01c71064890ea58a8113712e4ed57a0dc9848041d63113bc37290e0106ae29325ca8107ee4af40074f02dd3a81d780a1b81b700018c4a9b88f16d0649c28e94829fb7271750a1cc1aaf14192600a85450419af6be06ad01a2e06aa020a4e81fb207df81e743019384f6061b4f94fdcce04941a7c27732e5770b6001841aa706ab428e71281733819375294f53f6124063dc1a7b063e4206adc64bf0a1ac2d41b6f0698c00a398d5281233c49c5ccbbccb01834067e807c1aab0a394e0a7dc499c8dc905066acc066b1aec19355273a7 (cond (Nat.blt j 37) 0x106cc44b4dc41a6f062a400b40679d0066072b8206a801b264cb068cc1aba002ccf072b419e60a24ba0650a9ac681c067fc1d65062814b45bc7985b496a24bb47b06bfc1af9142a340a1c5afc1cab171754a93b043729d60106bacdd01b27b5ca92a054b8ea04901b7006ac800af16b781f87885a4197c06bcc18a34a507237c6310db754804036dd5010db541804e9018fb3a33a2002ac19f70a6fc2875664068a8197866706bac1af95ab0fe002a86072902a621774c19f6074f01877070e828fc079066e42838066f429be705c5db85ec1f028e4165dc964090485259318ec1066cd9841a27fec63290699770ac106bd819753670029570a8f428bf16007adc29b9067c419b8301a7106bdc440032590c163d081f2e07ca01a23065cc1aaa06bd0d8cd9400a20a3541eb5066d8a069bc1af5c965439042a6216000c96550402a5c90106f1370097213045b81c6f387061c4182e1b500e9621046c428a600e6524050e419fafc52109059b403b195c106bdc3cc1aa3068d4186f001e86b44d0900a9624041a04c0186b060a019660a8c459801d9048107aa819e4074a819ab0a6b0a0a2c85bcdb32a794ac12f1367ec96429053c11b13bc186a062b4396df725a81060a58b98c429230a1f4025480c1664a9c952a043a40072101846942a6d0a9a01ebc07ae81caa071a002194841068f41ea3 0x157b064f54a81961067cc1962003c8806fa94dc1bec1b006fa1307aa01ca20a590282e074f02842903841e2656f072814906b8e5260619c1961547610a042965067c7fa58424153a962a0549ad7258a810ba5318046b8f9614e586c106ea800eb1428f3301ea1071ec293d06a8429e307a07d0ba069d989c1c794fd0a2cc1be51a757d1f61f51a90a5ac7cd4c0192b1d3f0193a0778c0372a54113d067a8283e077f94841cf21a71bd52772a960a041ba7b5ca72a04f8000e70a3bc8079f41c770a4e41a7d077fc1d81e42d878c1b39069c988d3e41be10dca548047c47c06907b94accdc2e950601064d019e54fc073b46886d148837261601077802838a5c972a04cec00e20c2832076901a78077f829ba0b11f40a3c82a7a0a3f14986b01bbc4e90a2e81b26066d13b819e4135064b81cec4f31b106cd01db0ec965090400e00af1f317a0a9e028fa0a7d01a2c6e9067ccd0a3a028b8066b4b0a7981aae06b101b2412f06c066c819e0964e52b0419e163c6afa6c952a044d000bd201aa91f01772828b5066a86901cfb0a39590a9d46a81981a29075bc18aa071b4292f6740ac062c52cc4bc1a7dfeca95904ea54e5ab5486a42c106befe54842410b8652807b2be56c1075f2df294a810769598400b60c2ab31a00a2b828be068882942a6e0a3c07a41b280ea964c52b05a981a32681b2d))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x14019fa06cc81ba00b217f06aa41b7aa64c52b04012a441a3d07090287a1fa077c001d5004100d381b6406da01b740acd02b3e23452f2a60065425040194c9410ba652804021509410ab8828f80abcc293e0a5d819fd00963210440a6947060981a2513706a06bbc6e81ba34e607485e996dcaad0ee14a81069f029321e5066803729920106dfc32bc067070d4286f0a4ac39801c1cb60739018ed064cc6dc182302d3294a812ba0a4a18cc1c2e1725e5002065e01d31069dc00c3f01c700020aa8c00fa0aac88b429341b40e96c286a078d81ab0076f05063b93c01aaa0d4f81807901bf4521526fec9659041b3906dac1841ae5076f41de71e86a30748c18c18018800f8648ac3063b01aa80e70aac02932086524003dc1cc28ff073c420a2d5807ab41ca70a5a41cf906ab42982a43981b374b7069d8196006da52fc6cc1ae30694ff06fc41bbb1b506c3ef06598a478003d81c9707ab01ca60a5a01cf806ab028660a7b82942a039550a3f81cf0081b364b606ce81a75064fc1b680a9dc18a55a80a4c86c81ae27223ec06cf01cee1b406506606cc0fb4fb81bba06ed93f819b806be059005028fd581eab0a7b429029c3906f089cf06b84333f6e4578067d42ab50a2fc5a019ad1b33f5526066ac1ca76b10a5b612994e81064bc00f324d501ea90a7ac2882943881bed06fac6c54e02166 (cond (Nat.blt j 40) 0x5ce892029ed06edc1bab2640a4841be1074847c82861064e07fc02a4c8c106c906f90d0884283c66563c3a0063fa19328ec10a0dc18f532c0b75418041960b7da95a07b218ca41064e9bd8016506c069e01c3f07ddcabc6001ac19e70e3654932b0429e506ed41cf906cbd0dc0381a450671623630a0b829e80a1e0287a06abc1a3a06ed01ba206cb8fb831f9061c4d8418b00075423057f94d01ff71f97b8068b94dceec0067074f018270075421042ab822700b06506313e0adec2a240a7e029f4132005210204287307fd41d3907fdc29ed62907dbc1b29069c0706df450a1d4186c1ea4231b142706ecc3721920162e372ec8651904282906ae819be631066f4186d75b862a04b0018061390c1b790a7bc1ff306c942b730a7c428250764108041d3407fc029f25f806ac83076c8292c1e53fe0a0a06b10881bae63336e63201e1377040a7b41d3307da41a6a0a7bc28230a7c429fd068ac1a2f0a4ad7dd0d4842810020a4f406c4d02b601829fa0a7d029ea075981fec074c01fee060dc78c1f6606c8078428743fa0a3c01a673fe1a806e901bfe06ea9898da828220a28019b40acb47cc1ab773b852a05cee18a81ec8521907b218864146e62b2f10a0802924016504bc2b3b0ad9401484141005420704453418762d6e3067fc2aeb0729c1a2f0a59c1e710095325041cf00a6b81a24 0x54481d23078acac48c3a950ca4122086ca54a0437218e01006a41d4ea92281bfd06c8c286f0769c293f1002a480c123a0a4a07f219328ac16a2002ac1a46981c8f0a8a818283a70a1c81a2c1c1a7323e2b10a2e01881bfa06c801da423d67e6a36a40a4f090a0e02a7e00ba9460429b10a0cc286b0ca9638059f5a8188d9d42e18c6012b1227ea43109047da1b290e8167c002941b018ce84286c2401d90d01068959e1b00964230440a1bb25950a41069c41bef06ef41be106da41af7675465075ec1faf23446d3f766e67a6795730763108059e9fcc1dfa4f400280289e06737c0a19c46740a7fd7069d17dc296f0c1b673fa073c41a6e543921b041a6c23106ee81d7406be400650a00ace48dc296d0a08c1c6b072e41af806ad41b7f06bc8007d064379069c57d1734508007c07e081b6306fa41f7b06b9029f9001f4189907b0a5d8fd41cec0095435041e29469074ac29f7069b41bb506bd01d6f074a48b119429790629198198401740605c1e490a4f829744d02a0375069b57c028600a9b09b41be806fa81a6106bcc1d6e22b854921b0440a7d4af028ab0a29c29770d8f47d832a54e0101d07fe47950ed63a71004c1ddc0086523041fe5075a48981da907fdc8a41d251e05312231e34394ad3a52e8ec8652905054c82814960779c007116c0733cb20283c0096541047c419ee)) (cond (Nat.blt j 42) 0x42a6c061981b372a2069a01c3c069a41bb61ad003c190ee1e90ac1e807d941c350a2841feb07dcc2a236e9964ec2b0429fa0a9a8bccacc28ae5bb06b80a801b6206ad41c3823b0a5a825be06de01ba843d1f806bbc1be206bd806079c3b0b88183e0d2899bc1b7d070e45c804479818ab06e808e97f490800c2001de20a7f81d3207cc96cc1af30af9000ea4c3a141e3402981dbf0a7d42b7d0a7ed6d81996c81d332ee2ae2a56b5060e81e7b070e41c2707f841929232069bc2a65517420a041aba47d0b851080616990e8106dda16a4868147d47f0028481838c394e1be6b907fc09d429605c1af1078d819b0070b9af5ad81af26bb079b030a2a8506ce0196a67b063b4025904c1060d11e56c0196c064ac19b20a09c1d7327206ea52c41d2d070cdabc0106f1adc29f607f981f3a074a82a6006ea09bd2909942972070c81da20a4f1ab82a2e863ca2b041da365ae418f70130a289406e98293a4aa0a5c00281f06e4294b0a18c1d2b07f9c2861076cc1def06e948f49b02a3f2704a122d4a3262070bcfbc1d7f0768c1b029bd40c5508281078d9d0030a4065c000c28d7ec00c1f3b00307cf001429f10040a7c800c29f30020a7d000b41af07c07207b0b63b00a1ec1aa862b0a08580a8cdaa11402aa70a5941c2300ba956041b283ff076b0287407ff099460a1f829360a6890c5482c1 (cond (Nat.blt j 43) 0x5cb01b68733731659431a0402a508412b64fa7302a60a7a02c5ac5cb428e00b20b0003201df900506ff001482b800433c00407d07edc00c1f01fb800307b4dc80008cd400c40020aaa8012e0772c89c293d0a0ac1dbd0a0a42aad06fcc28332f207accab93ec9ec1c7d6f9004acb07070898f2be0aaa0314bf1c981c667252aa075d02a60081ef20a3b93a81bf206bcc1c6a4a0061f57f0012a225382aa70842fb72507194af4706dfc29e3061f01b7206bc97ec1c7747f06fc40484a4890b34af0286c07e801c70070c82dd882010a8f41afb06bc028e906df41af10a0cc6071c4187a4e05f94e2001a81b181d6288881bbc276061e4407de81b3672106cdc2dd44201079ddbcc1c774e4082a3b07dfc1d6f06fb53a403340a3a1ed01bec0151240aa842bb9081af7062d01c63065b17c80147f81b848c2a360a10aee01b7806a901aec070901c72071b828e226d0a2c9ec92ec1d6e06fa92f4adc1c7006bb46a52fc0147f01b240041fc06cbc00c7edec80082b2e0020a0ac00ff0682ce065303f47e01df40ba92080432a482014c1e6607d901bac0a8b8bac1d661a1642920b0401d040812bf07199366d5019a0581c3467c6f426700324025880c10021f1077e4008afc0082bf50020f50799800c2c0024841410030800ef683c47a852e027c6ea0779875325e8070a829fc076801b646a7 0x10020c4f82f000ce2548000c2a6f003236072a80081fad001f81a1919d14a1081c1a9a07c))))))

theorem ok : empty (outer blk 44 700 45 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 44 700 45 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2237 : CC8.value h 2237 = h 8 11 13 := CC8.value_turn h 8 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2236, v3021]
      cases h 8 11 12 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2236]
      cases h 8 11 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2237]
      cases h 8 11 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749, v837]
      cases h 10 11 13 <;> cases h 3 4 5 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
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
