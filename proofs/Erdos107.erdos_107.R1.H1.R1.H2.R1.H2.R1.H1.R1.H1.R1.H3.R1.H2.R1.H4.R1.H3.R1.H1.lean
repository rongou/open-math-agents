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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,true)],[(2236,false),(3021,false)],[(2236,false)],[(2237,false)],[(2749,false),(837,false)],[(2749,false)],[(292,true)],[(1930,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013f083210804013d073210804013b063210804013905321080401370432108040000005f0403fb704100500edca10402003f6e94100612d00edba5040104ac03b6e8c100000037c100dcba20404c03f6e54101112400edb950404803b2e54101000cba91040303f803b6e14100a0fc00edb8304007c00ecb8504007a00cba8404007800cba8104006700000bf04036e6101001901cc032e610100800da98404018032a610100400ca980040000003f0402ea610100f00ba9740400a300ca8740400a100ca87204007f00ca87004007d00ba8740400a400e98750400a200c98730400a007700a98710402802ea598100800ba9630403803a6194100c00c98650402800001bc100b98650401c02a6184100700e97650401802e1d84100406d0098765040000000f041a80261d8c10000002bc100cb8530407002a1d58101a00a87540406002a1d48101f009875504006400b765404006200b76500404002a1d18100e00a8742040540261d1c101300987450406001d9518101600765440405001d950810000003fc100a8732040200261cd4100d00765360402c01d94d0100000007c100987250401801d949810040076524040000002f0401d94481006006421204010015084810000003bc1005421004028018c8481008005321204018014c84010040032102040000008f0400001fc1 0x499c29d95201008d432a1ce01008cc2ea1ce01006ac2a614e01008bc2a1d4e01007882e594e01008ec2dd94e01008a42a1d0e01006f02e590e01008d41d950e010088c32a1ca01008842ea1ca01005e42a614a01007f42a1d4a01006c02e594a01008a42dd94a010089c29d94a01008941d94ca01007cc32a1c601007c42ea1c601006902e594601007f42dd94601007ac2a1d0601005f82e590601007dc1d950601007942a1cc601005e02e58c601007c41d94c601006fc2a1c8601005c82e588601007ac1d948601007c036d08601007b82e908601007b02a508601007a82e108601007a02a1086010079835d08601007902dd086010078829d086010078021d08601006f82d908601006f021908601006e81d908601006e02d508601006d829508601006d021508601006c81d508601006c019508601006e42a4c8601006dc2e0c8601006d42a0c8601006cc2dcc8601006c429cc8601006bc218c8601006b41d8c8601006ac2d4c8601006a4294c86010069c214c8601006941d4c86010068c194c8601006842d0c8601005fc290c8601005f4210c8601005ec1d0c8601005e4190c8601005dc150c8601004cc2ea1c201003982e594201004fc1d948201004f41d944201005882d0842010058029084201004f821084201004f01d084201004e819084201004e015084201005842cc84201) (cond (Nat.blt j 3) 0x1376987642904027aedc542904027eeda542904037098754290403229865429040272edc9329040276eda932904026eedc83290402ac37eedb8329040270eda8329040362e987329040360c987329040273ed963290402f0e9863290402eec9863290402ef338987632904033698753290402e89865329040238edc432904023ceda432904032e98743290402e0986432904023b362edba919040263ed85419040326987541904032498753190402b69865319040226edc9219040263336edb9219040228eda821904022fed962190402ace9862190402ad2f698762190402f498752190402a698652190401f6edca9090401ff326edba9090401f2edc96090402a12eae9876090401eeedc950904027ae98650904022a2fcedb84090402e298753090402e098743090401e4edc9209040270e98620904026e98652090401e4eda42090402b6987420904026898642090401e7ed932090402b098732090402ae98731090402ac987210904023e98621090402290fda9780402270fba97804027b0fea8780402790fda8780402770fca8780402750eca8780402730dca8780402710fba87804026f0ca875804026d0ba875804027b0dc76580402790db76580402770ba76580402650ca87480402630ba87480401bb0a9854804023f0a875480401f20b9654804026b0d765480402690b76548040 0x403aaedca8490403b34baedba8490403a6edcb7490403a4edca7490403ad4b4edba7490403a0edc86490403be4b0edb86490403a2eda864904042b474e987649040429472c9876490403a14a8edba5490403b44a6edb8549040378eda75490403a5ed87549040468f987549040466e987549040464c9875490403f6c986549040371478edba93904036f476edba839040362edca73904036b472edba73904033eedc963904037c46eedb86390403eb434e9876390403e9432c987639040361468edba539040374466edb853904042ce98753904033b462edba439040334eda8439040426f987439040424e987439040422c9874390403b4f9864390403b2c9864390403b33fc98764390403fa98754390403ac98654390402fcedca92904032542cedba9290402f8edc96290402f6edc8629040334426edb86290402f8eda8629040422edb762904037f3e8e9876290402ecedc95290402f0eda95290402e8edc85290403263f8edb85290402eaeda85290403bce9875290402e6eda652904036ce98652904036ac9865290402baedca4290402e33eaedba4290402b6edc94290402f33e6edb94290402b8eda94290402b0edc84290402ee3e0edb84290402b2eda84290403bcedb74290403a2e9874290403a0c9874290402a4edc64290402a8eda642904032ee98642904032cc98642904032d)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1015a56ca1da50ec1016c21d650ec10158a19650ec1016b21e550e81013c178b6e3a4ac1012e57836eb98ac10169a61f98ac10169261f94ac10168a61f14ac1016821d258ac1015fa1ce58ac1015f21d254ac1014ba19254ac1015e21ce54ac1014aa18e54ac1015ed0dd94a81015ca1ce506c10149218e506c1015ba1d6486c101482196486c1015aa1d2486c1013f2192486c10159a1ce486c1013e218e486c10158a1e548681015b95821e508681015dd4fa1e4c8681015a9d6108681015a19610868101599ce108681015918e108681015894e108681015add60c8681015a5960c86810159dd20c868101595520c8681014c551d94681014d94dd08681014fd51cc8681014c94d908681014ed518c8681014821e548281013fa1e4842810148d0dd942810148485d9428100ffbb72ea64100ff3b72ea24100febb72a5a41012b0fe3b72e1a4100fdbb72a1a4100ffd49bb6ea1a4100fcbb72dda4100fc3b729da4100fe5483b6e9da41011f0fb3b725da41011ecfabb721da41011e50a13ebb6e1da41011dd383fa61da41011d52f8fcfb661da41011cd2f3b261da4100f83b72a564100fa53c3b6ea5641011c0ef3b72e164100eebb72a164100f8d3abb6ea164100f853a3b6e9d64100ed3b725964100ecbb721964100fc138bb6e1964100ee5383b6ea524101180eb3b72e1241 0x772ba9ac1017ab72ba5ac1017cdbeb6eba5ac10179b723a5ac101891bdb6e3a5ac1017a36a3a5ac101bcb6dfa5ac10179369fa5ac101bbb6fb29a8101bb36faa1a81017e2e3725a81017dae36a5a81019a2e32a5a81017c9b936e3b16c101aaa61fb16c1017b9b836e3a96c1016b372ba56c1017a9af36e3a56c1018f32e3a56c1016b36a3a56c101adb6dfa56c1016a369fa56c1016adacb6eb996c1015fb723996c1016f1abb6e3996c1016836a3996c1019ca61f996c101aa36fb2968101a9b6faa168101a936fa9968101a8b6fa5968101696e3a59681016b2e37256810069d5d6eb661681006969f661681015c6eb65d68101692e3659681018f261f196c1017d2e32a5681017cae3259681014f3723a52c1015e99b36e3a52c1014fb6a3a52c1019a36dfa52c1014eb69fa52c1019936dba52c1014ed98b6eb992c1018a261f992c1015b18fb6e3952c10189261f952c1018eb6faa1281018e36fa99281018db6fa59281014b6eb65d28101582e3719281014a6eb659281017da61f192c1017d261f152c1016b2e32a5281016aae3259281016a2e32952810169ae325528101692e3215281017a21d6592c1015f579a1da552c1014a97f36e3a4ec1015f2e32a4e81015eae3190e81015e2e3150e81016f21d658ec1016ea1d258ec1015bd6e21da54ec1016da1d254ec1015a219254ec1) (cond (Nat.blt j 7) 0x100ba9988df99999a9aa8dd0e918d16d14f11b0da8bd8ae925693218e8162b00dc98104b890f8bea93260e81402a194a01e983209051858a505cc82810a54108042e90420127aa4c831a04021d5001536e983109054ccdc44ac1d4c42013ba614c6410a8521806df214e813b701bc8cf81d2ebf722815ff2b3435a4c873a0404fb4ef2a70713350616f13615f52b96210774392af429259dd8dd8cd52a18e81a74c93b043ee95201243e2eb25d6812e12a9e975439055c14a3994842413b30a752180404f327f0692f95e13f30a864380539982b006e6f26f02bae96432904c0fba748043ee9d601a7c964a0402a1d401a7c985a05d6a192813732b70f35e1854962b042a595201e654329042a150e01013992e8c2a406227a70de1af0b909e16b10e9d8a813bd0fba438054b2eb25d281e97432904066bdbfecaa0406a0dcbfe9b040667dbafe9b04066576cdbaec9b04067876aedbf98b040676dbfe98a0402716e8cbfd98a040672dbfc98a04067bdcfa98a0406e262edcbe98b04062cdcae98b04063573cdbae98b04066873adbec98a040671666738dbea98a04062fbadc98a04066d6b6cbda98a04062b732dbae97b040730dbeca7a04072edbec87a0406eb72cdbea87a0406e9cbea87a0406a6d97fe6b0405fada8ed6b0406a36ec987ed6b040630722db8ec6b0405f4da8ec6b0405ec (cond (Nat.blt j 8) 0x54b1c060c96e20c6582c107e831950b055b15e95c03c5e14206539ad01ad501ec57ad4a595e717f2290ede943109041d90c601016f9fd7a550ca419854329046c81b407ab5e16372f14a149a94bcd39579548d35bb5f55af078452ac021908412f82f40ba8628042e9cc6010ba751804036a194107aa75c94b052bc2c1a9cbdc2ea14e0100da855046d46a52dc60630e83d78d18cdeea3259281643952b057a7c643a06ebf71a814a7029f150e81612beebf7168101ded6c589cb851c69db252c16745b44f20ba743805fb15f402ea11017d8fa10e58ac1843952b041895910a90d93f02d69f255281843c92b0699324ac1a74c92b05ba9000854300480754208069d7212c10fda758044f019fa590c641438621a042e990e01425068000150c841a54c92b0694f24ac10ba54380402a14cc100ba8540405737aa985431907a550c6410ba85480459805794b77b25a97bd4b5a43c92b040290c94100da8450402a108810ba8438040210c841c984329051e870ba8318053fd2f60c6482c1843921b041d0c4201014ddaed9ed9e59dd9cc1895a520b55bf56d56327b3b72231ff3bf0fdc988040254c9c1009632704df82e9d5201469a7c965a069d724ec1a64c93b041819983f6992010ba7418043f69d2010f7133e96210907a594ca41e95210905d21886815e73bf3f100ba864042e994e01 0x41add993c10d02d4c420173a862a041c4ed83f69ce010740ba7538049e91c05f1ce01a407e85c3fb2d2015d8e951c18320fca738043f29d2010fdca78043f721e01062ac187f1b04325740628d2c9bf1cf1dd14b2df210e816806341600c6c06b89343f729a010fb06c004f98c91f9cf95d8366606d4ae3e200ca86505dbc6281a8013c13a3ec0dda04a6d321ce81115b51cdcdc04e6103f290e010fdca48045b8f8801ab1371353e74296f13bd3f900eca9704fb83ccf93b290ca410c3f7296014f442a6e86f46149803e329501ecc3fb2de0100ecba2043fb292010feca58043fb29a010feca78044b03a197ef3fe3ee3b217c12a69b98ef0ee836ee3801d0c84112a53d010a9bc94904cd3d0186b4fc276e98420907a610ca410a74208043210c601a7c843a0697210e81a7c864a07990c42416fe3ea294d0936e34021d4c0163d13563b42fe98542905bc005a97ef661a5c874a06eb21d2812fd00a54360524b8431760b042a1952010a53108044007543004287a5d4c6410fb0128950dd8ac11286211f7017997f029050b1bafdc9a050d4fd49c5fa5bcdaed4b42ea18e016c5f93abb190ca41075003f690e016693236277bd5e14b34d6d562890a700a8436053f88c3a50c824131c60c82810ba4318042e9c4201bafdc4a069f10c68152a01984bed2aded57fd6b4ea7c943a057a9b5ee)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x106172b5fb62bb5ca83a05fb0062f4e75712a17af3d7e432a0c60106d7e23be56a2002e1d0410b74308042dd0c60177d5b30ca84380459c6ac1830438210a06cf2a0a8163a02df2a1281b7c964a056b7a59082413fa318420a042dcc4201012e5e8419dd796c49cc98418f0171060a5ec4ff4021d084177236c36e12277843a1e475a964a04cf5ea402dd510153a47e1e9b7ca85a042a5886011e83602b64c037215411e8c54d62b04da807e57e37bf36db74c93b053fad32a0e810ca841805780fd82dd04201418320a059c04a86d93b04995eafa58c82410032a19601b7ca86a04fb5c9c043e67a510e05dd3a08c1ea178077fe7ba7b44f8b4c983a041b6d3218e817266ae4d6e14a91b92f11a10b1dc1e802a1886015c5d9df7b58842411761771783f217b6b06ae4ec2a67ac1aa285fc68321758ac101289da95f0187c66e00dca97059ccd3018376f96b76a767d0ca864804ed96c818e1062d53a12b8036a18c15a97790787a776f00dc86706df2a4e81b7ca83a044c7a614ca415713fba8d853a055a2df190e8100dc85705cc06895e0bf2df150e8143d0a21a9014899a00372a1c14253f943546572f53f21cddaded721d28106a37473e5a653007b07f07d0b5431804021d4d41437621a06eb21d6815ec0f954a862a04046e736568177062bd580ae819dcb01a4eb5c843a06df219281 0x10053100045d447b400b763405458c828167002ddb252c12ec17223c02dd7252c107a06083aa150a4162f3b907b0002dd0d0100754310401d50cc1cb54329041978065b402e15181060a5fc4c9cbe7aa18ca4123b16a31cd8ec034ee5b65fe06a0b0176009ec18a20f24bf1e40648559d49c18277ef63f0d2b52adcfdcbdc9418f1639065a15dc193c56f5350e6060841839060bdfdcb1200ad00dc865043988897f17c01c82b9ef98988c02c0ea84c53b1cd002795257ed5ff565060958f4ab418a00f04bd1e20649832a18e013802a18d0100a86320402a1908100a96360402a59181cafdc8a052f9ee1fd9fc9ed17a18987065a98c07c0186e7f8b7c863a042f56853941e47b81e84060cc182fb54c93b055b1df07bc2d5042014691f27277255632fd0608c8842847d87dc1e400f00f30097422041938012a13e1f817c802a191017b177d0bdb5c873a0418220c19375e80ee7b4317420a042a82ad2f51843f03d5cc4481cbd48c8a5f943d805a07360a13f47be5b00fb0ff0fd0a20a30a40a567017d0a60018740e30fecb58042b43fb2ce010e26e36bd0ab00fdca0041f01c12811f86062f8032e9c415294e747b4e14b147523f7eb7af7237a957b6215e10a76208042d01eda99fe9ee10ea18a8107f0f80bb0ca54380406b706b6bd06423b2397657357236f36e94215f55f3643062063) (cond (Nat.blt j 12) 0x17e20b75418058ad48450a812a6333630b86218049d400609d3859c5eaded5f95bcc1c418a70fdb73805dc12a12898e98b9f41fb1ef8b0e6061919d88062d166ec4fc0ba865805aa500b76438043450d9ab8ad0187433eb5c864a0407b06ee0e47a6066f48d65950ca41548daa3a59681724480007543605b89aa018a6061b84e2d72a128106801f8818200e300b764404198021d904167e57a4f029af818a2134b5c863a059a52f52dc2dd8c6010676ba06b01ed4187747377b06c0f562733706197aa190a41099b02f84c439418e22a60bf6206a026315f18384701ecc18754717797a3060e5ce470b75438050999f8a9018e40b8643805d6190e8123f5fe0b7531805a315420a042ec077d6bb0b10b0060cdeb4186f46b773066a80150c8c122122315e88a9d50d886c136f23a062fd4b3c852a07aa14864101ea0186a46c23800e965504c1c85377ff238062ec928b01e98186846a7766b40669402dd4d4178d8edf2596810e45f6326061d0183c234e96542905ec46b6df255281060a029429870b8653807aa194a415307f8231062d01d884201b3c862a07aa18864101df0183e43a76c5ea52e748652a07a5948641e965209050d484281431520b04898291ce18868101107eea84329043f1898de9fd11d02065ccc0b40e63c0b7c943a045b836dd46010a20b751080402dd4d013e36e9 0x158ea4006695e358e8dd018fc732143f2dce014c02e1cc015a07340fcba780418fd63b00dc055be5a857e060c83f2e92010fcba58059a18890b8fe0192c063a8cc47fc2e150e0100197f2040c03f728811b91bc00244640197d1300f412c1bb01014197c69b0f3001979066896c0ad52066a818201418b60600fcb74805ba7b21d0a413763621b5303f72d20130d71636300197e5ac2b1061b94a9bf1ff020649999058cd8040019e100ba74205fe81a3306698b183f72de015bf57336933d56d062a419eb5f143d1ea062e4a99badafc1e5f8ff990ca412fada9fe6b042ea5920100196e0668419775a52aa1d784dbc032dd1410fdcb38043f72d6014422cc3380e400197d066dc3fc3e869c6a80065a419b67ec7e27e6065c9680a9403b2e9c10fdc858046940321d441066c419af56f00ca765040329d14100ca7570431f31ae0019623351b20f117c0f01b10ef00fdca40403f72981064e86a95dc9f02e4cbccb41839066a53d53cc5f9b9da8c67af33f00fea9507faa4ca4115216112c0fe0a463b063bffa50ca41843a92b04fe45ec0060d13c1b89ee1f88e064c018f0063b018e663476e4741292795f60fdb74804ab76c93b044c0dc818b80b127f13363c5a02a2748653a044a44b0010c4001e963109040194c4c10edd724ec1068062ec9ec011c415320a05bbc07ae62a0679c19b5)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x154ba63a0436d50601001af6066a3fa58ca41064bd8ecfdc19215bb2ffa590a415f637ffe9420904c5908281018dcfcc18a106ae018ab06b9019b533e2fb2e60fd3320feea8532907fa5882410b85318054c5882c1001aa506b9418e200e9645050cc496a1ba52c13b600986470403a611413ea066b92e8193226a13a4ac10fec658076ffb1a812d972a12810db643804193dca8e92b0592ea0a81012c818707b0065d0187a7b851342c0db7438044ca8e94b042d87a1d6e10e8114040f76ba84a05d6ea1281064d0372dd601c64e92b072dfa52c1b5c643a045dc03bbea8654906196a52c1060d7faa50a41014fe54329041870a96fe5b0403ac37c5f40050679419bc00fdcb40403f72d81196fced4ea419f1061941a3763d5f1cbafe9b05ab12a01924065b9cd83901b4d981b81bc007b0805c03f72c0137f3a508186106672b063dc05ba3a463806481cc83819e01938770068c98a97e96f96d8b0cba7480432e9d601069cdd2a18e81069a0d941a764a50659c1a6a437064948b8cfc8d82a10c20100a8432042a10c601366fe5430904de654319052b0183ed96fe5b04066e6ba7b8067f98997c96e818ee0628829d886016ff061bc80668c196321a760a05529d8e810cba2180432e952014f566d423fe6210904192c32e3ac32f43c6e0e97532904186300cfccf032e90e0146f47d 0x10744780dcb548051ac19d7061fc18b106cb9294fac1a18065a53841d8d0db7548046fdd6e18e81075068c41cad4f24ac1068e836d4c60136a3b6a8c965a0418fe4b60c5e46d218aa42c13e00a7011e1b70186e062a81afe474064881b3906917a4704ba5d886a42c143b862a06d3298a810dcb43804047f06f06c07017206e011c818744b406d8419e606be11b818fc06ccc18c5d1559df990b864180418a328192b065dd8cd50ee4ac106354ba83a041a71501999b403a4c9410754108056a5058c8281067ba0caa42c1011a8d390d920dc96580418694ab06ce019bd06bbd19418f306ca9a16b775405f4183f061ec3fa596014fe0679118001d50d010694d4964310906d5324ac154ba82a0523e90dcb5380618aa46c1459821a90b056dd4ee08681010fd2859fd0ec18e906c81016106ce419eb00ea963042ea59601769863a92b042e18c60106ca819af864a92b045b909803b258c147d06acc9fa9fa596814ee4f0064f97e0025909c1066cd1d44f836a1520150607543080436d50e0154b862a045ecc436210a049019c50b418bb06bc802619441132063a818fa0679018e442836900854330552e18e812fd6120fdb548041a2f74b863a0661504241fe9210904372dd201227a86e92b045a4df836dd4e01f962109076ffa9e81ea8f96b040643921b058ea48681854921b041d50c601) (cond (Nat.blt j 16) 0x464e5065cc197d065b4196b116e47d402dd91811f5061cbfaa192416e31c7f44d58dc81b824d013981968065a93c88dc1b6c4e2065e818b852c0669019b2a8e964a052f41baa0dcb65804196e5262aa2ab00b743204aac1a270700f7fea84290403fb294112f107d43c87c81a316bd1f7631ea94329046c6db2a52811404be06d912e819680bd1c37210e0114186d06acc2d3aa484241dcafe9b06132a4a81007b141bf001b3edcfe98a053dc2b81aa30a6b4c862a047f8000a8645041edac10e42f42f210aa42c157f067dc04b206ce12b81966062901d41d818e4064f01b730a31b44f41b100a8625041c5947d0797bd06a567569065ac197b4a906e801a2d1ba06894f8c1e00190c8411e40750762481ea431620b044fc1f10d2152a4ac1b5c964a04206b0a406e62300193606db4196006de4fc8fb4e9614e486c10ca853804006894eec193d061ec193306da82acfc0de02dcf902d83012a13a81ac1b1ed01b2e4a4064c81b690791aa06ddc19fc06f1bc53e560065c939830a70a63ef3e30b6853a92b042d004a606906a7b2061f01b2c4a2064c01b670771a87d4f01960066b19981c01b354ac3f2064e93a1d5436d50201141aa706a941a77546210a041876753a92b04188195d2e18a814ae0be012841b2747d064ac1b620721a30640657ad064ed4dd00a567f06600db5440419be (cond (Nat.blt j 17) 0x140192706fe81be453b067955f419b900dca76041945b419e028d0ba8218071d3a4ac10649bb2084241dbfec7a048cdd9320ac1101a7f623001bb452a06788bd01a72069e15d09064801bf306ef76ffa5e81077583f6d96010dc743805d32a4a81070066b9beca8429042ea19201469063f10bc8aedb721281062c41a77001bb552c00ba756041bab521066bc19b9067a41b2706b9c1ae3060ac18234710a82fa22352356b0678dc8c18ed27d06aac1975142e94c6011ff00a753704c85ae57129cf24ac152a001ba74fd066ac1ae30609c29159c19ed067fc19b506afdffd3fc3a54b41bb052746d06c8c1be2354a420774cfe08a0052006e993f01ae2066a818260a3566066f818282224419a453c52c00ea8650419fd06895b8419b306af59951a81bae52546b06c855841901ffe5950e412c3ecc785b060f50f7a75e92b047f373fa9e81ea6210904575ca62a040dcfe97a05e0dc754805d72a4a8101188796521090480b75218069d724ac1014dc19af066f53f4d06ee01b774ed065ec19a506e813dc18e3272a3a5ac14f8181a3a2b8061c0fe53b82e0333522643d1f6653921b048883061fc1ae5001b744ea065e14c018b863e06bb85ec9210906a1b252c10eb2200019b706dc539c197506de93c4197b2e01f77a7061d4fb13a5b9fb250ca4122063a013a54bc19b54f506dbd3841bae 0x11201b91772f1146060e418356b56ed76157156357b56b0b4fc9210904747d4a5701af006b912f529128d2b0a065c019cef4b015ec3801c21577068bc1d8196d5731bd06a85cec1a255b906fcc1bf95790af00c9425053068a03f46d85d0bb83f6dd60100db75204bcc18306b0b74c92b05ced59c1aeb56506afc5b83fb5d60100d7644045067dcfdb5fb29a81511f12d52911ec19687f5fb212813b4ec8f96b04006fdd5b418e900ba846041ab006b5681b25b2ca4e92b0461a300ca845075faa1a81067c44d16a4a86df299281643a92b04006fc159819f46ba06553a23b060895886b0cdf5faa128107a345e0188193d001be006f995981f018c1bee564067f16b95c15c81a26081ab225ba09ec9b83a005675ad069c41ec1bed563069b5c9c2b002a5094106153e1a8070ac1bf563607fb7ca94a0403a5094113b00fec950571b1602b42a5d0679fb210ca410734a3264a84c92b05c9c05605a656c0a56c1be6538070941f54f01a24070e019f432606a9031ae1530098431044d92805cc0067a19d9fd81fbb2be62c107c141aad0639c980193121613a014f01be2538067c0c881aa006a9819e66747f45a25680a106fad5897064b90f94d01c210791aa3c8b44cc5c29d3a4ac11f72be62c1b6ca84a05d72a128106aa03fb1d60106384623a34192bf96432905b3c4cc057b06eed4c419e9))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x11321ec06ca1ac00071a56fc1ae97a322947e77f06285784f065d41a6d07290473573106be41d8c42011382f94b9ec9420904400187e5be31dd01baa7c1c665bc069a81ca1ec9431906a17252c14b513406bd0014c4081066a52a01b716a91fb016f01ba6071896e01ae277c064b81c6b5e2069b17f82e50c6010b84318040210c4810fa064c5a95b9c02e191014fc008642304aa11dc1b2b072a01865006541504021950c15b30738418670ec0730b85218052d48890d43e81a38eca852907b2a0ca410ba851805460c8281016bc5070d56ac1a6306684e071f01a730729d7c45c81c53d4a872a10ca414b32ff0ef4f5062e81a32068a9d6ea5281171062dc8241b291af2b30ca9538052f8528197806b8805ab070c569c1a3f065f41b6f7ad281c6e071e17b53b07b07ad3c52c12bc1b271ad4f2477009521304025884c14bb065f41ae50f80a22af0b865480419742ed865a92b041abd0688c18b3fea952907faa482410ba9538054c6482c1001c2857e068d81c6f068b01f419740c47342f65e806ab1cd8a917982c938edf6a12814e7369001ec1c2657c068a81c6106e801b76065a8193017a2b35ac5e646f068f92eca98a9c0070b96941c2557b068cc1e819714a11425e50b506ba418ff4a857d0b3001c2d5a4068b84267ca7e96b041bf10708d5e41a31078065bd1fd5d46fc1a275bb 0x113c27506aac5b4062666850da81cac6223280780a506cb1f987a501c7a82ea4860113710cd81bc1aa1065f49b828498c2ea50e01431920b056a006220a1073941ca85fe06ca1f881aac66406dd9daea528126a162741a7d77176f5a606eb48a8e9879c029988e364072997f0c881c81d97e01fc1ce3666581aaa7b25c1a32067d8192c061e21aa486810b8610804795fe866ea161aa50e81863a91b0539c018c40810019261e106db81ce97f65e6068b01e41ca05f606c81ee98f07805f85995fc2e088c9a1a544bc1a7e001e01cbc63b06cf48dddae10e8116657d06e908846f46f805f7639141c01b41c7d5f306eedfe41d86e8cac181d6e192811f506ce80259514184a962a0458c1b00065069071e57bc1ab77ad07206be5ecd8d5e9c1bbd60b341ced1527af4ae239073901ae506d9d50e486c10818fe060e81b06e41b2e0696c606cd805f16331b42b00ba9548047bcc91dd8c841ac1a6c017bc185e8d4065071d57ac1a796311b210197f066841cbe06b841b6333de543109041a346e806ca81b3206577484a952a04c8418351ec2ac001ade7a006ed91101881c725e4072bd8c80372dd815e7069d5df4371d460106bc1ea81b6806d98c848c08069b8fb852a6001aff3419b573b4b406df5ad489c0007531304bf81ce11805e6065071b17881aec7a6ea9420905975ca94a0419f612a) (cond (Nat.blt j 21) 0x1228006b46c61b2a4a810dc86480406a60e306f23006f80de09073a98f01aba23f1ef2321f12316f66f46f82611751a416a06ba0ac9a8153298a810dc54380403721501dcfea5a046a6953a4ac101a802f41a4dc81ce463a06bc81d2b9843109047e15f9cfc1a54d81b7b1ac1e606b859e4063c0bb073fda881ce263806b981cfd06d89ff81af067e7f229306ff81bfc06fe8196206581e99e888c569969c2cc2d01b7833b2c197c306c81b7219d2ea4e8132bea93209041ab60faa190e4137e3be1e90b2060dc7b87b4013133a7f0065801a240c1b68334001cbd63306b841cf80b6073e99f41aeb7ed14e06fd41b3d7f97a15a10ae06dcd9e5df56882bccd86065dc71ad06db41935635201bf7064ec1bf962f071bc1a69104c0ce5fbc193f0688c1d90420106d98cc88dca1ec571431a85c93b041bb72f106ae5dc45ecb0018f4065801a66071b01cba63006af81cf50b3073dd9e81ae87ea0db741804a06fc41b397f577d57d0aa06dbd9d5de55f82accc802194841065c9d2e14e811a706d9c192f62f74ba83a048941bf2064d81bf0628865a93b06192a4ec11f30a71be060b078878fb24c82411e3428a86c93b041bae2e806ac1da05cbfa4c8241018a81cb062606cc1fa8197c66c07c60cb0db850700710843108045a81a6506685bd5cdc1c8021900c10722f9531640b0465f313e0e5 0x48dcabceac294036dd0811ea1e3f96542906dd724ac167a0fed74805d21486810d7521804582a1724ac1d7ec85a0569a14f24ac101ab5bbcf849c01c6b0f2590ca4127436b678004a81d6e6f12e7071a5bb449031db9c1b2f0f406fbc2d81c01d316a706cfc1d78074cdaa46fc5ad7b16bc23b122b01aa9bb048cd062a01bc21ef26f074c1a98e3cce96fde01bac4a02d0ef41b81d6c6ef074bda941b3d076f81cab071ec1a7b2e55f0228089e0f8c9d406a83f026706c901a7efea921905d2ea4a8101a949a0032a58016e60fd1c18a21230af07081ba01a41d2a6a006cb81d6567c1e96c9a6df29968127b278071844069ed757200da8560436950e0101b8840f90ff0ab0e900b854004cbce95cd47b88808a01bbd019f81d2467a6e000b86540402ea15810f50fb0a706fe08b02e190201060673074f9b842c41b2706c941d3c06e84183d0075412042e1506010ba5418048b01998d6615082413001084001006410104025885c16721b9ec961090469c02a4c9411e500c932504500a8635048d41941bfc22506bd1199daea4e8176ca93a04ca81aa01b422406406fc1ea8066d6af0ec07806fa52073cd9a41af7074bb26150a4166a1a057f854c92b046c06f9952a4ac16276621ee23f070a14e49b0d5ef1cda46eaa1b24ac106bb50fcc9432607bf2626fb23622554ba92a048981a7a229)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x106de50ee14a8176e2a11406f37350b8075e5bbc1bf9062cd6437339077901c675509c1b6f06d1a916d077d94070bc1cbb3e213c070ddcc59adbacad90eea4a813b127f5ec16dfe952090473cc070bc1b7521dac1b21b4ca52a05486a42c101bb9cc02cc1d746ea06fd018ae450c8cd01dbf07189042206da81a06905a01df13c1c2a137070c9cb1999b98ac41b6427927b182ea58a013ac1d79ffaa54241c95210904b246281c2906dbdc96d32a4a8127606be89d006e972b310b42b81b65063163077b0a070941d6f6e506fbc18a932f076e81c3d2c4c81c2d72766106bec19316b52732b11c1c27b4c962a049d1886542c172306dac7e2a1b256c100feca407fb254241001b3f7e17e30f7ea6f95b07e5484241002944fc1da372607599af01b74722073881cb242606ac8bf08fd901afca98fc1906cec00a307591ae81be4061f818a07200c5081b3a3ef0a62ef077981cb2070c818ba071f85ecef4196c0bd2b56bc073d85f07c8cb01d88901b6201af41d636b906f8c187f08422a0a213c07680187d3ac3ad3265c2c0a901c7d072c41c31062e4ebcad02f45e81aef7a90e501af3aa194e410ad06cdceac06ba6fc1390e5070d81fc1d7d72007581ad81be0061f01b6e6b21330b8652805c062dd11fe549f9bd4032a184123c06cf01c6c1e93019b6066c9ff801d50c812ac6b56a5622 0x47ccda81822071e80076edcc554371b41f327b5b606ee468c8b58b018fb064841cff17a16d01cd03e41dba730510d88b41b281c1c70069f9cc89a0021948c17716632781b206ef41df417d63b10ca87c425b322b0a437466e072bd8881ae5070940486c41df5076e1ca81bb65363ee3c9e0e64ca92a040076d9cb104321af06ee81df1364a85e92b04dc19a81cab5fe06b841c2101db18f81db472a398801ba45e90f306ee01def079841e3a640194844106ca419230ba8528041e26077ec03aa1541072dc1c7fea52109041af0062d1ca19fc1a88f9e9baa3e56c163164b852a04d81dc89a32a3a56c137506eade8593294a810dc64380773fa5a81dcfea6a04bea993a4ac1003981da76fd06ed41dee0709c18e1763064072dd194d9c1df2071d418d0d44466a86e95b041e23070f01859d40254c941061a41cbd6245f966023b01bf81841dfa072a9d811881c34072d038c5f41de176407691be81c24063801bb206fd1bd81b7a3ed3ee0781782e3078841c3a7c1b720db7218047072ec19fb0619cbc9bec02a54d41ec9531907fa54ca412f256df2a568106df41b297732edf294a8101bdc1d7d6f306e841db8739690ec2f01b73071171070cc1dfa6261484241072f8f941bfc062d8cf01de7071a9813f070e90a9cd19b9bb86b093f5101b28064f9b888521aa54a81229070cc50ad771) (cond (Nat.blt j 25) 0x4196f01de84fc1e2077607a273541d3a069f1de0ab91f01d3c06a881caa069f81ca0064f0afc4a47e5dc8cb418f0062d81cfc1c1cb006d981d2e75ba83a05d6ea4e8100a832506a0fa4ac106ea1f88cd8cb0647274584e64b821a040774063a81dfa77007447606206ad1ec8f074d81a7c0ba6548044e09b01d33069d5dc4a9e99724ac1069c81d302b71f1078d5ee1da81b701c36d9520174b653a05ee8da11915d1da88d0037299013a50dc654807197a4ac101da01bf606da01e66078b5d91365ba82a0596ea4a814c372d920106ded92e14e81328985310904f1a601d984acaac1dec76206646823f1e506fc01e2706fe81e3373e06ce9006f89ec90d4df8cf418bc1c1cba0076434058c418eb06bb41bb137f64ba92a0403a5494176106dd5efc9dcc8dcb64c92b041b4b27f071f8a65b821a041ba71a0074ac4952bc5e41c3347806bcc076007799cf01c6606480494a06ef10bccdc7f4182c0729018b60607ac2a51fb4621bf0788dce01e31067b8e805801af273e43200a8425041b71079a49cf253a4ac137c2fe2ac071e92e41cf20dcb738041b2973b821a041c720db6538045d2d9724ac163b821a04372d8e0101cdc1dbd7335c8c01b2b070f418f70fc27c1f243972f1b6077e9df45b41be307799cf41be7281c7306a84573526b1be101cab37776ca94a058dd2c50a0fc8232d (cond (Nat.blt j 26) 0x10b44b64cab41db606ea01da806cf8c076a81b66072994841be2075f19bc1db2064fbaa548641232079d9fe41c6706e94fbc1da5076bdeac8f51bc1dc9070dc1c35198bdcee14a81060c018780e22f801ec41e377ad0b14b340aa81db306e941da506cec90769c1b630728d3f81bbf075e41c3b079c9a81bb13b46852910b041c2cfea91090407ae078d1ea82b92c0d2a7076c01ba2076881b38181da406d801ca04fb06ef01d76070e01e6f67d6e9669076b01b747ac22d079c5fd01c6206e80fa81938076805cc9b0bb82f84a0182a12974b852a041ba3852a91b0407e9078c5e9c2aca90a076b41b7f6bb075fdacc2ea18601070d01b340764308052ac1d7f06cec1c7b4f606ed41eaa4ef0086211041d7a227079adfb81c3c06de8f91d2ea0a81662076941b6d7a5075dc1e74267eca821906a0b246c16e6625843910b07fb244241001e2877e0a24a427b16722107995fa01c2c0798c1ca8065901c7877a06fd8299d075901d62075801aaa06a9818ee06a881aa4070f81cf66ec7707a02b6864c92b046072f41eb20ac6f60e10085325041d5ff05c0de11d03ad692df214a810ed079d7ec86a05d93b23e56c101df05841e2277807c2755c1d3c069f9de8ac11f81d3e06a901cac074e81ca2064f8b844ac7ec1e3f7e206a0cdcddb08e91c0fa85b45881db42e2070803b6a0f24ac16b6 0x1566077b80194804143372b59da08e08d01eab001826071073e8021d484107c981ca9072dd1cdf27207cbcb4b5281d6f066a419a506d181e2756bfe9621907aa5886413690ca95480432a596016ef53f001addd5dcc03a595c10065213065b994a81011a9626907c98021509414ab00b85220402d5094157d07ca81e81f2c46607999fdc1b41deb067c401d508c107bc81ee71e8076901d6c076d8494e9450807f72402a548810ed00ea9550407fb25482417685310c1cfb543962b04399d940534cbe954a059b007ef681d33072841ebc071cc1c77078c419756f473023622300ea953041a34101c6a3d00dc85280507e300fe95504cd818e8061e90d8183e2d481e88059fac1a334baea9f65b04fc3d950c6410ba9638041ca21807e7481c7907ad01c6b072a41ceb078a41e7f06ae41a79061c4183f075e4021d5041075801eb5074e8d0e800954250419a3065b4192f064e41de10768de902f3a950ca416e9071f9c944074a07e05068a81c604b3fea965904fa832a592010018bb063cd0b0502a1394ac1fe521090772bf96c1dc8fe5b0613294a812ff01ee81836ea95209043a4187f2ff0037b800ea967040078f1ec81c6a235079e5ff05ec2d99c4abd2e15076e01db4076b01daa076a01ba806ea81b7c065801b6806d80fc9ed01ca83948fb2548641142241bb5061bc07b4101e3a7b0)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x55dc6fe5b0418bd065d659314ac1643c52b041d3d00206bf81eb707aec1aea06ae81a7e061a01838076c8182c7f306ab01ab006f90932a061b81f35074e92e8ec83141e6e067e1c8c407498007ad8ae01c81f750730715ef4fb201f34074e41cff07ae81a7d0619c183706aac1aaf329061b52e4ec43729d2010c1e6c067d9c84025948c10748c0071f9485d82c10758418f57f90759df901a7f072841a6d075fc2e9c86010678a9f254a810a8280061902bc1f6e0a0065f81db8067a81f75166066b01df0067b81da807abc1f3100874270419e7066b4021d5181078d01e207672a9654c43fa54a01072f403aa55c1137492b92b4e981e6f201eaf06c881a72060f0182c00a843005fd019bb064dc1aa30dca43805db02853ec1860dc9fe6b07727f96c1bac964a0693254a81075e806f477aa8c954a041bb2a84c52b041cb52803b25541dafec5a04b060ce13694a81063e03f610e012003b19541d8fec6a0436194a0100182f4fe072acbb4182d7fb066b41939063cc1e7eec5210907fb190a41c65210905b9ea1bb16c1061845cc0060a81f3b12c065c81db6069a8182676b23e74181f072981b41b00074079d81e6b073ac1cbb072c4182707bd84078b4b9c18c9d9007cf01f3507ccd1070941c233d6b41f2307be12e41d6d076d41d7d42f065bc1de70819b14c1e25001828073070138 0x13267fe7fb318520a04028806e9c1e7d1a30086536041e3e238063a81b66078b81e66181b22075a01d78064f81f71075f81d6e065d8197cec6532907f994ca41071d019764019f8062c14801e70076061c4196c0689bb2550a41003ec50a85208041afd075cc2e148201079d8014841410b05f807aa4196f068bc1cb3001da40a464606ca81afa06af818a8077c8183300e985504021509c17ff061a81eac079f01e7843a852a05d801c2706fdc2e90c20173b075d81aac0738800f207f501d7f075f41d3117c0a307ea060778cbd0014841811745f2064c08a81dae42dfe652090418bbec651090403fb19410659d3c418a10670b1064f400ed074b01d36075981ee207bf01fb507eb01c7e07df01e2e201fb707a901e7e079d17a01c74071801c6206891e91fa418a007fec96219042bccfc18714284ef5e35bf5ed3eb075cc1d3f7bb5eb87c954a05e986ec3fb21e0172073a0f6ec86329043dedf721a810f857e73ba82a0400e607e9f2a1506417ef521960b041e86bc18f55b717300963250419f800c98550549cff803b2e941066f01de0061d3fb2582416bc078cc288006ac8a00b8754041b6506c9418fd0639c021d50c1078901dec07d845d02b81de6067e07075e01d36074981a30067e819e6066f01e6e3c1e3006506090196c2bb066981d6e4bd00c96510403fb15414be) (cond (Nat.blt j 30) 0x1965e94b054f44073cc1a675354383397e253937f3b333bb7dc94a050f01ee000fdc93041d7906aa4de8ed4013f063d01f637af077e81ab4079c01eea07fb81ea8061a01e2a077818aedf6a1a813324ed06abcd9d0e0eb80063c018be06eb81f61075f0013c07e9155018f107ef9149362f7e07bf00b85440453ae063b818bc071c01833067f0c841ee2337543c21b06a57b0ac1fec210904007dfc4dd0063b01cbe1418ab076b01b247ee66d07f98d7bb0ab62a7ba07ee4c394e84771e98520904196107acfb150ca41481c32067d9df4d8c18e806bf0193c4c182b430064e01d6e070902cc007df04d018e9354dc03a594c10629c1fb96267b625edc85b707590a063910c818230dc8548041c29623ea85209041d6407888e110b01d6a3342377677ec07080333f064d81934dafec9a04e001e20629070b9dfcef418e2072e1ec04f18c98c4c8cfe01aa000712e0638c1dff07ed2172a4a81121064d0187833b7ae13a62763062f77d321427069f8007dd0512c009865704026148c15fd1ef181ea700206ff80062f44a1207a94f406ac1f7806cac1baf06dbc193926106cb41ea1075c41e6f078dc1abd748520a042e9d02013075fdfe9652907aa594a41060b41dab064ac19295af06fd41e777a72ea06294ddfb2594a4152606498ff81bf2074f019ec0a17be077f1fe5ce5fe90e148681 (cond (Nat.blt j 31) 0x41d264ed068901b266fa07da81900060953a818ab07c9c1836eca64290400f652b007f56dc00f45bb0019b0a9ec65a0401f90b8003c0df40066b2a5798ac1003baa1798ac1003b261798ac1003a8bdc00e985ca62a0400e785a962a0400668429801ebe965439040065fbfaa58a4100380fa80065ec38c01e55a1001979ea964290401e26b9007855f00065d7aa58ca41006f818e70019724b3006f01927006ec5b40065bc5b400b2e9852190401b7e9654090401b5576001969ea962090400ab07d0019663a2006c1cd0006590cac01ae764006b58e800658529801a9466006a818b2002857b800a02e5001fd5a40064ed8a8006df0037261810068403b298810068403fa5941005fc03b25881005f59c0007f901c8007f8c026194c1005e54f8007f80026190c1005d803a58d41005d003a58941001ac1a4006a0098521040068008652704006600854210400640085321040063f81fb106216907db4183f078901abe076a01f70799801e7a34ef15b02828078e819df0600096527041ef3061c0ca418b3ea96549041e60117f83070b8196e065a9d6188681461071adfbc1d7f7f13f377c0059418fa68ee15a159d8b98f8186e07ab81a6a53843b33c53c3b642f460075f80164063e41f68060e995e8075d41e3dea84209041c7263a079d01da206ec818e8077f81ab81ced95995941eee 0x40064d81d6707dc44901feb071ad8ec02ea1981062bcc0a3e41fbe07bf82e9946010054100044ec94109041d6152843106e841b7fb7dc96a050d90a5d910a00064c10c8e063990fe146482c1172a65c94b05d8403f6dd010b50fd75180538dd772528106ed81e2c07c810881b3c432062a8192e43b270001b7d06ebd3f52a40079c83dd2a9ce402190c814fe534118a056e94bc46f169192985ad385ba81f37075c4012607007d883d52918d0fc81d82b01e620a1a02835063d81e70072814c019b6192a1cdd3f402a191c165ba84a058961d7252c16e54b846b165865c94b052845992f1b941f32075b002828300648824280e4004801a81f3c0ef47e62e0a0bc1e6a071e94a8fb01c02862063c028320a3a81efc1290600cb7438057ec60dc865805b8090c1f720608c1b0a07aa81e62b7ca96a0548c006cb1bc41ad3c61b2a5281078fd48400fa0a0078d8307bf838c1d3406407cd83a51e18a02829079901c74524071c003721d81079941ebf06de41faf3e50695ff0e60e706ca41ee36bc06806db4a913b53fd1e41e3d00282707af81b7807988f901a0283a063a0282a0620a3881ef407cd039c4858074c01b7c062b020b55fe06df818a907b881f2c3b8074b019c1cc282106ca03940079843dc3991d5895ae420c1e3b4fd06b941a290666fb06c9c1941f6b001ebc06dd81e60))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x107b94ed879ca203be9725ca8123a5c84241241f6306e9403028790a1881a26071a819f64e8678570070f01cf607ed81dee07fa1a887841fec066dc372952010a0ad9d82838075842882f3a6150e410ec181975bac965a0419ba0ba5218041d6aa5c962a041ebd0e7547621a040067fc1c630a1c819ef4e16710719c1a25074c479c1f3d6a800407af000c1eeb0020f1003bc207b8c1c31067ec1cab0b907dcc1fe7076941d67066d018b242b0a00af07f8400ee081f6c07ac81c30067e81dbc0b8062801fe607f801d6607f062c4013d0e3079e43b43dc3b0507ffc1fbf07ef41fbb065c81f81d21073ec1cf907ce41ebb067ec19f9067d428d2ec1f2366b06efc207a8558c2835069bc1851d97d5d881c4f8ceb02e82f4f995cc1f33004f01cf8073e819fa4ba66a566067e01f2206ef83ac3b03d8197107ce05941f41ebc070d019ec07dc01eba0e2079e02064dc2841dc187d53006ec8196d066a81db03f0069a8d4756f07610703e562707bf8007ae41f2b0086540057ec1bee52e2a027a3eb17e6ee0028f1139077ac4a41eeb0bc4250a30a907dd44a12dd99d40a0c41c710678d4fc1f3b079f42070ac19f5066b81ca5075fc1f6d004e02881f741274b66660a4881f341614240a80ad06b0a3c02f81e740e807a881cb25624446dbe818d4b5d43b0086434041fab063b829402194c01 0x4049330d641c81c01d7607fb05bc1de84b707989ea4193f066cc19b7066ac1a6eca85329057d84d3b258824167c0103ca25606c0a5f0297512f1f60096425041bb206e90282a07fa0197016b068a419ad12fa84c62b051e09eb1950ca41ec621090428ed47a0ba0020698002890660c1d6306bd41d210a0941a2607f8c4a818f40041610070a49801c29310080a5840201c220070708c024185d880201ee900707bc80181f2100507cc80101f6100307ff800828b30170a29c1c6a068d028bc0a1c01a24073901c784f607eb1a981dbe57e067b4c0e8063bc3ec206394282e07ed04060b03016068ccb063b828a60a1bc1c770688d3d5a955f41d6f071a428f806bcc28f6065b03729d60108282c77c061d01e3e014068c49063b01c67073841fa9076ec19ea0e5075b46067b81fa1076cc18b707c8c1df307d9c40f7061c4183d0543108041e78317620a040068b81c720a28419fe4f06a067f0a1841c64072f81fa6076e019e7183887e01f720a1a95e028b61293258a811f4004071881a2c072f01fa4076d819e50a1fc2868071c019fc4ee67e576071d01a32071a828ac0a2d01d3e1f4390ea58a816ec06ea47c81b2507d9c1f6f169325ca8100287c0a1941a29071b419f94eb67b573071c41a2f0719c1cf907ee41df1075941e630a2a41c3f0a0bc1fef066e851028ee06ba41f27) (cond (Nat.blt j 35) 0x151aa45c91b000b31681695f72b1001b01a6d060ba16a5928107cac4c8006a0a0a85c41a6b6b06680a5f428221428fb06ab02924076f07061fec962905a1745e122f07df7b2150a415fe0dc8538041a3062100199e405b4206aa06e50fc2826002a41a01ac1a9d07f8c700c962504e0a1a9b5bc101be0540325914107fe41ca35be4e7074bc1bf506fdc2833068b32a18ca416af66c001b81845a029740a0858fda9c1ff9ca85429051065ec1f745fa5f6068a4006506c0605c907ef45ec5c0206eec197c6a51c19e4561067a59e8006106306406a0a406b0c1be60639c19efa8c963a0419e5639077c56d81ff3628065e05b870a18c4c44a04f5ed42ed4fc1db30678819220d5e41a26061c407c2881801841881a01a58e01e344750a0a81df05b5627065dc5b460a1884ad4f8406ee04c1ed1ed41db20a0d018e5538621a04680197506890192013e4ee00863120419e2001fde0660c1ff90a75438059f85ec19e9063f55d06066f419ab01d07a06379b701f5406407ed401950cc107681ed01d7e07fd819e607fb85e41df24e12c2838075e01be0069e091819e7632078b91bea1324ec10a08c2ea10601123136536063e7b2a18a41548621a05dd18a9edc187566e4e5467001d1517b2590a4100c9635041c7107e8519d89d8a0055b071074075c01a7006ee04d819ad071c17e7b258ca41 (cond (Nat.blt j 36) 0x150617d1a707f94182f6e46e100706bc801c2ec1938007401a390070b2290cc0282c81ea000a0b3071c40242c81eae0090af07adc0242bc1ebe00a0b2073b402428ba0080a2ec01c28bc0060a2f401428e20040a39400c28e60020a7e000e40e20a10a40a3644077a01bfa0a29031a8301f3e2e216a00a9645042833072f45c05f01d69070bc1c310a1b41a6606199ba9a9c00e00a206fe06cc1de60a2884bdec41c30002882842f82a02fc38560a0ec6f81e373471a3072f46070941c230a1f428730c207fe5fe45d94984bc4b41f3b077ac589a8c00a70bd0a1079086a55186881cbc141c240a1f019f9301f621a07632ed13c133073a8af400a60a00bc07f0775051a1072ec40708428710708c19f82c292a06aec1f611a357b07ce5cac4d1ba189c6887dc317e762139dcafe6b0400ba0bb07fd5fd4b06889ba400bc18594ae84001d41e42ec70a6a0282d0a0d500a4981ab707cf41a76854963b045e86b81919c01e6c119f0ae01de40858c4fc307f9800a4901ab507ced5d57f5c9400770b506f0700760a694282a67d0a1882860072d029b007681ed19a9ec1ed59addc91c12b000b40750a690282916113d00a9635041cb207f885c59a19a4006c0b50a68828270a0bca07cdc5d99b5f99ad467f476f084e84ed7e4acc007b06e06c241f36069bc21741aa1a607e883066a58901a37628 0x400834dbb801018036f00033c3fc183a00307fbc00d01af0025869001d954930a0fe0e54d6e819821ac0a9136069a41a3d065f57d0018835a301941feb089ec285ba9b9c01c50b4203f100b65d42d93c38d2064cafe98a056dda81ac41a66067c819f0068d01ef9065e81a3a067a01a2a060b1b96dff29681063883edd0e013723710020f82f600e1c3d04))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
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
