import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1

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

The `CC8` compact linear-resolution verifier is adapted from the merged Erdős 107
proofs by @fastnormal1 (commit 011febd09c).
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,true)],[(292,false),(1930,false)],[(292,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400f80e90f90fa0fb0fc0fd0754218043bc2d5086010ed9658043b7262010fb0630fc0fdb5c984a06d5318ec107c0720fe00ba87104150c860107200eba74042c61d6592c10db875804036ea101ba9d64b042a508601c94d62b04036a59c1da62109054b74c62b06dfb692810074212054dd08681a43d62b042e1c86010b8531806a1f58ac1a87c62b0560edca880614e98ac10b5321806d7290e81b5c943a0729358ac1943d62b042e908601baed94a0400b40a50b50b60b70b80b90b74218042982e8032ea4c10ba0bb0a60be0ba84380402e1d1810b84218043ae10e01073a84d62b0612a58a8100eba8404010c84410eda85804032a58c10720843218041f4037259410780a306dba9c62b061d2a4ac10028c1d029029429829c2a032a58a010750a90aa0ab0760064212042b42a5cca010096425061ea59281087421805d2a58a810eba748043b69d201c5da74a0418c3150860100dca9105d5258ac1007542504d2c03b6a541521760b04d0ba854804b85a962a0421cc86010c852180798c84241c8d975a0765f98ec1001c1521cca81547632a041ca1ea58e8100963250400670690edcb88041b01c8032ea14185a964a0402ea14810ecb858040065843962b0550e58ac1067b8c954a042e10c60187a954a042e1d0e01437521a04060965bbaedc9a04a7b25f58ac12952a5ca810ba54380655358ac1baed95a04044000007c14524d455d0e58ac100987630555b2ea5da4187621090616a5d281543762b04215086010eb543806d5318ac100824a2ce3e1ea596815771884241b87c65b04200000003c1000005f0400001fc1000008f0400002bc100000cf0403194941000004f04000027c100000bf042a594a010065212072ea1da41dcba9690403b72d010edba8806ea771ac1dc6510904014840c1 0x1006c46886c86d06d8295086010bb84a963a044b86d86e152a58e810720bf1700bc54f0ed984807f661da4130adca8769040372e941006a46a86ac6b06b46b84fd61281b01b11b20b41291b516287a962a046904a83a1012b683f802e1d101fd96309045c03e37258c2410faa87c96b043b2a1201b5ca84a07b2bf66c10fecb5804017f1701a01a11a21a31a41721a61a71a8173cba9639046af2ea582410fd1a90097633046a83b72d2010edcb58051743f06a42b521aa0600610eb8758041844985d849c3bc193faea5a41603fadd601601942b42b99321760b04c86582c10b87328049143b05a8025d09c10760b3879632a061ea4ca81060340172174175178179442c82c085d8c281fed630906a1f58ec1005b019c5b45bc5c05c40258c9811721731741770fa0fb1781790fedcb8045e4036ea4c1feda969040215098185a932a06ea718ec1521258ca8100a9842043aea120162ea7b5ac157fb588641004fc4c058058458858c5904c85982b859c5a04cc025d80c1cbaed9b042f44c8018c848116806c0be06e06f12600b8754042e1d4a0100b8752042e1d4e01683883983b2dd6010e40b852180403b71901ed62109044c40359094100c632505b0bd0ed97580402150841282fc2e150e010b8541806a1758ac1124547321a043b6a12014a5cf58ac184a972a06d325ce810f30049c3e000000fc112712812912a12b854962b042c03e04b04b44b802a614810ed9858043dc3e04bc02ea15010eba8580436a5d6010ea0addc98769041dc185f721960b043a82e9506010ea548321a043ce60f58ac10b4321806d3260e81) (cond (Nat.blt j 3) 0x1008b47f84a08b88bc8c08c48c802a595010631281b8706dc1b48cc8d08d402a5d40112800edc94041d9b23613a0a30dba758044a05a44b47d85984b81846ba0ea58a8112f0c4321805900ba54004e06a06b1b4cbd985a0432d486010fcb5480460fedc48072ffb6a81c4da83a07b6a1da41007f87bc880887fb6ea6411f00edb548046b5d962a06d765ca81203f401f91ea1fa1fb1fd1fe07f0b01ec220221222b4ca83a07fb65da4122307400dc973042ea0ca0117000dc963043b47c7fb6582411360f6008732004e007c47887c87cc7d07d47d83f479121f81601f91fa0b51719862109047f04805c848c2d81e04905984946e82a03c85f41c81a45cc4c05d01a85d458802e9d10116413a13f0e50b675a962a0402e9d501da87639076a1d82411790b617b17a0630760b01a56c5d952a58a810e60ba0ee1b70e80ef543862b043c002e90c810fc98580765c84241009732505a143aff5884241c97fd6b042f29325ca813d80600621001e11b21e21e31e41e51e60e900987650479c4bc7a07a41983fb2d201cbafd9b047ab72ea42411ea745f21daa42c10fcb8580772e1da410098637040261cd410fd98380693260e81063ed98769043b7292017c380ad96210905143a962a04412c 0x1009b89bc5ec69c9c87bc4bc1f08901942f4026923a16426a26b26c26d26e22b1a923c2702712721271770731e927500a87630402ea11010ee1e90620ab2741ea07e721a90b042d48b48f81fc8e08903b6d0e01cbd974a0432d08601b4d972a045941c131bafeda76906d369ca81008fc8c098098498898c9903fb716010f50aa265266267c5d984a0470a126a1bd2690b6182886fc5f43bc783176592810b6ed96309046b47d02b86c03a06ac3987f45b0023a13523b23c23d23f13606a2611a9263137449984e44e8790d3820f1101f8307f1f00e5008e48e88ec8f08f872602620e41f01ef1f2876a93b0772ea4e411f3cb876390419bfb658e41186b7fb6a4e41008cc8908d08d48d88dc8e08988e88ec8f03d81e02dc1dffb6a424122e1ee1aacb8760906a1f65ac10b87548041f5d7c022e1ff22f2302312322330ee148841bc8d48d88dc8882c48ec2c9f23a0b30b40e50f11bd0e7603bc69991700bf16e0bb1310b91fa06a1fb127066135)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x100ac8a8c00000bc12b22b32b52b62a90a81ca90ae0ae4ae88f088c2ecaf42f09800325d481a8d975a04031d940140aaea325d6811f1088f48885e068c8ec1f03c802ac27d1a72ad2ae2af2b02b116c16517e00b8544045f89f8ac8acc5b191a11fd27f12e2b812f2a01691a31681312a21ae17a4459d284a932a044d85fc6c5ab4ca73a0402a82792a92aa2ab2ac2ad0b827b2af1f72b02b107f2282b41b81aa23222a1bb13016e0cb8758045bc5c02e1d4601a9b875a047ec1b03d86c08b8015084810a95218046dc6e01942b429c2bbfb654a4100dc95304032594010edc658049f07ed112813f1381222ac12300ca965044a04fc4972988424116bb5c974a046c86cc6d04a85fc2e9c86011bb1bd1be12a1f31bf16aca7d62b044d86a6d729d2811291251aa743a92b048fc7d47986d86d06e46f46f8782d729ce81432960b046d46f46fdd690868185a421a043b69d6010b85108069cf58ac1517320a04026f27027127227327417c2762772781ef27b00a8765045f839c7c06b88b07c5c0e81e01e31be1850f90fb22722869f07b1e60eb743b43d58cb8d96b0560b86328043fa18ea42c1 0x100cdcca029cce0ce4ce8ceccf0294ca8cf8a98cfcd804a4cacb847f099cccc2e9d52013631ba0b92af2f21ed0ba2b11f71ef00a632504cca1d698ec12b0075321804b13e0621c9cc9c085d94281235fed650904025d0941a87d65b06e325d2812242a022600cb4bf88a0cb8cbccc0cc4cc81a41ecc80cd09f0cd4cd81a88dc3fcc84adcce46989bc2a5d52013391b00af2a5009875704ce46c9d2e71e20af2a622733a1e43280692210eda83804a98c901a87a21d6a4ac106a06b26c26d2ea0a95438047e8c87f72a5a41007543204bb4a8d50a582c12e1ce98ac10eb873806e3b716813ae3150e810b8731804a317420a042e0c42011cbae0e948681ba5c62b0403201a80b7321804c8e1e950e81a54d62b06e3b69681b7c543a0715358ac1ebfdc5a043fae1e0100bc8b8cbccbd0bd4bd8bdc9b01d0c86011f80edc97804bdc8fcbe0be49e8bf45d09a46d4bf0bf85d83b72de012ab1a626a2fe1e81b01a82ec00d6325046f6ea758ec1b84c63b061d2a4ec126f0eb8748048949805cc2a4c86010b87418043fadd2010097327047a489a1e594a8122722800d6525046e88a2ea7596c1ca7d65b061ea54a8165486582c1c95d62b06d3254e810b75218054ca582c1b7eda5a0694f58ac1b4ca53a0729758ac174a521a061294868123d0b841080419505cc828100acca90ad0ad4ad8adcae038cae8888aecaf02a88ccafc78c8f48d4798c13b2ab26222923f23e1793c2a4216a0f72e00f826326117e) (cond (Nat.blt j 7) 0x100da8dacdb0db4db8dbc1e41ecdc4ae4dc8dcc8a8b8c8bcdd8b80b94d9c8e41e8284898280036933a36a36b36c36d36e30dc0ae0032ea5413703712a83742aa1393640a41a51b600ba963047a8dd07ac3a8dd4c8c7f83acdd88a0ddc89cd90af48983faea20128db01901f7ae7f5ac11f1ba9c65b048a42921ea54e813c8cae5718ac13c7f803ae55013c1dccea54f18ac1070843a62b04c88ac8c8c033e32f0ae33f36036136236327b34cc4d94d98d9ccc8da8ce8dac788db0be87d4626136d0c5b8f1f636e4c7dccecae8aec1d4ad0ca07f8e1d12b023623440032e33e3603623643661ed1f922c1ec00cf0cb4cf4cf8cfcd80d844cccbcd8caacd90d94b982a84b8ce06fcda4780ad47847cc7fcadc5a45987d4ce403b659411479c7987a07b08c4227b1ea1eb22a1f700ce8cac2a8ceccf0cf4cf8cfc9dc923d32d3613623632ccb9886582c13652310a72ab12b38cd4d98d9cbd47c0da0c3693362b52b60702af3231f9c97d65b048 0x100ea0ea4eb4ebcec4ed0010c4001418320a06a0f58ac10ba8318060c6582c100e889f4e8ce90e94e9cbe89e110b70b31e9b87c96b04ea0ea89f88fea1318ec10622f23ae2261ad3ac27c2e484a952a04eb85ac6b44983808f2129c86810875218042c03ae106010b0b8edc7a043cb1d758ac12262a1b4c753a043944324b8c975a049ad505d82c100dd8d9cddcde4da4df4da81add4e58ac1087541805054c828100dc8d8cdccdd0dd4dd8ddcd94de4de8decd98df8a8851ff5c688591d36e37f1f63a02292353a11fd3a236f2ee070541a8021d4dc10a9721804ac0214c86012e533922f23033a07e06300db8cfcdbcdc0dc4dc8dcd317e3752bd1cdd8ddc580de89f8da916481f137b1f20f12ae37c1f532a2250f237d06b22637e22736b2ea481987e88cc8f5a987c63b049dcd9da07f0a9373281d09e852636c2b4bb7c753a04b340325d5c108d7c6a08b08acb8462be1ccbccb8b364))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x403f512507d13637f3b8087543804ed803f23e32ed3f33f43f53f63f736c3230ac0a13e53f90ab3fa3fb3e62753ff2763722b73fe4202793ae42100cb87505084fb8031909412bfb87c64b04490dccd84d2ae0aa2ef2ad2e7feb876904bacbc6e5f18ac106e3312fc3cbe0da41ca12594a8170fc8f9c2a41b84b41c2dd718ac10eb8548041b6e9f18ac12fb0eb754805d52a4ac1372b8ca75a041bc5b65d318ac12220eb97480428003e33b41333e43e53e63e73e83ad26c2a333d2ea2f40723b63ea3323eb3ec2e536d3b72663f026716633c2a83ef3f126926a37f27a2a616733e3f22eb2a427c3e00f62b20f82f23352c3fae12012ed068202c4b942c8eb8ae8480ae0b3731fe2bb00dc971042a87ac2a5d4a0136e13e1221230cafcdbcb9215258ec12e42bd2e50132b20702a9953d62b06e3b6568100eeceb0ef0ef4ef8efcf80cd4b881a86acb98af46fceb8f88f8cf92e3b69e810602e23ae27f3e606b2a90ed3a50ef2b332c0edb84806e1f58ec13691682af130b8ed97a06e1f18ac10087212042ea08601739652a05cca582c1006521704edceb01b903250043204042ea10601202d504201548721a04cf2a1758ec10fe798513403b7d9484241a8d952a07b67d96c1 0x10119d0e11a11a91ad1b0ed43d90e91b91bd1c10ecf9d1ccea43e0cd42ccdf42d0df936d4431369432481c11c91891b43ac4907946a4b3bb3b913a42b742960b050e17429641d18baedc7a04194189bb5c743a07fb650a410bf0e0318420a042d4c4201538421a042ea14e01a85d94b046c10d8fa4043d42e43e43f46046146243027e46446546643143226e4693ad438721a04ff8da80210c8c10b70b80b43108042d50c60143027112e3e8752960b04cb0c6148281010d909c6990dd0e10e50ec5dd0808988e90a50f50fc2b4f910a9188036a1d410e6a74d62b04ffc45849d73a607c1713a8b87d65b04e8d0e1d4a81010cd0d4c974d62b050e02982a0cf2ebb65e8127d0ba743805080042d3fe42e42f4304314320bc37b4204344354361fd4213ad2f243936f0be78bb03aea0e010e732c0783a00a87cc801e4df82e0c86010eb852806e17192c142113c07e0bb445a8edc280ed41b6e31d5281b8c953a0481380fa749652a04fe01f03add0e01b8c743a07727d96c1ebfdc7a071d358ac101080fc45c108508908dc3eb3f34270b93f4502a5d0e01710dd94a81743c62b07aff726810720edc7480771fd96c100fe4fa8fe8fecff0ff42a0fb1081084fb4fb8019484014233f313507c13617614f8e5d718ac10edc958043ae55318ac13ec0ee) (cond (Nat.blt j 11) 0x4047a46b1ea47b47c47d47e47f4641290ac2e10fa26a46d4a14a24a337c3f53fe4a846e3fa46f4a647716b4a936807c3b007e07d3b10a01b73b20ba1632a416f4711734634723a50724703a80feb85805b43b3e93713eb6ae3b652813e20a9431804efd0c5d82c15804754661e547647847a46847c12e47e4694a112606a1303343753b283a972a04db05941a8f981d91a859c1e01dd1b01e91e86c44b8c654a045a02841b0713cf654329041e42bc1dc04714621e1472473474475754c62b0518118d1dd1e078d1944b519c5a45c01f05f01eff725da4117c011b90fc6f91bd1c11c51c91cc4a03f51801c51851d449d1d91dc546247b2ab47a47c2f542a32547d07e32f47e32e46b12936e47412a1c2aee5f196c10ae1620a343d00eb75404046b43c46c46d46e46f4701250fa07a43e47212447347400b8763050f91dcbb8fa91d83ed1e0bc0bc5098c851e41e91e919c1eed0f18ac107d07b3ed3a40ca98ca8ca4490497adff5ac10a506443a 0x404ad47e4ae4af4b04b14b247013c3b01be12d4a04b44b54284a142dc64d62b042b82f90c029c3f07a529c7a821d0c6010d1bc8ac7b48a41edd2a54a81012a51e8e912a92ad2b12b52b8fed080ec0d9d1f12c12c52c91f51f85c52d42ad280ff91ac2912d8ff002e10d011e54b64b71e612a1e912c0efa75d62b045c82fca1aa070431520b0404a54761f54a64a84a94aa0b32ec0b74784ac4ad4ae4b34290087540051e12c12cc2150ca0147e0f30a607e0a501288df52912990b4dfd2a84acdf91dcdd11e404a14724a24a34a44a54a64791300b31210edc948051cd29d2a01e1090fed1d0847d4760e71261714720a03a307d6c1b41ce169d0e810b73e083a721a04684c5508281011f11b47b11f51f91fd2812842ac4ad1bd28d2912951c12a4c80ff11c52a12a8c8d0e0ccd2ad2b11e42b42b9081237f16d07e07f0ec4a24771393c83250c8845bce9cfb8dd0fb01ac025d494112417047236d47137a468467)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x404b54a62254b64b84b94ba1644a84bc16e4bd4a94350e60e74390f10b74ab0b822b1254bb1f24b00630b90bb086a838c2b81a45f81902f03c82e804b44a54b54b64b74b84b91630e40e74a74bb4bc4bd4a84343794e00e53a30e60ac1e94384ac4240f0cb75429042d528c18c1a02a43ae0c6012ab08f903a953b57c04b14a22214b24b34b44b54b647b37133a1604a44b84204b94ba43b4a53354be42a4314a64bd4bf33746d36842c37f4e036a4ae18f9c1a438cfa10d4fa48d08d51091f03b45882cc6802d46842dc7bc5e83c4698aed2a11e86a804b04a14b14b34b44b51e113f1304a34b74b842b4a4430143890d0f0868468d088ea004af4a01ff4b04b14b24b34b43b213e1711e012f27f4a24b64b742a4a342f10690b0d2842c9d0e98ac11a10fe1eb4354204734a91ec6471301ef1321b1443985e48 0x404fb4ec4fc4fd4fe4ff52000d9622046d1f1a94ed5214695225230043213042c13b4df0df54991e4cd9494df8e94ef149d2d4ec003f659413a3527ecb87690449cee11e149c6f4edd3d06c8fdc03fb2d011b20af3763c49c4a11e821d0ca014300f0749632a05d2594e810edb7480458906532109053b08965d358ec1087532805d2a4ca813beb75d63b043b29d2011254774e4269a85c64b0438d0bcedb29f58ec185a732a0404e84b92384e94ea4eb4ec4ed1254bb4ef1a14f04f14bc4e54f42a14be00ba970052ff72e9da414f44f500dba9506e5f58ec1d632109051ec6e01dc3dee5f54ec1173d532109041d94ca01dc653090485d4c281cb975390404bc4ad22c4bd4be4bf4e04e117616b4af4e31754e44e50734b04e943c4e84ea3634783734eb0ec3744ec3754b90ed0ee4603f70614340eb08be4df4df05dc5e01d42e12b83e52c92d02fd3881c06c4a4ac071012eced92f12f52f92fd3805a83a818138938d3901c8cfd3a10ed39d3a4d891dcdc93a83acdcd3acdd12e103b14330ed37943f47d3f61b22c5d83b90b871ec1ae0b61ac4ad12b4e13be0b74b6069eb7fe6b0403ae9d813ebfe62109069d398ac10ef65a0eb8538044fc2b92b91843901951e51e82d02d42d82cc5) (cond (Nat.blt j 15) 0x4053b2ab43653c53d53e53f56022a3ed562563564192ecde159c891c42900d6545041e02a5952013bc5663e24f53f83f73f64abdc975390725f54ec10e507a079078077014d94dd4e14e54e94eccb42dc4ed2b54f54f94fd18803f71941fdc650907f718c241cbadc9b052c8dbd4f8e825d718ec153f4ed3ff1e05604674680bb94c652a0653194e8117f7d4a8184052e52f5305315330bf4e65355370edc758041ad0539393dc7a04c80325ccc1dc7f63b04052a4fb52b52c52d52e854c62b046a4032e1cc12f34fb52f5300edc85807258842414fa4221fc1fb4bc4be06b0644bdc87d63b0405244f55255265275285294fc42f4f752b52c52d4f83a73a85314a45303a93b03e75323ab4e03bb3f23af53343a4a53bc53443b3bd5210791364a82a10fc3ef250911f13b8f90eb50982b10c8026109c1821960b045bea364ca810ca9b25f58ec14eb3b31b13b2014843c0c169f63210907b67d8ec1013f13b4fdd3f53f93fd481484ec8ec53bd48d4914946ad2b13c11f14a018423a05293bf52a3a34b83a752b52c07112e4a03f94f24943f82518109da2304cf2a4 (cond (Nat.blt j 16) 0x4057957a57b57c57e4742f042f5a05a23634ee5a55a70be5a82ad0b7437436015e15a55e55e95f50901e15ad5fd6850ed69108d2e8e9ce905107f25d758ac11e107b07a759632a0405772b6147b005760a45caed6f53b0498ea358ca815002e15730b20a3fed653906a3594a811e53079c6e47422015b94fcaf95bd5c15c55c95cd0811c4fe80258c141b87dc6b054fd5cd5d15d4ffd5a50bd5e08c0fdcdecde08ec8f04e9284a80b8d18aa3594e8107b07d753960b065d758ec1a8d972a046d48614c2811bc015994dcad959d5a15a55a95ac18d4e55b55b95bd4e95ccfa4fa95c95d1488ff4fad0a55d4fc55d939d58d923b220094c10988bd4c48d87dc8d4056553656656756856956a4bc3ac53856c56d56e5735394e556257157443316f22047b47c0ef2212c7d94c03985a835971b50755600771e9554858c2c14805635342b356456556656756800c965204e53556956a56b74dfd4d93894fd5b87c50c02dcad55a0031951c156b4ea3e43e556e0f23e642456f4fd2363ec5701734e2611dd3953c11e04f01e91e49c94ac7f071f23bf7194e41321650b04283d4c8424197c632a0771bd4ec1 0x405a85a95aa5ac5ad708dc65af5b05b12283ef5b25a45285b4fdc9639050b81914a48ad4a8ee94ac9c94b14c95fd2c9594cbd598cb84bfaff72a810169cdc42a58ca010a70a80168d5d169169569969d6a03a08c95d96a96ad6b02ad09909d6c148d6bd0bd1996c54fd0e90b96c86cd0ed0f16cd6802a43e099c90a01b55274be2741741bf0b24a62b41ef1f017e07a0af0b00e10a61f34380b10b32b757e0b50b71d4b86f02d94aa9d758ec126d0f1d758ec117a4f32f84604771730a10a50168168569469969d6a56b04f08ec5ff727d8ec174c932a04057d56e57e57f5a02265705a44685711be52b36d4bd008752104057b56c57c57d57e57f5a007856e5a25a35a456f3fe3ff5a85a742743e5a95374324265aa3664fc4335ab43457807223f52a4300b4589b93b478c343a47142443b1ba088906f11994a4057a56b57b57c57f2ea56d5a15a343d5a64253a93a63ff3479879c70bb2c5a03))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x405ba5ab5bb5bc5bd5be5bf5a446623a3a54215e15e25e30b546153a5e6373614f12a0288c5b653d0a10ea53e2a30ec0d1b12f41b8d2b00712ab16033f39394b4b656985a963a043073016e16e56e96ed6f16f56891908e16fd781784f942cd4e1791653a4315e25b422420206c3a407523c0623eb2221aa1602a35775635765b0016dd6e16e56e96ed6f155a12373fe5be5e0256cd43e443e5e337053a0e70f522453b0e906f53c28522123d4d70b70d5896bd3895d4cfd4bc03729c41376016d56e86b96f949cdb8369d520137446a494a52a805b35b45b55b65b75b813b262455f47c96e96ed6f2e32596811e23f9116b94c96f94b57803894d15c56bc3914d55c14d96a93b54f43846ac9f4690df8f0f00b50e6487ad3016c56c96cd6d16d56d90f48c4fe0e842a95ed6e56e82b10e14c4da8f533feba769042a594e015ab5323350bf5330e15341e220c75a963a042c49e4f882e9d4a0153853b5a54b80ba5218055a8cd0ccc7fdc876904294032a1401a5c932a04b 0x1017f43184017e57e97ed7f17fd8810f184661cff32df65ac12032dd520174ba62a06df659681123017cd7d17d57d97dd7e16bd7e97ed0dd3573621a90b04fd802990941115cd0ff2eb65ac14a16e992814005ee5ef5f15a95aa5f54b25fb396acff16b0fc905ad3c05ed5be5ee5ef5f05f15f25a942e5f45f55f65fa356a95b4ff8e98180fc4021909411272b7242190ca011690096435056956a12b96a4fe0b3005e95ba5ea5eb5ec5ed5ee4750f15bc5f05f15f25695f53a24ac2b130847406756b5a56d68979491240f93ed0ba7328043e9cea5828168861cc2812b10cb821805d5258ec116257f5a24a85a3146b8d932a05f0178978d79179579979d5f97a57a97ad7bc0372e8c157e5612a937a5eb5bd3e55630fc07507e2653f42ac56c5b957c57f4a55a03ad0edb85806e1f65ac1016f96fd78178978c8f87b91a979579979c2e54f97a9c5605e85ba561562563149e51f52f94cd5f14c16d95a43a1d52011b687edc6a056e558820700792601f22631e61f51bb2ed5805bb5bc5bd5bf5e060d5e25e35e40f90be0eb5b83745b70ed4f64aa0f66d7a43a83bc7d02acbb1c) (cond (Nat.blt j 20) 0x1018ad8b18b58b98bd8c018d8c98cd8d12bd6ad8dc1f589d3e44eca06f304f56bc1c0aac8ed1c98a04998e55984e8b00dc961050e030a707d1682f513e2630e20ed9748047ec994b913a0ce95f8557b2282220a9018a18a58a98ad8b18b460f063253462f2e16306314766346241c8d81b16b01b589771950e411bb10b893995f15e488023382632642310f22ab0e4018997dd89d8a18a58a98ad0cd288fe01a97e58b58b98bd1d038c1ad7e92a4efd780aa988cbec41614eb2ad5e24bd236788f3f725824123e2240189589989d7b87d9280384aa02b806235f46246256266276282ee3f862d5f662a62b62c3f95f70fe62f5ff13d2b25bd43600875440419939ca9969819c2fd7fd1f8ccd7b03c48f8af52e48fc3b489c025941010ed650f806206216226236246255bc1b762756f2b96293ea62d06000cba8704ee17ecfa039d8a41c508d58c4e84bc4c4d5f7127dcb960904394021d51815a14658c842415b414b9d0bdd2e58a815a033a27f12a1300b80cf852fc3fb2e20147a475 0x4066d66e67067267467667962c56d1f5ebafd9b04066b66c66d66e66f6702fa6725ba673674166352e50917913a0f5771999d6bd0d1189143d5341d7d422094f8624070623315d93f4b4f23f30c066c66e66f6725ea07a0794395a474066b66d66e6715e95a600a74250474234376d6881e154c066766866966a66b66c66e5b666f6704206cbd858894b55e04e42d5cc02a594816625aa42f43d30f810e14bf29f65ac15ef0097535065cc842414f05fc0685fb56e5445a04f50d3a8fad074a632a04d01985989991998fd59a19a9294fd0fdcfd806606616626636646652ef6675af66866913b621930b052b7a588424142f5b74bbcba9309055a43fa596016385a0425fed930904ed50b548d7cd5995ec0372e84143e0b76328043b6dd60187a632a0539f29b64ec1fe9321906d72992814bb478063793fb2fb6a281da6e93b0432dc8601b7da62a0406316336346375af7d5a5e0eda65804ff4062d62e62f6306316326346356365ad6394fb0650e5d7592c14b034ab11ccff0fdc49d2cd2dd6b96dd6bd8914dd6c17a96c54b17aced17d90e4843a1fe2760651b40a716316a0a94a84be3b23b3)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x101a91a95a99a9daa1aa721f65ac10e54ea6aa6ab6ac0b446d4e76b00e362347446c4e80b252e0b30c87328061ee9928163a87ba63a042958e19e18a42cb17699281c5da84a053902ff2ebfa6c14a10feda88041ac1a0fcc3210860100c874404067967a67b67c67d67e6a06a16a25f925363553a4634bd6a60b94620a80eb67547d0a91a93f31ab185cbd965a042e82a42e42a99c18c152e98a8107c0cb5438042cc067667767867967a33b67c67d5395f54e35f762063066d019d19d59d99dd9e19e58c19ed78ccb59f19f5a842d01d94d52c50b59c11e16e06bcfb8cfc8ac39c1cd7e3729d4e41dcb9639041ed7dc69c1e06841e8ce05ed4d93c81e406716726736756762d9e19e59e97c54c92b99f50a872284b8b87ed6b04bc0a819f85ac3b97c83899b17cc6817d06885dc5e4462e6685fb0b40b566d5ab17f083b438c6b8cec332b2291a42a9019bd9c19c59c99cd9d19d8ca19dd9e13c99ed0a04dd9e59ac1b89f42cd7cc2d19b04ec1b6e9fb5ac13292272a70682222a42f212b4ea37f2732aa2ab 0x101ac9a8dacdad1ad5ad9add6f820da95ae5885ae9aed2a5a991ad2fce9d6cd8ad4bccc81b57d8d841b81a41cc1d01d81e11ed9a95916f41c94e50e81a806b16a26b26b36b46b56b6474255a13c9ae1ae5ae8f47b4f56be4f84650e26314e24a247a4f60e06ad3604a30e6594f03841d03401d988d9a82d99a58e944c44280a007d01ac1a85ac5ac9acdad1ad53c5addae1ae58c13843958111cc856747a4f46bd4f74794f50bf6ac33f4a253b0e04fe0734a1391903841d553c02e191016686210b46670ba6328058dd1410941f41e806ad6ae6af6b06b16b266955ad1ad5ad9ae8415199adc3fdaa42d07a06f55c430c8754804ddca4fa4bf3301be1694720ff01aadab1ab5ab9abdac199d36b26b36b44754ef6b800fedc4051b43fb722016666294624724ee6a50b01e453442356d0e218dbd3dc03b6584162a6266336a06666674ee312a003fa5941da7e63b047bd8e769f98ac112242b46b537) (cond (Nat.blt j 24) 0x406be6af6bf6e06e16e26e30e33c26b16e56e66e767a6b263e52c4a83b36604a76766b66795a24aa01af5ab9af9afdb81b85b88e6b06e46e56e66b163d6e93b220352b0e236c63f33d5245645744a95606606614a86756b55e867b67c5bd6a753956f5ad36e095f93e81b87989941c802ad6a746101aedab1af1af5af9afdb80c19ab9b89b8db914a5abd8edb9cda98f4ec12ad489299599ba55895c98f1ba8bf19a44e44e18f99d07e58fc7dc3a1cca010ff6b7087dd9c19a59a9694d8cbd8bdc6b406b96aa6ba6bb6bc6bd6be6b15e429b81b85b898e549db951c84dd8ec02a5910163b6765ef63c5b863d6a24605ba5e662f0a74318046e10f06d50a06ac7a169d3944cd58c6d8c904891dd8bc6dc06b66a76b76b86b96ba6bb5e21daa5af5afd2b5aa929d38d4cc4957e860d96538072b6596810c7902e588d6d58b59b42e14ca010fb62b4a24f853e12a1ad452 (cond (Nat.blt j 25) 0x101ba5ae9ba9badbb1bb5bb9a35af1bc1bc5bc9a95a99af59a54dd2892cd4b5bd8ef99ac8912c94b830604ac0610f05ad3af06257466709a8da85b85a9daa14bc1b53a418c8c92bc1955ed1bc06e86b96e96ea6eb6ec6ed64c7d2ac1815fdaedbbdbc1bc5a943bd4b1bd436bc4a15ac52d6e44be3bd22357346213c06567653616566912167b06367d4e867c52e67a6a767801b9dae1ba1ba5ba9badbb182dae9bb9bbdbc1a8c3a5aed99d4d52814adbd372ea564162a66566822152b4bc66957166a6670ff66b4f8149216a858daf83b53f53843b2d52011488c7a07f03b29d601564d97f63b0406e26b36e36e46e56e66e74f011319ad5ba5ba9badae99f9ad93b19894c11ed499bbc488edf2f65d6816631fc5264f84e566d66466f6654be6664f34bc4e613d56db5d932a0406bf6e06e16e26e36e40836e66e76e867b67c63f52d4785236ec0ff6611fa5246784e367d67a56a67e5a30f81204ed13b56b0f90fd0fb0fa 0x101c81c85c89c8dc91c954398b1c9dca1ca5cb9699af13dd795bd5cb13c54b5cbce815f56e083af6646fc3c94f2ba92109046edf965a06152a4ac1675353b04b0fa4954da62a0496236f30ed54380406fa6fb6fc6fd6fe6ff39bc9899c85c89c8c84f15bf6ef7264b37286b652772937a1695775b2ba9d96b04ea18f5bd480096213042d13abb64842415e95ea6ee5ec5fe46fa73d92b0529064e500dca6304492d3298e813e001bcdbd1bd5bd9bddbe01f1be9bedbf14ddc804cc4913914e0489bbd3dc1f4553a3a24e5f962109059f9a813bce4f70e0edaf96b06d7698a8101bbdbc1bc5bc9bcdbd036ab6f66f76f80785336fc1205b466f6e40fe6eb3bb0ff4692a613106f13033767312184ba63a05b999a01e01e5b943e83d87f406ed6be6ee6ef6f06f16f26e06f46f56f66e166d7911443e26a90765316fa12d0fe0fc13f6e94f10fd46712f12e0ff6e50774f21fd4b70cb5328052d6d7658e816a30f001ba9aedbadbb5bb9bbd2b4189685b3826bd6f16f36f76be6e63bf464067)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x4076476576776876976b76d7705350e911dc9dcc1b1d8323b6928167f203857b7aff7228101d85d89d8dd91d95d981d43a99b5da1da5da969772ea4a4176d1a01716256e053116f73c56442c1700ba6438041b5cdd6c19a952e98e8117066f17f1a03ed4b862606d06706870032e14012370bb0ec8758050ee98a814f7101ac4a47625cb7d64b05aa1addc8538c029d51c101ce5ce9cedcf1cf5cfdd815f059f2f6992814f5b4da62a04073573a12373e4ee4e35b6da7f96b07b3f6a28101cc9c8dccdcd1cd5cd9cdc199d816e5bb8f855cdce5ce9ced2e83fc1856803d5b629321a05ac5589cf56b92d58f43d93fe9210904595cfd9d003b72581c93e92b06d721928156d5324ec100dc86105c9d8f3b63e5ac15f24b30ed875805bc1ab21f6992816a5619d99983d9a812d99a59b59b8197b2be5ac12325b1663a43d92b059b729364ac185a643a0590f64ac14adb7ed64a0578d2be590c82414b14b04b2 0x101dbdd81dc1dc9dcddd028dba59d8ff8ad1d89dd9dddde12916d98d1ded4a1b857d5899ca5cb9b906dd4a58b90856a1ce54ea58a813204b6117917b15dd59cd9329fb5ac1caed95a058b52b8d98ec0076b76c76d76e76f07f6af1e673577277316d3aa5b20fc5f162262c0d2b56e4ac16e99c8ec0ebd2b8076a73b76b76c76d76e76f07e09bd9dc5dc9dcd6e1cfddd8fe4abd6854e96c578dbe1de17c18d46adbe87fd9a5be59a9d9dcdd9b8ef9cd1d859bd9b19c558d5cd78098d9989899c8990780794bc83ed8ad5c99c19a0076976a76b76c76d76e770771772775675095819d097777257785763e93f807206a07176553b06b3a301da1ce5da5da9daddb1db41f19d085a976f77077153f69dd97bdc91ba15e5dd14854e55d5ddcfa01c0fddd904ac1c58c18c44b41a9917d5e52271b76ac6204e35f0123077601c9b7179d3a8491d6797a10ea4ac14ef0fe793c1cb9b91a944d1f0606b56a84ebdcaf96b041d9af9aadab2d7210e8108181ab01853c54) (cond (Nat.blt j 29) 0x4077b76c77c77d77e77f7a00af7735ec4ddb9e89e8de917a5981bede9d4d10a8b81cd5bf5788ead7b8391bf9ce5ea5885ab1bfccf447aa7206a66226b273a67a67b1bc7652307786b667d3336a973d6eb6f06ed33c008421206e369d28114c3e65396bf6f10c45a35a723267c33301de1de5de9deddf1df5077f7a07a15e66395b57a44271292a173767812d32001abdb85afc077676777777877977a77b0aa4252bb76977d77e77f5e563a6f67a252f6f87356753387256766f97317606fa5bd6786fb62d6a439ce1b99badba0cdc2e94c60121aedb84bf9b80bf44a87989f8da16c9d9d1a1af1af87c0c9c008b01dcdd91dd1dd5dd9dddde029dbfcb76677a77b77c5e17676386f376877f4222b85aa6f57325ba5633a356876f5a66f67235fa7216f74f12e16fe3ae0e8521804fec03a1d5011b676e6603ad3733222653b157b0dda1cf9695d851a8c98273a42c36656a36732101dc1dc5dc9dd1dd487777787795be6315ad77c5293ff12332742b329 0x407ad77e7ae7af7b07b17b20e10654da7a07b47b57b65fb5bb4737a172d7b943c2f266e4a272f57d5f42757b77a94ea7303bb5a447632a73c73d7bb157f1dc0cf1095ef14b6eb6552817700ba431805bf5c81becde90e14868173801ea5de9ea9eadeb1eb5eb82f5c8dac0184f59df1ec1ec5ec97dddf59b9ca5ed50e0bb91f9d8dcad7c1ecde957817edd89cb1edd8bc7b558d9a1ce8c99ee1a887b802ea10015a373a962a05cd9e913fc7bd0e5a4332b100a9604046d454ee42e5e26a908f950b1294fb10b50a8ff0a2407a57a67a77a87a97aa0b913a76f7ad7ae72553e2b01f60fc757ccab8ba9c9d789ca1389ca5ca96dcde1bc001d50dc146f5b74e34285f11ff3fa4e5a4c952a04e8407a27737a37a47a57a67a70b621a7757a97aa7ab3d7c1dd999dc89eb91dd0c4b9dcf1c915c97a5eb1df9cedc95ec18a0799cccbfdec479dcc5dfdcc87a90d1542e37966d54b852a044c909f594842413f672e66100a9622053d5bc5bd1bbd8f8db9da5a991a139d09d9e16ed9d8fa56b5a88f97b6bd96c100dca51040371d541)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x407b87b97bb7bd62a7bf7e17e44ed6773f716d01eddea1ee1ee5ee9eedef03ac1bdd7aa7be7bf7e06250647ab67c7e34662fc4ac7715fe7e17b37704f41fb7681fc45ed1a98b09cc58a53b19d9e852810dd8f5af95c5c89ac14bdab8ea5085288fd97a90ed0b53d98908c8ed46cd3e1501ed9e9deddee1ee5ee9eec3a81b9c7a95f77bd46f7be7bf6240637aa67b7365e7006210305f85190be9cdd2a9dbd6949f489dec5ce0f8c7e5ce57b47e9d91ec9d947f48467461087530804bd8da0d8c577e46f0fd3ad3354e5943c62b04fbcfc0ee0cf4ed7f71842413b9743c61b04edc07b07a17b17b27b37b47b50e40685847a35f17b77b87b95fe75e91cc1785ef10fcbd5cc9295680f809e1ee9eb1ccd3b4ef87d1cd11e5dcd7a0cfc7d5cd5cfdeb5d81bac37743ae4f25a54a37a23ac0ed9548054b4dfd1a8e916a0eb8e94ebceb007ae7af7b07b27b30e27202f37b57b77237aa5fd7ba5686fe10df5cf05 0x101f9dfa1fa5fa9fadfb1e8dfb9fbdfc1fd046ab7677bc5a07e37f11ee76932276a76b76c3ba7b91bf7667a27bf5fe7b47be4bc4b25fa46b43d667d97f65b0407e57e67e77e87e97ea07d21fb1fb5fb98cde85d95ee95f9fcb72ea5e417662ff6337637677687695f63b772f7b66a506d6214aa7a26a87bc1eb5fb0ff2b32ed6640eca4380693258a81ec9fd6b049092d9ee1eb97d56dc07e27e47e50f47e94a9dc9752904c91eedfa518c18007be7af7bf7e07e17e27e30f20767b17e57e67e762c6a373e46d3237787602a67ba7617623ee064219fd7ec19cb9ddb88991c01ad1ddec92cdfa8dd56b88c05bd1a8fb0888b2233207bb2aa3726ad6f91dce11d65432905e8027a147810dd8ee5ebc54a63fa3e201ef1ef5efdf81f843c03fb596010613207e37e40687b773b5743e973d77e73e77f73fc9ed65a05cfde905b528ceb43b25d2017ab) (cond (Nat.blt j 33) 0x407fe7ff0608018210608818231322c5d57f45d9ad41825662060acb9818260609c895eed98db8ddf96ddb89e80ce5e85e89e8dee18c19c5edf13658e8166f4e366eed654290527ad1750757200760fcb848057ef1369ce8117e5fc1743635fbfe65439057cb69f996c10c8321805bf1e989ac8fde952a49b02ab69798ac1c8da53a0407f47e57f57f67f77f87f91287e77fb7fc7fd6b97745ad0ac5c911989ec5c95db9eb9dd87d9ec18e0182132f6396676667772684bf7787a277962606d6285ec6f866d5ef00ca842048c046b70edc848057f1e984c9e91e89e857bd1997d407f17f27f37f47f57f61250a95067f87f97fa63f7ad76b6b67715aa7ab7737fe32c7ed66377462477547577662306a0ecb84805ad08c1fe91997f91a17d1d6a58281530437218750a06e3654a8122901fb1ef5fb5fb9fbdfc1fc4290f7bf7f37f47f563a1ee7a87a976c7e15a576e7f924c9c8b1fa1dbdfd99958ecc997c1dc1dc57f8efdcdc189ef88730625529735cbad65b0569c9157d57e56a16a56a9bb8ec1cedd81cf6e365d28122b85b974a05f85881ed9f812d17f11b50fd4a9186d3654a81 (cond (Nat.blt j 34) 0x40060e8182b060ec183c060f4183e060fc19d9edbc4186167e0619c18620618dee8182f66b5f3060d9fdd85491b11b207732267f0a63757bc6a9499c4984a7bd6fe7be520ed9610904a7be78b42c06f0ba430804182a06094182fe654309059bd4b1489f9b65f996c16697e6c8d974a052e42a06ed4aa5868184ba52a040060c81823060cc1834060d41836060ddf7bb40d1a95f56e9060e59d8183f06f060e8183b6a12397ef6777b25eb6f67b436d0a9643805ed097b54f77b6ed643290508f2eb592c106084182706088da59edde82971765d2817ec0665f23b93f06747f067162e77ed97fe6b05e88dd8fb8314c4201da4e62b0717690e810018297fa060a8182b060b0182d060b9600d9652059a57ac681afc182f060d41830060c5e1b17fd639060906997b5ec45f5ffdfd46cd8fd52e18a81096ec0060981827060a01829060a8182b4c45e917e6bd060b59a81833060b8182f7a67fb2356741e95bf060897dc8d86906bc8dc6ac5ef69fa5ac17fc1b057f1a51af7ae7ad3780c874380400608c18240609418260609c182813741cd17f5889ae8182a667060c0182b060b08c9ffd5f5df5ba13bc66711e62341a4c4d873a0761fa5ac12631340fed84804036e1081 0x1001869061a8186b061b0186d061b85f41d901d9a1c8018706addcba919041875061c018717796626af0063210049d97e818634f6863a91b058e1ad08a57e87bd52e18e810cb541805989ce48561064063001863061901865061981867061a01c0a060d1be8186a6a7061c0186b061b1aa89c97d8183f4f26356b12265f71ec6da91898491f8c18386745fc273864a62b05ca9cac5ad8cc9cdb227060e44906d04cc79c2a07b537b479c7eb7ea1e53b5842a90b0548c182806099efa590c42410b7420805df449940fcb758072ffb6281c5d843a07613a4ac1))))))

theorem ok : empty (outer blk 35 500 36 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 500 36 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hmem
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert p0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert p1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert p2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert p3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert p4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert p5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert p6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert p7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert p8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert p9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert p10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert p11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v1930]
      cases h 1 2 4 <;> cases h 7 8 10 <;> decide
    · revert p12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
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
