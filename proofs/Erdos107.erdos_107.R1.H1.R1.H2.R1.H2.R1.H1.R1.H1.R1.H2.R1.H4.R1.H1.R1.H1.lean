import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,true)],[(294,true)],[(1400,true)],[(837,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1003983a43a83ac3b03b43b82a1d4e01243d402a1d8c128c4545860fc0610ba75380418772ea52410657819832dd4e013f2df65ac1002fc38038838c39039439839c032590c10b87538043a1d4e010660ec06700b8763061fb71a8106acba9649040372584100dc64504037190c10a97538042a594a0100d964507710842410065213055b96c42b0421d486010eb9658065d710ac17f25b50ac1fd421090403f59141eb9fd4b07adff5ac10eb753805d6e50a81002942a02a42a82aee1f25ac10b40edcb8806eb259681dcba9090402e9d401421a90b05d6a50a81d942109072eb652c1073001ec1f01f828028828c292590c4241431620b040190c54100987630429c032ea54108754380661d88241dc962090401908441cba97690429029d886010ae0edc978043b726201baedc9a040372e54175a964a042a5d0e0100edcb40428f190c4241ba7c64b06e5f192c1987c64b0429d086010a87438065d318ac1cba8769043aea16010edba880616a59281ba7dc6b0421508601fdc62090725d50a41ebfdc9a043ae5d60101761a71f06023e61d8a410a6b5c964a043ad50e0100eba5407faea4a41ebaf98b04507d010453558d98762905f07cdcba929041ea1daa4ac102df690a8175ba42a043b6dd60100824b30dba921090555e1da486c1cba9209050dd84281861920b040000000f04000007c1000002f04000017c1000007f04000023c1000009f0400002bc100000bf04000033c1a76d92b069d364ac1874962b07661d0a41009876504021d9401000004f0401d884810076420072ea58a4100d96250403258941a7d965a0403259481ba7c96b043b7196010eba758042e9c86010ba74380661d0ca41437621a04150c86010b5431804018c84410063213042a58c601a7d632a0402618dc100dc6370660c84241dc32109069f60ca81ba9c32b061d2a4ac10ba8758072eb662c1ba8c96b06ebb722810edcb58043fb72e010a862180721b64ac1b5c864a0619364ac1864932b043b619601f93210907b63e4ec1 0x10068468869069869c6a06a46a829dc0bd0e50087530044a86c04b02f45804c06cc2ea14e010eb0ec0ef0621be54588025909010a96438044cc019084c10ba1611b4dcba769044cc3b72de010f813ccb87629044f77190ca41feb8769041cffae9da410eba838041b6e97192c1cb75429044e8497f7258a41547621a060e9506810eb8318043a6e31d4e81ebfdc7a0771d50a41005ac5b85c05c45cc1c85ec3d85f82c0298a536421a072e590a410bc0b00c2b01dbf7190a411300059c5a85ac5b05b45b85bc5c01b41b821d4ca010a20aa0c87538045d43c428aa1f25ac10e10ac0e317c0edca88043841b82c02a594e0106000ba650041fc0372e8410e01330b00065323041ac014c84c10096321045f1406206e06b0ed96580721f65ac156df6596810fedc8805d6e99281fedba9907fb64ca41642a90b0590ea4ac10edb658043b6dce01cbad93b0419002e9cc0106673a921a05ced88681432db64ac1b64d92b0432d90e01004a84b44b84bc4c04c44c84cde0eba538043e83fae9601138402cc2d1fcbad96b054dd88681065403e42ecc06200a7532061daa52c10a96218054ea486810b839d136dc92109041d908601ed92109044d0d3b2ebb66c139100fecb40535565c00ff121122123124125703b4021d4d01087531805812a00cba93042902942dd88601dcba969043a82b1800a965205d52a4ac1dc9642907f6590a41d964209069f259681ebafd9b072ebf66c1315420a043ae9960100fecb60421cc4201dcba62907b2bf66c173a621a043b29ce01) (cond (Nat.blt j 3) 0x1008d88dc8e48e88ec8f88fc7f84f47809987842af2e61da410eb98580441fd1800c840c10853108049c5d0bb008e08e9d658ca810652720b926f008c88cc8d08d88e05e48fc6e802e5c941b97c32b0440b626c26f27500dc63506e718ca81008a88ac8b48bc1d90c6010076432046c88e06cf710c42411b71beb97c43b042a5cc601317420a072e5d0a410088888c1c089489889c8a429c481c75a0721ac2321ad879642a044ac6c41d81cc6e45fd4dd90a812317c1802a1c86011bf1e11e007506300a9852041801bc1d83aea060106316716816c00a9812050b8c975a06e5f10ac11e30620a97518045c05bc1886b0787f7190e4107643280616590e810853218048d801cc8441f4321090771bd0ec175c631a043b71d60198c731a0771fd0ec1007c47d47d92759643a044f88550c281dc643090401e91ea1eb5c7b07b47b87c07c47c83bc3c02904945cc7e43c45d01d950e011741a81781340680e60b96218061e588681632ea5824112d0ef547d9d52582c117c1620eba8280590a9721804021c8401321540b046883ae08601087321806ea771ac1069454581bca062759642a06e3190a81739642a044b04944a9763ae7f5ac113012fc97d42b040372a54117f075a8c652a07f7195241006d06d400000fc11b61b81ba1bb1bc0b10098750044f07884f44f83e82f3faea5a41859621a04025d88c1754962b072e5d52410097643044a829c5c42b43a05b1800eba840402a60c810eb8518060e588681b85c64b059dc6420905f0b90bc739621a043ae5ce01b8c973a045af725d5241 (cond (Nat.blt j 4) 0x100aecaf0af8b80b88b8cb91d65886810f21b82642ea2660b87518041b078c4a44ac4b08dc6d09fae1f192c10054316044c401508401228125009754504298498bdc4b4bd04ac1989d49cc02b42b52b72b92bb0ec1b223e2e423f067ecba9690448c98c494d1b70a9752804b8c6b42a5086010f00097521072ea54a4100a975004ba09a09ad606008bb08d89949a49b49dc9d89d002ad2ae2b02b22b42b606109543180403b725010edc958048f4aec388ae88d6617192c1cba95490499068eea7192c107300a9850043b6616010a95318042a50c60126495c643a0498802590d410a30a168498b8c21d086012bf007432107661cca410a8731804c5d882810edc948041a098c98650f18ac1009f09f8a80a885dcaa4c1a3bac975a04ba1dfec9429049949903ad4c601b5c974a06d7250e81749632a050e5886812b40a7431804ac1d0e58ac1009bc9c09c89d09d89e13605b47e49ff2ea58e411781fe0e02be22527f2ac085431804ab616a5d281b5c984a048b08aeea3192c106c0a84318061e58ca81843962b04aa4a98026626726a26d26f1b10e10ff07e987642907fb190a41c64d32b04e00ec9650440eb2a12a443f4c842414b593f4ec1488a42a0023f260262264266879643a041cf7261da411e726d0ec9758043b2616011eb0b0066501941d908201247c40190c841dc97429049e9507b53725cca41 0x100cd0cd4cdcce0ce4ce8ceccf0cf49fc1c8336423c2bf146dcd9c6e47b441b80a41bd3731873753760e820ddc92f7284a4b37c36530a9cd2fc0f838f0f4411493515597608dd9684d8bd1b2f570033333433633733833933a33b33c16b07100c964204d888e8af459c6d4d946dc02a591010a1689f06e84e80365900136f0043216042a50ca0136f3700e200d943504dc25b18ca812efd932109044821da4cac137233bb96c32b049f216e592812f00ecc96d32b07b4c842410e6c96ed3b0725bf4ec100eca95043fb26201ebfc98a043b2a160100fedc4043ae1d601fed9429048803b2e1601b87c32b043f4aef72a1da412bbebfdcaa0402f82f92fb2fc2fd2fe2ff32032100dc9650661f71ac11793262a12a206c2a92aa2ab07217b3290e2c98762904ab43aa596012aa2a50edb98804cb69fb71a812b60fea758043b6e96012b200feba404abc49c02a1d5011e90a853180402150d0127ec985429043a9d4601eafdc9a0429508601a5b964a065d7086c1fdc210906e5b70ac100b8cb90b98ba0ba8bac784bc4bcc7b49ec026188c13341049aa3b71a812a30ea875804a8002bf2e02e22e42e62e72e81bd0f72692ef07236ea725ac126e1331301e22ef1b90fd202f46fc92300f812e3c1e506043912f827827b2ea6c1981c1574b0543108042b0bec1b09ee16a50e8127c27d))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x403a83ab0e30633b508c90dbc03a43a53a73ac2333750b000edcb204c84a9c8affb258a410a500ec98407aff722810ec875807721d8a4100df4df8e80e84e88e90e94ef8c86a42c1fd9876904eacfa0eb8f9cef8800d9635041c0e0b872180772e1da4107d27bd96fe3b0765b8cac1fe321090403743773783792b5a87d96b07176592812380cb7218043b6a16010fedc5804321c860123887a932a04d94f96df68ca81edaf93b04036a36b3713a7008764704021d90c11610064325047b03a03a5d0ea4ac1c5da74a07b69cca4100d8cd90d98da0da8db0bd8bdc5eca0a137306f2ff23e3760829c4c8e841e0c84c98c8cc90036236336536636736936a36b242802e0bd4bd8dc8bb8794dd49941b8bf879c798be003b72d812f23720e237b3792e70f530c907b8c881c8c84c9458e61f0cac10edc93807261d8e410b60b200c9631044c8e94df02fc2e438038401d8c481c96310904033a33b33d33f3613623631720782e436a2e52e636d1261be2f024720190bb4bb8bbc198dd0bc8bac8d4bf81a01aee5f71ac1322feb9629041c802950d010a5431804294c42012bb 0x100fe4ff83ef6e1cca41b87dc3b050ec5d50c803f23f54223b23b30f90fa00fc4fc8fd0fd8fe0fe4fe81b44bc8a4ffd084df4e88bb10910a49d4e9c706f46136f2f53bd36e060431790bcde50b41969f2592810630eca758050ec32a1d601ecaf98b050efe618824143e00facfb0fb8fc0fc4fc8fccfd0ef04a488cfecddcdf0bd0b98ff8da8dacefb72ea4e4141088e80dad090bec1c10dd0d9d58e32b110a018032dd0e012afb7d964a04ac0f80ac803e73e83ea3ec3ed3ee3ef3f017b4261f65ac12692ef3f73f63713725c1d50cc9ac4a4d94c59807843237c3a93670bf2ac2b000a87650580690edb8580459508ee1f65ac11650cb875804ccb8d96b04321cc6010b862180459218aa42c100ef4ef8f80f88f8cf90f94f9bf658824123f06236d2e53ed3ec3673681612614293f40ff33b00dcba304b0ba7318050988f8dc0cecd36213b0874318045b43150c60124dec2c4a70fdc4ea1cea4ac10b8731805f0bb34ae4e0683c1b403b53b63b83b93ba3bc3bd3be0f91a40b5310804314c420123636464f8ccf8fc43a002d50d012373ea0f500cb96304fb6172592810a937c0edc85804ffcff0fee1ea5928112f0b8743804021d0d010c874380542e12710b00fcb85804ef8ab7fb658a412ab6f2ffb6a8127ac5da73a07b69d0a41) (cond (Nat.blt j 8) 0x1010b10b50bd0c10c7aff66281350eceda61f50ac136d1f63a000eb984044d325bf52c1dc6fd4b04fbc7ac49c042642742942a42b42c42d0ac2eb436baed98a04ccf65bf52c136c43e322cba764904c90de4de0edb65bf12c1987c42b07f108424100ffd08108909109909d0a0f23742f3273ab0e60bd07b13d1e32fa4322a23b52a41431631ee07d37d43d1343233e207e2ae07f0a10fd120391acef491684391223b93bc0a0dc874290403fd3fe4204214224244254263ee2350cd0bb13b42d3a83a93ae2f81611ec06b110c0a810cb72e58a413ef2a243a1313b22a12fc0f543643832d0a246946806f07017d0710a53321210732ee2ff0740ae07507607700fecff0ff8ffd08108908d090b0e20b907713942b3233a71bf00dc96304aa4ea03d0ead0ac5fd0b49f49f8ec09fce886b839418cef4a9c02ea140108fb09fd0cc180ca81fd199194806c0fa0610f70782fd2fc0710ab32e0720b043843a0f443c0f500fecff0ff4ffd0810841d8ec0dd90a0c80bf1542b0770f60780f907a1d1907e85f2ebb262814313b13b40c3e83dc1e3721cca411784354371b64390f3 (cond (Nat.blt j 9) 0x4047647947a47b47c47d47e2ec2ae0784a64211793b93e43be28e84f8cdd0ea8f98fa10dd33772773fa150e8f80f94f9cc38fa4bb822a0749fd0f8047847947a47b47c301dd295080ef4dccf98fa102a14b64b72a3d432109052dc5a725b50ec143b2a2011c91d51d91dd1e51e92b03fae9e012f64a170fd0aa41cd0c72ea50241cba943904eb90c0b9402590cc14263ec171430cb87649049b89deea7712c13bbba6c42b040310c94185a621a06ea710ec12e075a932a06e1710ec1321940b049c4046446546746846946a46d27c06647436c3efed9642904dc0e98eac8bcd98fe0fd8ab4db848cf845bcddc5c494234242fb964dc2b065930cac1cba642904ecd0a03b729e0117b2f8423479ca7532904030c84c147c2691616990e81010f10f90fd18118518918d19064a774c80fb11b11ac8f5636c475645233dc96439076590ca413ec4780fa4a1964dc3b04043743843a43c43d43e43f1cda193e846800a875205191198f876590c64146f3782374c5d843362ed3623a83e83fdc98642904bb42a190e01173010d50d90e10e940fd965804dfced4613487b942a06e1f10ac137eb9edc4a06e5b712c13a0 0x10138138d39139539d3a13a47d616e90e810e74efdcba429047c4ff4fa118ceec88d287650c42412ab4fc45184ef8029908413ea0ba621804ed404ba4bd4be4bf4e04e12e8943210904df8fe51a93a8d805a53a5087a943a06e9f65ac12e44370f84f20cb7318044ecdf0df8e83b67d0ec14adb7d943a045a7fb65024106fa7d932a043b69d601edaf43b0404af4b04b24b34b44b64b73fdfd96439044d10b12f90c93ecfb4ee13e8eaceb0ae00250c94138c24ec06c82d47c8ae53b8aed3c05012b12bd2c12c52cd2d0b912f130b30ae5060733b93f443d15142a00cba85046c0fa8cc53dcd3a82b52ac21d6a50e811ef4e42b63bb4eb2b84edd96f43b0404a84a94ab4ac4ad4ae4af4b012600c9645052dd1e0f98ec4ea90e12e0fd0e947f7b661da4132c3f60ad06d4f33f8d96e42b053c4e88abc9b0e9b7250ca41dc9420907f908424142587a942a0765bf92c13be1283b22a11290f700ba85204790aad38390c842414e1d96e43b04047f3a007e10317e0a3fed9649044ec4011f51fc7c024aa42537d13a42f3f80c047947a47c1a542342c2eb0f6011e11e51ed1f11f51f91fd0a41e8cf52a108cf80dd8990699e43843a0d0b3faea52413a83a43ec3743783ed074)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x1013fd48148948d49149949d4a14f91f44f84e84f54bd3c11fc4d85951955b14c06911815ac6bc213c3e93e73e51b21b31f53ef1804fe52152252352552600b8754053b94b54b8fdd1f44d058e16e992811a164a932a055cc7c4fad587ba32a0531ad3e03e21b03e41af4f275ba32a0404f84fb4fc4fd4fe5205214260b646633006d00964230508949cffd0a0fe83b259601cba9429053a04b14bd0a4fe43802bdd4ea4ac106b42c27e3b11f5ba6c94b0479c7a54c8bfc2ec2e004f24f54f64f74f84f94fa37747013132a5224e34313fc0684714a33fd43f53e3784623ef4642f346e091801911d908d1d54b004f14f24f44f54f64f74f84f912c3b646f13037652153e4e243712f4714301373eb53d5224324733ee1a10ecb758051fc2e990a0130688ed4edcee539c4b1394a2e726dfed943906df650a81f942109050864c2c1edaf94b07fb64c2410eda6580699364ec1013993a53ad3b02d92dd3d90944b0f8d1bcbc0d00a432504bc460139139d3a13a53ac190f853d08c8f9c02a1c8c100a7421061ee90a8113f4664653e2262184d0707f3bb 0x4056e5715735745755765774ec1ad07957e4f953f5614ad4784b400ecb91053b13f91e12e91ac03fae54142c5a44bc4be0e25b84693a446707b2bc46d581d51992b42c81948f8010c84410b00ae583b424f243833a0702a0015b55bd5c15c4e882fd0bd4ed6a15e91946893a51913a94f46c02e990e01435004320304a43226c43620dd0cdd90754e9560102ccbb4d94025880c1b74d92b044002c90c6482c1fed920906dcf64ac10159616d90e810a2591890d4053f5605625635645655665671f14270fedc98056bc4b8594be91945e800c8414156dc8d965a050d91992ecd98cd2192a4ac10c8531804280ef82e190e01853a92b041f7fa590a411771c1e8207834c0ca18b014d94dd4e54ed4f14f54f88ed2d05d403659481fe98769055932eba62c152442d4b352617917157f57142e1703fd1e53fb0fed65804fe06a15f4d30ffcff8e4040c53218045fc01d4c8c132d17a171014cf17590e81d64e92b07fa48424143a921a071761ce8187ba43a04052852952b52d5305312bc1714a61671631662e45384fb16e575320422574286d8fd61ee9928130036e14811633f01b80fed85807176a1281d87e96b0610ea4ac10d84318040361d101) (cond (Nat.blt j 13) 0x405e74ac2785ba2770178578979179579d7a17a57a86b18b58847f12987c43ad7bd7c58bd8b8026191c153f6325786306312f12e4ba8d94b04ddc55705f75f962e5af5fe6190e41984fd3b0546315fcc86d32b04df005bb5bc5bd5be5bf5e15e25e35e42b2876942b056acb9969661d90e412fd5f95f047e1a95e85e957162962a56c5a95f25386272eab5c764a0403fb65c12bb5f16295efba7d94b04d9865f50093213042a92dd3c76d92b0533e506600c87500530780dc86580405b15b25b45b75b926b5ee5a24761b81e13792696225e82261d8ca416245e90a7631804f631920b07b63e5ac106b30b016b16b56bd6c16c56c96cd6d16d590e486c127df964329054c5d5e10b51e546f5b85ba5354ac00f986505499789d98643290549caadd341f47a8021d89c19872109056811cc71715f25f357653e5f647e5e02b75beba7d92b054d94e9c8681876d92b047c03b61d6011f1517d8037218410168168d69569d6a16a46f10f48b95d06c13f4299086015af5ed06543d4a85bd0db875804a84289388036ea1011f1eb8f96b0402e1d4014765e61bd0630b742180548479c7a07a402a188c1ca6d92b06d72992815e74b80fcb7580429f2fb6a28100c54340769ba4ac1b7da64a055a90f08932ffb6281c5d864a0761ba4ac1 (cond (Nat.blt j 14) 0x10189189589d8a58ad8b18d07e94d57d91e96d57918f07bd8f8062362462662962b3bf63a0b663163363c5a05429d90e0163a0c7b59b98f19c17c87c3e6190a410188188588d89189589989d8a14f48f0ab93955a4c8c490da1590ef04a98c19b92f4fe4fe04b11d92f89d17bf29f65ac166a5f30e54fa0e723f0a466f670f9642090545d082810b8510804926932d729ce81313f43c616a486814ecb5ca43a04aa8990037290c1feda429061e990e8100a64230405f45f75f95fa5fb5fc3f14f12303bb2332f753862423f4795b413d3750aa46a3a31380b15a862700dc943057bc9982e48f45b55e95842ec3918a92e08cc2d4c860162b662663b5c643a042bf19364ac1017bd7c97d17d57d97dd7e0dbd1d02897fce895b13e81c8bc83cc1d4190ccc8e0f22b5af0734651d6f978c2d58809dc506607423100b8644048c42e10c6013720ec23823736f5aa00a87470405eb5ec5ee5ef5f05f15f25f462a06616007e36b2272795fb57662d0f6639ebfda8a041f91801fffaea42415b8feba939049b56f09f13c5981400f9635042f3adfe5ac106b0eb72180489e1a98ca81da6f93b043f0227563407452407506e073 0x4066b66c66e66f6736ba63b0e55af67967b1470e662b56c46c4755e1c86d42b0434774783ee987f43b04066866966a66b66c66e6706716a7077f987649059d59d8adad7218e816ba2fe0660bf986fd4b040261d1415650076434056e661084241540210c941863942b06d7210e812c5d0032618410adb5c963a04037210c1963d42b054832f65968153c6ab863d92b07b63e52c16af018dd8e98ed8f18f98fc9ccb946b03a82e84ed5ed99da942f42ecce81b92b47841bd8981c14d18ae1daa4ec143753753f6675b82be1b60094213045a84aa1e990a8100f964507aebe52c1da6f94b045a81b02d89cc1b472e36a25720bc0e10e30b8642806192a4ec14391760ff07632180717618e81863a92b0406301624f5620018a98b58b98bd8c18c58c98cc2f55e18e94c969d5c8cb44b95b94d465ea4e74a04e81b45f90635275fe63b5252b20b85318046a4af56b54a94dc79d4b14b55843b299601329dca64290616a58e811eb2ad1ee2fc665018958998a18a58a98ad8b18b47c19c44c15cc2e18d56c02e56895b42e8ca14c03c83cd4a4c9c6ac25332ab22163f53963d5b606c5a90a71333af))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x101ad5ad9ae1ae5af1af41d04bd0ac02e9d4815bd6e55af6e26e44b423a2bb36261c8003fb6dc17210fdb75804ab76d94b04ed6ddbb52c1fed4219041a4f1ff1e21fd064879432a0618a502c1064282801b82a18c6010672f90bb43117d2f3a7d963a069cf64ac10fd16801aa5aa9ac1ac51c12a920674b31236b76ba192a41f02e08bd5bccac1a41ac1b8406a064060c86ed4b07fb50824101aa1aa9ab8ea81c86edad56a01bdbf721b652c106006d01a95aa12c52c87b1afcbbcbac7c1c107d29f650e811f123f1f201a89a8da91a95a99aa5aa83a88d4ce9ac1ac5ac968cb1b57d8cc185ae9af4397b6be62c11f1a7d942a046d46da9f610a810686f61b7864d93b04067d67e6a06a26a36a46a51a86ab6ad6280be5e55fc5a85ea5ed5ef07407b2b85621305fa1311320672686e96ea6eb6ed6ee6ef158d4eb824d9b4380067c67d67e67f6a06a16a26a36a46b33f200fed9304395895aadad17e8ef95d16997a0aac1c97ac4b8025d91c10615ec5f76320646e66e80a8642804cc5acd6b55c5ac58a838001d9090137c0e0876d94b042943883d86943e42990ca0197421090541aa6b253a742a05dc6d842a05db610a81b5c621a043b5d96010edb51807b5fe52c1b5d743a041f1ab86d42fe1da50ec1 0x101bf1bf5bfdc81c991c9a99ca9cb06e97f95b8dd0c8dcd2192482c1864921b054dd906813661b6077360317640a0406f76f86f96fa6fb6fc6fd6fe6ff3325bc72e07b007653205a81c91c991b1cbc4dd9d50e5d91d8d9dd7bd88598dda1d999d1d9dd959985c19cdc0641bb1717419459149c1f8eb81f43fadd6010ba5218041cd93eb13b6bf3f807412226422d07d13607ea76d94b0418f1db652c11710ba7658044f052260b007d0baa5d842a041f83b694e0107c0b4a6d842a041f48d01f8607f0a00790a172b0a20fd72f2361600a301bb5bb9bc1bc5bc9bcdbd1bd5bd97b96902a1086016a95f56766fa6fc561d987649044c89947dd9a81bd7a1791cdcb9dce9ce5cf45945b7fb610a410afba6c84b048be61d08241244e5285cb56a80298c90119c983d9c911de9b610e81b5c743a0610e486c15e6c74d92b0406e673a72973ba6d832a0400c7631806d71d8e81316420a04ca806bc6bd6bf6e16e26e36e466d5e56ed5b72aa5a136a72e1e06ea6ec6f44be16263b4bc06000fedb50495b400edba204900dba930455ba24ef50a49a89affb6a524106d22830b0043213042a81e0c639421a041e8c8d0ecbf4c) (cond (Nat.blt j 18) 0x101cb5cc1cc5ccdcd1cd5ad0be468cbd05ddcf4de97c98bc8882c5ab1d941cd8999a81d1de46a5dec6a9dfdf1ab1ac1bfa5d864a04072b72c72e72f73173373437a4226fc4374ab3e51a227e73973bb5ca74a05dedaf58dd7bdaa5d842b97d588dd8c68ddf86a85f86a46a07a18b06811b85f45f04b17a179ddd9de1de41ff21b64ec101cb1cbdcc5da46f9de81f5da1df321bb4ec142216c01c99c9dca1ca5ca9cadcb5cb9cbd3896adcd1cd85fddf11a5d94fe05c9df9d9dd998a1da5dec5805f82989d9cd5db45bddf45cdaddcf9d85dfddbc072572672872972b72c2f34e15aa73c47b7337354fd4fe0e373e1331bb12473d761dc8642904492619082410a3273104cd2c02f84d07858947801d8c4201863921b04072712f1f1157ecdb4236707e1bd1be07701bfdc81c89c8dc95ca13f0edd1d5cb5cbdcacddcc9a9f6592814e522842212c0086425045dc5e14a9cf05d83f13d5cd5ccd8edca06ec6dc6e9289bb9db52a82 (cond (Nat.blt j 19) 0x4076176376576676777e3f81e44a676e6665e3256a18ac037248c11e71e674a621a042e1d0601007431005e94e94784e90813f2f23ebfeda9690466373ac1e876e0bd0a80a701ce1cedcf1cf5cf9cfdd81d85afcc906b8032e15011bd67476763f5255fc1396a06396b4ca9d92b05dd42e91f988dca8fc06b6590c82410a36307735ba0a43a23a93a413b7a01bf1bc1be1e466eedaf96b04dfcf94df8bb145cc828113801cc9ccdcd1cd5cd9cddce1ce5ce9cecbf59b9df836a1d6010b536c5f632173f76177e77f6796b07a17a27a362f62a0771ab0787a01ac1f65f76d6d88ed0d45fceccd4b156277630a7701a84f95f55fc1a90b12a11a209ae069d8cc306173b62c37e3a07a57a401cddce51d1dc1e89e91e8c7b868c294801cbdcc9cd5cd9cddce0a892bdd982cdcfd7d09e5da1ab92959b1b806856e02e950e0162777a6e877d77c7a010247276e1a17a21ec7a1 0x4066b22e1a206c01e899fd5fcacdc806b4ad4ae869869c07a17a47be4623e82e62e501df1df5dfde81e8de91e94791b818e93f0195ef1fc01ced72a12811fb45ee84feda9090593ff76e7ab422610b9fc86d10c07b87e61f68ca8101de1deddf1df5dfde81e850a4ac5ee5ee8cadad5381ea00190c4c13297b785a942a061698ca8100da63305ee9ef1ef9da087a560ff0367585a642a04aa444274692ad01dc9dd5dddde5de92952e9e899e9d7667a33faa64d92b047ec7e8ca45d9263c425cba930905d698868150afd90a4c2c151db45c8077122b66f227517620a045c45cc076b76e7707717727737744255334eb4af7ab3a71ee4b34e177bdc96329053f5e859a1e8d8bb2ea4ca4163413b7bd1e91e0546f47a0630fe8a8889ca8c7cca643920b046eca85a631a04d16c517430a061d364ec101d91d9dda9daddb1db7fb6a4e41feda9290403b6a54124e4a57a13fb52977126062e4b763f5e61756253b962c37f3683a02657781e777a5ea4f87ad67e37d3ef5fe1335ff1741633a17b172d607ad384d0e51329b64ec10ae1fe0af1b31ef74a631a0479857aa))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x407e17e47e57e67e87f127773045ed5fc91a56bd6ecde86b11d4df4dc9af81957ac07e07e162e7e37e47e57e77e852872467e7f06e8479065768643a042190ca010864318056d90c5846e2f65e00d6ac184db8ba72a7712c13782235b67ed37546447001eedef9f81f89f8c51794ee0a55314337eb6e30a61ae6f81bd3e27ee7afa63d92b05cddfadad51886c8dfc6d4a8c7a4780c263ca6d94b04dc5bc92f46f9090ce508cda829d8ca502c101eddee1ee9eedef1ef5ae49d54b50bc5d56bdf9cef9fb9fc0036a49c100ed92507fb484241874921b04036884c1206a8ddc61e26fc0dacdc845faea710ac11f806501ecded4ae86a9f80af2d7298e814f4a63d21b042b49ac07b07b21bc3fa1a57bd853942b049a4ae13c400b3853a21b05906482c10b85308054dd0428101e99ea9eb5eb81b8d0ef5b057f16457e6e33e232c6ea0656a428fe86a1de9fc5edda850b8c98962b26c22d2036190e0119bc3fb590a411b52626a623e27a00eda650403b619412312211ae1ac87da43a04fb14999ccfb869c07a07a77a81b07746e41af67b2713ed3ea57d3eb 0x101fddfe9ff1ff5ff9ffc182043372253f73b37d0609dd81dd85edbc04f44f84fce060d92bc56f4081f82d9facaf4182847f37707a01fd9fe5fedff1ff5ff929c6d03989f0df018265711e97331bd1f873e77476311d99332f56c3fd060b5acc5e9dcc182f1641655c1802853e8036a19817002a190c1061a57d488dc06601fcdfd1fd9fddfe1fe5fe9fedbf95a438d1ac18236fb3fa7b32ff3a523a1a86ee1e61eb4e33a4605dc4e5ed44ec4f1290cb15b87b81a0889c1f90cac4ab429c2a07e21650868176106201fc5fc98fdfd1fd9fe1fe5fe98060cc2e150e0152377a06081be0188182f7a00bb0ba5f35a500b853205ac18e4037299412777270b23a61f30bc43843976b4773630608c183f0feb85805bad5fae1fb5ac17345f7675fed6439054d0443353057a01fa9fb5fbdfc9fe9ea8426d28037191c126dba9d64b05b957c86981b007e76357ea7ec7ed7ee7ef5bf0964318049a4ba9fdb6a1d92416e272d7a5377724732269060d9cd44b42e14860112d4755e70043215061650ca81) (cond (Nat.blt j 23) 0x400608c1826060a01829060a8182b3276e87607f4060cdda4183b6fe7a37f676272d6fd7a276472072e7216a72bb6e35fb5fc1a7090ec5a45c55cdc9149dbbdea1bc4b8d8bd7c8bd0cc05c05c8afcdb98816a0af4af8b8400608818250609c1828060a4182a6a7326060c9dfdd85cb1e85bfdcb5dbd88ddc9dd1df8cc80060841824060981827060a018290618c80f0060c4187143876072b7a01ec6fe72c76e7717736e4098ac2957a5df9c88cc5df400608018210608c18240609418260609c18282683f01a40ef1c183026a4ae061c1e810dd199fc5295ca418317614b0fe964390422a54c41529d2cc8f8187701ff81821060881823060901825060981827322060fc182e77b73d72877d72976b76e7706e164321090429d6c4bfdbf8cb5de407fc06090a89032db87e96b04a9d0e807fa7fb7fd7fe7ff06080182106089afc0259518117d0e8060c1ad81827060a55c84fc59dcd90d529dee5addd85eec3faea2017237656f61607ac7681bf7767752fc27e5459c18311fa6422603ab1ea3aa0b04ef060a5280de02a4186e6f932e (cond (Nat.blt j 24) 0x1001832060d41836060dc1839060e9be818a306189be018237b24690618d39539845280087526052d9c8616e8ca8100182f060c81833060d01835060d81837060e0186e3336f706280183f7ac6f506080182276e7ae72c3ff2f47290fc875805ba9ca432150e012f400fcb84072ebfa6c13306f86232ec36c29cb0c84c80800182d060bc1830060c41832060cc3e4fe86b8183a7b627417856d7a97356ea0feb658049401868061e5fe9ff1c8dcc9da844e36f66ae2f36f217876972408cb94f96f57e1ec00060a0182b060b4182f060c01831711912d9fe4183839cc5ea1fedc8919dda51a11a91acd36efeda62904ad8ab90fd6a4186556b5ac472471001826060a4182a060ac182c060b4182e6eb7f74624b4060d9cbc18377a67f976546c7307677237736aa7761aa77816c08ab118ccdd1911952b9198e98bb94a8bb1c9d2d8ac9eaccedea07f00060941828060a4182a060ac182c060b4182e3296ea3f5762060d5ec5dac9bc183d7a57f843c76472f6ff7661f07227727236a92bd1f87751a96e977716b0dcadcb1d8dd95cc5bc1bd5bb1e85c99bd1bc5ce1cedbd9be1bddc9cbead93a4ac16f86fa 0x10018600618c18650619c1868062c41870060c5dfc187173d4e80fb875804400183e060fc18610618c1866429062a818af061b83ee9d601062a833b800183c060fc186006185ea818ad061b1dedff0ef1f81cf4feaebfb668100fba84040060e4183c060f4183e060fc186006185ed82061a5edd4f92c1e9d5f1ee0182a77873c76b7a67ea3f77a96bf73a7ab7bd7bc77763a3ab001838060ec183c060f4183e060fc1860061846f0186857b7b77631274e63dc8018a96fe060a4182b46f777761061a5cd5de5be11d13acee088d01c1b0af85061dc8acb8c8b4e0c247719e32d224739322001837060e8183b060f0183e060fd3a418a80619c182a4e035decb9d1dd1e4bfcbf5ce18e088ccb0c9cba48ac0060d81839060e8183b060f4183e4f04e80629c18660609ded8182930bf0c81c47577a2e647673147826947909ef92908a8ba0cacab00060f91f89a4cc8cd00060d01837060e01839060ec183c060f418754e66fc062951c018646fa06095ed11addcdcf418651ff7317754e71332bf4e828a80ca6e1fa4ac14722e34734754762e50b763d7bb47c2e4225))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x1001876061e4187b061f4187e061a9cccde9ee87f018a67715b926e00da962044d418e010a913899c9380d98cfb6a1cca41525014e05c92f8ef0edc0061d41876061dc187873006289de96d418a9095cdea842362a20c2fc5180061d01875061d8187726c06285de658f486c10bd43577b26a2697a80fecb58043fb1960127ec64ed2b040061b0186f061c41872061cc1874061d5fa418ab66554a061f1dd1fe1fa818a87ba3f25af7eb060f4183f7ab76f7777b95712def11d1ef95fc577a77b7a42652664313242776af6787a309dcdea9df1de1dfde89e99e940061c9d998e8de11f7729d0a41dca7329059992c00061b1da5fb0ef1fad6b5e999d19a400619c1868061a8186b061b0186d061b8186f062a19d4dc8037258017a3061d9db8187e5a97b3062a5ed93b5ee14f14f41877062841f5f8df90547d4203beec9f43b05df69f24ca81476001863061981867061a01869061a8186b565062d0c061cc18347a276d7b17e27f47b0061edecc67b576011f803fb2e201765291a9083b6590e4176266b7e53b57e45a677f66266d0628818a43e43e5 0x404e5ec9fd4b0538920018af062c018b3062d818f043c062f489261b50ec10018ad062b818b0062c418b2062d018b6063fd0cc18bb062f4c9dec261f4cac1d986439051dd1ccc063ac18ea5a166b2ec00a86440598822ee712f894bc0670018b0063ec18ea1fe063f403fb4cc11a286c932a06ebfb22811400629418a6062a018a9062a818ab062b018ad062b9f88ec018c1b9fcc8a418b57ad42b061957a018bd7a80ae7f27f57f7251b46063915ed5f018b606380fe10e05060a5e9a5934cac157f664ba9ed3b054dd4ac1820062ec9fd3b05ee9f4b443c0018a10629018a50629818a7062a018a9062a8eb1ef818b17a95e4062e50cdfb9dfc18bc77e5f14217f17265297f37247fe06a15ffc1811a659364ec14b77b8062fd5d90e92ca9f250a81fec9439040061f4187e0628018a10628818a406295a9c199fac885b7ba73a062b508c183d062d5e802988ec377e06084b9018ae73b5c9c127e152567e3fd2ac7bcba9ed4b0418ec1ee26226000187b061f8187f0628018a20628c8e5a959cd9d0191fa47fd97387b8062ad98d085ce4183b5be062cc18bd77e0a47791d013b37f7bf4ef7aa3a57a93a7246061b818eb061deea7b4ac10e73342e593486c1943d21b048f0f8538c6809c13949cd7f54a76a1d8a41) (cond (Nat.blt j 28) 0x10018bd062f818e00638818e30639018e50639864ed063f018eb063b41869620060f1eec1873069060f9ed9d814d5d89f805f4fb845f0064a5394192b4b95e2064bc18af060eadf259281d98620904d898f418e852f063e57fd9814998f80062e818bd062fc18e10638818e37f70c18f9063a9f881865061997f54a9ee1cf8187052d73d73f63b63c081837060e16fc18ab7605b37f866e7b5063e018f60795ef6a9061893ad3b1fc93fc0062e418bc062f818e00638418e23bd0818e97e10ea5fc061f1edd4b15a94b418c19818f75245fd063e58f818a54fe06b7f17765ba0018b8062e418bb062f418be062fc18e0063a17ec18370e023c0a10766317b143e0641780c965180431ed4b30648c3cded15a0f8dfd9c6322fe060d418343bb7fb7b22af2b20726732ff46926c0ee2aa27d2292310e62bc516420a040062d418b6062e018b9062e818bb062f018bd3e023907e0730638c18e50608d0ec18347b87ae45281fc419210648d2c419270629ccbc1866063993a3661d8e414ab063b01e018ef21af928862a7d98642905ed1ad0894b8b6618ca41060d8182826e08190d26d22b (cond (Nat.blt j 29) 0x10018e8063a418eb063b018ed063b818ef063c018f14418f8061cc187462b7e6061f9daddb42064a4192a064adac16e99f01928531062ad4e018674f8539062d1f848b8193822f062e418684ff061e5fc418f976e0648c8d5fc0fcd7854e95b1fe94fd5c55c09b847eb07a56f060816f95f019344e44fa74295aa019c00639c18ea063b018ed063b818ef063c01926413dc18f7061c8187322d62a061994ddf94187d76a6af2c8d418687ab23617f52008182d061914941865062e018285245e067b064953fc00639818e9063ac18ec063b418ee063bcfa8f4f60fd96480418f50f622b6280619018a87e37be22c22d095cd4e15d94e45b069018b90648d8a41925062c419354ff0018e40639418e7063a018e9063a818eb063b018ed4af5f7064c0d4f4063d08a989c18637687bd22b1b44ff7a94ec521522064c86dc1931064d018b0064901936a5d964a054c82d50c20114cf0186f062b4186a52f33d2624321f41e553a861a04cf8342b33d7e3062f14e9d86810018e10638c18fb1ef062e018e97e17be0018be062fc18e10638c18e40639418e60639c186f063f074ee4f9060895b018ec063b8891ee52a4192a621060f4192c064add89edc1930064b889418aa42852d063e94ac784186642e23e4f3 0x40063c418f2063d018f5063d818f8063e418fa08ed0196206484187d6b54f806389fec18a27ef7750629dddc1926774061fd7ac182f0b47f17767ec5646725f35280b55f00b71d5e85064c01932064d17b57b00063c018f3063d418f7063e419206336490819610638418a17760b35635a27b857f7b6539064b95980063bc18f2063cc18f4063d818f7063e182018ff061ededc196063206381499fb5dcc18a50628019207727757740b20b3060b418af5620b57ea6700648fb6588241061b94d1fdc8edfc0457708192d5e06a2537062c51c15c959418200018ed063c018f2063d018f5063d969dad4186b0b057f7b5063f41879062f9fdc18ad0628c2c42cc2064ac1875064a558958daf018237b314ba11bd59018e053b7bf5665675680018ec063bc18f1063d58c1a814d54d02bc186a57e063f018ac062f418bf7f6671062bd4cd1b958d59568c0063ac18ee063c018f2063cc18f43ef060bc02ea1c4153e063edfa018fa7e5064a15c9588b898b94cd5f95f0193b66f336062f41829531535064a5f9d1a9685b88ad96919adac99b3b658ca410762e457a)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x1001929064a95064d87a5b643a0710f486c1171b64ed2b040064941926064ac1823723065841932061c4294c8601ba5c43b052dc0063fc192006488192306490192640e062cd3ec192f6e3060b018675297fdc96ed2b045ac18732347ff200063f418fe06480192106488192406494192638c0648c183a477064b8192d472062f418651267fb062c41932061c8182a4e47fd08186a28186d064f0186f47a14ac908418615a57f82f52f01b42f85ae1397fe2e926f47d0a20018ff0648019232ee9fb5ac1064ad3e5ff05168190b5886810018f9063f018fd063f81922288064e0192946e062e52a4035909c11018764ac7f900d4213049a45901f003b5894112b12a4780af0018f5063e018fa063f95f81934064957e818b5477060d1fc82b80063d018f7063e018f9063ec50c19353b87f2064911a41929062d03f418a85ee7f4fed320904cfc1c569d5ec19364a14a06fd4a77f0061c418320018f2063d418f6063dc18f8063e418fa0c192208ed4196346c060e9ffd2e4c8018e3060c4183f7f00628c192306188192777806191fc91ac2d418b27ef6fc7f32be47257a57b5f74740ab064cd1fc19354a0 0x1001938064e8193b064f0193e064fc1960068065e470659c18e34ac6f0063a0a6ea060d4462c00c963504197e72b00dc9350599018e9665667001935064dc1938064e4193b065063065d8510fe01964062fd2a5bb418e56e7060c98a58b17d418e763e62e00dc6330418403b58d4160182b66c001931064c81934064d41936064e01939064e81881803064898f41923065cc2062ec1961062f129818af06391e8c9ddee58ed6a419647b46264357267b66f9162065e588c18f46295fc66b060a89e14b49e4197d1f10bb5e2001930064c41933064d018421018ba63c7a20638c1965060c0df189c0064bc1930064c81934064d81937064e0180193f062ed29018785360638818e363b6614bf063832e9d524163d63e00192e064c01931064c81934064d5e7018be064f8193d4a2061c0036590c1061e818744b2060a8182f0b81ec401868065e1cb818274f7398f92f18f14a98ec187608196e6216e5721065d17b418bf4ba4f37364b900192b064b0192e064c81933064d1c68196a061b92c418324f60fa875804197647f318f0182363a241837062f58d818bb6397b37a5064e13ddc89c8d3e018e8a8feb6a0445f5c98742905c95c89ab261f10ec1) (cond (Nat.blt j 33) 0x1001967065a0196a065ac196c065c01e01d99673064e419a6063c419774bc063e9ee4197a063d4197c5bf7eb0619d58c1860dc97629059c1fbdfcd8c18c418ee6326ef753921b040065901965065b01d41cd6063b819b04b94f40819367b65605bc001964065981968065a8196b074072065d01973066bd2e1d94aa53cdd8caa9fa027e717e065d831e017c11acc52780019620658c19650659c1969065a8196b073071516065ccb065c819ae4b776406684aa13c9d8818f62a9726181860061b2ea7b5ac1066c46f85eaea3592c16b02750819a06f86f66fa00196006588196406598196707006e065f5bb8187b060f4196f066ad2d018fd060e9dec186946b2a54ef065ac4066bd2d818f32a653b2a766322736d4af6ec5ac2bd5a673c2fc842960b040064f4193e06580196106588196406594196606e06c3d6d418f118196d066a41860539721667065f1f9959dbd16f01806a83bc4065ec18fb987d64b0590f486c1001963065e9bc9bc36610ca41001938064e4193b064f0193d064fc1960065841a419c197a3fc0669019684ad248065a5ce9ce1bc5ef5c81bad8a81836623093a018ec6fc632562066634 (cond (Nat.blt j 34) 0x100197d065f8197f0668019a10669419a60ae0ac06f0649c19ad4f20662818b9066f01c5fbcf90196e066c97d418fb06095aa4196f067a53dcaa01930062a8187d369061f95e53ed3eb72590241065dc1833061d54b0cc55e829d842013ed00a763404019040012bddc941090599029cc4201873941b0696e1ce81001975065dc197b065f029428c199d062c019a4067813a4ae9118e06694aec19257fa07a06791dd9dd1fe47c435419310819b2064c99066815c17b00065cc1974065d81978065e8197b065f0290288195adc19b3701924067066901927063f419a3066fd3a019b2406b9cdc19232b907962d1a97b22ba7f8ba7d64b04192f7226f4655b97a9c8dbfb25f58ac173bfed620905db1bd40065c81976065dc19780a0318062ac197f066ec18fb4e40622419ae061a019206a167f67e086a98e9fe1ff00065b8196f065c41973065d41976065dc1fc1f5ef17062a8b065f819ba4e3066b48063fc197f061a419ac67d770064b1db9fcda8418f90656a21c186c065e8192bcb987290403ea6101a9feb6a041925a7edc4a0418b57f31e777572d7e506563600b9852045f45f96d1d980065a4196b065b4196f065c019710794418a4065e019b40669c2065ec18637ec7f17f56330669819260649018fb063d818f0634632 0x10019ae066bc19b1066c819b3066d419b6066dc2fc2f42812441938063ac19be064e948c196e0a2064f86dc1962060c419e3064f019e16a8060cd89818ae62106591cbc43018a9063b018fabaed97a065d7592c12290b20019ab066b019ae066bc19b0066c819b40bc0ba07d3ce6ef73f067ac18a9066ec19bc520065ac1fdcc0bc4196d1b45fe2f3064fd7cddbc9ac18ae065b98f25b260a8152c1be0098213042ea086016ad0c19e7067a91b2a358ca810b53f307612563b62f1bc0019a60669c19a9066ac2dc2d4a2419b8064c019b64fb0659819361af7a2064e9db9ca1dc04cd7c46effb58ca41158b819f5731974d63b0400668c19a40669819a7066a019aa0b40b20751c606784192d066cd3e17ec1963077064cc18a6066d86b01826064e97d81937060a1c90193167576b00d9623057dd7d81826064a818b85ef76b23977137d5246a71b662b1b7b8ed97a0419f1b5c973a042ae5cf486c11ec00197e065fc19a10668819a30669819a70af0ad070081928066b93cc193e2e40658069cb9819327f03e5065bc19b35f6066c418fc061f88f84a0182662f4aa36a4a2061ec187f1af0658418ab))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x10019e60679c19e8067a419ea067ac19ed067b819ef0f70f50b806a0696419700648c19f6067dc18217ff065c94ec19a60ba063901976061b0182606094cb019a81ef779060a8298f06591f065e882aeba9d65b0481419350689dfcdfc81937ed6f43b05f81ec97d63b059d1cfa1658ca811ff7e8060d418270619c8fc19a7064b4183c0019e10678819e30679019e6067a019e9067a83c83c02cc1941914067fc3e0196b063f819f1067c9fe94d819a10b5062fc19710619c18203270668c7a81836774060942841978068c4193f065d4258c8601fed654905b97d652a042b0192e064c2e1f18ec106080d0818220609019297be3ec7818260e20019bc066f419bf0678419e30679019e50ed0eb0ae0607cf061843cdd25886810659418f8067adfd81967530065ec2bc18b9008741004196a06180c80197c1e31f57f67fe07a0ba841806eb6a5e81068a01936065b1d9c8d4a807c4192325c84fa1ce5d0a582c197d643a04b7b206489ef018b13ae6236fb73b667067a8d643a06a1358ac10ba831804c61082810019b1066c819b4066d819b8066e419ba0e20e0554119ac19ef0e8064ec18ee06784193d526065c418af060d81961060dcbdc19731ba7f5071065a01a21064bc196522e063f325f592c115be418fc731062ae5d358ac1060064dd7f018e540182b (cond (Nat.blt j 37) 0x40067e019f9067ec19fd067fc4a449c1f01ec1ac187d064d41a28060cd5b419b8063d8187e33e066e88841834060f02e01a682750658ea1f592c14277786640610630650660640a877c0087310040067d419f6067e019fa067f019fd067f849849039c1e41e01a018f0539621a044ada065f819310689019a0569066d03a018f2063e819a4061e8ce819b61fd060c018380b4741960065c8af018670e7061d6e3254e810b83218041874141837061dc9bc19b7064f4285ceddcdca85d64b041924182e0c420183a741a040067b819ef067c019f1067cc19f5067d819f70ff0fd0720710610658019fe067fc18290609d58c19ae063b0193e060b8cd019b01f70ae06733640ada0e9d4a810eda83806a3594a810019ea067ac19ec067b419ee067bc19f1067c819f30fb0f90bc06e06d741a2c7f8065d019fa067ec18250608c197653f066a82f818e8065e8182a330066b07cc18260aa0633323072b2181919edd95fd420639418a5064d8182b0609c0067a419ea067ac19ec067b419ee067c019f1067c83e83e02ec1b41b1c063c0f841973067e419fa060894f819a90bd0639dff81979060a0cbc19ab1f2060f889018f37370a9738331065f5fcc1a270659cb2b106681fbc5060c9a00dc97105cedae4996ebb71e815377e7068899bc3bc1a297f5068ac4 0x40068901a250689c1a29068ac1a2c1351330a80a7077064ac40698856be066b81a345790679019220698018a9066d0da819e622d064b839019bb36c066e01a74066888e81d4bb08f5ecd5ed5d15b42e9d460176a060a4fedda1ad0d7a4a74d62b042cc19aa66f0a3064e0187e001a21068881a24068981a281321300f30a50a40747b0066ac1a31576067843d418ff3670678c8a818760e1060adbd08dc8e80068801a210688c1a250689c1a28068a44c44bc29028c1cc4dc1a3e7af066a8193d068c0183b066b15d419e0063f819b006298d9819e2229060f1ecc18640e0066dc1a41a70065f819b40662e869b1819d90740681c52366ba239065ac18a57697a17ae06988877006a30192772442e7adb8c943a050b99b019a70b039d4e58ac106090fd9d8dabc1aea0f58ac106c06b0019fc067f419ff068841a23068901a2512d12b0ee0a007f06f066981939068b019a8571066f03c018fa066b018a2009754104d8419bd224061c1ef81901a6b065e5dd019af541bcb8d4fed954904037254c140183c141920060b9ffcfc418247746aa0818607fa07a428)) (cond (Nat.blt j 39) 0x1001a31068c81a34068d81a381621230b50b40a4066ec1a610698969819f1125064bc19e1061c01a6c23aa7d642a0419e4060c1ae018a577e721060c44e03061e40068bc1a32068cc1a34068d85804f82cc2881a71068fd69019ef064b48e03bc183d069cc1b00068c41a33068d44802c42850f41a3e122064b01938069f818710af061d40068b41a2e068bc1a30068c41a32068d01a35068d84f84f03fc2c42c02801928066dc1a3d068f818665a2067b4484192b066f41a68373067bc8d818690ed37506f2f50696819b9063a01971065e4196b00a953404187f061a45061b4186f061cc187100a973004197d0eda73804197aa7d652a040068a01a2b068b41a2f068c01a311391370ac07b062b41a38066d15f419e806498db819ea231064c8186c0e837006698a94bc01973067b418a223c103001a27068a01a2a068b01a2e068bc1a301381360ab0aa07a1c8066c41a37066cd5f019e70649419b736d067a48c01931061ac39cdbc19a523d2ef065c9b8418ac101922065ac197306594187aa75d64b0419ebb8eda7a04187f239 (cond (Nat.blt j 40) 0x100279d001a630bf069902064dd0065880068ec1a3c068f81a3f069801a62069905b05a82fc2f82b819e5069ac1a6c5b0067ec1939067ac187a3a1067f4991fb8187f0fb067bdffde948271066981a76065941aab066e4e8cc8d57ef069ec4062d41a7d061a13fc183726f7f46e37a45cc06381e99ef09e1fa41e9f9c1821c97d32b0725fb4ec1167001a38068e41a3b068f41a3f069801a611691670bc0ab7ec069e01a685ad067e0193637e067e898418747eb06588187c0f83a006aa019b60668cc8018b2069dc1e5df1eb49c42d1ec5ed847e4432960b041f5fa0bf99fde80185ba1dfda89eca1ce58ac10629cc910ec0068d41a36068e01a3a068f05985902e42e02a019bf069941a665aa067d4193306794187423e0f5067a43941cc18310e67ba001a34068d41a37068e41a3b068f01a3d1651631260b80b70a7068d819be069901a655a9067d04a01932067901a6f37a067d88f49bc193e061e03d0df019e8501aa4066c8bf1fdc193b061b41a72076061a419eb069c01c1e9de8d69061018b92b1065fc2969f590e81463060e59e9a81189ee03910ae14e58ac17ad6e371ecd1 0x40069941a66069a01a69069a81a6c069b85d85d04dc3a43a02e0a247067bc19a2069d41a76062816e81a251390658dfe4a801a77067d402e9d941063a818a43aa068989b418a0062a04932e990e412790a97428042ac19e00bb066b43c4caaa3590a81062edfc5bc9d0e582c12ee061d89f40068fc1a60069881a63069901a66069a05c05b84c438c3882c840c19e9065f01a6f069c16d019ff133064f5fcc9e819ef06394e941a212680628c3fc9d419bd066a818b9063905d80150c501069f8187d7f106ab819f21de9dea5efc9ec182206a80186b52207d7ec060e818247ea14616c))))))

theorem ok : empty (outer blk 41 500 42 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 41 500 42 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hmem
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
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
        exists_eq_left, v1385]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert p9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert p10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> cases h 3 4 5 <;> decide
    · revert p10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 5 7 8 <;> cases h 3 4 5 <;> decide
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
