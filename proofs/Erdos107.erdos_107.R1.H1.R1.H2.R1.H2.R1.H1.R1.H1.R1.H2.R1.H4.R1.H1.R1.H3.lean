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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,true)],[(294,true)],[(1400,false),(837,false)],[(1400,false)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x401601380e616313b232eb6e6c1069cb98759043b6e62010038c3a8b965a045004c84ec3804f0613500cba95043987b96c32b0419819c013712f1380bd0be13913a0a8543804018c844106e1300e20a96518043902a58c60100652110403658d410a85218044b4021d49c11290a75218042a1502013f7261d64100dc9670725b4cac1c96dc3b0771950e41ed3210907f4c8424152e9f196c1c96ed3b06ebb262815b25bf4ec1ebfc98a057b85c32b0400a40ff0f71200a50a61220edc98806ebb726810a70f8987c65b0402618dc1cbadc9b077195024198321090403b72d01987dc6b040214c981987c32b0770c84241b96dc3b061ee59681a7b965a043b6e1e010feba7807f0c84241b85dc3b043ae15201ebfd98a0765bf0ec1003801bc3b65960100edc9404037258c1002f0396a1b64ac10eda878072f6a1e810fedcb805ffeda909042e1d768ca81a86f93b07b7ea1e810ed75480400ba0bb0bd0b40b7ba8d93b05d6a0ca81002e42ea106010ba843805060c8281438621a0772a0ca41075431805d2ea0e81543a92b041d0c8601002bb25b50ec1d432109041d90ca01dc964390400a80abc9875390530753218072614ca41002941f7e4c84241edaf93b06d768ca810152a48681072c7da54a041cc0000000f041f01d0000023c1000009f041f01f432dd5201875962b040261d9410720098653040261d541cba96290772ea4a410ba8658042a59520187a965a042ea1d201874963b0661d0ca4107543280550d886c10edc7480403b2dd01cbaed9b0403f2dd01cbafe9b05d546321a0618ea4ac1ed96329071f659681cbad96b04310c8601fe963290713618e81d8e965a04d548621a05d21886810ba854804f00431020713614e8198531090614ea4ac10c7531805054c828175ba63a058caa42c10114a18aa42c1d86e92b05505882c1fe921090431d04201874921b04028000017c128c321a90b061d64cac1000004f05d6e8ca81d932109072eb64ec100000007c1000007f0400002bc100000cf04019084c1875942b05d6190a81d94210906a1b652c1 0x1006847f07d07f468868c7f87fc2f438c1e03a06987dc69c1c84b01e46a43a46b06b43ac1dc78c6ac3eea1e010eba878043f83bd5284cc3c45bc3c03a83d03d45c003f64d41ba9fd3b046b7aebf66c10f00feb878065b18ca810f20fec98807b1bf4ec1b8ec65a0451001f11e91f21771781f31f40b20711eb0bd0b81ec07206e12117e0be0e00a30a60a8dcba9390616a4ca810b8521806e32596810ecb878043f2e1e011a41a63ce0bbd96e32b0403b64cc1fe321090403fa4d41005ac7986f879c5b05b47a4024c84c11e2163dc93219041805b86fc2d003258d410e9ba8c96b043f2a36596810610ea0dba87807b64842410fe060c8d965a043214860100a85250432150a01381c858f72ea42411b8cbd965a046ca086a42c10cb5218046cc31d486011750fedc7807fb6ea6411331310e60edb54806e368ca8154b832a0432e08601cb8d93b0401ae1a61af1341351b01b106f00cb87404188d00dba9104018c84c174c1a5758632a040372e0411a6b86d93b042e1886010e4004ac6985f869c4b04b46a06a419c1b41c8021d50c112f1a006b0b9631804032ea1411300a90700ac07200cba830419e1f259681543b721e01580372a04100a8542043ae952010dba54804a1790fa06c0b687d965a0544d20bc40df98752904387b6be62c10ba7548043b695201baed87a069760ca81ed8f93b0400f817316b1740f90fa17616d0ec9658040325948116c00cba93043f02dd48601ba8c65b06eb259681b7c965a05d0ba5218043b72de01cbad98b07b661da411210fecb7807f661da41985d32b07b2bf66c17fb27f4ec10eca548069724ca81) (cond (Nat.blt j 3) 0x402332ae07b2a62af2342352b02b10a80765438048f42a05e41b4aa048e61d50a4123912906e0690076546041bc1c01c81c41cc1dc1d01d42a0019084410650874318040190c5411ff543210904022b2a627e22c22d2a82a91670a916d0662a10fb0fc06a0680760770630a97438041b06bce1e60b87218041a90dd88681feda96906e1f196c10690edba8806ea771ac106e50700dc63306a358ca810760eda848052849653a042e10c6014c5007f89e41989c49e87fc9ec4e85801a192740ef6c1a8e0edcb88046e4606b2cc06c38f2baff726813d097c632a07f7194e41dc6f53b041a85001809d3fb594e41ed6f53b0419fd4c84241007d09bc99c9c07d49c44c003aea1010eba848041844d0d26806d3c02a5d10100a984006125886810eb841806e325d281c97d32b0458819801eb2664c8f899c7b07b49a09a61d658ec1879632a04021d5141dc65429040261d8c123c0076536047c32ea5da411ec0763218061da58ac11290076212042e42a1c86010a97218072ea1da4114019484c1749652a054749653a052380235000002f048b08d46e86ec8d81d94860100dc653048b43e82a32ea58e41dcba969045c7fb594a41ba9ed6b043faea2010053213041d94ca01c65d43b077194c24100d6535045f86f44841d950a01879654a050854c2c10874218071974cac10fe00fd63507ae7f5ac1c65dc3b044b9d258ca810eb974806e5f0cac1 0x100c9cbfcab4ab8ca4ca81b81aa1e594a8132000b8755046f0c8180eedcba949044e44e85d45bc2a50ca012bccbafd9b04af431f2b8d932a04b808cc5b45b802a53202f83212a62a73223231289432109042f419b661d52412f82392a82f92a91f90631b612f1652ad1eb0692af787b47d402ea1c8100862120459c6b85f01a85f44d0321886011351341322bb2ba75ba64a0459859ffb650e41fed9309048ab21b652c1589b802990cc164a932a041d908601421a90b050864c2c1b8da42a06a3650a81feda439048b802e62ef2742752f02f144694ba45ff2e365ac1dcb86490772e18a410bb0a86218049ef72ea1a4127b20983b6590e412a11a2fd96439046903b2a1e01a8c932a072a34cac11bf1a2002c0aecb909a49a8b94b986907f079c62be1b32370b32e064e0a11aa1ba0087641047c86f43a83b03b48dc6f03ae1aa4ca8113b00ed43506e1bb52c10098caf82acad8afc990b80b8481aa2b926a854963b046ad126acba9649042b428215258ac1875964b0479018c1fc1d50860126e2bd22f879642a05507e602819687802bca0ae008f0adc290abcae08f4ae4ae84cc68c1dcac85fc1e42f02a58860107a879621a042942981e8021c84011be741ec4a84c41c5107a501f150ba821805500dc655041fb71484241b97c52b04b0c6e0c85502c10a50a62252641a8)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x100cace985ccdf8e9ccb0cb4ea0ea47e03a49c89d970ed3303a12ac2bf22c0ba0eb23a1ed2af2200b8631804cd802a5948100ba65004df0b861aa50a8186a943a04b80b84036509410a20cb76580432dc860152a1ba4ac10fea878043150ca0176b832a04a00fedc4043fb716011e40fed87804cd8da7a93e4ec10c76218043fb1d601c5d864a05d2eac76ea4b0402f63713693722f72f83733741be2f09875439042dc036591411e92f936a2fa0edb658061b68ca81054321804a94cb21a90ca811b20cb8658043b6196010032103045f02e988601431a90b04cdf2e3652c10edb8580402a189c10ea1b21ac00fed8506df68ca81cbda32a06db68ca810edb758043b6dd20100b821207a13e4ec10ecb2180432d8820175b864a06192a4ec12ae00b7641072dba12c100ae4cd0cb0cd4ae8aeccd8cdccb81dc1ecaf8cbc794afc8e81e4b8c8f48841fcb942ea0ca012221745c2ea1ca011381392251e40701e1a7c965a047983b729e011e71611600701aa541f802ea148124a9790c84241f432109072a350ec10c19c18365b90ec10cb907a0794032a3222b02b132c32d13f16017b3243252e30fa1f71f91752765bd0ec12e817517623b27b67d0ec1 0x100fd0ff4e88e8cff8ffc8e4fe4de802190c8113e3f62392eb6432109049847ac4c8cd0a80ebcb9cea8eacec0ba43f88d8823c0fedc480499428cee09b099031d506010ec7548043f1d520100c754404de431d0c60100de0fccfacfd0de4de8fd4fd89808bcfc04f44d8df4fb8b8cbe48e87904accb48ecbf0b80e908d4b883dc8f4c96e1364ec170312626426c0b8641804cbc5a0cc04e49848fcdb803753f03773f20cb84180432e10e013783790a526700864370402190481163134548632a04036f3ea3e23eb3703713ec3ed1a807b131c987549044b0dccf90dd04b8bb0bbcde0ad8de8198bc8ae08a83b42e02de61c842410b522454f94d9ba4c842412242b72253212290a0ba93219072ea5024100e9635043fa596013b72de22a3a307a237831a90b041f032e0c60107f22a2323bf3ba86ba32a05d61886810cb751804394ee88a4df48a88acd2f0b86d94b06e3650e810fb0be333a64d93b043b69960122933900cf8ee4698ec4ee8cfcd80eecef09e8b8c3b72d60126f1612f90fb2a42382a83623b39632109048b0d889b07acaf48e0bc469c7d82dd50e010790732bf2a33670a32a50065311047c4c86502c12660b75318047d7fb650241875943b042cc2d50ca01227a86d93b048a0bb88a4bc4cbb21b64ac13a7b5c864a041dcc92ddb652c10b762180403e50d41a86f94b04bb9d06123676d832a043b5d9601) (cond (Nat.blt j 7) 0x4043522242d4363bb3bc4374382f61ab17f1781cc850c0f8726150a4122417c32117f1ab0a02fb2fa0a853180661710ec1c98543904e846a8ea310c8424100ed10bc7f109ced4ed90c50c85e45c8ee50a8ee8eec7fcef8bf0f80bf88d8ccc60662e63701a5090a512e11772e41a63a348042642f3b43b543043126b321920b050a8eac5c10a09acbf47f4b88d9cbe8ef802e1d4c1fed920904be89f803af42a1f742242b3b03b142c42d06117416d2f63b44253b53b61a03301fa2712049c93313b93332f73bb07612e1c4b0e826150ca410790740c75438041d4c42010f5066383e83ec2a590e0137a2bb0a60a20fb16108d804e8f98f941983809c83909cc9bcce03f41ac1cc1d403fd3ab4202b60fb0fd3be2e22bf00ea50907c4ff1094ea8ead09909c5b859db3ae3ff3af3b017a32a26b00dcba3048d04800372e9411f33293b137932b2ef3b30ec0f02f11263b712000854330402a10c4114fea1524cac126a2b116717642312d0a9641804e008642404dc4488ab0ac85ad21302323ced89b84d8ef09a49a8cbcc12d12512612f33c12e12c (cond (Nat.blt j 8) 0x403fa47526246d4763fb3fc4774783361b806758ffd1c09944982b7e61d52411773611bf0f137732c36333b37e0bd32b3b53a433a3a636558bf02ecac41a0ac8bd0ca0accca4bd571ab3264794713f23643ae2fafed9429041a4037250c10e533e0be0e00e23783640ab17437b0e30e63b90eda758049a76d94b042e9d96019876439042990ca01ba6c94b044983ae996012f6a6d832a04bdc03ee4694613f046b2f93f34643f40edc65806d71d92813be00dc7610619364ec10fd2f2a7d832a042f429d88601ba7c96b042e9c860100f951810e1184f98f9d18918cc8468d23ea43b36623036932d1ab32f32737030718d8cbe09f5443d3be36a2f73a127e3303722f52f437a2e600dba8104bc4bd43b6e960150b9518ce942fcb98b9ee9f652c100a754004b98b80b9cba4ba0043b2284333e13e243d43e4351b11c217e350d8f9ccf8bcc8acbc8ca0ca8bb4bc0ebde1b21a37469403bf43a22743243b3e03e143c43d1b0186905f4c3263e44353e633dd985429048a4adc2dd50a011a01af43c6ceb09dcbb45bcbbdc16e0b4d9864390661b50ec13ad3ac 0x1013f0ba53d13f528928d3fc28802a19141da86429043bc03fb64c10fd9658053ccea54d9086812244b016532c987530904190598ac81981a01a402ea1d810a7a76c94b04794d1286c5c01c88bf658c4241963d21b04ebc014c4001fed2109043fb21e01066c84ed2b05d6108681011c53b13913b51c91cc2a190e014254754e647600986430528d1e45f01c93c41bc2801bbfb250a4107eb86c94b04e072fd9642904ff8046b4e62b34be4e746c46d4e84e906c3ffdc963290772590a41d964329045d51b52f8dd11b8a988a0a93661d8e413af22d47313f404c9f2803258941493fd94329040250c9c16fb650ca41dc921090514e4551da1d6486c10a64218052070401c4dc8dd418c2e8de11a87db72a19241010f92e4a992c50fd1812f1f0a93218061e4c86810096321051812c5184b9c021d454127846200edcb2043f4dacfd49d4e8519661d4ca4142d1230ba8718042d4c8601005432304ecf7250ca41ba8c94b0401d50d01b75c94b049a87ce1d6612c10b75108050f9458c8281007643106610c8241f94320907650c8241758643a06d7210e8176a843a044d143bb3283223363231ac00dc843043b219601ed8f94b07b23e52c132900fecb4043fae9601010811ed1cd1f10850891f51f8cf10951d90986f81b5c1c9acbe48e47882cc5f8da0798df8cccda8cc8ef11d4db8cb4cc0ed0dc8daffb658a41baed98a04d80ea8eb0dc4fb46e0dd0e9f2ea192411af2a03af0eb865806e1b0cac1)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1015ad58d3c55b55b90b03c41c55cd2ac9d402e1d4414393bf3ec4a94741b32273fc4ac415bc184f0b81ba0ba0e8b5c863a06d72a0e815250b63218049182f82fd0caa42c1832a90b042e0c8601b8da43a04c0be0158958d59429c1dbf6484241c84d92b0405604e54201ced084a126d00a432506db690e81014f14f53894fcff46a9584ec51fbfb6a4a41864a92b04193e5084241267edaf94b046c1d7690a8147c0ed753804053552d4bb4bc5375383f646f0705303e63aa1e70733e43b53e94ee32500eda95050853951cd08cf994e41a4538c17d1330ecb53804800b753204fbc2bc9b499f72a18a413ab012d54c0bf54a14c52d94c94cc2d8bcc218c86011243fe4b952a3e02f03e107d17f2eb0ac53452e07f0700725560661b04e823c06a36e3366c3842842adc0a72200a6dca8639041cc1889a4036484c13ea783fb2d6017aea7b4ac1843a92b042a1d014a54854a92bd2c14ad4b36a18ca41fd963290539418c3f0195489380e9cd98bdccf0fd02a594e014b73f50ba873804edd490a52b0b86438042876590824117100b753404c55082810b7310805ce188681873921b06e1b24ac1061 0x405b55ad5b65b75b813b0b7541804bac3a93bd6bcdc89946e002590d412685b70f056765d6a1928112b2262253f41a8875920b042e9d420116f0a76318041901d0c4201631920b0405ac3795a45325335ae5af4610b442c5a71a100b7650050b0bc0fa8ffc8f91e0298bd94f11e84c90f56c04e418421f44eb2bf3eb425113a4a016a96894c14c56b16b44c05fd0a82c96950acbbcfa51dcbd54ec2982d91e44c50f16c16b901fe393a4fa82ea14e010ba85180491c7d87ec3d84947a83e03fcab4bda590c82410ba7518049d89df2a364ac1518320a05da83d92b0405a25a35a53e417852e0e70f9851920b0405a05a15a25a3538621a054ac7ca14e486c178057d57552352457f5a043e879653a055dcfc4db12f91a51ad0b96896802d5086011ef247a41e81a860edb538041f01ec1e990aa42c1f96420906d76992812005765771e9dc8620904edd4c5882c1077075013e15cd5ad5d13e53e95d55d90d03e41f83853b4cbc3c13f4fa13f838c3911d82b82c418190e73bb643a92b04cc03fd1f10a4bed498fe909cfa83ac4d08d4cd54854bcaf96432907b6be5ac1b7da64a042dd0c60196431090590e486c107c3ae0e31bf1ae) (cond (Nat.blt j 12) 0x405a15fc5f4c987629053f86a84a06b0bb171abca4d92b06d7298e81a63d92b045c05bdd6908681015ed7d8f8d7dd5f57e45f17ed6816842f850084325045cc5d45e05e45dc5e8ab528069e18f64ac13b7173017cd7ad7d15e55e97d57d85e55b89843c8ce85a57b8ce129d3813892a52957e089842109042e9d6a10a8153a842a0490eda538043ae94e01479170a5d842a0405715ec5e45725735ee5ef17236127d3330f246c5765e72a133132346d986432904398cd89a08f83d4036589412313699364ac134f0ba753804f2b82b998642090439c3a032990e01ca6d92b04d73a621a0405685e35bb5e456a5e55e64251b906216a3684b24635be1280096203050891d118c4e579c5c0025080c144021505c164ffc3d8ba94590828198764290429d90e01076431806e9f21ac1329f6596810eda738040210c54173a841a05d6a10e812240b50630b7 0x1017999858e598979d7a199148879d7ad8f12d97b17b52a0cf84b97c0dbc5a449075bc107be16a50a81853942b042dc063663f5e45e56606616394a523c33b42f20dd8db12ad7bcd895c0a892e0af54ee90a810e4125b5da42a0449405e063b4286335e15e263e1e11a9d98753904aa8fd802dd95015e36345e40c53218046a53c05e50a08d979b2eb652c15e61ab5e876ba43a04df5d6ea12813393f82e712c5f24bb5f575b843a05d6e18e8133a2ef0e24691b05ee277fe94329055911fcaecaf317618e81d86e94b04062f3fc6276305b56316324e12724e62b10cb753804de98a58cc9c05cc9f91d48b16f11ecbc43b2dd6015e61701b446f5ed56b2e756cfeda62904a842f82ec6a43ccce4ce83d03d6df690a81016bd8a8fdd8896c16c58b18b46c0dfcaecdc4680988cb56d18956d4afcdbd4b53dc494dd4a9d3e5298fa261d506411b65bd1644b94a94bd4be1e24aa1fe4bb47d62e4a10f51b01b74af1b8edbf98b047acbac1f56dd3807a85ec5d52c09bc9c41d1e332066585d85e06a4382d71d0e81b5c643a05100dc6430719364ac13312790a8421804036991c11682780e3a43d92b046d8aec5fed7290e811b617a146caebb71e811e3c74d92b0429d08601)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x1019fda887b47f04b87c0e987cc06766246256a06a153f2245f96795664f33fd16b3e92255b753353527c393ad6b96c1108fd5a88ab953b24c062267d67562362467f6a053e6785654f26293fc16316a3e862e5362245b653253427b354d58f53a96b58bc5e4cdd6bcef00261cd413cea402990841feda429042e441770bf3ae43a921a04e1370fc2b9273831920b0405fc67766f5fd5fe67967a53867253f4ec6233f613d1641726273e26281265301fe5b052c52e2751d4bd8dd39169d8a42e99060137d5a862a3ed3be2441230f90e90ee62c854a92b042e150e01017e19cd9ad7e57e99d59d94d07e49b57b99b94ed3a17fd0c5882c13f113813f3bd12152b1f95ab527529270dcb9629054a58c52f9684de168d78442690b85318058dd8ec06675f55f66716721f5b8d965a059a52d57f03f4594916b1eb3a2b86d92b057a032e14e0127f0085321054e190a810ecb84d92b06e0f64ac10f0262318420a04a9c05eb66643363e5ec5ed5271ec5f06614bb5f14ad3635f41335f513d12d182a50860116f1f32a92fc321490988fd0a1888b84c59082810b842180610aa42c1 0x101abdac1ac93c4a958ee152486c1075410806106482c1018c1aada8d8c58c9ab5ab95b08c5a995cd4805e10a85c57b55906cd5e0698fd98f15e88c97914ad5814b15893cdb2a956366b4f55bb4f863d1a73655bd3ea41e352f989841a80c86438043bcef9f06112b2a440ac02e990e01364417d5b27f48ba459c062d6a86a06a962e62f6aa6ab56922e6a34fd17542716e5613f363913722f5e153d53f56066863a4cebd8f0ffcfc0a6231c24ea27e2c062c6a767f6a862d62e6a96aa5686316a256f4fc6324ee2a56354781744f41a26373f256022e5d4fd3bd99d6dd8d8d856e4d95a4f007c09c0ff3bb5214d463d0fa134678018ada999f98b5aa1aa59c44a18c1a858c58c9a3be33d66d27ecb8d92b0432d50e0112e12b53b821a0406276a267a6286296a46a556322827c5fd62c67d56a4f762d62e4211685e416f3ed63313153b2295bb5375392a0494e99893bd6c98c45f8cf0d0ba642804ea16cc61cfe0fa5421266c6682790085423057c0f33b67113e4fa5ee3b42b32e0609276) (cond (Nat.blt j 16) 0x1012c9af5b999ad9b1b9c9ad4fd299b815d92a12d8f88780d91bb09ccfc87bd7fd9f90eccccaff72dd524157e5a11be5b20a1fd942090406676e24af6ba6e36686696e46e55a326866c6bd5aa53766d1af1a846157b5af1bd42d5b12695fb5775792e04f33bf07257a6a252f5f26715f4186a54a81d53d4188eb07a14b0190c86011b80735232b7112898f12919f833f653b3600094213047a8ae8cf01f448006646bf6666e266966a66b3760740a126d3230198daf9995b84990cb82ac51e66686691ff32237a37501989af5ad598d991afdb815f898d99dae14c99a06a868d0f17fd5d96a99b50a19b96b09917dadf6596815715732ba4ed57467c52922566b66e3e03a0fed9329057b41b93b9137062e084321804dadd2e98e81258a8ba0708fb452eb2c1b44018f5ae18fc8f829998998d9d4dbd9d0c2e8416320a045cc5d14a4063d6b823c5300693ea0cb854804b9d9e892be52e1a76a462275cb83a041b406b34a06ab63963a6b56b623947462e5ec0666ae4760694f274b853a0528d9bd98d9900261d14167c67874b863a04f90b8820690641322aa2f02ef (cond (Nat.blt j 17) 0x406ad7287206ae6af72a72b2ae6ba6b27235b96b36bc6bb6b73bd00432120498c887658c82413b75ba53a5bb46e5395bd5e025ad178d1847db72a14a416ec6ea0a60ba5418041e372a10a4166d01a9dc89be9c8daa1aa5c91c94aa10e5ab1bf5ab5ab9c3264f36296b125c997bc7f5ac97dd6816e97c4a5bb2d094c5f32e06bb46a2f0dcb852904d2e9382b88cb5950ca4167306f74a853a043b2dd2010eba748056c97ed001a85bf1bd1bf5a89a8dbf9bfca89b6776a66f75ad5e46a76a84ed3f96235e91f74676ad5f15eb0ac63b62c0086546048c964305752a5518d5ad0eb536aa00a8654056cb661d8a41987d65b04fef6614ca412bf2b5653d42b04b910fb72e9da41653d21b05beff508424122453a942a0403f651410d6996ad6b83b294e01140c96ed2b057b188725bf52c15ed01b919cdb9d6815ed68bb27f52c1a5c942a0406e166f6706eb6ec26f1f06f16646e44214ba2e843467a3ed10ff958c6e50905019b5ba1b819b99bdbac9b96859c9b8d9cd9d1680026188c14f867626e2306ef52727513f2290a9337662019adb99af99b19b5ba53ed1bd4e88d19c1b859c59c99fc2e52dd5909b456776756256ee52627413e0a8 0x101d81ce1d85b9dd89d8c3b52d52adbc5bb0eac5dc8f088098cc3d333a0c73108047894ea486811b6599f41f7b6950a415a9c7da53a04073b73373c6e16e273d73e5f5dcb7539052bdcd57bd4ad9848d5ba9294406d26b0db0676aa3340e901ce5499cc5ce9afdb81cedcf0afd0d53e95b9cd1b953f1b9d4a9980ce1899ba5291ba98a1bad24786ac117b81db2df596c1678278dc9620905827b6a70e407846447f2743ccc86bc3986e8cc4073672e6bc6bd7387392bc5f065aa5ac50c802ea15816226e67305e66e13bd0b874380588c1cd1cd59d9cc832e0e5da85329043a9be9cdccadbe02e950e01157bd1b43a2614c82410d1e03f48bda80f0ba8318043a802b54770a32dbd82c0d67901cb9cc1cc49a11e51d4ca59f82f4501cb5c95cb9acdad1cbdcc0ed43aa596015f92276bc4776bd7275bd2b35fb16300eda97054f99a86b468c74665e8fd96209047a86dc1ac5f50ddb809902dd1c76a150a41471))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x4077c72272377e77f3226f700ba96505c9dcb1cb4dcd2e84c9dfc24a222a1b31e010077a77272072177c77d3204e26ea3e56f50687757260dd8614e58ac11b06b77266b25f372a62e47d5ba6305e64ad6ab0fa6e73ac13101de1de5decbf8db96e9bcdc907ec4e8dc8c990c6482c1120a8d943a0419c077576d7766fb6fc7777782fb6af6f007a77063d72172e5a64725662be6622704e072666467c12566a66b6a52d6a891371312b70043210053adde03b650e014ec3762a94ab57a1eb1345a65a7c96d42b065b190a81ed42109041fb25bb52c107f57c579ec6fd4b055e55f4076d53a76576e6f36f476f7702f352e6e80727685fe6355306fb53e67463a2686fd4b86fe00a9654059898ec3f37194ca4167b5a036a255fc1af72e15241cb8d65b04aa4a95363a2ad5fc0aa6fb5704a8008754105bed1d52c1aeca94d8c1a42a550e016b7dc95429043d4d801cc927707916ebb256810765372950a4101d8d4c1cedba5ba9d95d98ba50fc289491af81a1cf97d1bbd5e1499bc54d19a8d898c08f9bcdbd18c9a881891edc2dad88cd1f803b2a541da8620904d951ddd948f89fd2a12a475fe08ce5bddca06d0f1ee0f2 0x101eb9e99ebdcd1cd5ec1ec4cd1495ec9b9dea58fde73b67b2a973f3b167d2fd4b25b54602f86b22f06a311d3fe15f0bc729653c42b05f0bd06c5ba5b74e80605b85bc5e01407ac7a47ad7327337ae7af3324f33e42dc9de9d8f53c5abd98d9e4a9d3ddcf471a332166167b2fb4b05b322467a33b6e52e9c96dc4b05a6a16c4dc4210905b0b8060702e81a56dd6d1395d5b5a85c42b056e16f007a82b23a2165879421a04401e995cddf9e9dcb1cb5ea4cb1bfd8ed59dc85e85cc9aa55a45a0e7332e20702e66742ea0e72293a085a963a05db13a434ec2fa2e2dc942090458405704f96f34b01322e037e01c9de895bdde9e8dca1ca5e91e94ca038558dcb1df5cb5cb9595cc16cd5ccbad3b5ccdb84e8029d7bce63b3290e863a0e77625e227e73100a865005da07e4fa002615141464125150d5bcd0c40190c8813e512a0e71a83755e10f10f26ea0f3a8d964a05906482c1) (cond (Nat.blt j 21) 0x101ea818255f27fd7ab7ac060a0eadca1ca5eb97a5794182072a5b95e70bb5e45bb2aa5ab57962006716c6226ed5f924657d437652a05d0e58ac114b317520a056b019d8972e5cca4101e9418207f87a67a7060895f9781fed7895f17ab71948241431520b0407a27fd7f57a37a47ff0608021cc42010843108056fdbf96edfd9b8dce5886815786ff5bc5765e4fdc65290568c1a72e5d0a4101fddfbddf5df9fe5fe9fc8025d08410095421046c5ca5086815f14f15ef57d5b3ba9c65b055cc2a54860156f5bb4ed01dd9fc56f9fa5fc9dddde1fcdfd0ddd5a1fd56c5fb1ae56cc1f915657a177e5365735b553d53a5b656f56e56d5715600a7dc54319049d525695ea006542605ce594a8107453bba6c54b06e5f152c173d5084241d542109054e0683a642a04a997b8c643a0725f552c16eb5bb571dc6f54b04076b343b6a0e015b7a8d642a07b5bd52c101ee5f89d9df8dbe94e1ef0276e3e44737e85007657e07b87e17667677e27e336652b5a47e45a07bb6a85625b05255a55a257c5295a773b53d6f05605af076265087321807f7195241739642a042a5cc6016e4c65dc4b052fed6549056b56b83aea0e0100a97340402a60c01839621a04c5d502810b8310806e325ce81b97c42b043ae5ce0153b5b1c97d42b042fb597f52c1 0x101fc0186b0618dfc5fc8186d061b8ddc02e1cd0136606f061942ddfdc2d58b81c58bc02a5cc015e60eba7380558d8ed8e82c840a501fb01867060fdfb5fb81869061a96bd89c18626297f4cba9609058d98a96c98aced58b41c187d8e560745e65e3561638a87d65b057a87439621a0578a1ea50e8113063e7f90fd221d258ac1542960b04c5d0828101f90183f060ddf9418617af5aa6235ff060e98918856918c189d8996f1da56a178018635e15a7069457d475f62d79a12a5ce8184a953a041902e1cc601532960b061ce58ac1140060e4efdfb1eb21ea55281543962b04000b8744042e1d0601417320a042e10420101ed818315fe060a5eddee01833060d1bc8eddb8588039d7c4182c6a67bd62332c2b65f35b052c7be5766225f50b957873b0edcb48056e57d57dd7d97e0aa16c41815e1a5efcba9429058a8b62c5f95ab00ed655041d94820106f282d0c8601fed52090725f54ac1b4c973a05c01eb418285f506081eb9ebc182a060aceb96f047b15ec5745e80608d6f97a96ec3ae1c6015a70bd5e62ac5ad57b622069624216b85b95fc4246141b1783725cca41)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x10018a2060c018ac4304a42fd3ab06095f8deb818a573b061810c4036588c1288d858c592df254e812046b342c33fb258a41ca8d65b0578459400629ae3b65681b8ed65a0654f486c13b3400062859b81879062881827060a018a30629109c6b8ce0fbcf85e94187c732060b4ec8781988481ddbf7258a4116a3e4060b46cd98dea98a5df8cb4c8c1830060c44fcef003b6e881060c43d0bdc18320af2f25e7060d4dd45884eee3b2568116d6a9ebfdcaa046b84e8006084187c061d01822061f8187f4225e47f7061dc18296605e86613eb5fe591d94e58868163b63d6620a506d0777702c2d0c42011039428039c35fa442a21ea54e8101ff41878665061c018797fe7ff061e8187b73912e76d638061cdbb4bf6d3260e81639060917d83898ed8f18f99997f41f0020c408162c07d0ba8108057e98a41b6a358868166766600ed62504e901a9984035484c101fd8187163e061a5fddfe01873061d18c4186c6337fe6355bd6365ef3e063807b063397b402a50d01381d41ddd2588681157bd8f98b99a875be5e366c0a0dc97429058e198198470bc0bb0b6ba7c54b060e9d0681 0x40061d818f1063a418f2061dc18787b2061ec18ec061f1ae4187e1e61f87b728b57638d001875063c018e8063c41876061dc18f27b14764a9061e818eb061ede8018297e67f32f6061a52ba9fb71a8100a8742043aa1d2011f10fea7480457fd6231f32264ba061e461e13e72194f086c1200061bc18ea0638818eb061c01871063b5ead1c0186577f061d018e5061d5ac818771bf3e55897ed7ef0618c683194c42414b71f07afa8edc6a06e5b70ac156c0ea871807abf72681fdc21090661f086c10018670638818ba0638c1868061a418e5468060f5ddc18bd061b9fed08818c6b1aa8186f7b84263bd178007653104db9dd1a912bcff5ebc29d4c6017bc0eba71805fc803ae9d011e200a871205d2a58e8127ecb85329047f03add0e01097f84e1884fdd0bc4cc0b7c854a05fbbaff72281dc85329040062d418ad060ec183c062e1ee5fbd0f45fc18b006185eac18623b036216b7684a31bf0018b46a1062b018b5060e8183b062d818b743a1331f3060bdef8295dac4bdda4cb1fb58d59d59dc4a58a90858f43917f178593af061917fc186543b3f406198ec16e1fcc6b05a5aedee0fc0fc5517e3f80619d2bcedc18272c4c8d8498c994d9d52a58e810a9531806df295281dc9532906df255281d95432906ebb65681282e94c6016b7dca532904f) (cond (Nat.blt j 25) 0x40064fc19370658018e506398196106588187847f064e818eb4e6063b0182c43a063bc182e74183447b060d47b838128c7d4f89afdfc81830691a51f1a99a9c8066060a818f528ec818f20eb874806e3b71681b85ed2b07fae14a4146c2714f486c1ba4c53b040064e01930062f8193a064eddacec01933066a8b853a059060f0b063b42f8290c42013a9b4c853a042fc68018e207aa4b853a043fae9201237060bc18264b707da7b853a07fb214a41dc875290429cc42014320ec8738040064b41925062cc18b4064c1285fe15e018325273a5064a018b96732a04f57e2060c1eac18ba1bc2a17e5428061b8843746a5300a75438041828006410304183e0e4075dc9610905cea5868142adc8542906df214e81001926063f81927062b018ad064a0192967d267060a41921064ac18b37b97f35297f57f77f9060888d0035084c143617b2374c5f2e1710ac10018a80648c18fb0649018a9062a8192506499f912a41826063f8c060a14ede85bac18b07f03fe062cdfc86e5fd8ca4187c4e1645dd5060b930ed98380402a14d010ea8538042a0c42011ee1f71ac15fa060bb6e58ca41fdb962907abf6e28140180db818b17e6cb85429059899c45c53f4500187e063e418f1063e8187f0628018fb063f1ee91fdfbc1824164c987529041872061c54c018f306290183337077606295ec1f95ebdf9dea8f060a89c98743904da818ad7e24e463f66e16e4fab96dc4b07f1084241b85dc4b043ae14e01060901826d96fc4b041829 (cond (Nat.blt j 26) 0x40065f0192a064ad4a8187447e065fddd0193406580be0bbbf64c824100197a064a019295284be4bf065f5dc819325a5064f8bd8bb1f80300192606685db819790649c19280668c19a452720197c064b53bc18fb36873d771062901839064c5bb01838378060d9bdd3d52f5efd3c9d90193d27b2f56e96ae4be5a42ebdc93209053a9ff8021d4cc1061db2e1d8e41fed3209055fc2e150601176b85ed3b040063fc197a065c8192006484197c065f4183b520063d4ae41924065d419260e76c7e5b94192373e062905adafdcfdb876e61da4122176173f6747622b36e56b0061b1b8870bd0b4065f5b842ec2c818751a117b22f7383fe77400a8734042a1cc6010a87438045d41e1bd03f41847843ae60e01a4b983a043f818690626fe0018f8065cc196b063e418fa065d419766be063f1cddafc18fd065b818ff6b87382ad73b6ba6aa7390b766e6bc73c065dc18666bb0f5baedc8a06ea3b5ac112c0eda71805ad9d889e53e321f596c1ba8d65b06ea7596c1ba7d65b04183db4c871a042a150601538179852960b043b6d0601549621a043b7fb654a41a7d954a069f654e81b4d953a042e9d0e016e00e91610ba73180400658019380658418e60639c19634e60ad062ec6fc193b061a84c5fddef818ed7f543b061e428139dc8c18f907753a093a09a41864060d49b51c4183e273 0x40064c419ac779066901932064cc19af5327222eb4cc0c19360669c183d064ddae41926768064ec18af77c064f418eb4fb4f62c186167c67d08547e5fe2f2063981965061991fdb9c18694e6001930066adde019a3066b01931064c819ad066b9c84ba922dbcc02e9d401064d019a5064d419366b706491d981939062b5de9399bd4193b060fd9e834f5063a4186167b2a24b122a5275f1094c4bc0196a5f0335065e0ecdfb0bf4bf88b96800064b819a906684192f064c019ab066b018e306180193306690183a064d128ca90193777a065881938064e8186306199b911e4196e2a62ac27b00192d066a019a0064b8192f066a819ab52e060f4b9cf2019320668c1839064cc183f4f67644fc77800cba7704183b064d819357b80053212053ddbc419375a96774ef2a006395bb89f81877094b4193f06180aa430618db851e51d91e0196b2a12a327800192a06694197d064ac192c066a14ac18bf14b90c064bc19a0064c019314f37614f977506595ed819344f6064d819734ee27f06390badbb49f57dc8951dd7b0eb88a0898bdc18f0)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1001961066f019b4066f419620658c19be066fd589aac196e063ec02a1d581281965066d8186c06599ad91c90a189802dd5101065a5e8c186c7ed0e30658c18bd0659c18a7065a81976065c12cd1b4196d065b93d86bc183a6aa6ab2b66f52b54b4061dd3b03fb2d201b4c863a0444e64e7066813a46963ed2b04197d066b57d721ba4ac1066a80066d419b8621748631a058882dd04201521066800066c9dfc19aa064e01939066d54e019ad0618d90c252076e728063b0196b48192c062d5498d5237a20658819636b64be060edf9cab1afd4853f110619818676a27e6061b1a8df947065e4ab9bb4186f4ac065b970019b1066a41937064e019b3066d14dcbc18091066b13fddb5494c5227a12ab6fc065894e018f0063a9fc41865065e018a2180064d419b0066a01936064dc19b2066cd4d9985bdcbbd740193a066ac193b6656f562076c064fdbec19613a74ff6b4063bc18674fa064f8437e093cd4dc19b8065c0cc80066bc19a7064d41936066c818e94fd37676b066a94803fb662010659d489f8ce9418654ec6e352b001932066b419a5064cc1934066bc19b05334a60619019a8060f9dc1df93b12a018650ed6b14fb4fe5216f45ff2f30639c196663f4eb7e20619d4a9b8818271d9f91f5ba0186a4ee 0x40065b819e97b606784196f065c019eb067b1cd10fc19e47ba064a819727ad061edcb9cc03a87b65b05eb5ec5eb9b8c0065b419ea596f0196f43463238a00b75420436dd52014f100dba74041831060c82200065a019e3066ec1969065a819e50679818a4569065d524eb065b419be060e0196e065c9ac9af9eb01875065b0197056a065cc18fc065e4197f0618d1d81864065d81977060986e05066a81823064881923064946d02bd2a419a0311918c54c444419b0533f9632090419b1473b5da63a0400678019e10678819b6066998cd2800066fc19b70678019650678419e2062801834065accc91fc19a4632063f418fe063fc6c0192021294197c001963066f819b6066fc19640659419e006784187f564063e0d065a019b9060cc1969065a96cd0ad8a45065dc196d4ea0619d2ac2063f5ab419706b97a7061c039c196706384196b3f5065b8197a065d11c41971065c93e86cc183e6ae6af061bc30669419a333147e4b74b24ae4ef6f920187b5fc066c93c061c9001962066f419b50658c1964066fc19e0065b8c066e0196a5b206599e84186f7a27a66b873a) (cond (Nat.blt j 30) 0x10019f70688419fa5be4215bdc76d92b0400668819fd067d419fe0668c19a4067fc1a205a35c1b019a7067e019a8066a52d1546a66806400ba8530419a95a327c066b01935663066e019b2061f0a4af061f4183f733409066c07c43a05067999a95aa618c82412c19e8069067c4183d424b4ca63a051b16e418a34616ea3dbadd298868143500197d067e019f0067e4197e065fc19fa067edcbc18b10670668819f30668c19a44af4019a7066955fc18b00639419310648818af0639c18786b53ef062a818795ba4656637c187f060ec18a00e4067899995981842a18c20154a863a059a418a0060e03067b019019e34a20063201040065e419f4067b0197a065ec19f6067dd5e8e064b8192d061e818c197e067bc18a83118419a1063853bc19a40638c19b00629a61d8ca410fc067e018f65a15a256600a8740047439061ed6c56c1192618c42410ed874804747d165fed86290697618e81001972067b419e5065cc1974067bc19f07a90668019270649818734a41419e863b06298197a062e93a0197e132062f0197f0eda74804187e060ac18a44330f5067c4192d063bd5e95ed4fed3258e811724789876209056a16a4187367b7313774385204283f8 0x1001a32068a819b8066e41a34068d42841a2d06a066fc18ff52d0648418e41c1a37063a866e377966a064d53a4efc18b9064f018e94297ee0096437051fd9fdbb83add4e01096dd6f81969062d97c96fc186f062e168d5991b90f80066d01a2f0689c1a30066d81a320a22bd068a81f83068d90894e50991f56dd1c95b0186e062bd59418b0172473dc86429051d00068b41a25068b819b3066d01a2f068c16cc1f01a28066e53901951e81d019b5066e818fa528066f418fc067a418bfd9875290418e45f50eb7548044065956cc19e416e4002e9d0c1133064b47ec19205efdc654190418ad062f5595f959dd5a4bcc6a95b52d92b03c80066b41a28068801a29066b819af068a81a2b5ae063841dc19b20688c19b3066d018e04bf06047567306f064c87e4d066d56bdb9418f5066e019615ea063dc19e4066f81867062f018ba4bb131062bc1a2d064ac18b05b65b757b2a85735eb66f36e00dc93304196f197b002a1500154a621a0695324ec14c19b81f9377061983b72960143f42c2800669c1a22067e819a8066a41a24068956a1c071066b019fd066b52e5a46f66d0691c19af5a92a2066c8193b669066f819b80628818b60628c18a6062b01865406124067a86a41c03bad31d8e810085317051fd0a470818a94676f055bc50f08)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x10019e80698c1a3b0699019e9067a81a6506998a103fb6a201063ec19a3068f5cfc1833064bc19317ad067cc18a2063eb2ffb6a81765478061dc18a32f9061d1088e89ea4fb8ce40067941a60068e01a610679819e7069881a635e61dba03fb72601066801a3a060c0192c53a067bc192e7aa067ac19f00b2bafed9a0419f7063e0193336657d4d094d9dd841821063c019b9061903fb2e201061a97ecda018f2174dcba85904da15e0192d0fba748046812b819f133b3e86237a32ec7b263e2ed0019bf068e81a32068ec19e0067841a3c068f419e4068d419e50a924262f067a418ae0720747af7a10679c1927535067ac1929536063b19c90c5fd9aa12a0a32f068fc193d194e4ba0cc01a61564065d0197956153753853a53b53c53d53e57e0019be068e41a31068e819bf067801a3b068f16fc2a080678c1a34067901c59f019e1067a019e6758321a05ba41925067a5bb41927534067a819ec0cb74380568c021cc9c142866f6b90019ba068d41822068b41a36066ec19bc068dc1a385bb7f10a41019bf068c019e06a353406d42806f0679019e27aa6e677c064894c019e66ea4a3064914c418e7068e836a58e0153c5bb5e2065b548d2a81875062d018a1062d5b9d2ed3a8eac1a3a4b54ac061d0197396421090419754b94be5355345334bb4bd4bc4e4 0x40067e81a75069b41a76067ec19fc069dc1a785fb71666f062dc19f0064b819b6069c1dc81866065895c01964068841a264f828192d7794ed3c700d6421050d55f818a7fe421090403a5088100fe945041a2c0629c18a50019f5069c01a68069c419f6067dc1a72069cd7d97444067ac1929066c41a6b76d06184193d56b064fdeec19fc068845064a06c129ddd01a22060cc18b2068b81a233d006298ca018a30d9a8a4f300d94210539d0c00067cc1a6e060ec1a66069bc19f4067d41a70069c553df9003b659410649819ae069a1da8183e5687b8067e41925ed653290528fb65882411818ad4f81e037a3ac7780d998fe819bb3fc7af068c8ce40067bc1a6a060dc1a62067c019f1069b01a6d5f044b7e0067941923062d819ab0699419f8767060ed59419fa7b5067d819fb06488576e067f01a60067f419bd0668cc2f9113dc6fcde4eadddfb6590a416643f8066e5eb419bb068c0d9819eaeda532904720cd8187e3f93200019ec0699c1a3f069a019ed067b81a69069a8e219841920062cc19a80698819f5060e019f7067cc19f84ea063ff2eb596c15624be5693284b9067f0ca4fb8433532bc7da43a0403b691413282f57ac) (cond (Nat.blt j 34) 0x40068a81aa5069f41aa6068ac1a2c06a9c1aa806c0662c1a2f064f83fb72201067941a7f063ac1a327a1061d41a2f57f068d4193c068cc1a3647033d00a85410772e952410f975a942a055f568d69018e37226f446b3f811ebd6ad5a00068941aa0069e01aa1068981a2706a881aa36260670615ee6f0181a2a064e5ca419e1069ec18e7068b81871068ac196d065bc1a31469731064e01a2f063ade91cd51b178d5dd1ab17610e8175ba42a05eb11910811ad4e5ce818b4068e51b51bd1b81a3b5f60c75108057896c41a71d84e92b040068801a7b069cc1a21068881a7d069f8189c064d018e7066f01a7606388186c065a01a2b065a819330c19213e0068e9c9418e66a300dcb7105a8d9cda91a95a981a30067f9a9c0069e41866069c41a7a067fc1a20069ec1a7c5ff0606819ba069d0186a068a5f912c018bb7ef062a978836e9060d41a37068d56ecee819693ed7a647b64c82413e267b0019fc069dc1864069bc1a78067f419fe069e41a7a5fd798067c8b7ed064c018e3066e01a7206895dd018685720689df881a28064bc6dd2bb65b90ac1068a01839062e01a34068a471ee30b069b019e93510948c7ace94edde8ce3d9c419f74253730679819e8 (cond (Nat.blt j 35) 0x1001a3606ac41aa9068dc1a3806ad18dc1e01c847627f8068ec196a067c81aac062881a3c06989d983065a41a600698c1a657215f46286f4067c5a996f1d8d7841925cb7d94b0558c1ab85647e45ad001a3406abc1aa706ac01a35068d81ab106ac81d81c02068e41968067c01aaa062801a3a065f0197e06981a901967068f9bf52881923067bd6a81a3b065841aae5b9067063bdf8d49c1929067b418f1532001a3306ab81aa606abc1a34068d41ab006ac58d01d41bc1967067bc1aa9061fd6a41a3f065981a6050447a73f7f50667607635f16fe7ab7f91ee3674e56765ba52c1063bcb068a01870069ac230197b2226a73bc46a1c0068c41aac06a901aad068c81a3306ab81aaf07306d0659419ed06a9dea4187d065e569c197b068e01a3d065916d94bc1a3e5247b03ed683c8c46d064f92365701a67062fc18e2363001a3006aac1aa306ab01a31068c81aad06ab98c41c81b16d110659019ec06a9818f2068e5ea0187c065e1698197a068f1cf01963068f5d811dcd909281a6b064c5cd4fc018f706080489ec81a6a53a3018f6069dcb00c75340401d4c98114dac36dcc6015a8ed94209051c5cee90a817b45b052e 0x1001a3f06ae81ab2069801a6106af01abd6600a107b3420699019735c19fb06ad418ab069941a6a069ac48549dc941a62065c81a69069b01a76069c019fa56d069b81a6d2af069e178c18fa0fc06a840068f81ab906ac41a3f069801abb06af18fc2801e8c062981aba0698c1972067e81ab4062a81a64069a81971069a1da8182025d8819200699c19a6066a1db8b007521404285be97f5899ca018fa4a15fb875d92b0419f5067dc03150d01c5da83a051fdcfc3f2dd601736c5da84a055bc1a6e5aa06a9d506a9584a35e7069c1f841d8c820157547d))))))

theorem ok : empty (outer blk 36 500 37 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 500 37 CC8.ok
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
        exists_eq_left, v1400, v837]
      cases h 5 7 8 <;> cases h 3 4 5 <;> decide
    · revert p11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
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
