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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,true)],[(294,true)],[(1400,false),(837,false)],[(1400,true)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400ee0ef0f00f10f20f30875418042150420100632130402e1d50106e0f20f3007543305d5258ec1301bee325d681073dc9743904210c86010a974180612a5ce81b84c63b07725cca41dc632090505cc8281002f82fc3802cc38c2f17cb87629043943983ae1d601b54c93b0724f64ac100dc93307724c82410b00afcba76390429d90601416320a0429504201cba5439043fae9601ebfd98a07f6484241ebfdc8a0429d04201874921b06d721d281dc876390400aa0ab07f0ae546321a042f02861da4cac10029c2a42aaebb726810b407c0ae066ba7ed6b041f325b4cac100ed63507fb4c86410028428828c2901b429429803b725010edc978043b7262010098763042942981b725d0ca41c987629072ea5da4100fecb4043b65d2010eb9748042dd88601543762b04032a5c01fec976905b087542804032e9dc10ec965807f7188241494c5882c10875318065d758ec1005432105d4e58ac1cb75329072ea58a410eb7548042a58c601eb7fd6b07f58c42410018c194198f07106b00cba9506e9f25ac1cba8769072e58ca4100c9633077258ca410edba88043faea2010eb965807aff72681fdc632906e9f71ac101864000027c10ed965805c00cba9307f658ca41cbaed9b07b2bf66c10fecb5804038f4114cc59869b7403400001fc1876a93b041d8c8601d932109061ea4ca8100720928b32ebfb6681383ee9d6015530a76218051d98762904d00000003c1000001f04000017c1000008f0400002bc100000cf07b661da41ed9632904000013c100000bf072eb662c154a963a0772ea4a410ba87580402a1d8c1876a92b0772e9da410ba75480402e9d501547621a042e950601 0x1007a87ac7b07b46d87b87bc03658d411ad9876329043f84c07c06d86d41900372a4410600b00b10b8754804321d52010ee1f300b876306e1f65ac1b87c96b041fc6882a83fb722011f200dcba3072eb65ac1dcba909047ab2df65ac1fedba990432dd5201b7d965a043b6dd20100ba74205d0ea4ac10f30edc848043b6d96010edb8480612e94e8184ba63a058caa42c1102dc2ec2fd4c6a42c1164753a92b0401b01a31b11b21b61ba74b621a05d2a486815ad8f64ac1cb6d92b06132d8e81006a06a46a85f45d06b06b551d8c6811ba1740098765046b86bc5e6eb259681754a93b05d5324ec100edcb4043b72d20106907c0edc758043b6e9601b8c965a0401d504c100b74110402d0c501b4c763a071db64ac100ed92507b6484241fed920907fb484241863921b058c6482c134680686a1f25ac1a87d96b046803b72a201feda9290729f65ac10eda758043b6a1601b4ca73a06152a4ec1a73d21b042e15020124016716816916cbaedc8a06ea365ac116ec87d96b0552a18e81b4c873a042e950201547310a061ce486c1004f84fc00000fc113f1601611620a96218042f42fc2dc3805903ec59438838f72ea5a41cba9639045b43b72e2010087544042a1d5201583e1800eba84043aea120100a984206125886810eb84180472102cc28ecb9752905d658ca810664c185465882815038560f75c2e5869306b55b06e641c1d0e60e3061004b84bc4c04c44c84cc19419036588601009621204025885010af133134dcb8769041b8025484410096510042bf2ea546410fedcb80421d486010087546057549621a044d82a5d5201dc9752905d6588681b8c974a0421d44201749621a0771944241087410806e3195281543621b0421d0c601004310205d0e58ac14a12a54e8151600dc63305054c8281fed6329042a403b659410a50ed954807654c4241) (cond (Nat.blt j 3) 0x1009ec9f09f49c09f899c9fca809a09b8a8c9a4a902cc9e089942ae540372e94126a1b22aa0620f7582e9c86012ab0eba758047cf7261da4106e0ecb7580772dd8e4126c4c9b41bb72d50e41266cb7d32b07f4c8424100fd935049883b29d601a7c932a07729d0e41ec9fd3b04182ebb26281749e5c2601233d11630ecb85804026a26b26c23f26d23626e26f1eb270fed9439048f04b89c49c89cc99801d8848107e0abdcba939042a05fc9d09dcf00dc963043d838c2ac8f002e9d4810e10edb758048ed51d8ca81b7d942a04182df68ca811ffb64c241234421930b042e1c8601381f03d43b6e160100ba85004023b23d23023f260b74d93b0402dc85011e800632110436a1d60123f260b7d932a042cc9908b21d2a4ec1f932109042bbb6be4ec10e70e8a74d93b043a4215086010074211043a1d06010ba74180432dd0601288f47b72dd50e410edcb5804d00b75160403658dc100b5414044d6d5318ec10089889c8a07ec8a48ac3c01843a1d52011a922d1fb06287edc6a046ac7ec48c3d5c1818c3b019c1a0c86a42c1069cbad93b05d6e8ca8100880888895b0c3ddf0fb00dc961055007f88807cc8847a888888c3983a1a2261bd22722a0e4dcb9629042a594e010a9654805d6a58e8187a963a044846b4e0fedc480580b500d962507b65882411a908431080421cc420184b963a041f5cea486810c43108043f2e1201cbfedaa071369ce81eda75290401ec1ef1b81f1fed96290501883d1493 (cond (Nat.blt j 4) 0x100afcb80b84b883fb2e2012ee2e42aa2e50720a11730ac782b5c0affd9643904ab01b01b802ba2bb000002f04aecab8af0af4af8afcab001d9508123c2e02e12e22b507148917f0722e81f02e5285f44d4ba8ab81d8abc1d052ac07b1af4140965d8682a05bc1f5975c6c02b72b82b92ac2ba2bb2bc1742aa2382bd2bf2e00edc858043d89841bc1c4b801c03dc3ec1b81dc3e8b8c1cc594032a148116c0a50770c1d002b42b62a92b72b82b90ec1642a72bc2bd23f06d0f706e0f50f80a00cb72180420f807007a0a70a40a316a1680b107e0a00730a100ac8ad0adc50f22bb16f2028c61c02b12b22b32b42b52b62a42352b92ba06a0097637045dc1a87a0025d0c4154ad4ae4af0a941ec1b41983fb716010ee1439b15364ec116a0c5421804321d060107c00aa8aacab09fcab49d8ab8abc03b64cc127c2af2b12b22a60622b31700632b92b60af16e0a96528049f09f801950cc10065213041a4321c860127c1a117c16227d75a932a07b6590e41d96e32b04accad02a590601fe3210905e00642110403fa4d4106ecbafe9b044d03f2e1601061 0x100cb0cb41d0cb8c84cbcbe0cc0cc4c901d41a8a8ccd0baccd4a942987d07cc6a43947c4e2ed3223200ea0ef16b0e87218044a003718dc16ee5b0cac12f0143e42ac019084c196c642a07f7190e410a648a84bb8bb003253272fa32832a1641fc32e220cb85439046ec3aea160127e2a02a20b22a1b87ed6b043fae16010b1ebafd9b0402ff32006732132232332432c00a875405c06727732632700cba85042a1506010f20762f90b51e32340a87218045202e61524cac1d987639043b66160100be0be4becbf01e43a0c90bfc1dd9c987439049e772590e412b507e31500bd4bd8ba4bdcbe0be572fc2fd1bb1b90a54218043950860126054edc3a0770c84241987c32b06e1f0cac1271233101dc8f4ab89ac1f7aff26281c96fd3b0402eb2ec2ed2e02ee2b72ef2f0266baed98a04694adc880021d50812f200dc967048261e58ca81148b43847d08f01d878899899721fb5ac107bdc85439043fb2160107800b8cb90b2e52b82e62af2e72e82b630bacac4bb0b809b81f1d1aa07d06a2f31fb16006b06c23e06d2932b02b30fb0ecb718041b8ae4280ae861b90a52b62ef2ec077d9874390661f4cac10a87418041b82c01bc2d50860106b2b00722af06f070))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x100ec4ec83e4ecce98ed0df4ed4ed803658cc10ee1e80f93343b83b91a62782ab12a1212772e807b122249d72ea50e411e53260ea9658041e0194c9c59c02ea4cc1a9edc3a041802f4c0cdb402a1d4810ad00ea8eac3c89b8eb0dfceb4dd8eb8ebc9d42a0dc03aea06010f23b13683b22ee1233622e11e800a96540402a6140107f36eeb9fd3b044d4c8cca4db8032a60010b0c98543906a3188681645845cc1f05d00319090107d17f17400e84e88e8cdd8e90db4e94e98bf2ea7b4ec11692b606c26533b1b82b43a836e1ba0be37800eda95045d49e8be03b6996012fd37b1372fb1bd2215c5859582fc2d429ceac8b61ea50a8122e13f6e9934cac10096303042882fad7259281b5ca64a0418329b4cac1a87d32b048b03b6a120185a621a061298868151a6402e1d1015c2e104201417630a05d2988681b5ca74a07729d8e4100db4db82d4dbcdc0dc4dc8d90258c86011a22a02f0374375cb87639048c82d32ea4ca41cba930904a802e1d46012702e1759321a042e150601004321004d8802a5d401076421805106b2ad2e606c0ec859321a041a41e42e1442010a4dc9763906d725d281749321a042e1d0601874932b0545d08281642930b0616a592810ba851804033733807f33933a32333b33c0a00752ae33f3600b112d1ff1fe26f1b498764390402a5948128cb02a4c8601c98763905b3292b636006a0eba658042ec9f0cbc298c8601ba6c93b072e9d0e4127a278fdc9329049e82d504201270 (cond (Nat.blt j 7) 0x100ff0ff4590ff8ffcfa1081084adc594fa4ae0ddc9dd0910945d91486dc39c7990386f403b64d41374862930b04de4fdc6cd0b4ee81c321b4cac11a1202de1924cac10a8641806d72192810ea139417620a046cc7a1250aa69f659281641930b0403f23f313a3f43e73f53be3f63f71b41c826d3fa3fb3ff2bc0098623043d4ca44e8ea8be45a82b45b06e8c9ceb1912f0616c9c079cef8dc86b09b48c02e94860127213fb64ca413681a81e00b3a7d942a04a88d1c03ed3ee1353ef3e23b93f13f21363ba4caa4fd4fd859cdb942b500a8765042a1886013230b61a63331b506126722a3315c021d89c1144b661c842411ba0adf98743904727c1b71bb3a80ba542805251616900f98f9cfa0eecec8fa8fac690da8025d8cc1f987639061db64ec11214fb6be62c10ed87580483ae36232938db0ce8f0eda548046b69760ca81ed8f93b0403bd3be3bf3b23e03a93e13e22a8006321604ea4ac32f6596812363e33e437c33c3740edcb780501751e0375163236134009863704de43ae952010a3983210904ed1529d8e8132f3ae2fe2fcba8c93b06ddb24ec154a832a042dd906010f5134 0x1010dd0e05fd0e50e908d0ed0f0680eecac90fd0951806c4cfcef8bf8dbc6a01fc5d429c6a4ad88b4bfccc90902a4ee09c44882c07c8acc9d8ae8ae47bc3c150f33af0f2141a4ec04910d0fdc3d47e01803c43d1a2eb0cbcd190b9cbb02c43fe16a5d2810f50fd0f90fa0f60fb0fc010d50d90dd0850e4eb9088ac0ed87c01adf71924c86810bb061128227060010cd0d05ed0d50d90e0dec364c86014290e717b43a43b654c93b04ddc3a05bc6acea43b7196011242ad2b00770fb543632b042d0c86010d63218044921db24ec12eb06907906a06c4224391f607806b0a8321804afc1ebfb60ca41a76d93b04dd403720c410ba76480661cc8241ba7c83b0429cc86010108d094fe1098fbd09d0a07b0fc0da10acfc50b0e90cec8f46f89fc1b45f05f94067210c10c4accac8ad0ad8336b369ca9d93b04fe07b87809f03985942f47ccae46ecadd0c4ad004214221694233f64243ed4254264c7885a83b42e8e890a4fbd0a8de85ec8ec6e90d03b02f003724dc1184c4dfc78eea70cac13f30a3feda93904acc3987802f0394286152a4ac11600a20a50af0a60ae0e10e20e30bd0a9)) (cond (Nat.blt j 9) 0x1011d11d46f11d91dd1e11e46f4fe0bbd1f11f4feceb02e5e874963b04eb10b836a5d60142b33830d98288ce8db48ad29524c7b02b86b05e10cd7448c040ed975804fc953ab12c5c3acc9aa358ca8126838046f4703334714644724734740b442a1241a93fe3f347742e4784283353f60ab3a724cdcda8e0ea975804ba089ea7b71a81205cd0ba5f58ca8116317d145948f4ea6e5f0cac10eb9758065f590a8130516742f0e10e33c490e8ce90fb10c439439c3a0590046846946a46b46c46d402b508c3f4688fdcfb11c11c5084cb8e84fbc025d88c123d362188802a5c860116c4272361a930380590f86ea7b5ac13849cf8cf9325f4cac10118d1906ad1950e119919d1a0f902a0ff83e05f50ecfc8f9caf91ad0c51b09f4ff0ca4ef06b0fa8cdc1cc8e4caccf87f11d86f402a5d501372008621207fb6a5a41fed976904597fb590e4100dc97304ff8ddc2ea086010f7854963b042d4bc2a3590a811330874218045f1d258ca810fa (cond (Nat.blt j 10) 0x1013953988b539d3a13a53a88b93c91a53b53b8fb51b152a5ce8100ba8560544f7553d90876a1d8a4116d0138538938d3913953990a41b89ad3b9194cf13a52bd2813a8fdd3bc28cbec2c02945e0185d52e4ec10f57d0990cba9609051e0e98e942801e4ecc3bcfe0cfce9d3c91acadcfbcfe46cc5e8fec2c8ddad3260e81b4c973a04dca0e588681a87d63b042ea0c601087321805cca582c1a84d93b042ea10601418620a05060c8281fed620906a0f58ac1012c52cd1f52d52d8adcdd92e52e8ee4b9cfa4fdc284cb83dc9f4288cc4de4acccb4cd0d811c4bc002e151813612390b8431804cfc5ccd8834ba84a963a053884e5384d812f404ad4af4b04b14b268cf50a12d8f8d1c4cacca8cf0cb883643621f933f4bc4e04391a10a0feda909047dcda4dae1cea4ac13ed2fb0c7321807e58c8241c7da63a07b6be5ac10129929c7b92a11ed2a52a92ac5847bd34ae4af4b93ae2bf4b532033833a33fcba920906ea7b4ac13323303650b4310804ce4cec04a21ea4a44a54a64a72781eb3d08d2a91852ad1d4b952b88f0da0b8cea8fa8ee8bfd1fd0b52d4d9d284b9c032e4cc14b10cb541804b88b9152e98e812ef863a92b048ed52e9ce8154b863a0498f2e365ac126f0cb875804ae08fa152e4ec13ae3a30a53bb731a90b04025880c13220cb731806dcf64ac1 0x405315325335345364655652250087623052c4ead4e14e42f45ec580fba9db64ac14e83ba53a4f34ef3221bf2c052e52f2765305314fa53253352b007621405581a0ba4b13a85355364ee3664634654b92f72300fc437621a043fc1888c478cea49d4f4ad5322b64745361780fc3ab3ac3220fd4722204360ee06612206f0f00700edba4804932d3a74eb53f3e73e998631090401d8c4010ba731807e618ca41986320904594ee8bd4be46d91a218e482c13b0a73d92b04052452552652733b33952b0b13e8739621a049901902a1cc601873962b0518a0ca582c1013f93fc9994814853a948948d3ac2ad28949949ccd929551d94e810e30065327048949dd3ea61f71ac13f72b40b60097521072ea54a4134bc50990ba4c63b0403660d41987d93b040261cc01494a4a34e013d13d4ee13d93dd3813e13e54842851e13f13f54890a91ec38c6acdc4247547746f4e147a27d3e03bf32c2ec4a05243e142d4303bc0a70674ad0a83e24213e3433013cd3d13d53d92fd3dd3e10ec2811dd3ed3853f0dc50a51e8cb534e04e317532b2eb00edcb6050ad2dc28aea71d6c100d973504d13100dba5706d5364ec129094952147a0a9541805484029504810a432180655358ec1baed95a043ae90601ba4c93b0404e64e84b93ae42a)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x10159959d5a15a54c95a95ad4e42854cc3cd3a95b94d15bcf991f84813b15912fd3fd3a47f4db0e80f8d1b87a12ad1f4610352a5354b64b527d5735743f53f70a53fb3fddca76290438005645655665675690f24ea56207f4e856c53256d4e70fe37e4fd1e656f1ad27b5710a31ef0b70b61f2015954bd5a03c15ad5b0efd49d1f040158958d5915954b959959c3bd3995a95ad1e11e84c47e4efd506f4e85605350fc5234e53384fbdc9762904d9c432b4a91a03bf1314a73f53e21323300d4b89e0de51e95b2eb25d6811a9014fd580a9d5854d15894ad58d5903b3e61d8a415314e23b95665673773be0f84ff0624f737432836436017d4663ba34f1483bd3e010e4af3b83eb3fc1a717f3297658e81b4c963a042e93bc7014ed4f14f549d580c9876209053812cd4b41d4ed558958c5a92f4ee8cc10d4dd51c80364c9413634a0876d92b04a3e006532752547ecba86290473b11771a21783be0b54ea0ba531804dfed86290697618e81014cd4d14d54a14d93fd4dd4e109c03fb64c13ad53a53b4eb4a33383bf43a3bd3e00b03ec 0x405a35a45a55a65a75a85b74b75275ab5625ac4bbcb98769043ae6160100ba9550403ae95014ee1f927d5600eb541805498de159d598ca15896a44b14dcb812889814b03b261601015f15f55f95fd6816853dd6882892c09fd691694c9974b42a133512a1622a22bebac985a0661f58ac15ae5a54601363704a90e84a71a637426e015e55e95ed5f15955f55f959941265ac3f45a15a21ea5765254af4604b14a80af43e06e288c0fd875a6113d56ad6b4ac2ea3b5ac1d986329050d4057657757857956257b5a327956357e53557f27a27b194e09cd4f4bfd4d94e93e54e4a847ccae09fc1f14fd4f93949d93909d42ad38c2bd2e292e1ce81d98732904057557657b5630a208bf14c4057257457553e5765774ed4ee12e53f57a56057b3ac536437561d963209055847cc0258c84122733c3ff0d29499109caf03b2a160156053a2ac4e42aa015b95c15c54e95c95cd1e12886fcff55d95dc3ec8955d4ce93fd5a95a4947dd96310904ff818419419842b23ac3f02284244222b92aa2a82e34af0b87318076a1cca41015b15b55c94e14effb24ca412faa74c93b04ced2ab729cca41) (cond (Nat.blt j 14) 0x1016fd7817845a97956ad3cc1f0453e1ef3f706e4a200eda91045c0aa52c2ea718ec14e84ea4eb016e96ecc896f16f56996f96fd69c59d4f978978d3c15856a93c83a41d41896dd598dcd7b42bd3d85d42f82fccd52d89d85a13cc6883c03843889dc5a45a83b9257b23c57f2d4d4a5ee2f35e50f74a0feba969045d52853a139aea758ec14f70feb84804eb65d358ec1c97d63b0695358ec1b8eda5a049d53c09b91a8a9d1a06fc4843e43ee5cf58ac1016d978d6e94b53803a43a005b05b14745b25b35b45b547c47b5764e45345b85b947d1234e853700ba965055a11d53b51f51dd1f93b8ab458858d3c15e32e98ca41854a63b049a138939c21645754e84ed4ea4ef016b16b56b96bd4c16d15ad4cf2e5d0a41cb973290539d3b005a95aa5ab5ac5ad5ae5b64730645b15685b23625792ac00a874204ba8ab8ab072ad16e2a520ac42b8f343ae9d2015b756737d153d4d0bc4f41b30f5331987c62b054e15b82fca98a9692e58e81442b939939f2e5882410a5 (cond (Nat.blt j 15) 0x10188588d8917b58958996494dd8a57818a93a94d53acff57c53a1788ff934264274ed4ec5e712652937c52a4fd5e31305e85bf63207b00a752304554a621a049a11edd0e98ac12ab53a4eddcba529053954f179979578405fc5fd5fe5ff5e8620621450896818916ed8953950dcfe149168cfe5495d2a58e815bd5e22538d0e96fd5f578d6a17929d318ec1017e57ed7f17957f57f8e5741b5294bd88579d8893894b538d0d0fd56f4ff8ffd7997a589d0e16e51d43f94853843b2e120133d62937352137f4f4dca75290579829d7a03b29d20162287eca6a050fd4c77298ca41462463dcba629054e9886815a62a34f8520753a62b0405f05f25f35bc5f45f5155c57e16bd7e54912e90acfb16d12dd6c97f90b50bd6c0fd4fd92e18843d53e0ea8dad3b0db57dd0ca1fae9a8142b00b9652050bd2ad0c90b90d08810cd0d50943b6dc601017b17b57b97bd6e17c17c57d16ad7d45e5052242c4e75f83a64b24b152407d3f533f5bf42fdcb9329051a17a15d95dd7f97ec4b1794310c86015fc5f05e94a742c42e5fe5f4c8d965a048bf13658e810fcb758057d03215060116736a3f83b247d168fe9632907b6950e4133a00da850050cc3fb61601d87e96b071361ce81c5d874a044d431504201520 0x403b163566d57f16e849653a056910dd94a810199999ceb99a18ed9a59a99ac1ed72fb5ea66e6255f54a146242f5ed1a14636215653ff0b85ff52c00ba961054d88814cd4b55854d0f801815b0037194c100dc65504d56597c632a0771484241b97c52b057abae7f5ac100fd65507f5484241c97d52b05893f7194e41dc6f53b041d94ca01f53210904063763863962c63a62363b63c06c20bb16ed8fd9814817990cd50c842415bd4330874328054d14994c4ec1d2594a811fc421530b05d2594e81dc6530904063063263506563846b42c42d28206243246f4f8472018bd8c18c58918c97ed8cd8d019095b36375635be4f946a42b00ecba1041816d57bd0ad4b57d09fd3d4c4344f324ea54a91acc95698cfe5d70cac1ba6c32b056b8e2754a8ba5c32b056a0c00a75440555ba3b9b75c32b0578c03f58d415e40189d8a57f18a97cd8ad8b1c158bd4ed6d93c53b98d50b53b00195094157e3a15220d08403658c415fd3a263663552057f0189189989d8a5957f62c43f3be4ec4ff4635a12a55a30188d8958997bd8a1862b43e5035f05f32742d4c93f93e8da003fb7101))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x406a26a36a46a56a66a70b75ad5675b86266aa5b64bd47e5be1e456862947f5e084a753a055a56818e16bd7887aae1f18ec11e8019fda81a85a899ada8da902d01c12912947c9884cd188da9daa11ed69d6ed2ad8991f15f97fd8919a18a599c067e67f5626a06a166a6a26a30b306f6206216226a663d6a756762d56847a2fa62563f47b57d56a5692f666456b2fc656d026374a34a41f14a55a60795ba4aa6325a73f962363157a63056e666628019f59f95859fd9c9a819a5a85a882c95897fd881885a958f1a995996c58b159d1e558cbe58918f91e95955a55a0bd598d5a8bed856b5b356c56062a3c21d0c2010087434056902a5d0e011e25a25a1608dc5430906e5f152c10eb9738058fff7194a4106323e36ff54210904bd371bd52c1019cd9d19d59d98fd9dd9e02a05c9ce594a815375f667a67b47f3ed1b45f9431520b055b55c1d4a582c1019bd9c14cd9c59c99cd9d02917cd9dd4e168d4e51ad7d98c11b15b94ed4e98d54f0a1cfa95ac025d48c1176cba75290439dd2a54e8107374a951a040254c5415ab5705fe578621 (cond (Nat.blt j 18) 0x101ad1ad5ad9aa5adda81ae1ae43a58e1af1af55f598d8eda5bd5b36c7f16f12e99b55e87e55f0188fb8c973a056cd6bd0b82809ef25f552c1d5421090406b06b15746b26a56b367c6b46b50e56346b866f6b957963f57a4ac6376716be4ad57b255f19d95f41ad7998cd36e16e057832832c32e10021d0c81556e160eb8438047d96d92d16d599dc4c1b165d8676641ec9d8e9da32d6c06ad6ae5716af6b06b16b20e21d8a15e9af98c5ad59b15d95dd3a12a41a01958d1aec7a12a978d0a16b1af46896a55d455b362e0bf57d3d9995ec7c96c55f080690084102058d98d59d170eb8108041b59d18f57a92dc763e63f660b8c631a0599c06a96aa56d6ab6ac6ad6ae0be5765bf6ba62462d6b16685bd5734e44a506163066a6b71e44a64245a85740eba83805ae05f569002a60c8156f577247a59807b03ae0c6015b0158c19b9166f638b8c653a046317620a058dc7b02a5cc6016371ec63a5b1 0x101bb9bbdbc1b8dbc5ae9bc9bcc48c2fd056e5b66bb6726f66695b767d5b85296756a75f75ed4f34f44f60f44f50e96a24695ea2d7b94b4036588c100ba744040325894145267e4f72694f822fdc92109048f4500ba840044cffaea4a41ebfdcaa043c53d95f406e66bb6eb0fb5213e5b8ed97a044195c406e46e56e66b96e76b06e86e90f90b5199a1bb18fd9cd6b93819ad9f5bc938578d3a53a99fd3b19802fd2b50fcde5781791bd1a915916fca5f34e6c96d62b0403b5894156e4f8baed97a059d99d59d08fd3b88965cf486c101afd68db85b89aadb8db903d02c1b9cfdd6a53e9a81bb47e82ea152013d6a575aa5ab0b16a4601e57d0b1b3259dd38e16a58e812300e30853218048b93a039c4d9bb19f169372588241fdc9629059b59bae31d5281669671dc75329059cbaff71e8101ad9add5e9ae1ae5ae9aec3ac29d5ed68d7b18e9af8fb95fd7a92c95f01b98f52cd5f90c56d56c96d96903ae152010685a45b75b95e05f15f45a81bd5bb5e15f65e366c66906c)) (cond (Nat.blt j 20) 0x101c9dca5cb04f1cbd0fd7c5ba01a8214c820163aa85d63b04ec18ce129d46813b30179dbbc2f17c0eb8601c89c8d799c91c95bb9c99c9c4dc3cc19179da99ca9bc003aea4c167c5ea5eb53c5e72b52bd6a853b62a6e25a15e95fc62e21880288b897c98dcc269a75d63b069d758ac16b326d0c8ac7f82b89914b0c2666b20b8a8d653a057acea406fd6fe6ff7207221322616a172553827b6a423807b07a01ba1c81c857e11dc2ac9810e1d4a812ee01be9bedbf1bf5bf9bfc4bdc67e7226755356a12355f94b35fa20ad421d4820100ed655042f7fb54824101bd9bdd6e9be1be5be9bec4ac39d83ab159e9bf99c57814c56ed9f5adc8c56f0ac97d42ea10e011ea5bd5f05e22676310adfed65290725f596c15f55fe01bc9bd1bd5af9bd9bdc49c38dbe9b81a854b53b9aac8b53bd3e079c3b51b57b9ac53dc3e0f0dba748043ee9d2017215394f76a44f16eb6e06bd0d79d1dd3d03e50d43e93f83ed3f1a8db87f6588241 (cond (Nat.blt j 21) 0x4073873973a73b73c73d16d1296bc7606e76bf6376296344b313363f63a12201cddce17edce5cb1ce9c8dcf05b01e54f5891aedcfd76e62eb0f06be198d83d18f82e1086010b6124753960b04073473547c7367297377387391691250764fd66a6b85af73c5fe6ef6bb6f56ed5fa2f063336462f6252f46302f94afa8d652a04b93fb594e41ed6f53b043e43e807307317327337347351651210726b47386fe6ab5fa56b52c6b756a6f126b52d62f3e56df4680732255f52725f61782ec5f862b5d8fcbc56c18f59bc2c45e89e2e3b69e8150380e101f4666d2734cee8ab49f49faa1758ac1275318520a04072c72d72e72f6f87307311610fd06e5f13e16b07346fa31a9d7d959c9b97c85d0b80ba1acd599bb56b17d189d363b62b2ed63966b0ad176274448e09d48ac2ed962db8edc7a049c09c8553825b882aced9afdaf89e49e82e0c8601c75d62b06e31d4e81 0x4008008901dcddd12eddd5da1dd9cfddddde06a02d566f777b7616ee77c63c72263d67c13f6fa5ad73467b13e0fa57972c5ee07300765460401d90d810f77682b963732532d66c3323a1439621a059fd8e01dd43303351b967700a9430044b03f41f04f0cdd1a03ec63362c3b690e010bc065380369904101db1db5db9d85dbdce1dc1dc46842b8f6f05e777473a6e77756356fb6365a70be6751386f35a672d2832e10e016731360f206266257166672432732c37b32b3300be206f5d2830781383334640f72fb5bd52c118cc4076976a76b73e76c73576d76e17e0ab31bb5dc5cdc1a5b91dc98c98cc01d50d810ba6711346ef5a27290a97538041cd9bc4c83baa359528156c1b82a86ff62c2fa66a62e66112332766d0eda8380402ea118100b84340402e99141660e990a8143a32912e4bc63d0f20f10b83108060e9d068118073e73f76073376172a7627631730a062212f6e276672c6b97676ed5796e55783c4a49e53dd8f549d9d0b6f92a06242fa6266390652ff00edba0058b98e52e0fa0694613862a1a70b8432804e849632a043d062a9f59528152b12e9f596c152c)))))

theorem ok : empty (outer blk 22 500 23 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 22 500 23 CC8.ok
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
