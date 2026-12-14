import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,false)],[(1110,true)],[(1144,true)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1003943c83982e439c2ac3cc3d01d5200edcb6042b13583d42b42b83b6ea20100dba930403f6590100fd635054583c1765d875a93b05d087521805869d0f10f328036a61c100dca8604037261810ac07d79f061062dca75290418818c3b819019419819c00b90e8c87d96b043b21d201c8ed96a0400b50e20b60a90b707b0e30e4009653506a1f65ac107b00cba9304032ea541cba96590401d950810e0078fd96539065974cac1077cb9652907f4c842410bb0093212076a1d4e41cba9329042e1d52010c87548043a1d5201876a93b041d8c8601d963209042d42dff721da4187ea96a041fc1c418aa1f25ac1b87c96b042e9d52010edca88043b72e2010fecb88042b3b2bf66c187eca6a042b372994a4174a621a042e995201dcba6290400a0074067075642842881d94c601965210906ea4842410c8742804321d0e015970053211050dd48681fe9210904032e1c410edcb7805400ba87007597a4ac1c4d653a04310c86010c431080401d0c841317520a05f0c87318040060141b41841b872094ae9f25ac13cdbaed98a04d01d000001f041a5d7800002bc106906a009876504000013c10a76548072ea1da41dcba769072eb662c100a8742043ae9d201d9865290550a865480772594a41ba8c96b040000007f0400c840c187a921a060ea486810b87108042e0c4201007310205cea486810a73218061cea4ac100b8734040000000f04000017c1000008f04ebaedc9a06ebf726810feba8807aff7268187eb96a043fa1d201eafdc9a0403eea08100fea86040000002f0400002fc100000cf041d4c8601076541807729d4e41415320a043b29d201087410805d2a48681 (cond (Nat.blt j 2) 0x4016c13f17917a0700ad00edc94044c80364c94117900dc9330658c84241f932109061e98ca8100f963506e9b24ec1ed8f96b043b83b61d201a65d92b061f58ca81c8eda6a07b5be4ec1feda90907b6be4ec10ed654804c86a42c165da32a04013713812b1390fd16500d9655042a7b6594e41965d63b0659770ec10a70096523041901fc38c02a1d9410f900d952504190196196a4ac10f90d8654804037219c100d921307fb48424106700ed3250403f71941094287004a03b44d44a43f04a83b84da5970cac10f80ef077079dc32109043b7262011280ef07a13512ac987539044a82804ac01231301240f71250e91311320a5501dd3542cc3ac1c84d03b02a1759864395bda876190401d88401150063131701dc66c72029090a8282a4b135004804b44843d04883984b84bd20b0411074876a92b0439c1b84c03a145524c3a5771d7818c19001d884810640ef3490e00600ba7218044b5807387a932a0560b87218043a1c860107d87ec96a04283b27f4ec10a0a7c932a044ac00f60f70f81250be3c1f01e43ae1d20100eba8406ea7b4ec1003c83fc3cc3983d02e04804841d94ca01ed96529040259494107f0b7781844802e259764ec1cbaed9b0765884241005421104e0a87548041901982b021d0860106c06d06f0704372ea4e410700650710fc07274a932a041cf64c842410730640710650fb0f9 0x401ec1ed1e01ee1b21fa17d0bc0be0610e865480460a5146f01a83b724e0187edc6a043c03bb24c84241006ed807f0a21401e61ba1f506287ed96a047b41bba3f65a810078c7c07906dc7946a47c47c83b725a011641aa1332459c2a58ca01064120fedba99041f41e460ec00b874204397ae3e5ac10feb748041fc1e42841ec5a41fadfb69a810a10a40a30a20a5006ec7a06f06bc6f46847a47a84f85ac5bc68c7b02dd952011600f0169dcba909072df65ac12b2eb64ec10ef12407f0cb7218045881c21ee8ca810760bc87eda6a041e81f41ec1e1d2e8ca810edb74806df58ca81006c06c46f82d45e02d84cc4db2eb65ac113b65a932a0401ad1ba1ae1a11af1731bb1bc0bf13e07d1750ff07f177126603982e1952016c4cbb2ea4e410e80e90eaba9dc3b0561210a50a412d0b60fb874805b0b874180448803eea101214603f5a0fb0f5b8ed96a056ed921090536ae3b69a810651306001a31b01a41771a51691b11b20b51331340730f016b0f507507607706d0f10ec00dc961043b03f21d2010fc123875a92b0449401d4848100dcba104321c86010bc0c8654804321d0601c8fd96a0403f2a101fd921090438003f2e841343c32ea4c2410affeda93906ea7f4ec10eb621930b0594a4c2c10f80eda8480540e7417520a043cd100b8744043ec2e104201ba6d32b0612988681)) (cond (Nat.blt j 4) 0x1008e88ec8b88f08809a09a44a87a87ac8884b08902bcf00fedc4043fb726012290c4905b2ebfb66811be0b11ba0af008d898c8dc8a88e09909943fb65a010670fedc68043fb722010fedcb8047e86902c45ec1e85af2e365ac10a31ac0cb8748046f05c994ea42c123f217530a041fc2c8024c84c10a90e50770f5079008b08e48b48808b87c88e88ec6f05e46f43f07d05f88f591f50730fe1621640aa7c6986a01900150c8410617c3ac5b81fc6a12b87d96b042a41946b07b06b46bc6c02b41c81cc1f01ac32dd52011b50edb848061fb6da81b75d92b0402994941b65d92b041cd886a42c174ba72a05c86a42c158210c860117e84ba63a058caa42c12312330cb6548072db64ac174b621a0401fa1fb1ee1fc1e00e60e812c487884b84bc400c9653043cbf7194a41007dc8907e07ac7e46f48948985e45e802594cc11631730e1d965309045a06f459059c8981d950a011bd17917a17bcba9539050854c2c11b417a12a17617b13922674a952a044af654842410765218045e45ec5f04885e88908885b85b44a801ee1fb1ef1e21f01b41fc1fd17e06c13b17f1b613d1ff1b700edc84041b848c2b41844944bc7f41bc21600b91200bb1611211280e81630f21270e70f30f41700f51af1740f60f11750f7221 (cond (Nat.blt j 5) 0x402b32782e02b42b52792e11e506127b225876921b04025884c11b11220a5081fc2807e8a12322c23d1f32e106400ac0af4ac4ac8af8afc2908c88b49e0888b841d950e012780f622d2342711320f01cafc7c48a48ac8c82983ac8d42a0c203dc3e048429edd764ec10fd00ba74204b8d0d4c8681087431805d0ea4ac10ab0ac2bf0ad2bd00aa4aa8aacadc8ac9c4322c22fdcba929043e9b23400a9c9b0ad0aa0aa49b4ad4ad86cc3a44e44807d01ec8907d45dc8b09bc7e43b8896196a4ec11292200fb1e5875921b0479c483fb64ca415439c3a194e486c117616216300753100419c1d4c42012ffb648241653920b058c6482c1417530a044c06feda929044b038699764ec1227cba6329061298c681008f8a98b149344a0f009dc9e09e48f4a946208fc7e47f03e86d8036a48c1873d92b04828c12584a921a0449c66802732a02742672752392a12a222416322307e23b1e523c1650e86b2594ca41d96532907e594ca4196532090594ea4ac19532109047bc6ec7e4369952011f10be0edcb48047c5a1eeedaf96b045d83f038c2e1d0e011e30f90e40ea0e51fe0b843180610ea4ac10b432180402995081ca7d96b06d329ce810eda5480694f64ac1b4ca53a0729764ac173a521a06129486810b87318043bc8e505cc8281 0x100b98b9cba0ab08ccab8ac0d0741f7fd96529041d46cc7e488888c8908e421fe0b41c02e42a92f12e52b82e62aa2f22f31f6274507d08e07d46c4ab08d8bd47e87e07f131e4103b0ad491e0d63210904bcc7806f3f7194e410fa23e00b84bb8b88ad4b8cbbcaa48c0aa8a8c79420b52371e61e71e82641e92682691fb2f51ea1eb00b80bb4b84b88bb8bc09888f4aa08bc8c8aa48889948f8a888e899098c99899d926823f2ec00afca90bb0b80accb84a94bb4bb8816b1ef18a9c8c48b3659482412a81f7264237009632304226013516f1362371371c5a88ccbb48d45b45b85c082402bc2a12bd2b02a22ad1b81b6c987639048e46d802ba27f2e72bb2ae2bc2a02e80681ec2a222c24a2a41ba086d0aac4e45c46d83c87b88d87847dc6dc7e01a4ba86d42b86fc4c402b927e2e6000003f04ae4ab0ae89f8b98b9c8e8898198a808a88f44ec7dc623112f1631f123e0a723b16416a131232168875932b0402a61081165167169849321a041886c2ea70cac1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x4032136936a2ae273dc531090661f14ec1c98752904be02a1cc60100cdcbf0d90ce0bf4d94899b2fb2fe2ff32017e007653404b943b0494ca0be0c98c902aaebb722812f6fed95290721b656c175e7faebe62c1176b7edc6a04d865921b050dd9468118a0b0531920b069f654e8140c5d94281865920b04032a2ef076310804b2f0b4c863a0618e486c100c98baccccbe8bb0cd0cd4328ad8bb49e0cdcad4423c2ba2aa0e1208f8b9071892e51403252ea3322f92eb3333341a124ad719764ac12eb2763352b3b4c653a048e4ade619482412a60bd23aa75d92b04afcada9cf64ac10b43108042e9cc6012bd00bf4b88ca8bf8bc4b8ccaccb04a0b90b94026195c126e2e500876470565150da8748043aa1d2012e63cbacaf4ae8aecba43a09f66194c241f98652907b6be62c10eda7480402614dc1865932b066194ca4106f865d93b069d764ec10ed8648043887ccbfc6aa60c84241ed8f93b069f60ca8100bacac0bb0ac4be4af0ac879f26194a412baa8edc6a045a002ad2f52e92bc2ae2f62f71f90c8e82ea1d2012b41fe2a82b81e31e40771b41b52f714c (cond (Nat.blt j 8) 0x403b73e43b83ab3b937d3e53e60bb06c34dfc7f8288a9cce4ea72ea4824112f0ae33b2e333c239ba9ed2b04ce0bd0aac7dc4e8997faea4a411f81f9ba9d21b0698f486c11829210ea46c1651920b042e10c201437510a0403ad3ae782bc2c418836ed3298e8132e33633100eacdc0ee0eb0dfceb4dc4ee86cc032595412790ae7cce8d3713722fb50ce4cf8dd0e37bfc9652904980b2a53ac2bd3cad8b98ad4b9d23772b6ebf26c10bf346c4780ec1874a953a06e1f71ac117fe8fdb6a04c1a684b653a0654f086c1b65dc2b07f708424100e80d94eb4e84dd0e88d98ebc6fc3b725e0127b3a20a350cbc0261d8c13653662ee2ef1a60b532d33236800a97650460e865380483a100ca97004da4e84dfcbc0e88e8cbca74329045ec8e8fba6a04600de0e94de4db0de8cf8e98e9c99caa81f0d22f1b737b3602e82ed361cba952904c98aacd8402e9d9412b30eba84804deb2e994a412b284a653a06e9f71ac117b3713783790e8743804a24c084310806e9f65ac123ad953109043aa54e0100db0cc4de4db4d80db8cc8de8dec2981cc1d0ce42a1d0e0127d06f3323332bb2e033458be83ea1d20132e139505cb2588424133a26536c0a0337339cba762904282a3ae5a81437621a040371954116e36b0feba4806a3fada81c965209041e0768290c4201a4b653a0692e58e81963d21b048d2d97b4ac1 0x100fd5088fd8fa4fdceed08d0903e42a81ace9543bd3671673a43773a91ed431520b04de47d45a89dc8d5d2e94e8116a0ecb74804984c9844adf694e810cb731804ebc3947ac317100ff0fc0f8cfc4ed4ff43ecaf83cc19520bc3b73b82cdf8ec4ac09ac5c0316865a920a0438c3c438838403ed3b23fa3ee3b33fc1a33732ff0f10a206337013d0b833b27f1a55401d90c011069429d0c5882c198762090403e93f63ea3eb3af2b80ed07e7cec41ccde0cdcdacdb89b0ca02505b82f09e4400fa0fd4fa4fa8eb8fd8fdcadc3b01f4bd0984ec0ce8ec41c8ddcae0cd8d894ea486812b926823c30988ff442770f384a953a040369d9410b82a616600f90fc4f94ee0f98ea8fc8fcc6d42e1d0a010e707864dcc029948c13aa3343712b2364376feda52904cecaccd98037294c12612352632ff00eda9504a93fb659641652a90b046b4df05cc6885f8ee85e0dec03a23ea1710e007106a26c17387a653a04680debe594824100ee4df8f98dfcf9cfa0b949ac5c4bac1b8f12932b33b3331350caec1d02eceb2d32a0e81)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x4043b46843c42f43d42146946a23213f0f00b13eb45c42346c2a232b3bd3be3713ec3e03e137333d32d2be2a32a40e027c276234239fdcba99051188dc2de1ed94e810ea7c3d018032d94e01b74d92b041808f1ced88681010d4fe91890d90a50dcfed18d190c904e4f94c98ff4e949f0f90fa4c832e61da410edb98804036dd94122cc8edb6a04a810e4384decde8036e48c1e8fdc6a044b1d0ee4ac122f0edc8480613194e81010ad0e10b10b50e50e871f91fa12f0e03f337d3741a427327d2fb3a62fd3b72ac0c86538049fc1b87e87ec52aa00fcb840723fb5a81cbafe9b04ed404264334273fa4283ec4344351c4a82eced8fb8de0fbc3fb712011f31f41ed3b42f537336e17e26d2770feda8804edcdfcbd8ec0a949e41a0ee47d07d4eadeeda65290418bb2e94a4119e3e23e13fdc4da73a04ef8042042d4213f44223e642e42f2ef3321240b50763b03e81722673af2f03a23b43a52a3261170505e49a0ce49a49c8c88bc9a0a9321804eac9d1e0631ef1f01f61f8dcba529061ee94e8184ba53a0480ad0873108042d8fd82ac32dd0e0123617726400ba730043b6dce01543921b06df6552810e3 0x1011ad1ea1fb2da81e8fcb6a051c4046847546946a4764773ea4303b73ba1ba4313ed42a3ec0fb1421cc86010740cfa8fb8fbc6f43851ef729cca413ad169425011c91cd1d0bde1ea54e813b61b63be0712294231fd07f2f4da8752904046246f4634364644284704711660f70b83f242a3b44733f13323b03e43783f63e737a2e53a1602063188ccdb8bd07e8ef0fcccd0adcaf48c8af87e0b8c713f1601fd3f71fb4201fc0a72f232743f2274210a6011851b91890d518d09d1bc8e170623301650f60b74292a83f23f03313e33e43333e63e70e62e42a92aa2b32a23ed23a0a5109f14c6a42c1331cbad95b041901ac043e43f46c082d1098f84f90ac0fa8423a010f51a90f90c50fd08d1ad1b08b8da47d45843c8fb5378ebccb4fb8edccbcaf8388ac8fc89e08b6e3b71a8113e1f213913a) (cond (Nat.blt j 12) 0x1012c51d92f92c92952cd1dd381006e3bd26937c1344794202e30b87328050dd94a814792e02b026a3bc87a952a05cea54a810e84b03b3217650a0772594241fd96509040325d94100a9534042a83f2a12013d0bc7b4c973a04990025cc9c1d972109072bf65e81012892bd28d2911a12c12c51a8fc4ba46984dc3e01850151b1090eb8b90cd0ebd09cecc6f8ed91183fb2d2012e5429243f2d0e0100b8432044b46429011f92ad1fd1c92811912b12b46884cc3d1d31198fb4b945a4db91a1080da4ebc6e8ea8b808d8ead08cecbaebf66c13202e13bc0bf36c3af42d42c1e02f52f72671273b243158817512e17f1c617b16036f2f2373c65ed2b06e3fb1a81423b7eca6a043b2a1201423127011e51b11e91807c43908b8dbad3258e8113a011d90ed28d1dd1a91e10f1294d850f85a04c61da54ac12a62a712a0d0fce84e8a597486c136a0e0376011cd2811d119d1d50e5285288d88e945dc4a03a524231b63a41af43b3e243c0fd3a84223633f54353f633e4273a7cbafd9b04fdcfe03b2e12013f82f41ea3f93b03633730b329288e9cea43d87dcb6529043b5812112b1200ba7438041d4fe0fe4fef729d0a410eca73804fe9ce988681 0x10088ad3254e8106eec9fd5b041b005264eb5335274fa5284ec5345350a52604f31bc4324ed4ee4ef33807843a2e10a4321805189b4692e1ce810edba480445264e6079541e1a429061987d52b041841c019018ae9fb5ac10650660674f1064014813954b54853d14893994b94bc1fcca10b13b53a11c13a4cc93b83b53ac6bcad86f171bd00eb98406d321ce810cfe9491cfdc6509059072013854a53c13894ac1ec1c8efdc96590509ccb41c12ebfdc8a050818c87d52b07f5484241ebfc98a0725bf56c1013d52e94893d93a52ec1d12f12f47e8c9e61484241008532504e113853be9ee14e814cf26e3b71681013c12d53f53c53913c92d93f93fc1bd3cd2cc59d2dd2e0c8819b25b716c100dc9530661f54ec1c95210904032618414b5060dc521090403659441d532109040354c941873952b052cc2a1c860100c53250661f14ac1452feebb2628100ed65506e9f14ec1fec965906ea3b5ac10fba748052b6ebfb2281c86ed5b0404ba4e74bb4ae4bc4a04e96453e62723a50fd4a242b2ec31290fb8bacaecf9cfdd2f4fe10dc9632904fe0e84a963a043e8ef8da0b146a87d52b0404b64e34b74aa4b847c4e5550e0e98f889b83e51f8ba12a083ea3e32711b72ea5641ba9ed5b049abb54842417658f54ac1)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x1015d94ed68d5dd5a95e14f16916943d55e47e54f939939d4fcea372594e4107b603ac29c7e52952b43a82b0bb97c52b042b8bc96d53b04ece1ea58e81321650b044ac553c327baed97a04a974d52b042e5d0e010e03290e9015b54c95e95b95bd4cc3b14983fd1c402ea1d4156f1ef5344bd0be4a01f036d3274a90a97218052a725f54ac14a91ac276a73d52b0530f9dcb876904bf838e5cf54ac1325b8ed97a047ca7d52b07aff72a810158d5c14dd5955c43894b0dd42c41b0dd003f655410a20afb87ed6b042d43943fae12010600f2282c8d84056c56053356156e0be562371091dcdbc2b02b43015ad4fd4c95814915b02d14992bcdacc34914056a53e53153f52356b56c0b35254ae36a00d54250725b54ac1c96d54b049211c9d2a58a81014e15954e54b14e93f959959c2dd2ed08d48129d2a4d95484da92f83a12fd3e8da42913c43d52e83c92f42b212e9ce813380a90e936746fd54210907d5084241ca7d54b043a12f02ad085942c10a964280765bd52c1014c13d54f54c54914c93d94f94fc2bcba0fec5cd3dd3e11fd3e4d882881a1190d84bac0254c941863952b041d49a13ec952036d4f04fe0724fc4f1d986509042890c50cc037255c106306a06bfd9876904a0795030ab4b353fa7c952a044 (cond (Nat.blt j 15) 0x1016dd5f17916e16ad6e55f57957984d84b0efc8b96955fd49d4a1680fa43b168921a42622d5bd4f53d06954d4cf802a58d811b84095a02be0f27c3b49ca9fb71a810fea748061ee54a81b87d52b07f1484241eafdb8a076e7f16c1016b95cd6ed6bd6896c15d16f16f44b48e96cc48d194fb48c12a88c55d93f93fceed5dcf81388ed88cb2e9d8e414d3a818d4ad3ac8f09a43903aa58f14ac1649cc3d4598eb65cf14ac10fd0eb9738056c0f85d253881d81e371bd52c193c642a0405a756c5b45a857b5a956d5b612606a0ef0b922a56f4f74f83b94bf0be00ecba3048aadd314ac139b0e1495bc8c56a83b803fb2d013a50e60f65c3add0e01974c52b042a3aff71e8100ec974071d354ac10ec74380405aa57e57157f5635ab0fc5a01f45655663af00dc9630460f20ae0b10af0053212046f83c02c82cc0194c9412654f80e2702142d94cc3565520016995e95b55ed4fd69c3e15f15853a9588ead7133214c95914ed3fc3bc2ac3b82c02d6e1f14ac1016915e15ad5e54f43b54fd3a073b70d29c2c05 0x405f45b96215f55e85f65ba6221733fc26b0782775bc5655bd4261295e206f5bf27853157a4c1f89d8d1690a40aa4342055be5f95322a32b012b07d4fb5fb5fa97c632a0771bd4ec1331f5321090548405fd5f15e45f25b65b8560cb96539053fc7b96c53b0405ed5b25fa5ee5e15b35fb5fc16c2f51295700073213056ccff81d4fd01d848d3a0aa1090c903a1cca015bb2b2c9865390714c842414f9017a16b57d57a56f17a96b97d97dc59c847f4274e45af5b053853a3f55b13fa256cce56e3c480d2d15b8282a065b22f03202a40ff00c5425041c048eea3152c127c4fd1384e33b9c965309053d49fc3a57ac2a10ca011210a53005f05e45e55a95f15215ab5335ac2722039d78805e25a75ef5e35b65e45a85f01613ea2395b05a95aa5325ab3f40f7753fcc0096503044dc6cba9509052f03aa54a01c986509056b825a84fc5bd26d0e2016f57a96f96c56fd68d7ad7b04f0b956a89cd1d0ff0e996954b4fa9698fbcbd56ac4bc8d16a32e5942410622780e03bd0f15622760f30095425057843e03b655201b84c53b043c41ebfb5942410b3078)) (cond (Nat.blt j 17) 0x406295ee63662a5fd62b5ef6376381a85f62ac5f157a43643b2ad1c02a5d0812b84602ae1a097c654a04b8c4f8184298753f0ea62a0eba738042d47829cf14ac1018918c58957e18997a98c98cc68c39c5b10b09ed7b15d50c50d94f04e5d2a58e814332b316ffeba959050e8af84e5cba7c54b056e403ae9d0107c07e017fd8b18817cd8857958b58b85f828d09c9d979d5c17a11990c57b44d17a96dd694c07300d6522040365488112600fd655042ec757a0c2fc5c85914d05c44b84cc1e02944e1799884aa3adff5ac107916d3fc164017e96fd89d7ed7b97f17818a18a45e52c53d97a09f57895ad78d0b14b89f94dd316f0b0117904d84e04c4ad8c8819a61f71ac1066eafd98a0406245f85eb5f95bd6256261763315fc4ae4362795bf5675685e042952b06b5345755352a62b312e06c0a61b10c1b42917f41b805f66235f75ea5f85bc6241750a03fe26d07a5be5675bf42812b0715e153357c3c5ac2990d87297817ed4d0a94acb71bf56c112c5fb07e4fc5fc (cond (Nat.blt j 18) 0x4066562a62b47062cfed953907e6194e4136e36fa7d952a04066162666e66263566362766f6701e06285b34730052103049151a32594424156b5b9327651a046bc3a14e9984c954ec03aea18107556d07907443062d56337517b2f9174018f19a58f58c18f98899a99ac6ec56243ae46e5680e20d8fd5a4acd3cd8985c44b802550d411360a2173018e97fd99d8ed8b98f18819a19a46e432b162262346c3f216f0e00e13255b80bf1b01a21af5605ab604ad0a46998946b45f8dd109189bb661da41018e19958e58b18e97f999999c6dcabd8816a18851a85b492344274211a4623571dcb9659043c02f03846b57c02f46b16d04a54ed6d47d05fc7c46ac3e95bd19c7a46a50e17ce12e58e812360fcb848047932ffb6a81d96fe5b0769f94ac1fe521090406305f563d6316246325f663e63f1af4382a75f85a143d3a24621650b4497f57e8accad02ac963556d56e1859c50ba54321090421d0ca012b00ad974c53b055941950f14f41a4063962d1ab43e0b20b32f75aa24284ab84018ad8e18b17fd8b57c58e58e8b9d7cd0e2ea7716c143a5622684394622ba2a40fc53a0664365ad5b047247c3fc5b6 0x101a95a999e5a9d9adacc196594c424162666c6295275e30d5a54c17991dd1d90e50efe594c24101a8999dabda8d9d9a919a1ac1ac48841889fceb94c8ea59a59a97d12bd9ad89199189d8988d14947d138c2e10ca0147a2bc1735b15ee22d84a952a042e1086014ae427531a052a8e9cebd1d53cd6a93e4d00963030401d90801421630b04067a6a767b66e67c6606a86a946956a46b2b86626634e21e66654aa1ed1be5a04641efed9650906196a42c14684ed019dd8f1a919e19e5a95a9973b137e66463f6606391bb0919918598df019d98eda8d9dd9a98f1a91a947d5663d63e37b5e863f37c4a86686381a35d9997e9990b64c202d85abe6194241865930b04021940c163637e33fb64c24137e3663a31645a237b3a24653a4576a7d852a07fb614241019bd8d19f19c198d9f4f1e46366376380a466163153f63f63d6285731e00d8c868f66194e411a757e019b58c99e99b99858cd9ec7b0d2b063463563647f5bb62f3989a619442413c2e9cca011bc1d5ecffc1efb67d4ec1987f53b04dd0dd4cf7fb654241321950b069f64ca81))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x406bc6e96bd6b06be6a26ea6eb23b07c63e5e856e2fa4743da918b93b99848b861d3b4853f5675a7257ed8a856b16365fe4af7025ec4702792f756c5a15d622d01aeda81ba1af1af5a85ba5ba88e81ecf89a89a8d4898f4f919814c14f93f94d93f01a92d12c93f53fd80d5ad481185e84a652a05c01ae59f9ae9aedb9dba01e51c1a81a84f89aa5aacfcd8ed8f94f17e15f92ad1b806b86e56b96ac6ba67e6e66e72370785be5a863a5e44fa2da813fd3a98f6ea548641521930b0539fe54842415385605a000f9655057cc3a48949c51a17910bc36194a015285724f652e5734f706287a652a050e13dfb6be56c157687da52a05486a42c101af4bb18092f8501ab5ae9ab9a85abd9cdaf01b55f56e59d59fd6e83b92ec3b419d2e08896f56cf94c842415b1ba9e53b0406aa6b767e6706b8517f07f58916c035f8622da87609051f034b51fa5b926643d01aa1ad5aa59f1aa9ad9adc89c1a0ebd9f54e8b991819c17e98a8f1fb1fa62262d5ae214ad79c45b843c2652e31f9538321760b055b21daa42c1 (cond (Nat.blt j 21) 0x406fa6b36fb3305345365380aab7d952a0406eb6f86ec6bf6ed6b16f926a0ab4b94ba19acd8f5ad13f59b94cc8ddad9891d6a44b36725ff0d7ed6dd4f58d19dd2f59998b52f95bc8fa1ee94a814fb2ac01ba5bd9ba9af5badabdbdc2a51f446b16b266c6ab66f6a2531235dcba9690418ca94189d158c41c05e14a365b94ec101b99aadbcdb9dae9ba1ab1bd1bd49952ddab8fb13e04652d12d53dd4b88c97fd6c4862f4b66b253b4200ba864804181f0c8732804a851e17d10fc06e36f06e46b76e56a96f16f22620a35ef52547b59aad4a93d4e4f43d6b9011ac16cd9959a1599888c84029d094130cf11d97c95b50f54dd4f41c5d2994a814673d49149549969914d38579d68125a101b81a95bb5b85ad1a99bb9bbc8fc28136a76a83e56326a93e64f22d3c4c6a21ed0a15ab6646ae987d96b0403e615410cfe1a85ac01b5ab8f941ccfa42841d0fa8ec8fbd1c97b8f9cfb92c4fc178bb63e56c106d 0x4072072d7216f472272e72f0e06d66e84726e95676a30f26e26a60f36b956826c56921a881ed8c1a941e88e44c168c2d958729f54ec1112ccaf0de44d51cdccd4ed5b8327456a0b6142e2df64ca810b801bf5ca9bf9b8dcac4f5a8d59045395660b60cb732806df654e8101bedbf1b80cf5b899a58b9a85a889c406f97266fa6ed6fb6bf7277282780b967b67f6e166866b5266e252b67e5616e463257c67d53a66628626e4f96760ba751a90b0549d8c13ac85d8c281593d9599ca58e5cac1ec3a1d460108ce49b58a99f99f406f572272353166753c53e0a44ed46801bd1c85bd5ba1bd9ae9c89c8c9cc2d19e93959d856bc52153b52667952353c57762c066535114941816fcad95994f4b74ba52a059fd4f9588c8adf694a81626062742857e54fd1e006fe6f26e56f36ff7206776b94fe088f54809918a57e1484301bc5bc9ad9bf9ae14e13f15899f138806ef6fc6f06f16b56fd6fe0af6754e06b763e6b86ba6a84635f367167457253053e4fa5f70d88d4ad9dbfb254e416616767221e5)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x101cf9cc9c95ccdcfdd80ac14895ccf6f957856352157957a5a60a30ba2a657c3605a00600a1cbeda8a04072f6f473c73072373173d73e2ae0ef381c5bdd4f15d95846d53ed98c430a5775786b12210a133e6b4560215c56c8bc4ccd5c1d2e966773ba52a065508424133633801cb1bc5ce5cb5c81cb9ce9cecaac3b0b4e26b21c1b9bd1bd55cd4f9abc96ee1b263856e4e45fc6ae1e11b31fe63927e6b13f70095213054f01dd399aa5af218ea4ac1423195bbfaea424107b00a5325053a772be56c122e3f557c5a201c99badccdc9dca1cd1cd4a9439850686ee6ef56d0dba2dfb65a816a76731ba6aa5a86645613675b53b52775263602716ab6a863156763256912401cc5c95cc9ccc3910f9bc5bb1bb5b99bc9b9c07307246f77256e92a20e3097b9bad4d54d06a47d46a8fb9a84d998dc7b07d0072272f7236f67246e87307312a10e26ea4746eb5346e47580da94d957b5aa18d94cd5a89b9b0f46716bb6a46a75a55636a907d0f5281f18c87d0afc2e08ec4c8df04e0447673657119aa86cb65bd4ec1561 0x101dd1da1cedda5dd4b99cbd6b95e420b95ea7da996ad8b16b007667737747752e50650645ad5781ec7d49ce9c1802d96ad6a98a5ac1abc9b4076577276673976772b7737742e41250646356e73018dcb56b15ddcddba93edbad76b35e81eb6e86a41ec2376715a74fd4306722b76e35202ef5a45f75be23e0097630040258c9414a72760fc621950b04af803b655412af1a1721950b06ea754ac1417650a059917c4ac44f7fb6a56415a15ed5a24ea5f25b9a63d92b04ec729b54ac101ce9d9dcedcb9cf1da1da4ae43e9962a6bc61c895b1afcc6a85bd5a22a66734ac57b33c24bdcbd12dc48169042ac53b4f500ba43704dd002ea100153152f52920290aad8f8ab54a16b4384076473872b7396fd7657662b65956ff56472057e56924a8dc899c1680ba4ce52d1684cf855680f05672ab17766f2ac33f223421950b05684cffb67d52c1b7d942a0407607347277352b26fb56557b2f50a533e33c18073273f7337267347607612b14506fa53f57956457a57b1b80a42242d58c1f8bd0252952b3375332a433906066a3362ec14ceccf46) (cond (Nat.blt j 25) 0x407a77b47a877b7a976d7b57b63260a654e8d5d9dbd7bddc16e5dc88b43e48b91c9c95bd57e55d15d43fb72a016f85ed72a07f3a37326ef5ef7387392f8762c4da53a0713618e81c4da83a0403b69541316ccbc3a54842410ed68d8f18f54ac1da7e95b04dfc3b003298d810ac0ca3218043f2dd20100a7327055ed7fc2c95b32e3e5ac1cbfed8a057bb61ba56c101e91de1de4bd81d8556673f2e35a91fd26933483a952a040321cd010c832180407737387a07747677a17a22f207213373b73c5a51f91fa43e6f10712c74ad76073a7353252e50b506573f26676576152e5297630a86318050f9aed1acbf18e4c86816bb43f009632704ad8af84a721b54ac1382a18860101db5cc9de9db9d85ccddeddf0bb04b41b01ac573473573647357f0af7d29dce9cbc7cd5f82e5ce5cfdcecbfc7d148dcf50e4afd0e10ed4a1bad19818d1c89e89eed3214e815e800dc8530618f64ac10ae47c01da5dd9da9cf5dadcbddddde0ba04a41a019dcc5cc95edb6b772b1ef1f04346e71fe6396eb4054ff7d5e82d57942d9bb9bbdbe9bb01819d56ad484aed4911899d95a8339480efb29b656c15f83f6 0x101f85ed5ea1ed9f89f8cccc2cc18835a377c32077d5e60fed958055f5df88e579082f72a53277a037036d01efdecde99ed1f81f84cc42c4181ec9dddde1685de8bf9ded791df48e0317a7225fa4b817c1242396ea77e47d4ec0ee73020c67d13aed9632905788a8cdb8dacc94c9885e11386b536326a323245f05f45f8501ec1dd5ef5ec5e91ec9dd9ef9efccbc2bde17857f7785f84b65e277c2361224ea0ec23747b72e18a1380e95bd27ee542109049fb65b952c101eb5dc9ee9eb9e85ebddcdeedef0cb02b1b57c7756fd5f52f91777764b35bf7782330ff0fba738048cd5d91dc5d1ca9de13983a218e94ac1159d84cd6f09f44c8da0990d94c9d942810843208045d05d4310c82013a43373a8176177178)))))

theorem ok : empty (outer blk 26 500 27 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 26 500 27 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hmem
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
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
        exists_eq_left, v1385, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert p10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert p11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert p12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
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
