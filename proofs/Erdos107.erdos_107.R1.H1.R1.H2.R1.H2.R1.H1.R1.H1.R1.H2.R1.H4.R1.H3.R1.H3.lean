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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,false)],[(1110,true)],[(1144,false)],[(2526,false)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004a04a42e84ac90e10a2074865a92b042e195201cb8d96b0432e15201b85d93b04214c8601002c848048448848c4904983e4014c84810b80b906a0765418044a401950d810784c4c42e8c8601b64c93b0402a0c9c1063079cb8d93b0596e0ca81832a90b05054c8281076410806192486c107707864b821a0400a40f20f30f40f50a50f60f8321a90b0419c2a9b0ab703ec2d1f0600fe0ba8648042fc1d908601864932b07e4c84241120865d93b072eb64ec164ba32a043b6d920100dcb6706d9764ec1c65d93b04fcbda86a043b19520100da833076a3e4ec1ed8f93b07b3f69a81cbed86a043fb2de01001bc2f42f83803842e41d880b40b807643280619254ec1001b02e82ec2f02f41b42f838258c842410cb6548041c7b661da410710076544042b41d0c8601dcba929072eb662c100dcba30550ea4ac198643290618ea4ac100dba53041d90c6010cb6438042a195201b6da54a043b6d8e0163ba52a05486a42c10765218066194824165ba82a050c5482c1821a90b041d8c4201863921b058ee08681ed92109072e364ac1001f41f8f0a00ecb748043b6dd20100cb742043b72de014831d95201fecba99040372ddc10fec748071f6a1a81edaf98b071fb69a8100000003c106f070071072000008f0400002bc1071072073738652a061ce54ac1076520806196a42c1009876504000013c10717829d95201071cba952907b6548241421650b041c25508424100d965506a1b656c10b86428066194c24187a954a04037258c10eda87806e1b656c1493ba7c96b0403b7290100ba870040372e841ca7d96b043b6e1e0100ca87007fb6ea6410690fedc780721b656c1c7d954a0432190e0100643270472090c7432804a00b30e3d007654380490076534041d94ca0107632180550c842419532109042dd0ca01874953b040000001f0400000bc1000005f0400001fc100000bf04000033c100000df0594ea42c1865a93b041d95020107654280403b725010054301050854c2c10c86548042dd0c2010b74218061d24cac1748632a07fb64ca4100dc9330721b64ec1874c93b043b721e01 (cond (Nat.blt j 2) 0x401e51e61e81e91ea1eb1f30781bc131135c7da54a0431d0c60100c74340431cc860117607800a6525044f9886a42c10c73108061ce486c1738621a044ff21b64ac1005b06e86ec6f45b86f85cc28c036a1541da8e93b042ea152010ba852807a4c8424100865420428a1964cac112e006cc6d06d45945986d86e02b800c840c11b916916bcba9659046ec6a4c85942c11abe532109042a58ca01d96e53b045c6ea325ac100ba866042e98ca01631a90b042e18c60186a953a0401a61a71a81381ab0a30cb8328042d04f81b06bc1c01c41886805f46ac61b7fed93090596a4ca81821930b043f050fbb8da52a0401a207e218530a0432e08601b8d932a042c2e368ca81edaf93b04017917a17b17c12c12d17d17e17ffed9659044c81806845bc0261d1411a20e40610e6cbad96b041882a4c86011640ba65480418469c02a195c1854a90b041b194ea4ac11690765318045a8389706e0cb8638044d9d2194e810ba0beb8da54a0432e10e01438652a0594aa42c100843230480ecfed92090610e486c165a920a04b318650a054c6482c1b8d953a0450058c5943dae0f64ac1b85d92b043dc32e0c6019652109050e148681074310804c6148281003b04e84ec4f04f43b43b84f85803cc3d0032ea4c100986570458858c29772ea4e410a6dcba959040372a4410a800da957043d1140f13c0ec0af12d0ae98521090402950941cb8d95b040294c941b7da52a042d9d2e94e8107acbda54a050ee14a810edb43806d3694a810cb4218043a039e1aa552810ea 0x4027e27f2a02302312a12a22a312617a0032105046b08d879ca988df72e99641dcba769045905943d899c991487ba64a048f45a08e07cc6ac7d192a4ca810a11ae65ba32a061ed952810089c9d89dc9e08a08a49e49e89ee1e99528122e13c17727e26b27f16055600da655048dea1f25ac1231549321a043b72a20123b00dca530402a1d941cba9329061d2a4ec11b80054321046f81803f081e1d2a4ac11ba07e27a007421206df2952810a587ba54a0432dc86011ef2362350ee2330099c7e09ac7fc4b49c06c84c418818c02642652662671f71f826826926a00eda94043b6952010feda5804036a55411fa26a2371fb0ea26b1b012f1adc96da5b04036a48c11b81e72261e10f71b90ba7438061d2486c1009652307fb654a4100dc953043b694e01531a90b043f150e486c11fab7c954a069f6552811fa00b7434042dd042010eda73806a36552810b7310806106482c173a841a0401be22c22d22e22f1bf1e023023200965330402594d41ed96539042e489478878c3c45d08d07ba6194ca411750f4544903619520100edcb4043b72e2010fedcb807fb6a4a411fdb87c96b0403b69881b8eda6a040258c8c11ec0feb878048c4036e19c1feba929044d803ae99810eb65480401ab1f91fa1fb1fc1ac1ad1fd1fe1ffed93209058caa42c11b01611b10e00076542045843e42dd9520117f2202291ef0076436047b2ddb24ec19874329048a31d364ec19653209045e432dd520100432120489431d086010ef0753218044e44e9d214ca811fd16675ba83a047fc7e03945e2a1764ec14d520c8681854921b06a0f64ac1169)) (cond (Nat.blt j 4) 0x403273282b82b932bed9650904af85d45d85e45e002b53233243253262b62b73273290fb0a82f30fedca8043fcaec9b0af09b4cb06b4bb47b09c07b46bcca4cbc8d08cbfedaa043fb69a010feda880699764ec100dba870449ae1f65ac122f07d22d1f916b00becbf0bf8bfcc8002994cc126522ceda653907697a4ec11643290a112cc7da64a0402a82f62f72f82f92a92fa2fb2fc27f2602b02ed2641e13c2ea0ca012b90ba872804ae80261c941a8d953a07fb654241321950b06086542c1a8d932a042ea08601009f8bb0bb4bb8bbca80bc0bc4bc86bc5d4bfc5a8a948dc7bcb8c3e0bdcac4c2fd0651fe0e80a42fc864952b043a82e1c86010b6b7c864a0402550d41fed9549041dcb8cb821f254a8164c952a04bf03b7192012b55402e42e52e62772e72e9ed96529046948e09f07949f43b8bb4a9f2df65ac100542110402194d412a70ba0086323043b6e9e01ba6d93b0474cbb1d298ca810eba748043b69d201baed86a069f60ca811f700ae07c6ebb71a810feba7807aff71a8165c832a07723e4ec100ac4ad48add2194a812bf1402ae2af2b12b22b32b813826d9842109041f82ea10a0100ab0ab4ab88fcabcac6df1952810a0fed953904accad07901c449c1d54864c2c100954250402382a72a82a923923a2aa2ac2760a30fedc8804a07d1b523f2af0e213016f1701741320f41ff1a22201240ae0f11bbc7d654a0721f65ac1347b3597a4ec1cbfed6a043f2e1e0187ba32a04321c8601 (cond (Nat.blt j 5) 0x100e88e94780de0790bfc6fc03323a03a13a23a33333343a43a53a63372fb13c2ea33a2eb3aa2a22ee26b24498ac88c0be89bc1e0827c0f22331b42ec1bd70cf4c360079489f592e94a810cb8738043fcccc1bc6fbfa5482412bfa4842416c29952f10fcc7d643a07593a4ac100cacde4de8decdf0cb0cb4df4df8dfc9ecd884d4b8ccccb90e8c694c8c8a4d90b9c99372ea42412620fe2aa3263702f2224864a92b04cbcdc499885d942812e806e48ccfe5484241009521304cd01b4bdc2d00364c94100cb870044b4ea4d8cd941a1128af8310c8601874d93b04333fedaf95b04cf07dc03700fedc48043fb61e01c4d863a0761ba56c100da4db85e190ea4ac10cb7438041c45edd2e94a8100d94d98d9cda0be0da4da8dae1d254ac12fe2af33b1ee17827664a952a041b43af69ba56c1feda659044f88ac7b40254c9c107933e3243322ac0ba87380403b65541843952b050ea54a812f2ed54329042ea10e0117acbad54b0612a54a81c7da43a042e9086010b842180769394ac1cb8d54b07f94842410b300fe955072ebfa6c100cbcb945bf1f698e8163a952a0402be32c32f2e0e95210904b907d36a3a56c11f817500ca8caccb0af0cb4cb8cbcb8c9d0cccc80b907cc2c07d0bcc2d82f8bb42bcba01882c48ec2c838f2eb656c1ed953290403654d410bc12f2720ab 0x4036d3bb3bc3bd3be36e36f3bf3e03e13253753262be3e53653292a60643693491ee0fcf54210904de49947a49f4df8acc79c1f0daced03f6a1e011f91f8c7d964a04eabb6548641643952b042e990e010a7da6f54b0403b43b53b63663673b73b936d3bde542109042bf65b952c136f2220a964280403613af3b03b13b23623633b33b43b52f93693b93a63392392fd27a60cf4423c13c00a8653048e41c0db83b46981c4d94ca4d8c984dacca07b8be89f41c81cc1d02981d41d81dc1e41e81f04bc1ff65ba56c107d07707a07c00eb0eb4eb8ebccfcd80ec0ec4ec8dd45a0d98bdcabcd9c6e0cd9527633a238343ac98c029948c12a6eda6529047ac3a8ee07b0dd872f613f23d23a00a6535046c4ad0ad4ddcf8040c74108045b5d218868132a1ed00ea4eb02c06d9432964a921a0403a43a53a63a73373383a83a93aa1b32a033b16033e2ef3ae37b1b10e3344e8bd0a848d01f131253bb0751c783697a4ac12079c30ad70bdcc84c8c7998ea48681075))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x100ea4fdcfe0fe4fe8ea8eacff0ff4fbcaa0fc0aa8fd4ec0d84ec4b814ea486813f207f3642e43793f03712f10ba8638044e0ad5d32e0e811be37437837600e94fccfd0fd4fd8e98e9cfdcfe46bceb0cf4eb4af07f8bd8fa87fcd84b36e13213327e2a030036a19c11ecf98652904021948c137f222eda8529048e48a0a33b0a322937222a74ba83a043f2dd20107d22422227d0bec4d653a041c7597a4ac1da8e92b045a8cccd9c037b3e93eb37c3ee3ef3333a32b33372750be0aa3e73350c03ea37c3ec3ee1273a22732757c03793e73e83e93ea37a37b3eb3ec3ed1a33a03313a12b03be2712b22b1335337985432904f842a82ac40be2302720ad0a70af0ff0b21b70a90ac0ae0b40ba4308045982d82f070b5fe543090403e33e43e53e63763e73e83e9444d8df4cb8b98fb49b4492150842413ef0b722cfeda85904ec46f89b0ab01a89b8fa09c8eebb654c6413be3f6a3952c10a60a332432b3b464a953a048c470e8da6e53b0402590d41234324 (cond (Nat.blt j 8) 0x1010b50bd0c0ca10d8facc94f90fb8fa8042e4312e02af13d13bb8d954a0403bb42942a42b42c3bc3bd42d42e42f3f21e55cdccf8cdd10cc8d4accfd01bcbd02c8ddccecfe4ac8fe05a4ad0ad853a43a32f81213f60b84600e93b518ec0830dd442b10bb0b50ed0e70f00f20c84218072369928100ee10990a10b0d88efcdc0f80dd0cdcddc4f0dec7b42a03fc03b74254264274283b83b942942b1643ee1e14cef8dbcefcbb8dc10bcff08c4594ac0fc01ac2b8dccac8ec43b71d2013f407a2bb3ac3f3feda529043b6dca01148bcdb8ff06e0dc9d0fa26c3ef2aa37833e33338dccdd8e80e88e8ce9614ea4ac14802618cc12e13670cb85380403b03fe3ff4204213b13b24224234243fc2a73b73683b82e74273211762a90a72e836c0f72ab2aa1b344bc50c4f93fb694e41333322874ba3b04fa4a90dc8ce0cb4c8c0294c9c137537630d91d32d8e8137910aa802194cc13333312f82fa2f71a152482c12312b12b8 0x4047c47e42f47f18747220328b809b4fe49010b11e91ed1f11f50b91f91fd28118caa4fd50ccd8d1c4a99294980025949410ef0b42600ca654804894b88980e13aca8d95b07fb698a41edaf96b04700a8623051f96520907e588424114adc8f82dd0c60123f3ef263011c11c51c91cd08d0911d11d51d89fd0e48b1c42a3383bb46727c47b3f926d33c3e0b7ca86a04be135124343e93a12c3efe550ca4112b12c43247e130b7c964a048e6df2992814220b723400dca63053ed9fd5b04037299c1b7c643a07f5484241c64d52b0404664673f946900f9655050b43d835d95201ed7f96b0430ed74380401f21f947074da52a04043e43f4604613f13f2462463464289b4fe0c98d851a11a4f9c8ecca8294ff7fb6a4241feda95907b67d52c13ff00dc943043f05ecbf4cccfac2dcc8601227b7c943a048900250c9411ff421950b0459803e74354364374383e843943a43b3fe1f13ee37f3ef3a043f42c2bf4203203a30be063341ec28c9a01f0fd06a5094990e97b6bd52c13f842326112c16142e421162d54210905086a42c10fa008432506e3690a8163ba42a04e9c532c10d81b3a0863952b047d6db6552813a2369)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1011a12d92dd2e12e51a92e92ed2f0cfd1fc846f4204704214ad2e24e147b4a14244b132c00edba1050f8fe90aeebb722810663918c7f986539052c12b019cfdf54c842410f71ea3fac86d53b042a18ca01011852bd2c12c52c918d2cd2d12d51a11a4de0fe92e52992e81ec74382ac0ef43e338f987439051ccfe83a4be0c91093e61d0a41987f54b0403e615410bb0f24263bd4bb1377c7843d82a190e01010ed2a52a92ad2b10f10f52b52b92bc1d51c918cdc4eb0ad52d0a903b72d2014312a42a500dca8304dcccc01affb6a4e41611accc8bf0a952e51cd2e8ad1280988fe0a2b93f20b432180528edd324ec14bab4c863a047ed2cd2e91d0dfccd87d49e80258c9c110e37e594ca4143e58c82413ab26f343e8047f4a04a14a24334a34a44a5549d49d89dca852a0e88aad2a880f74a64ab4ae00cb744046f89ec7d92c51952c92b12d12d4cb8afcaa0ea49b498d084b803e0b90047d47e47f4a04304a14a24a32ac22e2390694373654742a94a842627a3693ed3c184e3f8101ecde12ac8bc8a48d84fcd26b87ca54a052cc24852bd2be3333fa26e2e12e02e23ff 0x1012913c93cd3d13d52952993d93dd3e0dedd4bb0644ac3ba43d4e937c4fd4b74bd3be4244ed4e10b6feda949042d81b104210a942180500098427053507ec3b40294c8413354e706858b94cf53d90d8cecb4772ea2ed4bb691a11a4537b07723a0a407a610893fd3f89971974cac1428fed32190403b64d41011f13ad3b13b51f51f93b93c0ac08a4eb52cdc1ef4a43b22f64f54a6209bced8032dd94137a0ad0643f93683382f23fd4fdb65c93b04bbd2f88fd08d9728ca81dcaf93b048d0ba6e3b71a810139139539939d1dd1e13a13a53a92b5636d47e4ee4bb36e4af3e1185b4dbd2fd2ccdc450053211050f8dd0aa44e53a8aa83853c06f0010c85810a943180451899404e04e14e24e34734744e44e54e64a948da51e93a92dcda92af72ea52411683a936a4ba4ae43936c3ae1b74ac0a943280402610dc1983210904ce0ce438078d2d52e3d4c84241ed9f53b04de07a87ac7b0cfccf8046b4b94ba4bb4bc46d4bd3ea0eda868051c4b90ff0fac1a92c4fb1184abc03e58d413e6063) (cond (Nat.blt j 12) 0x1013fd4814854892c92cd48d4914941a850714b93e75294f652a52c4be3eb4fa0e44fc4e34fd0eba878053e93dc389494eac9abe594c2410a900dca610429404ad4fb4fc4fd4fe4ae4af4ff5205213a40664e406d4b44b53e33e44665254f23a55264e04e63e742d4f60bf0e06852884763e918d993a8b07630d6df0602270b13ea13b07506336a61290bdcbe93a0252b1b826d2e24e2013ed3f13f52b53f9480acc2bd38c1b12d0f891953c54949fcf993d42fc1d50fca8c4f4c8d3db29764ec164a532a0404a94f74f84f94fa4aa4ab4fb4fc4fd0a310e801893801a52c12c4efcf811894853b8e854882d11c92f02bcf8cf950a53c868c2ec70bc0720085425050ec6cc8b0752642720d95347f0aa26d964f53b05b4ee2eb43026d22a2bd013d13d53d93dd2a13e13e53e8ae8edc34bd0664ae2bb48e94bac5a82e94860107c1ec0a947c07f0ab7509d49148c9a8742e209 0x1014c94cd4d13914d53ad4ec28cf08cb86e8ef0ef8752a53853e0c05315334e453632852922c3a3014bd4c14c54c93894cd4d14d4284d4e94ea2b432c1b83f92b62b5154a0b53753d37f2ab1869c2e9d06010ba7428054f8cd8e99d218c681561014ad4b14b54b92f94bd4c01f494e547652252737e4fb3285265292273f647016e52017423517016f4733a3014a94b14b52f52f94b94bd4c10b8c84688abcc9ca993911c86ccfd08a14c94e002990c41dcba439047cc029d09c1721a90b04a84ce94dccbd4ed4e004b75255265275284b852952b47b0770d2f91bd2fd2bd3d4c886b91cd0d91a53fa19660ec12220692304b236b0148d4914954992d92dd49d4a14a4eb01d52f54b41b89094c13892b06b0fb4fb8eb939cec08c14a88c53f119d0d0dc858818005235245254b54b65265283ab201d12f0fa91b54b13e54b539c5a53853f519d3acfb83bc39c037290c10c2d4bb4ba49e4bdc5913e82d819c032991c123d3050ac)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x1014895c15c55c95cd48d4915d15d55d81814d89c818562f54a05294bb57a37c32e57b5355692ff3665773212e857dca6d95b04cdd28403b6a101874a32b055f4b90488f36db7eda6a043b68ca01864a32b043b61920132100dca370770c8424136b0eb721806df28ca8114036a4cc136d2794bf3b2b65c32b050fcda8d90da4d9bfaea4e410158958d5913d559559d14901d3ed2b0db55b14994e8edccdd5a4ae50f402a54d41151c8ba4257347436157447b3634794e90780793672ae07b0158158d594e154e118e99364ec1a64d32b041cc1c8053d53f560561315993ed481488abc04ed53b53c53d53e4ee4ef53f5605612cc28b813d52994c8d9cf955994811fd4d94df14c842410a90a027353847fba9c53b0403d50d4107f0fe56c5350d94328041ec1f09889dcc8c9bc3accccbfccd899c025940c11e117b267632950b049b098c99e1f24ca8187a932a055a93e428c99899cea429004e45325335344e5538088c4cbc8d0347c4ec4fd1bb3fc3fd4a02362322372b342f2f223052b4764633a1 (cond (Nat.blt j 15) 0x405a75a85a95aa53a53b5ab5ac5ad077190d0cd07e96815852a96c95b42a8fd0df4bccfc4bfcdbc1b0758ec0af16e14896dcbf8dcf19764ac133643f0601002a48101ba9c32b0405a35a45a55a65375a75a85a907307407206932853d5ae56857c3f93792fb36b1002a5944142f32f1f506742d5680a53ef52b2ee3ec08eacadd6cd3f56c8be42d82e02dc05a25a55a63b957a4bc2f85b13b7014c968168568968d4cd6916956981c01c41bc1994e93ad6a56a8eb10a95e4d5a72e046a5ac5ad5a84b247c37a47d4b00e25ae0b10b2243b699201c8eda6a046b5590cce1fb69a813265b0217430a043a1c86014b12fd22a0ecb878043fb21e01524014a95e15e55e95ed4b15f55f81a1a06906778bf4dd13894c95c539908cdb89ecbc0e84c80fd8fdd3cc32e1c2013f72ab2f087a930a054f2a3654a81014995d15d55d95dd4a15e15e55e8dbd3f4dc0dc4195a2f94bf57e3a057f0ac53956d37336a57b5612ec5a133c4a614036a18c11a2549d803724dc137b2a73168d3b568a9970cac1126 0x4056d5bb5bc5bd5be56f5bf5e05e10ab3a12fa0aa0a13c85745755e55763e75e63a25a05b41245314685ef5a34bf4f057e429466865c93b0579ced558c3b721a012fd0f12bd4bf0f25a03e000b864604a90021d09c19872109042e9c86010b24e90fa2f3015996d16d56d96dd59d6e16e828c1e8856d4fe56e4ff5be5ad52a5770b15e10f94e6094f48f5489394b8139d79cadd38c05655b35b45b55b65b75b90a30a20791d5b13f96f4efd6f96b14a45952dd5d82c17803e1394ce0c5402a1908164a832a0539179179699324ec10edca68072a364ec1014fd6b96bd6c15816c56cc1f41f81f01cccc959cee4dad6e15c969908cb088d81a97854d8ea56d4394eb12a4398ed072b03ad3ae3b33b014053e5ac5ad5ae5af53f5605b05b207c281f41ec1c8cc5595598ee16dc8d55c56fd6954d4ea1088e8839063ab3243746d1d2a7254281cba9509041bc32bf3aa5253f84a63ab3adfeba90904ebcec018c19c05a85a95aa5ab53c5ac5ad5ae2ab37e3b14f34ab5b35cc816e52e8dc16e0af4dd148cce01881a84f58)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x1016997dd7e17e438d23b10b05fb4ef2f63f30753f43f93f64f73ed2225b93a853f2ac3f8017d16956997d97dd7e0389147b4f6096b14fd2f11f51f97e91fd894fb0bd48841d16e0aace9d4f805a35f15f25f35f45a55f55f70e1404e959cfa56a94ed6ad2e97e93d17ed6b17f0fa96d93cd6e55b0ff0ccc7e44fc02194941986210904e950914ed0f588988c2e9d5201a75d93b069d724ec13340edca78056d803b6e941422095cd4e11d50d11dcbb55bc7f47cd08d28d094057b5e95ea5eb5ec5ed5ee5ef0b920ff968968cfd13b17ccfd57d0dfd7f54d4fdc59978edd724ec19863209053c8ed8eb15a8037248c10eb7548041e8ba11cae9b24ac174a621a0405745e25e35e45e55765e65e857b57c5ec5ed0b30b10a858f096ed4e11bd7d4ee11b50c0ce95ad4f4ea9694bdd7bc05735e15e25e35e45755e55e65e70b10b20b00a754e57a57b4aa5eb57c3ed5ec5a65ba12a53746e5f55a94e53b71e95a446c3393f95ee3bc56a3250f92e55a84f61d4f12bc82539ca2ad0ecc85d93b06df2152815ef27c74a852a049a8c94c98c9fb63e56c1a7d852a0481c6 0x1016fd8b58b98bd8c17858c58c98cc3f41b1743c379252d98910e4fad8e080ea36d3661e05f25a84b94292eeed6f95b050ad486482c14e4c64d92b0478d90f64ac1b8ed64a050ac797aebe5ac10189d8a18a56e98a98b0fb0df445fd6313ed0a14b73ee5a94bf3f23f133f4eb4e3018996e58ac19034ae5fd5ff00d9634058dd09806236246255b65b76276286290625bd56e52662e3f93fa08ded8d8fad0952bd7f53b50c16b10c90d98d0ecd8ccfbc05b46226236246255b55b66266276280f20613f83fa5bc5bd42e3e062d37a0bf5e76364ae5ea2e35be45217b5ab3fe47813a4210e762a43013b5fc46f46c429006532705390f4ae3ae5e712436d53c0a137843228021d0cc142fa84d93b045ec2ea1060118a748521a043c0fb29f195281418320a050d911a5b4ca83a0405f95fc5fe5ff57c4b24a33be3e83ec017e57e96ad6b17f17f57f86a0fb8fc0800b8741055c96c5888dbcef56f16cd1b42f0b8d89988188d94e482c14afa85d92b06a1364ac14b82bb) (cond (Nat.blt j 19) 0x406606616625f366366512f07e2ad5f96695fa46b3fd66a62437f2a65fe6271b8225226472cb4210904400b432504242942536d1282282e82270a9226148950b44018f18f58f98fd7bd7c19819859884b01ec6e17d99997dd1a0fe999d1aca8d7ed884bd90a9890df08910e4888036a50c1118857fc2c8498898b99cea50a810a642aa7d942a0405ea63863963a63b5eb63c63d63e128077a87d96b04036ea0814695ef5f05a162d2f833a4654635ec33b5f20fb3fd5f300d9525050c8cd56e0af8ed94c88a89855996d96996d56a56cc06346356366375e863863963a1243e14bd5ee63e63f5fa5f94aa3613620b32a70c9ec3e47e8d907fcd9aa3650a81367017918c98cd8d57998d98dd8e04881c4efd05eb4fb6295f84e557e26d47c0dc6621e22fe2ef3a43f94f5096d5a3fd5508c078be1d4f5018c58c98cd7918d18d58d84801bce9d2f4ef4e4b957b63b5f62f21334e35625f537c57c1e42d6ad7953987e0bdc037194c184a652a04be823ff3f51e52791e81e71e9 0x4062916647647747c479feba95904062667567662867867967a1640b36343eb07066b4a043267f6391313b41ac43c42342946f4704604255e04731c89d9842bed9324ac14204365e32fd12542c22838cb02e190e010eb6438058e11c91d372be56c13be0eb0672292386250eb873804066f6716726745275f106c6654394ff53352b3a7019b59b99bd9c18819c59c99cc4f47f59f589d9910acca90910c17c10e18c58a4066c66d66e66f62067067167206a4f56266636776314e2383e89ed9099f0ca50cd8b53fc7f0ef835ef07443706f43d019b19b59b97fd9bd9c580f906906766267627a4fc67f1e80d7990c699764ac14315235ed4324363a343552752f017ed9a99ad9b17f59b59bc4e42a0f803dd60654f26235b466047542767427812667d62e3a94f51e64bf1fd4655b52d1a15ed4b1300da65304ca85ac7430629ba6c95b050cd3f4e807e8cb8ca1c7548028a99364ac11fb2b20f87990f24ac13a2dc6f95b07aff72a8146607032f7006626636646656666680a12ac46e2aded9642904e850f87e07ee99354ac12ac3ac1fb1f92285f6))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x1019b1ae9aedaf19b9af9b803e42d958d9cd9d168dac59d5399b95bb99fcfe88dda892d5898ff9706f3be63026c26e2f559285289a852981b49b43d43f150f24ac10edc54804037214410fb201c425e85216282613231291406686b66b76b866a6ba6bc1a6ba8d95b056c47f99b95f9ab1b80bc03c03dce32164a852a0699324ac1125c85d92b040372a1c101989ac1ac5ac9acd991ad1ad94f58999a59a95e57eda9d2f1aed49cbac7a11e03ac90f247c0ed6247c98de06095431090402190941864d92b0619324ac10be3f50f4dc8f95b04fe03ae9ce013f873a621a042811ec988063a6a86a96aa6ac6ae66167f6b35f947047423b0643ff0eb864804efd9e0f907d0fd0193aff72281018dda958f8eecbc07f006366a46a56a66a76386a86a96aa1740e31ed66a0a052d63d63e4b04626af1616691bc3e44392385f00eda838050c903b346a3bd16e3b92ee667491fc02590941433ed9fc5b048e1886542c14665fb47ffc52109048e6d9314ac13892367cba88e61e990e81ba6c52b06e3190e810b87318060e988681317650a042e0c4201 (cond (Nat.blt j 22) 0x1019f1ba9badbb1bb59f9bbdbc04a53e5ba1a8d8d1a91bd4998024841410f46e157a57c32a5a666966a00a865504bd18d8985394998391ae5bf1bfdbf806e76e86e96ea67b6eb6ec6ed1b7126255c1a85bc5a895c5bc9ab1abd2ad2d422af6f743b6a64b4352dc06786e66e76e86e967a6ea6ec1b60eb7438052cd8ec756e67e67f5ae6bc6a04f16f017a6aa6ad4a974a862a043d89d049d6c98fd9819892d820770ec4b14b44b801b95b9dba46cc1e99f5bb95c03fa9d364ac14b20ff6806e26e46e562c6eba6d954a059fc1cd7c81ec06716bf6e06e16e26736e36e46e51af0fe3ef4a64370e90bd5686786796e967a5696ea6bd6b76a44ad6b96a72a72b22eb00ba843046a4dedbb90c8c94aa442a44ae36912a0a601af5af9afdb819c5b85b89b8c6b43f02e55999dd8a1b9d9e13a559dba1bc5a88ff5a952e10848e98a445ef43132467c07f2a34a94a53ed1a82a83681290a54ad2a4ba8d94b05cea10a812a32a52a4 0x406b87267277287296ba72a72b72c1651241226bf5ef6715327316ff2c49d4d5cea19364ec11272a173b73c1282c4b440bc6a05f33b10085325055bd4168b4c853a04ab590790e16006b47227237247256b67267277281f21a44236bb5eb52e4e01200fe1b71bf5de4b76e80c3b44e45cd8e85d0ab15b57c19f4e3c5f5047001acdc85c89c8dc91ad5c95c99c9c7c45819dc18c4e03fc3f56a9ae99adaed7a99b1af14b52fdcb1be46f9cd5b999bc02dd91c16fa5ac6e86a96382b206cba8c93b044a539c1d94c2010a832180418170076432054adbe9cc89e1cced3194e816ec0087435049b515b36ee3bb278863d92b04021cc9c11630086325044a458c90b10ba62180451781ab1672c5a372be62c10625e3670b65d92b045bc3ad94e0146101a91bc9bcdbd5a99bd84c42a43c1aad6ed3f99b5ba9780df9bb29b614a816e51350ac1c60eba64804401a85bbdbc1bc5bc9a8dbcdbd1bd46fc4b95f1bb49883b43ad5e1aa1aa56e1aa93ed2b5be95e919d6886b1ad13a99e15ed291add0cd33b06b53f36b656674a653a050d50dbaebe62c10feb74806dfb61a814371666665b937712f130)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x406ea73873973a73b73c73e2281774396e14ff6a26f26a36a66a719ab05bd595cc84a0036a1441366da5210904f89abcee05eb6a3e56c16ad6aa66e67767812c6760ec64380406e57337347357366e6738739223172131219f5bb5791af10b1a817f5a853a1799be5bd0cfc262633e6b672b72d47636656e01b91cc9ccdcd1cd5b95b99cd9cddce08885c44c075bb6eb67c6ec5fb72a6bb72c5fc6a05bd6a15bf1696ba0cb740805addae1af1aedca8fadcbd3997910ad0f9bddbc8cf4c91afbe61d0241874920b057a05e9ad0399aa8eed7c7ed86a045c93a57f2df614a8101cb9b81cc5cc87f16d5b981c04a020e16f24ea7376f11e94e15a20e00ee01af5cadcb1cb5cb9afdcbdcc1cc47ec5a89d04a56d01bdb91b95b994ddcd9c8dbc11adc95a841b4af402e1d0c16f25252a36f76f146e28cd98ecbf56856dc2ea18a010eba86807e618ca411394826736783730670631bc 0x406fc76a76b76c6fd6fe76e77023a1a972a7dad1c91ad5d85bcdadd8d5ae08bd9f100986b66ba4623f41ec3f94230f973d6671ed1f11f26f501bedda5da9dadbf1bf5db5db9dbc8e46a1ca4f7976b37236b47606f25766b56b66346b75f47636b922e4613f80a93b535ae17d9aed4a1e80584680a12073625cbdcb43b6a12012fb843a92b044f369be56c11598d98b2fb6a2817366a80ec863807b3f6a28101d91bd47a5bf1bb47a97dc510cec06f37617627636f46f57657672311a07211c53d66ab6fb7387226ad6ea63d6ae62c6af5ec6b063e6b12265ee46552043900da65104fbc79dbac7a17d909d7d6e1364ac1338c8ed64a044ccbc54bc06ef73d73e73f7606f06f176176276322d6e06fd0cb49a9dbdd79db99aa98a1aad7a17a97d83c1c85c8dbf94b90904ed7b97e17dd8897e57e82ea0c60146b01bb5cedcf1cf5cf9bb9bbdcfdd81d848ac5e9bec941bd1a95bd5a99cc97955a1a9db910d1cd5aa1899aa5799aac880d9d9b13e99b4cb9ab1abce9c1eca91890021908c198543190568c20ec6bc52a5f3420) (cond (Nat.blt j 26) 0x101cadde5de9deddf1cb1cb5df5dfc9a46e0d19cc9b8d1e15d9ccdb903fb69e0147a7386e676347847c47d6234f96756747396a97684216e566267b5a462447100dba77052dcead9a9d2e98e81b74d93b055f508dbe0e81a89899a855b9a80072677477577677772772877877a2641b321de5cb5af91cd5c5cb98f9afd9dd1d9881b89cfd1d11e03db87439053d1dc51b51b8ed1085891bd99d55f19f99fda81a915ad9c19bdbb8401c91dc9dcddd1dd5dd9de06c466be72b6bc56f72c6bd7696e057f09a8db8db99db0df8d944f9cbdbd5bc1bcdbc80772773724725775777261155b9cadaf9da11cd1c5b850d11a53c90dc443f43d0ceedbb36a194a4166c66d4af01c85dbddc5c89dd1dd436b956c72963a6bd4385f943643301dc1c84256b7283f76393bc36366b01bfddb5db9dbddc1c81c85dc5dc9dcc8f46b1addc9dae1d917dc18845f647d5344e54a743076b6b94334317776f66386bb5f843443273143547a7333a947ba8d964a0590e542c13b747d42967d47f3363b2139331 0x4072c77a77b77c77d72d72e77e7a026a1b938709ccdb911e55ddcd1995b95dc5cd51ec347c6e673a6e876547a23f52147e47f6256ac53e4fb56767767673b6ab6eb6ee3e65651356fd)))))

theorem ok : empty (outer blk 27 500 28 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 27 500 28 CC8.ok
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
    have v2526 : CC8.value h 2526 = h 9 13 14 := CC8.value_turn h 9 13 14
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · revert p13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2526]
      cases h 9 13 14 <;> decide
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
