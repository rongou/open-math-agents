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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,true)],[(292,false),(1930,false)],[(292,false)],[(1129,false)]]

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
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1003ac3b03b43b83bc3c03c41883e02bc3d02c83d42cc1903db2e61da41341983c43b6e62010a978707800c65250661f196c10875218042a1d4a01521640b042dc2882fc2e428c2f400e30e40e50e60e70e80700e90edc658061fb71a810ec0096427043a43a81b82a03a1d4a017190a96528042a40261d5410b17db0eba878061d658ec107532180614e50ac16b19484241653c42b0401d48481dc42109041803a9c8601b96dc4b05da7b962a043fae9e01a8b965a042a148601603ae14e0185b962a0400ac0ad0ae0af0b00b1642ca1d658ac100edc94042dc1b82cc2d180720ed9658072ebb66c10b3006321205d6a58a8100edcb60429d90a010096325043ae9d6013ae9f71ac1987dc6b069fb71a810edba88043b6e96010fea758041bc2a1d4e013d14c1b43ae1d60100feba407aff66281d96fc4b07f108424120007507607707807907a00000cf041e970a161a07d6c1fa590842416c1fb718842417003190801975c62b040310c9410a97538054dd90a81085321804294c860185a963a06e9710ec10eba858043fae96016a61f18ac10a872180485d90281cb9640905e0eb965805b0018418818c19019419819f10c84241f432109043b725e0106bbaedc9a0437259601009876304190032ea541cba96490661f10ec106300a9765042a594e01327641a0594c842410a97328042e1cca010a8732806e5f10ec1b87dc6b072ea1da4187a965a043faea2010875328065d710ec10eb975807aff72681dc6f43b07f719024100c963304c85902c10a96328040000000f04000007c1000005f0400001fc1000008f0400002bc100000df041d90ca0100c964504000013c1000009f07261d9241216430a043b726201dc94309061da50ec10a943280772ea52410edcb88072e1d9241dc963090485d8c2810b87218061e50ca81 0x4016816916a16b16c16d0f516e0bf17512c12d12e1712c4bc5c83d84c03803845cc4c8c0640e40e50e30e712b0c4ec4f43ac3a03dc212912a1340f9136139160161163162165164166005a45a85b03d1c0be1710bf0e10630e50f30059859c5a05a45a85ac3cc5b02f45cc5bc912d1700f412e0be0bf171201f4380a0620e20e36c3903842f01f80190c9410f10eb0f90fa07b0edb8580616e58e810ea875804393f6e59241eafdb8a04394013f1601621640ec16516a0042103045a03b36590424187621090401d908011270a87428044ab261d0e411220fa160d9643090485d0c2810f3964dc3b0661f0cac1dc321090401331351361371381390f713c0fa0fb07812807612706e0700f10f212c12e073075004d04d44d84e372590e41304e83e44b84bf25b50ec1d432109044b8012e12f1301311321330bb13400a876304010c84810f21351360ba0f4dcba769043fae9f25ac10f406d0fe00edcb4044ec2b03f8388032590c10a80bf0b70b400dc961042f372590241d9621090418a16a58a810b852180402e1d5011350b60b50b30eb753807aff25e814d4ebfdc7a071d750ac1004804842a848faebf26c13d0ebfdcaa072a350ac1003ec3f03f82983fde6048848c032ea1410a700ecba30419c03fb2d01fec96490403b26101ba8c65b043b214e01064b85c62b04193aff72281ebfc98a0725bf52c1fd421090721750ac1) (cond (Nat.blt j 3) 0x4022d22e22f2302312321ba23316e0ea0771a50a80672360098653048d86e87d2e1f65ac10620a71a51a973c962a047e41b61ea58e8106d401e530ba8658042ea1d60116d16e16f0680cb85380448f2e365ac11230b8642804586192a42c10088c89089489889c6bc8a01b04f88ac7a48b07a859aeb25968100cb963045e83f21ee5968117d16016516616753a962a05713b0b75218042e948601b7c965a043b72de01a5c962a043b294e013b2eb662c15d8643d031cc86010f4b8c965a043b2e1e010fcb878045b32ebf66c1fed96490765bf92c106dcbfedaa07f9084241c7da53a0769790ac1007ac7b07b47bfb661da41fd98769047c941620623801e81e91ea1eb1ec1ed1751ee71d0098765047c07c45d458038c6ba8c96b06ebb662810a8642807661902410078c79079879c7a02ea1ce010ba8538044847a4b1ea873942b044e42dcc860113cb7c963a043fb2de01543b2a1e01a8c965a0401b91ba1bb1bc1bd1be1661bf0ada87c96b0432594a011e000cba93047805905f82b43b72a2011a90ba7528043bc1969f2596810053212043bc19191e4166dcba90904021d4d01087321805486a42c123b65902410a9fd9640904495cea58a810fecb88043b29ce01ecafd9b0401a71a81a91aa1ab1ac1341ad0ffc7d965a045b06bc4d05b83f43b71ce010fedc78040372e84116d0e6fedba990436595201cad965a05950842410ca521805d7294a8100a5420042e4025900c19876409041d7fb6502410b764280401d4c9c112a0098757066148424173c852a07236596810edc878061f2596810b8752806e1f25ac11a1cb7d96b072eb652c10cb753805cee90a81b7d965a043b6dce01 0x402a52a62a72a82a92aa2322ab0ab1fd26a28784ab83c08cc9b42a42f00372a4411261e812d22126f13020b13717b2710ba852804c17b0fedcb8043bc830894a54aa7e590c241072071feda90907b6be5ac150036e98c1067009f49f89fca80a84a888a8a8c325952010b62a522a2640fe0b70a61f92670b90a31732690a20e90b75328041fc2dd50a0175a943a0661d50e412c8550c28127e986430904027527627727827927a22227b0fc0af27e13827f2230e57261884241008642005b071701c1906a42c106e328641a0432e0ca01b8d943a0650c84241275a64d93b0590ea42c1b8da62a0432e08601218430a0432e10a01b84d93b04026626726826926a26b1f313b0a026f22d6c9c019c2b86881946a83d86f83843d41f438c3d00290c9410670e1baedc7a042c42c83b729e010e10e20edb87806e36596810c19c1a01ada55886502c10e8105008fc98098498898c9907b099418c8949a07b489c2b88a46885f03987cc7c802dd4d010a10e90ea0eb008fc9809849887a898c18c9987ac1903c42b5b6991c691060023c23d23e23f2602611e92620a6076265449987a85e55060062063cbd965a042af2eb65ac10ee621a90b042e990a0175ba43a045f832d4860153ba62a043b6d4e01b5da62a07fb6992410eda87806a3659681a86d94b041c14e190a81)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x402fb2fc2fd2fe1ece43210904aecc8859261f50ec1d96e43b0765bd0ec100dcba5043fc9b82ea0ca01139ca8d43b045b04e402f22f3000002f04bccbd0bd4bd89f8bdc9a44ec4acbe8398bec9fcae44a01f81fc02a5950160bb48b40218c8010a95218048a429d486010630f12312e100a7654044e83c878c2a83cda16a13c2fd0f60e50ba842804026149c11651671690a934bda10ea42c1141f21aa50e810b863280438c1e01e45bc2a2086502c1301f402e52e62e72e82e92ea0864328043f8bb4bb8bd41c4bd3fb650e410b8432806e1b652c1cb8d94b0432e18a0100af8afcb80b84b88b8c9acb908d83e0b9c2ccba09b03d44b8d0e80a50a60b70a7864a93b042e82e486190281073b8d962a058864c2c1441b81c002b92ba2bb2bc2bd2be2662bf13f16078b8899ca84623613b2a41b02a612610ab421d50a012ae1f316906016a06b2ea2bf1281c1fdd52a4ec10a006106c00ad8adcae0ae4ae8aec98caf07c84f04f400c840c1688b43bcaf82a898c9f47e72ea502412311360eb0b427f1ab60a8448402ea1c010ac1210711311631623c2e848f72ea4e4107907b64a930a042e94ca01ca8d96b044f54c6a42c10c85428043214c6011031d4860112612813312afed9309041a5600aacab0ac84d4032ea0c11a16a50e8168ab9c46152a4ec1 0x403313323333343353362be33706016b33a1f417c1262bf2f90a01a13621f52fc2fe7491b81a51a620ab8aa84a88a04bc5f820e42230b90b71370e13273251761aa17779f00cc8ccccd0cd4af4cd8cdc2d4ce4af8be07e46c8ab489c217d32426b0ba07907a00cc0cc8cd0af09ac2d06c43b259601085cc4d04c82d42e02dc032d32e32f3303313322ba33300fedc4048e0598cd45dccd8ae803fb64c11a40b82a31712270b92cd0610e330032a32b32c32d2b73301643332b816513416716800ca4ca9932b32c32d32e2b632f326605cc58ccc8cccadcbc4c9c999533a1ee0b6749904b401d8c80174bf04b87fc1d8bdda3cce04163132165d9876490766190e4132d00c94c98c9cca0ca4ca8ac8cac4fccb85c03e8cbcacc3f82c88842cdb00d9645047fd96439047b3b6590e4127b16717b168a8c962a0772a10e410ba8218042dc02fe2ff32032132232332532716932832932a32b32c6ff650c241ed94309049d45845d458aa1b252c1) (cond (Nat.blt j 7) 0x4036e36f3703721e137533436936a07700dacdb4db8dbcdc0be0dc4df43a8cc1828dd08b86d8dd4be4ccc7f45dc5ec3a08bc8c099c8c4e00eda9504787a962a0499cdfc9983b6a1601da87649076a1d0e413323232303351ec22f0b336d87a943a043e0036436536636736836936a36d32c2a72a11eb527641a0403623633643653663672ef3683c2b85f0dacdb0bc0ca88f8af4ae04f05f430f5234371085b03845c85f8b848e4afc91e920cfc700d84d88d8cd90d98bb8d9db17836a2242b922532d06a1a133026a1f323022336e00d80d84d88d8cd94bb4d98c945e8da4da8bb85ec9a48943b48985f5d6a18a811f10b87428040190c8010a8632806618c42411c5942e85ac5dcae88c8ae029d8c601987643904da0d9661d0c2413660a7432806e9f252c100cd4cd8f16f33c4003343353363373383392e133a06317e0b933d2e22fc1b62ff321104ecd982cc4e87985904e02ec794ab49c4ca06e86ec6a4284ac48ac6846882ea1d650ec10e633a1fcd987549042d83c04 (cond (Nat.blt j 8) 0x403ab3ad3ae3af3b03383b100a876504c84ecc7d4ed0ce0dc849c9bc9c0df81b4e0f112100da933043b53f9621090461291700d8642807b63e5ac10ed87580449c726f3bb87da62a0403a53a63a73a83303a970eb0cc4dac02a594810eda658044d616990a8100e84e88e8ce90cb0e9441213a81ea32d1fdc96430904d8c3ec3fc4cc59c484037d37f3a03a13a232a3a33a61e83a732b36537026226327a5418163363b300edca404d807e83e43f7fb6a4e41149944c05903f83f43ec037a37c37d37e37f3273a033f3a323d1e53a43283620f723f27626023e64a4819cbd5708eb03e48b06986a9d3b027827745350e85526426300de4decdf0df4df8c98dfc9b4788e88790e8cc9cd849c07943a0ea88f89d48fd10ba742804937f2610770762f11498a1d2a4ec16b72e1da411ed1efdca743904900dd0dd8de0ea82e9c860137c1be225a7c962a047a461eb00dc4dccdd0dd4dd8bf8ddc49098cccd078de88d06f0decce49946e88d49b49a06f4bb01e473a2876a94b04c33c33f0ba7328048844ca7d43b043b29d6011e61e42e61e136a36b077 0x100fc0fc4fccfd4df4fd8fdc8a8794fe8df82847a4ff07a9810312800fbcfc0fc4fc8fccfd10845b8ed0d9c8a4fe08e8790fe4a845b07bcb9c7ecdcd858c3f63fb107a07a402a19141364758432a046b84949d45b86fc6f403ec3ed3ee3ef3f13792e10730087645049cbe61d92412243f33f41363e7225177242b02bca0b0642cc2d032721ab863940b04a1273f80b03fe2e0077003e2e9f652c1a76d94b042e9d960100f90f94f98f9cfa4dc4fa82b0b1f41fe3ed3ee3723611712bb2be6190e411fe0da862804293b6be62c1404138128a7d962a041b8df61924c2c100ef8efcf84f8cdacf907e0fa0db0a8c5aca9219364ec1168066a7d862a041a8a98d00eecef0ef4ef8efcf80c806d47d4f908986c0f94dfccc46d04e0adc4883fcccc4a84e84c9300ef0ef4d9cf80f8cda07ddd6190a811f41b300ee0ee4ee8eecef0ef4d94efaa1f65ac132f3e027a2223e136537f32e27c27d2fa13407a00a874304a2b40732f323d3bd521740b069d484241874a90b044d03b69d601641930b044a29d364ec196431090549d0c68100eb4ebcec0ec4ec8eccc90ed87e0edcdd44a833b4783ebfb6a524116d0652a9)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1010a90b10b50b90bcedd0c09cc5d8fbc2c44e50cc9d50d0ee0fc89d8a1a70742ef3f53fe2a81bd3f72f020aa4543c2bc3290ed08f9cac05dc31a40e31ab0e63f907810042942b42c42d42e3b642f43f4322744333b73f10e12ee2ef3f43fd3251ea0ec3f63283a10731c5d82e14ca0137f0e41a21a53f70e1321740b046a01d4042642842942a42b3b342c37e10be90bcba50c0ed09d90dcbf07b4abc7b87bc82b92bb406b86d4fc832dcca01b7d943a04ab0aa8794f842c900654c1cc7cc04234254264273b04291c6890b0b98ec482734341ea0b40bf1ec1b23ef0c873280404214224234244254263ae42737923b42a1f642b3af2382e62e74c0372e8c12704311e722a1e81e975ba62a047e05b900e71b41632a81fc0660672b21fb0cb87580470fedc880721f65ac187ba62a04321c86010c8742804b8c28c03f83f93fb3fc3fd3a53fe2773700e04223a60edb75804af0af432dd0a011032dc86013b22bf165b74d93b045ac03f63f8b7da62a04da8ff2df658a811a5168138 0x1010fd18118518918cde0cd9199094e80de8ce0cac043c43e43f46046146230946542346642428cd4cc10bcce0edc4463cb9643904cacffcee8eecfe90c3f7190e41433010f10fc93323fa32b3fb08cd0bc8043843a43b43c43d43e3f52054613ff462420190accd03c10d43a1c8601435377433328b96c43b04fe8fd50ad0bd0c0043543643743843943a43b2bc0e643e3fd4663784294673724680ef3343333320ee010d8408bd9184c8c04354383ab32d00dc96504ea404314324334344354363be43726b43a2f443b3bf3f91be3fc0b81603a926817d1073fe3ae32817f141e26190424140fc8ff038878cffc3f88a88e89ac6bc1bc3ca61fd0ec106f07e10adcad47c0fb02f41c0042e42f4304314324334342b512806517a102d44f49a10dd0e0fd90ace3a61bb3f91e13fb0075324043ec89c8dc9a06b01b03bc1b41f0bc84983c90f03cc3d0c902fe9f650e812b41ed06d0ba064461010ad0b10b50b90bd0c10c4fc02c89d50d09d90d4fcc6a01d4ffc22b20bc36817843c1ec43d1aa43e0a032a0e4329328) (cond (Nat.blt j 12) 0x404a94aa4ab4ac4ad4ae4364af0681b93301a30774b24b343747137e3a54233ec4743653ea0674273e60076546042f92cd2d41dcb43700c632504021d50413bf00c64300573e01b93e93ebba7c65b04faca9cfb0eb07c862b41793212230fec98804ab725bb52c12e32e234dfcb90e3a02adcb8d65b072eb596c12b42ae2a52af2b22b12b52b30128128528928d291295e3f72bbfdc96490529cba52a1198de8afcaf8fdc6bcefcdecb80aac6c4df0021484812e017fdcb854904a8c40feb87804e98dfce9cb8403b2a541011ed1f11f51f90991fee3b656814a14a2460463b85ed4b07b5084241653d42b06e3b59681ed621090725758ac1953d62b06df254e81011bd1c11c51cd1d4e3e547a16934ec10d51e10dcfd49a51f0fa8de09e43b72d6011ed27e2aa3edba7c63b0429cc86012aedc976490460eba538050909b42d4c8601b5c873a051ecfbcde7721d9241011a0546fbac975a04ff4fedd4e58ac10118d19119519c3d11b91b0ab91d11c0788780f0b80118919119519919d1a11ad1b10a923d043543633e0c600da9620460f2351c82d878004624692be0610e547200dba8204f8b2fb6a2813ba 0x1012e52ed1952f8bd0b0d7063012dd2e12e52e92ed2f11912f4442f3d3811f93851951fcecd1ad0c1288fe10f4fed0b4ffcfb8fe90ccfbc338299a3b24743f4473247ad43bf2f32a61f50ac15418404b64b74b94ba4bb07447942b4be47d4a04e23ef3f31c04b54b64b74b84b94ba0732f400ba87204ab4fe02852f0bf92f51ecfdd1dcebd0b4fd963ae3f44313f02f53f92f62be3fa3fb2f41e41e63b0250b0ec571b52e00d32ba0993be3b73bf2f96804b54b74bc6df060062061063012c52c92cd2d12d52d90f92dc1fc93aa4754ba2fc4bb43f4793ad4652028143ac3f447c3f20b87538077194ca413ec3f34a33f76da3e3396baec98a04bd0bbcead21b03b250cb8ec65a07b1bf52c1012ad2b12b52b92bd2c10e12c4b881e52d12d51cce9caed1d8ab8ea06808a8ea4ad4fc11bf7261da4120955628c9cb2af2b82b92bc2bb2bd2be2bf)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x10148d4914954a54b03c51081c01b4ce8ccccb4a8805225235245255265274af5280e13f60f0414ad4b12c13a8ff93d51f13d928038038d2d8fed3a13b13b43991f42e9d4e014b40a7531804032e9d413f547f53127e32f4ae3b926dd718ac1ba7c62b04280fe12e83aea0e013ef83a721a054c5902c1b8c753a042e0c4201013e93f1486e9fb5ac1baed97a0428e5d758ac1013cd3d13d53d93dd3e12813e42c90e92a02ac314c86013610e04b84fb4fc4a04ba3ee46c4bc47043842d4a806a46f4a9553946a8ba8d90da114ab3cc891ac3b2e16014b50743ec4ae52717c0a4b5ca73a042a5c860100872120451f00feb85804fc43b2a16013f7feca7690404ea4ed4ef4f4b8ed97a06e1fb5ac1076973d62b0725f58ac1b5c973a0404e44e64e74e84e94714ea0a30fedc5804988edc2c5b4ec4ed4ab3b93bf4b643d46117b00ba852051ecae9298cd0ef4ce11ff1769ce814f716f16c0fcb85804bbcbc8bc769f90ac12f2012f92fd381390b0ac3b74e70832f52ee2e823d011a81f0ec8dd804bc4bd4be4bf4e04e14694e207b7cedd0d065093f84e54e646a4a44793b80744394363fd4374c2ad1acf951e16b87c62b04443a3b106eba5c63b041b91851d01bcbf0facfb01ccfb721f50ac13ed 0x1015b55b95bd5c15c55c93e95cc4b01acef0e955d94d4dc4b8d584dccdd0ef4ddd086a42c14b1327015ad5b15b55b95bd5c13e15c44a81a523a55743b63605754f953012c3643652e84e53ea4e11b3875942b04cafa50842413f133b3392ea33100a632504021d494100a86430769ba52c1f942109047a729b652c1987210906e9b652c116316b17016d75da62a06a1be52c1cbda87a043c6d7298e810f5583b5d4e01edfa87a04053a53b53c53d53f4e75600f960dd158d5913a13fd2d0dd4dc4d903b4d84ae4d80da8b9cddd20086325047ec80f1b5c963a052d8be4f82d7218e8100dc9430721b652c13e4baedc8a061db252c14b042a4b2014c94cd4d14d54dd2fd4e1036236c53b33253c4e02bf36f1f453a862a045c0fd04887b8cd834b74e5168171146a5d962a04bc4ee060c6b0052f5305315325344bc5353529484a736953832f5394bd2f03c398af05dcedd0992b059a1db652c116e0eda5380697618a81fed864906ebb61e81014a54a94ad4b14b92d94bc3a0746532d3635323732ae5333ab4b73784662b62b098753290459cbacdafe61d52411673ae4a43fe1dcea18a810eda738069f659681) (cond (Nat.blt j 16) 0x10168d69569969d6a14c16a45896b16b54c55acfcd6d15d93f55dcdac8d0591c42c42243636a1ed1fa1a50ecb7580616e98e8136a1ab43e3771a437d16437e37037f53e1b01ad0168168968d6916954b56984fc1f855a95675aa5683a14744fa4770be2ff3f05b136823164c091f0fd13f88e14f4de10f96d88b8fc90c8fd8384380ebcec8388ec4ecc057f5a15a25a352c5a51e91a32fe5a852d1a45b036623036829beda6409054ed61a587a942a04057c57d57e57f5a05a15295a213b5a55a652a4f62c18d3842e8becef0fb0d9153b6371271376375293c91e0025884c1362ed9210904d8c5f111e248d803fb2d60100d942506a1ba52c13690feda88052c5da63a042932faa1e8142906d015d95e14815e44c81c483bd52132e2e93e24b03710c610df805725735745755765774ff578131070652dcdb0eb15ecd9cef1480ec8dac9a081843e21ccb4ba14f1d4a814ae00c753604db8dec3015c15c55c95cd5d13f15d44b81b52ad5e0ee8ee55e53f54d01a0bb0dd8dd4dcccc92b0ec8fd4ec5ce190a814af36c46a2ef4e63f636033e (cond (Nat.blt j 17) 0x405b35b55b65b75b85605b91720b10d29d6f0ff95e94ad6f55855eced14b12a94b52bd4c4a3fc26b0b356716b07c1666c02590dc15675e332c4700e742b42756f0e24645e8016c56cd6d16d56d94f96dc2bd6e96ed4fd5e56089212955952a02c54b12b46016c16c96cd6d16d56d82b955b93fa5785a44eb4ed0c875280424231b31b4016b96c16c56c96cd4ed6d05b42b135b73f853c57615688ef8343f4e94604eb5a14373fd5625e043416f3ff4203fe46143642d0630cb75280518518d19119405ac5ae5af5b05b15395b216b0aa1115b55b653a57457f0d2816805b50d558128cff42b0ff949c3f4321d4e0143d1b05bd1af3fb43e42a06036c43343f461463462460016a96b16b56b96bd6cd6d05a08ecdacbdc05a95ab5ac5ae5365af1680a753e161396cd4dd1f91f4fc948c2e1194fd4a3b9ca7d96b04613b0715263694300b938f101b019a1e990e8173a642a04fe005a75a85a95aa5ab1640a35ae3f05af56d4ff7a98f64ac156932122336c224325 0x1016f16f96fd7817857885ec2e8c0c24b05e54274265345e65a45354b35364b85b042953a46d4f742a3b446e4f942e433431432435434016f56f96fd7817845e82e4b096f17914cd79568d4d52dd4e53dceed485488ef85c8ee805ba5bb5bc5bd5be5bf5e01790b82959d78d4c8ee97916894d12d94e13ec35a13bb568535114c028c02dd4d811713bc1703fc3fb1cfe54fcfd55b4acc05b85b95ba5bb5bc5bd5655be1770b62178508d5fd4c1789599680ee54c54c92d14d93e54cdd6e58a8116a7d2b10f258a8163c962a054fdcba9904fe0fdd0a8fd823f41663be2ab5315714ab3ec42d42c262263)))))

theorem ok : empty (outer blk 18 500 19 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 18 500 19 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hmem
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1129 : CC8.value h 1129 = h 4 6 9 := CC8.value_turn h 4 6 9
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
        exists_eq_left, v292, v1930]
      cases h 1 2 4 <;> cases h 7 8 10 <;> decide
    · revert p12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert p13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1129]
      cases h 4 6 9 <;> decide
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
