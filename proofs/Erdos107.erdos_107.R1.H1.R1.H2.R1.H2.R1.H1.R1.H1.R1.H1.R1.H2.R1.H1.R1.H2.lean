import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,true)],[(1400,true)],[(617,false)],[(1930,true)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1003e43981d02e83e83b039d10bc2c1d42f41a41d940e80b60fed988072bb66281eafd98a043fa9d601a7ed96a042e536190e907a072073a7ecb6a043e41f32e7b4ac10f607300b8765054864b92b0400ef0bc000003f041a42bc1e82c03bc387661d9241fd987690661f6dac1987d96b0429002590c010ac0098765041901d82b038180764218041d90c6010a30abd9874290766190a4100ca98407650c42410a74218041d084201537421a042a190e010763108042ea58f486c1987d64b05d243fb6e601cafed9a041a83f29d601a7cb94a072ffb66810fcba5805352a3f2da81002cc280e0747c2d02982a3fb590a4106c075381d832a1d6013b2a3b5ac10eca758050241edf987b64b04dfdb64290661f2dac1ecfdb9a043b726201a8ec96a0772590a4100000013c10670a707930f0edcba8043aa1d601a5b643a0772d90a41a8ecb6a0400a1073283ea1d601a8fec6a0697190e81c64ed2b04070032e94810ecba5807b2ff66c10feca580400760635c00001fc15c1d81a018ee61d9241000006f0570064212043b6e62015f6e50ca41a76b94b0429d88601876942b07721d8a410ec8758041b81abf650ca410fecba807b3f662810019da0a8743804021d914100764340401d90c0100188f000002f04000017c1000008f04181200964320402a1d48100d96450432e9d60100a765006e9f65ac10cba658047ba6d94b0450a6421804054000007c198764290429d90e01a7cb96a076e590a4101000000bf050d884281fed2109050c5882c10a87508042a1d4e01db9210905d64c4281753921b06e4f486c10a5310806972e4e8100000003c1000009f061dae52c1876d94b0432e1d601fed9429072fb66281 (cond (Nat.blt j 2) 0x1005dc5904e45e05a82801b40261d8c113a16e0f32d30b01c28803a9d5010a00ea5318041b02d80365d941874d92b043b65d60107016c004f44c43f04c85c5316307d0fe134505a04d76590ca41d962109044d04a02803b6616010630ed87580490ab169537641a042b54dd88681d964109048583e458a1d2486c1853921b054dd042810a853080401641310bf1250f01650f10e00f20f40f51660ef06a0680058c4c02f84903bc4945904d84c43f41ec4981d41f02fc49c2cc3801f84801b01b42d4512f0f30b6b98742906e6190a410e00a20a40b66aa3b6da810b71250b40b907f0b80a40b60a50e1135004fc4b02e84803ac48458000002bc11310f807012c0ba0ec12200a8754044d661d0ca4112b07643080448401d50c410a8543804e0542108041e50e484281dcb9219069d2e4ac1a76b92b06152e4ac1874b92b043a9d0e010762108043b6e160113373f6588641484d3721d0a410e50e30e6004b03e43b029c3b42e04b43fc3bde00ed984043e419029c2e43bc1ec2a01983e8026191c1501f12fd9642906a3b65a815729f65ac106a4c3b7296010087650043b6196010bb864d92b07f6484241843921b0697210e81c8ed94a042d721f65ac100dcb8707abf722810db875807f72e4a4128b 0x1007bc6f06c05ec6c47c07886f661d90e41122206c87985f41bc6d01b9d6e50e8117f1ac1a07f6e1d8a41142842a401eb1b81ab1661ac1771ad1ec1be0731ae1a51671796078da1b06c01d94c811a912170d1b91b80a7536421a041f879803b6e101060068069b76d94b0432dd9601cb7d94b042dd08601987420904c59082810a763180661d8ca4100653230401be1ab13917f16a1bf1b11780661a10f713a16c1a20a21b600edb9404c1a21a3db9876904036e50c117a16d343d8600db92305e7c1801cc6dc1c2192486c1641920b052073441d06f01c9000b9852042a401b61a31761311771621781b71a90edb928045bdd1780ee1311630043213045e01e02a1d4a011ab164ed94329045dc294c86011771781631700075321045e43a83ac3fb6ea0100ba761072df65ac1753b92b04d2c3b82a14c6011a844f853b92b041f2e1f65ac11adcb8d96b042e190e01986420904c5d082810cb731806dcf64ac1005bc58c4b868c1945d41c44c05985e802e1d4810661670edb7580432dd0e0106cb74d92b07fb648241fed9219050c6482c10096213045dd1005983d04e84944ec5e85b04cc4f03d449c4f5d1710e9784fc1801842acd0a206f0a3383ad60b37c2d05a170c1882e818ee6150a4112816406306406606706806a17c0a507c17e07006c13013112e)) (cond (Nat.blt j 4) 0x401f61f72362281f91fbdba7649047f05b88008cc8807d06fc7d48d03d88986147dd32211f9222102947ef6e9d8a41ed962190448801f11bc2310f32236c8d41d07d01d87d9c1f818022f1fc1ef1aa1f01bb1f12302221e91ab1bd1f30f41f51f61f81f2101908420116f1fc0ed1fd0f41be0a10b6ed96429047d42841fc2bc3dc2c81d02c03f02b82b4022c1f91ec1a71ed1b81ee22d1ff1ef1e60b41651a81ba1f017c1a90f10701bd06207b1f11eb0edba58041f46a696dd0e81cb6d94b0403fb64c1064063685887dc58c79520a00fa2c5e87d048848c606f221dcb9209044b8d3c7f02b45ad8429fb6da8113212b1291bcc8edb6a0697218e810088c7c05f87906bc7948903987d802e5894106e1bc0096421047bc4c45f46bc1b87943947e45c45f82e590e010ef1bd1ef13b17f1e60f816207632180479c1dc1d41c72bb6e2811701ea0f8dcb9429043e216e50e8148292972d8e8112c13e0bcb63d92b0403b6494107d1ee07fb63d21b044f001f71e41721b81a31f80ba1fb0776ffb658a4112f1721a4077701be96e50e81006432105500db7650696e18e81b64d92b041d41d81de18e486c1134 (cond (Nat.blt j 5) 0x402ac2791bf2382ad27f0f12661e523a2701702a41fc0cb9858045c07a616590e811712761721fc1f31b41f21e7985d64b047b07e07e802a827526822326923426a2a927b1e213326c16c27f3c7e08d46f09b801d9448123713b1b12391f9481d3729d9241a76cb4b041ec6811243b2e620127444a8b6e58ca41376e508241516420a055859631a042fc9e89f09d72d3b4ac193b421a04026a1f823e23f27e1602701f91611372e58a410a02c544a40c38f34027b2681f623c22723d27c13e26e0bf06d1261b41f72290e823f13f0a87518042fd826007c4c1a140a500db963049841bc29696e58e810be27d078759421a046c76e5d9241a5b973a0432e5d601739421a0772e502410a87318058ca502c1873942b0545cc82810a8510806165086810b613e0e42700e5639421a042e18c601863942b0402682352282291f422a26923b2370ac69622c236088bc7dc8c47ec7f09b42b81d1e2332320099c8d089c5e87888a07cc8a49a04a88e83fb716010fedb88046b02dd71e122923d1b50aa00dcba0061da50ec122a07a1a1dca9629048ac2a590e01348c0029d8d010a022e22b1ef07822a1f31f407500d94250498fb648424100cb98404187b650824107b2390c531080429cc4201066873921b046971761ce81cbfed8a07b61d8a41 0x402e82b52632aa2e92bb2e62b60fb2751fc23800ca857049c49d81b42ac7c03b7216012ea109e49ec3ec9f3b3f6e28100b90ac4a949c0a98b94adc3c0ac83dc7e021a826c27306a2771cba83a4ba06d83e402b023e2a426f2a52e41a62b627d0b506923f1a71830b62240e31ff1a22736039c3bc3a09ac6d4ba76e1d0a412e600b84ab88f0a889b4a8cb88690ad09ec2cc19c7e88f49bc4b8a946948c41fca9c40e3683843581983943883b49a09a42dcaa46e49a89ac7ac7f4886e9f592c11fd22f23122300afcab07c88e8a809acb80688ac89bc9e47e08ec68c8bc8f08c802a14c811fc245f88848f48cc8d48dc5fc1f95879643a04036d90c123022b07b1b7a5c873a0721fb5ac100c9852043b2616010fec858048b402b62a31e92622782b72a90fa0edb968049949bc29ca8c7b89e48948c88a05d05d41cc7c07cc7d47e32bb6e6811ad1752280c96438048aee590824122823c00feca4046f69fb6d2812312a5a5c963a047d07cc4adfb43d21b0661ed0ec1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x402fc2e92772bd2a82be2fd2ef2ea289e0aa85a47805a85b05b47d0c105c8be44847b888070acdb8732904bfcc84accad0ac7721cca4100be4b989d0ae8a94aecbe86f0bb08cc4906b09d4a9caf46f4bc49a46c06acafc6bee61d8a41d98762904790ac4a9c6ac884bc09a46c06c4b8c6cc3c46c858002712b72a22f72e99643109045c49c46e4bb46ec010c40411ac1aa16a0f91e61f84c7a0be0aa8be8ab4ab002f32e027f2b52f42e622f22a2a11601612eb0c58c8d4590bc0416f0a300bc8afc9b4acc9f8ad0bcc6d4b948e47ecab09b8a804fc6d8580ba88988b88a48d08b05a019c1dc3cf659082410c584bb85885b7661cca410a000bbcaf09a8ac09ecac4bc06c8b8820e126b1b3236481d47e088c8a43bc1903cc8e88ec3ec02ee2bb2ae2692af27a2b02ef2e10740e017926a1b22e507523e0ac068302bc4b8af4af09ec8889f43849f87e0a84a8b6e5d8a41283c41b01a82c41e84b01b4bc4b9c2d028448a1dae4ac11be2e585b421a042cff6e50a410cb98afc1b21db2d2c127f149ccf (cond (Nat.blt j 8) 0x403272b52fb2e62fc33b1fd32d2f40692b62e81a7332647fc1b5a61533727c0db13b759643a042f839803383252b32f92e42fa3391fb32b3262f206758ad0b98694bf0cc0aa0c9c7f41ad32fe33527a2741ec2622aa32444222322522722933c22b3c03373242b22f82e32f93381fa32a1be876921b044a4784ac8b9068cbe87e8cb82a1d520122632340beccc1e007654004b91518842810670a85408042fe6150ca410b6347ae152486c11ec004210204295042011e91e72e82e96e592810cba538044894e9d86810fa00ca8bdca94baccac998a98cc372e1da412e122f2e222d2bf1fd00ca0bd4a8cba4ad0ba8ca4bec8fc3b6592012341b22a32b51742eb2ff2301b5003210204bb07b46d8150c42012661f51f11f0643921b04bfd732100c8cbc0abcb94c90bd8af45a0ac479cbec02a61c411e70a974380430e5325076177263db97429047bc2b4be4bec02ff2ec2bf27a2e03201e22f22b90f1383fcbb46a89ecb8cbdc9bc3b650e0144488bb428cb944c83fcb9c5c48e4380c2280c8ac6b05c88a86a86b83b2dd60106d1aa2f82a61fc 0x100decda0da4ad07d8c5d902811f61fd1fe864920b0403783653382f333932433a37923b36b33216a3cac4bd0c98794cf08f0dc06f0cf86f4ac85ac4c82ac68c7a04807984d86bc7a46c07b8dd5a40736832a5449d94e50ac1404a4caf2f6596811266432d4c6011bf2671ed3791ee862940b054ee18a8100dc8cfccc8bb4cccbf8cd0dccd946c8ab06d8bb8da86946a45902d9086013203243253761b71a51f200fed95046bc6a85a032dd8e0165b943a046b3fa5082410ecb658072dfa52c11a800da8cdcca8b94cacbd8cb0daccf44f0b98be06dccb88b8d884a06841e4807d2a42f91a21ba1e0367300329d50106c2f627d2f91fd853942b0451a82fb1a700942030439bf65082410cb9438045a84fc8dc1e89a4da4be8dacbecbf4bf803643313242bf3252f032636533727e2e02f21b13282280eb1772f127832a1362f42f61221aa0e33691a31f80be1683341660e20e50f80e400d8ccc0af8c90bbcc94d90898cd81c8bf41d8afcbc46c0c9c6c4cec6cc6d0a1af0af2f300b9621041aee61cca412200f12a12a300a754604cf43294c601317620a046eb72d882412b22b4dc9620906972592810aa)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x100ec8dfccb4dcccf8ecce95316f23d2eb32e36007e1e59864329041f8622923f3b5248a8aa5b864a0432950e013f2b6596810ba00965450403ac3793383ad26f37f348248dcce81e029d882013a127b65d8a4126eb65d681265d50ca4100da0cccea09a8de8807c33536b37f07336d17636f543762b07b658824117500ed965048efb590ca413a0ba5d64b04de02950c60100e80db4d84cb0e8498cdccd90d9972421f213a36e36f36816f17027100dfcdb0cfcbe8d80cacd84e80988dc9620ae0beccb4d8c98cddc78c6a8db4d98db8da07c87cc2c8237c2e133917126422117f0c8d4e907946cc88088888c8907a079c8e07e47e0e8c7dc9c48e86908ec037e36b33e2f933f32a36037f2613713381705472fa32c3622623762631e21a917e36c3650d9643804e88db0d9878c7c06c47c47f87fc98d9b7d943a042a47e421f61f53a01f426e1a11f22322be1e526b176 0x404223ef37d3e33ae3e44230a30615c6f89d0cecdf8ec08d46fd86498cd89627a42627b0ca763805169b36d707ac3f5db5d964a0419c3f41a1d2e5008742505d00e9865040361d481cbfe98a043fb5d6010cb90fbd529d8a8106600f98dd0ee8fe8fb06f261c842413b33742a7cbd875a07fa484241ca7d92b054e9c86810a0d74e92b06d75d0e8100fc4ef8db0ec8df4fc8ad0f901c8c849f0ca8db4dfced42f4fd4bdc9c470613b7232062a5b763a0402950d0106a0680f91bedcb7629041983c89f0fd07e427403ed3ba3683ae3793ee2b006e23130d0691bd1a80fedb58046a0da0de87fc8c41880190c8c100a7644047fc8acfb86b85bc6ac6c7b658ca4117200cba540432e9520133354a763a046c032d50e011b0b5d874a04aa429d0c2013b71a60ae1ab0b91ac1a900f88ebce8cdb8f8ca94ed418c2dc5f88d09b4dc0ee82b9c44efc300d962505d1b17977c181865a3bc10690ed403e03ad33b3a136c3a23e13b306117c23226b2f933c36e2a43b80ac1f323817d26e402b4f90981823964eed12a84802950c810a543080429508601432b61d6810cba43804fe9643290761fa5ac11a30fed8580615364ac117a0a4210804eaa61d88641a4b762a048a03f2dd601) (cond (Nat.blt j 12) 0x100f890a0fcd1a10e83a04ee972dd2813e23f4132743b92b076dd0ca4132f2e5161b754329044fc046242f3bd4233ee4244633254350e32a6509b4fa4decef8fc1098c990e8efc7a82c8c9cca44f8ca81d216e592810b2f964329044f4ae4b94cad190bbd90ee4ac12b737f3a1a5cb64a043b6e120100531020772fe5ac1843b92b047b8cec5c32d364ac1a5cb43a06d0f64ac11a8c8edb4a04d88fb0cecce404354223b03f63e14364280b63e52e036e3b13e31212681bd2e312d2ae06b0a51222b50a62762b60670b00ae0a12e5543621b0461bd065b76d92b04ae0adc9918c6482c1a4b863a04290c420100ff0ea8fc0eecfc50c0bc90882c07acef4fcd09c3ecfd47a803fb6d012a006d28fd87f42a41801b82a87f82acb94bfc7c42b05bc2b4db8de83fae9601185129437621a04f9c5ad0c3ae9cca411f11f51f2ed87429047c87cc03f63b53eb42a3fc0aa3ff0ec1e53693b70f51c6e401d0c8410a32ed12e42c1f2742d50c601064ed873290404253f23e63b14262e80a6687849dcecc8e1b7099840747cdc4181e061082841ecfec8e834292ea1ef0621f001090fc4ec109429591e03b2149f04c10a029d0c6011ed2e806006a06b 0x1012951c91950811990c519d298da11e06842dc3dc3a03a41dcac0ef90851a51f52891b0f9d1b8be0be44f4dfd344bf52a4c94bf8c98032dd5010e054b862a04932607132533a437620a0661884241862910b043ad0dc84281fed910906932dca81b72d91b04047b46842733e0fc06d2a63b43202ff17816607cb7d964a043b6d4e012fb53b861a050dd84281861920b0404753f04364214763384680f636723137b2b92a024fc50e4ce47f0f9402e1d8c11fc4712772e83e646436e0edca480401d4c441085b8ce9236016f33d011c50f90c8ff51c8cd11903c8ad418c9f0bf0ffccd44f4a90bfc3b0813e0ea3c2f469402a1508113f2f1174747f42a84f81843a05a43b92b04df9192932dce811c046d43a42d3e842e3f946e3304600ee2b17c9e0fa4fed0c4cc44e4ef4a80ac87d428d0cd0d04e8ab90d50d8ec43b6e92012622bf2e0611c0b90a94cf89bcc84ef90f0d98d9cba5cb73a05098507d0e6b8543290480b63371392eb16e379138547310a050fadcf486c1)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x404be4ab47f46a13f1bb1a91b22b4bad964a0448d0e9d8681012ed2a10d91f119d1f52f0df84f0c8898cfd10dd1a4bb84add0f64ac137f07640cc92f8ccc4ad185188ac0ed4946d43a762a043803fce8aeb5d928133e58842412bb5fe5ac12361fe5ac1caed74a050fbb2ff62c1012c91fd1c91cd1d12cd2943fa1db64ac147547847aba6d92b049b72b61d2810ca421806e9364ac10f343a621a0404ab42646c4374ac47e12c37d3b14274393fb06b60ab8bfc3b6dd20185cb74a041907910cceb10fc7941ab6dfe5ac10129d1d119d0891a10cd1a52a0da91e84a0bac1e4ac823e042343546b36b47f3f722f603dd1b51b91bd1c09f4be83e05ecbecc812acbfcde4aa9e3f91a34773a11a43a23720620634623766d290fa404a64734664214674324a73694791272ea0782b13313bf42243446a36a1723f62b90bc46c46d1732e746e46f6cbe4be820ff1210f21ba3730732333710773ea2b70762ff4aa2fe3782a974fe05d4e81e516 (cond (Nat.blt j 15) 0x404724b84b94f8162079473a4b872a0458cda81ee1cb646c10790a313a013d13851bd2d52812d93d4edd39c5d44e0ce10b51c1288ee0780c9c9f078432e5920116717e2023744a616916e6cde8eec5944d84bc4e4ef8f84598f94284dad3dcdb01c41cc4f81d4580d9c1dc1e01d81d004f24bf46d4b347e4f34e517300876250661d8824113c33442946c3b41bc3234e62781bd1401d909811630bc37017a3b712113212b0af4ec4e33e10c3e0d9d3ccda03c01dcb08dd0dcc1e06e81e41e804ee4bb4694af47a16f46a47c12432f0bc2068004ed4ba4684ae4794af4ee3b04e016e4a83310bf2f81311304691b93202751ba11d6e5928116036d17707312836e0ed3600740ee1d4edd86811371b64bf3700f4147013a92dd1952ad1d93ad2f45ac79f6590c64132d0bb4a446536e0eb3783300f33b812536936ab54d92b041c0dacda8cf32df64ac154b762a054edc86811310ee4b9013912c50fd2951c1299394e9d2dc594ca02d8bbcff51811c8bdc9b04d03ed090736932b291fcdcceccde53a0cf44d51acae8efc029d0c81129bad864a056572b659281f96431907b63e5ac1 0x10139d2c949d3e469cda93a8fa8ab93b020b70634ee2fc1fa2320a0014953c93952813992c539d498fa13e06985a4da50f92852ccdc93a4fa47c4ce0ab53b07c93b820a02312204fb1794c658bfc680fb4fccfdcdf54a4e94df8e98de0de42b06c0e9c3e829458428c05244f147f4e54b04e65254f71a516836843d4a04b23714e84fc1f03372ac1e51f14640d2fcfad81365212301ff4fa17887b964a0541ae5274b613f37c0a30a1014893bd1f538d2b948d3d468cd991f92c07b8cd4f9c7bcf1ff22e3a7369085b81c88dc3bc4b0e884d05944f8e8d3fd3d92544fc4ade0aa014853b93851f13892b538d488f913d06885dd2d0d94594e43a47d4af3e51ed0096203041845ec1a0e90fa05c858c598d9c5a8fb8fc8de1490e80de4e85d5364ac1643910b04284807e07c13a12806a00dcb55072f5d9681067c54d92b043b150e01ecfd85a052c72fb5d681)) (cond (Nat.blt j 17) 0x4056252f4bd5234ee5635351e34792c8f12f93c10988b981bd2ae42a1afa4c762a04b4f23b5c7ed96a0423b85645663e0264014fd2e94813ad4855814c87810c4aad2ed3b4eb08ac3fd0b43d8fc54e08e88ecbec71a2643920b04ce3f6e48241253cc9e5d72e52810fec75804053a5271bb1a6294b805395264b44fa4e553a52c1ba470512d539d2a43b658e01232462009643104d2342a34e82053af26c422fdb9219061f2e5a81a5cb94a053a92f89c005335204ae4f44bf5343f61b400b9873054d91ad2b93814e0bd86892e8adc68c898eacf9005314ac4f253252a4274ad2663e65354370a15374354304e94e64ea4e7014c13f52ad3c52f13c94c548c6c519cb4694ac4be3f436342622a1a00e13e5188b49f051674e34701373f95290f20edb648076d884241093a43a8290e994c94d0e9d2d85fc052e3f01ec3fc3bc53142c224014b13e529d3b52e14b53fc6b50e518c8991952a12e93c11f12a50e2e590ca4117b4f14354244f347d00a864404c813e90905ecfd5094e8c3b2972192810ec52d3a10ed0f00a84318041a49e3b23e5ac14bd42a42c0ed (cond (Nat.blt j 18) 0x4057c5694f753d52857d43f56f1fd3e016e612d53e14a9581180c8c9a13b13e4c906c87b07dd5891909e07f0c42352f5643721ed2703f50096435055fcfcd1b4df83c53b55ad1d51d81ccc18dd52885a81f0832f85b631a0772d8ca4113cdb6432904dd0dcd4b929321f6dac147c015d93c54dd4895dd0e55a47dcaad3c94914e90e8bf49893987c50f8dd44e216e48681131135329173427517620a04fb0ddd39a9f2d928123714c8cc9a1ced8ac1015c53f55c95907c8ed458d3fd0d4be08f53b8be4fd8d1ec3b84391f11d5d4fa44d518c39c4e04c44b41aa590c8241007431204bfea3b6d281873b92b04c80c844de16d0c681015ad4e13994b13dd4b55b10b94f87b128929139d3e4ee14bc8dcdf863e41bb1e65311c99c7ac9986f13ccd854cd3fa9ee192811680b21b00b40b10b300dba45044cc2d32fb5d2810cb431804013846f015954c93814993c549d5994e07991f0fc11f93853cd0a54f48c52d4fcc180d46f23f3f51a96c6f8ac50b45dc69c6a06ac3b290e0143a0a52702615612cfec31af3f953d0e40b04324364683bc56856a4fc4674fa4fd7918d53218a811ad06a06b 0x405b35a052e57453f5755b45a62341a560a43e4ec52f56127f3e606f0e41ed1f72334612a000543210401950d4122a2291663e2cbd975a0552e18e8117f0edb548045fd4c5882c1239b53d92b06d7658e8117a42f016a95dd4955ad4d95b16ad5f48ac5f0f4e352653856e0660bb1e01fa5703eb2d6b908c7ed4c4e81294de4fa8794a9860ea0fd28542e179876920b06eb658e8131a760a0450159d69d5e55995a85115b4356f0f7016955c95954815994c559d6991a15e08982d8fa4ec01850c12f94854cd5a49c4ee10cc7d55ad5b02dd5b8b1744290f53ec0f62ba47131a620a056a068832e8c6013fc468ba3d92b040290c8410f40f347c5281f21f92211fa016815b53ed5854b16855cc884fe0f905c854b94fc52e5644643274f04723a370ad46d87c04c44dd3c8f9cf849f1090ca0580616f3e057047a4a747b0780f606310916320733475b631a050804f145d0c281015f55a94a55f95c07f8de54ad5853e94cc6cc73be4a23bd4a9378))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x1017914fd6955c1794cc1580ef82a02c55b8c815e82c005e35b053e5a456f5e45b6264093e91b93f14fd5c4abd7a41f91c48cd5ac1fd1cc8f098d0f08d005e25af53d5a356e5a45e35b52631b44fb53e5705a63f507e1f82325a8423426067143cc3d119d0a44c8bdd7990ed2b824af1e02334a75694bd1341fd2be3b81357418805e15ae53c5a256d5a35e25b426222526153d56f2ad3f423a23c2ae2eb00d9876047e87a8f4150ee4ac1237485d1417126b1b04c05be5ab53957f56a5bf4a15b123f4221b006346953a56c4a22aa52e3f107a2f21f42ab3ff1d0dd7885ad0d8bcc7c46892c0f85523e00a8546043b2952012350b53693613b684b963a045c8aa82a150601106a65950ca4122c171167169016e16954cd5e55916e56ac8e53a06a9d3d3c54d15995f0a9029d6f01d09e47b95f8df06d8fe51f463f8547631a05290ec42a1d060136d2a9863920b0505d8c281 (cond (Nat.blt j 21) 0x1017d55c16d96856dd7d92e17a09d8f5715a34624b919594bb529cbc069848c6d4ba43cd2a139c3b2e160157b5af1cbe8e90adff65882411d5f15f559148f6e1882411c05f15be56c5b257d5b35f24b45e42722c3817d54a95b55fd0f96d4036588c15603b44a22eb5b63752e4a7b964a052895d95dd4ed4bd7d54e94ad6a801d0c8c15232ff57737e5782b1fed6209054f82a188601d9862090405ea5b75655ab5765eb4ad5bd26b10bccbd15995e14e93d11f023ff5ee3ae5f036f5722be017a56d95916a95d57a92b16f09a834bb2f24745655774ad3705395792fd47b17a1a936efdb962904dd435790b532257232332457d57e0179d6d15896a15cd7a16e89a11c948158d5d56ad2acdb8acd4dd5907f50a06157ad3f82893c54e51d51dc9808dc2c0b853810fc6ad2e428dd650c6812e22660bc0bd0bf1ad3325770c6d5d46482c137942506c06d4f24bf5b54f14e00bd1a806e3e157b06f4ea4ec 0x4062e5fb5a95ef5ba62f4f16212af068381956a96f13c8be8aa4ecc990ca9e3b54c6351cc036e59c10664cea8e8ceacbc02e8f84ef4eb985be0fa5b7369fecb6290578a1f2d8e81db631090406295f65a45ea5b55eb62a4ec5fc2aa0635b95625a55b74765ed2f55a6b986439048f92e8a8d5e8c90c8d2ed6ec42eb3b82e8987b63b05a5e257a0b0110894894ccbb43fd08d6f42c54b3f7258a4157d57b0ae018957c96817996c58993a17e0a99f1365b85a15b35e92e94b757757a57c2ea20bad4816bf29f6dac157afdb62090406225ef57d5e35ae6234e55f52a37002e588c157d5af5e52ed4b327c5732fdb87db6b07f6e1da410a80d6bd5c96e922bf3af2e22e35741e25765a92e45750ec96480405fd5ea5785be5a95fe4e05f04620d5e56ad384e90ba42a8e889e0ec4dccbe482e05ae3ad5671fb40c8c05fc5e952f5a85fd4bf5ef27d596a9781380e8cba15b12b94e9498ffc4a8da4c991876e588241db96219049d4ef8dc32bae62810a64ea2f55fdb96ed2b04eb0aee617486c1859431a04e997ad69cbf14f8953f1f4560)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x4062966863a5f162b5b9721f2d92810f45a65fc3a23a5019958c97c59998e0b981fd2a995f35293e23bb0ee1f6228cb6ed2b059883f2e6201118e03f8eefb590c641cbfed6a0406616332e1637643d21b058eee5f592c13eb638018f58a96e17f97a58f94818c0af81dd7b45d55d96e57ad8849006431504ac96e55144d0c8832315f75af0e5dcb6419050d90dd7c56c159c3956c95816018e989d6d57ed3f475b65b15afdcb621904062556b5b35e46394fb62b2b90725e81705e65fc5a85763a55aa5e200ca957054c83b7256014c2fd6a57c48ac3656b05018d58895a16c17d97858d93e18a0ad81bc18d5f16c53e56951807995cc73a216d44be56a96b3725886415e172592812f936e5bd5a9fdb6219055a02f17ad7a005fe5bd5f34f46242b206b6271695bf47e32cb6431090538c8957ac4b968d7816017c16ed8c1888ac01a56f4bec20662aa4e113d32357b57a32b7db 0x406746615ef6356206755376672f50ae37d37e56657a4ff5f06225385e462412f3a90683a847f3330fd3ae0b95fe2250661ac2343f910e3af6290ec874804ebc067263f5ed6335fe5352f30ac0640d3f57b86a8decdf18899e0e983b2e5e013f65f9365019c18f57ad8c57f18c99c54cd98cbc42a81897b17f98d02857806a026745a94bd63613f4343f53645f86760a25b05ac62b2655235635f95f73655bc5fa5bb184157847019bd8f17a98c17ed8c59c14c9988bc02a41856a17ad7f52f14cc2816fc69cd9c880717d22f36316d07c0fcb858057d4d8d8a56e498d485587fb5886410532108057d57d95d96f76618864153a862a04066963657c5e462a5f566a52c63c2ea0a36d7957dd8b54b59856e593ee1fa5a7069368352b9d0700a23bf0f252023e6666243e65fc53a22e3691435733fd0713e107307263e216c729fb5ac15b1) (cond (Nat.blt j 25) 0x406a066d5fb66162c6626a15636733210ba2d4ccbb17f18b8db02c4bacde0becb88c804f46e00372e5c10a657206c06d1ad17d23f63a487f88857a82cc2b15c76e1c8641a4c872a05898f9cf9006695f763d62863e67d53f66f0b61475f862a66036833d2f75bc2be2bf6a05a25a02e2114bd5bcb9c69cdcd8dc7fb661c8641dc8721905a808632633018958ed9e94f19b0be82cc21189d8f59c4d954c0ce8bd16e4aad9d89b98d0dc19bc29c06786655f363962463a67953b66b2f90b22e43a13a21b00d48d7d18f14f19c0d912ad8a0ce4eb0d956e06a59b8994aa8aed5819d44fd9cd4a3f65d8a414243fc23756957b4ac62c67b67d36e62f158c006766635f16376226775396692f70b05215f262453a5e62270681c51ae1a72e237f3a067a6261315a04ab3ab3aa5683352363fb42366d06a0af183fc32391634d89d9a1d650c281 0x4057a0f109388aa406b66a36316776626b76a9337061215858c99919e95e8e893a4ddc3e8cd8ad06bcbb0cc4e8ccbc9d15ed3dcc88efcf815999995a83dc18365d0ca413e93a50cb974804e8c3ece883f8400db8720432e1d2015b66b866766a06066b01ac59f98b19c98f5ac95d1a903aceed8b58fd9d48f9398f994c90d85b12f1c0cdc8abcb909d49b83b2dd2010f65bf5f56a501abd9f18a99c18edac15c9a88cc03a57899c5a62b63d67357337b4e237037c1e751832a6a70e05ff2f35ef3233a707f2e12f25773215ed6ac566156e52c8ff32ba59681d985429057a76e150a414f12108876677c622b5f70e001aad9e18dd9b5ab15b99f8cb0395663966f56f3770bc36c2ef3265eb2ee32b5731e3318ec0258854153d2ec0edb918053d57c2e61d864153156753c6632270bc987ed6b043fa61601fe9621904bc058802e584413635ba22622efdb6109041aae61c86410a5070197e0fb321fa5ac1)))))

theorem ok : empty (outer blk 26 500 27 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 26 500 27 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hmem
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v617 : CC8.value h 617 = h 2 6 9 := CC8.value_turn h 2 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert p4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert p5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert p6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert p7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert p7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert p8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v617]
      cases h 2 6 9 <;> decide
    · revert p9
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
