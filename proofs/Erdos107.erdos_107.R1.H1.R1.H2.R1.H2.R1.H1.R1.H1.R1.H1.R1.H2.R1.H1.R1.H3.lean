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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,true)],[(1400,true)],[(617,false)],[(1930,false)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1003b43b880ef0f00f10f20f30a00f60f80f906f0a11210b73828828c48e1daa4ac10fd6c28c29150dd8ac10f87429560c875480438dd5d83e1fb65a8164f442a930ab75a0ac79f060061062063064065066067003a0000007c10e8000004f043a03a43a83ac2d83b0019084810660780ee0f00f106700964210661d90a410770f70ad964320907e590ca41643952b041d41d83d83c41dc1e03b41e8036e98c1edaf96b041bc0321d8c1c87d96b041f03b720e010edc85807fb654a41fed9429041e6e9b656c158021d510108754380421d0860108743080550ea4ac100a742305d2994a810cba548041c6eb659681ba5d92b041c0029d48c143a520a0421d48601652910b0659484241fed91090420c8420143a210a060f2e8a81ba2d91b0400a30a40a50a60a707200a754104025884c10ab0ac004321306e97652c10680cba5180432e94e01754a92b042150860185cba4a05b494e90868108751080421d4c60151a320a05d4e90ac1ba3d92b04214c860185cba3a0400700720730740750760c87518076ea1da4107707a00cba840428432e1d6010cba74804286e1f65ac1743a92b04285d69086810fedb8804321d0e01874a92b0431d0860100c7644071fb69281c7ed96a07fb648641ba4d92b0432e90e01a43d92b04075e7c18f1fb6da810660670680c764380431d8c60106adba9209076ea48641631920b0590e486c105431080404c00000bc14d45565c00002bc15dcdba962906ea5886410edba8806ea1d8a41a87b96b04036e584100db96305200edb94043a1d52010ed96580551d88681ba9652904015084010765218040000000f0400000fc1000005f0400001fc1000008f04000027c100000bf04036e994187edb6a0402a1d8c100a87650432ea6201000006f0432e992010e8751807f6ea4a4100dba950590ea4ac100db9670432190e01ba7d96b06192a4ac10cba758041d90860175a921a061daa52c10094212076ea50a41 (cond (Nat.blt j 2) 0x4013b13d13e13f16012b1610650ee1641670ef06616f16c07b07a0f00f11711680a64218043c43c81dc3d01981a4b0a60ba0e00e10670686428c1ac2f42f82fc30fb06217251a920a0438c013813913a13b13c13d12813e00d96250458058858c2e45ac036ea4c10ec00da923043b6e9b64ac106475a621a054e9886810bc0bd0be0075436042fc2dc3842e03802e42f83cc01301311321331341351201361370e313913b13cdb643290438c58ee990ca410064323041b970e20e316300963210438f6ea4ca410e5754a93b041d448c1dc1e021d0c6010614150d886c1070400299500107107907807b401f01f8012612712812912a12b12c00b964304f0b812e13013100cba82042e0f1380640650feca88042e02e44e7b2fe5ac10b90bc00eca8405387cba6a061f2e5a812ce3029bfb2e4a4187cb64a041a802ea48c10b40a206a0e874380419d90e482c1481a7fb64824106106b06306d06a06e0065213041bc00f70f80f90fa0fb0fc0e70fd4c1e02a848048848c1e540e10ab0ecba88044a955849c2ac2b04b048c2b76ebe5ac10af384241841d41ec1f01f6172d9281cbed96a05c0b40760b50770780ac07c07d07e07f0a00a10a20a3003c8d0f700c8750043fb1d6015d50ec875807b3f6e281 0x401b51b60f01b71b81b91ba1a51bb1a31681be1e01e11691e90a916a16b1eb0aa16c0ab16f0ac120503b06b84882d81c43e83b42a0c383d83f43fc4982f84b04a8212416d1270ad1291a1176006d068c6d46d86dc6e0690c187841ec6fc7806ec0190c84117c17d0f4d9643290429029c2e45f860c4806c084c0321d1010f51713d10704d455661a6c5f1c75765e7c48c49018018418801b017f1b10eb1b21b31b41b51a01b60096435045f45886e06e86ec58c78e1d90ca410a20ef1631641e41e50a31650eb0a41680a90741771bd1780b50bd17a0095213040321d5011aa0ad0680f1dba6529041fb6e98ca41ca9ed2b043b721201e9643290721fa5ac106b0b700fec84043fa1d6010bc0edfed932905507a0ee0875408043c0029d0cc174a653a05f0cba4080432e9060100a64020402990481649210a05906482c1fed21090421d0420174a631a04588210c420184cba3a06e8f486c154a310a0439439ae9764ec1653921b04294c4201005bc5c02a85c45c85d04fc5d42ec2150c6010a54318044e80321d4810ff177178dba7549069d7652c10ed1350fe0cba858044e9400cba72043b1d698c6810fc85a964a061f2a5a810ef00d9645054690c2812c2a03eb6e90ca411710fedc88043a7fb6a4a4106fc8eda7a0403b29d010fec85807fb2a4a41)) (cond (Nat.blt j 4) 0x1007a06dc7a47a87ac7b07b46e07b83806d82bc5ec7c47cc7d10dd94a81545ec7ec2f05f032e9ce0117c1fc0bc17d17e74a963a045fc6bc0150c5010c2ec4d83ec6f44dc3943f1a06206507300a7531045b81cc01e40bc546210a041a55298c6811ab06b06e06c06d006fc3e46b878078478878c7906bc7945c87a07a87ac5cc7cc2a920b31741751f51f69876329045d43ec5e03f903c3a061a807f0770a1284a801d9508113d1a61a90701aa1a80e41a5c7eda6a045f0712513f160a65d94b0432e99601441c41d05905b01f01f81e05881e401b91bb1bc1bd1be1a91bf0ee16c1e21e516d1ed303e45b81c85bc7bc7c05c01f03d85cc512513913f1601ea0c5e4412207013c13d13e1e60fb0fc16a07b07d161078085e83847c428458c01b81b91ba1bb1bc1bd1a81be0a217b0fa1bf16b1e11e31e413a17a0aa16c1ec0a32c3e0584916d16e0a41ef16316f1700ed0f50a81720c76218043e85dfb1fe5ac11670ff06d07807a0f516f163160165162166164 (cond (Nat.blt j 5) 0x1008f45dc8f88fc9809888b498c8ac7c09989a09a47c49c47c89cc7d02c04c4507f1320a012f2650e87538048d5d6a58e8113126213c16d0b0c8edb6a044c48e45a47fc023922823a17423b23c23d23e22923f0964218048987ac98498c9906ea1ea592811eb26b1a41ec1ed26d1ee75a964a047c02d421d506011a116c22e13616ddba642906eb6592811f61781790ac306d36e9886411fc1f3743a62b046805fc68c6906946986a069c61ac1ad1aeba2d51b046b86a86a06845eb6e994641401d944201fed510904022d22e1fc237621950b046905f05d45cdd2a54a81dba950904022822922a22b22c22d1f822e0ef1751bb2312332340761bc0cba848048ec3f06f01886f48f43f46f83f8784021d508113d1ff12713e2e10ea4ac11740085436045d941bc1720fc43a921a047905dc5e05e45e84b05d36e99424116c431650b0403b6554147fb54824173a621a06e9b54ac1007f04d87ac7f47f87fc8808847b08887a838c6bc0261d8c122422622700a9765044dc1a06b832ea0e0122d0e4ba9d52b047888cc3b46b531ae22e0e40ee1af0ef1b212f1f10f913006f07600ed925043fc02a50c8100a974204e431920b043b42a5952010ed1650a200a853104021d4d81087310805d0e486c113d436210a041d8035484c1ba5d21b047a8189ce99468143a510a05946482c1 0x100aa49e0aacab4ab8abd459082812bf23b0076546042bc3ac019508c100a6512048a44d02d038c2d48c02d8c550828100a8c9c8a90a94a98a9caa09ccaa48909c419c8d8ab0ab9887a643a048d8ad88dc2f48e0ae08e41808f021d4c20122c0661b91687802990d010a64318046f09887a161a70a910a2240a82221ff1eb3911e70a00a107652080402594841014e99068100a6530054d884281121120ba4d21b054e904281009d89e09e49e89ec9989f002a589412282a11f72290873218048a76e9cca412292a92ab1fd2a113b1f71f61f31be1bf1e0543921b05cea4868106f0a2234431520b06eb6552810096203050c5882c10a96438044a488c6908981b41b86f2e9354ac1009ac9b09b89bc9d44d44d88b14ea486811b91ee1b61ec1b41e9009a09a49a89ac9b09b49b8c1fb2712731fc27c2321fd1fe27e1ff2222a22a32a127f545188ac7ccd1a01b1105f41d884201ed92109048a06d86cc6c47987a47ac7bc026526626726826926a23526b1a11e61f8249b89bc9c06887e49e48bc7e87ec9ec9e87f09e07fc44802990c8175a643a048987b8817b1ac2242251b31ec1b01e81ae1e61e30098899099499c032e99011620cb6438045cb23b65a812201ad9364ac1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x4033033333533606133a06200ca86504032a59c122cecfdb9a061fb25a81706a4032b2652fa26632d32e32f3303311313350edcba804cd8be018c03b6e9012fcba8764904bf4cfeea190a41a87d96b040365d9412fb2fc32d0edb978043b6e62011a03310e80eda858040372d8c1a87cb6b043b72a2012f70ed974806e5d0ca41223b987429043981d084201537421a0403a1d501fb987690552f2965b21b06e590ca413290e86438043a14c60185a643a0772990a41e8fca6a042cc88c6b72bb6e681cafdb9a07f6c84241dcafb9b0403b29901e8fdc6a043b190e01c64db2b0402e82222e92ea2eb2ec2ed2ee27b2b60ee2f12f22f327c27d0ac3422fc07d1e92fe0c9e87fc418748c8cc84bfcbf4bec9fca8829cc8002e72212b62e82e92ea2eb2ec2ed27a0ab30ad43b4bc0bc89ec1f04b87a0becac49f0025d91c113b2781fd2fc27d00975410401d9448127edba95490402a5d40130bf4becaa4bc46b4321d4201759210a047bf1fae9a81ba9ed2b045985fc48e997486c100af07d8aacaf4af8afcb80b84ab0b889bcaa8388b94b9cba08f89c079c38cbc0bb09c43dcbc8acc9cc02a5cc8127507400a97520580a72f150bcc3f8bd76ea50e41739421a05d6508681876943b049809a0b901d8c86011b7876ed4b05519086812b02b122a129876b94b07b21d9241dba9409047a0694897fb2e524117312d1ffb508241ba5d42b06ea750ac1231230064237072174753942b048e98ca502c11b223a236238 (cond (Nat.blt j 8) 0x100e80ae8e84aece88e8ce90e94dc0e99540ea4eac1dceb0c882c4ec1637237368285b0a227e066188ec817d32f14707424ea0a1652cc00dfcae4e80ae8e84e88e8ce90dbce94ea0ea81d8eacc84da43b6e9e01371373484e1350dc1807f0ca964805807f0aedc96219049e81883b2a12010ec9648048d6ea10ca4106d176fdb621904c9ce8329f6dac113c0eca75806e9d4ca4100dd0ab8dd4abcdd8ddcde0d90de81a8da2ea1d8e4106c36837d37e06a23d007643004ea402e588c100b9625041a802e484c13a207b00d9213045ba92109041cc49f6e588641dcb621904cf41a4506c12c12007018732627122737306007c209a5f00da8a90a94db0db4db8ce8dc03d81843fc99b6e590a41dcb64290661f2dac10680edc9880772590a410c1acc84c809ac884db5a076fdb642904989800d8c9f4d909f8d94d98da0cccda59d962109047a832590e0127f0637cdb25936cac1d9642090401d90c8136e0713313322432990e010bc00ca964041b48e83b2a16013c1a501200e87318049814dd8868178214c4201317420a04033633b065a64ed2b0461f12670fc87580723aa5a81eafdb9a0723fa9a81 0x403f83e73333fa3fb3fc3fd3e83fe0ee1e23ec3ed0ef4240723651b206d0a86801d0c8c12310770a9431807f6d882410edb948043c6ea1cca412fcfdb65290449652d94e810f53680f40a974180505d882810a9410805ddca8769043b83b7292010edca5807f72d8a412cf94c80215042013b627d2a47e9725d28194b731a0772dcca41a5cb74a07f6dd0a41383faa16013c2a5cc601dc973290403e03e33e43e53b03e63b9481b8ed4fb0d88fa04b3f6e58a41fdb6329043b6e56010ba975b63b0402e5d441366309987b0290c4201062973b21b07f6dd4a41a8edb7a043faa1201eafdc9a07725d4a41a4c973a0403b23b53b73b807860e98ef89b5a26523d005432304b9d4c5882c10a9754804ceb65d4ca4100eb4ba0ebcec0ec8df4ecce981d1117774290ee4b8cacd0dd8868137923f317620a0499b6e588241dcb6209042e82a81bc03a82e22e33aa3ab3ac3ad3783ae07e37c37d3b107f3b432a00d9623057507d982591332c8161dcb2109076e4842410b600cb62505e0a57c298a881a8a23f33724842411a033200c96250490760b500db62704ea4b16630d)) (cond (Nat.blt j 10) 0x1011b8ea10f51bcea51c10f8591336c00d9653045904a11336e61da41b96d52b076e594a410ecb9880519c9fd521090403f59541ecbfd5b07b1ff5ac174cb52a043b1d0e0101188df10c51944fc5804d91b818859859f6d48424136743f136dc9652904043f37942e46037a46146246342f4652a322a1f42290ea9648050c90cc9904d51a8cdceac2cc3b899772e58a416cd8c1ad194cbd013f00ca98004ce84883dcbdcf8c02150d010e600dca750771d50a410eca8380461ec1211200ec753806a2dd4e81ecfdb7a076dd50a41010cd0d10d50d90dd08d0e42a90f90fc4c03fb6e601126462ba962090402ea5dc14231fa4240a937d3b139e0a4125dc9620904042e3694304314323fe43412432b06212fa8cb97a0501e70a237a1244393af0a70bb3e00630a544c179287843d76e5d0a41dcb6329048f03d0af03e90441a772dd0a41a87ed6b041ce972dce8100ed62506dcf486c12ae01094fd0d8109d0a10a50a8fd50ac3ecfe42ccee0fe83f10c4e9c1fc6fc5c43b6e96010b40662732f61211351ee37100743210510660a33c4d8c2fb0a97438046da5d2d4ac123200b521304ff8f97b654a04be0dae5d6d92c10a9753804394398abaa16d8ec1a5b743a04384f0fc452063601959a5c973a0419b725d0a41 (cond (Nat.blt j 11) 0x404e23fc4b13fd4e44e54e64e74b24e81b8066647cc5952d570f02e81b94ee46413b4b61704b70602e9db9432904bed1888b42944e01e0fab6e58ca410a96538050d863f53f6131db9752904c2da743fb212010ca754804032a10812a116346636612c012e8fd0fd52f52a938129cdb4db81bd3984c2972e52810cb985804321cc6010ed3b90eb00b964506172e52813794765d0ca410cb97480432a5d201db973290772a58a41859731a04da832a14601012b4f9cfa12bd2c12c52c91f52cc68c4c12803fb6ea0127526127613000a9644041b8ac46891fd28093f82b212026506f0aa4663b14b30a768fecfdbaa046ec4841fc8f832e5d6012cadce88fd49d060ca7538045c05c41b8d8c032a148136bc87ed6b0723b65e81185012911d12a85ebfb658a414accaed97a049975d64b07fb590a41011fd1b928128528928d2911bd2945d5300d96550554b053b2a1da411324a64a822047b27f47ad9521090403b59541ca7ed6b04329d0e01dba7429049bd1af2a7b56c146b4723e23e33ae008743204db8dbccc832a10e01a8b654a06a5ad4ac1113011c8eb1184eb51d11d51d91dd1891e119919c8f09e05a439c8b0efd0b4de09e563b647a07150ef8daca8002e594c100db655043171064dcb6529051b4f06f 0x1013dd3993e13e53e93f139d3f52a948148948cbc549ccc45b82b996212a58e813323a14ac167dba762904036e9d4147f42a40e013cd0b53893d10b93d53d93dd3e138d3e47a53981a0aa0af4be47a93fd39d3a01c5180be8ab43c448419cfaccb4ff11a81a45dc2d859d3ec68c3f83bd2204804dc7c07887dc7d8490616342916516647e139dcb75290430b73f01ad1e613f0ec97480404f042b4f24f34e04f61e61f14e51e74fc16a0a21a012412516812016137b137321178a4cb73a044e84e43a8ddc3a439c04ee4294f04f14f24f44bb3a13a22b80641e54fa3a943b3e61b412c0ec1221ef138124166db74329043fc58c4a448049c4a004ec4264bb4274ee4ef4bc4f20076522041852fd380bc47893dc3d82bc288bc8b34242137e37f3a64c6c44843fc04ea4eb4254ec4ed4ee4ef4ba4f043543613c1784bf0eca988047813d51acf844e4c2350ad1600bd00cb9740491ea3e60cb75480583230eca748045b05b8dc44dd1c76dd4ca410acdc75329042c03b1d5201)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x4053d53f56056156256353206232606b32756943a3f53ab3f83f01ad091d10f8fe5f43b0c053c53e53f562327565568572472068014ed4a94f54f95814ad5848c50cd3b959159c6d4dd534643b14b23b21bb658824137fb5882410e007edba7529053b8ca36e988241014d94e14e54ed4f08b10b94bd4ad4fd3a93ac40624ec3b73cd90ed4c8b6e1d8a41876ed2b053b8dc0dd0e3bc3bd10ef805335355365392292ed42b52853f32d2c43be32f0a6310805d963d21b04ea4ee443005304ff5325335345362261a647d52553953c204b8da861a10723b10e4ed96529053972ffb66812bcfed652904329cc6010b3014ad1953e91994b54c13ed4c48852d8a94bdcdb9480cc4fec01d94c013240fcba8804cc07b36594ca4117a2bc336541620b04ec05e870a5ed963290513624bc4c1881832ffb5e813e50c8431807b5d4ca41c8d754a0405225235245264f11f70a046d52c52d0664f21712e71add963109052d8ea804ff4ee5215225235244ef5251f52e84b22e952852b36d4b32f93b742a3f73394b43ba3b216f00b876307fb2dda411c32e59201ecbfd9b07f6588241fd9652905bfd963290433343a34ae1691054a342e512 (cond (Nat.blt j 14) 0x1015e52cd5a15e95ed5f15f55f95fc9bd3913952c029ccb9c36237f5a45a54e61e947247a43552c5a93a03e73a73664764a40724bd211cd3ac036e95413bb06f0087534043e84611e4547507b07dfecb95904e07e2f937f6548241015d158d5d95dd5e87a55f5680280eb94a8fd4fa805735625755775785635792694e11724bf4e052657c1ed46c06b0b7654804e94330e8cc98c8dad965209043e03e5388dc4dc0053f56026606343ad96e52b0418765b996c132956cfe5210904f8403f99541cb9fe5b05d2e54a810cb7438072dff9ac10159d5a55b15b48f43a95c03ec54703bd6d2f83b82b103a236a0ca65480729bb4ac13ed965d21b04de805325652e65610e8083ac3b0df8d98ce8d9cd943b405625315325682382210e056b46b0e10e92e5974d52b04d8c39c056052f47b5635305662361a20f40e32620b156956c2f532a0f70f653e37a13f4ae3730e5ed52109043943c83983a439ccd8053e47852d53f47956056156256352e56406c32832736456923556a4f156e4363ac3653f63783f94673f14b51ae0c6c02842122068077 0x1017cd7d17d57d97e178d7e4ba41dcac8bad7997f97fc1a83b6a62015e65e700ba9670538fed90ca414e32655f85b6caedb6a06a1f6dac1da9fb6b053cdd729928187ca64a053f13f7b3f6a281017a548d7a97ad7b17b57b96e57bcafc1cceb8588aa0ec89b16f04f85b4fbd7d17d4fe97c69d6d92c15bc1ad4ba3ca9578c5a44fd7943fb2620153ec97ed6b04325d4e01ba975290432a5ce012a3c96ed2b051a9ce590681b64d21b0405bf5e04fa5e15e25e35af5e5caedb7a056c96cc32a616011615e65e82b45e95b81641a113eb75d64b04998032a5d0100db64306a1ed92c1a97b64b05496165d0e811b52a0ba97329049f8025d4c016aa6dd4e8117f0cb9538046a82a4c42010ca83180432a60e01839541a06e57592c10edb93804aae4edd0681985b64b046f478c05aa4e45ab5ac5ae5b03b05b35b53b10b80a9641804cf8dcc1b1137453c5b94f606e5bf4a63b14614b40a11320b600ba763042d168c7f44c118d4bc5b87805d469c5f4019040c1292944b8824212607a1270ff016996a16a55d96b09f15803ed4e54e81b7b658424133926e26d2a0ea586810a00cb831807b5d50a41b8d753a0405a05705a62760fe5a91fa0ff127ed64319043fc68c99c9a0ccc19c057e56d57f5a05a256e5a4274d964319056a02842dc32dd4e013e026426533016c0aa52f434437523d965429047c828832e596010a0)) (cond (Nat.blt j 16) 0x4063963a57463b63c63d62963f32f0ad3372283fa5361bd6643306655bb0af2e73325ec62e748dd7809c4e959c0af07f54d499c2900108408126a22e0712cbdc2b6616d8ec12ad0ae22e3203cbfc9b83a9d4e010bb223a9edb7a043faa620100feca407abf71e813c7e803b2dd011fb018c15a828c79428832e60e01018b95a18bd5a58c18c58c97f98d0c910fcfbd14d0d8032e59014336383246395af0032102042a60c6015be5272ea2ae0a200ba87106a5ad8ac1dcb876904025cc48198b643a04c906f8032e6001fecb62905e7c69432e4c601b9d643a04062153b62253c6236246256265f16271a53ea07842762a62c62d5a33231e65f21f11722a45f41765f55f60c7620804ee89d4019080c1250bceb082753b32e60087312058981baa2d90e812ba1745c1905f869180c973180419c32a5d601759643a056945ccddee9d50a41017e17e54cd7e97ed7f17a17f8b841bc5f0f8588d7a47a0be97ac5b45a57b0ec8b81a4005f75e65f85f95fa5fb5e75fd2ed43b2b66d7a85b05ed88988c9c41b93c01845d479c6f616590e813aa11ea85b64b041ad5896c05bcbcc7cc8dc88c5b10992e45c05c5e4c7bd1f65cf486c1 (cond (Nat.blt j 17) 0x1019a99ad6959b19b59b98e99c10cc3859d4d859d92e18ec8e8188bb58f46fd8f98fd090afc8b99941a86886eca80db0dac8f8c8c9802c96dc9a09e099ca0a326d3fe47b1cda02f853323334fb26f503aa61601fea962906a5bb4ac12a54ef2b126226d26023e0199968199d6859a19a59a99ad9b198c7ed9c4cf59c96f59d89f55f18e58cd8ed588c449a8bf0198d0bc5ed27e278085d48cd24d55018c8b962300199968199d9c0cf03a82c88f02d02e8066457e57f66666766866a1f923900db975058dccf17d91a4ce99bc7ec6b18f8ae19e8b98984181a1b371f07d0c97438042b01f4cac78cca82b829c2c08b531c066157b66257c6636646656666673622356355f446766c33863c2e42fa602a61ed90e81263656b419296d90e8197b643a06a6d90e8140acc2a0c42014ed0ab3240087532048fc29c2a614e010a8076087bcb1f2586ed7074075 0x406b16b25ec6b36b46b56b66a16b73a75a15fd5e86a533f6646a6455b5ae9af0ea1af58ccff48989d5a8ca84c848bcde54dd88281437620a04cec7d08dbfb58ca410f122d1ea1fba9b754a0662dd52810097540042a50c2013a80cb9548047a6e5758ec10cb9418061254c681419530a042a104201a8b754a0406a25bc6716a36a46a56a66a76726a81e41b83fc5ee67b6760ca98480529dab1ab59cdae001950d416a8849653a049bcaa6ea590a411c2a10c60152822a2f3749653a0461eb1700b70e70a1019ed9a96d99f59f9a819ada84dc4d914987fd9b87c0dc9a9cc8ee610ca4166e1f823e4b43783625a32bc5f11f1849753a046fc6f47d479879c6f006785b266767967a67b67d66867e0ef47e6a326866966b1ed66c4322ed3d78d7919c55a1a8048889888d5c471b01fc23d22422500db653048a08dd9d57b99cca985ac7b82c42c8019480c14274a70c96548042d13f48b65d21b042c5ce5946810b1019c96b19859cd6b59d19d59dd9899e078d2d91e19f4da4dd198c8801a95bcdccbd479d99c1a48d81ac99aa5b2cac12ec0a98438049c59b979c88a62d9528127136d22706b1b206c0c97548042a02a4588025d0c81b9d654a0432e50e01))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x406ed6ee6286ef6f06f26bd6f33e35bd6ba3346e137b3e46f92f737c4a73b52fb53c3b64fe164688948f8c88fbde00753170545d882814e633ba43cb2b072a14ca410a8510804d3e624d8e616c86c101b99ad5b9d885ba1ba5ba9badad9bb0ef07f11818c58c9ae8dd0ef5bc99a01d90c60163233533b4310ba5342e32bb3a413c2f3487f48d8f9cbf09dc3a02ecf33667058a3e332aa75b63b04bc4cd83a9d52010c7fc2bc3aa612010690af0660b1287fc06e25fc6e36e46e56e64bc62c62d6ec3b86ed0a98548058b4cc0af87e9550beee614ca410a9841804be10614c2812f001af17d9aadaf57ddaf9afdb81b85ab1b889c41e90d989d8a10f1ac0da99bdac5389b9cecdba18f89d1bcd8a56d0cb10a08c4dc4dd0ac47e04cc7d902ac24e1f422d3be00b976304700dcb77047dea31d5281cb7ed6b04e3c7e0b4124544d501898b653a0432e6120126265701ad1a8dad57bdad9addae5a91ae88e12bd7fd8817adab5afdb80ed96b1af1a94a90c908953b8cdda9c8a56f5ac1aa58ac9e432a152014eea14ca4160263d3234d4588fcb848a43b11 (cond (Nat.blt j 20) 0x101c81c89c8dbc1c98fd9bb56e09d5cb1bd0dd8a909dccb89a89f89e89cc9c89c09b97909b49f006ff72063a7217227237246ef7253f53be72a3f672b00ba96505bbcbb95b5bc539dbc89097d85997c0edcffd0809bc8d97c4fd83fc4bdb904c04c44b44c84cc4d18bd8c04d406fd6376fe6386ff7206ed7237283f47296ee2ed6f06f132732b3e47255ef1292b20087314045caa56d92c133f0a98518044f82c89accc0021d44010b23ccdc2a54420136295b731a048accc8ccc06f66e56f76316f86f96fa6fb6e66fc6617213ed7226635ee6e72e60ee2f43796e926b3246ea6eb4b02ba06322e2673f83f72ea5301ccad7fdbc99b515a152733d28df82201f489550af2280b057e3613602f101bd58bdb91bd98c1bddbe1be5be9b95becfccab45fda80321d4e015f64fa6ff3eb7203a922a2e5db97649076e5d8a417294ac3aa16907b6e32e20ea6ee0054312043b6e92016e3265626748a0984c94fc8fc4b521337a4b753a047f88842b4ba95df2dbb4ac1 0x4073673773873b72673c46423c6737607615237716374235eb667478ebafd9b04d396f51e1da9da323fada81b64ed2b053d13cc073266c73373473673876b53873b73d76ddba7649055b2ea5d924147947601cbd9a5cc19a9cc5cc9ccdcd1bfdcd5095b89c90b73973a42673b2a462b5ec57e7233bd4283be76606b66c3e73f13e80b23e94303ea4313eb27a4e942976242d43b091818b4a1463f54f46353f74343f93f81c824fb4072e6686fd72f7307317336fe7344245ea66c3ed42c7393f129cf9ba4fc1c850cdc8c32a596016bf517420a053fc7a50d8fa8072b72c66672d72e7306fb7314216683ea2fa7357364221dcecf917a02b9bf90b10950b58a4fc5cf863f253b263dca94290616a50e81943d21b0650ec86c13e501c99ca5cb8fecf8cfe8072563f7266607277287296f572b3fb52b7303fc7310097643045ed3b42b5bd4180e9dbdc9e5be1be52f8bd03f0f0fb2e863a0fd0954318056d96ddbc0de454210ff2bb26c7353655f512f16b6705fb321075108ecfa50909d0bdc480ce4be09cc4f49accf09d498c4f8a91c176519430a0432e54601)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x4077476377577677777877946a0705b8008765005df9dfdbd47dc195c9d8add9832e196017a206135ea5ce4e550a896746a443f6276c7e459832e58e0107e2686c7dc9a9153226172047f53e1855f90fed98806ebfb66811f23ee9a817a101b1c076c73b76d76e77077173c4625b366d7776a35b04aec8eba6a05df81b85ed000b986004bd986429049428065319ebb3f6628101d9dda1da5db5dc934aa51de9dc5df0076673576776876976a76b73676c43c0625aa76f771287a986635fe67123e73973755df7b6590a41208e09acb9998cbb040726665324294e52be5fb5a056873a641a04882593486c15eb0c7a4a953ac076273176376476673276843879176b76d18799de5095cccb8d09072e92ea258c9698405421080519f69950a415a752d4fe7762e901cfdd81d85d89d8dd950d5dd9b76876a76b6e10e2fd9642904036590c15fa1e100da96004af4ffc57232e32331cb91bad0976994ca415a25284f97712e446201cedcf1cf9ca90c0010c40c121d90489ca8fe151bd00764340401d8c4814212382e04fd76d 0x4047f2395abca6ed5b05be407a76e17767a87a97aa7ab7ac7777ad47d0a35ad7b07b27b37294e25f65eb0d38c01950cc10e20787797770b64e46e40767bf7bc73a7314e57e14ee73b4f04f111cc1ed13c9d813cc801e95afddd1e99e9dea1ea5ea9dd5ead1ed7a42856adeb9ec1ec5c9c1dd381a89ce58f5ac09f5de1385ce9dd9ed538d200743110524cb7bb0747bddb8764905ee5ef93adcf53893b53b9cb5ec53bd3c0572e0075413053f48b16cd4d90868177e4fe2e377f4f4965d42b04077f6b97a07a17a27a37a54757b66bb7aa7ab7b80717724e74ea276565fed43290659750ec1963d42b053bc2a5946014f401de9ad1da5deddf1df9dfde811c1ae10c9675e1fe5be7a37a543d0fd7d8ddd84526d2a02fb67832132226f6fa093e559d6a9784195a6c077977b77c77d77e46f5aa1fd7a56fb5262e367a56643b0615277af5377244f6d964109076e950a414fd6fc01dd9ac1dddde1de9dedd99df11b09ed9e1dadad1e858ccb81ca9cf42c83e53d5cadb5635bd5d635acdec5aa118d8ae1ea50e81136281b895fd1873487a8) (cond (Nat.blt j 24) 0x101f89f8df91f95f99f9dec9fa12e144dfb5fb9d8d285eb02893a1da1df9be5b8d6c41d48420160aa9cbdddd6c407e07e17e27e37e47b07e64b64917af09fadfb1d89dcdd851fc37f06bd5ba6eb7aa1b54755bc66b2642e52e66be419116cd6d007bf7ae7e07e17e27e37e47af7e54b54507e87ea7eb7614397b077276047efd962190658b546c17edfed621905ae57916d9b9de986c4695cdc1f1388210842014705b76667776646f7629763a92b051a5ca1dd5af1aeccd4b816a43fb20e012fd6b784ca62a04cfcd836e9d06417ed73d72372639ca76e94864183ca52a072bb59681d65431905784983a652a07b29946412969169407b37a009cc50cde8cc950a407af6e977e7b07b17b27b37b47b56ea7ba0ab2426e67a24a65297a87a47e66ab13246746866b4694b04e06ad46a0aa46b01eb9ba1df5ebdec1ec5ec9ecddf9ed1291d842a885b47b77b97ba6ab6b92a65286fa6e577f7be7e56af66a4666b057b4e90725fd6f947107643080485bb069070964d52b049fcac9aa91c14ac3a1be4cb4ccccd0452f53dd965219050d4842815bb264 0x407f072a7f17f27f37f47e07f64e60620611d7d9fecefdff1dc9e8ddc52bd297b65886415e92e77b91e44f500b9765043fb65e0107e2e05e9678d98742904ce9bbb65d0c6417a601fa9fadfb1fb5fb9ee9fc1381c6dfbdfd5fd9db1df5dad2a5791ed06fd3c17999d4c21fcd191eecd7fa47f6e76a26f51b37650aa7a626e2af7703e152a4ac16722ee08543080432150e017fd44bb58f1b94d88db8f36f83ca72a050dc84281dba72190407e37e47e57e67e77e87b37e94b955415fb1fb9fbdd950f5ed1dd9d9128867f321b816f5bb9eb46e1cf91e16fd9b899cba0ba5b84da9cbdbe8ca0cf8b5eb2427326e43277355b230e10f4906515f1)))))

theorem ok : empty (outer blk 25 500 26 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 500 26 CC8.ok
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
