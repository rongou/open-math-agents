import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,true)],[(1693,false)],[(1110,true)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10018448881230e30e51240710ef3039c3a43c870edba8804036ea541dba9529041d5387cb96a04321d0e0101b0bc0fc000003f042d03f02f02f42f83f6a1ee5ac100d9653043981a00261d9410cba988042c42f1f0be06d0e7ba96529041fc1d908601069987cb6b06a1f2dac1b986429043b7262010edca880772594a41343a1d0e0187a954a061ea59281a87b54b0772a54a416f6d50ca4187ca96a0432190e0100db657043b21ce01c8edb6a040000000f0428e1fb6da8187ec96a07f6d94a41ecfdb9a04007d0bd0760be07e07f0a00bf0a84318042a10c2010750a006542180428001d951010a0005432105f437652a0401d90c81d96532904021d0d810a20a3d96520904025948c1fd96529076590ca410bf435210a06e61d4a41743b6e620100db967076e594a41db643290432e59201dcb952904a0ab0ad0cb8738061d6e4ac1db87529072e7b4ac10fedb8807fb484241965d21b050dd9468101f07f60280180187b2ff66c107652180570620630ecba48043b2ea201987432904c0630ecb6480772d94a41a4b653a05d2d94e810ecb7480460ec874807b3f66281d98752907661cca4107e140241c5148a55600743230772dcca41182a1cc60107adc875290772dd4a4124800b8753040000004f041a490edcba80402e1ccc1dc87329043b6e1e0100dcb87040000001f0418400001fc1000009f0400002bc106007652080400001bc1000008f041d950e01009875506a1ee56c19854329042a1d0e01879654a0403659541ed965290765948641d954329059a8b954a0432a152010ca843804032a1d010ca7438069ee552810edba78076ea14a410084323076ea0ca41438521a0432a0c601074310804c61482810000000bc1000005f0400002fc10fecba80429d95201cbed98a069f2e1a810feca78072bb6628173ca82a0431d952010fec738071fae1a8100c5d48281437521a04290c4201 (cond (Nat.blt j 2) 0x1002f04f45f428c5f84f85805fc03b2e9011600a965480429458038c5883f832e5520100b9651041c432a552010b10ca9648041e43a3b3f6ea810e11940b807a0e80eb5c3a81c55002d04d45d44d84e05dc59038c1f84e82f44f2e610ca410e80ea0ec0e50bf112008643005e0e57419418018400b113217212b17313313517413612c1370ba1391610fb07f0a20a40c3901d90c2010b70e23800af13017012917113113213317207813407912a1350b81371c3e41f01f428028850ecb9880403b2e50106906a0ec9648042941a82f82a0706b2c830e4113cd002ac4b05b04945b44b44b84bc5bbfb2d964107312f0741251300b3132078965db2b0402d948c1075079fecb529041e8d0bc0630640a00650a300ca865041943faa1e010ea843806a32592810b507643180550ec86c1dcb210907f6c84241a64cb2b07abf6da810ea643804007b0fc13c0f50fd0ff13e0b13819048019448429048c1dc2c81d1fa8cb96a06a32d52810edc87805607e07ddc86529050c5482c10076436043b218e0107631080618e486c1003c83cee61cc641873921b042936e484241001b43b84b940ef0f1130581f970f30f51323432a1ce010ea87380402a1cc810f600ca98407b2bf66c10eca738069f2e5a8107d07b987b54b06e6194a41742a1952017ea3b6da81 0x400801e822812e1e12291e91ea22a00a9871042b06b47847b07b425d95201078a87b65b0772dd0a41a97cb6b06a7b2de8100ecb74046abf72d96410fea988045a7abf71e810ec7438071d354ac1072ea7fd5b0401391fa1201b31fb1bc08421080401d94901186c81d8842013212d94a810fddcb96590420681261230ab1029c5003e86b47d42a610e011ad102a772d886410a4984b62b04012f1b01a91b10fd0fe1301201e31c900b962307f6d88641131dc96219044b8012b1ec0f21ed1ad1ae1af0cba848045c43ac6e03d46c03b1884a962a0765884241db96219041d0842010ea16a06313716b0b76528044c3f6548641fecb76905d2e54a810cb74380401201e117a1e21a31e30f217b12900cba82043b83b03db72d90a4100b65400401bd0e317e17f1a01bf1a212507654180468c3a0800edba4042ec1983b6a62010f00f200b541506a5b6d6c100b5211043b01e25936cac1006d42ec6d85d85dc5e06dc2f4689a0bf17a0fd17c1a50b6dba9659043803a04a43a7fb2a56410ee1241c032a59013432990e011d33884904400ef1701b00b61b11711721731b20eca988045f02e45d05d43dc5db72a5964117e0ba0e30e20ff964d52b0402ea54c1fd5210906ea7f56c1dca87590403b2a101ca9db5b042ff6d4842410bc0a112c0a60fafecb95907b2ff56c1db9642905932d4a810a50ec6438042f7b3ee9a81dba6429061e990e81)) (cond (Nat.blt j 4) 0x401f22732b31b926c2b42742752762b528a806f49b49e09e49e82b88dca8c88488888c5a86f84e84dc4ec02e5494112423b1bf1e01e21e30eca8480478c02a6108113c1e71e41fd1291ec1b322606922422300c97650468ae5d0ca412bd0ec9748043a10c6011ef00e8744047b47ac026a2aa1b02ab26b26c26d2ac2771b426f27127a0c6f83aaea5486410670e30fa0ed0079caa06b8984aa49a49a89ac21d086012761b126126c26d0b01f10681ba1ab0691e787edb5a042e1d0e01dcb87690440f61bdfeca759043c09e09e84b819e9d2d8ac10fd0ac0b500780984a8498898c990a8c6a49b89c032e10e011e02652661e807b0bb1ea1bb1ac007432604299c0fa761ce54ac10874318040321d4c15c02a5d9410670655130b8402e83c5d2d94a810b80eeb64d52b06dd354ac112e0f41f00cb64380432e5ce01fdb9659076e594241b96d52b050c5942c1087310805ce588681db6210907b3f6de8174cb62a041c400e9ec7fd5b041bdd32d4a81006a08a48889a88a87bc3b6e5e0122216fdb98769041cc3e401a522626616c1ff26722722822923300fedc4048d3654842410bf16e1fe22922a1ae874952b0402ea58c10af00987530402a1d4c100874320402e594c106a23506ca74b52b043a9d0e01ba96509042b885d94281427650a045a859ea32e5e810ee974b52b043a43b2e4e010a9743804d07498b743a06a6dd0e810a98318043aa60e01a97ed5b07fb548641cb6d52b072df54ac1764edc8681318420a042a4c4201 (cond (Nat.blt j 5) 0x100aecbecaf0af4af8bf460682ea2e02622e12e22652e6784d4a987d54b048c8035509411f416fb96fd5b07b3ee6281008d4ad8bd8abcbdcadcae0ae4be09e818cb8c7fcac0aecaf08f8af4b98726627917d17e27f2230c9f4984e00a8744049989b49ac9a49a07c4c907c88e87cc6888dcc238008ccad0bd07e8bd4ad4ad8adcbd8184b84b8c98898c9907f47f8ae4ae8aecafc7fcb900261d14117a17b06217f1aa17718688a8661f6d6c1d986529048a47b87b06dc99499c022f2b02f01f62a92f12b12b22b32f20ecba78049ccaf1c1f81f92a92b42b52b623d23e23f1a61fa2bf1730eca8780481a01a1175987b65b047a5c2761ea1faa8ecb6a04032e61810ec9848043aa1d20100ecb84045d45dc02a72e72a02e82a82a92aa2e92b426b50a84ab08b8ab8bac8d4025949412352360cba878043c48b8ad48f912312bb00dcb970429d086011f530ab8029d0d010a70a743080429d0c60187b954a07661d0a412301a827b26c0f60a73108049ee9fb21a81dc87429046906e07dc6a9ce188681a86b92b0402b827927b2ba0c965480402e5954127b1fe00db962048808a88b08dc01f32b426d2b527726e2c22380e02241bb23723a 0x100c9cca2e61d0a411242badb952090402a3324364365325326327366289b0cc41bc2c4926d3292ac32b1210a02ae3342702ccbc7ac1c8d0086436047ac7e49c01e439032e18e01182b8ae8adcacc6d89f561b81bd228eb9fd5b0402ea19c1a64b52b046bc1cb2bae5a81009f0bf4cf498cbd8cf8bf8bfcc80cfc1a02a8994cab5948424100fecb5047c4990994c80a8c680c883e0a949a099e19254ac132526a06800dc9570610e54ac1dc5210907fae596414c03aea54100edba6045ec3b210e0124a9c8b89ac5ec9bb25b6d6c117b17c147cc5f46f079b2bb6e681c9edb5a0418c7b5384c952a04032e23432f2ef2f02f13302712382f32761e222f23a27f1b90a86438041808ac7a079c7c07c699314ac100cac8c4cb0bb0bb4bb8cb4a80a8560782332352f02732f22662752372631a62f61a90b7106a1484cb52a04d1f1746d45dc6d3b2bee6c100ba0ca0b84ca4ba8bacca85f8bd01909bc9c102f52340e50b00e6066a7cb64a04032a1c011eec84d52b048246c182802e43242bd3252e52e62e73263c1c4bc4bcc39caf8ba49ac9b0bac1809b84c08c0bbda74a1ba2b200fd9550765bed6c11782bed50ca411fc2752760ad0a9ecfdb8a06e1354ac10a8421806ea3552c1a8cb64a0469cf))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x100de0de8eebb2ff5ac148df4c062177b97d65b07fb2e5a410cb97480403733b336c3b43743753b540cfcce0994c9ce36d3783791aedcb976905d0fc0ef2fcdcb962905d0e58ac1875962b0692dd4a81cb7d65b07f5948641ec9fd6b043883fe10e58ac12f0437210a0692e5ca81dc972190403663a633f3a73673683693a837316236036b36d3aa376fed965905e1b10b00f23741ae3692ef3700b3306fc290842011ae16279d2194a810e600a4321046f8390cfccc0c943b2e1e01cbfd98a043f2e9e0137516433d0e40ecba380772e19641dc86219068ee18a8100ae4ce8de8decceccf0cf4df04dcd982d8398a8ccfcb88d844e018ca88bbcda8a982e0ad4184ac87d442fd1f636b07d84b952a043e8dfbf661da4100cdcddccc0de0ce0ce4ce8de438c2e59520133033b2be0b33632a21330ecba680429c3b2d520158daa9ee592812e41e70671e900cb9510772590a41d964209048d32e7f56c1ec9fd5b04010c80c1a8ec96a0489c9843bc29cc8201eafcb6a069ed90e811ab00a9cca0da0c84da4ca4ca8cacda89c0cd41cc2d49c4c88cb4ac0cbccdcce09d0cb0ac87bcccc21a21253c51fa1222631ab2a01aa2a32751ad1fb1b02781b2417487f1b1b3229 (cond (Nat.blt j 8) 0x403653e642632c3bf4273e73e94280a1109b4f80fac884ab0fc8ebccd0fe47a05d8ac4da0deea5f6dac1506f83aa5d20117700d88f8d08cca4ef1090f90f950941f8ef4fa0da8fa4aa4fbcdb0fb84bc4ecdb4f45231e08ddcdd84dd0c8eb0636536833020d984e803613e23bb4233e33e44241bc07d3bc3e73693e80ad3ee13f36b1e206e5032e612011370cb8748047fecb62905fdb6532905d2594e81849653a041a4d876e5d4a4142a00eecef0efcf808b21d6d8ac107042833e00cdcee0fe0bf8ec4fe4ee4ee8fe81ccc88ec8ef4ef8d807cc9f828c588f90f8002ea59413e212312f009865104ea0d80d8403aa61012f2ba6432906a7b71a81a9edb6a04029950013032e952013751253791243642a212d7c1837261da41060061873962b0510a7521804ff0e8402e9d441331063123b9c984a0402e610013760600ecb84805dfd6520904fd692e1ce8116400e98f98bb0dfcf9ce9cea0fa0184bc0e80eaceb07849b01c4cc0019484c1db652190771948641ba962190432d952010f5987c65b051334249c8fdcb96090402e5d08131486582c10a2cbd654a072e7596c143b952a043b2d0e01 0x4042346336946442546536d42923e5888db2b52ee00da118d1902f4db0ba102ed2b4dca96290404204603664614214224620a03e4302ede36a4264270aa2e60eb0096542050ac8ec7fc5cc2ac6e421d0c201008743404784cf4a3b12e43af2c8a76e5d0a411e7107b0c983e02a548601ba9d65b041cc01ea739521a06e5758ac1fd621090403743f543533b4363f63f74370b04cee4cfcfe8fecaec380f9c7d42843ec5122247bd5101d48c6a5ed96c107e334dba9629042902942a8281188507e24c06c46100dc4fc90c8ce0fad0ccfccfd0fd50d02b503b633c3ec3f73793f822d2b817c3bbfeba96904de8f8c7c4cfc032e59c10fd36110e9533721d4541f56db97329050f8543d207dba976904a80ae4036c3ed42d3333e642e3ee3ef42f1e63a12740a82cec4cdcf9cfc8fcce80584fe4ed8cb8efc7b50f0ceccf80372a5c117f1c5f4ae4210c42011a01a136b36ddb6520904db4ad50e09f372a5d6410a97318045f3725cca41)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x403a143447c43c1003fb29013a443427ca9edb7a04888ae099c9989b49a09b89bc9c0043847837e43147943943a47a3a243243d43e2732380f30763c74642393e21f23ab23a749652a047c8a942e5d0e012620e506906346d849652a049f4bc08e51a88e87ccb9c9cf72d9424123c23b32a32623f26c2b326126226326a26b269268ed521090498c990043237842b4734334344740ed07024df10dd0e0be03f541c2b82c86989b8f98dc8822e0be0bc2f90e70ed654806eb5952815ffb5886410cba43805843a952a0403ab42c46c37246d42d42f46e0a943b0a83764312673e13ac07b4380ab36d37f2b20bd2b306806900ea90ad1acdc51b10b10b50b91b50e829cdd50c10c49990dc2a8fc432672b10a82b23ab06707a37e0680bc00ea50a91a908d1ad0ad0b11b0fb83941a10910c06d10d843f0dba876904994abcfc9a2fb22387ecb6a04dedc00e9909d19d0811a10a10a51a4fac3881950850b10b50b83c90cc2cc784800b652504fbcdd1237924a1ea3a61e13b8747e0df8cc07d8bf8ddcea0bfc5107dc8c87c4b97cb54a04ea03b25ce01 0x404b74b94f94e32710a1010d52d93d8ff12bd3dd2dd2e13e01fcdf4032e59012fe4b906c3ff4af4ba4bb43d4bc42d43f42106a2af2323731b10f51271be07200cb96607b2a1d6414e609526d4bf4284293603f3010c53c8fe13cd2cd2d12d53d0cb0be8bf11d8ff12ddc4b92eda84b52b050ec20c842010cba838048ac3f2ea2013ee83a652a04fb8380ae41dc025d08c14b9339c96ed5b076ea50a414ba32100a954004c8bb6588641962d51b043e36e948641874a52b04fa61f2e9a813e7dba6519072ffb6681076510807fb54424100ff91fd2fcf953812812881b49e4fa52909b432e60e014281caa81a0aa25d354ac100cb97404bec9943fb6de01137caed97a052bdd2a58a8127d3264b000fdd1e12e0ef91c52e51e51e92e8184f891c91f4010c84c147d2b20aaba97429047cc9d8ed83fb6ea0106034e0e70a21241200cb9438051b94d52b051c97ed6b05523bfed652904bc1027f2ec00cb7650550a9321805cb93d52b049d832e4c6014403eb46c4ac3b24654ad46d46e4ae549950803fb6e60100edb5404ed11911bd1c49f0f88eace94bc0ea88909b0bc49c89d0025d0c812750c97438043b6e4e0127a2b52b72af26e3403b7288117607b0ca9438042dc3fb26201c9edb7a048b2a2dd0e812700ca98380432a4c601a94b52b060e508681319420a042a0c4201) (cond (Nat.blt j 12) 0x1013e54e50fd4e93e93ed4ecc942c918d3fccd04b02a0be429403b6d901125104bc54bc32a2e10b6013dd4dd0f54e13e13e54e4a8548c1852ed1853f0ccb27b6da812b04a02bd3220af00db653044a02cc29003b595410a02bd326011c94cd3b14d13d13d54d42f13b54d93e13e8cb8547d0aa46b0e011737443a0eb46907f2ad3250cbec2a0233f746882f804714f24384eb5334f34f40bb2ec37346043c4ec5354f707c4f832e26f105902a42bc036d48c12fa0742fb0aa0af2ba0a907e07f0b02ff0b40b60a30a40b50a5011bd4c10d93a54c53c53c93cd4c82e4ce50e93a94cd3d53dccac2f72dbb56c1479cb6d95b0772d9464100cb655053f01b372d48641585e82d953372ea4323617b2dbf96c108cc8cd0d8419018c1ac1a4046852952a4ea4eb4ec52b0b7fe52109050bd1c1a6d0a10d0df10f402a590812a10eb2ab0cba648041aae9b54ac10b9643804accad0533c73a621a0432e9ce011b04f7069d96e52b04043f4e05214e14e24e30a9874962b05d2e58a810664e94254e306833d4f333f0feca88041905e51ef2ffb5e81d74e52b06e35d0e810b83218060ea58a81 0x405715725325345730fa37a47953e5745365754bb10cb83fdecb9ed5b0553ae00cba7604eb804ad56e56f52f5305310f73784f200d9623042a94c82dc1f828429b6e9886410ab33e0feca6ed5b04c0fec838060f298a810129d5a11b95a54a54a94ad5a83c54d54dd006c47252d52e52f5383713ef22246c46b47b32a53b4a82e3182f88e1284c86ea5946410a7974b62b04cc0f84dc0694036d88c1b62d51b043d8294507a1cdb060148d58d1a53f15914914954995952e07fcbc0b954c91acba8b1fd46d4fd4ab47e2e612846752e2e736f46f2ee4422f10a72ec0a91bf0aa5382eb4cbb4bc8bccbd02acec14e918c1ccdacbd4b8804a15624685635235245250eb53146c36b00d652004536936b37a3783ae0ad3330f3077c87ed6b0613258a810fec84804047c53d46353e4fe52053f3b80eb4654675612b29fb5ac153174a952a04bff2a7b56c15314733a7)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x4056d5ad56e56f5af1365b54aa5725735745b10ca8638055d15d55d81c55dd5f9684bb96895a568d690021948c13b40076320040218c941db8621906ebb662810feba7804021884c1ebfd98a076ea086415a2015896892a168d58d5915956904ad2b159c3b15a13a95a56993b0d88d8d2b861e216f37e36e3e30b40b54a20a600cba640508c6c46c82ad2a55b8d915c4d8002e994c11b500a9656052ccbe4d0b35740b006406c12d3260a70e33be0e61fb4fd0a4cb7fe5b041dc29429004bc53d57d4a357e53e53f56057f1264a64a75624e55644a906b4ab0a11cbdcedd5a52955a95b4ce92c49921e995281152c53b4fc12d84aaea7b56c144fac1892d03fb21e014b7c8eba6a052d08ecfd0057847e57953957a4a253d53f3e53be4783bf3e14b04ae012d94dd5dd1f54c15e14e14e54e95e44812912954ed2854c55e94f12fd4f83d01ed38528cbe4ec83a0ed8185f5640ac56740e8d1f82a42a91dc2b85a01e82bc6a02c82ce1ce94ac147a2fa0b318036548c13e90b90c96438041c0bf42e87c02ed5a5d2994a812210723b1102c76e9942410b23213220700b30ac (cond (Nat.blt j 15) 0x4053c5bd5235fe5be5bf5ff1a64a35e95d49d78978d7a1484ddc780ef41f06c87a8fe4fa4032ea1014fc1311fddba9619076ea582411311640094321076ea4ca411caf7b59486410b8ca9ed6b045c849c2b60f2a4a81439210a076ea48641016c93e17cd6cd6d16d57d05ed3e868868d3f16dc4f16e16f86946e6e1f596c136b00a9430055b9c00fed6507f99486411a22320ff439610a07fb584241c87e65b042890e88428183cba2a06e8b586c10169d7a16a57a45c17b83ad6b4242846d5b33615b24cf8c5f005a65e657f5e75a75a85a95e85b53d6816ad4b96b419524f23e05b1324007421204ffcd1734392733f10a97218044ed3f12fd4e0dcae5f54ac136e3700cb9718069f2e528112f879421a05ce508681573879643a047c42a1c4201432650b049c9c64c8281a7cb93a044b404f85795b95ba57a57b57c5bb16200cba720569569e9ed952815ba57c4ff57e5bb5a7594842a538d6b56893901a04d12c43b69f2552812b02a74ee4b152a52b43452d063015d56d56d95d95dd5e16dc4f945b857a57c5b92f14ff5a05a12f85a25a53372700b73735293722322343be57923327143c2f7572069ed9521904180fc16e4efaa1ae56c10fcb87804032e1c810f06058ce8c50feca38056dd6db21bb56c1228f218a81 0x405fe6205655785b232d4e74a6017f18f17f57f97fd8f988569188d6b55a169d5d81815e55918ad5dc2ed5d189d4dd6c12e8057a5fb63b5fc5fd5fe63d3a72e63202e96205a33f55b06285a55ac56723b5763f80755754af4b64c035484c11e80c69bb5bf56c13e332d18e2fb2f9512a53015dd7e18e18e57e57e97ed8e87856f0291581894dd15858ed7f57f96817fcdd98a0c85590bfd512510312a0a22ba1640e962933b62b18b8051eb3b932c5a9a4b652a0462472005755f66366375f75f85f96381bf53e6235a512337253f6395fb5fc57e5fd6265ba0a22ff987ed5b05584dccbf09ca8ed6b04ca16956b0b88b0e52b633700a843204aec798ed32ffa6281e96fd5b072ba592810ca42180692e54a81018b54cd8b97b97bd7c18bc3f2a1e015ff36800ed965054d57c15cea2e592815fb53657b5643b42fec8eb96a06ea3b5ac12e83e70b04aa478cafeb6a06d93b4ac15a5cafed9a051d005635e462452a6255e55e65e76263e7b96ed5b046ed4ad4b57a15ad4914bcef55e12855e43fae6201caeb98a054f16941b7adbf56c14f45f343a06347b577130c8eb64a0432108601)) (cond (Nat.blt j 17) 0x405bb63c67c63567d63d63f67e0096540057cc55a20ca8748058d18fd7f97a17a57cd9ad9b4ea36610ca41638016dd8e19e18c59e58e58e98ed9e9a8199179d6858c98f58fcea0eed9955d4ed99a01947a07b97b94f97c46dd9b8be8063767767863863963a67922063c5bf5a30b107b6646660b266c0f60e34713b36623a512900ca97004dc43f42c92c003261d410c872180432dc860143054cf139e61f54ac1221ee592812ff06862e1702f33746645676793733f42ed3f200b7324046d8bc72ffb6281b7d843a0765bf96c1d84e52b04594062b62466c62c62d62e66d63863a3796256305b20ea0b73a74a54283344773733a13ec0c036ea14136e36c36d018a59a55bd8a98ad8b19ad2bc6d58d98e0ddd8b96c58c12c0b943a02d55d59c528d2f5099784cc98f03b6a1e013168158d6f14f032a1c601a84d52b04fd02a429c1a61e588681643d52b046cb23b65281c8ed64a07b58842411ae943d62b04057e5ff63f5656606206216226611e836d56762c62e5686626245a762662f0be0ab56b37b4793fc328187b52d4c9884a56361ab4a66355be0edba68042a03bc4c04703095d94e56c9e754c98c42852e56cd6d5f16e061060 (cond (Nat.blt j 18) 0x1019bdabd6d59a1ac19c19c59c9ac56dd9f195b96696746755f767667f63367767d5ba5fe118959e450752108058818f49c4fb9ad82148420153d5fe6256266a367f5e26a43e96a5017ad9b1ab19b59b99bdab88d5880df16d59c57d19cd4d96e17f56ed7957984cd6c169d79179d7a405ea6ab5b16646ac66c66e6ad556cd9e16d59959c19c9abd8bd9ed9e57e57e8f9938c65b21be5ab5ad5bf5af26f42f57543b5ae1e86241eadba6529047e85bc3299520167e67f1a81a773a651a0729bb4ac162662701795999a998fda9d99d9a19a5aa08bcf899c4fc905ae6735af66066b5ee66d62a6765b26745f45f55713c1ed9e8032a1c8167a12c0d9f07c59ed7f97f57d8fd0856356f577572573258903e87ba86429056f81f006636a35a963c6a46646656666a5359c16b58f59a17a99a57ad9a989d9cd7b19ad5b99b59c57c57c8ef99d56952ed9ed4b00194c8410086521041f43e432188601078157c54f95a95b54b99cd9c57e6e57b4ac10cb9638057f658f486c1 0x406e76e86e966b6ae00a973004c56dcb9fd6b0444755afed65209049d49dd0c6582c10f401b897a1b8da8db909ad1cd7b1b95a9d2f4ad578caab6e9cc64173a521a0432e9d20100a974204cbcb3692a0565cb9ed6b041f6e9758ac101aedaf5a88ddca956941ed1ad1b005f967a6ba5e06736bb67b67c6bc2630641d7919d1a81a852d58f9581091a990d10f9a949f89f462724b662c1be2266635e72371a52b11a65a422a46a2290e527523346c2250ca9738051a9ce594681c96ed2b058dad97486c1017d19b9ad99dd9bd9ed3d978d2c58f805f36746b466d6b56756776b623d5bc6a1796f59b99e59ed8e1a8988988c63ef11aec6e13d5a908ed3b0247762a63d6285e267f5b05b156f5af5b25ec5ef017c99cdacd9b1ad19d19d5ad48f1d66d6b667a6b76375ad5ba62c67e0fc6a93f56703f13f23f457d3f66b83f762d6b95a23fadb86529056bcfe806716b166a6b26726736746b323a67e0db66b6766776786b56a16b863510254842016220f96236246265aa6296a63f0))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x406e872862e6e17296e96ea72a598c9b89bb5bb99c148d9ccbd8cc9abd9c9bc0de4cd4ce0ce4bec4b81ac32a5d2010691321cfb214a586c12b768ae539d0ea14a810ac00ba851072bb6e281cb8d65b044c8c8c06606e17216277226e26e37233d8adb99b9d9a53f19b1888bd1acd9acdc8dcd2ec190cd1cc018fb590ca4128cd1427074ae2ea3592c100a873405ac998dcadcb0dd76e90ca412fd0fcba48048ed10fedb48042d0c420127fed98769042e6d3660e813806b76f75fd6f86b86b96f9154b48a9885af1af53c97e0ba9aa59f9984da0da5a423652e0b3bc26751c999d51a0db8bb5c942e10c6012ef2e8363235b8d974a07b65cca4101acdbcd7e5bd1ad1ad5bd49f17f5ae1ae58edae93b81f4181a57937e5292265f32fd2e14645f42e636536a0663275ff6772b56bf3ff6607c7dc3e08955d4c8cc912fd1b51dc02a60c812b7227108a4ae20e548681439521a04adc51c9b03ec980d0b066e5ba4a04a147b208bc901bbd7d5bc1ac1ac5bc59ccad17e5ad18d9ad8af58e00254c8415f00f50f75770f9207b6e9f596c100d6525048f090ac66a5b6839621a051ec32e0c60147b475b8d973a048a3b65d0a41 (cond (Nat.blt j 21) 0x4067a6fb73b73c6fc6fd73d0696647207216ed6e26a50e27636ea6eb6ef7687d1ad8e04a0aac9e818006796fa73a6f373b6fb6fc6fd73c06863a2a63e56636f46ff7206a26a56e16a46ab2aa6a96b26b37230e176212746a637019e1be5ce58fdbc9ce9be9bedcecb8819d6fd98dbf9a81bfd4d1a89badb81a8dc84d9128d8d8ad126392a557f0edba48055fccb4da8ad488ca18aa0a9c58c4942feea1d4a417660ca9848054c8cb4ce4cecce8cb10764ba9732904325cc60101bcdccd8e5bb1cd1bd1bd5bd9cd41858ecb8cb918f5bb5be1be59ed9f8ef87f09fccf5b95ae93cdbec71ff36046752f3636a70ba36437e73b47fb658a411623a33653a433337f36c6e644dd1cfcf852960b042a14860101bbdcbd8d5ba1cc1bc1bc5bc9cc5d6396e96f46f56b66794ef3f4f65210905bf4da8dacdce61f596c15b33b836c4615290cb421804df5a802ccdddcd0de7b67d96c136d37136f372b4d952a043b6d0e01 0x4073877873177973973a73b3210a621873273d73e27c6ff6e20e44a47666e719bc4500875350401d4c48109ae807767362fe1dde1ce8621bd1bc807347350a27396fb6e14598c414073377372c7747347357367752fc0a14dcb5dd9ce1ae9aedaf89ddaf1c95be9af5b902fdafdb89c9db810b987329043b6e12016e5843b92b05b99ba1ba5bb612e54e816ee953d21b041d94c60101aadcb1db19c9db5cb5cbddb8bd41e8c6767310feca48049bdbc9ad4032e90810b647666b06ebada84a0548c036ea1c1082941a0cd97b9cd8715dd5bf0072776766d76872872a7692f007567176a72c6ee6b147313d1847766fb6ac774006520305ad17b0fc6ea5882410a93bc36501c91d95c94bb41c9d9dca5bd9badbd36e1cca4176836401c89d8dc8dc90bac1c1d95c9dca1ba5bc5d9cd8daf807616676fa76272272372476306f66b6fb7266a87276a96ac6aa6f36ab6b2259a5cbdab5abdac1cc1d959b08ec8f17ad0c5addae5ae880b874a653a042886729521dba752905dbb6e9cca4157427184a653a049f0ab4ccddac888329cc601)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x101db5eb5acdeb9db9dbdebccd82ece06d7b07727736334382b17346f756d0f94e57613b95c188be582dc84bf43c4eb423ff3b31cfe9cb0ec4801db1eb1ac9eb5db5db9eb8cd42e9eedee41b1dc5bcddc8188ac1bd5ccdbd95b018e932e4e810f74b70a8740805389bbced908401d4c9417b75290ee4ac163462e3ada96ed2b05c9994f486c1b93d21b04fc1d24c42813f101b89d8de8dcf1e91d91d94cb02c418dcf5da1da592a773572a6ed4b70ef492bd4f5bd9ec9ec1ba18c1cb003b6e5012f80ed9848041d4bc476ae2620c99006bf7607a07397a17617627633290ae54181ce9d95d98bb162a47276ea2f00ec4ac76e76d38335bd958dbd1ca5bcdab5ebdeb5b94662d26100c98420498806bd73e77e73777f73f7607617a03270ac76b7937387a17637646e66e950a88ba9c95ba1bbd50ea2ee4aa76c6ec30b2096f696d765a05bb1bd803b5d94115b7ab7a96e1a4c873a04ed48f08f87cb8ed7b04032e1081 0x407a17e16e777a7e27a27a37a47e336a0ef0a16eb77b7a67287a772972c0772e572a76872b5a173207812d1674ed613e4fb4d3713722aa32d0feca9804f6e86662ac4204f473442b253f4666742d490c4f913a96c92b041ed9dc92109054c5882c173c743921b05961fb1201deddd1ef1df1df5df9ef43a5b8ddd5e81e85199081d890ad39d0b4032e514176c3ed437520a05bfd0c1db4fc01a47a5f98fcc07787b86be7717b977977a77b7ba0e66e06e277277d77e72072363e46373f7227a03e23e53e83e9073141d10a5094feb72d882417e60a76fc843b62b04198798edc2d42cc29c07757b56bb7b67767777787b733e0e30756bf7b877a77b2b973c6ff1214e14ed3e10c1c261d482417e36f97220f163a43f3e30700f842b3b44e83ab01dcdecdae5db1ed1dd1dd5dd9ed4cf03841cdaf5db5de1be9bedbf8addbf1d95ce9bf5c903fc4e42a1d06014ea3be4c663843d3e53a042230bf98e5cc40261ccc1060879653a05c936e54ca4129d254c6813fb3a0) (cond (Nat.blt j 25) 0x407af7ef6f57f07b07b17b27f13780fd09be5ed1ed5ce56bdef87e50ad9d50b91804ece90bccef07e83a407ae7ee6f47a77ef7af7b07b17f00fc6f87a87b37b47367397757385ae7bd42a67447942d43f46037e7b63f82b742b5223bb7623fb42e13113043943b3fe5fd431dcb9619050ccff83b6dd2010e70c3acfb47f01f1da97096b5ed5bb048007ab7ac0f97b07721724f70c07eb7ab7ac25ebd19c39c30e637d01ea5fa5e89fa9ea9eadfacdc83dc872f13c3797a37ec7ae7af5e44664614687707337b10e41fb1b737ca4b852a0439cfa47e0025d84c1437610a047e50e43908dc7ef2df996c1a3cb72a06dcb586c101e89f89ba1dedf8de8de91e95f90dac3c1bb1df1f95e9dea1da5cb168828822e67b13fe12e66846d4ee4fa4213ee4333f13ff4f67360784a70b542d42f4284e50790b642742437332e0b742642946a0721f23e30ba7e70b90b8 0x101ef5c8dff9ef9efdf81ffdc2c27277e3205c037eb46f6a30ec3eb36901ef1c89ff5ef5ef9efdff9b29ff04a9c99f88716f46e5bd7e17637647670e676576d6fc3ea6a22f60be7682f713e1730bd01eedfedff1ef1ef5ef9ff44a5a25ed1f81d89f845b9d911b42e9ed5f89db45b1e89ea82adee149c1c81eddd9d84577446bdcb9219042b1295d994e48428107653080407b77f76fd7f87b87b97ba7f91255857217bc73e7bd73f7620652108045a5cfdd9d1a1a899f1a8d6d85f0fed0d5da99f54d8842813fb067462749530a0407b37f36f97ac7f47b47b57b67f537c12149cc9bf5ee1ee5de86145e93fdfd97b91c1bf11c9cf54ae619486417e11fc42e67847d4313fe6ef1bf13646343f42142026342f4305267664333f236f46973836146aa3c972a076e5c8641)))))

theorem ok : empty (outer blk 26 500 27 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 26 500 27 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hmem
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1693 : CC8.value h 1693 = h 6 9 13 := CC8.value_turn h 6 9 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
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
        exists_eq_left, v292, v1400]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert p8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert p9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1693]
      cases h 6 9 13 <;> decide
    · revert p10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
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
