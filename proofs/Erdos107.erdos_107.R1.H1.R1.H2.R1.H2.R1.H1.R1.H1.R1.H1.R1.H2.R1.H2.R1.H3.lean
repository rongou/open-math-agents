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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,true)],[(1693,false)],[(1110,false)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x100000003c10fb0f10f20e512012112206a1250cb9658040261d9410f31214530660eb00ba85304036e154100b986107fb2e164100db865043cc3dca0690cb94380477c3882bc2c42ec32a1ce010ca8718061e550e810a70a66f6ea50a416032a50e01003b43902dc3c9c0f50b20ae0ef0cb87180418428800eb0e10e20b50f00f10f20ea0ee683942d83cc1801840150c84100987550661d50a41854962b0540754318042e002550c01439621a0402ea1541db95329041b9600cb95406952d8ac1ba954290432d50e010ca543806d5358ac100ca954041d41dc1e5532d8a810a20ec543807b2bf66c1ecfd65a07f6550a4100d96570400b4000004f042a81f42e02e42e832ea1e0107d0bab65432904287d950ca410700098753042c661f596c10cb9548043b6e62010ecb98804032e61010cb984804036e554100db96706e5f596c1843962b076d50ca410cb97480432e10e01743962b042a1d0e01874962b0429d08601ecbf65b069f2d52810edca78076e7d96c17802a151010a84218042a10c601543621b076d88424187cb54a043b721e01183b210e01ecfd98a07b3f6e281b84d62b049280c84d62b06132d8a81188001ac1c01c61e508681879621a06e5358ac1fd621090403f65941ecbfd6b0403f6e541a8cb65a04a2c03019c1a4d06a4950e58ac1b87d65b061ea552810cb8748040ba8d65b072a3596c1ecfdbaa043b2a1e0100e3c00001fc171d781851000006f05e87c965a0402ea54c1c87d65b07f5950a41d65432907b27f5ac10a8543804ba8ec95a0772550a410000000fc1000005f0432e60e010cb95380432ea6201db95429042a550e01839521a06a56d8ac100000007c118826e61d5241987b65b04adb65429040000009f0400002bc100000bf04000023c187a965a0765950a410754218061d6a52c1 (cond (Nat.blt j 2) 0x4017d1671a21a41681a50ef0b60c1d0842010fe0fd0fc103e83b05b03dc5f83c400a117b0e91721651a01a11a21a51859871a30b20b30b4202d4928b30500ecba4043c05885e45f03d0f403a914801d50c810b4485ad30fa503ed60620fc5d80ffa7c964a05865a0a90666dc16c06575e7c19c1801a018818c1a41ac1b81b01a8007d17716d0e516e16117c17d17e1a11710edcba804584010c84c117d0ac0ad0ae9875329042b8026194410076541041d9086010096425041a8036ea5410e400edba4045b45c03b6a1e010edb6480772d952410bbfb654290661f2dac10680a40c85438044e83b72620100a865404036a1541a8edb6a043aa1ce010fea878061ce58ac1879653a061e590e810700a7321806d90c424107f13107531080594ec86c14372c8424112200ca857072a36dac1a54cb2b042f43a950e01a7c965a069f150e81c9edb6a07727edac100ec95207abf7168100ea956071536cac1eafdb9a04301212c0f60f30a1fdb210907ee61da41ecafb9b041bc1b69536cac10049c1d43f83c44b04b44b82841d83c84bc4a9e7c180184454c143b6e9601073141843e018818c1942c870670ac06a732bb6d6810ed0eb0e30f40e1004901c83ec4a44a84ac1f81cc912c12700dba85041d5b71d0700a75438043d02e120e00be0f10e807d0a80cb9738069f2e56810fb442a1cc601739421a05ce5886810b60b7 0x402351a322c1ff23a23b23c06a0ecba88048f82fc8f02840372e4c116b16c1ad16d1320bb2254c6d04f372e582411b44c6d401d085014c19c7c802550941542960b043b6e0e01072fdcb96904a0ea8718042a1c4201007410205506582c14cea8b543a04c83b541a044a42a0c4201317420a0402241721fb1ee22922a22b1bc22e1730fecba8043b2e96015c2b47b42b88a86b82984e84ec58c4f04843b47d29ee5968112acb8d65b043b2e1e0187b521a0429479870bc0bd0be87b543a0438372d50a41eafcb5a072e7f5ac11b41e01a00ebc54d62b0439801661efa8ecb5a0428b2d758ac1fed621906a3b59681007cc5847a86f47e07e47e858803fb710107d1bd1fa00dcb95040150c9411e01611b01621281630687402e55101a8b954a066150ca417c5d819d30ecba78069ee5528116e06016d0ab16c0a916b06406b06c00b8753043b6e1e0100dcb87046c43b21ce011770b75218050edd4a810edb4380765fd96c10ed9748072f65d281fed960907b67d96c10cb421805486582c1b4d952a0401bb1b11291b21a51e01e25bfb2e52411b40651a51e200ba9630560b94218043c0784025909c1126875964b06a2e596811e00ef1a71a5175cb9d65b06a6e552813c5d84d44d802a5d0010098747044b44c212e58a81006bc3f46985e46d06d9409421080415084201605e191b50074321044bb72e50a410e40a32108061d658ac106912a1294402e5d0011780f9987f65b046fecb96907b2fe62c187b965a0432e1ce01003c05e43b2dd201332df596c10ecba38068edd4a81)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1009fc7b49d89a4a90a94a986bc91ee2a9744a8a9c7c46dc6e04b46e45f849c9c48806a09904e8884280e2221b4260caedb8a043fb29e01a7cb94a045f41c44e49ec7c4032e60811f62760fec988045e86ac9d803b2a58117ba9ed65a045ec5f02908c402771e526e26127c27d27e1e62a1544889889fc1d46bc6c06c44983fc6c89a449c7e068038c7e72e7b5ac10651f90fb00edb6407b5950a410e12390750edba78043fb6ea010a8fed64290418818f2e7592c10b40b900943210772e4ca417860630641a322f2819418419802e60c01106c871aa839621a061ee50e814c5b419819c02611b906306e16c066065064009a46dc9808cc9b88846e070f42340f52711a10e11a30752108048ebb58842411f31a51a81ab086b06a8b12a1270e507206a008c2a3b6d68112416100feca40402631b123a22d26826926a0721b20065425049b03b48b43b89a85e85ec5f039900721bc0b40700ea2341e31a00ae1e40bd1e507700cb96304d230d6521090419c8c451f81ec1a1879521a0772e54a410741292322310fc0fd0fe121a7b543a0418818c016223c261263452d654209077261da41288b5122e16b00a8734044ed5503b260e01839541a0759504241 0x100b84aacb98b9cba00150c98107f2ea07e2e81f81f91fa16e1bf1682b217b26126216506a087bc2a05f87885f4afc8d4ae0f06d0a60a1182f01902ec7841d47fc9b0ad402bf2b52b62a92e42e52e61f017f06922e38ba41f4ae4aa8b9c8844d07981b0ab87dc7e059003b659411f816c16d1bd1f92b017717916e385bc680035951411fb2caf08c8ae141be1fd5418488323ae5681ca8ed6b07ae7f5ac10fca878047a49c499590f486c11f91fc1fecafeb5a072bfb6681fed210906d53b4ac1006e4acc884aa89f4ae0ae4ae88b4513e2bb2282cad0ad4af85a4af45ac9fda1a100ac8880aa49f0adcae0ae5c2212bc07013d27d13e2ba1ea1eb1601ec13a2a416b23327716d00c8654048cdf2341364c9a09a4c1711e21740750b61261f2d6c123c5f23b6da8117d1c9ec02ae2a52782b32b42b51fd2b80faba85429049c8ad402e588c11656ce264954b62b061f2e56810fec8780723b6d681c8ed65a047b02cc02a61f427d2702ab2ac1b51641f51af26b00642120401884141d962109044b89b8aac58029121342a21210ee1f8247e4990ab8029d51011418062471a3288ec7ec9f7fb588241cbed65a04922527c1fd) (cond (Nat.blt j 6) 0x100ca0bfcbc8cb4cb8cbc398cc89dc1a0bcccc04981f00150c8c12772f721950c82412772e627823e3282eb27a1b427b27e0b500db953049907809fca80a8459ca8c72252a52a62a72a81aa27e0631e52a20a732080442bc2340fa1c80a82a90a90a559c650c281543620b0428872003212f82eb3263282ad689c0b983fcbb0ca48c82c09cf9950ca417c9ec32e5c60118ad88bc3d72a3996c1719320a04284a8a9f2e4e8107db93d62b0449c02fa2f12e42ff2692bf2e53220a926d077281fb2bb6628100ca8720432a10e0106fa84b62b043210860100c85440723b6528106d0ff2ac221943d62b0402f1000002f048f8ae8bd4bd81d4ba49a8aec5f0be36e50ca412a82682ee875943b041b89901d4c860100a7534041b729f596c12700edca880499ea1f2d6c100a8732047e4b8cbcc4cc4cb6e5882411eea7cb96a076594ca410a765380402e32312ba2ad2e81f21a11e52322a81ec1a016e2ae2eb1e61e70720e42e212d26f06016123823912e2a42ee0660c28419d50ed8ac106726727b063062 0x100de0db8dbcd88df48e0dc8d8c7987b4bec6b879c032e9c811251e70fb2f307f1b9bad954a05700a84320403742e236b33e37937a1f91e70962108045c47f8cf8dec7a0bd47a4b987ac8ccbd0e2f33c31ec060082d83f911f0336005f8600dc4da0cecdd8480cf0de552e32e40fed9880765f996c1bad974a04f44036433737214498ce0036d88c10c3ed0ba4d62b04e30036a2b836133436f3703710a42108046f459c7d0cd0dc44a261d0ca412a02bb00652130402a1d0011720cba74804036588c11bc2478b2fb66281164fed9619049a4b852a0432e90e010edba48050e9d4a81ba7d65b04033c2aa3333263612e51e73271e83641a92741b92fd0bf1731b3dcb96190614a586c124a206ec2a148201843b62b04f529610a04c24f3403362a432d32033b33c33d3c3d0a941d8d80784c84788cf84d0c9971a21a32f61ae2fb1250e11680e40e516c2b92b82b70ca874804ad46b83b6dd2015c8f43fb28e011342f616a2f41b40edb84804594aee12e54a8100b984004ab0ae82a10c201437521a0550d842c1171fed61090468d0dc84281a3cb72a06dcb586c1))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x100ed4eaceb0dfcee8590ebce80ef6ea7596c107822c3b09875439044c8cd8cd4cd0ccc18c03b23203a937c3b73b83b91713bc1700f223d37d3ba0ac3223a20b33233722ea22a3253b41ff1e632732c07d60cea14e58ac100a853405d643a4ac832e9ce011e5332331330102e58860133917d0682910722cd1a9301c058e92e60e8100eb0be8e8cdd8ec4ec8eccce0ed8025951811a92363763b31f61f806432b2e32232fe2331bf3333340c3b66120106832636d33432922717907d1ee07a00ea4bdce80dcceb8ebd0fed9649047a88ccdccec07ccbe8b808c0da1a1e9cbd954a0480691eaa43b62b0461ea0a85218041e214a582c10a4310804c5d4828100dacdb091e61be00e80dd8bb8ddcda8e94e98e9c190de88acdacea002a1d4c10a75218048c0bc0ad8bb4015084012f72f8362987541904be8e9c9ec7a4e981f4bb46c0c0ca854804c8c6e86effb658a411bc1bb1bd1381c6f90ee54a811be1b6 (cond (Nat.blt j 9) 0x403fb3f13f23e54204214221a742554fd4f9908cfe8ff9090db4ccc1f4cd0dc0733537620becde41a02ff6ea5924137a0b614db85c4fccce8ee85c84eccd4cf4acc5cca9ccfc8985e8bf8321cc6012bb431620b04af54e58868100fb0d90fb4f80fecff0ff508068868cfc0a84f84ff8ffcfd4fe498c1e0dacdb4dbaa1ed96c13f00edba8804fc0edb6ea58a410b73b2087421804321d0e0108743080421d0c60136b06141d2a54a8187cba5a043b080087436076e54864116b087310806e9758ac173a521a0403e73be3b13ec3ed3ee1a53b23ef1e53392ff3211849c380cdcedcce0e9c1b4dbcfa4ce8ceccf0cf8efccfcd84d88d8cd94dc4d9cdc9950c424136736826b37200854310449161e0839421a04db4380d8cd9c22260ec16816936916517e37d00f8ceb4fa0fa443eb33607412617d37500f88ee0cc0ee4eb0f9cfa0fa4cc4488ef09b4eb4fa8ec838ce88be8cd48bcbf110fedb78043fb6e20116f0713a51233683690bb987e65b04b22d441ec3f2e9e0122d0f707936026300ed963048b4ce4d9cda05dcdbccf32ffb628127ccbfe98a042dcc820100fe96506df610e81fe621090761398ac1 0x403a42673a728043e4343ac435428463464465468078438429466467ba9ed6b04ebcdd4dde1fb5968100edba6043b6a620140fe8a2f31b4487a87b95b046c0de4898198f9c3b21c60137bfdba96904ba4a3ef3b13e30cfc4df08ffb3f6d68137e00fc4df0df4dfc033a43442a3a242b3fe43943a43b42f43e06e42e2bf3ff43c2e63a943d3763f436c36d0edba68050c90d6e6150a411732e136d2cb9cba0ba436150e012be2e12cb885a0c3432a54e013f73802594c8130ef49a4037215c12f02f22f32f4324323da9fb6b04c80dd7b3f6968100cc50ad084de5088fd50c10c50c90d4195094ad8fd90cd0d0df4d8c02ea5941a97d65b04d8ee9950a411d0acaf8de0afce886d2a1f2dac13382e02b913e1a11b6ca9db6b0498070eca978061f299681ecafb6b0404223f83f93ec4273fc3ed42a37439090f37706f37d3e43a00e8743804e8404203f63f73ea4254264271fe42a68fe8fad0a10a4ce0ce861a1145c44e069c3fb2a201ca9ed6b0432a5520106a28942036d2eb32e2b63e917723700ff0fc8fccf9908508908d09961fa3f63e742442517d3bc33426416d3361a71a32b51761743e81732ea3f73fb371)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x4047f4753ed4764694a44a54a64a90b947932a46a4a74a83b81212e732e32f06048bb019c9b02b08a911630ec22f0f113b2fa26e0cba8480532ed00a984004ff424793f943f0ad0ae0b117c1fd0ac0b20af0b00b50b80b42e10b6011f11c91cd1992842d91d919d2910f0fb8ed36ea5d6413b533426c26d2bf00a973204b234954d62b04300cba54042b0eec7c0ef47c404771a846d46e46147c47d47e402bcf8d2846e04d11c5188c8d1fe1e950e810af47f3230f82ee342b4af801d94d8113922e076321804aa551fffed632906e9758ec100a5430044c849c930b4004704663be46743a4754774280fe1fd0aa00dcba0051a4be90e8bed1dd042f3a80f100cba9104aecbf4ea44c962fe0e000cba84047f4e887fb2a7592c13a937022200a94320421cc86010a112b00a7323041c41f76e950a41107a03fae8f58ac131a420a045010f01b952588281bad643a0432e8c60131a540a0404604363ae43742a46546646746a07a43a42b4684690e23b237837a0610c7b10fd18ced4edc1b0eec1b4ef82b4490f803f0a06b3b41b74203ee3a03a3413089b0fe0dd494213f1 0x404b84ae4af4a24bd4b43e94b24a33644e036a3200bf26332342c4e31f93f73f406f0097321076ea4ca410c2e6a72d96814710b7012d12a92ad2e4f9d2b92f0f99099a0ca97380432a4c6013b50e9319420a0404b04a64a747a4b54b64b73354ba0c3a81892a91ed2e12e48f51fd28103623e92f83381f142a4b30bc27d23b3233e24320e022787cb65a04fb91acfac2c4f882c804ae4a44a54784b34b44b54b80e84a84794b64b73262f634598ccd0c04f04c02942108420126628ff42e52bc9e82e90885c45a45a36e9886413fd46c06046f46d0ed0f90bf743a62b0610e98ac10bac87f65b042fcff48d0ad42e83f210e0113e17c84cba2a045a05f10e884281ba2d61b0403aa4a41b547a47b46e4a94aa4ab1e54ae47e46f3304ac3314ad3bd40bb0cb110b40a487edb6a05289298fe02bd72700b04660f046447f0e447e1fa22e2af444e45902dd24c04a247847946c4a74a80bc47c4aa3ba3f53bc1038c8c44cd18d40ef1e5dca87590449d19952ff3b64390fedb58050fcb648e8f9493e3) (cond (Nat.blt j 13) 0x1014a53fd1dd4814b94bd4c12d14cd48ced14c44dc1ad1854c8ca4edd1e06ccdd4ab53ecfd98542904f2300ca8658048c76ea18a41438621a0405244fa4fb4ee52952a52b3a92e352e3224704fe4ef52c0096521044c4ed53cd0ed0f36ea54a4152b3b03b14fe4714a33b246d420d9874290531781bfbaed98a04c80db032e196010feba78046a13c36e190a41ebfd98a04a80021508c16488f6ea10a41224843910b0402190c81438210a076590ca410eb964807fae44241a82b91b05d32a0a810ec7438071fae16810051882804ee4f34f44f522f4f84684f637b0ca9658053d93b13c10950990d8df01d50c2013eb4274b437c30fcd18d18b6e590a41db962190402e5894123e2230a9643807fb2d8a410f0436210a05290eaf6e4842414b7853921b076e150a410cb853804042f4b8ecbfd9b04dacbd772e58a412bf012f92d12d538d3913943e1127d4e80704b84e64e74ad3704303f63264384e10ea2ab3363cfe0ddc191e26b2a40a2ba9fd6b049a03faea20127d2230075212042a5c86010d2d48c47fcbd028c8c81951c91d81cd19bb3ee9681420421 0x4053d5625634644b756507307527753c4755660794b407c07a4221c5990fcffc053c5325335615625630ee56607f27d5365643e916a3ee4745654753ea4ab3eb43b441c51dd0e8fb09fd04af52122027252e1ae37107a2751fa07bc7ed65a04184188a18207c4620710732753fd077164078420014e94fd581584620036589415613a4471564563562fd92109041d4ff401d4c4811604393f9014d94b54ed4f14f4ea94f91bd4fc1a10f41dff6588241fd9621907f6590a4123206e4323f533326c1a5014c94a14a53f14dd4e14e4ad86a530fec758054ad3f14e48e5d72a128113e3e2288e94ef6ea19241294e58538687ec7a0329d0e012ad79628ab0194ecccb9169b61d70052d52352453253353426e5370702705275353ba13b3bf4654660615364a73bb3bc06242c0c7543804ed119d1ed4acef10a91e0baca2d4a149d1ddf24aa844334a352542d2a30620642662b02a40680651353f1953d21b041a01a81a53f4f90f989c2e5bb4ac1276270275272)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x405b32e45a95aa5b85b95ba0ad791896b56ed1953ad3b118509cbbc1d94c6010ef0ee0c7653805db2a1281a84b92b05c012d16b96916955e16cd6d16d661d90a415b83ab5a75785b53f8342e06d10f829d90e01392f96c13ec1b0a0ad26a0aea7cb86a06ea19524132e40ac8032a19010ca64380431d90e010086423042b76e990a41076c7eba6a041d005a357957a56d5a85a95ae085421804e815f15b50b96a8fb489f661d52410ac1a8d964209050c41808900259084123d4b15a34ee47ddba8549076e1d52410a13fb758643a042a190e012af1f70a4076738621a040214c841dba8329047dba754904884bec9fc32a14e012a00ca8318041f14e108681439318420a0400a7531804a98c55082810a7310804056e5645655735745755782af5685763fb4a73fd46d0a34a93fe0b14c8ac5f15dc2a594e014bced65329052fd4c54f88c06f8a94342e1029fb65886413771fc015c0a1fb0cbe8056953f56056e56f5701bb37e1ac5732264558d5c45dd2852895c8188fe12e0a88fe519c29c51fa2272f900d9643050a803b589412b32e717042c0a60a400d921304056552f56a56b56c1eced9620904c56c1a4ed92109051ed1f21ce486c13f13f2ed964290508c5a90981f82806982dcc4201b7d853a07b6150a41 (cond (Nat.blt j 16) 0x1018dcda18b58b98858f18f539d9882d92ad0d58c588938d8fd3a5288af02dc8f8aecba0bd5a2d6998ed9815a659750ac10096525057b04cd5aa1d6e52c13663673683700a3371539421a041fcaf4edc4c802a54d012a422387a953a0402a5cc01533ca9ed4b07fb5082410bf265014cd8b4cf988d5ed8917dd8c98cd4ac2c10ad2f41e0299086015346264b75f74b86344650fe4be4770acba8754904d0602bc2e93a312c075987531904cf52dc1e418bf650ca410a5321804960cc0488032a1d010ca7658041c832a1460112812a141a41a92658321a06196486c13c4fc2b01d5972a0e8132c58a1c052762133256f5f85eb6266276280754b04ff4ac5ec6290c64218050e54e0a94283721d52414ad2a3076521807f6594a411d69d1c6eb84a041b5972a12810ec7658043fb1960100ec874056a003285fc0fedba841905961086810765108040210c401518320a041ec1f804f75f13225e85bb5f65f75f83750feca5804190029950415ba5f7279a5cb84a0594395efdb843290403659141561a5c843a0403650cc1d94320904beffb50ca41a75b94b069dae52c1c86ed4b0480a765180697218e81758431a059610c6811c38d458c8281db863290405e3d94310905794014c40810a7510805d6108681943d21b04c97213b4ac1016dcba16b96856f119c219086015a14625be0a82ea5842be33a260060dba764904194bc94d908681 0x1019eceb19c59c9995a81a843a9f00ca984048b14a99d1995499a8b72a58a4152b4e407b1a428606010eb0894eb44a4898ed7f658ca41db96329055f86dc057c6763a766c5e466d66067b67c67d0ea67052166152267e06b5283a82e44e10f60780630054312042a86809f02b41b40190c48162407d23d07b62b5a6678186d51cc74a9476203802b890b10a763180448c9520281b0c3b7210ca410b1302e0a0b3763842b0406703a16665be66763a6756766775200655fe66a4fb63b4fc6785224bb0f00f40a534e8d3f42d0e881a01a42d58801e41dddb2e52811b046e0ecba680528d1c2996e52c10b90a70ea7658042c803aa1d010b2eafd98a0772e10a410fea6580696e10e81a6ec84a077210c64101990dd58e96c98ed8b99a59a87c14a43d02cd1cd8f98bd3c19b07c4bad3d8de15f12bc390e80a0794f20a80ee4793221660a60a8631804bdb94209055c068ff650824101980dc58d98dd8a999599999d9ac2fd8e98ad3b19a15e12ac1d499c2ccaed9654907b650ca416670f23715ad0ab1ea5233720e11eb0a8531807b658ca41853942b042a58c601316420a07b6508241)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x405e36bd6a76e26e35e56a86e55281e856e1f313fa8cb96a045891701807e1f7803ec6a56e06e112a16b6a65673ef3f75e21fb01781ae9ac18a1ac5a91afdb804b9789ad1595a95599b895b0fb559d4944e8fb02cc3bc7946a19a8c344bc4fc3f8f7daa7ec86a05d1f53d0447e93b92ec3cf2ff662810fea758052d81aa96d90e81a64b92b0772d90a410ea643807abf2da81016ddac5a9d7fdaa19edad9add81255b96ab67c6b95635ea4fc1315250e61bc562ba96429045f998001d90d010764318044c1781ac8edd8f0985d72a52815e0383c44c92dc864290403b219012c3b190e0139932e4a811e501aa0ee59f97d99fdab5ab94e03cd091699acc49da894cdac01a53841f9780cb44a02a8cb02ac4ac5e83396e19c18fd6e86894d82b18e17c42c5db2a52810ae016b1a98edd9f19f5aadab1ab43cdac53e94d96b9a81ab801d94d013e20a86538054d96f0ca44901ec2994cb721952413270a6865942b042998c82ac3b218e010ec7538043b12d4785d72e528100b942505d1ba12f863921b041d8c4201 0x406f26f76a95f54e800731020405f66f042163e6e76ba6f56f61a16fb66a5f857b6f80af33e53b3756a70be2c5c4dd18811f96804f43cd0b76d948241b65d42b043869dbb52c1875942b041ac1a4dad7b83a9cc6015aca7b953a0490b63c7a12b406e96376e06b36ee6ef57a5334a70b563e5746b45756f16a06f46636215f933c159818fd7a57fbfb2d92415eb0b55ea3fa5a93fb1353fc0aedb65329042ada9406e63f76bc6346bd6b06eb6ec6e05716b15726ee5fe2785781796606f16e553136b36a0e9165115dd4c02c91899f4ce772e5924163c5fa0b23f73f83f90ab2ec6ee1795f51320a9dca85490405e96e33f46b96ba6e86e96ee5376bd6eb3681634612f15753670e6118c9bb36e594a410a34af6e60e667222387cb96a057cd9e0aa805e66e06b662e6b76aa6e56e66eb5346ba56b6ab6e852b1600b643e5721eb0a15be653e44d05846b87d858838921356704fa1640e91d0061185c41958a5aa045362214f50fa3f50ea7538045c4717e166507ec596a1ae4ac1) (cond (Nat.blt j 20) 0x404376f072b72c1b61756f15b252643a462018adc950d99cdbf1bbdca9cadcb05e44fc5816c1bc16c5cb43e86d42e8588dcd5c06943c90e16c81808c14f44f43f45a43f9880bcccc8253e6b52660b90fb5270bb0bc0be0e00b20b40bf1640bd16b1660b30b501c910d59c9bb9ca5ca9cad2c8cc56d094a06ef5b072c5b367663c56f3a97250fa1393a867967a2849d9fb6e5d52416d88c46314362af4372b07071721b35e843f523fdb9629042b1ba5ba8bf9ca7cb65a05afda9c3942a43a03a438039c06267206ea7257271745af6eb7280f50f836e7216d9d4bb90c9af42d1b9e9b2e52810eca6580406236fd42e66b6e772272372416a52c5ad1680b64218052a8ca556246e75a87240784395ab0f26355673a117c6fd2a913700a9871055bcdfd9c03f99d432d94e01561fdb652904a6e007e6e12f5201f08d41f402e508c1fecb42906a1b2d2c1a96cb4b061d72d2c11a86a24c32e58e0107c6a3073070071 0x407386a672f72273d73e73f6b20e40737978dd81cdd3987159c04bd8ddd8c9b5d88dc9ced4e09c09e92b49b89bd76ae2726ff2aa61c80cd1b99af9bd9ca83b29ce010bfdc85429051bd7e09c49c89cc7e83b214e016e6273018e9cd1195a89cadbf9ce5ce9388d84363c5bf6ff73c12b66d57f1b47352e05a823f1b55e52226a91e51b66e426a0b96f16fb6fc082dd6a89c01d02e1b881e46e82a42d006397336a172a6fd73873916d1a75be6fe73b1e346866c57e7341205a723e1b45e46a856b4b11a81e456c1e507507b0a81b913556d1f21ba26f07601cc918dca1a81ca5bf1cddce1ce578849d8b4c81380cfd385cb16f5ce9785a919ad5f4edc6c9ccc4a059ceaced9a9c3b660e011343d64ad381b41a48bd3d0917e46e16c5a70ff36ea8b953a054ac7855e02dd94e011e30fa122cb9ed4b0418819402e54d01dcb7649043b2dce0106162e00b973004062f72943a6777206f372e730116d1bd16d5cc50f16d86a5ca84899f90ec58c5903d95855885008764504f841d0c42010ff6b72685290bb0bc16c16d0bd16e0be0bf0e00e10e20e3))) (cond (Nat.blt j 25) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1019c9db1ae9d8dcd9dc5dc8ce93e8de53edb5f77375f87741e06a55b71ec5e01a13e52772a20ed9868042f42f87801987c11f97e11f46bc5904e0696a1ae52c10ef5a25a326e6652386fa0bf0b5a5b863a043b4a942d47887851c42c42d82dc3b29d6011be0b20b10b701d9dcc5db1db5db9999dc8e84288276f7714a84f55f456762c27d4a16a2231669629370019b1d99cf1ad1cf5cc1daddb1db5aedd817c5db9d95d9dda19f9995dc5a857f1dc129ccd57f97d17cd7fc8c18ad2d92e19b98f6e6190a415fa2e35ff0e87318058a18987a82d772590a4176c62f72f6e94bb62c27763b72b019a1d89ce1ac1ce5cb1d9dda1da41f57b5da8cc0dbd9e8636e1385f876d5ea76c7655f076b6bc2e06b73315fb4b24b40098763057d0ca4ced7e0ce8d84ca11e065e6a97db6b04ceccf1c9ccf8cf432994e0157967062532c635a96db2b04066373d7336ab7347277627637640787375e87655f06750635f128663c7685e56b27673776be73c73f32c5ebb987429057c97857d17d9cb97dd7e17e57ed7e99b57f58899f988d8c5c90ce1895b898a2a5b2cac1c96db2b058c03aa5960162d 0x407a176b7a67a87a909c6f66317a263001a99e812c5bb9dddda9e95e99be82ed462b76b7a852e3ad52f00dcb9705bc58ad21755ea1ff07d3f836d566526418bc5d0e22f1b932b66407a4b30bb4a132c1290d48d29dabdcd84fa1e58c68116601a8ddf52b9dd1e89e8de9109d9f98b4fd9e95af18b18a82a54c601879531a050807ec1d95c5aacffd28c5f948c2e87a8fc661d90241009531205c654c281a95ed4b054c9902c10cb9318054d908281167478b93d42b0407724a376973c7777787795706e173d5fe77a5ff5bd6ab1f23e03eb5e64300ad3600c6f52946905ac69d2906a86a44fc6b06b56a8032e1c814e91aa1ad16c1ae16b4791a21a41af1a51a71b41b01b12731b71b31b2019d9dc1d9dce9dd5dd95b9cedde16edaa47c06949eca99790642e06b4a34a213d5a81e41f51c38838c7949d07993d11e032a18e011b30f40f32ab1e70bb1e801ce1dcddd57f5de42a5dd97f9dc4decde8801cdddc9dcddd02a1dd4de8c7086e709de07770379) (cond (Nat.blt j 24) 0x407bf460113f8abd494ac007b87267af7a27bd7be7bf13b7e20f306c6176637e05663e556772d62e6f05b87322f47bb2f53e43f243f4f2214c0773e53c09b9c98d4b19c436e97b37b14fd2ae2af52401eddeb5c95eb9e85ef1ef5ef90f9cb1989e89efd2fdcc58b5bbdca88ddaf9e9df893c41acac1ee8767052fc8ed95a044f72bae62812ac5212ab7ae7b094b652a04acb72a54a417af01ec9c81ea5df1eddee1ee50f03b4199245ef18f5ee96c8efd585c9dc91badcb18e9ed4ef8fb1cccbd13b1ca94e1acc45397ad6e31d9f834fe13e7aa295e96b4657c38872d6b22407b177b7b67b77b80ec06545013d7bb7a97295377b93be56072677d5387236ea72b6397b43bd3eb732c96ed2b040261d0414fb1d49a1f2e52817a9b94d21b05af95d42a1cc2015a757621953486c1739410a05c95aa807a97ae7af7b0531620b05ec8f89ec001950d416683796e06a96e37a06366b57a2637229166004310305505882c15a1db9742905a91ce55068101aa1e89bc1de5db1e9dea1ea5662d7aa6ba7a47a17a37ad7ac63063837163b63a5294f267076e4fa4f4 0x101fbdcf5f99ee5fd1fd57bdbd9cf99e9ee9fdcbe9c9d9b07999b5491ac08f09c0a80a849d8abb72e48641131274864b92b059ecbbc07ec4fd7f17f24737f473e43a1e272547126c0ea06b6604706ec5721ef573259f08e54a489c8dc76ad6ee6ef739651a0432594e013bc6d4d9f1a97e3b95d21b05ce544281516420a0407e64f77eb7ec7ed6ec1b163a52312516207c1260f452153e56a4ee6f677d1a527716916b322154c85a803b5094107722123c1806ea7e44f57e97ea7eb7ec62f6fd1bb46926426567543d63846807a275266005321604be5ba848c3c53fd4ec4fd4805a13fa58f486c15660ca7538054b53a47ec590bf45941cc8e032194e01b94ed2b0723ae5a8101ef5caded1e9df89f8df903e01c5c6687e556b3ea56c73266c6bc7e86652f266d7377e77e05bd3e92f33f746423f2f42ff73e115188428173439984bdcaf196bc67e45ce5502816ea4e353f6bc7b601ee9ca1ec5e91efdf81f843d41b9a65f91995f895a0f9d5a5cbd6e9bc9cd1ef4f98fd11853d0bf034fb2f22f6294c9ba0bddbd9be5aed4f826732b352e4e2265)) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x10018267747fd7f0060ac182c060b557756b17f1060b8c0a0354818dce7f673e6b337963a2ee5a47b12cda19c9a8d2b1eb98f949dec08e884ad2e32e407f1204a44bf7e94e14e26261eba4b963a043fb712010c43108054e03f2e92014672b4d87e65b04b831361ce8101ffddb5fd9fa41824060941826397f5aa9fa81827191b58c1fbcdc9dc949d2f568df892e029d0c60157d47500b984105688cfd7f529c07fc7e60608418220608cb7e70609001950cc1075d965439058ac0190c8c17697e976b72036c7fb76c57776e77057f7a47745335a07770720f34774b20a8740805eedee50e51fd3914803fb292011a1749310a06932e4e81a4c963a06e4f486c106453f01fc9d81fa5ef1fddfe148d9f5fe9d904b42981c81c563ff5a15f07675a04772721e80f063d091d91ad2c1a8d8f07d48fdea5c9c6f99bdacc4b9bd1bc9bd407f152273f7e87f67f74785ef67c7f94762711e763c4754af1f418bbc4b5ca87a0384f5b466556f0d4b46f14b826a122c6670e41bf42e1e40e22a25ec01fc1cf9f9dee9fd5fd99edeedfe10f98edca41c0beda849c89c5998a846f48a9494a899b8abd02770c9984133276 0x40060edea4183206094186006184186206a3db9818260618c184189ea99b1eac182b773475060f5eb99bdec0b153ccd993e02f4dc862f16b86a76734e16394f90cb8548043a96c93ad5896f9ff53cd998191b8d6d07a4c852a047db85219040060dde94182e06084183c060f4183e0662c76e2060893bc183f799a1e9c182776f471060e5ea99adeb02e4dbb725886416b373d4a432306089f90ddcdd9f983b2152013d8dd6d0e4ee0a74308050d484281634dc85219053c80060c5fec1836060e018057fc060e5747f64018c84c17bb0750032102044a53a001d500815c006091fdc1832060cc18347018237f8060d5463e77d7fd060d818273a043943b43a00182c0608dfd81831060c818336ddedfdc18344d8f5df1ff0dfc182e7a15aa7b71c27337a27a35a156612b36637e0a60a51264e57ef15fb5ef40060adde418227f5060c01831060c9a6b67f6060cc295247963c77b7fb76337e060b58fcdb5e81aa19dc2b598d9e03aa152016637f30938c490d0a35a936a2f600182977706081fcc182e060bc1830603b21d2016377f3060c0e0a23d8e507f86a537b77b7eb4af7b84e62f40ecba48042806c12943) (cond (Nat.blt j 28) 0x100186f7bd061981839061d01875061d81f818d50c183a061dc1d9ef81915a5a80183f7a76fc62d6a32ff7767bf5e4061c5f95f91f9963a916e3e116f7fd7f5060cc8ccfdc8532905ffda00186d7bb061901837061c8187407c0614dbe01838061d418959d9f9ef4183d7a56fa061bda84bf5f88c2060730757bf005431305298eb9f8d35f25a67e7060b57bca5f356b56e7ea5f05f476d7ab0f1749531a043c57d02a1d06016603f8523568b94d63b041b17b80061a1ed8183f060c8186d061b8186f07770e1dbcc1833061c1eddd5626797b87a04a2061a99f0ea9ef5efcf193bd5c5de13b83b9e9d782ea14ca417bb0c40b20018667b4060f41830061ac186c061b41d5a319f856f1060c4186e6d5819dded9df9280186867a3a87bb7bd344193b43214c6010f577a5bd0eb0b07a4d95432905ee00060e8182d061a81c9724182e7b2614f418334a45f20c89c1828001862060e4182c0619c1868061a41c5620182d061a81a5ec5753c673060c9de9afdab9bbd1f1ed59d99e8898bcb6e14ca41661219d93fd3a1fa42a1506013284fc4a32fd2fe4a00bc4fb4a5874921b042dd04201ed8532906df615281 0x40061c1ef81867060e81875061d8187707f06458409bec183b061e01ddefc1959fd5a9a8418607a86fd62e7e36a43203b24f76ed6706bc6a86a523452e417)))))

theorem ok : empty (outer blk 29 500 30 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 29 500 30 CC8.ok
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
