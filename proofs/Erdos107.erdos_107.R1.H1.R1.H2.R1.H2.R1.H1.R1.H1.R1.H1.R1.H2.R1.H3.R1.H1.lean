import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,true)],[(2526,true)],[(567,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1003e43e83f04e4a0ae0680042103044881a01cc84201004320507650c86410043101041d81d8c4201db86319055003c43c83cc4bc2d84c03d03d4000033c1ecb9419043b658e01987d96b072fb65a810087322043d04b82d802ea50c187b943a043dc0261cd41865943b061ea50e816c32e1d6010cb86580432ea1e0107d86b943a0401d4c9810753208041ec29d4ca0100863220660c8424100a7654040194c801632910b041d484201a7ed96a0772e442410ea73280594ae46c1529f2d96810bc0ee0f00ca8658076e19064138c99042810befd941090438000b2758643a061d6e4ec10620edb8780400ab0ac0ad0ae0eb0ecdb8654907721952410700b2343b218e014df4bf6e502413c00a60e50a90e70aa07c102b02b82cc3832bb662810ca86380400a30a40a50680e20a60e30e40a7a7b943a069ee54a810ed9438061da50ec100a76340429c1a43b6e5a01064dcb940904036e51c100ba76505486502c1db42109041d948601865942b06996d0ac10a865380432994e01a8ed96a072bb65a810fea8780403fb29010321b652c1b86d94b043b219601ecfdb8a04006a06c0730094325061d650ec107532180594e50ac100290025084c126e17652c1fd921090432e14e0100d96250614e58ac100000013c107b07c07dd94210906e5084241f942109043b2e9a010ecb968043b72ea01c65d94b06996e52c10ea653807abf71a81fdcb9090772fe52c1421b90b043b2d0a0100d401b83b6ea201a87b96b043b2a1e01ecfdbaa040ecbfd4b0403f6514165cb42a07b3f65a810ec6538040000000f04000007c1000002f05d7800001fc17c00002fc1076543804032e9c810ecba78043b6e9e01009876505b000006f05b954321907550c86410feca78072fb66281603b655201ecbfd9b07f6544241432510b041d8c820198632190432e18e01b86d54b041d944201fd96519043b659201ba8d96b06590c86410a86438040000003f04000017c1000009f0400002bc1a8b965a0432ea620100ba963042a5952010a854280595084241 0x400670660e7063005d85dc5e06d04ec6d45e46dc5e829d65d8ca506c1d963219046dc4fc5f83e261ee5ac157661d9241dcb94190419819c887ed96a05e06f00cb984042fc3a1cca01443c560c765380450ae12706717a0e92858c2a05881d0016c16d16f1ac1ad17007d0a20ed9628046903b65960107e1731740ee0a39653219045dc6901d41a83ac28c1e41a1ddb9421905d009642105913d68e4832190e01284800321d4810ca8758043fb1d6010bfc7ed96a045bc31d90a010c763280489876419042bc38829cc8201004f44fc5805f85841f81fc1d94ca010f70cb965805a0fec878045902f81941fc19e9f2e5a810753108045976594c6410b3c8ed96a04292ea190641a86b94b04292e50c86410c86328042cea1ad0ec10b7db4321904016d16e13206006d124065172139583a01a8012e12f16c16d13116f7c32e50e0106306a305c02c4198edb9410907f6e50641143940214c8811c32ea16010fe85a943a04f0049c18c3b21d6010bdb87d96b0401271651280650bf13d12e13f08580913e0f80048c4905843a058849858c591464c87cb96a045944b1b303b721e01320ca506c10b334c0a23880b70b6dc86319077219064106e0a8632806a32e5a810f0dba8649076ea50641615) (cond (Nat.blt j 3) 0x10079879c7a489c7a802e591010f80f91f31ef16912c0711222200bb0ba13500b94150402e440c1fecb1090431fe1fcca8d96b046d4012f864cb1b045d85d401be1bf1e01e11fe1ff1e20ef1b41f70750f20e81e71e81620a87328047ac7e03a41d458c3dc2b83eae3b65a8107117fb2e52411eb0fa0f3fd94219044bc3ae1d6011730600fa0fb1210fe1221241381e11f31f53c2f44a01884a44a801b81b917d1f71f91bc0e90eb06f0ec06913a0e21e11a306b0700f20f560032ea5813c6b402ea19c1a65b43b04a145bc1c802a1d4810f01300ec1660640fea75805f0fc0a763280401b31f01b50e20f10bb0fecba8043e01a19d965219043c43843d2a2e50e810f70ca8328043e04a44b06e86cc01b00a865280432994a0113913a13b13c006a46a879c7a06b07a47a86b42e8032ea0810e617d0b20bb7d912a1b11eb1b212c0feca8805a0e11370e20be0aeca9ed4b05f4bb50c86410660ca63280418ee9b50ec106187cba6a05e069241b43a852c01a11a21bf1e01a41e11e21a50b20cb9638041981fc1d02d02a848802590c411a81e2123066601a9a0c8652804032195019864219043214ca0119a657135875942b042ec2f038a9f219681652941b046941b43d0398207016d07107f (cond (Nat.blt j 4) 0x1008c08c49b87d49bc8cc9c48d0585e2631b116d26916413027323a1b426bf943219050ca442c1009432304adba9109076e4c864124b1f7432a91b0432e90e01dbaf94b044885e85a05c194aa46c1209b65d94b0490089489898c7a89908a09949988a44d84e02f04e42d84bc8cc4e88b89a08bc6a403b661010b71301aa1a613e0f50ed86580590b81611f813e13a12afdba949042ec2b88d41ac1a04844883f0037219c10a8185a42a832d94a010ec652807b3f6da811fb1f91ed9750ec1007f07f48e88ec7fc8f08f48804b5972d0e81c65d43b048f48908fb2fb652811f3fd432190448821cc86011bdfd42109046bf19750ac11770a96528041d8c86010096535046a84e258f50ac10075321054c9902c12280a8752804025900c11e31281e2dba94090401eb1ec1ee22c1ef0fc1e10f50fe0a20ff1f41f516f0f70a31f917116d1250bc1285828173940ea0bf0c2a180e51670e10eca758041d82c99007a47a87ac6b87b08a87b43e868c2bc3a02f43f43cc5ac7cc5b44a44a84ac3a47dc4c43d04b84982c43b729e010c2783b01c42f82f43d43d83dc3a85fc5f801e71ea2281eb2211c1f86f45ac6ec6f82f45dc1c1e 0x402a42a52a72e52a81b51b72bd13b1b81b91ae0a02ae2282b213c2250ac24afc7841a01e05c98e550a8127907900d95450421f41e85002a12a22a32bf2662e02a42e22a51b213e0ee0ea8758042cc390ae46d00261d8c12e226a2a91fb0b622e0b02ada97b96b0401d0c8c1005432104adcae06e02a5d0e010765428046ca1dae52c100987470469029d90e019843219046fe9f2e1a8113d1e00e3865b94b050a7c843a050c8ed94a07f72e4641227eafdc8a04890026f2702722731a01af1b022a1f00771b12a81a31a42782791b70622a3061a7ed95a049f0aa4a8c6e432d90e013022a720984026c2312ab26f2ac2ad27017d44aa07b41d08dc9d8988885f0b022322222016c16b87cb63a061f2d0e81fecb909046cc02d0c94123a632b91b045c4022b2692a70a616b27007fa7cb43a050cae46c1fecb9190402652a3db6f94b047943b6d96011acfdb91090401f127a07e278232008f49ec9f09809f89845b832ea1a0117a2312750f30ed0ed9408046f05949f89946fc1c03b8f276443ce1e990e81dba93290401950d81ba6d94b061daa4ec1865a94b0432e98e010cba658042c85c04632a91b047fdba91904412b1721a3))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x402fb2fc2fd22a6c984214842012222790ed985804c848de16590a811e407a008432505d7210e8106f1b21b31b4a5c842a043fb2960126ecaed97a0432a10e010ca7438041829fb652812f60ea7658069dae52c100bacbb0bb4ca4ac0ca8bb8caccb0bbc7f07d439c3ccc906887fc5f08801b4bd0cb8bd468cc989b0be45f81b81bc2d02f46e4021d0d010700098745040365d1410730cb8438042ad90740edb868076e3e52c100db845076e1086411b4488ff2fb65e810e80cb765804f986521904294842012271ff00a532405d72d0e81a5cb43a043b71d6010edca58072a3652c175a843a043bc19018addb652c1c76d94b043b1d9601ecfdb7a0400b40b50ae0b60032a10a012a5ba8d94b0402af2b02b12b22f02b31e01742a50b72e81e31e42301b92b92330f32bd0a30a117d2ea6543219047ae1e550e810f8309e8a00643210432d90a012c2847f47ac7b47b07cde07e1f6081a84844881988eca8802aa2ab2ad2ae2e31be0b22b42b82e51e708b901949f802a92e726e2e82ac2ea2ad1ba06e2e52360b122a2ec2742b32ed22d27f23e07d9432109042a590e010eb1fc23e07d00d9645061dae4ec123b08ae08e41e0694691c1ef062 0x4036a00dba8504dacb90033036c36d33136e23f0f326c323371338dba9519061ea552810f80b3331954210904cd88d4032a36932d32e23b0b865380440c86538046e4998bf47cc6ec7bc3bc69c3c8032732836536632a36732b2383601be23b1b833523133036a3311ba1bf3620ab79f0b27448caa07d4926408994bf03b83c43d46987b87c82d87886a8af09f02bc6b079c798795426726826f0fa1210fc00c98c9cbacd94ca4d98d9cca88dcbf05dca9c4b88e88ecbc4cc0aa83e8afcb906fc52a22b83332b72b53622b32bb27b0ae0b026f1ee271174dcb93290772e486410e0171276271653b92b04af89903803d89b403223633262702f81ef00ca874046f0032a1c011eb1e700bfcc80c84cf4b90cf8c88cfcd80c8c8c0a808a4ce08cc6c0284ca0d88ba8ca4a8cce87b46c82888d828c0372e5c10e7542937250ca410e9865c94b042a5454384ce03fb21a01582986802a95607b190dc0a7652804298c9caa89d85c4b16606b2a1322) (cond (Nat.blt j 8) 0x4037937a3b73b837c3ba2b736e2fb3bc3a33bd2b487a963a046b6ea7552c13a30ebdba9549061ea54e8124ea08849f003743753763b23b33773b53782a52f52a82bd0f63b737e2f82fa07e2bf0f70f8265743e832a14e010fc0fe0a428ea098ce2f237bdba854906ea3552c16cdf4dd803703713353af3733b13762382f233b37aa7b963a04bb87ff2e7552c12f31fa37a3a10e2532940b0772e55241a7b953a04036a36c36d3ab36e27d3602eb3742ee1ec06a2f006b231235225245ba8654906a1ad52c136d00db54104dcc03663672e30ca862804db8de618a506c1862951b04dd83008bca84afc03613623633643a13a236a36b2e51fa236325410a06619506410e6364009542304dc002e5510130033c33d33e37a37b33f37d36026d2bd00765320488029d94e0137326e1eb2a336337d3642be1801d94d810631ec2a40bd3742279853219041bc526f2f90700e33cb0c1ccdb4390bdcdb0d94021950c136a2b333c0683623690a818cfc500cd8cdcce0dd0becdd4ce4ddcce899cdbc9a879c9fcadccfcde4c84d80ae87a4a850ca546c10b937022306c00a7434049ac384733914cfccf29ee55281db951090772e546413632301f93641f833e3651fc2ad2ae1ec1fe (cond (Nat.blt j 9) 0x100ebcec0fc0ecccc0cb8a8c02e594813b73ad3be266fd9654904bf8c06e06f00eb0eb8dc4ebcfb4ec0af4f948f4ed8cc0f9c8fc51f22ab2b12ac3e809044ec4c8c1f8ed0f00eaceb0eb4eb8ed0ed423b73b03223233623240cefc1a01a4ef81ac03aa3ab3e020eccd84c8c3b218a013bd0660673bc06900ea0ea4ea8db4eacfa4eb0ae44d4f848e4ec4ec8cb04bceb4f8c8ec4b4ecced0d3b7d95321907b2fd52c11613e23bc2fb2be87b953a041c7fb2e56410732a33b62a43b7c86d54b04edcbf0ce8500e90e94f8ce98acccbc1e87b41a4eb0ef0bacea8bb422a713d1e81aa3212ae00e84e8ce90f88e94ac8dd48c8ddc998ea4eacc948d0de0284494cc4329cca010b232e0cdb4bfce941b0eaff6e5464106d00df8dfce84efd03a832226cdb9f54b04bdcbffd50c86410f0fdb95490513ceb889c9c4037a37b37c37d3bb37e2ab06023f0612ae22b2e33a406222d2e57ca9822cdc01ece9c984bd89941cc7 0x100fc8edcfd50cc8e0ff0dd8ae0bc4bdf50c842413cbc4bd499e5948424100a8654042a148601c86d43b06e1b50ec13a20edb85804e88d94f85b932a04d00fa4fa8fb10a8fb4be8cdcefcfccdb4de108c3a4588700ea874043aa1ca013ef3bb06820d98d84a24b3003e63e73e83ab3e94273ea2f727d27730fbcfc0da89f89e4c85502c15432109044f7d0c842410aa06b3e832c3b9986540904cb42ecdbc1ccab4ff07ec38c3b21ca013e9221987210904cfced03a9c8601339db9f43b04c86502c1a7b932a0403bb3bc3bd3f93a03fa3be3bf2ec2e53f42ef26c2f03fe3e51b83e926e13f3f60f20b50a12a01828c01d8c98107621080418032f73ae0611a087a653a04a98b90290bbc6882ac8dc6d8ae06e02b02b4f8cef46cce90ed86ec6946a46a069c03b73b83b93ba3f83bb2e83ad2eb2ec07d27c07e0cb653804efcf807e8f901f8bfc4e83b4c85d0ee1615450e710fc36ea106411263320712e13e90723e80702282a92293e5328410a04c9403b53b63bb07a33a4c03b23b33b43b53f33b62e32e63e03bb3bc3360bc32e13607b07f3731c3b4f9c32e18a013e506e06f3e40710caf4dc01eced8ef0f8c28032e5520107e3af)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x1010d50d91cd1d10e11d51d90e4d98da51bc1ec8fd0f91e10fcee48c86e45b080ed8638048c80361d9410ed8718061e4c86811f91fc23f863942b04ba463672048e1ea54681010b90c11b0fcd1b50c51b91bd0c8cfd03382384244672bf3634714383b296421090561b100643250458cd3633672203e53ea3f2421950b04fcf6e484241dba95090402e4c941487bc7c8a9cca0025485c10fa3640fc0fd1ae22708f88de4c84880518701191195198f90fb0fb8fc91a6ea4842411ef1f3653a92b041bd0887fc89c7f7f6ea42410cba42805086a42c1010810850890f8f950fd08d181185090cc4998cccadcac4cd4198546342a3a42ae2ff2b23e70073212048a4bfcee081ff3a03a133a3a522d2340a93a8d542109045f02a483a63a81fd2f83b60693f722922a3fc221b65d42b0403fc3fd3fe43a43b3ff42032d2b232f2ad06217e43f42600976270581742c920ce4fc2ea750ec12ad16e3350a522f721940b05d0e87218061ea54a8137f3a165a932a047909d21e98ca8100fd0fd4fd8fdcfe0c94c9cca1a3fd3fe42216d963210904dd4988cf0cf8e2b832d3302c23723323fb42d2f7 0x1011f11f51f91852ed1fd2f12f4eb4184e9934a54674a642047216e46317f4353fe3ff2aa06d4519528d1984ba9ee18e8100cb943044b77258ca412a907c2a4220cb9fd4b07b27f52c15cfbae3b25a810ec9658069fb25a81190b29ed94e81420461dcb654906a3b25a81eafcb6a05084046f4344ae2bc1f043a2bdeafcb8a04adb72e1da41011b11b51bd2b12b4df403fb2d4140ac4dd429cc86012a6d964219051c91ccbdd0fcba8cbcbed0c1e4223eb3ec277331689e51f89d3ae7f52c10d080c94ad72bae628127e011a129929c4e0ac4236b4a23f347c3bd0691ed0119519919d28d2911a12952991a4dd84acca90ec79d2a11bd2a44b50f07a07a42a594e0100ecba4047a47b2610842411b20f20651e9dba654904fbcfc7b2bedac10b4d965409051bc1ec032e59012bf26c0a926eb65fd4b049a0043c43d43e47a47b43f47c47d36d00cba8404de43b2ea20142f36426447d46447e3be0e31be17187a964a047f851b43bf3ff3e23f23bb37426737026e0e326927f70990bfcce06dd0ceea7f52c10e3ecfba8a041dccc8184fbcefcf84280f8fb3ee9a81434432) (cond (Nat.blt j 13) 0x1013853f93fd481485390fc5184fa8ba81dc295b5235244a643f3f73f83b40cba75805398fed3bdd6a50e8100987550474782ea4ff4fa853942b051f616e5928185b942a07f65902410ec521640b0404b94f54f64ba4f74f812b4fa4e14fb23ef5421090765bd52c122f0aafd9650905085942c1012c92cd3c11dd3c52d53c93cd2d8f8d0c48d13d51f52f08ad1ac8d48d8af11e02a08e05fc7a6e9f652c122c987d94b048e61ee592814a40cb9648041b508ea2e59281dcb9509046e07f05ea9ee10e8142722a1e8cb8d94b04036595414320ecb878069ee596812602af2be2630129929d2a12a539939cedcb881acec0ac1d4af4b042a33422147c46d22a42c43f1bd42f4284292b40772d2b84e10b40258c9412b5d96210904abc847f46e36a36c00fdb9505947771d3a82ba2f043b4300a86218051f21b2d0a813faecfd98a0661f552c1d98654904284894047d47e47f4624bc4a04bd4be4a13ae10607f3a7504bc1892991a129d08474644731304221a04360a02633ff2244234202ab42606e1fb0c4c8524a0bf3fd42542742842920f4352d0a91acc34e42e (cond (Nat.blt j 14) 0x1013c13c52d53cd4c14c53d10849f4ca4fe82d4e4714fa4744e65294244a9083912b92e039439caccac0ac47b92ad188eb4cf51b0c9c04f347c47d32f47f4e6013b93bd3c12cd4b53c54b94bd3c8ffd4a0780d3f80a55273a54e44f74b94f800dcb870438721f65ac10e15280d1b51b92c8be82f54851a54891a03bc9cd18d1e5290ce4f9cc8cede9f218e81013a93ad3b14a12bd4a53b54a94ad3b8fec93f40a11bc26c4f352d4f426d26e4a32701b74a84b04b227323b682a48e93c0c4f11f60cb8428051953d8bc48c889471b14a45222f70bd0be1ba4fe426863952b066194ca4113222447063cb42a043b718e014a500d9525053cc6e89acafd2c0b9d38804e34e45225244e73f43ed07a37178348dd53a93cd3c7f661da41013853893fd481391485488fc9c3eb0780a62635244eb412dc99099434e84e926732e1b326a142807b4247a4a723223c22a47c513c4b47e4fe 0x1014814854894f94fd48d5815854910c4fd0b42a0b70c7321804391d2a15285625294a32f34bd4e54e74332a22a30f62a51ec00c7434043dca9c8c71fb652810bc2312293e5549a5db2e4e8132a0c8dc8e09ad1e0ccea32e52812644b6545985013e93ed3f14e12fd4e53f54e94ed3f90aca9d0b54ccfe4527c53d52447e2a11280ee3fa4b84e00f027d27e1f00fd0b10ef0f11eb2a01e7863b92b05484a8879c2e3f6e542412673fd5344ac52e4714af013dd3e13e54d52f14d93e94dd4e10a08c94b032e50a012784ff53952047a3d2d12f12f89e49e83b49f002e5494127e0b4348c58f2e4a811651ea27b413813c8bbcbdc04f34f44f55314b85324f65335344f74245233fd2fd0aa0b8449d53f14d93f5252c4282762775210e72791e026927c0b21ff2c5c0aaffb2e4e414e4153e91c47812ac7a12e12e89e489489889d1e401d90d814be2ff2aa2f92a82ad3f132a30d4bd088b10b88b49811b4ca08e48e92b0b13c4ef2ec2f4))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x1014d4fb8df92b4da005305315324f556f53357057153446113243a0e70f5181b94e53ed4e92d14993dcdd92d478ff72e52414623e64e85362f51324b14b533d4b24b81202ad4780b51e4171cb8d96b052b884b64b84ba0b233909398decabd0a4df018cafc04f256c53056e5314ba4bb4fb46b4f84bc5674bd4be5355244fc0bb4324bf33952bdcb652904737213108052b52c52d5694f056a52e56b56c52f43c4350e20f00692ad56e4f65354af5215642ae2af0ff2b11f81202b40ea2372d4c93d52aa9ed90e810a02fe4e32264e84f01201210a1cb6d94b048f01f83b2e1a0100ecb840403b2d9010ecb658047cc7ecab0ac93b424e02234b25234b44b64e9014913a558d49d5914a0ba92954f4ed53bd4b92a49f43e03e51d8dc4a943fa1d6013fe37100fec8405708acd3cd3c93d53d005215225234e652456156252543242b0b80e67d4ad2953dd4e90d50d8a943d54bc7b83d8f4203f531084bd52fd39c3dd3a43e08d08d4fa4ce89dc243e36c1f25290fa2e428b847bc7dcaa13b8b8931ff4bc4733be36e47d338 0x1014fd58159c5e85b558a59750ec10fe421178014ed4f14815e94f95f14fd1b11b832bd5265651692b416b4bd3aa4a44a63f11605625254bacb9d43b052fc5f85805fc5f0588053953a57853c57957a46a4630f05625633e73c25204f24bb36712a56e3eb37f5600bf014e14e54e93f55dd4ed5e15e54f11a44e9188e5615235623744ff12c4f14ba3660fd52e3a3141d91acb1d38d388237e4bd1eb0b14e013b2b61ed1805375385395754fc57653a5775784684364fe1652b956057a5614bb4374e20752ba1282bb12c23e2bd3ff2e03700f62630c4e82886ec257337752b2681e7015b06d12bd3b405355365374fa5385755764662bc2b34341634fc53e4b94ac4351370fa1264aa4ad52b4ae0a87218053ad2aa1ee54a811b9014c94cd4d13dd4d55c95cd4d918c4d10f03a43dc807053c4b65284f94653e94664eb4b34b44b83604b54bb47b1740cfe8dac24ea4bf3725294e24e056c53a5261b607d2b01b84be4bc4ac4ba4b2) (cond (Nat.blt j 18) 0x1015f15f47e13c96916995fc057b57c5a30e51ed1fe57e015e15e56d94f56dd5ed6e55f12d4acc9c0180e5bb5635a25bc42642a0ac3c0190c8c12f10b8643804bc494a24f83e5096996902d405755765b45b65794a60ecba58055ec4ec2e194a01a5b943a053c4a9d5a12f4029cc8814ba00a532604ac8f8949d906810e93a24b1529015b95bff6590641576470d986419054883b4056b56c5a95305aa56e5ac47c4d6b94d95d56bcb905ec6a4543f4433ca128006532304b57a5711310e45604ac3ae5244a2292fc3ac1f9194d015a55a969d4b96a15b16a56a91e913d1c835ac5345735ad3f61cd643210904b845e0fa4494b883102c15e15bc4bc3894f92a8eb148928084bd0e907c4632c05675685a552c5a656a5a75a84783a352e4703cd5aa5325715abd964109053fca1761a41b942c1233733ac4eb532641b055b04b0184de42fd4ed69f2db50ec1321640b042b1294e9c2a58ca011754fc987d43b0765bd0ec185b632a043805d50e81cf21f50ec1 (cond (Nat.blt j 19) 0x1016f16f56817e96f97f13b0cd8ffc6f56997954fd39c18ccfd398af84f0bc825e04051684a04a50a03e41654d2d87ed5d5c4a40764e8016f57917997b365944241728651a047e17016dd6e15f17d96e97e13a2597652c1d965419044b46dd6816fd4e53849d88bcca0ae01c0ca4a585887d52d0d26a13f2313be52a0780e9016d16d56d97c95e57cd6dd7d539518c3cd4d90d8fe08d53fd016b06a5f757f5be5f853833e32e074d987319051ed03374be2b63bc0a7310805788ba52ff658c424112a13306c527631a0772e192415bb40f896d3661d52410a754380449f72595241965fd4b044e3b23e5ac11341ea87c943a0405a85a95aa5e656d5e75ab5e95ac4b933507078036590c13225ea5725b15eb5ac5ec3f590c86414b232a5b247a5b65ad16d52557c4f100a7324051a0fa46f829c842015b64bc2bb4f91260b85ba0fed9880449321f552c15be1e2a86ed5b05ca190681fed510906593546c1015f55f95fd6ed5896f16816f92b81956997815a169d784c8472f720be12a53fd1c4fb0ae060b100986530445ac5a31634fb5724e73e02b30e9fb21a810fc0fd0fe5a75a0 0x405ff62063d63e62263f66062353000b8761053903982d1057f6616286624d8b92ad98c4f4dc58b1194653c4626605360a8543805a5396d6dd291c53e565755b95b42c4dde1d6592c1201d50420126152586c1017e57e98dd8e17f18e97f54a97bd48cded8f188d8f46fd3c4df14c0df4a8904f237f52f0873208050534008532604dfcc81d6e58e81402a02a8dc10c9842c1f64321907f6584241d97f64b05d4a586c10ed97580405ef5f062d62e5f26305f30b70a56325f96330790ae36936a4fb5710b94308053882dd8ca01397f7fb2dda4112b0740a02f65fa1a900a96520429cee4d3d3e53e14f075e187a965a0538821d4ca0152585a632a04dc0bc41e832dd4a0175b943a0405e66236246264f65234296286296274fd1a252107c57f0a853280549216e50e8152b0cb85280614a506c1017817857f96957fd78d8853c41b56a579c69c2a01d819188d6ad7a98916d81a81fd090ce8ced94ec5624ff06fa6b943a054f93dd7c90b92b80298c881529694cc4dc1bdb0f240c80b104e05ec1d54815e0fc4ffd9631904d13e312e3721cc641))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x1018d98dd9d19d58e59dd8e959d9987f19903f8ee19e59818b0a3b93ba47a3bc0f636f43f631018d58d99cd9d18e19d98e55991987ed9e18fd9e58ac7c99e91a03c7594c86410eb3a7987d65b053819858e8b946b53d829d82c3b8bd006326336706716356736365630fa5263b467563c6763b51ef6773a554b4630ee0a9752807d94c86411d9803900261d5c1d97f65b04bdc03661d4163b5ee062173459bd5ac19021d50e0106675b964a04062a62b66966b53b6311f143b5a91a46204ed07e43d3e61d506410e42ea018a18a599999d8ad9a54e43c02f93f19ad8c99b0eb034b76c59d8e02d58bc7bc2dd69c6897f82e15a91b02e5788cfc1d8da90ee61f592c10760b90a25343a10e20189989d9917ad9958a599d8a94dccc03b82f196695f163066a3aa202cd8b47b42d56946817f02d93a55a11a82dd780cf54f8da10e55ec5fc4e81e0021d90410b70c69948321f592c107f37e0bf5310730690188d89198598989998d99189d4d02dd58ce959998b599cdf4e98e9c2b4f3a94401908441fd96219045f5d6a58e811622b21b735044f 0x1019b1aa18bdaa59b5aad5ed78d4bccc49b1ab58d59d1ab833e408ba02f19d8d899bd788066966a66b62e6a866c6a96aa57a22126b6346734f723e4fb0f40b366e6752fc0e20b0019a99ac01950dc167166c6790af0c06a46a56696a76a96706aa67e0ee432651b04efc06646656a26a36676a566857507612c3e66a766e6a84f13e73e86a93ea3b7195c0efcdf4ef9836e432961b04207106f06c5262ec18bd56856e06959a9a941919c419d690cb189188806626636a06276a16656a35731e34e312a6a562d66c6a65e66723e66a73656692293b52f41bc6385250b64a606e06737953ddc96109061f259281018fd9819f58919f9989a8198d5c17814cc1c449c3d59a1a898a99a5a8d3b19cc390f8c1d50b4e6742256354a337687b963a056cc5c802ea18412090ea6640ec2ef1b70ed52057f0ee5f737f4701430ef08edc2e171be53868063f67c1f46662316780ef018ed8f13a86f14db721d9241018e58e98f4eed70eb5a95aafd9764905d4a506c1068) (cond (Nat.blt j 23) 0x1019dd9e19e59e9ae16a04fc7bcd6a06a12f152f3fb33e0d21f82c8b52f55d893ae1371f94a06a323067cc8eb96a047e4dbc06756766776786b65a613d12b407b4b67e67f5f95232ef52d1f356333c397dc92bc4bb2bd5745270cb95380462fc099e4380cd55a4cc4b912fc3019cd9d18e19d9ad16919a55c84ed9f19f57dd2dd9fcfdda94ea8d88eaccc4ff95ccbacbc5abd5e0e90c8d99c06726736746b06376b16756b35a367713a12820d1ea2ec52a3f467b6b567c5f60be5601f03393f53335f4182a5cca015662b84b70098737055c4ae08cd5bccb4aed5c0321cca012e72f76655e75fc5746634e366622f5fd230233478ba8d43b04066d66e66f6326ac6706ae57e6742346371351236386775f16634fd1f43203704b16793e16723220e23232e95b80e95e21fa0ea1a11f7872941b051d44b04bc7b4ab0066b66c66d6306aa66e6ac57c1331216746366753ef07d213e0647a4ec67f67b6722322fd6615b60e752e4af0e83a2397807905fc21ec12b1ed4746776701ee0e13640e2 (cond (Nat.blt j 24) 0x406ad6ae6af6726ec6b06ed6ee5be3c5d458c18dad99e1add8c53a55ed598ec1ba049d8bd02f457e2f5293ccd814f44e99d9ad09d1ae4da9a8dac975721724bc5e74f94b653a4fc2342371222361230ec961804025884413a8238153f57ccfb54ca9d6e4ac142b4f8ea8f96b05b9696e18a8123b0fa01aa19b1b993f43a994a016712362e06376c48c8de9ed94a8123401a91a95a999a5b8da9db91b956d59b899d49568c616c13a39a6ad66f6ae628532594c55a53815c94f4e9d4d84b91b56f85a43f98997852b474f357500dc967052a0457e52a5eb4f54f94a44a52e35a8267097859e93b93bd3e899006a26a46e06e16a56e36785bd16a6e56ac67732a42742987a652a049849a89b006a06a16be6bf6a36e06e15b11c5a04d8036e580155085b89aa588d2ed5b54e108908c3e5094036d91c142756f00b984104518032e514123257b5642353874ff4ee5e4523099c96dc994998067b67c6b96ba67e6bc5ac4bf5384e81632fc37c3fd6be6a55ff5291bd5763fe3ff4213b24244261f116b1ec5af13b621452915b3b23f52c100cb841043b2d0e0122e2312324af 0x101afdb81a91bf9b89c81b8d4b11816e97c9be17cdaa9ba598c7d1be92f0f887cc3b61d60163300fdc95051b94ad89919e1db652c14645e856c63e56852b01aedaf1be5a81be9af9bf17b068c5c50f5bf9a99b95bfd0f90fd1851901c4e4f75a97d6849e10d98f55acc8843231770600635216e22a223535ac57f53fd9d53b820d6d88f05ed39018806ba6bb6f867f6f96bd6fb6be5eb6b552b1672a16a407035791bf5a95b91bf938dac1bf15a93f8417a0ba3e428ff03e84ac5184a85e428806b96ba6f767e6f86bc6fa5ea5b81a116f06f31bf1a91b8dbf53fd5a53d569c9d8599b80a80025904c163a1742326ae6fa2ff5fa4fc320672873941b053a84bc61eb2ed62c07a56432a1b310f802a148201127527310a0449406796f36b76f517c67f6be6383b717685b962a045c12f0423d23f019ddbc5ad5bcc5e85a19f5af18d8ed41e0590fd296e58a81dc96219048f08e92e45cc06f05e05726e236153c01ab9abdbb5ac5bbd6fc5d8191ae15f18c025716e153b52f3604f46b5))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x406ec6b072a6ee5fc6333f442d22f6b66f562b3f62e06a55f74661e3331a5b643a05bc45ec7845e806e96ea7276ae7286ec72972a5fa0ecba38045d5bbdac91a9cadacdbc91ad1b11b91c51cc75f43b44bb6a13b86326a6a32b91b04f90462f429875b92b045dc8fe96e10e8123c01b91b95b99c89aa5c8db9dc95ba17d5bf5ab5bacaad995199c9dabdbb9bfdae92d919d1a1284246a06d62f46d6b53b11bb46f3b21bc23a6ef1bf1e023b6e96301bd6b17d3991c5ac14e9acd9cd9d406e36e46e56a87226e67237246e762c2fc6646ec6ae6ed6673ea46d67267c4246ff57c46b6386796771f701b89b8db997cd9919854c58b58ac06e16e26e36a67206e47217226e55f21a91771dba9ab1bad9956bcc9d7d15e17d55e998998daa9ba0aa1aac98999dadd998dd15c435b25256ed56d5684356f453062937662a56a62c3773755a65fb52d537719c19cbabf65a81 0x406fc6fd6fe73a6e173b6ff73d72062d1e41b206247e72573f6e77266284ee36200ed96405cd16c98bd7991f91fd2a9c887d721fb5ac17354f75b54a02710ac4a34a52706656633e14a45b24e346d46e4797d2b58f109d085d43b9875219053dc3b1d4a01d86f94b07b3f61e8101bd5bd9bddccdae9cd1be1cd9be5899cb9af9bf0af1afd1ddce1b81bfdcc1bad1e11e51ed1f928036214e74e83e163f3e54b207e6e609980f887b09acf8c7b49b1c807c07b9be9b887c52899841c15ada91a99b913ddb8404806f36f46f57326f76246746756265aa5641a06fa5751a91a267263e1a363c1a43fa47d56243557c5b566366401bc9bcdbd1addcc5bd5cc9ccdbd988c6e86a186bd6fc33862572b5a962617f6f92b96bc72d6e849bbc9cd40ec6438049632951b058dcf818e92a8500dcb65077190864110266d6a86396373b55a663063301bb5bb9bbdcadac9cb1bc1cb9bc57f9c994f9bd0ad11bdcc1ae1bddca068db8d1c11c57e51cd1d8b4786384213ba1e42634223bb1e52641fd6f80ecb638047a0795bc52998e11e5bfc456246d67b) (cond (Nat.blt j 28) 0x101ca1ca5bb5d9dcadda1da5cb18e47c06f81b9bcdcc9ab0db98edcbcbbdbc9bf8a5d7d97856e1aa5aa96d0dbd5dcdc19c59cc3b6586011f972253007d42400ba733046cb7d43b041f16b15cd2992d88e98803b2dd60100b875006e321d6811fc01c85c89c8db99d81c91d89c958c87a46dc19dca9bb1cada94d9d9a58d16e17bdba9ca0ba1bada89a8dbdced16c47cda9d595cb56b57c91d5cd15c0ed99a99b1a98afd6a8eddbe0ed57998ed5b55ddac1ac81f1bc1584ced4a14e82d85fa9f194a8101bfdc81cf5b91cf9c89cfdd81c8d8c079c6d4194e4a17626ea7293657384a24a37262e66e973a4a56f54a84aa0c24f36b862b3fb6bd3fc606b13c53c99a4b66746163f0764bc646c02a166c7dc9d941f82784b967147b56e4a05fa66823456d4b06f001bf9bfdcf1b8dcf5c85cfd8bc7986d0191281d85ba5ca18a8d912852886adc947e12909d529d2a49d1a1ae1af4600c06fd6fe72162e67e67f67c63066857f6664a756c5a966e5bf66d (cond (Nat.blt j 29) 0x4073e73f76072377d76177e77f76266f41895ddd9c97bdca56bdda1b898f56f5db0e91389184cc8ccc8f5190032e1c8187cb86a043fa1ce010fe8748043fa1c6012370fe8728061f2e928137818bb9092e908424132687ca42a050c52c558dae19f8ddc36ee6fb32b439caed94a05d856b9ce96b4aa50890a92ed0bd0e407337347356f877273677373766415ad06bd9997a999d8f54f5cf1bf9be59acc91bacf98cd92e92c4fa1ab96b1ca16b4bcdb8db8406f777173511bf568dcf12acd899a87e7b2e5024137587b932a04072f73073176d6f476e73276f7707336604b17726fa7396b34b24b34324b54b81f71e50752074ba3756627685e676a5f23fc6f87362f66f97252262a5190cdba17f58edbb518918d190a9948cfed0ad3d489d0b08fdd888a0aa0ffcff48a81908ddce9cd1bf13a5aa10d19e52fc0250404111585a821d6e52c166e1335e572b6fb6badc6541905aedaf5bec072b0660a24ac6265792604bc01ca9cadbbdda58edab17b5bd5cf5aa56d96e8072972a6ee76876a72d63a1f11bf06f09bd0dbd8f17b1cc1bccc6ab6a873c5b95b5 0x4076a76b76c76d7737744e36a462f3a776f3a63a901da5da9daddb1ea5ea9db59e9b36b67332026b06f67c620319f5dc9bb41c18d066ea6eb6ef72f57700c763404ce589d899891c81185bcdbc97e4dc57a988c03218d0127d7746e36e40c8321804273b3fe3ff4ed36942001e8de91da1e95da59d9767b67821ea16d9dbd8c0eadbf979d8819ada8da815e8fbdbb4da138cfc0dbc07647657667a27a37677a47a5768675599b95b8bec9981a876784e67a776e6e806b62f4e74e86fd4ea47b5fd72a4ed67b32347077d43126772233a4f326862233847736033b4f24717716ff6e04b40fec71804ce11dd0ad5c5bcc32990e0100c87120427694b267f52b52f33933333e43a43401d81d85d89dfdd8de81d919c526e70667790d6e9da56c5da98af29fb5ac13a54e33e04713336be3346f85fa7252af73462c6bc6ad2782796ed26b72c4e642d435)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x101ea9eadfa1fa5eb5fa9fadeb9aec1f1f6b326e72c52c7ed5fb7b47ee6703675f952d2343ba13a52413b2656ee26626900d963504f9c00c840c11f80a965180403658cc1d932109040194c441141d0273e1bb6e66e25e82fe5f72647aa5f87b172001e91f85f89e9dad01d5f997d1ae821d4c6012e52e472142309799ae8989af9ec007a17e07e27a50737775fa157ecf0631807a07be7657bf7a37e17a46b10725b46667e376b7e42671b65ad56e0b93218048f4ba091c21d486017745f70fcba8805dc97dcb5fbed6f43b05d698ca8174af4ff2e9f50ec101de9dedee1df1ee9df5aa81ace6b75bd5ac5ea2396b97a743f6b523eb87d43b05ee8eb8eacebc07777787b57b677a7b77b877b6a806973163d4f97ba5e87bb7326b94fa1ae2f11276b55bb77d0cba728043f2e9e0177d1262357a200a8722072ffb66816b76ef00987250579a086502c15e40ca8218072e7b52c1ba8d42b07fb50864101db1db5ea9eaddbdeb5dc1e7af5bd7766f007267f6233b23c437c6a037a4e50dbb5bb9bc98f41cd8dd1957bd7c18ec88d8b4df57c83214860162a6296277256ad5f37786e76b963b6637601a46645e95a05393723af376 0x407ee060a8182b060b4284c63e060bc18301b91a556611fc4eb08e198d2b4a9ffb5042411b29bb52c101fb01f898dfcc991fd5fec8c5ca994681ba6d54b05ca990681269268ca6ed5b0429007e67e715fb9fa4646901f94182106089f9818247e70784f30a506099fb41827005321504500d965305aaffb5952411797e553a46523aed6f54b0407be7bf7fc7fd7e17ff6ef5ef56006085fa0182256137b0608c6b89e94c46cc31c07bd7be7bf7fb7fc7e07fe7e16ee1f573e53f06081f9d581bd1588c81590bfd4c1cf06c90f93b41fc51ad975d64b065d750ec100ed645058d807b97ba7f77f87bc7fa6ea06e5ea26b53b7fc7e37fdfed6419054ed4f1b908c94f97d14c80365d0411e41e3ed7f64b07fb58424100d961305d4b586c152a961a0432e94a012600ca5328072bb5d68101eb9ebdfb1fb5ec5fb9fbdec9afc28018d4c1fc57fdee1fc94c5adc99cef89c8526c52867436b63b2282695e226a07e13e9876409054dc4f9bc437a31e46264479589db1ae2ef72c42e06ffed64090407ac7ea7ec7af6bc07d6e95ef5fc5fe6e326b5ff7b97276e77b87657b16ed325) (cond (Nat.blt j 33) 0x40060a01829061981867060ac1869060b1ce43e9ff8e07b5aa061ad9e41832061b1a842b1ff56ada88d6ee0b63ee72049d908f97d9466473a0ba1716a42606a6102bd2a54e36e9d924185a732a041b14bcae07d800609418270618c1864060a01865061983dc2e8182b3670b1060b5fecb0b94eb2e1061a19d8182f061a418323eb6fd5aa6a17615ac2ea5786eb1fa59681cc5173700a753304895ac6ea750ac1ba5d43b041c88ec2a14ac02a5480152a631a0658f506c15421d48201529410a0407fc7fd7fe060e8183b7ff060f0183d72d0ee0b177e7f200a876304183e66c060959d0f85bcc1fdfc056757371db818dcb818a99dd8902b5be86b5addcd9ae6ea7b52c10feba8804ecb1fae5a813b06a301fddfe418357bc060d9fe818387fb7280e90ac47f6703bd6ef07b7ec06a060e9f899a01821060ec6a442206717330dbd99d856330a50e74aa0a927162b0608d9cd8a5ff0ed098cedd74b850d0b9965d41b051dcf07d0a101fd41833060d1fe018367f97260aa6e972d776068060e1ffc18390a31a70087324047f5cad9cc21c8420157b7296ec1fd4fc5d147477207e33572a941a04036504c118eb818362ad5641e675a964a04aad2c54c9842c1754a61b076e984241 (cond (Nat.blt j 34) 0x40060dc1838061d41876060e81878060ec4a43b07c5eb01860061e9aa0187b5b12b107e08806194ee8952f001836060dc1875060e84a0adc183f6a7c86ed4b054b8ee1eb018635e1001834060d41836061c81873060dc18757651260e96f977507473e7746a7060f418776a5060f8187876e6636fe73f77c5b96e16fd6a65bb2be7616aa0755ae2ef721528641a040214c8016a6ca8ed6b04183e060ddec0ab4ab8ac832e1ca01cb8ed6b04af40060b8182f060c0186c061b41831061bc183273f1200e30609050a1722061c41838061c9a9c18237656a87692375077e826576e06e7760b20bc1e06dab61f2e96812bc6c36f25b26f75b406e0ef4ae7ac0b872a531a040061a4186a061b0182f73c0e006b7ac061b8186f1f87621e45a52a50680ed4ac7aa0b606069b00182a060b018687ef061a4182d061ac182e73b0fc0bf66607d0608100c186d7f567b060d0186e2a46a30ae7ff2616a406a09bbd2c86f172337296a9612f42f02e018366a6067060bc3b09d92ad3ac18153ea0b10b5063001829060a81867061a0182c061a9ce83ec2f9ffc207c060c8186c67a060cc186d7e32607637692ee7716a563267b0bb7286f01bb7644113e21b46ac 0x1001867061a0186906298186a062a04e43f0c9c984ee0fa418706b8061c47a5b8c7a9dcc18730f973868186c5bb6e81f47a53ea6f4b95ed4b05af07c5cd9cd400619418660619c18a30629018680629818697761370fa73952b72a0b86029579c186e062a0186f7a57ad7a36a95e85e96786b76b85eb57c3a95ee52e5f01418724e67e40f1061b43cc4061c4186a2b10a609f8553e86bb0018640619418a20628c186706295dd43e5ae13c8183a5e60629c186e5645e75e84e55ea5ed5ef5753b85bf7707e3061b13ccca15068100186306198f91ef95cd3c800618418620618c187f0628018640628818657720f60619df89f8d452806290186b06295f806cda957943e9cca011f976b7785775ba2ba5757ab4790cafa9ffb5a812ff0a66bb00183f06180187c061f41861061fc186276f1300f37235250b76538041f47d8ae5ec818a06ae0619c18a15b77692b70b007a2bacb7ed6b04032e1c0172208bd9da13f0aa8a9caa41860061a41867061b4c2be2bd5e7061c418772a32a42bb00183b060f01879060f4183e12c0ef5217af6ab061901d904201081865060f836b506f2f90640619ca5e52a27b0001839061dc183b060f04a8ee9eb5aa4186625790186e2b9))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x40061f4187e062ec18bc0628018bd062f818a17ae16f132062a9e9dae57fc18e06ee0629c182172b7f9ca8ed4b05da8bd97fc4b9881cd480e362272e66506c625965ed4b07661086414344336f06ec7e272175a842a05ed43f29d601b87e96b072bfae281001875061d81877060e818b4061e018b5062d818797a616712a7f67f70e80683ed061f818606e6061fdfe5fedae5d994edce94f117b56b17bd6e74bc4ef14187b73d1e71277a76f13352f30628c4a52f54a3550c82411bd5314e400d5423057e979c019504c15330a852352707d2ee4ee2ef7e70637e92bb001871061c81873062bc1836062c01874062c418b2061d5e8858c498187e4b83e97af6b55f3061e818b4060f0187b7f54eb5f45f573f72a5f75a80e45fa4b95fc5727382cbbdfb568865f8061d94d0187d52441bc818796fe1e35352418a3962d51b054fcbcaa3b5528152db9ed54a047e43aa18a0173d73c00186c061b41831062ac186f062b5df44f8484adcf912cc1862060ddaf418767784e66b05bf0bf5e04b42b87a50ddf9485db5b82a2e54e8100186a061ac186d062ac3fc32e58a016ea061c9fb5bd8187c52a1f6962d41b041f9cf549431f3737738524 (cond (Nat.blt j 37) 0x40062b018ad062bc18ed7bd1611018a2062d418b6063b9bc16b1da58c032a14a015e252c5e33306367f95bc7783ff6267b70fe060a81865062cdbf9fadfb1fcd3ddbfc1e4d993e00062ac18e8063a418eb062b9eec2063b418ee4676bb2776bd2783ee060994e15cc0062a418aa062ac18e7063a018ac063a818ad7ba17b13e0e962b063b018b3063b58b437b562462362c62f5e22f4630007643104cc98c58cc9f18b49d5cd49847e818ae062d418245b93fc7e65312b10018a7062a018e50639818aa063a018ab7b817913c060a41e83e839c18b0063a818b1063adf95bac18284c9d0182b060b5f84db1ad9dc5c8dac1cd0cc5884c843b9de1bd867be7bf65a943a059d0ba0ba44062b05a018255b500cba5204cd0cd979c198294c42012f42f56b7060f81981c400638418e20629ded149018e606089ee8f944bcf981c04c5ddc00628818a30638418a50638818e37b31741377ac6b176c66b7e06f3062b018267307701344657a173476a76973b7bf6ed183f2a1e0173e7ef060edca1fa5bb5dc5da8bc5bcc3218c60122b4396a16f7b65ed4b072bfada81 0x10018ba062ec18f8063e418bd063ec18be7eb1ac16f4818fd72b0639018fe63e1c40818e0734434733062c1bf97c418ff7e663542b063a18b50b1fd8cb8afc0062e418ba063dc18f8062f018fa7ea1ab16e060ec4b060d1063f018e3063f418bf733476063f90cc8adcc98b018af32d6fd060e1fc57a0da5536836a5fb08af818737fb2b137557a3740018b8062e418f6063dc18bb063e418bc7e91aa16d6eb7f46fc725063edca418e2063f018e63fa63c22a5ef7e32b276732633336a3277e53736320018b7062e018ba063e018bb7e81018e163b0818ad6fb5ee5b7060cdd98ddcac5ccccc83f99845e40062d818b7063d018f5062e418ba7e71a872f7f4062ac18f906381cc18e98e02a5f8b6ea5da415e563b5ee0018f2063cc18b7063d5f946985a418e13018f7062f818f8063e58e189d4d579827f2062a429df818bcbad090fd8aa43940062cc18b4063c418f2062d818f3063d018b77e4062a4b063d818bd063ddbdc18f8063d58dd7a98997aca2b72f020182f3732ad42472f32e7bf618b449818323f513f7203f7985ed4b04bc196bb69feb6614864100a852204bbf2ffa6281e96fd4b072ba596810fd33c0fe)) (cond (Nat.blt j 39) 0x4006d1c1b818790018ea063ac18ec064a418ed064a8192b7fb1bc17f2818f042c063c9c981828063cc18f426c4ec7f46f4063ddcdcd936590ca4166d3b6062c09b188070628818726217af7e8061ad2a018a17b06f75f54ba0a84ec6707775bb4ac76a77b6f921bd04c14d01ac18fe7340618298ed0ac15e12730b44a1064902e01a18e01aeea3b52c1061d403fae901a65ed4b043fa98e010018e30639019220639819230649018e77f41b51780dcd018ed7ed47a062a8187c06195bc46cc5c85d7b50842416f2115d018e8063a818ef060f85c85cc5d400638819200639019210648818e51b306299cc818eb64811e9c5cc18e742316d063b85bc18ac7af16c7f3dcb9429045d02dc4cdff9cb4192242416d987d42b04183b7665418272ff0018be062fc18fc0628c18fd0638418ff06389fbc6c05cd6141921062a5cbc18e806489e91be85c1eb06b9fc018600b57fc064810e08c11edce9bc9c89fa5bc0e94df88a0182033c063b018787fa6f10c59ca85fb08a93d03808a53d43d0ca5042810018bc062f418a1063ec18bf063f418e07ed1ae1715030629dcb418e67a216e7aa738060f82cce8dfe9c81bbc18fe37c33a063a9fe05949fd3c9fa4cb03c84d0cb53bd3ce4cb506c1 (cond (Nat.blt j 40) 0x40063f018fd064e4193a063f8193b063fc182c1ed1b06d0fc193e0649418257254b2060c99fd1a98c8192143d1a70648d8cc19284ba13b4736270ba4fe00d95470418e0062cc18b243d062d50fda85096a2e50a814bb1a713a0d69c6a96a0861502810018f7063e01936064dc1938063ec18285ddc01873064813e41821063b4f9195803b2a1410e62b04795ef0e2064c80063d418f6064d018f8064d419360609879c6a95060cc18ff4f77ff6ff4ac3f76793e262c62d7313018bc0c9e418ae061dc6b9c8dd9933569dc9547206becb8ed4b0418777ba7f37bc062b1d841e9ec1ec418307b20fd4ad07d07e07f0018f3063d018f5064c818f6064cc1934063dc18241e51a84dcbca060c418fc063f53d5ff5bf52a8db4b5a56773e0062e98a91062b1fc818757ba061d9c85eedc8c1920482061bc4e838c192f0bf5ec47667a4f64750018f2063cc18f4064c418f5064c819330608c79069d2060c1cb89063ec18fc4f47fc6fc4a936c5a46763bf062e7590842416283c18aa6297f0061cd2c1ee018746ff66172141bf01c51fc9cc9d11b658f54ac1061dd384a061e51b49061b6a1ad0ac10c86218049e529c9061fcb119d53c401950981061dc1ffb5484241 0x40064b8192f064c0196c065b41931065b8196f060fc88078c1b8a064dc1971064e019720649018387384306b200da96005e9819225b66647a74f53a76a800da6470418f2da421090418e452a0619818ad00ba94105cfd6d078dce14b5ce9aa01a5cd56d44c5e9432a54a011310ca9658061f2a5a81062bd381fb818b11302b2062c9f95ead8800321d401062f80064981963065901928065941966060d87dc6e81941929065a0192f065a4182f72f6a963c0618d15274bc63d4743f24e4064ad19c6c4193277246928b06285cc8196706588bfd1d819f661d4e412f2063a818dcbf594842415360724c18be0a8d985209058b51a76614ca4153a842a0418e10cba538041c696e50a810710ca5208041c40063f4193a064ec18ff064f0193d060b46c5c46008193f0649818267264b3064f9a811ad8cd0f98d12ed9b16a81833064919b418e2062d518418b743f))))))

theorem ok : empty (outer blk 41 500 42 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 41 500 42 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hmem
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v567 : CC8.value h 567 = h 2 3 7 := CC8.value_turn h 2 3 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2526 : CC8.value h 2526 = h 9 13 14 := CC8.value_turn h 9 13 14
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert p10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2526]
      cases h 9 13 14 <;> cases h 2 3 7 <;> decide
    · revert p10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v567]
      cases h 9 13 14 <;> cases h 2 3 7 <;> decide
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
