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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,true)],[(2526,false),(567,false)],[(2526,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400f40f51240f81250cb9638043a765084241ed4210907f508424112400d9643061da50ac10cb94280403b59141121700258c941d9621090429d886010c76218049493eb9fd4b0580039839c3a43d83a83de1da552c10cb9548042e832e5960107600cba82040321cc81a7cb96a043fb29e01987b96b042c4036594c10e60bacaed98a04032e61010c764280402a1cc81987d54b0418b1fae5a810fca73807b5508641fd542190403b59541eb9fd5b06e1fb5ac1cafeb8a0400af0b00b10b20be0bf0b30e000421030432ea0e01d952109040261d9410b00be0bf0b4873952b060ee54a810710ea873804021d8d410a832180401d8c881643210904c85902c10a964380661d90241964210904c9d90681d9641090661904241a8ed96a042a190a01001ec2af661d4a41cbed98a0432e1ce01875b92b0400750a6c8ed96a061fb65a810fe87380403fb2101001c01c4000013c107207f0730a087cb96a043b72ea010a1073dc87329041cc0372e141dcb921904032e1c81873b92b04006706806906a07607706b07807006c07b07206d07106e073001d01a01a41d81a81dc1d950a0106a005421304c0a965480765948641caed96a043299520101f06006d06106206e06f0630700cba658043b2e9a010edba68061f2e9a810600edb968041b802ea58c1d987329061ce58ac17402a59481776e5086410617c32ea1e01baed98a06ea365ac1a86b94b05ce190a8100642130765908641ba8621907f65886410cb96480402595141ecbfd9b0431d952010fec878071fae9a81c8eba6a043fb1ce0173c862a040000000f04000007c1000003f04000017c134e00000af04e0cba988050873942b04025084c10eca87806a1ee5ac1873a92b043b6ea201dba9219040000002f0400001fc1000009f04000033c100765240400001bc100000bf0401d8c8010094325040194c9c10ec6538043a994e01eafd96a07f6508641eafdc6a07197652c1 0x401e01b41641b51e11e21b61e30765218041c43d46d85947907944985e50dd94a81007652205216bd54210907d5084241cb9d54b0402ea50c120329d0e01ba7d54b042bc2c1cea58a810b70bf00d962304036591c117800d64240401a61a71b41a81b5386a403b6590116bfed650907b5bd52c1421650b042c82a590a01006804c06846bf659502411740e11a21311b1009654107fb5952410075327076ea55241dcb95490729fb5ac173a952a04329d4e0107bdba75490485d502810ca7218069ee54a81005c05c45c85cc5fc6805d06841f859848c3a85e45d468c69058c03659141d964329043f21ce010ad00c8734043a001d90c010bf1680a134e0c8743804320c860183a642a04032e59010c873080401d8c0810c1d01f01d41d81e01e60ea50a8107d0630ae6c1f80163164171165166172167174639210a040365954116a0b71661750b516c0bd16dfd963290658f50ac1d9632190414c84201d9653290401d94c810c765380432d94e010c875380658f54ac1875a92b041d4842010f483a652a0480fed988041f003fb6d01bafed9a048103b49d98654905ac8fba6a04013013113e401e84ccf38012d13b13c13d131fed421907fb548641075134136183faea201125dba654904394ba6b954a06e9b552c1074076004984d04a04a44d44d84a84dc02a1d84113712e12a0ec13913a00cba84044bfaebf66c1ba9ed4b06ea7b56c113887a954a07655086410bb00db95704036d944106bba7ed6b0432e9ce0173a942a0448439849849029002e1d941865b94b0432194e01b65ed4b0723fada81) (cond (Nat.blt j 3) 0x1009b09b898a9ee55281a7b964a072e7b56c10e01f71a70b3008e88f49a49a88f89ae59508641fd9654907659506411b10f717b2c4b04cc9809ac6cc2f44d06ac9889b87844fc3a028c58058403550801144f29d6e52c113a327541a0418c3b4f06712c1fa2300ec87380402322602352612622362631ac0a212723b2652661ae23d0a373a642a05ce994a812672c4a03dc7d839c3905c08b4032e99810f7123008b88f08c07808c48f48f88c88fc7b41e01dc5c88dc3fb2ea012321e12611ea681d08e01cc7d47a41d4214842010f82231210b21ff0780b6876b94b0401d9090123f06b0762108041ac025884c1875b94b046f818729bb52c10650620c3bc1add6a58e810e90e8008908948c889889c8cc8d08a08d40321d9411b61e9c87ed6b0661d88641226234235dba6219043fb20e012341e783ca62a040321d8c100ca760040329d9c10eca62806e7298a8100ca8670402ea48c100cba8604032a1c811ff17f1fe1a10cba8580616a58a8112a083210804c9d946810b4dba65190616a58e810ca6538040214c9012240096535054c9906c11a687b965a04e65432190421d50e0185a642a046e9d6a592810cba758041c76e9d8641532761b0401f3a76b92b0401d908011f400754260402e9d94106bdba6419041a44fd4dd90a810a0006ec6f06f46f87a87ac6fc7b03fc7907807bc3f2ea2011e5cbfed9a04800965250659750ac1fed6529043b500ab0601a84b2e7b52c140b0e40e80bc0076212042e818e9ee50a81 0x402692ba2e7a7ecb6a05826a5488d700ad4ad8b8c99cae0b94ae402e1cd0100b873204021d8dc10b200b9652043b2e8e01703b2e5a0122526300b8630043b2dce01a3b762a041d28ee58a812b400dcb95043b2d8e01cb7d96b0429d9520127cdc96219047fc7b83ae1ce01b7c964a049de8ed90a81cb6d54b047bedf255281ec9fd5b069fb25a810fea73807abf66281d986219068ee18a81b8ec96a04027927a2a72a92aa271fecb959044e3f661da410602202332211794c02a427827927a2a71ea0ecba88049e8aa49b48f7f65946412690a41c28c02a12752762a32772a42662782a723b00d6421043b03ac51780a15c2883a43f04009c49fc9cc9d09d4a881946d402a1d8c12792752a41e40b7238121102d82e03ebfb5946410ba07f2a107e06783a962a0450e8009b49ec9bc9c09f09f49c49f8329d96010600fd1e627527127f2a00b21e80b32772340b47c9f8a8c2f41904c838c3e0523f87b964a0501221712310e406c0e51bfb58864106906c6c1ec1e81e41b4aca6ed5b047009a09d89a89ac9dc9e09b09e4029d95011276c3e1a27026c27a27b0ad2790b80ae27222f7c2bce223169285b43817962d51b04387b954a044f83f08ac02721f6267268287e3fb544241dcb9519041d94420100965130402e59501)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x4032b32c2bd32e33c87b942a04af8cfbfb2e524106c32f06d0f787c942a07b27f52c10a90aacb9fd4b041b003253263333272b732833433532913406321080428c842011e71e327d0623283362661e81e90a765380520742302f82b52682631e31e42f51b50f01eb2ac3418c6e15ecfdb8a04aa48a4ca87b49809d4cb3b3eea2812bf1b900fedc4047d003fb2d411b526700eca84043e04c07ecc14ae47fc2e76e5486410ca9528049a2ea7f56c100be4ca87c4cb76e195241738652a049c49cccb8884bcc02f62f72f83270ca8738048f4032a61010eca73807b2bf66c123707c00bc4bc8bfca8cbd0c80c84bd49ad01b72a532418ac0ab86f4ab4ba02e8690ba469c1f4be82a1d4e011e1d650ac127734aefb3f662811300bc0e8dc87549049dca8c02ec2fa27e2ef2fb2f00a7652804a1ab689fcbf84f0bf438c1d8bd09908cc2a1d0e010726c1828ed94a812be28b18a9772d952410606d52cc0b60e6a8ecb6a0520a86538041a7721952413002e42e52762e72f42e81e65661d0864100db962049d98a3b742a0582b67003f6e54100fdcb504b075dcb8769041e8ac403b2e1016c2ae1f25528119feafcb8a07abf72281c87d54b0489b2e7f56c1 0x403a13753763a337737833b144f0cbc79c7d07d4600dc8e80dd0dd4e84e88dd83f8ddce94decce913ccb8cbc798794cc478c2a41d950e01543210904bac4fd965090765bd52c11ef1f000db4db8decbfcdc0df0df4dc4df83e42fcad8c84e84dd803b6610107f1e10ed8738044e40361d0c10b23202f4b87d54b043fc3b6e0e011fa83b942a049d8035d50410a87548045f08941845d44c84984bc490c8448499c03643653722f636737436837533b1e91e812d2b70b50ecba58043bc2d488caf42c8bdcddc7b0b98db02e8afcaac02a1cd013cd1b23790780b765280489c1c8accad82d02e41e81e5ced94a810b448b883b2e0e012f50ea32180403a9cd010bffec95490432c7a81c3661d524112906e00ce8ceccf0cf4da8cf8dacad0ac0cfcdb8ad8c88dc42a594a0187c952a044981ac8a661f50ac12682610cb00cd8cdcd90ba0ce4d98d9cbd4680aa4abc9f8ab0ba8da8bcc99c2b4bca597f52c1dc96549043f4caccb0adc798be098c99c5f619650ac126a1a026b0a872180402e9d8411c1fe96e1ce810a4dcb764904ac4294c86011f3069238ec8f96b043efaa3e5ac10af0ae146) (cond (Nat.blt j 7) 0x4037c3ed3ee2210fe37e0ecb87804dfc03e83e93ea37a3eb3f73f83ec3f90ed96480616e592810a41723eb37a3f90ecb85804fb8eb4dec4a099cd902d8edc190d882e0bf060fc7ded98760904d0f7853962b043b214e01c85d64b0403e1987d64b043c86b721f592c100ef4ef8efcf80fb0fb4f84fb8cdcd3e23f03f133938e949fa96e58e81108f8cee1d6592c13ad6cce03b0ec02b9e75c594fd976090403b93ba3e93ea26b3ac16324ba03b6616012eb7ccd81802ae14e50ac10a853180429d486010e70e61fa537621a07f65d92413a855600ec8ecced0ed4f84f88ed8f8de32c009876304ed8f90f94bbccb6a5ee5ac13780a83a8fecb909049c0db41dc4e59508424133733800b87630479068ffb2dda410875428061dae42c1321760b05085d82c10074325042a5d0a0110214c86011b71b23ae0bc13b23730ad085d9028107b07300e8ce94e98ec8ecce9ced0ea0dac92251be375d64210907d90842411bd376d97f64b043b65d601753962b042bc73a7b75d64b04ea0036e9d4100eac8b4dbbf65902412a91bf521640b0432dd4e01087521805d6e50a8100dd4dd8ddcde0e94de4e9832ef37a3a92f110db4a8cdacca0aac8e08dc89c58cab0a98a90aa0ab4ad8280df8ba48a88b48c81daea7f52c1 (cond (Nat.blt j 8) 0x404374384654393e943a46743b46842d42e22b1a83ad43c3eb46b3f354ffc74213f42b91352303f6986421904fb45803b2192013ee06d3eb2c6ef72e19641010cd0d10d4f950d918d0dd190dc563303a94383e74671aa0a75308050ecfe8fee61cc86413fb007532204f94585f07912e0ec8748066194ca41536210a045ac3b2196011a7dc86219046c772e192413fb3fd07026c3e615086410ec854806e32596810a752080772148241a3b852a0404244254264334274344284373eb10fb50a4ce8cc8019084412b40a9641804042042142242342f43042443137a37342543343437c3e806f0be0ecba78046ad0a02ae9ee596813bc0e6a8b965a041c029d50a010600a854280542ad3ee37e32a4311420ee37d37937b00fe8feceb0ff50a8ff90adf0ed943804cdceb50b4ae8cbcaecca05c0fc4cc0ffccb0694cc43a9088dc8d877258ca413292650e70ee00fdcfe0fe8fec68d0803d987649042f08ec49c03f53f63f73a73f84244253f94262e31281a116736f006421504c9c3b6596013f83a74271e13fc36f3bb28db0cec2c82a594e0112317622823717536ddc8764904e9c9065db87649043882a43b2dd60183b962a05d6e58e81753b92b04ab8e8cb847969dbb52c1323 0x4047e4ac4304a14ad4ae4a24af33e581f10c92c52c8fe0fe8036e58011792ad36023e3ab2b21f43630b76538040194c8810053213050e4baf6d8c8641226dc96519051c08912846a46bc71ab2660ec963804d1effec95190772d946411ba37743123f2621361e91673f700964130772e5064126d3fd4291a7011c91cd2811d10911d52852891d928f661d8a4107c137d987419042c8cc11d509128d291294fc88f474382a033323a3ef00da960048c0df50ad188fcb698c864122d3700cba63804d988f4dcc8c429d04201011b4ff51b91e91bc8851c0ffd1f8fd50cd084fa82b3590c8641011a91ad1b11e51b51e91b91f50c50cd1bc243e4a40682fb069011a11a51d91e11b11e469c1991f10c583bf46e17b32c434211810f8e98fed0ecca0cb5a43932e1a686cb94a0403b21d010ec753805d72e52812a63301693a136642065cb94a051ec03b21901011891bcfcd1911c51951c86c909418c6cc680fd51d50a913b846713f32546842d3f8a73b92b04fe402e549410773f53f40ec87580509875329045ecb2fd32213c27d2351d0c10b941e34c03b21881a7ec86a046f83a9d0a011fe33c3f6a65b94b051c803aa19811bc)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x404bb4bd46d4be4ea4bf4ec0f52af2674e046f4ee0734e40bf4a31f2479135146e4bccb383d83b6e1601db876190518d1bf721d8641012dd2e12e51a52e939939d2ed2b47d48a098d2f11ad3a88b53802ed1fc6339212a4adc8b88ca1f2596811722090f10f246c1f9dc8721904d012d12d51992dd38d3912e3661d86410632240b523f4674e62784bc0b71c7a82a1d0601432761b0401d084411ae1c81f32e70ec16c0eb543762b042a150e01012b92bd2c12f12f52c47ac98c3bd2c9380029d09014740a72108050ab661c8641061a3b872a0469c04a84a94aa4ab4b74b84ac4b947b0a60602d2b52ed2f1088f991c10912811985982a88d02ad2c4cec233e0b31bf6490ad16e1b92ed36c36b42a0ed42b1470129d0e52a92d92dd2ad2e06e91e8295f290ed2e92ec9d5084f94ce908d1fccf45948cd2c02ac6f8736b0a8532804da43ae16e58e810a53208043810e82d3721d0641425327410a0509404a14a24a34334a44b04b14a54b21b43bf0af4a643546826f47907f4691f20a322d0b043f0a44aa0065423042942dc6c4b9661d906410af2b543517d4291f50f327546b3b22772784360b40b1171 0x404f74f94fa4fb5281f53263bb4354fc26d4bf2682aa1ef4a046b4a152032e2ed22833c013d93dd3e13e54954993e949d3b03d02b81e5b4fb52952a4702a04be47213f3784b43b74e82f64eb36f3fc0f944a47f4a016a32d2ac16b876b91b0423243b92a84694fe0f91b1067068130144cc04f44f54f64f75235244f852527e4ea4eb3301644f95275280ed984804ae12eccac18c38d1c8da88a91c02a8f4fc390c8fc0c813f91f4c976ea5da411773290cb853804e32a12c9843219045c72bb65e810feca8807fb2e46410cb84380610ae46c1008542604afc5b85ccca0214c820130812e0cba528054aa586812404e64e74e84e94f54f64ea4f72ba2371a42722700691364eb4f912b4ef0ea12f4ae3684654b84bb23c1e42fef6432190580bd0ea12b1f6105984d82a5d0e0153f65d8641013c53cc3b65ce014f44f5163732961b07f6584241432610b05b97532190404bd4be46e4bf4eb4ec4e00ba0747d3851c13bcfe92912d08b42f9543b2a1247bcaa821fa2724664720fd0731ba511488) (cond (Nat.blt j 12) 0x40564565572566567573568575068569578172684d13b53bae1f65ac168988656c56eba7d96b051a1ccaa46c100ba91307f6ea464107323f4f232d014f94fd5b13c15855b55b95895bc9a52dc8f41895c55c8032e9c8147eca7d96b05385d4ea4b2fb65a81233fecb929041b8b8c3b728e012744e2421a76b94b04de138a9f2e1a814604f34f4542b91b0594ae46c13a60e87438049c8bc03ed0da55084241a7cb64a072fb65681329642b91b061f2d5281862b91b052d0bf104bb4b0a3c862a048ac052c52d53a4be52f53b53d1ea4f014616613a987d96b052fd4f94fc78070fb1e14a51fc2794a727f28a907ec2c0b9653219042b21db652c10a6452014a14a52e94ad4dd4b14e50c0ad09e83b658e011614bb53a53bcb8d96b054be590c86410f526947e46d47f2f34aa4a1c87d96b042a190e01632941b042c0be029d90e014a3a7ed96a06192e46c12a2fdcb9190499404fd4fe4ff4af52052d52152e16d5224b15314e50fb0b50a006223f6590641fd96429051d50e44a8eb51dd4d8ef10b8bcd3c0a94547d3311696dcca506c10a8fd9410904bbcc99042814a20754a113d1b6 0x1015896cd7815902cc2c94dbe59086410a087cb64a0772fe5ac1016b16e94f96bd6f16c16f46e52c94e94c43b721e0137f2fd53f5bf7ce881d9082015f72e0c6410aa3ea56132c1700e8742805584bbc3a1cc60100e873404b0a9fdcb949043a0c860123e5bf73b641a072db652c10ecb6580594ee4ac12bb4a953c06b072fdcb95904d8fe5508241dcbf95b04057c57d5aa52e57f5ab5ac5a05ad4f63282ee0a0254c158d6943b658a010751b51a95290712bc4f44e3009763005122f2ad2bc2303680775302e15322fd1ee07b2f33342792f4106b0d890f9ce48428117e653942b054bd5906b4dc8aa4057757852957a5a74f852b2c1bcdb529b72e502414a9621940b052b405745755265775a50785285a806a164081a41b4a9c6b0d894a81c405735745255765a25775a40775275a653a5a706d1ad52106916306f4fc4ed4fd4ef47b441c9016400875350403a1d5010e8532804527b4e94f506e0d3c8d983f948ccf89c3f6e50641015b95bd5f95c83c01c13902884e52bc29d90a01015b15b55b95bd5ed5f15c15f4bf55d41c03b6e1e0157057e53257f3785760651a54f947313b2819d3943a1cc2014704e6069dba9419051c14d4cfd3ae16990e813ac52e3364f52680c8643804906973a910a07f6e44241)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x405f25f36205a45f56216225f66231742200e83fd1fa3e63635b61f45685a65b962623b53750cd43b4036e50c11b2f98732904dd8bfb72fe62c11ee3ef98621090479003b65101362b7ed96a04d9403b2dd811fd6088069c02e1d081328283ac2bcdb46c43a9d4e010b13ad3b5a7b865a0403655141429cb8d95b052ca9ee152819865219046f28f194a8157fc65ed4b046a97bc05e15e25ef5f137b33b0755373a91ac1e675c864a0405bf5e05ed5715e25ef5f00e306c33027d5a35731f91ed0b527427506408ac0ac8cb4cccce0abc5901a17e82dc1cd6c5580efcaf4cd005be5bf5705e15ed5ee5e25ef4e607c0641f856c0b43305720b9277075649cdb27436a5e75375263223ac0bb0edc8380470670be36032467f72e4241276421b90b07e508424183cb42a0772fe52c1016dd6e17955a56e979979d6ed7a0ad000c8408147a5690b30b01e456422a4be07436256a5e95ea987632905c32e26e5be3291e70ecb74805c56b56d1e92732e50a8310805d0ee4ac107f0870aa3a85ed39b2f92b13350b3016c56fd58d6d17856d5788fa07ad2e42b95944f84fcead4d822f83340b236b32b1b6379 0x1018e94f4d944ec3dbb3f6ea81018d58d979d8e19919958e59984e43897a59a19a44ac58ce98bcd7e48dce9c1dc963b36863c5ec5ee26d08ca13e4d56438a3c06346356625e663766366463866553126e12a5aa5e85fb66862227d12f63a5ab63b6205eb1f61f55ea1312261f73721f82851353b71fb06c3f806d22700feba4059b7aff6628166b1fa5ee22a5340eb8548041b0063063163e3ea32f5a61ff22322508cb8890ed8898063f5b053e5b5c86d94b04062d62e63b62f5bf63063c63d63163e2eb22f37f1310ba06f5a36325e1660661267123796918ccb884ed8d19a17910dd7987bd8dc9957e978f2e3652c112700ba86304021cc9417135ab0719842109056bc0210c941a5b843a04be9cee10a8153b842a069ee10a81987210907f64842413760ecb538043a9c86011213ba2ff37a1f32730ed8658048921cf64ac100dcb75072f61d6811e0d86f94b071d7652c11b6ecfd87a0405f85f96265aa5fb6276285fc6292f64bc5a60ee5ff3695bc1fa36a56e5ac5bf62c2615af0f3206e4bd4880010c84011818c8900190c5413740754ac0e333400ecb64041d402dd940107500b8652048a0bc83d0dd86e8b3b73bf350d4e4bf40f1eb5af1bb620) (cond (Nat.blt j 16) 0x1019f59f9ab5ab86858ac5cc03b21d813af6b736dd7652c1019e99edaa1aa5aa99f9aac5f849c198ba97c1985ab8ad05c00365d94153d36c6225fa32e1a7404b41c4021d90c1cbed97a04c67d5a60be66346d12d7032e18a010ed84280590cb7658072fb652810a65ab00db847058b76d94b07b3f6de810ec765805db2d0a81db4210904066c66d67b67c67067d170618cc3c8a985897d57b57d84804a91898e0d915fd7fd6910e83e0db3f6e50241019a99ad9b19b59e59e99b99ecc16e0f7599bd7e05817cc3957d039c4a0c8c30b13243625fd5ab43837536a6735be675527fdba9490406685fa67866c67916c0f550a5f60e30e5ecbf94b0425fa1642b90ab0ad0af0199999d9a17e19a59d59d99a99dc5a92219ac4f17bced50d17c17cc49297218e813650edca58044a4dbd9b59bf6ebe52c1fdba9090432e90a01421a90b04063f66066166266e66f6636701632d9918999cc9e44d57a19957805b59995b82998c17db921090432e10a014675f66670f362ab86d94b076e3e52c1125147f1cea10a810edba7806ea3652c1 (cond (Nat.blt j 17) 0x406ec6fa6ee67e6ef6fb6fc6f06fd4ea1e043b5f41f01790736dbc5acd2e803218d013256791a93d68ce2210087623043e86ac6c901af3f56f363e6f5194ad68c58d29832190a01fdba64905aae1bb65281383a194e015ef6a21694935006e56e66f36e76e86f46f56e96f6009642305995add8e9ba5bddaadbe1bad9c8abff6ea56416ef42471bf84d403e61941dbaf96b076ebe62c16a36a65bd6ad4032e192016e917e799a45d92b57fd7953ec3b6e120166bc8ed94a045e15a05dc5e49fc6e46b87cd6843b6d92010c842080594ea4ac1753a92b05680ec7ed96a05ad42905f98fd6816936d948641b65d94b0549d9c868d50aa46c14710cba548044df6ebe56c101ac9acdb81b85b89ad9b8d6b8029d948146b3b042b1b507d6189db919e002a195812a32be63e1a61766390cb8658044e3e594ca419654329051d59e4880ac8a245ad28d29c7d05843a1d4e01105cc78214ee4ac12e017c1a172d92812e93aa1006a96b86b96ad63c5bd57213f419c09b1ac0bf4ea7f6e48641db7f96b04af03b6dd60101a95a99acdad1ad5aa5ad84ec6a41c4c00b8761059adae0036e1941db8f96b04ac05e05a18ad9b832e1d60162b2650b91a23fb4692a64ffcb7ed6b04ca4423c75cb64a048f36d90864167666f6b9063 0x407247256b672773373472873522807372b67a6b86eb7381e22ef6bd6bb07d6b766542417a0edca78043b4bbcbe5cea18a81ca8d96b05c81aec3b1bb8036ea14101bfdc81c85c89cb9cbdc8dcc088c6b03ac2981b86f5c99c91b99ccdab47d4ff46d856b26604ed42a3ff6ac43200a876505c9c1ddce5ca54a06f61daa4ac16235394f50650726a45e91bf6d6a108a18aa46c11b71b84406fb7296fd6fe72a72b6ff72c1ff1a80e70a206a1b972072e3296a952a3f91e13f31e24a46f32624f152507173622f7864f323114fed3a4433a1ec06016e0721e856c2324f00650cb6548041b89b4a00a8754041b9c88185c914d46e006f87266fa6fb7277286fc7290d3b98813d9aadbf5cb14e54f5b81ac45c41b55e86bd2d085aa1c4c9a908b0da896be1e81ea1e36b46210632e0433294ad9c5c859b1c8d6c4b3006f77256a96fa7267276fb7285ff876b92b047e83881f5a906f06b47a4b6a34e46a96bc1f33683ee13aa62b91b053e20f2d8a81fdb62190581e45385340680075302045ae1f2d96814ad653b90b044a87807886edab17e50aea3b6da816686f86636fa5a800dcba00729b652c1))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x101cec8f1cddbc9c95c9c48c073773873973a76676773b76836236873e1230a673c6fe76b6e07236e122063d0ff76376172476cb94a05db2e1281143f03f9dc1cb407347356e67377637647387651e852b67b2381200bb31aa9bedda14b15d48a81f47e9af55e47a9c81af8bc1c94776f0f91fe0a6483f8c9d49055fc06807f567ecfdb6a04beddadbe1bd5972e1281576e1086416fe0f80fa01cc1cc5cf9cc9ccdd81d85bb08d03f1cd5d91bb46d8899ae5a9ff654864152837832710528b72e0fa73b7396fc18072e72f73c7306e073173d73e73273f2320fa0b507d6a47336f57621b42246b77266a552737766f303e3b3f65a812e72ea56f5f943232232076566a2eb6e932562f0cb8548076e14864118772a0f6737ba8d95b05cd1bdc072972a73772b6bb72c73873972d73a63173022d07867f72e6bd6f073d1ff1e76f53724ff2db89a81b80289af19a90a470f317f2ec5232fb4670076426055a94817d10b599456f92e22fd6316e432062a165076520804c80c8dcea14a81ca8d95b05c903c067316f272f 0x4076a76b77876c76d77977a76e77b77126e1360f10b96e076f73177e37826026b2306f37363b30621888116f40ea4ab4a86e132e0e3145ede94cc4cb06895d1dd1cdd8c82adcbc4c8cad4b88cd4d96b18d83a9cc2011a3873910b048908d11c8d2320aa3331bf47672857b330724360747af6e3e56c101d99d9daf0ce42e02e439407657667676f7768774775769776749a44c43b02d1aedda9de1cb1de47ecdfcdcc8edbb8999cc4c6ef0e55bb4a332917d2dbc91e1e8075ea17fc8ed95a042e032150e01b85d94b069f2e16817c4ac273332c0a324180184a01d81d85d89bc9d8ddbddc1dc49904b039c2bdad9d95dd08d8899ba5cc54c199c495d9c8a82c9e33362807457332872576c76a72d1290ab1273907783c073f76076d6f176f770007654405be92e03219520126112977159be88cdb99ad14d4fb86d95b04899a12634073b73c7696ed76a76b76c4c8fc49c2a9ac5dbc7c5ba48c4885b908f032e1d2016e44783210bf0ec1135321cc941f36e1886410b70bc2285c48d8642) (cond (Nat.blt j 21) 0x4077e77f7ac7a07a17ad7ae7a27af10890ee0eb09d1ca9be13b5e8d5c9d95ec9bfdc9d5f02d1be9ca1af9dec39d995b95bf95d1bf1da98d9ac489dadd1c48a84e83fb296016e24a97a66f17a863adba940904077b77c7aa7ab77f7ac27f2281671220ea4423b57292716fc72426113d1f67251f823943447b56972e4732625244356aa0a401de9dedea1df1df5ea5ea9df9eac9f889c5984843a503ea77f3b426072827013c009764705be9c887d1c8c7d9a848dd0c84c032e94e010cb6428065d0842411ef21cca0ed50a8100ba54704242e46c6b547f77d6e877f63112c01dcddd1c95dd9e89e8dddde91de9a88f98eb5c849a5c9dce9e9c4d9bd1cfd9f06e87c89b9bf55a489d6e09d03a15b4de08ab6dbe52c113013a77d33377b4f547e6b700feca4044f51f1ac82829f2d96816e93e20a14ab0a201df9dfddcdcd88f578d4af6e7d52c1428fdb950905086542c101daddb1db5db9de9dbddf09bc7e04dc2e9dc1dfc9855e9bd027716f52294244254636fe6ac53947646b7746bf776628123 0x407bb7bc7bf7ec06136b7234e73857ef7f009ba59f5db9bedee1ba007bb76c7bd7ea7be06000b964405db56b4991894025900c14354a76e84a201eddee1ee9f99f9deedfa1d76129cb56adfa9be9fadad1789d81bf5b990c5f80f893b9bfcfe5c81af58a883f442f43626b47d4e85fc4aa4a800cba52043f2e9601657f4463fca8ed6b05ceb661902414304a247d6e35ff66262101ec9ecdf89b9ffb5902413bc6e142e47b4a001ec1ec5ef9ecdf81ed1f8563b56ad76c7265a43b37b97397a76346a16e263e47f47a6e06e5cb8ed6b047a007ae7af7b07b17bd7be7b27bf5117287b35a27e17e266062972a77672d63072b7a06e56e46276b457311c89ca5edcf8519c24284e53f056473773801eb5eb9ec1ef5ef934eb4265a13eadb8760905cd41cc07ab7ac7ad7ae7ba7bb7af7bc45ae4a94fedec15fdef9efd8f589802e5d94177272962c72777c42a6e177446953b7b36e96a75b75f17b52bd7345bc5f22b9dba7609057bd095089d9d780329d0a014233fb3fe6322ba53f975d64b040365d0c10b9753807b5fd92c1753d62b072bb5d6810ca54280696e59281254e9d0a81)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x407ec7ed7fc7f07fd76d6fe43c6310630686782fe67671c85b851d0d47601fadfe5df5fb9fe9fedfbdff01c53dd2a9e76577f7fe7ff6fa7677d19548856ff55bccff0180ccd4b968518ddb1bf5d9929528d3883f2e0e0163263d7a64b94670076210059720db8640905db9506c4dbf90b52ed8b53e57fd7899b19d807e77f57f67f77eb7f83dce9b7fa7fb76a46144fe1da42159b13f9e8d1fd8e807e67f47787e97f67ea7f706c73976068e77a5ba7fa76241d9dda4fdc9e9da044f231ad1cac1a9ca1172763227166f6bb3daa118d0ad2d52e61ee54a8162a521940b053d58d17ed8b807e37e47e57757e67f27f37e77f40695747ec20b73d4337e87775b77f77225f062a7ee62f26e76473f69eacbd98adae0c6296a55fa7ae3f24ab5f57a646b43fba6d42b051b189de0875318065d750ac1531640b04bc421cc420166a3e16e463773a621a05bd007bc7e07ed0626ea6fa56d0bf7367f06fd7386fe67e56c 0x101fe1fec18287fc060a4276b14182c06084181bd5dede89de9601fdc18257a97fa0609818277fb060a01f5f90d5234b676a114d9dc5ead7ac182b4b033e2ad7ddcdde1de8aadde5dc83e002ea15c10fedba804373a7377366612a06ea6b743a4e863a52662c63f66549db59f96ed9a9d85ec59e807f47f67f70608c18247f806095d9d4cdfe41827060a1ef19a8506700db987052b0ce8aa5c89b857a52b4182972785b943a0424b176d77477577176f01fc5fc9fcdfd0182006085fd418220775a27fa7204617f65e50609018257307fc0687b93243206377af6284b96f86f73f406946446746946a46d46b46c10607a6733f15b60727e366807132367b06c156a01ac1b51c41b81c01bc07f07f17f27f37ff06081fd018210761818d181fd5790182306091685fe5bfc19dee1cbdbb57f58ddfec182632377a2ff421065551a11a58e18d91a91adeb989d2e118d198e6666f76f63f385a943a051ad4ea50a810c1dd9c0fb96cc1bdf811b99941b8c819e01a7fb5906415a406a06706c06906b) (cond (Nat.blt j 25) 0x100182a060b0182d060b8183b0b062166f060bc183e6f353b7f2060cd6f5c9d9c46a9b8e1ce98ac117e7b739a8c1b98859c57818a18ad8918b00060a01829060d8182a060ac1837060e0182c060e42b91890d9ed8bf9ed15dd1e0182d5fc060edfbdec46c1ec8c898983218c2016e6767060905c0031d95017ff197b831d50a0176c0c7643805fd9890585fc17f85e4c81ba148a8f1d8a810feca3805d9ccd14b96dc182b060b4182e16a63e2e100182106088182f0608c1824060c018310609418320a73a36e877b570060997d5fa018356367aa77d7ab5f77ed2aa6e56e47af7ad32027cdb9410904ca4df46f0291d954b01829774060ac3a0c82016bc2b701ff9ffc182c7b006084182d060b81822060bc29037787b2060c9fac851d994a92f5de90a5cea1da592c14b63642b37626eb6af5f30ad73f72c5a073077d77b77843073473573e4336a66f27756bf3792a8699b599d8d10854b91a11a807fc7fd060a9ff9eb9ffc182b060b01820060b42896b4182576f77606085ec17c018306f96630609df91de1e98185990525df1ce36e9d92416672a66a37216376f0fed410905a959cdaf258b506c1597d59a598d8c1f910a1ef1865d6dc (cond (Nat.blt j 26) 0x1001863061c41865061981872061cc1867061d03a56f5c061b01836061a018767a27607b76706aa060e4182b3767ed1b46ab06085ff9ad1e9d7cd7c40061881863061901865061c418720619818730e83747747b80619c1875061d8182a4326e452142d061ade85cfc32a192017ebeca761904ec02e99e59e1ff9e917c17b80060fc1860061b4186106188186e061bc1863061c1c952bc1864061c818730609deedef9c898ed9d19edff58919dd9e1b98db8ded9f0ebd9f4a3776b63716e937c6733a2fed6109042e58cc036584c1752d61b042e4dd82ec2f02f4dd40060ec183d7ed060f8186a061ac183f061b0385bfd9a97b018645018607ef62f061b9de9ce1ebd9a1a8818660608cdb9f957b92bc281ad4036589416a213d6f7061840365084106195fc1cb97a5fdd9c04f614ea4ac16305ef6e20608cda06e5fed8e4f060ad1cc946d1a06746755fd0cb754804ea5509d86c100ca754042d42d9ce8329d06013a50f2c8eba5a076e9c864163483ca72a040060c01832060cc183f061801834061842d9585af11a84d01827060d4186306190183a558a1fe19adfed9a5fcd8c5be58bd8c9299fb759508641caed65a0550e98ac183ca52a045e76e948641 0x40061d81877062901878061e418a506298187a0629c3f01bcb4e666a062a418690fa873805ef56843f5ae9ee969803661d41987d65b05aab65d0ca417327375a97bb57f7fa73e060c437bdcafed9a045060b5dcdef58b58ddeb00061c01871061f81822061cc18a0061d018a16fa7b17e606091ef9ef0182c6f66b80fcba380569d6a2a3f2da815a973f00186d061b8187e7b26f37e30ba73e5a800186c061b4186e7fe061bc187b061f01870061f43c81875065061c41820660060cc18a0769060d1fd82c43060e0fe9ae1dfd991f81acdad02d0fe41d9042017ed07267a0735fe00186a061ac1878061b1ff0186d061e4187a061b8187b0f07e45fb061cc18c186f7fe061f9f99ea5d9dac41875060c8df5fd02bdac9b819dcff10327631a05fad9e5cb0018c844166867a3fb14183b77a7eb07c6f2009641504fedaa0380025944416256aa63676c62adba741904f90df5aa9bc51a18c5c958c9d9d8bc1821001864061941872061981867061cc1868061d43a8183a47e5f5061b5ef92d01869061dc18787a37617b86716ab061bdf80182c6743777ee6ac7276e67e33f66763fb3f73f80bb67508183b67b67c67d199fdbc03803)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x10018b2062cc18e0062d01864062d418e10638818b60638c18a54627dfcd4881828062dc18660639418e66aa13a061e8187b637061621060f17a5fed7fd89447765b06f76386285e34a972c060758642a059a047ff77d6f94e07fd0fcb63804186f061b17a17a40062bc18b0062c418b2062fc18b30638118018a20609418b40638c1877061e01831060e44060c9eb1ae8183542e062e03f10b1bd1781d43eed65329052f40062b418ae062c018bc062f418b1062f818270a60620608c18e00638418295b97f23fb0c182f7703fdd9864190578d0f53b9988187f060bc183242b0f90e07ba6f40f84f14296f15bd43b6e30018ab062b018b9060f418ae062e818bb062bc18bc76f5a90a4060060fc18be5b75ee7f03f943b2067a71fb5aa33f42a761a054e9d8a811fa76e061f04c9f9db804a9594029509810733fa384a0fed38c86f02cc0a7610804920f06a7f70018a60629c18b4060e018a9062d418b6062a818b707f6c03b72881060e418b8061c96c57a1fa8fcd0d403661cc167c3c187a63a3f35bb3f56f53fb53a872a044b049196a1ca81060f418796b94a653e5b306d3f41223f54bd0fcb8580432e14a01caeb85a05b9dfbffb61da41635caed85a05bdf29758ac15f20a521080432e8c201852d61b040294c0816d4dd84281 0x10018e30639018f10639818f30639c18f41694ee3b96b7063dc18ac76d76f4e67a37e06ee063b17e97d03b58841c51c84f1e9dea01826077061fdf94182f6a76a9060a400638818e3063c018e40639418f1063c818e6063cc5a1191ae41bcee1efdbb54c818380639dad818f50609418f6376063ad7062a81828062ac3b0182a061a1d91ae9fa018b616a0715f9620060ac3d84d02e190e014787a55bf7266675f200cba32041b82fdda9db04e538de81e941d0187c7e2060b1a91a980062fc18e0063b418e10638818ee063bc18e3063c0595a9018247a35bd52f060d418e46b3063c90b51bc1b018a76b74bf6642661fb5ac11307686641370705fccbfe98a050b17d10b9cb90d04a819366194a415f77a14bf7684a0d975329055dc299916413c13b0aecae975a07a5ff5ac1062fd65309040062dc18b80639418b9061a418ba0639818e7062ec3ad09519c18ea7e94f96af4265ee66e42872873142e62d55e1600601387220651bf5735e80a242913742a4d471d061985d64b0590790a98528059740062d018b5062dc18e30639018b806395e882b41a487fc0639dfdd088183e7ba7fa6fc06600fcba4043fdff9cf569026784274225ea42442342a5b142b) (cond (Nat.blt j 30) 0x40064941926062dc1928064d01935064a419361ab063c9990187b062e4193931256e061a818f3063ec4a58c432a1d2010ca875804187a064a418ed4f3661569064a9f9c7f1d9418ba6fb7ef628453b838ea1ae56c162c0638549980ca8548049dea2e592810ca842804032a1d011776e32e6063cd3d83e8021084c1619063e83fae9e012ebc7eb85a040063e818fb063f018fd064a418fe4681c18ff064b418e2061e424b146a53c6310018f9063e81927063ec18fc064a418fd064a9ef57dd19d2a54906569063f8192d0638418e2625061841b5ffc18a30a64f977b6dacd9cc029d8901111b96d18a51bd1c02a8189b0065427041b81bc389d6c6805e01c01f45dc3a9efd6521905e0018f6064954ec28d3e839c0063d018f50649018e7564093fcea05f01826440063cc18f40648418f5063d819220648c18f7064901838632063801869063e019275ff0638418bb061a818f94e30639018bf7b70638c32a186010ca8658053901d94c2017b74ff7b000ca86405c8832990a011c18b32002188441538210a05b9032a14e016e2dba8549046b4021950410018f6063dc18f8063b12c018af06291fa818a55ed7e10018f6063e05b418ac063ef6ea0864173ca82a0418e20638000639018e5063c818e7063cc18f4063d53bc1c418f7063e018ad60182c061b9fa8306199ea1ca57d41c81cd7ec182d081832060c018a076a 0x1001939064e81967065a01969064f4196a1bf5670639818af06480196d062c18f825240f960192d1fd064ddc8419361352a2134001938064e419660659c1968064f019691be72f3af3ec411ad5596a018ae063fc196c676009875504afc18ae064f549c192846963c0648c50649c6c1fedcbc19819c1ad4a9ff9da8a8019340730722ff6fb4ff063cc18399854209047cd673c852a06ea148641001933064d019620658c1937065906e418a6061895b4193c63f062a50a418fa0659c9dc18b4461063fc192432b062dd573c842a04192f27b2fb2fa3fb0c76418040064c01931065841964094ec18f910313a001930064fc1960061d030658c263b064d418f9060f9ea418667aa06485eac0184cc0064b4192e064ec192f062fc1930064f0193d064c4193e1b366c064c818e17210658418f51c61419367fb062d818a7064e018b7062a5af82852bc1869723063e418607251724bb779060884cc18337b57ef7697b87a6135134529410a04899dd94edd8d4d9042817270875308040064a4192a064ac192c064e01939064b4193a064c8192e064f41934064bc1930064cc1935001928064a41939533064f018f10bd001927064a0192a064d81937064ac1938064e8193b0dfd51d52dd4c818f007b0743bb40029d9101063e51f018fc47d76e0b847e47a62463d476)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x1001966063dc1968065d41969065d87ac9063e419791f50629d0a45084f818a6065ac196c063f1199ba14980065901965065c81974065d47a886fe6be104f418ba065e058d4d19895c833f8064d9d91cb15a54bc588ab43fb1d601063d0193d3a4063c00065881963065c01965065c419720659819731e8195b4213b062e1cd819761610629018eb065a14c90981826660064a4192e42b7386fc6613f8063e8b894d4193c5262b4063bd4c50d94d88a80065841962065bc1964065c019710659419721e71418b7735065d01928065d47c479418a3425101967064a81968061c018ea57b063c8193b9873209051b8c8c18f95213f66e346163f2a40638419313383252b25334bd339a5c843a0401e100193d064f8196e3818fd5ad4332e5062891bc2544d87800064f0193d065a8193f065ac196c06580196d1e26f1062c90c81923065c0192976866865a064d8196252c67a064a0192a2818205207e808b950947fc192c32407406c52f07306d0608ddbc1c8183407107600193b064f01969065b078418b1065bd4adffc8d02733064a81ad4b818222a406a064e01bc1dc1d80064ec1969065a8193e065acc888cc1921065b9cc819600649818ff72677c060982 0x1001977065e019a5064a4197a0669819a7065ec19a81fd6d3061ccb9c192b76b066a85d92a8ba02e018b6066801c90ac196a065a5dddcc5bc4196d0c28024e54ed4ee4eb0a36ae6334e74e96754ea6ed4ef156c9fc466ba0f71defc872e77600197606690197906694197a0669c7f1a48186476e07f2018722e66f0065b1da819a91754a94ec2e700ecb950418fe0b6062d018ff065f9cadab0196c7ac6314e74e85b04bc4bddb87219053919c9baa8f21ca817edec9621905ca6172592817700fec858040065bc1970065f41921065c8197e065fc1973066807d532c18e50648dd8c19a316e1f3065d419391ba7e9064e0353f5b8060f418f8061adca59b9ba4183366d060d018ad065d81926136562064a10944dc18642e10649cbbc8d819695336ad53e56376f72607823746300a74200432f7063d01a419611ef0e70f4156d15cc7648263249900065b8196f063fc1970065f0197d065c4197e1f3449065c81921761066845b018af064d41973064dc193653d431062b819747e71345b6060ec18f666b064904d419260618908c19252ed2340659daad0ddeb5d95c908d518721bb52c10638c193d064fd6c8036548417300a7420805eb018360618321bb56c1673064a0192756c56ed654209053c8ed65a048f28f214a8123c) (cond (Nat.blt j 34) 0x400669819b30669c19b4229067061c557771a2064b0390192d6f9202065d5dedde800668819a3066c019340669419b1066c819a622806679e894201936776066d468418e44b50638ce0e306385be019ab7fc12e73977b446a9cf418aa181862064e41867061a1acc1929061b819617f36b97383e0128ee50a8111cf9cf418a3064f6a3fb1a816bb062a40064c419a2225064cddcd4b5fac6994b04d40066b019a1066b819a222469cd1dc8183073b73a06280193a14ef4187300197d0668019ac066b419a122306165ed019b017c4b0062f019a65a16ae6397e24ef065c13c1ccd6e13b13913b8d38a2ddf00065f0197d066a8197e064b8197f066ac19ac0668088818184fe1a05ad0819a1064c1dc018be4af060b938c18bd0659118018bb4657e852a061c43062bddd1dd469019331a3062e18d4bc81825063d01c49d9f996ad6801c8400197b065f019a9064b4197e066a819ab065fc19ac2217d734192f76f066bc5e818f50bc063dc18772eb67a153f56985fc186906490182d064956b1388bb04060fd9e418606f1771062e5f9c187000d94230418ad7727731a2064c4684bc01c02a14c20100197c50183b4f44f37ae (cond (Nat.blt j 35) 0x40066d419b6066dc19b80679019b9067988ec1e41c419ba067a019e94e8065f418f4066f8192b7a9064f9780193752312a5256ec5665f756c0f5064d019385345327f36e62271635645e41280019b4066d419e2066d81966066dc19e4066e019e523a07807006668192a066e419687a8063d939c18f5065f018f3066f59cc18787e36b23ff1b3723496fd0883d559110c193e42c52c7ac7fc72752b73912552573a2265235f65abed6421905fe1b9058449978818fc12306484187f065c818ff065bdbadbb00066c819b3067801964066d419e10678819b60678c8e01d81b95896f4f06460192806599e9819e51b1236063d1395ea818f30f3063c5cddfe819bb6f50feca48043fb722010fedca8043fb656014a213a00fcb84044b7728c8641dca4219077294ca413f5060f86065f5fbdaedf84294c4201dc875290418740659dfe5b81afc18f1d9653190420658c18a9063cdd8ddb40064e019a9064e9afdb884e5b8400669419b3066a019b4066a48ac1a4185781cec19b82294b81f00639019ae6bc7f62260fe12b06591ef16a59853e13dc00669019a50669c19a822a0680605345af5818fa7781a377c7290e572a6fa7fe73b1f6064b83 0x10020019e6067d419f60a10c19f90b8087bc19eb066bc18f4060fc18fc061801861066dc00679419f4067d428020679019f81e8061d818f3067a879c00678c19e4067c819e7067d01fc19f1067941975067989a429c19f70750694019e8065dc9cc99c19254f6064f41924ca73219045e9fc819aa22d4a606484193e76517b067ac18a57e26a162738196c195917b52ad7e17cc3b660e01062bd5bd4a20ca506c10a83208053a079a597506c15ed5e20670019bd0678019ec0678419ee2630a1079067c49853c019f2228063f188819e6064fc4067c158d4e9fc97854e14e54908c90c9d82c16f3772db8741904193e53a0019ba066f419e9067a819be067ac9801f81d819ed067b93b4193c063e419e35610dbacb899d9fe1ffdd50c8641521520066b14b17d00066e019e6065a819bb0679c19e8066f019e923e07c0747ef065b019eb067b13adfa018f7067841878779009651504197677600964110559018276ed7b07727a3062e1e801972))))))

theorem ok : empty (outer blk 36 500 37 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 500 37 CC8.ok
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
        exists_eq_left, v2526, v567]
      cases h 9 13 14 <;> cases h 2 3 7 <;> decide
    · revert p11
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
