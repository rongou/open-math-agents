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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,true)],[(2526,false),(567,false)],[(2526,false)],[(291,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400e10b81210e312b0e40a907654380432e98e010a521080402a1d8c1ba6d95b042e02e9ce994a811550e442c1288652d91b045bad654a043003dc2e44843c832e90a010e500a42130402990c01ba2d91b0590e442c1fed91090400b10f00b20f9421960b042dc2e6eb650a810cba2180486a58281002ac3a43d4d0b2987640907b65d9241442dd0753942b04d0b90029c3942a039c2a43c03c402590941e642109042b02b42dea5ee5ac10b50b40b2d97e64b042a5d0a01421760b07b65d8241002f42802fc3a03a54dd90a810a60a80af0a96428061d650ac1ed964090429d48601521640b0400780b606f0790b70b80e007a0e10e207bed94219043fb6e20100fedb4043fb6de010765428042dd952010790098765041e42c81e81eee1f65ac10feb87805094c868100d9765072df65ac10094325041d80365d101876943b0594e50ac1076321805f863942b041881903f2e9e0100d964404025d08c100954230432dd0a01b7d954a0403b65541ed5421906ea7552c173a942a0421cc86010b73218041cc8420187a943a06df618e81e54210906590842410cba87806ea365ac10a8642806e1b952c1d86e54b0432e18e01cbfed8a04006d3eeb6596812072890000000bc12c1a8c0730740a765380514c2a594e01ed965490659508641ba7d96b05ce950a810cba738040000000f05f000003f041801a0000027c106806900000df07fb659641fed960904014c848100987630432ea6201000006f0402ea58c10a9654807fb65da4143a962a06eb65d6810cba43805d4e58ac10a87538061d6592c10a754280429d50e0165421090428c84201a3b962a0432e8c20100a430207b67d96c1bad954a0550e582c100000007c1000004f04000017c10edcba8072e365ac100cb8740432e1d6010cb75380661d4ca410000001fc100000af04000033c100edba4043b6e96010fedba807fb6486410edb96804036e48c10eda5380694ee4ac1 0x10059c4f85a069869c6bc5a46c06c45a82ac1cc4bc1c058c2a05bc5c05c46d81d45952172304b0d381d01c81d81e03e03c86d41e4bbad964a0402a5908187b964a042bc5cdf0740770a00a10a20a30b00b20b407fba2d51b050e948281652910b0429c29848d9fed510904025944c1076510804013d13e17d1a513f1a61a71600a10691251391651ac06b13b20036a50c11210094213076ea4864106506b0eb0e51a808013913013a1791a113b1a21a313c0632108044803981e4f07c0641340631601611a7543d92b041944d419c036ea4410fa0630670690fb0650e70e00e12dce990a81ba6d94b041d90a63d92b051481bc4594fdba95907fb6a56416035c01780bb5575b1fb69a8100dba5307b6be56c1004b048c4b45b05d04b85d45d84bd90a546c10f30b906c0c7654805506e584c84cd712661912869b742ec2d7fb654641ba9d95b05006e06d00cba640432e9920187cba6a0590ea4ac10ec8738040321cc817832d90e0187a954a076d908641f954219071fb6da81dbaf95b043fb1ce01ecfdb8a0400f90f01381391611621630fc0e108321080424c84201621cea4ac16aa1ee5ac10fe543a92b043c0032ea1010cba5480432e9d2010cb873806e9764ac1743a92b041fc1e7fb64ca4100a65230432e9960100dba6506e9b64ec1b65d92b061ed95281087430804321d0e01c87d96b043b720e0183cba2a042) (cond (Nat.blt j 3) 0x1007807fc89c7848a08a47882f41a403b6e1010edb878047943b61ce010bb383983c03d1c00dba6304f0a22294294f64ac1461ee596811b4172f9653290458a1d7652c10c75428076ebe5ac1edaf96b042ef1fb696810b9006c87c06a46cc7c87e87ec7f06d42b03d03a02b9c07b1621ba1bc22100a963204029d94010ae0c8730807b658ca41739210a045ec1d07ec2edd4ea4ac1653a92b047ec2f0321d4e01321d6e4ac10e2075210804f986521904c006987905f47987b86a07c06a41d94860100653270661d8ca411690cba53805100a653004029d8c010e64c1e81f032d94e0107d07e0095213047b01b06163865a94b0449c32194e01b65d94b0723b6da81005e86e47847886847a01909282801ac1fc01781b616f1791b81e017a1e11e217b16d0532108041804fc2805cc3b6e0e0117e1e516a83b962a045cc182e97652c10fefed941904a12c1382c31d94e01fdba94907fb6a5241246f82882cd94a506c10b5dba6549042c01a9c06c06d060075074005b46ac5905b86b46d45bc6d86dc5c02b84d41d82c41e45a45d45d85dc32ea0e0116a83a962a0450f50f4876942b044bc1d8842010096213046d9212c 0x402732b126a2b32bb2752bd00876350402a1cc810ca8738041c08f48809e49b83c72a365ac126b1b10ca76580499969865329043b02a195201261965432904025950c1223fed9549047cc4bf29f656c10f52b627c0ca543806e8f64ac1cad865a043b2e8e0100dba85047d05d02b3b63e5ac10a70ac273bad765a0728f64ac100f986507b5fe5ac1ecbf98b043fb28e01753d92b072bb5d681008e49dc8e89e4a848eca88a8c7a498498caa04914e9d8a81303bd2006421304784e0a76428043ec48c026191c1876a94b04886ea3652c153a842a06610842410a621080402990901008b89b08bc9b89d88c09dc3a48d88dc8e052261d8864123c43a762a04022b22c26b27322d27422e1371f31342332342351390e0203844f06f06d85bc2fc89ce282a590601009654505d6a592810064211047f21ea596810bf1350ed0875438044c80262225264226873942b048ac3a43a84b8022226022326126222426b26c2251e80eb12b0b616612e00dcba0048a08a48ac7f729f65ac112e0b50cba868045f07f432e9d6010ecba78044b82cc6b802595041dba954905cea54a8100a9732042881d01e04a01a1b13687cb96a061f2e9681135089942f42c02b82bc01f723523623e1f823f2601f90a00bf1be0ff0edca78047f47f899038099698ee4ac100da92306e9b64ac10670ff131dca5329041c60f298a810875308040150c08153a210a044ec4f6e8b506c100ba215044e94ea442811371f900ba911076e908641fecb919043fb2960153a420a0590a442c10b00b100ed94507fb504241536410a07b2990641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x100ba4c9cb80ba8ca0ca4cc4baccc8cccbb05cc6c8ac4bfc2fcbc0bc4bc8ad89981dd76039da2731afba8d95b042d86bccda1cf64ac10a2476ebe62c1ba8d92b0428970670cba5180458c02a14c811f2543a82b0402a15001286ec7dc4ca997652c1136345bc58901b216607653080614e442c122e0f222c78793b3f6da810ec653807197652c10edc638058f2e8a8100ae0bd8abcae4be0c80ae8c84c88aec588a80bb82b87e4afc9a0b80c9c280a948d4ad0036ea0c12a500cba7404ad02e42e8191cea18a8100a9752061ce54ac1f987329042c00261d5c1fed952907b6be62c1239175985421904036e54c107b17a1742fb0b95428041ec5e0484bf03cc026151c1986421904bbe1cee4ac10086545043b2e1b64ac175b864a0432e196010754208043bc1a210a442c11f30075424043ec3c06a1cf2e8a811ef00a521104027f2bd2762bf2e72a12e82e9274bad875a044ac1f88b8a9cbb5407654b91800db9430550076536049c89c103c029d8d015d42792af00dba75061d6e52c1b75d94b04ad4af72fb61e81fed86490550b8642807e5908641 0x100cf8df0cd4df8e98d80ea0d844c83fb6ce01366543762b049f7b61952410b865380761fa5ac1542f28ee18a8137e0fcba38042f0df32ffb5e812f01b300ed96304ca8bba594842410b321080661d48641cbfe98a06cf5d4a81fe94219075d7a52c100cb4daccb8db4dd4cbcdd8ddccc0cac4c0ba44bcae8af4cd4cd8cddcea58a811f82380f60a30bced96219044a4ad41d81de618842411b417f36fb7d965a042c82fcc9029801d50c01006420305350b9edf61928107fed8621904be02876e18824100c8cd84c90d8cdacc94db47f49948e43b6e9a012b232a00a863204af0aac79c69c7a068c5dc032033e2f733f36036832236936a3232ae2af2ed2ee2ab2ad3272b03613291caccad42d450b417a20be0a2cbf0c0702fe2bc341cc2c0b801b8fb7d854a0583fb61486413cbc5000bf4cecbd0bf8cf4d94bfcd98d9cc8069cb943ccc90ab4c94c98db0ba802e5d9412ea5001d951012a90b00054213042b85d001d94c812f11a80765208050dd94a810b9753804bc82a1d0e010652f30f998742190419c2908e801d909810610620f11abed95219046e08dcb1b93601ec1ed73a852a04d847b81a44d76e1486410cb8548042cc32e98601852910b048f614b646c11ecb6d854a047bc7c40298844106a238) (cond (Nat.blt j 7) 0x403f122b336b7d653a072ffb5a81d65e94b0403a53e337c3e43e53ed3a73ef64694cc0cc8cd4f98eb8ee8cd80372ddc100543250530087323045fc680021cc9c136e32bf9421090519872109049b05b401d084c10b87428040261d14116c00a8422045a8b987e88d88a0d9c4d499dce190a81378b86d94b04dd4dc45904b4bb76d94b044d0f0fb0cb765804ad86f94b04ea4ef04831d7652c10fecba8043b1d4e01ecfd87a0403713af3683b13b93733ba3bb1712fc14c84c88a889fc9f4cfc484dbcdb4da4590494cf4d804f04e47c0d98ca8befa5084241876d94b047f06d04a761ba52c112a00db4eacd90eb0eb4ed4dbcedcdc07dc8d8e8c5b4bf4eb8dd87ac1c458cbe0be8bf870fd27e00b873204da87b4eb8da0ab893641341201eb0b86548069ee1968133f12036532337e2f40f31f71241262092ad284f803a6194130cf1328bf83f2dce0100d9ce94cf8da0e98e9cebcda4ec4da859c7c48c0cbcdf41ac4f4bdcdbcea0dc02d4594bc83fb6da012f33332f022c2f7334e987329041988b018c8c993610f80a7652804cf04b03e078cce47c43e8cffa594ca410fd00a5424043f8a941c4019484c10fa1353750ea37e0bd10cd0ba3b762a04bd43f2dd601 0x403f43fe43d4654664674201c9b90950991b001d50d0175a843a04b99e687a4b80ca4fa10fe1d6a52c100fe50dd0e10e5184fecff0e90f0fedb58042b10e5084ea50b41d81901d4c86010a5321805100a5434042d4c860100b543406d76592813be06840fc018cfb86f461f0008763704c8b1761ce81432ed876490696e18e813e11803ed42b3e442c42d4353ef4373f037707e008764504ddc3fb7160137842c2782b8074070db87649043f2e96010731b942c0b4cb8d94b054ee10a810c53218046209935dba52c1c5d763a0403e342142342b42d3e618fb3b650ca412af00a643405d6990e810a63218047888f4eec59403be3fc3bf3fe4263e04274283e1376875943b041c4f90f94f990b058d084ce8aa0ee4bac780ba44a802a1d40175a943a0436a1d60127f1f8364ed4210904cc80350c941085321806a1750ec100ed4fccfd0fd4ff4ee0d80d88d94fd8ef8d98544dacdec637c20db4dbc4ecdc0ec4937f37136a3fa0ad36e36126887a653a04e84e882a194e01365eb86549041e0e90e9403b13ef3a83f03f13f93b33fb3b433b341946c4cf01b0cf8d84fc8ee89f88dcddc29cc860137700732120401d4c8c13e37ccfd11333121344cea802e9d84117d36936236db7d964a04de00190c94187a643a04ddcde05e0de45e52229237164084f8498598df5d))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x1010f11ed28d0f52912950f802e595812bc243b918918d1911bd0cc6bc8c87c9098c982c10802c509d0a02a21ed94e8127db86d95b04032e1901011d10b50dd1d91f90e11fd2810e44f0f910f90fd1804f47f542109051804891c0036595410f113e37f0d0c3b67d52c143114fb4ac0de4fe42810804fc8842e02e488c043247042943347147247a43447b47c4353bd3bf0e63e243a47343b43c4a100dcb8704bf0db8a1373bf43c1389542109043f43b44e90b0db001d90d8142d3eb13c3e93be3b83e42f43ef3f00a43fb0a513e863952b0443702fb2fa3f43f50a00a50cb721804feadf650a813fa0bd3fb0b43f60bf3ff3fe010b11ad0b48433421950b076ea542411404284663ff42946847042a47147242b3b30e30bc3b84304314323b943d0a640c88da8c8ccf8b907d07e00210c94100a76520484221bd42422c2873bc3bf3be2a83e02ac63a952a058ea50a8126206cb65d42b049fd486502c1dba940904042146042246946a3aa2e642842a2a600a965204a84fe49d42ceea484241 0x404a44e24e40622a44342382600637940128d3851e938938d3ad3b52992843d0a8c33300724334e44ac47f22a1bd1f112123d23647b26e1202261f423c23712c4e94b623f144bc8b84b84c48b44c84c004a24e04794e24ea4a423246f2a20711364324ab4a027047e47a27523626e46e23727247126d0065423049c04cc3fcc80b98cb88b08ec8f404a04be4e04e84a24e94a313437b4ef3b82240e22fe0d1f91f089c9cd1b09ad51294e30cb763804047e4bc47f4be4a04e74a13791324a542e4a64a83b64b33fb0e02fc22447a2a11eb0642321fa0651f31ee1f426e0cb842804346322d3694692762750875428049dc04e347d4e412f4a4b842109041d0021d0d810d194cdae36592812bc011dd2d51e12d92dd2fd1e53813851e89dcdc81984ad09d1fd2e1281285398eb83b4fec7ec98c99c0299088143a642a04f80036e90c100db861043a918118498518802a10d810fa00d8643042a0c86012fb0edb85804ace0ed90a8183b942a061dae52c1cb6d94b04cc41883b08d92e7fb654241dbaf94b07b6be52c1ed6f94b0518c9a12dceb12883b6a1e0126945700dca8704298bac38c1bcb9c8d214ee4ac1653d92b04b88bc07f72bb596810eca878043fb29e01ca8d95b04d982a150a010ec853807217652c1) (cond (Nat.blt j 11) 0x1013a54a14c13a94c54c93ad1c8eb82dc5f13c13c54dd4d85a42fcecc1fceb50a4c86813fb0ea0bf3c3c43c80150c8c10eb0f23730ecba58042013914892ed4913982cc5e032e74e02b74b02af0f943b1761692b43353fa3b121a640a050ddd789b45b45b09a804e24b94e352252a4e452b52c4e5433413a93ad3b14c539ceb4aed2b84e1d6a612811271222b14773ae0bb3a70b83f73bd0e40780b9251d11bc88839cabcfbd2b83a0ab9494321d46010ec87580431d90a0146f75a321a04f909e1d72e8e810fec75804eb7fb6a42410732819d09404b94f74b04ba4f84f95214bb5224bc16d4694e14e24e31ca3b33fb3ef3b532a0edc87804cb48f51c8ecccb8ce8dd0ed401d90c012a32a73f363a842a04a9128cedc29d190cf0ae0ce8cec0372194133c1fb0fec878047e47e004b44f34b54bbfdba909041a9086a42c13fc012c13b93bd3c13e12c93e52ccdf41fc5911813c52e4f9cfa0fd4ac03c8cb81ed394cd84b913bedcb8769053c43a0eed1f49f72e364ec10b8321804c12d12f13013113227d0a713327c3f832c36833a479267239986f94b04a232a7b843a04ab0abc9bc1b0832d172986540906197652c121a540a04ff2eb610a81ed8f94b072fb61a81 0x1014f55f15f56954fd69969d5802a1d460156500432170519cce11a548d5fd0e1d46810875108041e8384fdbfb659241181811d4688dd83b72160117f85cba3a06e8f50ac151a320a04057153457353557c57d1221e706c6c953b53d3315bb67d92c14ebf642109042a594a015254b43af0096403052dc01d4c841087521804180ca01893eaa2e5968126a014ad5a54894b15a95ad5cd4b55d15d54b8194c86010f91be063494c52e94c94cd4d15e4c4e032836800db94704c0f722e52217b1713680f5b42d41b052d8afccb82e5c8601009872706086502c1193c93ba1ea54e811713b4009532504488dfc8a65b42b04e9cff0ff8e90480ea41bc99899f19750ac106a06d014814f93dd4855814895a55a83bc6d19212c14a14a8010840c133dfed9409043b13dccf43a92b0ad4ad93b2ea3506c116b865942b04de03ec02a0840146fbad952a0404f95374f04fa5385395614fb5625634fc0e81ad492a54854e94895a12bcf909f52c52cc03650881a9d942a04ef11a91ac02a5080100a4325043c90dee9b50ac143f3e100a6212047a8eb92fd146a2be0b76428053b929d3c12dd2e05921ee50e814ba0e53354be0e64bf0edb758052fc02e1d4811770098755044c832e18a010f7126853942b0402ea104107a00a853004da52fd28c4e2192542c10a03765240ba477060062)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x1015d56f82ac1d94c6014c53fc087310805d31a520a04057a5b857b5ba57c5e35e457d145a48b82cc2895d96856896901f4ee15e0df53dc7884454cd580ca8dd49bd82e74f356f3f93f14760a753a621a0421d4c601015dd6dd7815e8684784e095cd5d4c9d28c6015d96d16d97805948a82bc1f81e50b47521da502c1bad962a04869d82814e7015c96c15cd6c56c96e95d16ed6f15d528032ea1601205808942a81e55e55e95ed288c3205370744285273af52252b1b934f4029d8860156c56e00a732305b0b40edc758059231cf50ac15d2a91acfd4321cc60173a621a041e12b4e015a96a15ad6a96c95b16cd6d15b41804e47f828c1c95c95cd5d16e41b594215203683a8694886ec6cbfb50ca414ed523ba7d43b05a3e536b4f0585c86c86b06b5c85a943a0616a58e811b10096325058ca502c11ab621940b051bc31d886014705a64f342d00a752306e9750ac13f03f127d11d69886810a306c2d2850ec29298f50ac10a04650a4430 0x1018918955f58ad033027187b954a0405ba5f85b15bb5f95fa6225bc6236245bd68b896c95a97897ed78d7918a4ae506275b322e4e656f457fc5ac433e16e46556b4eb26f5fc38a84d8c2fcb90b98b9d5e86bc6b885d502811305671aa57a17018025940c1016b96e17dd7fd6e5881884fd575bf5e11ff6245b01a50ba1a356536e36f081d46016d97d16b57d57d97f97fd6e56b965665f72b5308a93895acd1674624615674e726b5f8289f6df658a811a9217650a06196502c1016c97c16a57c57c97e97ed6d55e0ae96a91a525625f36212b120c988992f959d78d4dc01d884810a872180469050b542c1af73b952a06df654a810edb7380405ac5a35ad5eb5ec5f45f52731fa316d17b56d97b83b6ea2015a44bc4b753c00a8734043aa1ce010a87318050cea3b6da8187b952a0469508871a4317520a0509c2a0c4201cb6d42b060ed88681016856fd5e16897857a568d7a97ad6914c56a56ac8d42e82a4c20efd5e87a41dc5c159c2905bc5b54bcce15f55fc9d9f3a74cea0680ff429994a502c106c4250cba31804247947b42147d17d426) (cond (Nat.blt j 15) 0x40653b92b055ca9f2d96815ff575466017b57917b98b18b58d57bd8d98dd7c0bd57941b57d58b97d97dd8f0bb03b6e9e010626395e52604f85a106306463117d4d5d92c89b478cdc18e868d8f29dae4ac110ac88e58b41953f15f10b91d90c035792f21bc2b887d954a04bd0bd805ea6286295eb63246f5f162a5f346b5e217f3e117c5b5017a18996fd7a589d8a18c17a98c58c97acddc7e16b96d55e17c18a57c57c98dc45e133c4775ec3d2b98d850cafcec88f96dc4c8bd09b4bd4ee16a0021d88012691bb13c306e15d4613f1d5e13e09f1b20990b3ab245893b4a017998916f579d8958998b97a18bd8c17a47d96b16cd5d97b989d7bd7c18d402194d415be3394745e9a86b95b04b4aa632008652504bb4bbc9a0bc0ecd68c81b4571865b94b044e8ee83b6e1a010f55ad5725b0276136543b2dce0123d3693a4c73d92b053971fb61a81139b7d842a046c44d05 0x4063a6786a263c4246265ea331269494ee18a81018e1a818e9a857a47b4f802e07a82ba16e592815636236685ba018d99d19d59d99f98e19fda818e4f94b0b633d67763f6a5987b96b057bda841a82ada88accee4ba7b965a055809817a8f9696e59281a5b984a053e17f9089a80aa08b296d90e81a5b843a047989a558578479503fb0eca758050c125560edb6580402e59481019d19d58bc1802b18d59ed9e0ec035e25e5a5b943a048d8062a66862166966a67262c67367462d4f02ab3b9782a99ad8cd9e579129d9d9f0a067753667867a2f73315b84225f62a01743362af3fa23a066214ed9b098ced88f4b848d58f49903b6d4e010d8e91cd1b8ed06932f6196811440189d99599999d6a99b59a0ae51b32f61d6811a10cb521806d7610a810188d98998d9ad8959b19b58996d0ec97a570a36646724ae0635ae5bd601e4e9e9cee4ac152e1b70793b307a3ed1b3caedb8a046d06d43b29ce011b64e6a7cb96a050819b43b7296013c8a08a5d6a1ce81a5c873a06972d8e81538b63d92b069fb6da810730fea7580579fabf72281fdcb9090772fe52c1421b90b061f2d0a81064217640a06192e42c1)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x1019f9af19fdaf5af9b99a81b9dba1a843f90b46818b9a99afda9daa1bb5ba5ba83d1bad8e16a83d50bc3d90b88e48bc1802c92f18a3b65042412bc1751a016c2e51354bc534638876941b045b05d58803d53e4036d04c116d623007631004c2a42e42a507e2e5a5b963a041bcab04d5aec4dd6a84a98a94908ac1e41ad1e81ecffdcb9490614ed06c1631940b043ce0ee486816e30780053102042a14420185b621a072db64ac10765ae07b0fea738041e01dc1d8066f6ad6ae6af6b76b86726280ef5266b04daec2903941adc57b164a53b42b0401cc850146b5f40cb9658072e750ac15f067c0dab55f17f13d87f48a13dc4a42a14c6011006696a76b10e95f90bf00ba863047537621a042a1886010a531080618a502c1317620a0406aa6ab12053b962a059b5d962a04063f67d66067e67f6a76616a86623ee0730bf6676a06686696ae5f94bc0740b53e350266a0cc1346655e76746722225b620bd15c02cda84cdcbfd0ccc904185b97897d1a90063e67c67d67e6a66606a76613654cfb42f99fd99dab72f6596810720b36aa3e164a569132670220209a0656e67f2762bb0cb54380432b21a63682e142c27652d7650a8160af06d9281566c4a5 0x101b81b85c81ca1b89ca5ca9b8d2a9ab18f035ec66b72d6e86ea3b6115d47315d9bad2ed4fdbd4994563e6ee6397253ab23420901afdbf5b81bfdc9db85ca1ca5b8926e66e76e94b666363c4b963b421650b04ed3b659424124ec9ba14f1aedbc82a9bc1d6e59281197a002ea1c415700fcba88044c15c18ac8b9afd995a63a6396386e86ea6ffb8d753a04e935d7992c101addbd5ae1bd9bddbfdae5c81c84a6be6bf6f86e14ae63b6e94b16e83ad007532505b994ea58a8153462f7226ba6e10750adcbd975a04025d80c1625521760b042b81e006b16b26f06f16f96b36fa6fb6b42fb2bc6b746051ae5aed9ad4905b191616fd5bd2ec85b963a04988032e95012e70ab14036591415ff6b32e42b70742bf33f09a856fd5ace3d8b806ad6af1b61fa52c162c3406ab6e96ac6ea6eb6ad6f46f54e93bb661da416b26b42f220b80aec95bbcbfd98a059f3b61d824162824aeb61f992c162362b62dd96fe4b07f90842410b40f6d87e42b0406a46e36a56ec6ed16c6ab6ad62717217301a89a91badbb0ae76e1d82416210a87428054f58982bc3c6e1f50ac1) (cond (Nat.blt j 19) 0x101cedd95d99d9dc8079bfb658a4139c9461cdb48284c5c841e99b406fb7396f26fc73b7636fd7647656fe6a67683589c1c9c8dc91c95aa0467f06e5396a53634f936436c36e1b472c22e6a14c8c1b89addb99aa5bd47c0b1ec6a30a85218051401c9bb41d761790ac107501be1cd9be5ce1d81be9d85d89bed389b90a7656a506f7207217223ee873962b0418c01d0c8c13676bd57500a743406eb661681a7b964a0614e58ac16aeb7d853a059b5455bf0799c98ad02ef617992c119b8c06f072f7376f17387396f26f76f90726b57d106d67973c111fdbb424b948f9536dbe82f15b9c91c899a406ee72c6e56ef72e6f07377385a56f66f867219ae59f1ba06fc2ed9919c15b5a3e417fdba76490406ec72a6e36ed72c7346ee7357366ef5f839bcdbd1bd5bd97e96845894a81a99d8cacfc53a4cd19dd9e5a917f5a98c8d4fc5f1366906c1a70cb853806e1750ac166a6692d9b99b59c365b952c16b46776e31ba4e46713f426e1bd008521207b65d5241b75d42b05cac32e086013b0cbfd97a05f060d75e42b0765b90ac15782802e0c901 0x101cc5dc1dc5de5ccdde9cd018cd7727a04a91b16e24b53a31661a71712e64b93b4a75b94b058f050b11a11305ed1226fc4fb13245baa18ee4ac114a204d84dd6d89c59b04e04e44e84ec4f04f4072e76c76d76e77673077777873156c6b806029af9dbdcdddf4dd9b914b06b8898dfdde5de858c691dec4918e88c4ba42d879ad0f50ac16e53716e74b30ca8758043aa1d6011e8376a75b43b047bc799b9545cc82811e733c76b76d6ba2bb1290fb12ba7c863a042c42d82dc2fa16e486817750b7a7cb63a044b44b96b44bc9a04c198c07636fc72676576d72776e76f7285dcb5cb9cbc91c36b032f6b82604fc6b332a4ff6ff3fb3cdd8ddcea040a698743290504fd4949c07616fa76376b72576d7260761ec15572c5616ad3626ae77032d36d6b636b5213676b13746fd08da8db0db8da14986f0072272376276a72476b76c72562e72a72b72c1784fd4ff1402a1ccc16e90ccac8f0c998bdd94ce0c355d1aec01d90d013766ec4f93948c06f672073f76776876972244372772976c15bb13f21ea58e813715714a36b8)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x407757b37b57bd7777be7bf7787733e60a70712df915cc7d5c993e58ecfd8db1f8987b97e332c3fa7bb5652f96da2f0b8d954a04bf4d95d81ce150a811ee17652c10630a8a7cb85a056f214f64ac100ca732045c31fb6168167460076d7ab76477000a753404e6fc3bd3f33f44e851481d90076b7a97627aa7ab7b376d7b47b576e07d0676fb7ac7747ba1371eb7b71a07b83753b53766fe6f92a6370377793bdc13913a73753b3e13652f30681617216313ec7b97bb13b32113c3a4a5b743a072df652c134fc13856b4f38fc4b91394b8432e1ca013f20087321049ed543e75cb83a06972e0e811f81a7193e07d94c0fbb2bb6de81c76d92b055fbb3f6de810ec765804076077e73776177f7a07a87627a97aa763214e94a86812f1eb05d5eb5bc1da1e85da5da8329d4e015363b51752284675f76f04f30cb874804ea0da5bc5d90f8d112e7715ba52e2f42632e26243bf7ac084f44fc86641a11fd01cf5dedcd1df1df5e95cfde99d80eb8ec196ed77e7ac6f01bd3764e16eb1727aa38d5a17a1db8f94b04036e10c12b6758643a04f892d89b8ac90c45a7cb86a045bc7e05f00329d48112aecfdbaa049f4072d7394e90a76518069f2e0e81b83d92b05960c8681 0x407ab7e97ea7eb7f37ad7f04390a71eb7ec76022b73c1e07f80f17bc7bd7772ba537722094d8c986a1ccc69c69007ea5340ed8658050d90d10e007a87e677f7e77e87f07aa7f27ab42b0ba0a4783b6e12017377e87b0227738112986f1fd10ad0b15dce84bf4fe16953d53d9cee10a8166c4274f71fa7f44234e03fa73b1e837a7661e71ea3210ed875805fadfa94b9d98dd9ccdee10f14e58d15a5aac7a0bf407a47e277b7e37e47ec7a67ed7ee0a069f95eb5fcc891cd4dd14a128c6e5fc43a819dfa1b850a5fa95d14a4df902fa669ee50e8117073966942437a7f133a4f70a00af529a7b954a04dcdcc2996e52c157976d0663f720036e194162620cfa9ed90e8133500db643046c4ce16a9099db54e190a8152f0b333d3019c32150a012e9c8ed65a04077a7b87b97e24f606272a52e5a6a7b653a0432994e015fecaedb6a04ce0037299414bc4ba4bb) (cond (Nat.blt j 23) 0x101ef9ed5ff418267e00609c18287e11bf23e5ea3706227697e7060b418291f32345626ea70dccde4df9dd0de9a90182c060b86f50c1e991841d0ed4329d0a0176037a3747ee53162570eb9dad5ccdf9b90dfc2a150e013a13a001eec1823060910a48ec182a56d4ba1f023153f0636e766137b0650646c07ba7b17f97fa06089ef0182306091ef43b02d81c0c5dfedf8c182923a507e97f9d954f92e48c0d84dbcba9b98ed1dc0d89a810ecec59dc18283717a6060a94b9cf54c94fd0ad0b1dd01bc8ae1ed90a8136f1ec1eb7b1a7c653a046e87f8ea5d987dd863e4fe4260ea6538048c43faa1e01eafdc6a0402d950c1cb5d94b053e86f86fd8f2d4a811bf521b90b058b5972d0a8101ebdfb5e99fb9fbdfddec5fe5ec83842ac195cfdfc1ee08bdfc4fa0c843b6e92011e32247fb0f4ba4210904598b8cae4cf0cf90b50bd0c04b90c867a556156246457d3a746a7e27e03e73233fe5ab67342e7fb1a54e7208854d90a90e437f30f8246a001d484c13271a81a9 0x407fd060ec183c060f418650619818670608196b4061b1a9df9418336b5753b92b057e8cb49cc881dd402a1d5810a85308054dc842813306780609cb060c28ee50a8157c6a60096215072b65d6812e8f2dca81b72d91b05d905e54dd8428100961030407f17e8060c01831060e5fcc183a060edfd0d0094215049c018317f9060fd9e818260edba3804994183c06099bedaa01820060f58dc183f6676687a86a17e743da3b652a047c17bc9a32e7552c10edca3805ad9cb568f72d95241dcb9549068f2d8a814f2a3b952a06d8b506c1529410a0589407e50608def0182406094182d7e7060b8182f7e877506099fb818342e70f70e107b1099588ddbc7e88ec18325e36f16242e842d2bd4243b34e44384362be3b177307a0631b277e57c06d57d539a7b953a04b88f8d980ba4f88b8d0c8e06d23e06e3ce915daa32e5a8116c3d7bcb8cc01f8818207b906084182a7e4060ac182c7e50f40be0787eb060c4989598182d1f7238060bdbb94257b8df4df9bfdf70dd1898888da4bc8ef1de1aa01830060c94e8dfd0ccda93bd9fc64633b94347ae3795360612333b37702212881f41b50653a0db6f94b04dec41e10ab0ca853804cb6a17652c1065064))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x100183d061ec187c061f418a5060fc18a60629c18600792bd5d5a8187e062b01825061cc1bc9c8acc18aa0ea742805781da0194ad1c8818aa062b08ec7b69f215281a7cb54a05215cf42e7f72e5641fecb95904989dd403b2e101735001836061d41876061f8187f2b6061dcab1d88ab8d3c981cd1dcc0060d41873060b01874061d4187d060dc187e061fc18380716296f27617e5061d8183e6bf7fd061ad3e8bf9cad50ee4ac15e85ac0a8754804acdf91cac3b6d520153a060a978caa9aa819099d9d48cb2db656c1008753005aa68ed50a8122e6740670ed853804995cc5dd5df8fb52d91b055888d68f2d4a81a3c852a046f372fe56c100feca4048cfb23e56c176572600182706195ff818660619c186f060a41870061c4182a0637b12a7060b9edc1868060c018766b17ef060f5af9923c27d061d018336bf4e8060f907337bc6656b50032102058916dc9f9afc186d061d0187666d225862941b053b818677367b66b03b72253e22260eca538049ec8060d59b19f19f4a8545b867e7fc5c8998959865941b05b986b176ed764a3c862a056e586b7219524122b1b2229b62d91b05dc170095103060ee54681 0x40061c418af061a018b0062c418b9061cc18ba062ec18740ad2f106b0608418b2061e818e06fb060e418a7062f028ca98b9c18be5f562577d07a061a418a26227373a4062fc18e12702a70eda738054c40369d9410609018b4104c49c29d6e4ac126e6e77ff6e877f5780a14a757a113cd5ee10a546c10b17651485e07fb6f35ae0f70f600186c062a81863062ac18ac062d0186e062d418b6061bc2a0bb0199ff018ad061d418bb6f6062881f8a84b8818b95f062077807506191cc99b418ba0a1062f0a89c914b495351344a53bea3b842a05480afe18a546c1762cb8d95b04036dd941b75d92b05b81b855c41e95cd76ed4ec57407f7f50685ba7b7a7b854a0579029d0820100186406288183b0619418a30629018ac0619818ad062b818670a02e479fd0186c06294186d061b818b36ee061e81d89e4ae818b1062997a17e1dc1dd41b55b0183c060f418750a87308057d1fd0fe1ca41d1991a9898c18b10786a8062cc9e5aedbedaf1af55b41d95bc01d0c0812a17f07a35b52643a8ed90a813f70793852690627b1009410305e9c1d904201276b64d51b0418207366ff720721) (cond (Nat.blt j 27) 0x10018a50638c187c0629818e40639418ed0629c18ee063bc18a80e172b060d418ad0639818af063d1cbc186d062ec2e18a58e5bfc2b96b4187d061f96b1bf9dac187f32554ae8bec18f25f37b1063cd7d818b6063d5bf4aed86e9566062e11b8183a063a98817f01950edc9c00629018e2061ec18e30639018ec0629818ed063b818a70e0277060d018e5063cdcb8186c062e8ad8a8c187c2ba00db96704036e99c10edb648054f0aa510b32f72325ef5f95627ad5f26e5062c91a8ed05a52e9900b76470402e1d0015ac0ea75380418d165bdd7c5be0182ca3c652a056f978c39c3a40061f018ba061cc18e4061f818e506398187f0b813e0639c2b8ac4bc818e9060b018a5063adc981864062c9ea18818c17a818ad0a5061d17b4ebdd8818ea063b17d0f27b2b26e06f527d12e0ca730804c7334646f5355916942b969d6a02fe9ee192815f169ca6e5764ac1873910b05fa218b646c10f608485deddf45844816e018255ea48577a001876062d0186d062f81878062fc18e0061e42c9bf018e10a82ab2ec0638c187f06395c8018ac0609018ad7a217b5fa5e977907f73c0639018e67af2a85a0061b968968c036e198100edca0059d42e0fdb8f95b044f5de56a7b63e56c12b5 0x10018e0063f818ff064801928063881929064a818e30fc536210a04186f06480192e769063d53e198d9cc18f65a80e85b57a533f064b41926726063c99a03b6dd20117b0600bb56307463963507e536420a051cd8ec182d0be0670f56790f20018fa0649018be062fc3e1fb4192046e33c0b659d9818f23ef064a418ff6380ecb878057b45ac716f064804f18b818ee063b59919a05e36e3e5ac12d9fdef3b2fe5ac117875cb64a055980063fc18b9064801921062e83cccdc2c41926061fc18ed0e9064918ec381df419250649d8bdbeee3659681165062c45900062d418f3063fc18b80f11eb165061f429829d4c2011be1b90619418f83e7538210a057d818232c0063c018a9062cc18f1063c818fa062d018fb063f018b50ee5686673320ac6f6062e818f3062f01921063a018f41330e42e7063fd8d818bd1f80bb00ca87405ddd98c18ff0e67eaa3cb82a069ed952810765408068ee1ca811705ba06900a74240429c84201005420105da9feae0b646c100872130400629c18e5061f818e60639c18ef062a418f0063c418aa0e33270a1060dc18e8062c018f6731061bc18bd063c82e4af0bf418f462b63b7b30b0062e1db4ee818f5063dca9985d7d97fdbac187f317d592bd6a873f0bc5f847016f4e07772fe62c17830818345ad5f97205b00b95b207652b5b30be0a77f6624062061)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x40063d818ed064f818f8064fc1960063e44c9ecc18fa0629dffde842dc183d0b832d062e1fb9fb12a5ee1ee42e5edc0063d4193d063dc193e064fc18f8131063e41821064acdd449c4a0182f189d9884757874b653a0475c48418647b40018f3063a8193b063d4193d063d84bc1834876b92b0418f60628c18fb77c064a1ea96dcdc85b210ee4ac13230bf1233672e4060aea2d952817681232715fc0a84308055c90dd482817ae060f83bc3ed1743b62b040064ac192c064d018ee064d818ef1280639ddc8192d063d5fd419220fff96521905a85b8c18ff0bd6682fe652951b05f89a8c3fc4e372fe5ac147f47c726060e42f97f82f42fe9fb6d681a8edb5a044b09e12b0bc40063981924064941926064b8192f063a4488180d983801927063bc18fc0f82fb33c438064a1fc95f429001d4c08157a57b5ac1dae5698187a339064a99b818f967b5bd0018e406488192306490192c06398192d064b818e712078d902f8187406494193376e062b018fa0f62f933a064c59a1ce194a817ef0ec063d1ea41931064cd8ecfd8192a72a48d2019255aa5ac57a4fc4056b75a4061e019281018be5bb197a98d918d8e81a8a9c6801957c01fd6f618a442c1060c81b002e150010be67d0f60b60b50b0 0x400649019620658c196c065b419271603a409eb8193a37a065a84c018301391f956b4e032406185ba5198182b001923065ac1925065b0196d064984fce8c3f419727ad063ac1939135379065c1a9c182f0c1f44b1fa41971065ccbd802e194813341a357076637c67a37a001921065a41923065a8196b064904f41ece843ec1970063a41937133336377065b9a94182d12a7e7065bc19711c47a7065b0c80c886cc78cbb818fc1340b25b8a7d865a042cc7c5de5dad66bf0818b16783206b100193e064fc1967064841968065a4192213b76337f0f906580196e7a9064d44c4196c06585a8c18301287e5065b41981a48d47a46c018251b20018fe064f01966064801967065a0192113a37e0f8065b418e6064d04c0cccdd0196b6a2060a849df90196c065b8bf5acc3729ce016af6ae0ca8748058a5a160060d41b80063ec18f2064e8193b0658c18fd065901965063f84dc1d4dec3d4193c06490196a0638c1824064c44b4cc0dc4196867f0609c490192c7e1065a4196b2fa06b60dcc4b02e43b16060b002e1d8c1062ad2bdd8818af7a56a277225dcdec9cf45d1cfc3b4a3dabdab04bc498183b21f906060cd8918982e5edc5061a83eed97646c17bc131cb6d54b043a3b65442414aa7ed) (cond (Nat.blt j 31) 0x100197f0658819a1066a41963066a819ab065905f4d24ad0193b065a5894196a065ac1929065dd8bdce0197373b637065b98d8197826b064fc197962b061ca9ee58a8132d065e419330b6065d39950ca41543610b0761f996c1ed9610906cf61ca81872961b040064e41977064e8197906684193b0668819a3064f05d450658019610658819637e3064841862065bc8f9088193d06594a958b9fbc197006591ee019377eea5b962a04c94187b3fe16a0659b6ea1da410659c1968065a4196b064dbd950c641001935065cc192c065d01975065f41937065f8197f064e05c41976064f9efc196b3b512f4cc1670668818e53211a806684da98f4197b27b1236e9065e519c032e6101065d91957f456ab1dbf9ca17e480bb0735f56eedcb91090418a3063a290ae46c10bc00a74260429dbb44f85984f40064c0196e065bc1970064c8193316c065c5ee81966062cdfe55956e5eb98f52ca8edd0a811e700192e065b01976064c1be018be064ddc89a957ce96e192810b46270a54308043a18e50dd8828163700192a065a01969065a81972064b01973065d0192d1663aa124201931065ac19337b4060cccfc1977065c11062fc18bb065e4e82e9d4ca4162e7b44bb6ad060d43dc4bd2f52f818ac6f36fd5ee16e2f37ef85b974a05ad41976065e04b53950e44bf6dfe5ac112f73a104d01877764743910b058c98cd4dd08281 (cond (Nat.blt j 32) 0x40065e419b7065e819b9065ec19e20678c6d419419a10668ddcc1831770060c0bb01923001978066d81979066e019e0065e819e106788197b1b40640602ef0668019e50668419a20608819b0662065fd8f1998bc0196b0819222eb76f77276c66e63d2e41bd7f72a5063f019a84c185bec19a6062ec40c698774aa45180065dc19b5065e019b7066fc19790678019e1065e86cc18df060b8197e2ee065fd8ec19e40668019a106085994182f63c66d1bc2e30669dfd9206694a90181beb65ff9ac1062e7b61d86411a36a14a586c1b3d852a04a93f9908641063d418ea001971066bc1968065c819b1066e41973066e819bb065d06b5d6418ff2e8065e58d419be065ec187a0669d8fc197ced965190765bb56c1427651a041931674064d94ec183167c5f2060999901824066941823638ba8d54b041dd7c99889dc484196b061f8b9419600a8420804dd96fe5b07f95082410e0d87e54b061ca546c13800659c19a5065a019a7066bc1969066c019b1065a868d33c1961065bd8ac1970065c5fc4192f065f58d47063c5ff9ffd8f4acd8f0197e27106594197f631061e0800a53020419390bc064fcccc1973065fc5065ebb61d5241065dcbed96419061ca506c17a32e70019a0066a819ac065945f8e29898196b6301051c6209 0x40065f81975065fc19be0679819a00679c19e8066846e81a819860c19a6064a419eb066a018a7674064b019a93818343d0060cd1065841a0bfee1f552c100197c065f419bc0679019e506798197f1b80680641019ba066ec19a40649c19e90669818a5672060c81831066065d82066f419a506099dc0bccba1f911c53b96cdfec19ad16a2a9063fd984aac18f71e12b236600197b066e4197c066ec19e30679019e5065f86dc19c18c3065d4bc819a3067a019a50609418a46712e7060c5fe818302a80654702aa5402e1d501066ac5a0ac019b0066c43))))))

theorem ok : empty (outer blk 33 500 34 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 500 34 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hmem
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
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
    · revert p12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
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
