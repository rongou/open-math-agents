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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,true)],[(2526,false),(567,false)],[(2526,false)],[(291,false)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004b84bc4e04e44e84ec4f029d4ca0113213d13e13f06806b0ee06c0a75428049342a1d0e01141ce1dae52c1875b94b042942a1d4a010049c4a04c04c42804c84cc4d04d40261d14100a7650044a83c44d429c4d84dc1943981a8025d91c100d964504036e10c100b8741065d0c8641b87d96b072df652c100754360432e1d601758643a041e21d650ec1b86d94b0432dd4a01f943219042eedd7652c10098653042e83b4025d94010ca652807b63e52c10f52c01950d81865d94b072bb61a810eca758069f2e1a810a765280400ec0f40f70f80ed0f900a7654069ee596810765328040261cd410f80edb96807b6594e410098436040150c84100db943042de610c86410765428069ee50e8187b943a043fb6ea010cb843804329cca010a73208043b6e1e01a7cb85a06e3650e81b85d94b0432e0ca01328541a060ca442c1965410907fb644241328410a06e13646c1002e02e42e82ec2c02f0c85902c10bd0be0bf0a963280790c84241d96e43b0400a90aa0b20b3000004f042cc2d0000027c10b40a90b500765220549d906819875219061da506c1752941b0594a506c10a6ed98769042c03b72ea010b00043217042c3b65d9241bad875a072f65d6810a9653806eb659681bad985a0402a5d941876d94b07b61d9241532641b0614a506c100a975207b650c6410cba758061da50ec1dba76490402a1d8c10a763280429d8420100a8756058ca506c1ed96109042a14ca0185b963a054ae586810cb8528043f2d4a01060fed964907b67d92c10a9643807d90c864101e7c32e1960126619486410cb652804032e190101968190195b067832951b061ca546c19876219040261d94106600a83220429c842010098643050ca546c10cba32804029d8901d96e54b06eb650e81ba7d96b07b67d52c100cba74043fb6de010cb72180618a546c10cb862806df618a81cbfed8a0761b952c100000003c1000001f04000033c1365d4c8641532761b040261d8c1bad975a07b65d86410000000bc1000003f04000017c1000007f0400002bc100000df041d950e010cba9880400001bc100ba96306590c864175a964a04025951410875438061ea59681 0x401ea1eb1f31631f51f61f71f81770ca7538043a9d4e011790e41b416a1230a765380402994c810fa1250791bb64029d4d8100cba8405812800ba8630580cb75380428a9dae52c1327641a0449c32dcca01187b9cb65d94b06619502410e80cb653804c85502c17c1e06a46006e86ec4cc7947986f07a04f07ac3e950c84241601983f869c5dcb876905c00b872205cad906811a060d007846dc78d6b7d943a04797b65442411a3006c86cc4ac6f46f84b06fc6d078018858c32ea1a011b617d1331e20ec06506b9864109045fe61908641062a7edb6a042af2df65ac10ae0cb74380428a192546c1fed951904036e54c1076420804010840410f541080661d5064107a0a7543804389950c8641954321904014c84c10b1b7d954a06db65528187b954a043ede0edb728043b6dce010cb64380402e1cc8100a7524072db656c1987321904595cad946810bd9865109050c9442c1005cc5d05f05f45f86806854dd90a811751a21a49876419041f83f83e0017017117917b17c17e0cb765804680599600ba7630448029d90e011220e1987640904016b16c0e417617717816d1790edb848042c83fb6e20100dba8506a1ee5ac116c1330e91780a200b8641043b6e9e011340a4cb6d94b041f29d6e52c1060a86b94b0418c2a194e010a8652804192594c86410075324041d4c82010075320042a1cca0107e9432109050ca442c10752108042a0036e44c1652b91b069f2d9681c86d94b043b2196010ca865807b3f6e281caedb8a043fb29e01) (cond (Nat.blt j 3) 0x1008d88dc8fc98098498898c99099899c9a05c4036ea44117400da94304188400765440438c4aa1daa52c10b01bf17a1e91b97c4fc5f50491008c48c88e88ec8f08f46ac8f88cc8fc394789f0b12361fd26126226316c1f212f12e0612261321710edba58043b6ea2011731740e91251e6ba532190661d08641069248c08c449c4e83b6e1601174361dae46c1443d7fb65524117a0a200b98500480b8642910b042a14c201537420a04022522622f230231232227233642946f08a88d48d88dc5806886bc5902a5d4e01009875706614c86410cb8538042a4d07f0690a00a96548047b870e61670ad105a032e1ca01b8d954a047a01b0022622922a1ff22b87b964a041fc4fc0259504122c1360731eb22a0690a8007e87ec88c89889c7f08a0290c9d946811340cb873807b65946410096513041e43e01b82b81b402212220720a85438044bc4fc4cc4f03b001f31f41fd16c1fe1ff16d220221401cc6907e06fc88c5d48908942b5ccb8d94b046cc3bc026191c10ef0f2131cb8d96b069ee10e810b8643804c06007c0a87538045a81d46101f5e0a10a01e206113131cf543219041a41a03dcc9504281070132072075 0x100ad8ae0ae489cae8abcaeffb650e410cba72804184b2e00e530af0798af8a80010c81411711721e9481f09e07e8184d1fc307e490e80043101047e8d1f5b64d91b06e0f646c1a8b643a042a0c420100a90ab4ab87f4abcac07f8ac4a98ac83942dd906012b213d2b32252b42b51be1695c019504c12291e1658965421904ad8ad111c7b068c2a150a011ed0a200a8656047adca1506810bc1e800db865045903809ac388029cc9011395c027b27c2a42a51f42a62a72a827d2a90edb868047884cc2d0aa44d0490aa87f0aacab06d43b6e9a012201b840f2ae586f132ac1391a316187b643a044dc7a04d4ca1906811610bc432b91b042e43a55603a9cca015990ea8328057a8cb43a058dcbf94b05971b009c49c89e89ec7a89f09f49f89cc9fc1d8c82011b70aa27523c2a01f22a12a21ab98632190448801d0c8c11f81f51ad00ba767042a5d0e01ed9654904a82996e52c10098747048f89f032994e010ea65380469d9a7b643a041e048048c1d42ac32e18e010a8865b94b043b6d8e01caedb6a044898cae46c10eca87806a3b6da81ca8d96b043faa1e010edca78069f2e5a81a7c653a07f72e4641c65d94b07abf71a81)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x402e62ee2f12f22e72f316f0ed2200ee0f016813c13d00b90b94bb48f4bbcbc08f8bc4b98bc8bcc698788584ba4ac0998bd47fc1907843d088c7948901ec6e88a41d50820107c07d201d01d41fc28068c716d0ec1e53432a1ce0100a8734043aa1ce010a30a83208042842904886ac5f20ed90a81242dc6a08b802e62e72362e82e92ea2eb22406e0f72ed23f2ee2ef2642f22f007817a12212007c07f07e0a10a00a20a307b07d0a50a70a60a400af0b948d4b9cba0ba4af8ba85f832ea1e012ea1380075434048f0bac7d43d01c0bbe9edd96810076536047dcbac1b01bc1c4b0edb83805e1ff0741ae177107845fc89c68418a0cae46c14c6085f1f3c4a41d41e01881dc1e818c1e41901ec1941f42801fc02e30c422400ad0b80b84ad8b887dc1a87bc5e86d8c9d5068116b222327410a061d2e46c117b221654910b04c9d5028100ab8abcadc89cae4ae88a0aecac0af07e43a0190e2e32302bf1e93ca8c6c0b847b560a00b70b00651e8138403b120f10f316b0694c21f81fa1fb1fc1fd1fe1ff220 0x100d94d98dbcdc0dc8dcdccaa46c136937437628bb802a5cc81732910b04036a36c3630643701671380c29c7eaea3656c12ab16d00cfcda0da4da8dacd84db4bccdb88f4dbcdc0cd0dc8032e9c810ecba7805326722422500f9645076ea442412ab432a91b041894532a91b05968b84029950411fa0cba648061e990e8100dba6504021cc9011770872108045e3b2fe5ac122472a541a0432950e0127f065321bad643a07b5be52c1caed65a05953646c100caccd4cd8cdcce0cb4bfd722933b33c2662fcba9d43b043d8010c80c100a9430043d5059761915dba4d91b049dc4814e990a811872ae32a540a041d8032f332dba4109054ca906c10cba53806e97652c12a832a541a049b802fe32832932a32b32032c32e32f2390ea17d1ab0eb00a95400432e95201dba5109050ca946c10cba43806eb65528116600ed95507fb6542412e62bf2ea00d943204b98b8aea350ec16a1ea50e810c87328061f2e9a81ba6d94b04ca990681fed510905906542c132a410a06e93546c100ba8bacbccbd8bdcbb0be0889207e1e82212ef2b62fb2251f72bf1e70fa2290e82ed0bc22e1eb22a1a80e94c6908bc3a8780713216908606f2311b02b80ee2320ec2b41610ed00ba4ba8bc8bccbd0bd498cbd8bacbdcbb8be4be89b0bec8909cc1f82848a43ec029d0d0122aa7b964a049dcadc7943b44f829d9520113e0e92bb22e0b81691a01bc) (cond (Nat.blt j 7) 0x403e73e82f62fa1782003bb3e43e53343e73e82640773ea3ec20280ded23f12b840d883ac2e821d4c20100a643205ce990a810bf1b0dba4219054e90828100ed0efcf80cb8f84ed8f88fa49d802a1cc813e43e61b926d1f0686a84cd473a542a042cc2c87b6e9b656c1143847d87d130ec87380403af3b03b83b93283ba3bb3bc3bd23907a26937b3bf3e03e12ea1620e01ff16117b37087a963a04032e99010cba6380432e996010bb1782a9632a91b0402a594810edc878054fdba91907fb6a46412681eba87d96b05300eda840530ed863804037219c150884ec6196a52c11e40c865380723b6da810fec87807b3f6da811660ec65380403a53a63a82343ab3ad2a333c2c9e4c00de8dece8ce90bcce94e98e9cea0dc88c8af8594dfcd98ea8bf0eaceb00372e1c132333a3282762770b017737c27a27bc87d96b04dbc3b832e9ce010fcba78045d42fc5fc321d0e011b41751ff2881b7237126b7d963a04b1e1126632951b04912fdba951904a27a3a10a86438047c2ea365ac187a954a042d4036e36f37737837937a37b37c289b0dccdf8dfce804846c0be078cc009873704d365b7d965a046e48bba50c8641b7d653a0423791e91f71b600dd43fb6da011ab1adcbfed6a07597a52c1 0x403f33f43fd3fe3ff4204213243bf42342442530ed088cccfe61952410bbecbf98b0432990e012e23220f23e1bad843a04f8cbf8be403ee3ef3f73f83673f93fa3fb3fc2aa1e033226e1b920fccee8ff8dc0ffd080ca44d8aa0c948dc7f4ebccb47f8bacbb0cb8bbc7fc98888088462633b3145cc8c0cd45e898443fd2ff2321c8c69fb61a812332233b33bb23e2aa23827123ab7d843a04bd8bec03eb3ec3643f63f73ed3f93b736d3fc23423326a2783b927723726f2353b526227626d27427100fa8facfccfd4fd8fdcfb0fe09d07c8c84ed8fed827107426fa7b865a04c84a9cef8cb44de619506413f72671f323f26900f9cfa0fc0fc4fc8fccfd0fa4fd46c8fb0eccfdcfe0fe4c886ccdc4ea06d0dd8b90794fa8ba079879c1b83f8ef84f41c41c8a8c8982944c01e85e05e468c1b44b46d8018c84c1607bc21cc82011ed732961b0402588441009651107fb6486412382390764308041f4298718fbc8fc3903a43943a2e9764ac143a520a0594a442c143a652a04c0ec23f068))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x1011811851a91ad1b11b51891b90e1f46547047147247330d38fa90ac91a606968af91d56a8b965a04ba49b001d4c8411f185b964a04cd87c941f52ba37d3ec37506723b4340e816527fbad964a04d853962b048eedf614e81437d85e64b04043846246346446543a4663ec2f24302f05d1a11a51a89d432ea0e010fcba88051a7990c8641432621b050c9946c134ac51a10ed1a8f90ac0ce10a1d6e59281db8761907b658864143426fcbfed7a075d7992c1b8d753a04de60ea58a81010b10d90e10e41e42d4d8caa21d6592c123e42942e12adba7619054e9d8a81010c10c4e810c90cd0d10a50d45882dd952014363a8437438227230b7d964a04fe89e432e9d201279a74321904042242342b42c37b42d42e42f43054a8909cfb90c8e910cd0d0eb0f8c8c8bfcc80d88c8c7b4ce4ec4fdc881094394fe45e02b03982b49dc9843802d9c23f26b2312332bc0b32c02e1d481308d002a1c88106e37d2aa26276a843a047f801d9498100a8530043f4e94afcaf43f853f53fa26a0b3d86e94b06df618e811ad1ac0b20b342a2a895432090499803f93fa4224233724244254263fb4272363e542937b42a42b07fba8d94b0489cee48ac8a0ce002a10c81a8b843a043f8442523ee543219048a81d8842013bc26b2730fd 0x404a54a63fe4b04b14b24a74b33254aa4714274b63e0682e03b6e92012753602763e84b707107233efed97690696e59281706f11b6e90c864100a743604d2fe4b50623b82ad0642750a5430804bf01b81d83b6dd6013772b20613284a14a242406e2a700976130530792ae0cb543806d76592810edb538054edd8a8153b862a054cae46c12eb3612ec3e7437620a0618a442c1011d11d51f51f8fb51fd2812851d9288ed528c6e9181290fd9295298ec89d4cd89f822273bb36a32136f2793b43bc3cee4a94ac8cd0c80047347447c47d3ec47e47f4a04a12fd3b41b943f4a33f54a44a53b127433506e40b9ce811d8a9cfc022bc2a42b13334382fa10ba01bcbe0047247347b47e47f4744a02fc4a33ad27b37432a279368432761b050dd94a8126633a3e03270b4b843219050dd482810a8430804046c46d47647747847946e47a291f11f51f8e9c8e08e4dfed9619041a91f9865043617313243a762a044c10fcfec2a42a02aa990c86410662e013300a9740041982e0880ea01caa2e592812a41ad3acb8d964a04eb89ac21d0c2010aa46d2e30096540049945a02a029c5a4298046d46e46f470471473474475432961b04caa58681435432) (cond (Nat.blt j 11) 0x1013b93bd3e13e53e91a13ed3c13f01a954fe4ff47152047e1614a01fcdba9409076ea506414a427d461ea54e81013a93ad3cd3d13d53d91913dd3b13e08c019913244ef4b64fa4fb46d4fc3a317b18747a4bf47420947c4e12601741751f70eb1a817e3aa14b32e12308a989f09ecc8044e5303dccc004e94ea4f54634eb4f74e60654e14b54fa46c191e4cb4488847b32f0f6ed86549043b89e89e4bfbb65042416494e04e30139939d3bd3c10fd3c53c91813cd3a13d0af42c0188d4b24f64684f74f837f00ed94507b650864134e4a4ed43219061da50ac1009542305b4a34224a24a0345c91b8e84c976e1952413260ed862941b052eb2e350ec10b83208054ca502c1bad953a052b12a004ba4bb4e34e44334e54e64e74bc4e800edba404dd4aacff553394e943b4ea4eb3f4373fed940907fb6506414774ad0eda878051e0bad1dd394af11d4025904c12ac46232d2ef43c3684353294303ae009540304be94ca506c1875941b06a3654e81a7b953a0453762f223547e872941b061ee54e81b7d953a04cc4bdc04ac4ad4b54b64254b74b84b94ba3360764784bc42e4be987b96b050c8acd946502c1865941b04da4b9cae8ac8eacc9d442811f21ea832941b0402e60c81 0x1014c94cd4f14f54f92b14fd4d15809e02b81e4a4b35625635640f406f00d9844052e0cc86a41c0026108c14bd3ae1a6dba64190402a5918153a942a048b52d54b3b65906414ed0e60f80f94ee0a84208043f13ad48cce12d0cfc488484ed6615082413ff4625211b536c0f00ee0f10f252732a014c94cd4d14d528d4d94ad4dc2941c14e54e92b14ec1941992e419c880d46a22223153826406913533e00d9544053f823324fb4e90f60149d4a14c14c54c94cd4d14a54d43b13f12e419803fb6d014fe3be52b4f25365375385394fd27c1b01b14283a413233b0054323052bd19828419403550cc136c1310feba7804784bc6ea7952c11b61cb36423026812322f1b31b2b86d54b053a40255058136e68eb4ac4ac8af13f41d904201ed864190449004fd4fe52652752847752a4ff52b07906452252d52f6929cacc43bf3374f21a71bb73a942a051732941b0404fa5235245255264744fc52852f2b03200760613bc52a58cd13bd3c4cf0deb6ea5524140c0b873280489c4d0fe88a0ec0184188bbffb508641063477ba6d42b049d4029948010cba52804cabfb504241dba65490576138ee97506c132a651a04ca944281066)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x1015e15e56916956981950f16a51fd1f4df51b84a05a005775785a25a35a45795a50644751352bd5a85301fd0736d0ecaf85b91f059cdf049d1b405765775a05a15a25a35785a406343042e57b5a65a75a83b30725205ad0875328051e8af36e1d92411641243290cba8280432ea160113ddb8762904246f12f5325a552a52254aac40c057a57b57c57d57257e742b15a16816856882b91c4611691484aaa169d0e810853208050015b95dd5e15e539d5e95bd5ec1891afb659024156442457c57d4ef57e3ad4bfb75d43b053ec5e11c84f11c2e1f50ec1d96e64b054dd906812e61a438f4e447153f13aa7b962a072dff9ac100a7520041cae9750ec100fe64507f90c824182a531a04cd75e43b04c015a15a55a95ad5b15855b4c3f756f57057147852047b6432109044a84ad0c9842c10ffd97e64b044b53d4de616a58a810852108053dee365d681752961b051844aa0aa586810cb821806e35d4a81128014d14f94fd5812b95854d95895915955982c01ecc0c1c46b0fb95ac6a8dc43fd2eccd43f9384ec8656a1c883a942a051fc8cd2ec81224f40ff4f54f33eb532127372126125 0x405bf5e05385ea5eb5395ec5e15ed0ac4b8603ec3f01d02d15857c15895c03f43f94c90a15bcd1ec5710e81b0641e56b445c1f00294c9010a52108054e54d43ddf572570016f16f57994d579d7a17a56f96e42c52e8998fe43fb6d60153c5eb53d5ec5ed475cbfd98a052cf65bf92c1078530d87e43b054f72f61d6810e452c643c54d44a6d761ca810cb5218054c54aa5868156756d56a016cd6d16f94b56d5784fd03c16e15983c801d8c801503b14c15a8c9d8428132a761a05686eb658e815681ec533bad973a0405ad5ae5265b85b95275af5bb07a4710a5320804314c82010fedc58043996ed4b43a14e819d2c43f2e960100a8752056954e6e9f50ec14ee4313e8c5d873a054c805a65b05b14ff5a75b30725692eb5b65283c3843894d438ee1b50ec1b85d43b055808078613d824a84aa0d19c05a25b03d93e3468016856896ad6b16b53ed6b968c1b82f96996c56c94916cc853152b46a4a8528641a051d14bcdf94b82e8c99042810a86328076ea19241015f15f569969d6a16a55f96a81a56856b16b56b92e94994f5f1418261d8424153412b4713a04a0172875942b051bd18d4a614a586c1377) (cond (Nat.blt j 15) 0x1017fd8818a55e18a98ad5e58b18858b43b04ec1d96818bd8c16898c44f56bc3bda53f5e05e15850e34e307407575a963a042ed6bc1d97ec7ab2e3d92c142f5644a7078ed87619046b13c8e017ed7f18955d189989d5d58a17f58a42856d04dcd8403fb71010605ff57b62a57c62b62c1aa1380fecba8043a568d6e93bc4f02f07946cd1886e610a586c1874961b057a0eb32e3992c1bad983a042e8b0b87528041b56960ca586c1a7b842a04cb178029d0420112b1630098413044d87e64b057b019e96e0ca81482dd6a95d16b005665f857256f0fa5d852a841a058017ad7b17d17d57d97dd5957e17b57e42e07884a10a178d7c17ed7f17f41c94a46a95d56b14b13802b86dc02590c415ff5795224b31ac3e85e13602755a45e75c3de96e58e81853961b041c1ca94c6815e01af1805e65e75ef5f15f25605f35e80b35be32c5b25675f75694ff5765221a807b0bb68036618415381d3b12e53f56f0cec9c1788798c3429361b90ec1d85e43b0418edf614a810a85208056e9499042811320fa 0x4066a66b6735e36756765e467766c6781374a76622869d8d97b19ed7b568d49169875a83e15fa47b2fb5ab5fc865943b059f94a99f11f0863e6605fa2f40e26660f0572b7d865a0441a23e016b0ea0eb076310807b618c641019b99c59cc4c97959d95f94b802594d415fc0b86328042816e4066266366e5bc6646704f66735e54f25f25f45f75fa0e417c019859899ad6e99b19b56ed9b998d9bc4b955e96394f96715e36725e467356316e0b9cbd965a055f8a2b800d965204ad4296d7658e812f30cb5428043fb596011e266f0b7532806d7590e81ed642190425e95eb56053e4764f30b25ea62e4ed5ee4e95f10ad1730bb018e18e598598d991998494da432d4ca0107d62f66800a6424051006432504bad3f1d6990e815e56294e84e4b76d94b054a9906814e4224d76e94b04298842015fb0b5210806d75d8a81018b58b98dd6998e18e58e98bd8ec3e81cd3957e58f56bd8f98fd5ac4a42e0dcd4e42a594a010a31270fedb48076d0c86415ab1ec5e43ab0a6307a10e54a17ac7dd78c3b93b81fc02950d011a80a162600b8436047e42d4c820107d16bb5d943a04af0db58e96dc3fae960143a962a04cb2d7660e81e98321906eba612815614335684ab07cd87e94b0454f61b0)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x101a91a95ab57f5abdac17f9ac85c4fe98d4cf59f19c1899ad56f59cd3d9789adce5e50714e767b4e65ad4f133a432931b055a8aa15b01b803a591416e6194c6416660753108059986b14f46b696d90e810b9678cbfe96a06df594a81fe9310904cdb597a4ec1019e99eda8da91a95a997d1aa059d5f1999aa9aad6cd5fd28c032e1d0152352b4bb0674e652d56056166e33f62a10efca88ca8bfd96a10e8132863b2ee4ea5613a975a642a0406776a06a16a26a36a41635206a66a75b1429462463875a94b055e54e14f8d80e98ba4bad8ed94aa46c1019cd9d19f19f59f99fd7b59d5a845806bccb14ad363f6a36a45f65ac1b15af416c588cdaad9750ec15745b329a9da946bc847b5774746365790f953618c8cee0e821ea4ca811a51a6321940b054e57c18da1e994a812e3dba653904067966f67b2fd1a967edb86419046a83a43bd8903b8698066b66c6746766775e567866d6791384a82d9f17b969149569d6a57ed6b1a819f8252f5720e45fc6604ff4fb0bf 0x101ac9acdaedaf18adaf5af9afdb805fdadd9f9b898d1b8d7b57ad1f97c11fcdadaa95a81c835b45b75f34f56e75af4e26e55b35f25f7655d96d9d61d0e81756c4fdd6d0ae958da07f3275653e26a607e66201ac1ac5ae58a5aedaf18a9af5af85f53b41c19f18c9b857a55a8ae4d852fd7b97c5b95381b8d7c0d8195223260b70b808913c1296616a556463b0fa6351bd07901abdac1ae1ae9aedaf45f19edb803f2e8e011263396a2a5b843a05a895d03c17915843c56858e1d6e10e8163122f62907a5b50b76528072fb61e8166fbad865a04cfcab806a86a96b16216b36b46226aa6b61756a0581a13959d18a9ae5785790ac4ce57997a5af52e1aed7a0ce114fa2fe42a3b96620087537054c5a90467c5be53b57b0755ae53933d279077bad765a072f5d96811b206e) (cond (Nat.blt j 19) 0x101bf1bf5c95c99c9dca1ca5bf9ca87a5e06b6e872c72d72e6374624e86bd6b04e952c6f14eb63c3bf4723a66ad3e00c7643805980edd5acd1a762075a943a0439d7f10ca486c16235e142a33966936f4295e30c87528043b21d60100c8752052859c4ba65d92b04b6240ed87580508cee8eecff21f690e815978c3fb1d601c7eda6a07b6be52c101be5be9bedbf06f1bfd8a92ed8b92f036e36e03fd3fe3e96e50e813006ed6f66f76666f86f96fa6ef6fb1ba6fd6fe6ff6286264b94a05f75b45b56ae5fd4ba3b363d0793b4256dd7c4fd51e16c100edb438056d4036e10415fa36b0ed865804ebc50795b50c8652804daced4fe4d88db0da0db719750ec10ec65280406ef6f16f26f41b36f75ff432d91b041c0fd21f2d968187cba5a046803294ca0100a532205ac9ad4ecd7aced0eb8ebcec16cced43ed94f646c101afdb81ba1ba58e1ba9bad8e5bb1b85bb46b15e4ba0dc0e6e46ab6ef6616f06f15f836f6a05ef5315bc4ef5e05ff5b56242e90683e73353ab3f02f05783655be6a30775f05e95a6dbaf94b057b57c15e55ed6f97855c1485a8432d942015a6121865910b059608428106562bb82d91b059ae972e0a8175cb82a05ab43fb296010edc758055a82931db652c1ecfdb7a043b1d9601 0x4072e72f73773973a6a873c1fb6bf56156b6fa73f6676fd5a033753e66e0b73a443f3f13f20b814072d72e72f6f932a640a047864910b059ed094072a72b73373573672c7381f72e853d5676f673b6632e03333bb6f96345f15f263a53a5f367a66a0660b33343a043243b42415beccf18e403e6114133a3fb3fc3395fb63b63a864d91b057a594b646c10f62341e43fb06601c99c9dcd1bc90e15dd0ec072572672e72f73073167f7327277331f2157a45e99a81e5bc5cd5cd9aa1cdd8f81e95893d82b96fcded2e19b18a54ddad85f9ce58b1ce1ad58ad0d95dc2bc2dd4820101c8dc91cb1cb5cb9cbdcc1cc41c826ef7337347355606e45bd53317c6636b45ff6f83795b74345b36ae43541bd0cd5bdd8c98b4072272372b72c72d72e72f7247301ef07172773273373463d4ee6e34ef5ff6231c190014c80815e54676256b56f66b20765208047201f8d83fb64c64100db933053b42a988d8821dae4ec14ae0ea42e37342d1c80cdc893743773785ed34c)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x407647656bd76f77077176677223129b99dd54d58814d9aa17f889dddc4c1a8898003fb65412e22c4ecc1b81a777867b2276381e933233a2e663c2f36391d8f9a8cbe7fa58424112312c87d964a04cf41b96d96d763a59281b5d843a04452b761a04073d73e6b676876976a73f76b22a0dd89afddb9a85be4bf03b6d4a011371262252ba6e201d91cf48a19d0be422f112f67701ce9cedd91d95d99d9dda089dcfdda9daddb19d54999e1b90876d126006542205db9b84998029509015253252fd65a964a04eb50edc890fd0ca986c12ed72b6e76e5dba6109047e57e5da58e58d8025d51c101ccdcd1cf1cf5ab1cf9cfdd81cd5d84881bfdd8dad5d91d959b1bd198d58d4e59cd2455c15895915982894a8fd1bb42b4cf16f42f0f33d3a943b4641dc90d95c9d8f57e9988672866a5e76276be0a82b600dcb77044801f97902a02802a44ebb3f61e81d86f94b0419dbd45d05cc2903b2e9601 0x4077177b6ea77c77d77e77323e5ce7a16f37a36ac5625636b57326b062b7300a41ea1b472872b195999cd9d8dc5688bd16916f821b514077077177a6e977b77c77d77277e00321050400c8404150b73a77e6f077f7a06b272f4e572d4e65bf5ff5e213c5b05af01db5db9dd9dddb99de1de5de9dbddec8e9329bfc7e5dc9df5bbddf9dfdaa14fdac5cb9ab189d9a9cb07999999b9c9198dc9e16e50e8156166e66636c57d2ef57f6c60dba1bdc4e82e06d97f831d8ca0113566e1ed1661901c076a76b6e377577676c7785fa76f7366ec77b5fe7395bb6677292b666b2b4418997f56f8c9d902814b85be7dae6dd3646c101d9dda1dc5b81dc9dcddd1da5dd48d0d11be5db1dddba5de1de5a894e188d4e5aadca1a99885991c981e98b59a06f1aa98f4d9cba96d16a56ed9a97e97edbf17ddbc87a46c661d0424113052b741a04580a) (cond (Nat.blt j 23) 0x101ea9ed9edc1c019d9995f19919c14cdbc96b15954bdbc1de1bcd4b5bd407a97aa7b27b37227b47b57b67ab7b727623506f0667ae7b972b7ba7bb6e457b6ed76a6636a67682226a26aa76076365acd9c59c1be59cd9fdc9031ed67455349452232c0605bc5ba6a357e85b643a0407a77a87b17207b27b37b47a97b52741ea06d0647737b77297b87b96e25785796eb7686e66711296615b77660ba5326642200ea87580432a1d6016e50ad0f95b46aa00b876505a999ed9d58e1adf29f65ac10edca5806972d8a81b92d91b06972d0e8152e876b92b04eae18ae46c1a5c862a06d8b646c15ee3fd0fea75804293abf7228142201de1de5e85e89bc5e8de91e95de9e98279521d91ea1be9ea5ea9acd8a18d15a9af1ce5a899818b18c96a1cddba18ad9c58f9ae19897b1bcc35ba66373d2fb3ad11a9d3c42bd4859f56a56ac1c407777787a07a16f07a27a37a47797a52647541ddf1d8de9dbe5ea1ea5ac95a5aedce1a858fd8c59d169db9d9c19e1add985bc9d4ae46c166c6612f90edb65805bc458d89dc819e02886fda904fd76adb610e81414ad906816300cb632804d1f4 0x101eedef1f91f95cd1f99f9dfa1ef5fa4aa1a802841e1e9dfadcf5fb1fb5bd9bd19ddbfddf1be97adde9bed9ac866f66e62f6e45320086413058ad4c83097a44bdab84ecfc84e807b97ba7e27e57bb2a66fe77d5607a57ea6f21716a172972b01ee1ee5f91f95ee8a95e91fa5bcc5b6192e46c16ff6a172767f6fa7a6864931b04c882e0c802e41f0e875b93b0569d9e19bd9e99ec07b47be72d7bf7e07e17b62a107a07131f91cd9f999c1699be1dd5ae99b9dcdaa19e919179d79426ea01ecded1ef1ef5ef9efdf81ed5f84a801e41c0b77f7e37e47e56ee6ec5a56f777452a67a67b6f266d5e37236726796f367d6b96f80d4ac4d194ee46c1794ad4ed4b5be9c914b9c8d4b1bf807b17b27ba7bb72a7bc7bd7be7b37bf27e07706e7b67e17337e27e36ec6ea53966d5a36f57726e10ed6f067b5686e966b5ef6ae77066f53c67756e6b26b56e76746bb67a720214a9d53557367c6f95750ea872805af83a994a0156e5705725740086522040214c80153a53b53c5770e6a7c652a05dea1cae46c1))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x101fd5d95fddfe1fe4ae5bd02c82a5db9c9dc956f9bf1aa5cadaad6a5ab5adc1e04a76dbe52c14646a101fa9fadfcdfd1d8dfd5fd9fddfb1fe0add5c5eb9bf82c029ded9fe9fedff1c95c8c6896bd5c9a99cb9eadbe9ca43b57e96869dae4ec172972edb8f94b05691ead5e95e5ac1ce0491ac85ddacdbd969c0372994112012146b6b901f99fc9fccacc2b1a896e1a81ab1bf007e57e67ee7ef73e7f07f17f27e72b20ab0a27b17f57677f76fe6a17297a65f47a45f609bb05f5ae4ff407e47e57ed7ee73d7ef7f07f17e67f22b17610aa0a17b07f47667f57f66fd6a96a05b67287a56ab6ee1626227a35f40e60a8641805c8d96e10e815f472856756e7b01dad84de1d764ec136400b752205ba42958d19cd9d02bc4b04b84d9e9421370f71e80b10b001ce1fa8ab1bb9d87fb6192410a01a8cbd865a0407bc7bd7e57e67357e77e87e97be7ea2a96f36a80a20797a87ec73e7ed7ee6f567967872077d6ec3f45245ec77b6ed6306fc5fe6273f06eb6603f1 0x40060801821060a4182a779060ac182c060b41822060b8bb43982f5ec498dfb018307a2060c4183273b7395f17647e1730a5b863a05cf98bd6c44c9cfc5f45cc4858b8489f8c5a03b2e0a0116617572f1696b011cc4329d9601542ccd12cc7ed86a04006091cbc2e1abf2bb61e811661e816416816701fe5fe818220608ddc818240609418267fb0609cb982fc2d9ff9f94182977b060a8182b7347326b573d7ba7387b86f66fa6b76fd6bc6e2007521205afc01cc84c11af42f6284807f67f77ff06081dbc18210608818237f806090b8c1b82f02cc18267780609c182873172f5e873a7b77267356b07b577357e6bb716b55d526e972d45af5c805d1af83e1d984c9b816841b5accd2d45a0277106956e16e819d68db85c901a16d56df2a350ec15ba728641a05f881a44b56f968968c07f376c7ff0608018212e07b95e573706091cb9ab44bdaf55f84a01fc4c1afd6e0cec3b4036d9041216d56cfb3f6ea8147433c4e40ca85280723b59681a85d43b043214ca01) (cond (Nat.blt j 27) 0x40060c81833060f8183f060d018602ff08b95fb5fa978df9169ddd87800060c41832060edea8183c060f4183e060cc183f2fe7fd06185ecc18620618ddb1dc03dc3b8c1588988ddd5fc8a99badfc02b02b4aa99845906cddc44e46bdbb86951c44cc4d1981cd9ccdc89d904d5789ca178db942bd7dc2c297218e81a5cb63a06d8f64ac15ee6a14b00b51384b70b65f600182d060b818377a6060e01839060e8182f060ecbe83cc3a88060c9fe4183d7af060f8183f7685fe6e97717ee6f12a272a63d73476d1ab1a112f63c13073307977572e09cd40060b0182d060d418387a6060e4182e060e8be5fc1bc0a85fe0183d7677651e41aa0a95b339cc56f96f42f84b001d90c4117b7ae7bb7350f176f12d12e06472a00db845048869d6d0ec1061876d93b0429d4820173672126b18816d16c16e7770018260609c182f060c1dfc1831060c9e801833060a018342f30ec0e37f2060d9ea01837060e1d85cfd7ddda9f9d8d9d981f9139c89be829d4860172c72b72f12d1a346512712807176d72d875d92b05badbb09a1dd19d899e96d90a811776e063271c89f9dcc8416a1690a76508044f8329942011651b05e0734735 0x100186d061b818777e6061e01879061e8186f061ecce9d21cc01839061f5fbc187e061fdea0b3b63b75e2060b5dd0182f2647ff060b8194182c24186237677263e67e7207a76e13e76af2a04fa060948ae18e502c1863941b04b2aff432109047efb67d0ec1217630a06df64ca81061800061c967aa1f400186506198186f061c01871061c8186733255fd9ce4ebd6e81875061dddb0182606090ec5d9d8e94089060e98ddbfc40e1778736001864061941870061c41866061c8cc542b2061d5dfc036e51c16357a723a6fd3ad25b3a22b27fb7fa7fe7fd0018620618c186b061b0186d061b8186f06190cbd27f37363ab3ac5b7061c8187477d77b7f47690608ddc818216687646396376ba446060dd8d1bf1fe5ca1ff1ff4763a7f02a273b527631a058c6502c1873941b0549cc428100183d061981867061a01869061a8183f32a35dd07f0186d061bdff9fc5fd1fddfe18c9cfdff1e847ac0060f0183d7b50619c1868061a4183e061a8ca4c61cf9fb418313a53a6fed9429056c018277bd061b0ddcb898c18b4de8de4a6f57f27217f577e7f67f30a8521805883f72e52410b70b485b632a072db50ec1cb9d43b042d616e4ca81329410a04794d891849e0dd82d02e6d8b506c14b513d6a64bc0ba0bb)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x10018a50629818ae7fe062c018b10629c18b3372075060061c41827062d9ef8f857e8f8c8f5d9802a1c9010f5666233061a82a08420106d82b631a0400628418a2062a818ad0628c18af36e071705061b418b27ba3bd5f687b652a04ef88e08bdd85988186e0f51b966466a0018ab062b018a1062b41bda062c1ee8fa162305c68a1ee4ca810a872180485d4c28100187c0629018a57f40629818a7062a0187d062a4da01ad67e3062adff418ac062b5ed0edcf90f94183b5ff060f4ee48a8183c060e9ab19f4fb69ed94a81061a1122b4ae364ca81364821940b040261c9c10098723040061d41876061f8187f7ee0628018a10628818770628cd88195006098187a0618418a57f70629818a77ae3b13be3bf6d7a81835060dcecdfcced01836060d0f85176977c2a277a6a67724753b8009740304fdc32e3060b08c41f8b90b88c85d02c13e566423410623d2b7236144e00061c81873061ec187c7eb061f4187e061fc187406280cfc188d735060f818a27f40628c18a47ab3bb3bc6179c1832779060d1fc0ec41824777060cc18316a318b8c186300964030418630609c1826230861940b048b4b888c59848e88cc4d54ae186817e3060f4accf8696e1ca81 0x400639c18e8063c018f10618018f2063cc18e9063d4ed02dc2889e418b3063dc18f80608108c2b58f09e90949fd4ed7dc7fc18ad27656987a942a07f6ea52410d86528054f559d58d5a07f47f800638c18e4063b018ed063b818ef060f418f00639418f13b00b307e06f063a018f3063d018f57fc3ff42c0628d406295084186d3ed63977f062916e818a217607a27475a932a0402a5c881ba9d42b041e002a4c801bad932a0418af33007f068721940b0432e8860106500a821206ea350ac16f762026a6bc0c87218057a6e9b50ec13e300a621205886502c1114a98c6813e2060f4dc8d21a530a040062f018bd062f818e00638c18e5182bc21d486010c02ea1c01063a050018b0062c418b9062e81829062ec18bc062f418b2062f8df42801ac18b5061f018e0060c818e106389fadfa4fe4fe81d98941870061c8183a3ef268061c4183f061bdab97e13a1fa19909b418687e7062941b8a9db86996d0ec12fe6a10a777276977515de01d94860106523f0096525041942d8026189c1546bd03773dfd140018ab062b018b4062d41824062d818b7062e018ad062e4de01ec1981877062ec182d062f018bd7e67e43e73f43f5620061ac186d3e9268653941b0594e502c1060dc18292617b9061a88a9da9abc186806a6a00fd7b70fb7213deadfb0b0edb8280443fa248dd9a999d8d43aa14a016680b3a8cb95a059ac1b86) (cond (Nat.blt j 31) 0x10018fc063f41925064981927064a01929063f8192a3e90ec0b7063a0192c064b4192e060d50e11999c4ad018ae00ba873055b81932062cdab0186315ce0187b062fdbf4ab59fcab8aa95bc18e10018fb064901925064981927063f019280ea0b506b064a8192b064b038018ba7b6062f018bb062e4e85d6a18a815aa7367fe0018f8063e419220648c19240649418fa06498f943a02cc2916064a01929064a90d11882f99b418b8069062ebb50c8241436062a5ecc18b8524062d877e037e060c9b8d7b9fe5ee9d6a50a812f9062b954bfb6a52411ab75a632a04385d4220cba6280588e98b506c11fd1fc2227e22210018f1063c818fb063f018fd063f818f3063fcef83842b0186b062063d8192106488192342d43a43b062c55edeb418b3061ec18b206281bbc187f061c018599d0bcfed0f481fa37d00875260421d482015ff2f26018a700a7531056f0fe40298c8813aa3fa14fe418be0ae32e3fbba3d41b054a8c42810018ea063ac18f3063d018f5063d818f7063b018f83b70ba0a5062d818fa063ec18fc0608d0990cd0d18fd0a019212a2061a9fc4a9c18488845b826b0ab72a631a05253d5f9062bc9e03b21ca0156a 0x40064901925064b8187d064bc1930064c41926064c8fc43d02fc5064d018a6064d4193646e67906391fa0de418e60628818b606395ad418e3062f0c9ccf32f658e81062d1bd032cc8201063dcdd002e8c88137200192006484192a064ac192c064b41922064b8fb43c02ec1929064c01931064c91a99d418e00638818e1062fd7e02b1e241925063b0183943c4690e6062a8ae01830fed42090418ae07043e7256fd5a97bb52c6f65bb46142818cb1fa018ad119941997816c002a1480133e7bf42b652940b0418a5)))))

theorem ok : empty (outer blk 32 500 33 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 500 33 CC8.ok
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
