import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1

-- Credit: @fastnormal1 for the finite clause encoding and Lean resolution verifier.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/99fadacd13a361230271adf615f194aaa5de7da2/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1.lean (via LTS Wiki)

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
  [[(1656, false)],
   [(1929, false)],
   [(1383, true)],
   [(2202, true)],
   [(3294, false), (2748, false)],
   [(3294, false)],
   [(1691, false)],
   [(2492, true)],
   [(564, true)],
   [(1724, false), (1400, false)],
   [(1724, true)]]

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

/- ## Clauses as bit masks -/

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

/- ## Resolution on masks -/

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

/- ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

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

/- ## The certificate stream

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

def blocks : Nat → Nat
  | 0 => 0x122112523226222c1f200fb96504b127a87cb6b044f45f87d6a5f2dac10e587a965a04032a58c1a96cb1b044b46d86b4522a126a9cb65a07ee5486411b987a952a0401f71e868015084c1fb6531907ed94c2410af00b6533047a7ed5086415d0854c2c100cb535061d658ec1879652a041d4c4201427531a0421c84201fb63109042a5d0a01729631a065f2d52810dc97280401330e91f62261f01f71b61280cb65380403fb714100a98420403f2e481004321204014c84c100fb6550403fb2dc1fb6521907ed4c864174cb53a04371d0a01427651a07ed944241fb9651907fad9464106e749652a0432594e01dc9eb6b04210c82010dc974804c9d4428197cb53a042a5cca01005886b07b46dc6f85f44c438ea32d92810cb9848042a14ca01060532610b06132d8e81fb961090437210a01842961b0401a31b417407b7c5e41b47880173178875cb3b042b01d4c8601fb6532904013417e0ec0a21af1bf1b016f0ba0bc742f6e5bed6c10a408432180410c8420112017107652180401d94d011240b6fb521090485d942810763218045c658ed4ac187cb52a042fa12a58e81a87cb5b04372a1201006c61298ca810a9632804210842010b90b6005f82a1086010a84328061258ca81849653a07ed8c864100b65350401761a6170fedc869043bc1b832195201feb96590402619441005805c45c84c401950dc1fb65439044d0372d9601068fedcb39044dc0321d1014c0372a1010c8432807e61d4e41987f65b06a132cec1f6532190402a1d0010a75328043729d201a7cb65a040130505845c45884856fb6542904019509415c0150c9015048d500fb6350570a4987543904ef987439044b3b73e62c169b0dc8718042a59060106871e1d518c8681879321a041d504201fb9320905058c8281002dc4844b3ee4c86410a5874932b04912238c4935d5002d03f800000fc112e13e12812f0ee00743240448032d8ca0154372a620107f0f00620fd00b9637055190ca810cb9858061f2d96810c8721807ecc84241b932109041ac2da1524cac1feb963907ee58c241a96cb3b041e94858c2c13c372152010dca87806172cca81a8cb65a042a148601003a161290fa0b90cb65480429402e595c1fb9652906a5b2d6c1fb9653907ee5942410765208061ea592810765308041d94ca01fb9520907ee54c241874952b061d254ec10bd0074212042f7d4c842410a8721804c85942c1b96f53b041e00000002f043903d0397fb72a241fedca9907b73eeac1fedca5907fb729a4124bfba96090432a596010ca964807ee595241fb964390401d951010764328040702982dc39c2e01dc32a5820100fba950402ea59c10e30098763041e3eea59641fba961907eea58a41fba964907eea58e41fb9876907eea5da41875964b042590ca010ca9748041d50ca0140cdceb98a041841dc1e13501d0c8201079558ba632090553298e8107b101d82b81e2ea7d8ec10ca93280400af542961b06ea7d96c10ca9548040000000f041ac1f02b01f5c06000feba70661f29ac167ee990e4100eba6107fb725a4100dc98405087ca64a061e5952810dc8708043721ca01879610a061e58c281879632a061e50ca81fea610907fad8c2416a532d8e8154cb63a050b29868100dc94405f4018400681c21d0ca0140b749653a061f299681fba653904006207200000af0553258e810c96548043258ca0100eb965054000009f05bfeb654905487c965a043710820142c961a0460dc87480432a1d201dceba8a06a1ed96c100000007c1313874962b061d258ec10742108041d0c8601321960b0570cb932807ae7d8ec100a0dc54280564940000001fc1f6542090550a582c1eb9f65b0432e5520100000017c1000008f07b73d92c1fedc42907fb710e4100f643504037151010c4321807b73d96c1dceba5a07d8c84241fba543904310842010ca542807d95086410000001bc1feba9690403aea541feb96290432a58a01
  | 1 => 0x4bf49c4bf3ee58c641879642a061e4c82812fdfb64219047cc6b9300bb8ce08f0da4da8ca48b04e8032a61010a007406a06d06e32d24026194c1875932b048b47cbb721da412f000753200661fedac11fc1f00c87328043ec7c8dc261fd8ec122136b00b94cbcd80dc0ce8d84c803cc4c488c1e0188cd4c95b009875505606f6542109048808f00261d14122e26027400ca857049d69532cec12661ed96c12601402a151811a02601be85cb63a048e81d06fc8e258f2c2c10f020033623b2320ed00fb93504bedfb98a04900ae0c88cccd8cbcc6f44d47d1952ccac1601bad94842410ee12122d2e30ea543a0372596015f25becec1a8dc65a07b7f262812340ed8548061770ca8100ca8ce8ba802a1d0812f364bb888c5e06ec7983983e69f719681303b69d20100aacbd4c98b988bc00c840c12b20a9654804b98a2e9b653109046b4bb402a1d1010a8742804888aadd1701250dc98480469469c02a42ee23c2ff32f2bf22c0e4071b96542907b6bee6c100987650661f2dac10b40fa2630eda87804a948a8dc96a061924cac10a865480419419c027b2e51e92f63262f71751fa1ec1ac1b91240065431042b661d90e41076421805f7132e522a1c22200b80ac0ba1852802e11e52f22b227f1e82b7654cb3b0450881ec107ac1f468c2b802f02b087a932a04ad07a8361c86011e807a1a00ab00bf4ab4b847a8acaa5b2c2c1965b93b042f802b92271bd2fa2aa1e0653210904abaa72d8e81a93cb0b061e54ca81b632109046f02bc9dc2f47994864c2c11f40b713a7d787a654a0418c372992011002e22b4261d32cec11a800afc1c86f06ed92a4ca81075ca9fb3b059770ca81edfca6a043b59520100aa0ae8ab069031002a72b91ac874a93b046a2a4f2cac1008e86a0ad4b949d4021d91c10e20e1709f89e4372192015e1d72cac1121865cb3b046f81dae594ca41b96530906e5950e41067ecafb9b04037259010730dc9648043ed09d4c2810d865480419c0361d1014802e590c1964b32b0436108201ed8fb6b0763b29a81b64fb3b045fa9972cec107521080612994a81652cb1b04022226c27d23d147ac9881bc3b09901c05dc89c5f849c3b65fb3b041e03a8494c1230bc0ff385e1048022026a27b23b632a7edac10874218045e879c8fbb7f2a28106a0ed8748061f65968187dc65a07b67edac1653cb2b0544838d8cb2c6c1749632a043e02c43b65d2010f3217530a04c872c2c10a97218065f70ca8197cb32a07b73ecec1166007b88e04f09a49e49a88a5813f1b722eedcfb9b054685cad9508641b95421904f2212300b52996c59c2c9f008742607b73edac10dc65480403194d41653cb1b0594f2c2c10640637c19d8c72c2c1064974cb3b041981a001e226d965cb3b06e594c64187dc96a05e0d8742804022718796a572cec100965330402651f500b965304a1f91c4b891fe1b587a954a0401b7
  | 2 => 0x518cfcc8903b05b05b4da909401d508c113736b821930b043a45b401d951810eda98804d3e113d0da82180402a58c4132e136a8cb32a0436a59601179feb3219044b4032a19c1da6eb3b046a03699520100eacd8cbe50990d8f987dc20fe0c40a43331eb1291bf12a07a12007c00ea8fd0be1098f947d9b06d2e812b3ea1314143b01c4983f449036a1d2013ee2a900da984049c8bf449c2a03f61254ca812bf00c9535069f72568100fb90bd080efd97724e811cf8cca07ecb8d5075421804be8fbcbc6e61d0a413ed0e9061067748632a043b21b724e810fd00ed86404580037d3e74283f93b81e52242fe0e90fe0633a30a1300258c8813e82fa2eb3e912f13323e0e000decf95098fc0ed8798da8b9850fc2ef24bb4e84ca58c681249fcbe0018c84412fd2fa0bdfb9621904a8c8e8f8c4acf9403773e13f24223ec3f33b21ab37cdcecb9a047f8ed8784d94bf8b8403fb2d410b23b2a8c965a0402e58d412e527e854963b04ef8b84efc494f848d3fae582410b53662ef00facfed20cbd47a1700b95370468cae803b83e93f93ea3a927c1b60cb651804bb8788eb7fb72c6410065211042a02b4f2332e907126c108b42bcaf49bcad80258c80117e962cb1b042d403b23e33f33e43a30054322040194c8c1c853219040372a1412e82e500fb961043a80190c801266b963219049b3e59086410723ac07f33606b1ff13117400cfcea4ee8fa8eecde85dc6a81e24cb2c6c10bf37e1722a00ba06216615086411a52be07f2b20a90630a53a200c96370403258d4123c0ab0640633a70651fd3312221fe06700f94afda0095320046b85be54b2c6c10dc95480403363a02ee3b13e13b2371876932b0436a4ca012721a0067342d02d41d8842010ba2bb1731740b10bb1670b20a7654804ce03724ca01122a7dc96a042c82942cdd2a4ca810b437c0fab9642190437218a0107642080618a4c6c1425310a064c72c2c100ca0dc89d8e8cd8c5d1c6c70a936800a987604aacd90cbc1fddfeb653904632b0790a00a12a2da9eb6b044842841e86848f421791a413d16013e00dfc89088e12594a8113b12107700c88db0df4df8cf45b898150a33623c4d8ca01b8336f26e367074277b65321904032036a37b37c33b384d658f2c6c13240096326041fccf89fc1809cc1e837261601323854962b04190c98c949e802a1510106b328307f04946fb63209044ca17718e8184dc63a046e83b610a011ba1be0c03311ba686f06e06f46e65872c2c100bd0cf8dfcda4dc0cbc4fcb8c99c8c8cd07fc8c09a0ad89809a49b4d846f15098c6c1
  | 3 => 0x4e8004a14eb4394fc52c4bc150950b8ad7fb7256414a542546ffb9532904cdce94cd0db1390a87c953a04a011f539d0d4fad3e14a13e52e03d47dc7c10a8c91c1fe0f637e4224a31f94e23a032e54c86410dc95380403259441fedc65904226a16a43b1ee1f8011e13890c12cc4f65972c6c11f8327651a042a1cca0187dc63a061f2d4e812783231e23004724bc42a3e04ed4ee4ad3621e50ea33f1f30eb1f14781e74b71631c836636342628da4d94b30784d277011c52ed0a4efd3b13b52b04d3b724ca410713e13fd3624342f81f12fb3604be33f4761ec174072365fec9329047e0dc81c803b2a5413f53ec853cb2b04907e965cb0b065972cac13634b733f33c0eca848052bd4872c2c12b53fd36033cc96fb5b07b73ed6c11b687dc52a049ac04654af3fd4f04e10dc962804bf08d5e00962130429d94e013324b01330a9964b52b0508cc0a862180402a1d9413be20fc21d2486c1009532504369d060139d2a14e8132ca85cb2b0402194841010e12891cc2c06ac6e76bb262811ac010d9280fb8e913852c91c4f8caf43b259601987c96b049d8e94c910e86dc0150c8013b81b1207ec2ac8e07f09ff63b25a8100eda84048d48906c21972cac1321323b952109072a7ed6c10da952804037a4a837d47a1e7748653a04eaaa1b2d6c1010a51ccf852912d1295190d9c6bc1a86a46a91a46c09d4ad0be51dcbe0250c86011653681b033d328708f1642e06c26e2681f406f1a6085321804bc81d9506010f5a85cb3b04bbee61d4e410f506116c0da754804ea75cb3b041d90420133a180324c941921cb0b06152486c1864921b0471e61a01e81a2001e803250d411bd07e86dc94a041f00219500174a863a0436a1520117a02e5504241415320a042f8706f00fcd0f4d851b91bd0b8b8c89c5d10cc4fc5bd73f90f1090e05981acaf46f4da0af01b0af84f88ac5c87f0f168167010f11b8fe87460964cb3b046b50f4cd0e0b7963cb2b061e590681932cb0b04ccccdccd403ed43733b4784624692383bc37533e2782bd0643218050e8ad4ab4eb83a8343143836ffb9632904c9803ea43446542532c2f12fb16a42a1232fdf98752904ca8bf4032a18c10fd0075430044ebd948424116b2f32ff0a7521804bfc042e43f32a009832104c98320c8601fedc83904032e43b46b5c3d031f400dca9104d9c2e003be42832c3f922a0f255413f0aa0a932a3e40dc982806a4f2c6c11423e41280fa0e90bd00eed095198fd8d8c8847ec02e595411a71381f023413a13b1ff0a83e00da9548042bc4e02b44ec6904f04f803b8422370326
  | 4 => 0x52d57c9688ecd2e11853b824f24b30be5b41805665b04fe5f13693324ed248c80254c8c1437007632205184496cb53a06d4c842412304601fa0b1015857b15f0cc8eb4e8c2e0d98361cca013f036487a953a044c805e91fe0ab06d014f569d3d52ad6e17a16c95e3b72596410bd1a34ad3700c76548053a0ea82d8e994a803ee55414fc4e3b96fe5b04fb82bd92a54e813f943e3e80a9642807f94c86410b32f0dc9e53b049a6c953a0424b70b43a042e42f0b24e9432013ad6bd5b9b2653e63f93e50603e44345693f34be4b2014c95f13a92816b56f56b95b4a0065435052892f8ee13d4b12c0765428052d43804d81a01809bd4e02d52dc02550d4114d8d4d13f93c51e8f912c9a3f74ba1bd0ac00b9647052b7ee5442413ed550b8fce13258e81014ad5d51e56996d968169d598ecd6907d51f02c0edd93724e8100943200571f22a92aa0b0864953b040250c9014b752d0af2f012d574303718ca011eb2f73681f907d0ed6428042a190a010d8642804ecca98184ec03c840ed872805284dae1e990a810f410b88052053b36c2a2173edafb6b069932cec10da64280404fc5664b446a5775a75715785371bb1bc1ef0a346d32623b27d2c29128d48829929c36a58e0107847a951cb0b0610a546c13bf14feaa3725281a8cb94a049e7ee508641275013d54fd4c07fa132d4e812751fe3a42630ad015f91ac6845e037258e014a70a7013c54ed2a55b15f15b54b0f854fd1d4de51f51f8f8d6b987439049c12843991d42d2e54c424147e0e1076310804c888dbb3ee62813be0064317042f43b2192010ef0f20ed16e65dc92a04ab004e94a14375645745655242b10693bb37037143a5290ab33546e3fa3e352e2b2372875cb1b0473b83b73bd3eb84a653a04ed11b8becad8efc6b4ef42c8ca432ec3b80b8a65cb2b04ae4afc00b73b80dc952807b27ed6c1013894b11e90c14f54f93f435d94e0158da1736a553dd2a939869dd3724e8132d16540d2384f73e3879653a049bcde80210c90137852d3bc37108df0de893722f72f6011d54e13e01d94c6013630063215065cf2c6c137708731080402d94dc1339005310304bbd9472c2c10dc653804046c006321305d06816b43a36646884a962a04ec004ec3630ed742805d32d8e81ed7fb6b04ec804ad4655285385293654e30c76538050e43cffb71da413374052ed27c27f2b0964b53b043610ca012ad33984a953a041ec04a74f143f5225324fc4e22bb210c0cf0fc8be51c139cbc90bc032a54c100cb956041d9442011322f184a952a0661d44241127328437
  | 5 => 0x7ee50c641fb9430905599044cd0fe925751bf86cb32a0405fc66656a6776a76786373680cb4328055b1407337b37c63b5ef3306215ec875cb4b06e61d524100c96450402e59141227a96cb4b058814e402e50dc10064322042190ca010a96528051813bd8815c4ae250f2c2c1943cb1b06a1b2d2c12b2526431a04c90fa88590c2813fb879621a046b65b2cca815623fd33286dc32a04cc83b619601017a18c96814d999188c1806d82e5a539369628575006543304032a59c15ec5261f63e12650075424041d50820114e113c55950d54e558d0b57b95be5532cec153f00dc954057bd8d53997d0052f532395809018a97ee1532cec15ff0dc852804bee16590a8126c2bf3222a3426310a050858c2c12b33b7852931b0405716340c85428042a150a013ef0a82f73622f83250da542804ce0036995010b7016d17f95b18bd7bd080fb06302957d14fccfced94c0eecee02ce1e950a815e02f43bdedfca5a0553718e810ed542804056762a62b5ea0a05ef008754704021d514108543280401d508813363ee0c8742804ec53fcf892dc05f36255e443405432180489d7a13a005f153f6226234e517f101dd1e57d51f15a81d80258c8c15f208ee96ad1cd78c05a55ef53d4f36206215e04f642d4741643263214a813447252c3f137447d13c016917b94f13c97fd8816fd3885f13d4556d3255e40745310e942b3f10a96538050ec3956acfcd6a16e61d6586c12fe5b94a543d4240e543c091803a50fc3a81850c83b12810bd0d4ee83b4eec05395fc5bc12c43d4284350ec3b90ed016817a94e13b97ed8ad7f16ecfa12f8bf90a05e13c4c8558c9bc19835d9520152c52656306e0f53db0095321041882ed234be9690497fb2596411271ad1251300fa0da96480490660eca8780428849d24e75028d90b2c6c14600d0a8fcc29ea32d528147a015e17897cd7d16cc4c44c8be4b9fb6bf26c12a12f984dc53a06a3719281476014b13897bd7c0e427113950993ed3fd6a90950910844b839dd3714e810e4015c96f13817b57f57b96b498cd8ced0fe88b14cb2c6c13454e22f10e80630f706a410842bcff84ac364dc53a04ef103b92858c98cdd01b01bccc41c01cc056f5b95ea5fa13c360dcec98a044dd3b4cdd2e96ec9841bc1acbc4056d5b75250f80097323054d43d8025d8dc107a015a96d1795694fc8bad5c16bc3e0fe82a04904ce1f714e8123a36e1222b8016c97cd6d53e874fc0bf3390fd193f55d405675b1
  | 6 => 0x58f0cc10fd2e06fccc806bc72667462a7377677317386f7065581b17a8c06d5d462d56443c43d6fc987ba6b041c486e13bf6438d9fd8e92ddabd8b9854390528c1986ac19104f00ae34e9115332c7e19846a8dcb6a042b86da1b72d6813ab0ed8648043b25920142526f01ad5bfd0dc1a9a910d04e806b46fe7297306ef5207578819436f44e90bc6a854dcb3a0571244b71221b23f412101ac9bf19a9c9dbb468d8d9b30188372d92010623139c7113e886b9cb54219058dea772d681744d006ae6f86e94b34f167742f3fdb9742190725fedac156701aadbd54e0184ef5491d987b54b053b406a96f36615f77246fe7256e45a76f606e0642108054c17e510dcb9780575b5600372e50142666f4276e61e93265e4006432406e6190e416734f14206aab98752906612d4ec14a746b47147e4fd20700da875053b49c52955ed080584a973a06e5cc8641094b94b11f14bd8b11a91e91c91e0067e6e86366f96fa6b93b74ea4664765e04a20ac4674714a046912362b2ae22313e01ca1ae16a91adaf51fd3ac05ea3ef2f43f12f53fb01b958cdbc1ada9f72d681a7dcb6a04372e62015a66b82372753785b001b85795ac8fbd9fea772da812ee2ef02e9950e414a95a10bc019cd8adbf9ba1bbdab8d98372d52010dcb958061f72da811616330076422052953a18cd2c92e19372ce8142726116aa6dcb5a050b85c45c0066c6b66f76e82e45ebb98764904bad8bdae0cf93905b13e0066a6b46225b86e56f56e66a5fedcb4907fb72d641fedcba904bf3fb72c241575fedcb2904f99a9432ea62015fb5b50be0bc232135697c50c802595141965cb4b04fcd88c02594d41060635475b9632090419c1a19992899a8ea19b89a94cb3b043b5d960114dd1d618ca812705b52632bf054210805db7252812be32e5ff137132018e9a917c9ad5b95ad99d51b98b889cee99e99811f07dc18a1d6a52c13a100ed874043b5d4a0175dc94a05d76a528123b0660653b42f8054310804ed8cb0edc6215430a06e58842414605231f3865932b06596ccac10685a7067462018bd9e579dae90ac01d949813aeb96521904bec2a194a013223f7320018ad9d578d5e5a99ad9a9d99828d057c3ab66b63043ffedc94904cfcd9d1e432594a010c94328051d969cad440722745fc2a70640655ecf98543904ad81a57a55a4ad5688cd81a83c41b01b7ee4c424142206d019bda81ac1a85981997e61d52415f5564566009643705794d05432080437219601b96fb3b04ab8e
  | 7 => 0x1b8fdb6a0428468aebb6628100fba8505db3b3faea81dcfebaa0403f6e9810eca988041cc3f6a62016430fe5615e101dc9ef1b81ff5f9dfb9eb44a5ec83eda8048c5e81e1d981e9ca5b8c1c58096f83d95815d97815dc9c43f4a8c188efdda01f41b007717bb7296bf7e67ed7ac2620fa1211220d700cba97055d49bca84fc039c181d99ef81a81841edef4ef43856983896e4076f7b97276bd7ea7fa7e47eb7aafed876905cc43dc3a01b945f64ee7374ef73207573d987db6b041c96e56e81883a8036e604133c57006400edb84053a836a5ca012b63b2da8126700d9861054ec36595201b986529041d58dc7ad4f0c98187fb6cca4100b5213058d00372cd810710dc3218041800fecb32907fb2cc241a87b32b065cacc2c10d8720804073b7a56f37b07b77760e41c64bb4bc72a0654328050a4f0e2482fc9ac2c5cc002d50d414c900b53230436a1ca016e407f07a4bc01cd9e81bb9a91eadec9dc42fc39c24b6703b14ec8d489de6fa2673b60ad182cdcb1e9028101c185e8d2e029c1f81fd2ec073577f6a37aa7b17700be6630e60b000cb636052d12d5dd1a07a0eab986549050dc4eccc1b6f772763f6600e007a00c6531045231537987b32b04988ec5c9ddfcbcb3210905b77d4b256507817a00a865604072e7787a37aa7695264af00d865404032e61810d854280436150601edfcb8a051cd952c86c1fcb320907f2cc86410753208057d40314c8c148032cc9c101c89db1ae9ddddf9cf42ac1f02c98c02cc1f40372d88165549289d85bc17c5dbd7c11f41fc8c8281498361d060100b5327055e830a40a60a733b0a76528051a406fd7676b566b7787727797382bf569a87db6b0402ea608100ba98005ba535ea1737685e95a266b6e373a5f44fe2ea00cba9506ea1d4e414e75eda84b53b055901efb7f2ea814755e157152f0da9748065d2c86c1fcb2109053f08b5cabf2a596411f83232bd22e5e3ba86529048b13913a806f073a6a863e76576c72b541e57f8372e4e010a00dcb63804372cca0163e46d72d6646654a46bc183d58b029d8ca011a96e00741ad987b53b046a99e02393c01c138d4dd2f93bc1bc06ea7346a263876577573f7667256770735f807b06500dcb64055c58e8a46a7296b8b987639047e4ee0fb03c01d8c8201ec9fb3b05ae800c84041311c12ced950c24143d2b0217430a051c5bc18fd0c14c4cd10c91890cd1961772ce814300a853180406e072a62e7356fb6644e06310690716d9772ce8143f460b98653905281b9118c2f92c464b6086f51ad1dd1f52e51fc0
  | 8 => 0x1a95b32b07aea58e412e4129061f13f5fe1fde552ccac1d8eb95a05fe81cc1c807e9063d8192607b248e110018e47e8063d41925063d818b57c19018ba6e85b0061adee8d2a4964b30b04bcba8c8424128191fb5485902c1007521205fb018a400b94330428822c8c818160756418bc001874062f818ff063a418af964ba3b065ae8ca812a687ba32a057c8a9859832e1c60100186f062e5ef418ea0639018aa0ee0a9517c018af0b06bd16406182ea1d524117300a9643042c819defbb72992411c8a7b72e8e41edcba490596e8ca81875ba4b05b9432e1ca010018b07fe7b40638418e20628401d9508100ca96504f0629002d950c15ad0f0060d3b72d524143000edca707aea592410600620cb53280418a63a80c02d8c0c106f642b1a0018a7062e0187806a07f271061f49909c9e8007f40639c18b822d62a72d4f622a7e906906000183b0629418e6062c018760ba0650cb630805a99eb9b37c061e9eb002d8c8c10a900da87305d6a600b9323041f1a991a96b32b0418273832d94a016a67aa7b2060fc187a778565061899f89a89eff2a58e41eca963905886cc2c14b100fca840429c032d89017a9954cb2b043f215201fec96390763b2568185cb62a04361486010002d95141572141a0006288187c0628c9448c81a58a96b43b041d08658c28100186e7bc062811c085d502814a27e75b1b64210906ea590e41531001820061a9ee0187b061f0183b07f1da24186056a0613ee1257ad06514b0d9b93f3b6a592410737f07f3001879062a4187a060e6596d0ec15eb060f5f7f122401ff018770629c18377f1668060f3ae594e4172c6690c07fa061d418a5060d5989998183a66876fedca96904472a01fe018627b0061cc186d061d0183300cba90050e55e018377fd06000dc8720599d65603e47a300653030445c02d0c0c11fb0754308051c86780061baa56d0ec1a9b432a048654c281740061a41829ca95439058f99654b43b05a39901fac18357390619818760619c182606a0f21311a100b987504032d8d01618d55a5ec818297ad00edcb30403b72d41edcb31907b72cca41edcb309042c87b1499500b643105952cc6c10b252c654b30b05ed7b6d952414bb72d0e410c85418050f525ac16b0e300c8654058ac3fb6a201dc8eb6b052ddf95fcf72badac172b6273c1c5007a972b31b061f6a5681638a95cb4b05086cc2c1219540a06a72d0a810da92180407b27fc76a720060f41827060b9fb5113b12c6e01635fe53277b7f20b80b91680fed878041fc6e44bceb802a1d5410b87747a4ba85439040372e9016baeb65439055edbf97ed7e84e32a7adac10630feca88041ac18c36194a0107e0a04f45bf200361d0810fed748075fb2da8100d76540435d486010d75328053bd2919d007ed7ff2b44237f07f107401e89fb1bc1ff4182d7f77fe7bd62a00fedc30505217e1edcfebb0403fb6dc100b9861066372da8100dcb92044941f3b7f6e681
  | 9 => 0x432e60a010a200b6313044ac4a59dd373d0b00659c19363a800eb96307ae59524107400ea9670487ac87a632a04880196a4c19a40a13038c380036e6101064b432590a012cbe0192f303c42b41c42bc36e1d2010629819a7668ea64219041c4e8a56e992810b10019370668418a5066c819ac066cc197217166e6b8065dc0321c90122b064f1e90320842010ef829631a0402a58cc1edc963904ca97065e819790b50dba98804bbbb6e98e410e70a40e90a2064900064bc19790639c19ba066ac196a5fb10196f5fd77d962b31b05bf21ea58a815e7064dc18ba13000192c065d818e4066a019671ab77838196c5c2c99885c418f036672812e5785e6062e440819361c18a1440065d419a7064e5ea00250c4c133d0018770669019b4ba9653906596e8ec12e40bd001926065c018be061d019a10658419307a60f257f0065313043858063b8196532c00cb8720449c7b818f50b71660bd0096522042e93dcb821f2e9a811320e3a65b43b05ca54c6813861b75fb16776d061c40063fc1969061b4197a066a8197b064e85f818f12bd76b0cb6318050064f8182a24aed8ec0261d4c1633063b81ec58818e56f9063c5f3642aa3601d94acc6c10f513b1700ca652805de018625f716277b641b30b04186b729641a06a5f2d6c11af0018f70658419a2065cc1932176061edd8c193700dca80058b018e7064f8186b13b6f2063a8484193b060e4192016606188d6260658fb6a58e41078642b31b058883faea20185cb64a047a0a061b2ea550e410764e5952b31b040064e4183d065a8197a06590196b064a85b86802940372e141064b832a61601623062f9ba418e13344032e14a0106186152e8ec1064c0182e06b063d018f50f6060de1e58c681417e84e81937497e0c9c7821e550a8132e56552e8ec14432e54a0196ba31a0590a8c6c1952a61b0418ef00a65450418f2d8ea65a040064ac1879060bc193c065b01936064f418fc1600fb4818350a60a40a90ab06485cbc1a17dd4b418b56c18a53b127e0677d5f01dfb72e9a41edcb53905952e8ec10aa060cc183b069060d17b99d018eb324edb9639054f018360cb854804a0e706395c7ff12c5eddcbfeab041821707dffa8c8641fea963907fa8c424138f54ba32a042b819300cb54180763aa5681954a31b040062cc18fd06084192e064a018eedcea98a047e18cc18f200ea96504032e6101062dba9950e41edc9539061ee996810c9521805d7f25616e8ca8195ba32a0432148601c8db95a0400629c18f10648819320648c18e2081b0187b0639c187c5be6f5063983ec1cc18ef0609018ee48a7fd062d007f40648419310648818e1061b801d9504106a061e418e5061a5bcc8c8b083e41f42982c1fd818bd0ec0018ee7f2064bc18bf1237b26ec070060a1cac1ac1bc18e40608402d94c417f5875962b056fdfdd7905ac1b16e82b56f1f943f721e01062a818ab0f10672b6879521a0418ac5b07f106f
  | 10 => 0x1064c418418e600ba97504da74b53b040068c01a7a067a01aab06aec1aac069ad3e029d94601061ed10076312042a58c6017ae069b419ed066e0c0698dd2a54e814ee0c8731805d880321d4c10940740b11834ef1c5064a018bd0019e106a9139c18ba1fb729da41dcafb9b04329d0a010fdc8480418b884c962a0419220019bb063f41b55c900648418b5062d80069f7b72a564157c06bdc9fe5b04a7f14be0019ff069a419b7069e81a7b068e8025d940100a965504b94cdd477e068f40261d5c100a5435049062068a03258c6014bf00c96550419ff0a077500c9851041a22dcbfe5b0418f900c8751061f2d5281063cf71ff96c1068a8a0629818a5001961069b81a7e069bc1a2e3b00ba98480425d8ca012c02e5d84187ba54a04a00cb765041a24063c1d2e94e81063ac32dd0a01427631a040064e07188fea32090480019e8068c819a0064d81a63069cc1a3d0688c880291a0a522522406d0a32231b01b23b962f4b9066ac19f56b4775062e43e4183b408065d01975062e99322062f4f3a5edcba59065ae94e8100a532307a94c824112b00ea955043faa6201002e40065e01a3b069ac1a35131071091122065b018b71e60689419b50019bf87b532a061dad4ec1e5321090418b1001a36068c07941962a96b53b043f00066e41a23068d01a64067d08e02b418250ac6a7241979065910fbb72a4e410fdca880418e800dca820419fb1fb87cb32a07b6a54e41dcbf53b061da54ec17680629c1965001a3c068b419757a752873a00b530304182a0019af067e41967063f41a3a068901a2b067a88b8ce0d807fa61ed4ac14dfe9cb8ad0ad4d909f87f91fd0c0ad8197222132b063fc18a81c187f0c9988a12b089c8988b2a1ed52c16a02fe064e019340019ac067d81a27068dc1a21068a019e726d53b2cc864123c41fdc79c88419a1061ec7f97c8cd12f3ad48424157c06291f872a7ad6c15270019a8067c819600688c1a330689019e32275ef009652304defae594a411e21f647772606799fecaf898568cc90891efdde5e89c81de83f61d20123d2767f14fd266061c07ef63fb1a81770eca952907197acac14e74bc4fb953b21b07b2c84241feb2109052eb2bfae681d8fca6a040065f019e6063a819f1067e019b71fb7f97e85dbf1bf419bc0648019b96f423600965420419a3548d1ec9bdc19a10fdc988052f4187d0a51bf10c8ccaca809a95dc7a8a888c87b48efb2cc8241063a87bc9d47bbad94ca410019770678418e5067c819ec066c8021d090100b6523040261c8c11ac1b0446c46bdbd4025d084100b5321044e994acc2c1076266065f832e1d20107c216e0cb6a5eccac10f1a94b32b049e9d25486810da94180421d04201419520a0400679019a40ff1210af066a42c21d6e8ec1060cc0066c419e2066f019a22e2585fc68c197412f001966066c018b40678419f1066ec19e2066845f8032e4d011b417bdcbea3b046845fc681b9419a400b9313045f42d018b7
  | 11 => 0x444bd0a3ba9763904ea885d8c2817f90c2a8006bf41b6706de01b382b323e26306b981b3d1b6271064a82ac365c86010a9001a6906dd81b7006cd86b41b3b4b82b12611b31b4066c819e62c98a5ee8ca81001a670fca988041aeb06bd803f729c1009742305d254ca81066b3f6a54e411ac4b11869c006bcc1b3d06cb8bfc206af01b330658019223aa064807fc196f001b6706cb4680bf0690694447d1fe7ee4018fd21fb432e5d20120197fb97e32b0430ad00690fedcdc19a6271069b05fc68c698694036400eca9304aec03b2a5c1063dc258c86010669bf8c84241c97e32b04006ba01b3206a801a3606d8c1b73965b30b04bb41878127064b5c4b82b1066ec02e4c0c156b06a984cc19b7068c8187e49486cc2c106cac193874a952a044b81872067f403f72cc1a7cb52a04369c86014def0196f07e0fec988041922ec9653904006ca01ae6069a46d8006af41b27069d41b3806da01af833c064f402a1d8c1064a0021d89415ac068fcbd41aa406bec01d88481068fc19101ad3bf062d8bfc7ace00a9765042b418310da9628041b67009653104af6596cc6c1123dcaeb9b058c83fc19af951b30b058c9caa54681066c43729ca01065065969f2d5281064cc369d0a01064d369fadac1daeb97a05ea4bd81ac1933001aad06bdc1a65067ec1b2806c881b2906ba0694192d57e068c41ab513300ca980041a7506bb01ae200875250418a71b074acc1d5ea419a93c192e0660710760e1104cbb725da410c97428046208fd198006aa01af2067d81b2306b8cc9c03f729417a1201a7006b9ff6a1d64100da9800500d1888ec7ae5d2e8ec148c44006a8c1aedba97439041a6b2baea5da4134cb1df0006ba819ee06bec1abb00ba650046941abf0b92e61a343c77aeba975904ca40069f41ae7068d41af806bc81ab816b179175edca639055b41a2006a901ab97fd06af032995201385a8dc01aa1122108d41ae008192e063e8b13417a231001a7a06b901ab548365d0a017fa770063f44808063f9d001a7806b8819e606bccbdcacbb6d94e4106980cac3fb66201d97eb6b0765fa9ac176ffea653904bf86e47d90c00069c81aeda65b31b045c089c6dd96e8c6811b9001a6f06ae419bd06b901aeb06aa819e00b906a941969068e09e418bc063e1db4196d542b31b048a9cb54a045e5ad4c90de436a50a01a95b31b04f06489946cc2c10874208050a544281001a6706ac41abc063aa1da58ec12fd07c31d8818e8761eb974390418e9dcfeb9a0418e9001a6306ab419fb066c41aee06ae01abf069f819f0064d56a018ea62237d064e001d8c90157563d3290689418ae00b531107f94c8241329068a5f84d06794295cb95c81a24962b51b04cd2552cc6c1062f96d47e0f729651a041a657b500965360432e5ca01069c65d2d4ec10819ab064d018a70638c18bc064f018ed064e00067c419a706ad123734f66f42610ca7328055f432a61201068d432a5ca0100a7431040194c441064d81ac02950dc1
  | 12 => 0x4ed4ed01d8ecc19e0632b31b041bbd7ef065b4d8438818630097321041a2906191c89526918df04810a8487b6594e41a4d962a043fb69201daeb98a04ea5188ee819f2001b7106eec1b2906fb01bfc06f981bac06bf41afe0698ceac19bdedb9659041a650609c7858ed8b018ea4a663800a8422041a303c1a710d8d104773ee628116f06ecdbc4006db41bb706ea0193e62b063b85dc7d0006db01bb606f9c1ba7a7c962a042a818ec6301751f2001b6a06ed01be506fd41bbf06e9423a24818eb06ea93ec1bb0062f418e443f5be3a43a63a73a51fb5e00c433232d22a065981838148f5bd9ab0dd8606bb89bc19e70688419ea07a3b2001b6906ecc1be406fd01bbe06f941ba43e83e1068e4e851063a81ba93e206ebc18bc0638d0f96f47e96fce3a33a53a63a4875b32b061daccac132f32a2270658c18350076320048e5bc9aa0dc8206ba89ac19e3067f50ac1d90a8006d941baf06bf41be006fc01bba06e80187306bc4258842010063217041a63062b418e406e8c290842017fd062901ab74370688c1ba71f3069901b6806cdca988c41abccadb98a0693258a810fdca48041a78dcfeb8a041a78eb87539041a75001b3c06e981bb106ee01b774e5069a93b54944069e818bc06df1ce5398187106298197162c1b23ba060f0fd003b2e501069ce9f619681723001b3906e8c1af106a9c1bae06ed41b743b8585c87d0606c8818ba06de53892cd3a41a674ea1d2d18a96ec021d094143f7353a80639818b43b0064b0f3b16b0068a083b24b73a01aeecb310904fde5d2ccac13ff066d01dc19f106b8fad94c64144006cd01b7e06bb01aa206efc1ba906ec01b6f3b306681116d1ef062d12f52b9391394372d8a014ae62406bd90e50e8e8c18e1065d81af743b06b94a06ced2a92c0e9819690d293ad50864106a8c197b06ae46a81abd3a806094fc98c0fa8006cc41b7b069fc1ba606db0197d4ba4e206be81b71437009762706e61d46414373a206a801a29065f0f992e99f8197d068b420659419724a6065e1281284006b981bb900874230419e006486e59442410648d09d44281001b2a06dd01ae206d96e61d8a41070b9721090419fc062a01af1062a4bdfad884241066b2e6194241c97eb6b0418f80663bd3e7001b2406db81abc069c81b7f06ebc1b7906cfce8ccf81a4197033c1e1361dcbe53b04cfc6f8cf84f01aec06290bacb997d01ae606a9c78cfe01aa80e12bd2a72a132f0ad265428067368173065f4198192670187b06d80316d1aa32b07a1f2064b82f994c1af618ab0325c8601246d0ae12fc006c841b6b069bc1b7c06cf0e80197906898cec6f8cf8cf772ff8ec106ba41b603e92e80aa2e317138890ed01a71202ac6
  | 13 => 0x106dd01935064b41c2937f06342a067ede070b0bd4cdcae419d1bd998e07166206ef92c181217259281eb96439042b05a41881b7c062a80071dc1ca7071e19c53c999802150881009653404215086010668363a59681062941b770ca8428047c458f72bfa6c106ee01b7000fe96504aed283f9908641ba8e64b040070f01b60071f41c6e070b56dc032a584106980ddc1c3106d88c941be23232b70649c1be55ae067b41bb9374321638ba64219051ec32a54a0163285ca64a041b682ff4e4373001bed070dc1b3b071e01c62071a41c2846c00dcb9004e06d801aad2ab00db9820610a4c6c1062d81c2a27106fc05d418b806480af419e67a7631513063e0a110bd2d0f00da87204afcc841a6606fd90e4dbcbb8bd41bba2fb06da81bbd5a60cba878041b6736b2f843a4737bc4be06d88be4db4006f9c1c3106cd41c620708919818600678c8065a00372a40106fb0fb83141b3b00dca72041b285cbf0bc40070b81c3f070e41bff3bd4233ee2e9070901a61701bee74ac4efd0997bd7ae0a59068106ca8ba80070b01bfd06bf01c22201b37441bec400070ac1c3606ff11801ba05f00a875280419bc00cb982041b3306f940372a5412e362506cf41b3306cfd88403721d0106f9d89c36a14a012b228bacb2e900a75240418eb06bd7b2590e4100dca7005e8cb001c330718cef15dcfe80070841b6f070c81c624366a806efc0261d0c116967b06cf8188ef0ab81a3a1e20fdc97804032a588106ef86ba1ca4c6c106cc829c8420163aa7d962a0436a10a010feda7805e001bf8070a41c23070a81a7e0c9a8182e06be94de4cacc6c13e8001bac06fd81afa0709c1c37070841c2806f9d0ad5069f0f901d1306dd4192d06fb018a606fc818240649818ff0a87418048e05d81f019ba4a05ff32a0076412043c0d9002a1c9013345ff0a8210804e3e23e30a63e53e4268875b31b051964b31b04da4185cc8b3b206206ca84c0aad0e84c485b506f8ceb847ea0648a0a5946810628c4f02a10820107a001ba306fb41bfe06fe37261da41271068ec4f49bc187d1b8261061eb987690693260a8113d062001b7f06fa41b3706fe81c2a06ee8ff819e73a52c025949410ea0e9063f818ff068c5d2cc76834381385cedf573060da8eb6b044e81878001be606cd01a6e1b26be31b001b7b06f941b33070981bf006fdc1bb63fa52452c4f6063063ec18fc3f3065bc18f77f33f46f34fa4e3060063e57f419203f54be1f106ca1190006de81be406cc81c2506fbc1bf606ed4fe51062069a82063e818fb06ee9fc818f452352b4f54e25ee069ecfc818f606db8fcd3e419685fc063fcfd12f47c01b27463001b7906f8c1b3106fd01c2406fb81bf506ed0fe0ecc021d91413c1a6852a3b0234060
  | 14 => 0x1073e81ce000ba962041c644bc0a416c2d3812f96b0bb4a907c324c84241067b4f9c2f216a4ca810a95218041bfb3f915084feb236d9681b95e32b076dbf8ec11b5005f94a041b4ba8e32b040073d81d262bb4a1070ec79c0073901c3206fa01cf5074941cef073d81cb506da83b5a4b233616200743200419f4073981c260076532041b6a7bd06bfc18370609001d8c981066d81865064c401d50d4106fedee01964067d018e27fb06ab10070e81c274b04b23334b11740a74328041c6b12653e43d3243353683332357605ab7ec0ac00b951305cf090fdb988061ca546c1066881c7fdb6fe5b04380df849a1f2d9281101bef07a081c6e070c0a9cadcaad8b4aa80073a81ceb26f2697e83ef06e87236d9281001ce9072a01b2d12d06db81ac9dc481de81b33001c6c072d81c240739c1cf7073841ce80729dd781af73bd062ce594c86414a5060e4192542506a85ec03f09b61da552c122a12a070b86e5f869f2d9281733642b51b0400719c1cb106ed41cbc072893997c17897bc4bd5f419e7067a15baeb7262810b8cb53219054bae618864100dcba60462b906f881a36129060e8182d0da8628040071841cab06fe41cbc073b01cbd071f0506cc44a42d019e10728569019bc072b99a56fc25b8070d41a3d635068bd8d92e1cc841f453147c52b5a9001c60072a81bae072ec1cbc071ed1e04a02cc1b30067841ca0066ec1cad065f59a019a25be071a01c34069d52d01a3c5a76a95366aa4a453400a865405294252f5294569c1973063b11e91f01af82ff3640628d9b81f00070f81cb9071e52f4ad11e93d97bd2b80070f41ca7072e01ce8072c81cb9071e17981bb106bf8bf01b2d4752f91250b02fa47a071f51e039c2c4eec19b8072a8ab8bf4bec1929065ccdfc1d0192b068e41c4cc1a9003b725411c5071a82a802e50c410aa47d081c63633065a4d80768006fc81cb5073941cb64b927a4600e6073a46982a81bb90ac0e90ab07f6e2a85cb4b047b1ab9ca81a27001bf0072cc1ce3090f81c2d071890ec991ca47ac0071c81c7462f33c065941c7706eb03071840072c4c94bc03f8c8c2b82bc0071fc1cb0073801caa072c41c7000c9654041c72070a51b8e941ba8119ec1c740c9542804ddc1bad3685c1c240709fae550e413ab67b20da01acfa00071ec1be9072b01cad071b01bf53273fd071c4187d00a87220432a1ca01662e98754904a32517d875943b041b670a75308040070ac1c75072981ca00729c1bff08754280429d50a017f647b0659a9f2596814fd0ca852807a6150e4133bdcae98b07ae150e410fdca78043980071b01c7d072b41c77071f81c3d4a106e981b7606bc90e8032e4d812bd0e907443d2be43c00edc93041c60ec93219041c6c3e72bd2bf
  | 15 => 0x1074cc1c7c0748002d949413a716d069c539905d48281849621a042a104201001d3d072ac1d68074b81b204f147e134063c01c7006ed12fc19f15337e4073ec1b6d069b41bf3001d3c072a81c60075b41d67075b81d2d52a1ba07952f1f0404074c92d41a2600a9645051dd3edbf01926533336a94b43b041c7d073f83913f01ca406bf40073bc1d390729c1d6a075e81d64075ac1d2a56e5295273ab1b707652b52c341d2fedb9649052e12c48a41a2b068907072c9bf019236a4072c46b92cc1bf86fd071ac192a47900a7654041ca1073ec2cd4bd3ea9db2d2c16fe7200ea1280da8658042a5886011eb13c221179b96e32b040073a01d32072801d63075cd59c1a705260096435043ac1abd4aa521337069c14a50adee14c92b2a32d0a816f50718c1922471071e995b6064c43f01934271175ed96439044de9f659681001ce3074b41c7b074f81d6e2821ab06a4ff520069ad1a439c1c6233322f7b4072892a00073881d2c071e81c30074f41d6d074dc1d3e073f41ca60b64328041cb36ef063d93e4df46a4df81a13f53f81d2167707291ed11a920b34c1c604a41fc067f8e812981cef064b01beb0a75432a196014ed6f425bd51d99f43e52aea1accac1071f83218860122aedc864907fae5924143c060001d254a64616f06ef001d24071c81c28074d41d65074bc1d36073d54e41cac22f253d13c8dd8688ddc1853d93d53dc6e01cfa4f85af7ad2c2b0c074801c395aa4a24a447d1f5067dc1cab4e73419ea063b01ce70708019257203e13fe2ff463381939070841a01c670c1c33fdb643905f46f38ff81ce106cd934f8070d90c5a553910e45529001d2246594ba32a0419e7879421a05bf00073fc1c6d0708c1d30074a81d31073c19c844ed37117d713c53c86cc1cf54a047d47f0a71c1cfb73b070d03b91e019f26ea0738c1ce206fed1d41ecf850e0be9388192e56007189ba43b7fad90e413ad43a072f01b310729419e44ac070c5beb63ad9681064c92a81c2c388001cfc071a81c20074b41d3d0749c1d2e073b54c588832d90a0106a988993a4db45e4db984ed4ee1af073c53ad6991e51ec032a1c810a20ca8718041cf5735070b91c87a819ec072800261c94157e072ec1bf446e6f4063e41ca23f22f3068950dc192d0ca821805b070e81a6307099342b0ca854804fc41cb406ca4fb86070a509128c842d4b43b8064943913f036690e542ec8da95a041ca942b42f3d0c01c25001cf4074941d35073fd180fafb6150e414e300c987304ffcfc8fb15f41d213f33ed3f64283ee3f03f13f43f5001d223fda85b32b050f02fc0074801d30
  | 16 => 0x41d6c076d81d24072e81df7077841de80769c18436a1d6012e70678c036a1d01634583f6a1e016f2071dd9ed9f1b91a85306ba41aea67d06a997fae61d0641061e40261cd4166e76f075b58881ab200dba8504192b074f01db4074e9d981f0492e60c824106fc41afc481cbd072f1ab01ce40da8328041cf1075c4183fca8eb3b041a33065b419b6a86cb3b04193e06cf43618ca010d85328047c96eb3b059e819ec0feca78041b2ca7c654a0419b2c65eb3b076bfb1a81001d3a076901daf076d81d755b93db8dbac1abb075e9d896a89ec1d2e064a7b1becec106de763b196816e206b8c0074dc1da1073bc1ca5076b01db3075c96d8c070a1b81b9dba1ac8b06adc1ab866b064a58f9bb569c3c8ea81bb4061d01cfb0f519ad01cb60da86480436a1ce01066b59ac186606ec01da3064b1fd3acc842415ab073841aea06dd3257acec1064880074c81d7c073a81da7076b81d6d5b167a7270708d8d4ea41c256bb6e26ad06ac81ab367506491ae9ba01d3806ab837260e01072f818f5061b868c1cf5060a802614c41063eb6a3ad6c106be002a19101061b0b070bcc6ad21fb418f4075f00074b41d77073941da2075a17dc1ce16b6070ec1aad075b59d41c216ab2284b8722069e00074b01d76076841d671f42c2cc5081aac075b1ad41c3a5fa5f607380a899d12ddc841a77001d2b075d41ce3076801da7075996a97e07cca0b2101d6b6b4070e5af1b85991ccd7ec19286a9073bd7f01c3706ed81bf6070800194c9c15f95a8069d589c6816896998a001d504815a25a46225a33aa001d28075c81ce0071d81d7d076901d635a7073ac19f71f01c2bc1aa806aa41d68073b1ac5a89ae47d9a8dac06a1a941925578074b81aa41ff06bc41cbc5f85f906ecc1bf706fcd699a9c1a7b0668018f10fda7480419a066f1eddafeb9a041aab5e7feb53290721bad6c1dafec8a040075b01cba075f41dad075dc1d3d454e8ef87a94fc2a54f8180622053d4ea23c4e523d065a5bcc1bf606fcc1cb643323e0755f2068c8d8c196d768072c829d08601081cae06fccd981bf6001cb8075ec1dab57f47e6be0a65264627f1a8cb52a0402d50941065b09b86b44e85c00073f41d67075e01da8075c81d3857c537314d4ee47954e82914e5b069f81d3d073b939538139d7c81a3a068cc19e91b8062a4183f5292c1cb106de97b41a2d074a81c7a06ef9d8d1841939065f06f45071d81a754620699c1c7e070dc1c7f0a85418041926068884e03e95058c2c1071805b47f082321aab85e32b041c74486f46071e13a53c00073e41d630719c1d6e074d01b65068b54c4ed42801b765e9069e81d3952306da12f138c1c6d06ee81a2f4e43b3071d81c72081cff0698c1c77071e81c6e071ec1c3c4ef72e4e8001d62
  | 17 => 0x1001de807aec1ea507ab1abc4941dbd073ec3941a2b077cc18b200654260401950d8106498bd3ae590a410096427041e7a068981a2b5b26dfec8086321805fb01a38068acd4ad4ac78196c6a4d7ea96a04d65ca93a049b01d62076a01a32a86cb2b06a1724ec1548621a041a30001e25079bc1dbd075cc1ea007ac01e7a6a4068801de80629cbac2c01de75b34ac078ad40b600b9864048f095ba5aa6740768df84ff9d72a4e8165ca92a06ea4c8241ba92109041a2d06882592c86c10688d2852801be8a93eb2b0419efd8ea96a041bf0019ec3c42ef2bae62810e60be864cb3b04192e066b35fb21a81064e99c80077e01e62079cc1e74078cc3b41a2d0799818700a30650c1e3823f07707b078801e6406ed01b139c1abe074f41dfe074fc1d3b068a81d3e07587b24c8241001df6079801e71078c43ac1e3c069b81b6926c0a10730a7063078d96081ce1071c81ce04e5078ec1dfc001df5078fc1d63079c01ea0079a81e71078c19d019e306abd8bc2801ce4073566072d92981b290785c1dbe078d41d3b6e1d641073dc1a261d4ca410eb341df947a078e01d68068073e11f01e322ef0feb98804a841cad2a0749631a05d24c8681a4dc93a0724facac147000b62130594ec86c16e5749621a041c6906d8d8c6c82c1a96cb2b07f72c8241001e31079881e720788bb7258a41071fc1e2656546f068881d6a074803f29d201073fb2bf6e2812a41e0db9fe6b049fe65439040078ac1e3c078d81e3d077f0014c8481222531074d00194c84106ca819fa00652130799484241078adb077f51074cbb2588641987e65b041e27853962b041dff46b07883723996c1076fc1daeb87e65b046d293214e81edc9609049e1486582c12784ef078b40076d01dfe075b01e2f078fc1e29078c01def633074f81ca507e070c41e2249100edc9705e005210104014c84013b9481876ec9650904bc81c71ec95109050981db5436072840254c5410728c1d3fec96329041df206c9c1a25223072921f2d8a81417650a04ed7b72d42410b7fe5210905886d42c10b4b96e52b0765b94ac1235a4d963a048cc0076901dee074f01cf2077fc1e20076fc890fddff41df2071cc290c86017fb0778c18b4987542904197f06bd41afc067e81de81f80fa8748041e41c6c06ad4bb43071c81bfe3f8c96eb5b040075fc1de9077e81dbaec96529047f96d41afe076f81ab36fc06b801ae9066e8806c8d090600dc965041c36edc652907fad94a41424338a4c653a048f00075e41de3101a63075881af5071f108aa3fada81274070cda950b0fe88001d77077841df206c5eb072901b2227b261da4100c986606d950424166d070b56e82841af03fb076e612548681181c41b41ae7067bf73fada81c95eb2b04fcc0075c01dba077ec1de5077b01dab5ef0656f9071f9a8dbadaa05681901af006bc41db06a46ee778065b41a74075d9ae18ac1abb075901af5132066b1adc1c7d06bed7901b3e075073b81ae406af19a4788193a23613b27edac13f0076f41c3a0648c18a0064d41db4069c87eb6b041b00076dc1b2468f075e80
  | 18 => 0x1062b1f07ab90ec1e6e06bac237e36137d22c07a06f07906ac81ec1941f15c401b90e706be03a4007bb41f37078ec1f6807de01f6207da41f2876c1e26be00cb92404032cc90100cb654041df8074c9ad81e6e0658c1aff07ce01db916806ad81f36067ec1ca6071a81f2a00cb52407b72c864106f070d01e28071c01e3c00dc8700661950e417a30fa7002cc80c17002d880c173406a9c807ae440789c18e4541620b041ae6078a01e292c1ae306d3ce141abd0e5a7d964a042b8cd0187f371481aec07a842f10b81e61001f2b078bc1f3c07db01f3607bf1d8029d506010789c1c2c07ad41da1601f202b907c88ca19801ee933206fc4dbff724ca4146a1324ec1078f50a81e7d664101e2728e0aa061ec007c9c1f6807ce41ef8071062f0190c820107bf01e21077f0b801e230c96418041e24001f2407bd4c481ae407be81e2106fdc1abd001f230789c1f3407d901f2e07cd41ef41ae06a9c3ec49cdfc5a81bf80087544041f24067a4fd81d20078f01d3f06c06fd439802e58cc1ed963290658ee8ac10e4c865429052072e8283fad8ca4136200da87604186f2201e806ac2ea58ca416a82aa079c00214c8413fc078bc1de5078c42d836a1060106ae45c803fb2541fe963290467bbfecb2090402e484c100b9203041aad841920b041df001c9c286a0f2cac174da83a04285bfc35d50601d7e965a04007bb41efe07cb81eff7222f533107bbc01d50dc11bf0618c029d51012760a7531804010c80816ab57b00432060658ec82c1963b21b06e58c4241edcb209053f0010c4001863cb2b0429d04201a4d863a05d2188681d86eb2b04007af41efe07bbc1eae06ef82d81ee107acc1de8006321204186107adc0258c94107af40079c01eba078a01dbe07bac1efb07b941eec07aac1d6163c77313a061a0bbc1afb07af81d3f0ee0e00b107ac01df56aa7659875319041a613200076536041a320758c1dff06f853fc1ae607ad01ba220bbbae58ca41075d8cb41962281af932f0fec84804407ac721f94ac187c952a043891ac007bd0bf0cb01931b87e52b04380007ac41ee207bc81ebc6e63b398721090432e54e01075f81a370d2f12e01d3b2f4a4c963a04bc87001ebe6e200eb65507727ad6c1a4c953a069f254a8100dca4204df8bb0ec00078f41ea7077d41ee807ae41e78132069c81eab0cb32180439c3070b41ba8079f019b3079881d2d73f06a8dcf81f419784b306cb41a2e068801ded06ad01baf07a844db21fad6c1139001e3a07a901df207b941eb6079d5ae41a27070a81c7c070ac1ba6065a418b3069bc1bba079e81e6000dc876048f41c27075e41b28071c8371d520106ca4aa81a36081ab006eecb9c1bbd6f3001e3707a841def07ac81ee207acdad84b03a03881a7e965ba2b052c418af069ac1ea406ed96f12f41e3cedcba29041c2306fc41de6065986c81d7826e062dc190b901d7b181dc1c219876329041de0065e41a2a953b20b052cc196576306c4b5065983f8036a19010650659c1a3606a9c19734c196d6ab475fb29a812745c1db0
  | 19 => 0x4307b912c4bac58c59c02a4c9415e616516706da05a01d2d074dc1b35001fbf7e223816906de01fb106cfc8981d81b6d069dc5a9520c868116a0bc7bb0bd001f6107eac1eaf07ef01fec07ef48d81f7e06dd819b907385a6c1ea670196107e804b45a018fe0b107c812b41ee006fb81d0007d801faa07fac1fbc07dedefcb1f107eb86f81ce007e80207df41df8071d41fa207a94196076b07e95b803c02adec01a714fd064bcfbc1c02f85b8007cfc1ef707ee81fea07eedef81ba658f896e4f401f350a43208041c2d064b481c1d261be0749c1b2f0738c23ec3e21e44fb1908078c794007bd41fb87bca4d653a043fea3fb5a8106a83597acac10fb1e15ba1bf5bca8fdc6a053d8007e89edc1a6906cb8f9c1b293aa28007e841eef07f881fb307dc9ed88b01d231d9881f2d381f7706d901833178070981b34078841e283e607df0ea4dcc9301b280e1072f038c4c0007cd81fa007bb81fb107f841fab07ec81f717b522b06b07cb079c1ebb07dd82f41bc1c73921b20b04182e0ba06ce21da486c10708c1f7100763100495ad0a87318040372a1c1edc952904307dd41ee10698440fe3bf07af0e881cfba7dc86a04007b981fb907da488c1ab107db83f01df807ae81df9073e8007ddc1fb87ac222068f81b233bc06bc01cf937f06ce8da42de9d32cec1001f7507b8c1fb607e9c8801ba3b965419041f2006cd01ebb07bb43e01eb6073d81b2406cdc1b2606ca81ea912c2b0001f2907dcc1ee1079dc1fa407ed01fa507d91ea07f81b240ed066881b3e07ddc1df8066846e8a072a41f69073de61950a41eb6542905952e8ac1079981f68064981f650f20670c7541805a94da41f6a079a04b018e22fe068d81f71079acdb4706ad8ddc18f43b41f008f06513e07c001ebc07dfc1faf06394031d950112306ec41df80f976ca93a051a86c93b051b41ea0001f2007da81e6e07dec1fab07df01f3b77f1f5078b81d686ec07a902b8197906cd41f6e077bc5f83945b81ca007d801e606c1f620718819206a036407d941e6372b127501f6c07999dc01bae009632704d00b93270418ed12d06639f2f73663703ad1e92018bf0799bfacc8241932ba0b043cbb72e8241c86eb3b046e418b70fec87804197f0f9073a21b2a4e81001f61079941f7207e881f73063d9c1ad081e37079d81e3e46307ad99f5d0798018c19c38c18b4001ef607dc81f311eb075883f01ba31b507bb018f5076c06b46b01b20754863b043ac1e2a06bcc1e3c0672ee418320a046dc1b419c1a0007df9706e87ae4c8241001f3b078fc1f6c07df01f6607db41f2c7701e6061e81abd0c96218041dbb06ba8196906c945b81e3507cc04f802e58941075ac1e2f0f60a36da062c01e03f82ec1afc
  | 20 => 0x107ef81e2db9ecb6a059c3ae58c24107ca2e5bacec10f7070eced13dee5ba8ec123d0748c1f24735074b01fec065f01f2900edcb7041c3727872907384bb1bbc2cc76ed0609c03b721c172a060d43281f7e201f7b25cdceb9d8019b83e3eba864904007fc81ffd0a0901fe307b98c848e41f272fa07fa0187d729073941f212fd6ed08c88183977f07d9cbfc007bd419643e0ba8e65b05ca47941f653b23b1001fa507fbc1ef30a0c01ffa0a0841fe04fa2f7667236061d41fe4333074941fe5061e81e22072e81ef9072ec1f222e672606084207de457f907bf8be9ba8bfdbf4c99bf8ca0c9d2f0007fb81fff0a0bc282007efdd76e528123407ec41fe3eb94309041f732eb3a6738066c019b63bb2e62e42e5001feb0a0b01fbc074a01fe13a507b841cb10708019e7001fea07fec1ffc07fb86a45904c4e2c1fbd081fe62f206ac41fec07b981f750ae001f7f07fa41eed07fe8282a07fd01ffb07ee81cb3070b01b6c07ef019f807fb48c01fbf077b8187425ee4ffc507fadd2a58e81158bd0f8deb72bae2c11aa1e3146f3b729d6411ba1b81b9001f7b07f94282607fc02a44bc19f33fb07b801eef2a007bd0007de81fe40a0941fef07fd81fb5073b57d4fe819f31f807ee81eb36eb07ae8dcd8ac2ec207afc4b84dd0f10f42828070a9be41bb606ed47981ff26b4001fb407ee7ae1d4a411e106ed06f0007f841ff207ec938c1f6c07edc18f506aa01cb9073a81ce207ac01bb3370001f7607f801ff10a0841ff207ec41dbe5f107dac19ef07f907d01cf607ed8183106a9c1b73075901d69073ec1e7e07ef01e6100dc86705eefb72a1a41075807e47e87ed4c50d8007dcc1fbd07cac1fee07ff81fef7f226807f841e621f11382241e113a07407be17fc600b9527041a87064cc2b81e671211b40065326041eb60f8876cb3b0418a906da81c3f068d819f207eb41eb33b4a76cb3b041ef55ea66707ad4edcbb05bcf841b8ff92ecd07bb8007db81fb807fe41fa97ed12b07ee81a63073b81fae07ecc1be656a07ec1e064b97a44c54acff07d0ff4fc818290a8653804007fdc20b05e707ea4007dac1fb507c8c1eb907f981ff607f9dfa87f01f610b031607bc01ceb06f8ce8c888707bf01a7c7bb0da7658041eb017906c064e4a141841ef013506aa81e3c06abc1b601365ea069f0021948c106ce819263a25eb069f01d32070f41879069f81b6d0f613816a00dc866041bbd076841aa316700ca765052cc1ee607a80506cb81b2d001f6607ec01efe07ad01fe107fc41fe27e523b660741eec074c87dc1fb406ef8df87f436a1c60107395bec1f280679dc841b72061841b3f63d069d9ed44b41eab064881b6306d941b6417412e
  | 21 => 0x1072f41d09f4283d3a267b063fc286f7f93f507e8c1ef00a0908f81c6d07dc82874060e81981f7b061fcd067b42820074fc1eac309141cae075e41fa807eb41c3907ebc1fb007eb95ec207fbc182607eb07204d419ec00287807df028a97b37b237c0a0b0283eeb6fa3b041faafa3210905eb5e8deb9f8819e9001f790a29828b60a1981a71006421304182930aed1ee58ee82c1067e01ee912f07ea019e6575ba963090428b70028a20a18818a64b647900edca504d8d18bb658c24107cfc1a6b075bc1ca400ff06901d623240028230a1b41fbb0a1f828ae0a1e0287f0a0f818a22f8068b41df9064dc32cc820160283066e063c81d7906f07688286206fc01ee307fdee50c4241074dc1fae7a107d90182c465061c4371d9601295b01f7f071c06076a1533c076a459842109041d340819ff4ae22647106bf0cf0af81c3b3f712b067b402f346f071b01f33218430a04007ed028a7067b41dea067a81eed00286507ecc28a60a1c02877061e81fbf068a418eb068b40219504107db833e2067ac1eeb063f66148424132e43e4354a846b00286207ec028a30a1d01877079d41fbc1f5068ac1c64074b41c3432e0664a743446a001ff70a1841f650a1c828a20a1ccbb0b068841a3107fc41d7707eec02a50c4176ca94a047074a81fb4067d419f90c8943ba0b0419b10fa00283d07d84286e0a1f8286f339068841a27066c0361886010689dea1ce361ba92c17a000ea435058a0007e9c287a067818bc1ee036c066f6ea50c241001fa50a1e1dcee590c24107eac19bd076e81ebd066e8007fac28350a19c1f3e074a41d73075d000a0d01fa20a19428750a19828252bf06aec1fad07db818fe07fc81fae07dbc407da54d8207ddc1db7370079901de0075cc007cdc28640a1d294c8424106a9d88c1b3f62207ea019a562f00283107dfc28620a1c8283c0a18c18662bc070dddac1fbc07aa01c7523507eac026150417b007cc8907dcc1aa5953b32b058a81b3c07ddb25b94ec1d96e53b061f259281076ccdb9d884850d11c49fc1c30a8c953a06086542c1fdc95090400a1a4183d2b3070b81dab46a078e01d672be076d03f50c11b41c2c06fa08614c28106ee400a0981f7407ca828672b1b96e53b04262007da1f841fe3074cc282107cdc1cef001fba0a09028350a194282f0a0d81ff52af67c310e81ff9341f343800c841410719c1fe7078d8a07fe4f80f72a07cb4a983a01f36073bdbf41bf54790c1fad64182d07cc81f3a07bcdbf81f3b3b707ce41f3747c46c2e0b96fe3b053bc007edc282107dbc1f250a0c828620a0ccab1dcc1ceb6782c1c6500e96350402a1d481074d59dc1f312a237b07e98ea01cea00cb4350419be3b83b0a75cb4b0520678419e73b106794ba81b742eb066dd3a819b300fe9350773fa6281001fb007fe8282b0a0ec282c07facc841f2f672
  | 22 => 0x41e690799c1eb507980292007990025908c1b64eb3b041dfb07a9cacc283707aa41aad0a0f070798d5881e61530693e99324ca8187c932a0429210a0a0ef29f72128137f84c932a07b7194e4107ee41b650029330a58c1e3607fd41d6507890bed40a0ea1724ca810029200a4c428f13ab2374ae2360a3d81cb307e8261d4c24107cbc28aa3b50a3e828210028fe0a1b0292f0a4fc29300a3bc19330a3d01abc0a2941ff40a2a558c1abe1a45260b4a75db4b053bc1cef06a843a0287706b98fa019b60028fc0a1a828200a4b4293d0a4b81931074a8d9cda4da13a87f01d60742904cc28e042526d077c57c819220a0a81ca006e8c02d0c80100b432204d90c86c82c1321b10b04dec2825703cc1cec07790283bedcb4290403ad0d41233edcb10907253acec11b03674f0141a674e30a0a41d01d81dcf00a9866042881e019037f806aa4287a4c18a93b906adc2f361bad2c106af02dc00a0fc2923073cc1d2606bb4286b76d060b400a29828f00a0f829210a48828e137b07bc8cf01c7406ddc1dbc364078981de3201dbb074cc1df23bc4eb07da3727acec1a86c94b042b1706ac819200c28780748c02150c410a507ee13d000a28828ec0a4b428bd07bb8ce1d76a12810a1caa132cac10b50a300287f0a3a428370a4a828fb6a2079b41dff6a40a1cc1af40ed4673624e4066e829d207dc01ced069bd488ed41a6ea86cb1b040218840100287c0a39828340a3dc29270a3e028b707fec1dfc0a2f01dd7a01a01db20a1d8292b0a0ecc069ac1e6a87da96a04286f06a8c28702630dc752805d72a52810aca94eb3b041a6627c07da429c1a6886ca32a041a770028760a380282e07f9028f10a48428f2063d41fb4062eccaccb0cb92b8d881a03dc7801d249632109042e81df507ed41db206394cbcca4c86d42c136107facc86e82c1781feb072fc1fec983210904ba45e02836071f0cbc1a2f4ab6dc072e49077c1f1c1b3107ffc1e28078fc1eec077ec1df633d341f7a07994327607fc41af83e3316f818b978286c4a45f8da9eb3b041c63341f620028eb365071b01ce30b4079ac1cbe07396a318ca81a8c932a0771bacec1066a01ea63333320028e70a3dea32d4e8106f881fea0a0ad6dc00a089ac5d881b2907fdc00a1a428b30a0841fb70a3d028be0a394f9832a58e01077981fb9077a019700a0ac18bb0a0b02801ff5077f81e35a95eb3b041ee126b077c01e3a077aeea194e413310028af07ecc28f00a281b803d48dc3728ca010da986806997acec1068ceea594a41068d428ee0a2859328ca81068c01d7607da01e33078f3236a5a81d86eb3b04989ef88d3aa7ecec1063a002cc84c100feca50773fa9a816bc0fec648041e726b80028a207e9828b30a38c28ad07ad428750a2a0688282000ba9370403ad8d410738c1c220678c1fb50b75a2061f772bacec1ba32109041ff30ca632806a5bacec12d9c5e841fafea6fb3b041faf77085ca32a04182700287907df428aa0a2e828a40a2ac286a062b8c9019631f4179
  | 23 => 0x429e30a6a428ed5ee0a3c81eef0a6b828ef062fc1fea06ee02830062cc28a607ab01eb206b0a2a028ec56c0a29c297463107b87f72582410a6d800a5b029b60a79c29f70a78429a73fd5ec0a6b018bd3b2062c55a01c538535d13b4063b15067dc29bb077f000a2e429e60a7d829a60a580ad402594c015f90a3a0286f075d01eae0a3ad0ac28e9063bdad851980a5a01b271c00a5a429b30a2dc29e40a6f829e50a69019e8074d980a5dc297606d9cfe829a9068f81de15a14350a7b828fe07c8298c8424160293907a9469c19b84220a4f03dc1df7425062b41d72a8cb63a0520a398a6b30a49c507ffc1efa42807bf418ec95ba63a06552d8ec14c296306c8aa56d8ec10028b10a6f829ee965ba0b06ea59424126706bf800a6a90841ef600b95350418e40029a80a6e429e90a6cd33ef0a5ec1ff6654e63b041ef007bcc3214ca013fd54e9029b5062f255298ec10629c40a6a81deb0679aea398ec1573067ac18a00a3e7faa582410029ad0a6a029a90678c6cd5c419e9061f82932ea9f63b0400a5c616e98e81a85b63b04032e994156c0029320a5f029ad0a6f429a70a6b8296d066c41cff0a4fc296007ba428e72ed07aa798c84241071fc2971068981b2f063e001cc84c10063101041afe079b0292007eac1cbb87c962a042922987b63b041dbc2c1872eb9650907ae584241071b403994d4107af4dc01ee00c75328042861b95e63b0771f996c15200a6815bd5e76a3996c106dc11ec1fe80a48948a17258e81b85e63b05488283d0a28979c1e77076d0296d00296d0a5f8297f0668828f85b21f30a5a15d4296f53f4afa7c964a0400a5ac297c0a6b0297d0a4f0fd89ac1daf0a4bd1d01c0ec8dbc3cc688ed429610a1e539c1d3f064ec2878edb321904fb42b41e77165078d85b4021cc98100db4350765bacec137406a10287c0ca8328043df6a3acec10029640a2c828680a5d429a50a5d81e2e079c49901da8987eb3b059949fc39028712836590a01a8d964a041ee807fe01cdc142066c41bb60a2901f380c18800a58029710a5ac19750708c1a2c07edc28eb5a50a4ec1fbc5680a1883e08d4fd800a3d4293f0a2b42970065d0206f981e75567548d14c4fd428610a4e828ea064ec1a383c00a3d0293e5a3578079d01a37079e400a4f4296e0a5f8296f0a4b819724ef0a39c019509c10a4c81be207b801e2f7ee075fdd4eb42f4f05645a1078d01a39078f4d0a1d0e702870205890e96fb3b0503800a4e828a80a5ec296c0a4ac196f074f028e40a4c028b4078b41c6706ebc287d7ec6c206f841ebe075f50b41b3a562068dd5fc00a3bc29390a0f4296a0a5e8292a065b81e760788e593acec107194e079b8292e63a00eb535041e2a3828660a38b723a5ac1dc8eb3b07723ad6c1068b41e2c0c8652804032a14c1a7c865a041fef078c802a150815220799037295201537dae965a069720ca810da52180400a5b01f3b077fc1eae0a3f800a380292a0a4ec296b0a3ec193f3b5
  | 24 => 0x107307d982a2500ecb9005795c9403b2610107c8003726081079b8276d32c079c0cc06b429f25a80a2dd2bc293f0a4e878029640a6cc1ef20a5881c28101e610a4ec00a8ac2a3d0a7f003fad8c10a8b029ee0a7b42a200a8b81bbe0a3901efd07dcc29b10a28829b407c901e6f0ec85480400a6f82a280a5d8292c0a9a429f94b3201b01f3e0a7f9c9029725af5b0481efb73472507bc81dba065a41bad00a9856050902a54ca010a5a4ff41f33082824066a018c1ef10a4e41a48bdcac28380a3d828f40029bb0a89429730a8d82a660a7d828af4660829fb0a785cc4196607c9840a7e82c019c1bb307fa018aa0a0dc00a6e82a240a8d42a650a8bc29f54af0a790293f0679028bf0a68c29fa00c87650428a326a72f07e901fe66bc065901fa606507c901dab06fa029fb6b506eb86c82872462073d8283e4a70a0f14061e400a6e02a220a5c02a330a7cc29ad0a2b01f380a7e1acc1db50f007f9419fe0640029b70a884296f0a4942a320a8cc29f24620654ab7c807cdc29f76fd72d5a85a90a5ade0a6f429ac07bac28ab6fe0658802d940c1b98760905ac1c841f2042c7240ed067edb7dabddc802d949c167600b532506932d4e8106ba10c01d3e321760b0400a6c029fa0a5a02a2b0a8ec2a250a7ad295e6029790a7c1bd8021d88017250a6e42a1c82015a00a5883ea1ca01069dd40a1dc1ea187cb95a04032a1dc123c007520204287e6f1064d41fb7075f1ab4fe41b7907bd460a4dc014c81014c286b07dd01f760a2b81ae56a556b078d81f22432ec96309042861a8dc95a04282c062a0282a4750619ffacc42410029a50a7bc293d0a8802a300a8841a2447a075cc8d8fcc1d690095425040194c9410a3801f231c283b07580025940c1ed96509059dbb7254241a8c954a041d220a2801d2b84c953a041c3b074a5de8cb8ff1cecfe8462c62d62267923200297d0a79c29f80a7e4fb829a542807bdc287e0a2800326108107be1de02835739feb65090400a79029f50a6d429ba07af028ef0a5bc29a40029790a78c29310a89029ee0a7d429b45f90a6e070a6e428ed0a0e95a95ac292d6ef0a1b4192406e0a28c66e80c1d673a707e9820659428200a3b81f2c0a68cee47ec00a5e029e20a7d029b327207f9040a680287b07bc8287900292f0a6c91b029240a0e402a1d5810a3dc1d75eb65309041fa20029be0a7bc29af2215700a6d01b693ba3b80029730a6f429ee0a7f829e80a7bc29ae067c829a11f407332e2cff909029b306dc46ec1eea0a6801901a6807ac01fef0a590018c8141064073801f290622c29f70a49c1cfe0a59bb258424106d80f890ac1961f2d8e81077fe0ca586c1072c418b407c88198287407c9428a70673b50a2a41a4aa56dc19bf5e114206856b0a7a13915690c14062ecedc4063bd6a180688018b50a6f8292f5c00a5b829b8
  | 25 => 0x10a1f57d428eb0a807df418a807085307abc297d0a5901a2c0a5e42972101a712f1081bbe3271af22b0a7c81f3107a807dc00a8802a6a0a5b82a7b0aaac2a3b4f5067eea5ae8ec10a5ec1881ead26607e802a3f1ec0a5c1fa41cb20a5dc32ef0a7c01f2f079f87d400a9a0296c0a9e42aa90a9cc2a39069f41aab064c81f3250998292c067a840610a8f819be56f570077ec287a6c1cb1077a01a2942d36807ab01a6e0a5d829772d5b07c47a4c8800a7f42a670a9e02a720a9e42a38069f3b725924152c067f019bd0a8a9f26407df418a36c8bc1c2a06a9d97a7070c07e8c805c47a05d46988ac00a7ec2a650a6cc29690a9d82aa60a9c02a770a8d81a7a4f03ae0a4a428630a5fc28a278307dec1f7c0a8ecc07cc01de7617f01cae070941c240a5c044a7078ac289a63f068981c28360070a41e300a8a5e981a6b07ad819a70788402e50d410a4c899d5e029341f86622fe1a866c16f320077905cc1bb75301e4070b079c297917f1e652a1a422d229070b800a7e42a630a6c429670a9d02aa40a9b82a750a8d01a784ee3ac4aa70286107ab428a007de41f7a0a8e4a597e97072b01b6407cb81f3b0a5b829ea0feb658041fc1f74061fd706fe0b0688c29ec07ca1e8c1a680d5982a660a39d1d828ed1c1e29364363078b8ea0cb4dfccc4f901be72e436f37d06ed4dd9f94da01de20d853180429b77f10a5d81df30a4b0cf800a7d82a600a6b82a710aa842a6b0a9c82a31069d590a7a8283e0a1f4ea429bf07ddc2a364d7dd4072a41de207ea4707ccc1f380a5ac1f41f7220292edc7eb6b04806880292f63d0699599d58c1dbf10207a8c7ac296d079d0296e0029f40a8f829620a9bc2a7f0a9c02a2f4e9071a529570a0f019e00a1ec1dfe07dd41f7b5f5481de00a5d41e24582973098dc19eb0a6d029711ec1ed2fa06ec400a5842a6e0a9f93a01ea10a5cc685380be46fc1bb01e41bd1e0002a3c0a99c2a6e069c42a3e0a7fd50a5995f82a603c1ea1a7d854a041fa40aa07ea198c1fa70a70029f00a8e82a6b0a9ec2a650a9b02a2b069bcc4a14c2838066f029740a1dc29b907dc42a30357c5cc4e0728c1f3c0a5941f3207724287e00c97610429320ec87480419f90a7f09068f8296f0a5b47a5ce830a7ec2a3a06fb0cf02a3c0a6fc1fa10a70a7881fa40a4854a63b0400a8d8293a0a99c2a770a9a02a274e1336079e8192000ca982057b1cb09071f829f900c9633041a2300ecb60042a29061c003fb2cc10a1d92c029f83360a59428bd06c8819690a580293f95cb32a041bfd1f1066f029b807bdc19be070b4296707998907bb000a7982a300a9842a710a8ec2a620a8841a654bb00ecb620429f3
  | 26 => 0x16e13a8078e4ca800a9b82ab80a8982ae90abe42aa906bb59bc283a07fbc2a740a7e81db30829ff07b981fe833e078e036fc002ae843b78fd000a9b02ab60ab9c2af70aa9c1aeb42f43966d0a588036a110107fb3b72d4a41078d02e5af01f3b079ecfc4e8d4c6c82c13ee075f000a9a02ab20a88029b60ab8c2ae40aa8c1ae70a7b01c754f90ab0a3cc010c85010aad429364e507fa02aa75a106a819a01cfa7a80aacc28e30096540041fe20a507f0a3d02aab07af81fe00aab1af0293107cc1fc4cd81e300a5981f7a6f44e24293002d8c941255c8010c4081417530a052e438c2966b653209041fbb653b20b0505cc8281007531204f9a1cf2cac132d002aa70a7d42ab80a9e21258c681a4cb63a052dc2a7b4691765bad6c1ed96529054d403fad5410a4a429d2c12bd2cd2c559000aac81f350a4e81fa24e508ef8dc11b91b028b502a572cac1182a54c601111a43062d800a8cc2a7d0aab82abe0aabc2a6e06ac81cac0aa852c41cab4e40761c1fb40a9cc28210a5c01a6c634774073981dff07df81faf07206c0a38457be0a9fc28af0a9e01fad07aadaa41dfc0a3f81dfd52b6e14e006cb1580db018b54e107ff7657acac1079ba93654e8107ab654f2cac100297d0aaa82aba0aaad4901a28070f01e6037b078fced8da0fec1b2806fb0297637f641b20b042972002a2d0a9dc297b0aaa02ab80aaa42a685220a4ec28750a6c531c1c01fae0a9b41df90a2a428f7072981e6262e073801e3d07aec40a5c19c4296d0a6b02973078fcfd99c10ac29ec0c237937d3f906fa800a9d82aa80a99c2971070ac29750a9b0296c0a5cc00a5e42aa633042b33106fa000a8a82a740aa942ab50aa982a6506aa53fc28760a6ac1ca3078fc28f93ef62b07ae028720a6b9007ea81fab0a9a8296a3650a4fccb42a3007dd828f4068070a81e3a0a5b5d4310c296f420879541a04da93a01c674f407a941df367b002a280a9c82aa30aacc2aa40a98c1aa74fd3b806dcd8a41f6737107ba01be962f07ea41bf74b4078e42a2e062bc19c2a764a67693af7667b307f9028b62f437f373068cc1deb36f069e01df267a3a63675654363b2369078d400a89c2a710aa882ab20a9f02aa30a9893f01f7e1c286f0a2b8d06a07ea02a670ea96580429e5077c81fb90788c28a25fa3b80a3c018c1901cb973bdcaec9b0428e607acc3b21ca01668072a8297c5ea0a6941f3a2710a3986ac30a7d5d72e5281078cc88c1c3122c070d400a8882a6c0a6e82aad0a9f82a3d06a853dc1e6e16d0a90a1b81dfe0a1a8807e8c2a620a798293c065077b8287e07cfc1e3266a07cc99d01dec078b07e0297b07a8400a8842a6b0a5bc2a7c0aab02a760a8f01aa04f62694b20640a1a429a50a2a0707e8429ea07e882a61798881cb407cd81ded
  | 27 => 0x48d81f22002ab50abfc2a6d0acc02b600aca82b310abc01b345aa07ba82b23074b51e83e131959828360abd4283d0f26b60f3075a02a254640a6a8dc55b1bb4507ee42a274680a69c1bee0a7ecdb01b2547d0a3d82a3d0a3d418f50a0ccee138cd9c1ea45250a2958c81eb0074dc28ee07abc28a80a69819428a006cb81deb00dc7420420b00a8cc1eb037207af90ec1eb73a0002ab30abf52c9d32a4e810a0c92cc2a01eb607afc1eb2002ab10abec2b2c0acf02b2d0abb16981e7d07b99f9d29dac8db41f290a0c4283253d07b841f3f0a7dc2ab907f981ee35e70a65700a70a8c0ee9bd000aac02afa0a9a029fe0acac2b2c0abac1b2f5a507ca4e0f30a0c42af06b1079e9badbcdc89bb02074a429a50a7c118cd881eaf07dfcfc429f5002aaf0abe42b2a0ace82b2b0aba828260a9343c885600a0c02aef0a7fdac0282b0a8842a2707dec1fe576a141e3b0a6c42abc0a4ac1df10a98c28280a2f04430653b40b042ab60abebb72d024106facbec1bea0aa8400a09c28260a6b0292b002aab0abd42ae606ca968018700a89cbcc20a0b02aeb0a3c01cba0a3e419320ea07fd94f03b9fa4183662b07b9dfb06bc1f270a4e4ebc39405e70d96528041ee507fd000aaa02af20a9802b230accc2b240ab8d5f41eef0a3c14e460eb0a0a429f86a9074ec29fa0a8801f741018b00a3a02a340a8d4ce01e767018ed0759c29e50c2a6b0d96328042a6b075941dfe4fe3e60f22346330a5ec2a380a8ec2aec063cc00aa982af00a8f82b210ab841b25103a428276a70e5060c4b904982ab30a5e82a3a002b30079881f76071d029d88601002aed0acb82aff0aaf81cb0082ae30a78c2a74072896f41c64002aa20abb02a3a0abf42b2d0abdc2afe0aaf41b210a9d81caf401d83954cc282307fe41de80a8dc283922e0a89c3b402d941410be6a27e206ae81d3400631030402d90d410a691952d8ec10779c1dad00b9533053d002d8404107fe15b019230b50a4a802d951c11f122a00fdcb5044807fdb65090419a40798c1d216eb0a5ea9f6d928107694297b62400dc842041e210a8a03fb61201078842abbd87eb6b041d36126002abe07bb14c42a7c229132002a730aaf42a2b0a7842aee0abf82aef0aab81af20ab853c41ebf5240b606706107fcc1ff40aacd9d029f8079b81f62073d4c102c42c8efdff90fcef81c3006cb4283f1829ff061ee1f725681077e01daf07cf1180286207d8f5fb25a8106b841e63079f4fe028aa6e3078e81aea069982962079c41e3b0799c1a683ec07988f881da73eb079d429f04726b4470002a700aae82a280abac2afb0ab942aab06bbd59429fd006532004293a5200b2079a82a3207cf8807fc02aaf0a4e42b19c01c303ff0ad074882881e7c070f82a77079bc28af0a1801f60471
  | 28 => 0x1002af60aab82a640adc42b720acc41ca706c842b36068a721d50e410a9a819f2073f01b3e07ebc1aae06cdc1a42aa206ab01a01cb206c9000abd02aac0adbc2b700acbc1b7306ac032c2b3400edc85041b630c1ca406bf81fad0acd42aa006bd800abc82b3c0aaa82a600adb42b7d0ad9c2b6e0acb41ebf0ad88ce81aae2428720acc81be7a875439041cb90a09c2ae2073e41fab073ec1c7a0a9f870a098293f0accc1ce9069dc29600aad41cfe0a98a61d902410acb81a7a0c75218041a7a3ed0a9942afd0c2072b0fd41aa506a98bf01aa8069f01aa0069e0d902ae42f9069bc032106ae41d223ff002a3b0ada02b620ada48f89ed6e81cfb071d8fcc03ae4d412b8261265072a42ae12b62ff073b0ae41d202762fb002b350aa8c2a390ad982b760ad802b675e00819ad067941c744e80ab80ae01aa106bb8192b072a02af5066fc2af9072e8bf41cad2fe5b80a8f01cb92742b70a6f13bc1cbb2fa073ac9d400aba82b340aa882a380ad942b750acfc2b660ac941b6907f904b41a1b0be595fc1bb472207d896d968450a1ac036a5c01126075f01eb5070d02a390abdc1b39241eb80fed978042a3a6ae0a98020a8d01aa407cc8b981eb65b52760a9d4fb819e2067801ca52b526d002ae70acc42a7f0adc82b635bc07ccc2abb0a2d428670aaac1db80a2e81e3e076982a740a2c889c28b00a1c0286b002ae60acc02a7e0ad842b710ad882b2106d956ec4a419170ba495ec1bb06fe07cf96c840a19db9c2a360abcc1b36181f321240609c2a380fd0a9942aaa0a8f9ca41ef62fe73307fd82a73064982002b2f0a8cc2b600ad856e82aed0a5882a6100edc83042ab806af4282f067e0286f06b8c1f630a0b82a3d0a8ec2a625ac0f25ad06aec00ab8c2b2d0a9ec2a310acf82b6e0ace02b3f0abf81b62069fc49818540b73d5e55e01bad6fb07ced6bc28631206e40a8cc183f0aad15882af10abc01b3300c9861042a34061b5aa020a8e82a612e072527072f3e80e3071fc00ab842b2b0a9e42b3c0adb02b3d0abf16d9b882a310abbd8d02a6657b0a18428620ac841fe50a8cda9c72700a8e4cb94e15f89dc1da00a9b830aac8021d50c16a87252e80a6c41cb05f657f073c96801cee07abc1ef0002abf0aca42a770ace82b6a0acec2afa5b407cac2aec6e00a1802aa307db418200a8dc1faf0c03258c410a3f81eee181fee016c81eac195f429f200864310405b026800b9503041f2a2fb07ca000ac8c2b640acd42af45ae0ab841dfb0aab508828300a8a41ab20a0c8286407fd82a2b06ae02a3107ce028230a8c82a3007b8d6841eb55a20e3002ab80ac882a700accc2b6306cdd6b41ea572907e91ae41ea70a0e028342ba079d55e01ca75770d762180568819c283b0fed75804283f
  | 29 => 0x41933002b750aefc2b2d0afc02c200afc42bb006fd029bd96b765a0429ba0ab0770a2ac18690a3d419a76fd07ccc29e007f802b683c1eff07b069fc2b38063fc806ee41881eeb078e4ecc2baa0c2bb20aca49a48c87cc2b343f71f5063802aad066fa9f254e81064c01807e418e5002b720aca82bed0aff42bee0aeb52f0ee01a61066e418bc0aea02a41e3e068e02b32077dc1f310a6f818be2019bc064bd70639047c6f47c57a7b6a54241a7cb53a0419650aaa400ac9c2a63062bd8a7c932a0429710aa9c2860002b6d0aedc2b250afa02bf80afa42ba806fb198829028a40700a6d6596d4ec10a3b418b10a6e07069fc1fb80ad802af96f5067cc1a77063dc1a690acc01c346818aa06ec41ee30a4f444b6078a819b33a43a95e3078d82af7077c45a018ad2f91b7576a794ec10a7e41da10a8fc296e41a88283d062f57902aa4062ae9f2d8a81002b690aecc2b210aadc2be40afd02ba406fa18f81f790acc428a00a05002594dc10a6b828e9a64b53b04037260010a6c82ab60a98c2b730abcc18f1069c489baea59641066a81baa0a8e48eda96590428f229bd61f6a5281065bc2b6ab64e53b04a5b906ea4bbd90ed42c10aacaa72cca81219430a041bad002b3e0aea02aac0ade6a5ed4ec10ac9940a6a818e90aabbadbd4ec106f9c00aedc29f90adc41c670097431042965a94b53b04293c063b9085942c100964220400acd82ba00aec42be10aec82b7106ed42d02aeb0a3b59c0286d0a5f81dfb0a2dc187b0a6887d169c1a61066f4bbc2ae1061dc1b7b061d04c82b6c0a790ee46f02a6f062a29f2d8e810da73280400abac2aa10aeb82bbe0aea02baf0adb9ac01c3906cf41cf000b7652042b72072ec2aa3220065950e01ae8065b01ab806a981a75302abf36a0ab94dacc85442c1064dd946e82c1065881ebb0ad985065925ee94e810cb7418041963060f9d25946810a4e07b02ae2002b2c0add82ba70ad9c325cca010d973280450abcc28ab0628418b7066c41a70fea650907a9bd4ec10aaf4bd800ac9c2b710aafc2ba20adf02b625fc0a2e8032e99c10a8ac1caf768741df7061a418ac6ac0abbc28bd42c06f802b63653ba0b04acc29320a5fc2928143062c819ac060a829360a78029bc0a4c019bdd96ea3b0400ac8c2b6d0adf82b780a6f019f20abb01ffe0a4b94c81833b97ea6b0400ac842b6b0adf02b760acf01ab700a65350418ae0aba428a100ea635041a6506aa019a606adc18760a6d9ff8182f0609800abf82b680aad82a6c0ade42b730ade82b3906df57cc1aba2d50a1f82ae70a1fc2b3e744c0296a381ce6d987549042aee07494032dd9c107ed84841f2c072942aa900dc9860419a20a399d901a260a5a41b6006bf4606dac310032e1c01072dc1ab306ac400ad8c2a670adb82b755ee0ac8c2a3c361072882b690ac9c1cbb0a9a8c8cd002af80aac02b730adb42b740accd7b4282f07080f0ace0306aac80a7881cff0a9b4372ea20107ec41b3906b0aa909a01a819630a49028a5
  | 30 => 0x4196d0afe6e994c241075b429ed07ac41c7a0afa018e50a8e829e30c2a7b0a7c65f28ca816ac3ab002a750a7a6996ccac12e16aa002bbc0b0982b740aca81c302680a2dc2b2d0719c2ba507ab42be406cfc193c0a8d829bf0aebc29e7002bbb0b0942b730b0d82c307bc074d83c82ae00a588182206aa82a740ae9029723a6267070bc19326a80a7a01eac063f818ba0a8d429be069b429e60aeb800b0d42c650afd43c5a082bfa06f8819260a8a01be0002bb90afd03c020a89430688c00aee02c220b18c2c2d0b0d02bf3070ddab5fec3bc292f6100bb0ae842bf80a8902bac0a89428ee22d0acb42aa20688c1b630a4c429e506ff4292307ea899029a50779c1ef50a2d01df6071bc282006ae429fd002bb70b0842b6f0b0c82c2c0b0cc2bf26ac07fe430ba0ee5c2ba00afdc2bab064b88b02b2c0aa86d97acec1070a8989a8c1ea70a8c029e306ce818b50a7e890a6e400aed42b6d0ac8c2c300b1802bf0070d1aa82a6e0b80ac983b150afd42a240afdc2821063e82a210a9fc02ea580106edc29a1067fc1ea50a8b829e106fe4293d064986063d029b716992ccac1a7cb32a041da30a5b02aeb0a6b5d2994a81002c2b67d36032c0a28818c2ae9002c3a6a40e60a5a018f20a6a829a50a5a59f0296d33f002c290b0e42c2300eb6530428a83f50aac8a90196aeb63209041bb20afa41a7bdc9fe6b0429b600fe6350418ba0638418bb002ba90afcc2b610b0902c340b0942be4070a19f89e838028e01f12428790ac0adc82be90a7d41ab40a5d01ff50adf429f60abf81bee0adb42a670c29f706eb029e9079e8297c2e90a5e829eb0a4c8297f06fe429376760ac801f780a4db2a7acec10738c1bfe002bf10acfc2be267c06cb42f82aac0c2b230af9c293e0a6d82bb40a4d44d81de50828a306fecdc88cc1e780a7ad9d02a210a6e029aa0a98829b2002c2267ba97cb3b04fb41ce10a3f82aaa0c1fed072c4293c0aeec29ea0a6c01b029a80759d0a54c681064e400aff82bbe678061078a029f2076f82e8297e0aaa02be307594293c0a4e81ce00a4b819429aa06fc4192a718ca8166f336002ba10afac2b390aff02bf60aff42bbc070819d81ef60acb9ca81ee60a8a0014c84410a30b73e80700a2dc2b690a484294283a067941e3c0accc1e3f0a3ac1fec0a7b1b06aac29d952d4ec12c1dae0ad8c192a06f902ba706d0aed42bb6062bc40a9ccc9d942810accc2aee0829eb06e981caa0a6b42a3c067a0287a24da418c193b66b0a8e429af002b7d0af9c2aeb0afe06cc2b700ad9818418fd073060063d01a24002b7c0af982bf70aedc79c2cc2b650a3f42bbc5f30a7a01aa0141ba40add82b6fba9e53b05fba9750904c85d42c107006f0649418f01ff068801c24002b780af882b300ab982bed0aecc2ae90678818a80ad8429e5072902874eb65109047f41f220a8d42a34b97e53b042a31
  | 31 => 0x16ee06e881caa4ff06ebd85630fc3020a5c01b2d3f10a1942bed282b3c0b08c1b2c070902c3e0aef49066f82a76071a42c2106dfc1b770add829290a9d01b7a078fc28780adc9dc01b3e06fc01b6f002bf80b1882b660b1cc2ca30b1b42c740b0cc1b670a4bc1c320fb2c4bc296f0a5e42c380afb01b68242a64073b42bfe0a4d4292e202b29070802bf218306cf019623e70a19faa58c24106b99b903e42c34077bcdc429610add02b700b0fc1b3c0b0f81b7a06b9c1db406ba01bad06d9400b1802c710b0c42c340b08c2c360aabd9842b6c06be82a72721960b042a2206e8019e02a1a97e65b041be0638002bf30b0f42b610b1b82c680b0b85c429aa2ac2e30a69829740b0cc1c640abe089cba81ce80b0ec1b3863b0b0e8ae2ea798ec12be076bcb8000b0ec2ba90b1b02c2c07cd82a7876a0aaa41f3307ced9f490a4ac1c3707df01ec00b0e82ba80b1ec2c650b1b1b9420adf5de428aa07abc381dec18e50a0f01f7b0aed0292a074981d792ae0ab902ba50ad982bfd0adb10a000acf42c6406ba01a2f073d41d78002bee0b0e02ba60acf02c690b1e42c630b1a82c29071b5b76b436125282c3e0a2e83c440b0b8af0ee0283a0af881c7b0acfc183b3a70aeb42bae0b1f4032a59010af9cee82bb10a6ec1bad071801dae4250a0d1fc41dbc065cc1ebeeda8759042b790b1e41933064d8cb02b620a5d429e26b90ad8cee0df0dc81c3c3a80aaf41fbe7fe3a43a60b0cd7c049800afac2c660b1d82c261221c40b0ac2a370a2ac2ba00a8e61ea58e812bf0dc87380419350abe800afa02c320ae802c630b1cc2c640b08c3fc40a2d03ac2ae50b0a018a30a0d02a360a4882bac0c20add41a2d07a9d0b81cfe07cfc2bbd0adcc2c2d002be70adfc2c620b1c82c630b0881c666bc0a89ce0fe0ea0a0b81bed064cc2a330aeec2af80a6d42bf106fc82c2c07ae029a00a8ac2974070dc192a0a7881b6b1210a781ad018000af982c300adf82c710b0ec2c620b0841c656bb075bc1d77075841cfa677073f03a420a59c2c26070d88943b1acc1ea50aee82c2b0a8d02bf00adcc2b710a6d029730a898480297f7c29e10a6fc00af942c2f0adf42b330b1c02c3a0b1842c2007191ae840fc0e80a5942c25075b81d76073e01d60073e42a310aee42aaf073ac1cec231070d4297c0a2d5ac82b3c073b48d41c3807a982b36a87b53b04207a8c2a320adc429b10a6c82a240749c29f10a6dc1fb30a5c81cff0a5c41c3a7400af8c2c2d0b0e02bfe6b80acfc1d3d075d01d6e0aeb02bf00a8c02971071e818bc002be20b0b02b7a0acc02c3d0b1b42c370b0f82bfd07185adc28f9062242c320e50aeac29630b0881f41af50acce1f2a5a810a0b42bb50acd82aab065b01abe068842ba50ab982bc2c230a5e02ba93ab1ceb81a68181c28
  | 32 => 0x10aff01ce31ef0d84108047bdae41d64002c620b2f7fad4864173da63b52b041f6d06cff72fa96c1069e524c00b0f82ca80aeb02cb90b3a42cba1757c1efa6a007b8564c1eb90a0802cac0acb42ba40afbc7e81ab8068a02bfd0a585d0ad84c06ef02c7d07294608373a002ca70b2e02c780b1f42bb20a5fc2ba00b0c800b0f02ca60aea82cb70b39c2cb80b1dcae829ef653ba2b041fff0b0f42c7b0a6982ca96270afb01bb0077e0b0b08cdcae994ca410b1fc2c72002c390b28c2ba70b3902c7800feb62061ffada8116e602c206660aa883e1d06012c1d3c0aff599c03fae9810b0a01a74a97eb6b0400b0cc2c7d0b2b82c6e064b56841c6d0a6d02c7356413b6d8ca410acd41abb7290ae9d9d42b7506e9decc03261581002c300b1e82be80adf82cab0b1ac18b3071a41ef50a6c42b210a2f01ab7065c41cbbc96ea5b043afa9484241077ad8ee94a810699c00b0b02c760b29c2cb70b2842ca80b19c40abec2c6c427070d01a2c069d419780610a9ea1d6a4ec1062ac28720abd82aeceb9532904a07e8d5f000b0a42c730addc2ca40b2942c64072a1bf82b7a0adbc1feb0a9d42c770abe028220afc82c69202b3a0ac8c1a74077ac2a76071882b6c0aac81daa071b92e829e50adf82af3241ebe0abf82af40dc84180421cc860107a882aeb7840a48c1d3306af18e01abd419320a058cad42c11e467c07d9c2bac002c6e06ab55c81f660a2c3b2a59641071e400b0882c6c0adc02c770b1f82c3d076ac1db3075f41d6a0b1c02af10afac29a3074a01d3b0a5f81f33074a82af7849321a041d22071d01e7c5736320adc82af90a9b81dac074b400adb82c750b0ed3081da9074cc1d260a6dc1d28781c730adc400b1a42b6d0b2a82c740b1ec2c3a071f9e0a5d84d919c2c6f1224880c2c3f077802bf3402c29070a81b7f2ef2b80b29029b60a4f028ae3c29ac071bc2b7d0a6c829630a6d5b802076f0bb41b652ba2e90b1e01b6b2e5002b6c0b0e4d2bb0a6c82bfc0adbcae81ca906e8c2c6f002c670aed42b6b0b1e42c38071f1bc82b6d704d04810182c3d0a1a42bf1382c27070a02c620a4e82be106b842c2a0a9e81c6d0b0941ba30ade430a4b42b6e0a5a01b6006fd8fa81bfc0a1f02b760a59d9528cac10ade9ba42b7322a3eb06fcc1a3b06cecfb000b1942bb30ada42ca60b1dc2c36071e9bc02b2906f9d70fe384082b770a19c2b3e0b0941c2606dec1db80adb01b2f0aefc1c6b06df81bfb3f407298292b0ade02b7507984287a0add02b7922906fc8fb9da5ba0f9800afe82c640aec82b680b1d42ca50b1bc2c760b0d41c796ef072acba14801be6581c3406cf83f4d0c206cb81d603a83f20addc18300a1982b3d070951bc19a50aef81c6a6290f706e80c8c1e600a1e42b733ed0ade01bf10ade800b18c2bb10ad9c2c740b2902c6e0b1d41c78
  | 33 => 0x10b3dc2b230aa8ccd48101dac0afa02b250b0ec2cff0a7e41b68072fc2cfe0fdba88042cab0b2a7aea58a41070d0a0639c1b692000b2d02cfe0b1b02c220b4bc2d3f0b3bc1c231eb4c2cf40aa80cc82ba006cf42b220a7ffaa7edac10b3caa1fadac10b29f73faa281078bcd1e32bd5af002cb00b3e82ceb0b1e42cf007d06ed01b39a97b65b0400b4a42ce96f20a7e47942ceeba9e65b042cf50b3d000b49c2d210b4a02ce70b3cc1db4482d3850b0b3b3aea54a410cba848042cf96f60a5902b791bc0a08c28426e93a46f318196d002d34ba9fe6b05b9b1f6e5681dcfba8a043f71d201002ca40b3b82bf20b3fc2cf90b4802cbf3726700a4f82a250b3901a81d790b0a02bf906cd42ce906fe01bf306fd81bf4002bf10b3f82d2e5ef5f366f0798000b3b02c3a0afc02cfd0b4b42cf70b2f5ddc2c2f1460adb46e4a082ce20a1fc2afe0adb01e01e2b0a4c02ce70af949e02c2d117c97b81e3f66e002ca10b3ac2c390afbc2cfc0b4b02cf60b3f42cbc07481dd8415b882b6c1b8242a210b38428b607be42b720a1f82b6b0770a8a418a5070be592e4ec1078a41cab27653d6af070d81cb9070981cf0078f42aee6a10a7f8287b0a2b428a06a20a2901b2106c882a696a30a1c5a902a73002ce90a2c419e2274002ce80b0d82bec0b4a42cf30b3e82cb9073f41fc2c2b1b5082cbe07dd82bf60b3b41cef07de02a2f076c0292c0afc02aec079f029230ae8c2c6f3375b50b3982bf30b1c8ac81c60072a42ca806ff82bfc0a4c01cee0a7882cf733f73f3640a4b81bea06eb0d98406f901e3b002c7d0b39c2c350afac2cf80b4a02cf20b3e42cb806fb02c2a1b41429fe0b2f41cee07dd44075c82ca307ddc2bf50b3b02a2e0a4ac2bef6e80abac1e7b0b2ec2ba206fb42c6eea6321904db02ce40b1c0ac0dcc2ce306f85b93aea58241360078e0d9cda400b1e82ce40b0c82cf50b4942cef0b3d82cb50ada8799aec2b650a7ec2cba0adac28770abd81c02ca00788c2c6f0a4a09c01b6906bd56f82cb7002c790b38c2cf40b4902cee0b2d1db81e850a7e82cb90aefdae82b64075b829af1ab0a1d82af50ad8fb71d4e41070a42bbb00c8712043f71c601064e82c6b064e42bf0002c750b2fc2be30b3c02d200b3a82cf10b2c01f310761ac2429f60b2d48bc2ce30ad901b41a81b785bf0ace41d6a06de42c26470068fd0b8c0755e706e0c841080432e10601a84b63b041be10a6a42cb922f00ea963041b340c8741807a98c42416a084ba63a042c6133c067c41e2b002c6d0b2dc2c250aeec2ce80b3a41cec7621a407bc01f2906e062402c360a0bc1abc0b2ec2b3c6320aecc1941a370acf831d94a012ea06b0ad842bfd00b6327051981ac2b6e07b9bb6a1da414230a5b419e632800a9653057067d02b3dedca659045409d019f4065b42a3c84d963a0418f200dc877056808b4181f87ca63a044002c64
  | 34 => 0x4b4c9882cc1a82d6b0addc2b790aff520a5c8f0aff040a3f42c250095327042c220a28c29b8da9eb5b042ca106e802bfe0affc00b4a02d720b3802da30b6cc2d637fd00edca3045d08f8198014840c1073dd8f02d663f40add02bf80a29403b2e9010076516041ba54e9738077842bf90076210042bf90afed2f01e84a87b52b042a390b1e000b4842d7c0b5f42d3c7f60a1e42bf06370abd53981eb263a002d200b5ec2dab0b4ec1dc2b6ceba8769042bf900ca842041a6a06be82c27076a400b3f42d790b4e01b779652109048cc1ec2ba80ada02beb0c5eda95290400b5d41d79074fd3d41b65002cf90b2c42da40b4d01d7847f07df98066881d71077e82839075c81970075cdbec1b7a002cf80b2c02d730b68c2d3350222f5d8c42b640a0f42b7f0b1f41b780a1c430afc81d20069901f7606dcc00b3dc2d610b2bc2c650b5c82da20b5cc2d324cd22e07f076582a770b4dc1d3106b8432a54e0100ca952042cf34c28e30af9c283a0adf02bf806bf42a730076437042c7906dbc1af800ca9660428ee06dcc1870069e428ffedb2109042d7f0a3ca9976cac10c28e7ba87439042ab50a3842d375ad0aae5bc428f4002cef0b4e42d6a0b4a82b760b4d03f21d2010a9b82ce3076a432194e014af074cf23f69a817e7772002ceb0b5982d26222073282d2b0acdc2ab10aac030ace402a59401073c828240af9000b3a42ca10b5902d740b4901d680a4c01b640b1bc1a35220202ab10b4a42b350a0b82bfa0af8c2d2e0aac828620a08c28ba06da49b428241a1f729a81074e01b640ab841b6c0aadc1b6b06d941b6afeb5319041b666ad84c653a059ec00b3942d2f0b1f42c330b4e82d2007591ee81e6e079d41e76079801dfd147f040a9942a660b4941deb0b2d0196507fd81da0074d41b610b3ac1d3e0acc428250a0a828310d86538041dec0b4a41d3e074de1f2a56810aef4283c07ff41b6306d901ffe0aaf01b670aac81b6606d801b6506d8800b3882d2c0b1e82c300b5b42d370b4f82cfd07585edc7e41842a750c2cab0b4882b2e0a5f02aae3600b4c01e6b078f02bf0079cc1e3d74dcb3a042b2f0779c1e3f07fc81b6a0aeb42a2c077882a2d074e81e6c077a41d3d074d01d3c0b0c81d3b074d82b2e074dc1ded773077b81b75201b6207bfcab42929002ce00b4a82c2e0b4ec2d6b0b4f02cfb074fded41cfa1f70687c2a730b2a42d200acb0297a0a5ec2aac33e0b4b82baf0a2e5bb82b2e782d2c741e7d0b2a3b6ea5a410a6219b42d2406fa82ba80b3dc2c340b4841d2406da01d260a6ec2c3006ca41d340acb01ea1074d41deb06dd1dc450ac904077801b7526b419530a049a49fa136a4e816f60aa8c006dc1bb0aa04002cf6074e9ec029230b3ec1ef9074902c30074cc1dbc074d1baf5fb25681081d360aa9000b4d19817c82bbe6f06ee0acdc00b2e02d220b0982d330b58c2d2d0b3cc1c270a7bc7bd706900c8742042a38
  | 35 => 0x106fc800b4c82ce80b7d42def0b7d9a801bb40f90b906306006d90ec02c69079bc2c7d070ac2582c6b16d544f0fa028a70c00b39c2df40b891d914e5d941f36002d300b3982df30b7b42df42af0b7061780321d00106d84eb42ca90b08831d08601079ac2c790709d0d01b7a0c2c6a0b6ec2cec07396a5bad6c106ecc1bec168074442dbc06ebc8c41f32002d740b4b02ce20b7bc2dff0b7c02daf077cc2aab0b3941b3e1b40b30b38ce0b2981b7016d2fe0afedccc2c772ff06fad0c82c68849721a04407cc1022fa97b52b042b20077f42d650b1ec1b39d8eb97a0400b4a02deb0b7942dab06ea81cb6640148414142d0b6bc7fea9659042c620abf361fa96c1d8ea97a044fe5d294ac197ba52a041a7a002de4142c60fea5209044a800b59c2cff0b2d42de20b78c1de60a9f829900b1e4580bc42c6a2f24252f30b0ec2af5101f2466d06e85486e82c187ba52a042c3c138127002d640b6fc2def0b6e42d7f0b4b01e6c27b34a0a9ec2da487cba5a05bc6e948424187a652a061f294a810f9dcaeb5b061f298a8106ed6e9884241a96b52b041868002d3b0b6942ca90b6d82de60b6c02db70b5d81dba2720e30ba07a102d240aaf02d7b0ae9c28330b2cc2daa0a7d5da48ac1ba00af9c1ffa0af88282b078c01c3f0620a0d41e6d0a7a42aa61700a78002590c0106ad82cef06b94fe0e942bb707cc82d627b1073d1e942d7022806f842d710e01e30afd41d62077942bf700ca97204efc7801ae51e1230002d380b3c02db30b78c2dad0b6d02d7326f0e00b70770c2d78069f42ba40ae9829f20aefc28280b09df0b3ec8a01ff70b2c02cfc068b428af079a829e60a38c2cf80b38c29bd0b5b82ced5bb42d3a30feb938041aa37ae3bd0b1c01aa91e8224002d360b3b82ca40b6c42de10b6c82d711a320b26d0750c2d764240b5b019bf0ae902c271c1bb006ec5a00a965604c852ec1fba077885d41e364419c19ac5ab065737064002d340b3b02daf0b6fc2db00b5bc1db326b0bc0731a11890b5d02ba00ae8828740b0990882d6a6c297b1430abe828af06cd02c2e0b0b029e20b2b02c290b0a8296506eac1bac31bd01daa74da93a04286f076b0b8c00b4c82cea0b2802dad0b6f42cf20b3c45c81f26269066ec2b7a0b5dc1f01fa90e7072841ee40a3c82c2506ea7aa7ed6c16f00a033d0a10ad002d300b3a02dab0b6ec2d6b6829772670b80b0842b7c0a48870ae8c19620a2a42c2a441a7c0a99d0942ca60b09000b5e42ce70b6e82dab0a9b8021d0dc12650b60ad06d062ac2c311650a5d429bc0b2982d7c0b2fc5ba953290428ff582bfe002d760b3902da70b6dc2da80b59c5e422630b406b0b5b0fe82cb70ade828240a1c41f360a5cc28263330b2902d7a742cbd23606eb199400b4ac2ce30b6d82da70b5982d61
  | 36 => 0x65b2e96810b9f42db8ba9651906e94c8641079e419ff0a5affad44241ba95109042b81e028f4070ac2cb20710a59363a99281d8eb54a07a9bed6c10b18800b7a02e630b88c19790b7bc44f1067e590ae86c10739bb72e8641002de50b5f42e600b98765ba96c13ab07087b6595241eb53209042da50b69992e94e8127b06fec1ce0002de00b8a82d780b8ec2e3c0b7ec1e3f062d580b4f02c2f0b8b02da90ad8401d0c8810b4b82db50b0b02e2c0b1f500abd81970149e82d66481bff0a2901b6a060d930b6882d6c0a88c1c66065e02da306fa42a7e361643b51b041b7f0b7acbd97e53b049f02c3d631b50b042c3f072a41e73068d42ab82c1e21002dbb0b8942d730b8d82e370b7d818b04c1fb30b78c2af20addc1da70b0e13a82cf8072e42d370acf02dfb2c2c3b0a9e829a90b0dc28f80a7fc50b4ac2d680b6bc2dac07f881dfdedcb41904cb94ad94ed06c10b0dd8c6d02c1072cc1ca5076e81a310bf0a8a000b6dc2e210b7c81e36062b0f0a29c1da30b3d02c2607fd42da00ace07078aed950c6410a95428042c223f40a7e41d0c42010afe41b3f0acb41cb5829531a041b3f079a81a2ca8d972a042aae077dc00b7ec2e2c0b8b42dec0b1a8ed82df1078942da20b69400b7e82e2b0b8b02deb0629419290abbc1d7c0b4b02bff0b7c02dfc060f0193c082c2d0b6e02dba0b6d81df63b5078902da10b69000b7e42d670b8a82e3a0b8902e2b0b7a81e2e062906b41bb30b4db2a5952410649c2c39edcb519041db706fcc2bfc0b0a02d70a95b51b0428710b5c028b40b6c829230b1c82db6076dc2abc0b6e82db9077f01965632b51b0419630b6f02c6f061b829230a0bf63b25281002df30b5842dfe0b8943a01c81bc20b1ec2df70b1f82df50a2e849c1f32002da80b7c82d600b3d82e230b7f42e240b78c1e27061f42dbe10afc4c039c1c41b82d71076c82bf70afd42bf4076c02c770af0b2e42ca206fc82ded0b0c42cab265ca96509042d2e1a556707acc2c7b0b0881dfd0b1e01b6e0a0ac1f213e406ec5ff8cf9ffc1b372f94ac10adb03a8cc5607a9c2b347bc7fb7ff002d3d0b3cc2e200b8c02e210b7801e24078c82cf606dbc2ab93bb10af04903901b81ac2de50759450b2d42a02c770b1d02c7a1ba1828bf0b2a02c6912306c844f918cd0a1e81b302c2c790b1d8286a0accc1c2c081bfc1643f317607c9028b27b406ebdffdff400b6fc1e2336b0b7904fb61fad6c132e002d3a0b3c02df70b7f82dbd0b2d02cf306db0ee04843841ac2ca5081e770b0a5180a0c1c330b1d82c730b3e0b70fc1d841bf9002da10b7ac2cef0b7d82dbc07ca81efc064fc2b2207aa0193c002d380b3b82dfb0b8ac2df50b7f02dbb0aedc70ff0bf0690b3c41b6a3b60a38c1f3d0b09c1e750b28c2d68560a96ba5b041c301370b1c1e13800a53250421cfb01bf573d298073b42de3002d350b7e02df90bc0630b1bc2c6c0b1ca13294e8184ca63a05d13c
  | 37 => 0x418b10aeb8293f0babc2d3f063baa58c86410a6d02b6ea653219042da3e653219042ba90b7842afb0bae01dec2a406ac02e76079dc2dbb067e02e620b9e81ebc0bae5fb02d2f0b698c06ad02e34ba96109041abd0b9882d32532961b042e660b4c020f00b4b8afc2b6607ac42ab20b6ec2cbb002ee40baf82ee50ba9029e10b5a82d2306094e0adbc19b70b7a8afaa52d8ec106c085cc292a079c02de7002db50ba886ecb0b2e02ea706dc02db80ca9428042dbb00feca7041ef076dfeb6109042ebcc8eb94a0650ad86c1002eab0b6bc2ebc0bbb02eb60baf42e7c07d9c1e6b07ff81c700b3b02a2f0769c2ea10b6d41f14bccf1d9c2e790ac9658ee86c1961ba0b042e690b9b02e3b0b4998cae86c10b8f02d240b48baa7d96c10a6d418403615101075ec7842e6b94ba63a0650a986c17400b8e42ea30b7c42da70bad02ee40bab82eb50b9d01eb80b1078942b7807a079cc2bba0b9e42d290b6f82daa0adb4e07cb819fe341aea070f49ac7c428fe0b7987c82a270a6f818b80b7a82aa50b6a02e2f0b7f42ea6076fc1c803259101073f828311c1f3e07fd41cdcf81c724930720a6d540a5815142cfe076e01e63075f81ea80eb616fa53209047e5c0a59018660a6bfadbe96c1d8eb64a0400b6882eaf0bac02b01da30b4901c724955b236e52810b59400b7a82da00bab42ebd0bab82dfa070d8190bb98b41a630a6bcbbc19c293a068f03076842e790be0712fa07cf3236a52810b58c00baac2eac07abc2cf60a3d4bb18ac1e3b076c01ebb2ed07a8020a6a029254b3071ddfc01bc00b79c2d7d0bae82eab1e70b4e018429fd0657029ac082ec1981c6e0b2a019c006206d64bd81be3002e770b9a028250b8d41df907d002e2c0b9d82de40b5e82ea70ba842ea80b99c1df80b5f518840b9b01f210b8c82db923e0b8d02ca9077982e360c1d2b082e200b7f42833077801e6e077841d2c074c800ba982e6607ee01df7074c41e7f079c800ba942ea60b9941de1077802e6a0778c1d6d0b7f800b9cc2de10b5dc2ea40bad02e7e0ba942e6407aa028429f70ada02d7a43f069901df50b9a42cf9062a02d6607bf91a01cb00b8bc2dae0a6b82a750b8c41bb40da9538042db90b7b07802d770b7f81dae1e10b9d41842bf90b8c81e330b8d82b38079e173ae4018dcb81c62075b94cae86c1965ba1b042e429a3951ba0b04292d0cb8428042cea13a94c86411e51f50a4c2532d4e810a5e81e400bab02e760b9f652e94e8184ba53a0432e50a010a5d8bd8ea94a06e5ba96c1942a51b07fa944241002e630b6c42d670b9d02ea40b9d41e7807ed8a0b290036a60810b8986c01e02de02b42aea595241281ba21b007a8829740b2a82dba0b480c072882dbb0a3fc1df70b2f50142d3a58b2bf070f81bac074ba50ad46c1a63b51b0763ae528107a0a5b000b9b82e6f0b507828296b002daa0b5802e6d0b9f42e6e0b1f429e01aa33ad908641066a8c0b8c01fae
  | 38 => 0x42e630b0942932002f2d0b8c42efe07d882bf10b3e02f230690b8e02e640b4fc1e630bbb41eee07efc2c790bbc01f33068c4ce168050b8d02e6287a532a042d2ba5cb63a042ebdd8eca5a04d002f3a0bda81ee70baf42cf50baec1e6418707da800bca02e2c0bda42f3a0bbe41f3d1360ba98e0aff42982efe0b6b82dfc0a2c819210afec2ee6ba96219042be206f0bca02e3b0bca89702beb0b8b81cb94670b68c372102010624670b68c2b360b6fa1258c2810b4dc1c7aea58641381fb65ac07d9440b4e3fae58641065eaea54c641078f42eb60b3b800bcc82ef285ca63a042bfa07bf4cac00bbfc2f300bbc01f34066a82e310b4902cea502ef50b4c42d2643f0b5ec2bf20b7b41fb14fa4600b5f02db70ad902defeca9619042d240b8c8197762afec961905395cb63a042bf607a9c1973002efb0b9a42dff0bcf02f2d0bbb01f300669829a20b9e42bf00790bbc42ed62950ba8840ba94021d49c10087427042eb90a3c82d75682ef10b89028f1402e207c3fc2dbc07e9428f90fb07c9028ed52943e06c801eff0b7901ea407c941961002eae0bbe02dfc0bca42f390bc8c2f2a0bba41f2d0668c2ebc0a4981de60b9d8286c142c2f0bbb82d2b0a48c1ab45828ec0b5d04442d72501a740a68c2ebb6fb56e98c86410b6c42d66133074d10f372bedac107bf02dfd2800bbd42df90bcd82ee607ca819a00a48c2eeb0a7c42eb8078b82e270b7f07a41abd07ad81e2b07bec1f361c2e25002ef40bc982ee50bba82be70b9ec2e7e0ace402a58d413c3001ea8066e028bb4800bbc42f230bb88197c0aedc2ee70af902e780b9ec28e40a3a428ec0a3aaea4c42410a3b400bbbc2f210a3e82150820107de829740b0ac1e29077c01e2a076d59cc2bb44ff0a3a400bbb42efe0bbfc2ebe065e02dff0b3c828ae0b59c28fb0bac02ee30b9d0a0b69c2be00b9dc2d3c07be02b320a38428ed07de41aa94fd079e01af4064d42db807be400bbb02df00bbf42f2d0bbf82ebd07c8419770b7802bb00b2dc2d2d0b5982e6a0bb8880b7dc2be40aefc2b310b3f82eac07ab41ae60b6e81f7e0babc1ef20b6f090b9e58cac42c106ba42ee0067bc49d7dc1af306cc0196207ba02aab0a9f42df20b8802ce8002ea00bba82dee0bbec2f2b0bbd42efc0baec1eff065d43e2ea5486410b58e132e4e810b9982bbd0b8b81982bff0b5b81cf8ba652190402610cc10bba4cdc2ea4069881c2739ba480ad902ded1c2ea60ba9440aeb42baaba96319042ea8eb63219042e7107b8448000bb8c2ef50bad01db10bae41da900a9545042e6cba94319042e680a2a81dfd002ef10bac42eb60bab82deb07af46002e750bafc2e2d0bbc42eb007bd0196a0ed0b7c42ce40b2e8283707afc2e22659532a042c2a0b9f261f2d2c10b3902e3c0bafc2550ca010b3cbad9486410b2983842f01bfd0095422042ab40bd070942be90adb02f81d7107ad41ae90bf002eb90b6f42eea0bbe82eeb0baa81eee0e70a8f42b29
  | 39 => 0x10a0201cc2bfb0bee028620a6d53066d01fb0e6543190419aa07ec46e3723f9ac107efb994c4241eb6310904be82ea2501b6663607dc029252ba2aa074cf236e96810700bfbc032a55810a6901eb9079f81e670b79800bd942faf0bacc2fe00bfc02fba0be801a3a0afcc2ee107ad02ce60be942eb6079e7aa58c6410a0e42f6a0ba90790b078cc283a078a828ab0a6a42f39442ebe0a6ac1e7906ce81e7a0beac1efa07b9c2921002f630beb42eb10bef82fee0bee02fbf0bdf81eb20669baa5886410b3882ce30be88026188c10a0d82f320a5a41ee7069c42f360a5bc297406a981aa5ea9431904032189010bdb41b3300c8720041ef8636eb8754907b71d524106ffc3f71ca01002f3a0be902fb50bebc2f751b20a6c91a02c7106ac82f7a0aa8029a30086543041f7d07dfc1fad0b1ec1df80bcb820bd981e26078901e25002f380be882fb30bf8c2f73073f41e7c0b2e41eb10bcf81b2707aac1b26002fa10ba942fb20bf882fb30bdc81fb61af603fc2f770b89c28f40a4ac197a172625060f41eed0bcfd3652ba1b043a02fa1061b42eab0be8c1eb60bd801f610b9e41e7c0bd902cec07e99507af02f270b1982f2a441aae06a90c0b3079b9d062e01e6f54ba63a041eba0c1e380a9ec297a079b02ea70afb1eabae4c42410799800bdf42fbe0bdb81e6beb96319042f3f0bdf8a3a707a881e710bd901e7efa65439041e6f0be92a550c641eb9fa6b041e6b17c6c1e7871953a8ec1fe631090773f99681002fa00b0e699508641079a7fa98c6415e40be8aa55086410bc901e74fea96190400bdc02fb10be882f610679c5802db16fd0bd983962ba1b042c620b0a82c330ba8c3982c690bcc83a000bdb82faf0be802f3f07fe81e330bbe0296106bec29670b184296b0aecc2bb20e5931ba0b042968002fad0bdf81a620a4d650ee86c10a7d000bc802f6a0bdec2f7c0bcec40e80bd801f200790bb902f2e0bca82e75876cb4b0596d0ca8107d8000bd9c2f780bea02f790bce01f7c067c85d42eef0bb943941802f3d0b7b428428f10a9d42a600b7f8021d0cc10b6d82eed0bc902dfa06aa02ef00b29c2b8187c008543304f0e00b08590cb542804c07c882941e7a0bc901f250bca01f6a0a2079981c0032a550107f0be842f261cdb82f2ba54b63b042f6bdcfba5a042f7b2700be87f98c8641dcfeb5a06d5398ec1002eab0bdb82f6fba9eb6b0428ff07988296a0a78c1f7d07ce41a600b7f89dc2eea0b7dc2dff0bd941eba260dcfea5a042b63a54eb3b0400bbbc2f390ba9c2e3d0bda82f2a07db819e41670b9802e7c0054212042d3d0a6fc2eb70b1bc2e6a0b1e42d3b3a91c032d9581071e040b6981c7907abc4e41e250acc402d50c410b4f42d310b5b1ce44dc1e04e5ca50c6810b1901fa21390af9c1b6407cc04e800bd942f2507da419bf0a4a02d39ed95439042f290b688347807ce400bcc82f640bc8c1f3c0aad82f280b8f42d640bbc81fe40bbd4433d002e7f07d9819bc068d429b807cf02d36137202b630b0a01b390a4c82be300da9560400bc8019ba4670bbdc2f380b69403729501
  | 40 => 0x42ffa0a0f81ab4237070c4f341b7600764260470b2b019ed141d2a0b88c2e270bcf42f3f0aee82df30086533042fe50b6c02dfe0b7f50a14c6810853108041c2c202a63075b800bee838240e19438360a0e41aaf0bde4fe82f7a0e1a42fb806cdc2ef80b5841b710b4e82dfb07f942cad07ab402a54d410a0a42cae0b2c18d04d1dcc2caf066f42cad0aadc19e0002fb80e0882f260e18c38340bfcc283706ab428be0be9c2ae90a4bc59c2cf7542d380bfe038650075431041d6ab9842190428f90b3e01c270b7ac2fbe0b6a42df60b7dc2e340c2076c028613f60bed18c41fe17700a09819ba002f2306aa82f260bcd02df9002fb40bc882fef0a0cc1aa90b8802ce806fb01a6c6360b7e428240aff02ba306abc1aa262f002ffd071881aa50a4a81ca2002fb20bff02f6a0bc80382d0e0f42fed0a0c57da61d086410b3c02faf0bcf82d325f67ec073f51b01b260aeec1d3c202f350bee41c3d0b7c87064dc20708daf81c60065c029280728000bfe82f680e0ac383b06a948a01bec0bff42bab0b1fc2fb800542110418a10a68c2def0b5e829a40b2801a6e07c88da7c954a042fb800a742405ca18c68106fec00bfd42f630e0d82fe60a0a82bf50b2882e290bfac2bf70b28070aea02c7e063a81c3a06ff400bfd038250e0d42fe50a0a42dbf0b4a02cb8063d02fea0b3b02eff064c050b39c2f7f066e41c3907ed42c6efeb6319041bfb07fe41af706b996e42ee114193b0b28000bfc838230e0cc2fe30a09c2bef0bcb42d200bd9c2fe80b3a82cb60b3961f6e56810b7d41d8192ded96319042c6a07fd81cf207cac2f250bc9c2bb0070d41bf806b8d6d82ebe0a742080419370b1f000be902fee0bffc2ff90befc1f240b4942fe45f9078ac2dba07bde1f255281002fec0bbc02ffd0e0b42ffe0bef47e850bf882e720b8b82d7e0b2e001d4c9010b7f42c2f0f9932ba1b06ea4c86411ba0a4f000bdf82fe80bbb02ff90e0a42ff30bfe82fb91f606849bd82cbd1660b3fc2fbe07bb42ebc0a5c819e10a1cc2cbb0baf81eee0be99d0b28c2ef10baa82fe907b8c2febe6542190438260b6c82cab0679419e30b2fda282f720bfa42eaf0bef031d0ca0106ca02f7200c7544069f2152816742c2fa7ea6320904fb8506ddc1fa1060981aee0d8f82e3cea96109042e3f0bdd05d41ba20bdd8cacc9d9982fbf0a4d4bb000bb942ff20bec999198c32a60e010bef59901a670a4cd8cc2f42f740bdc800bdd42fbf0e0802fea0bfc40321510106fd01e357e40ba981ee50709c1ba007ae7f98c8241082e380bb0b8d81c36638670002f720bef02fe70b8e42f6e06fc82feb07b8c2fea16f070d6e1398ec1002f700bee82feb0bfec2fe50beac3881bf00b29c321082010bebc1ee000c8722041f285019b7070c42fe20aff800bdb42fb70bc942ebb0bfa02ff80bfa42fa8069887942b3b0a8f9713507e9c2ced0b3b82fad0bbe81ebc0a584b0b2882f730b2a81e7107af42bb90bd841b650a6a82f310b3e3aa590e41
  | 41 => 0x42f27832951b04ab01af36f00038b00e2c4387000c643504032190010baf82e3d7a91b35b50bbdc2ef30bcd000e0c8387c0bfa838a70e2b8386d0a2c5f0fdc64805200cb952042b3f0e1f02bc2f6e0b6c429ac06ef152a58e81075c0029d51810c1b620afe01ca00b68819f195086410e0d400e0b038760e29c38b70e2a0386706c841ab00b9883878642d6b0ab0b6b02dad06bf018670e0882cff9864219042f280b0d5b06bd82fac0b9802e640e0ccf402ba30bd801c7c0bbc82b3300b96150402e5444127d0b080c0aecddfc6a402e440c16e2832910b041ae40038260e1c02fbe0e28438b10e28838610a2941afb0bac41d82942860782c700b6982da70b3991cc1ba307da8286b0b1c81902fea5c2ce10630ba842eb60a3bc2ef80bab42aa406796e5bad6c10a4fc2faa00ba6570438b1532b10b042e390aea08d9de42afc06bb8c0b9bc2ce000ca865041ae10afe41aba070e803f729010ac901ae160287106af81861dc9fb5b042ba7dc6eb5b0450aba42aa40b7c02aa62f706a802ba9075810a194681ec6fb5b041c6ed8ec64a042b750add000bfec38650e298387706bc02cee0b0ac2da30afa880abfc2cf00ace41ae1dafeb6a04197cc64eb3b0418fd002ff80bd9838a30a1dc1aed2ff202ceb0b0a020abd82f690bddc2e61079c02b732f00a1b9df82b360a1a02be7002ff70e1c8387326f0a0f8ae41d630bb9c32990a0164ca53a050d42ff30dc6428041f74dcea96a04287e2e30b195eea993acec100386c0bec42f7c0bdc01d3d002ff00e0e8386b0e1ec38650e1b02b670b1f82e7b0b4bc1bc2d700098643042faf0bde82ab900b9531042cae06ae419aa102f6d06cfc1d3a07db8183400eb953041bf80aae003fa5541002feb0e0d42f390e19838670e0981ae00b8dc2cff0a59c2c630a2d55bc2ff806aa81aa20bd9db0b6840218c881074ec1aa719dfc8f81b7706e8c2af20baa81c3b002fe90e0cc2fa10e19038740e19438240a1a018b907bd028230bc9c2d280680b9d02d6a0e0a41f2d0bca42ca94a41c2c35068ac1d740beb41fb50a3b029f80bdb82b6e0b7fc2f7a06dd450c1c3b07095c06e842072e06074e42b6023d0aacc1ba200386306af56bc19a80649c2cb90afe000bf9c38310bdfc38620e1c838630e0881c76541dea0b4982d670b5a0297d0a4f92077b02bb10beac1cb60bab42cab0a5901a68066982ced071ac2ee8071902ae466ab9642090419a60b6dc00bf94382f0bdf438600e1c038610e0801c650e0902d01be9060ac19790b8c41fff0b9c02d380aecc2ab00b1cc2cf30aabc2ca007ca42f690bfb47d42eb7066902aad06df42af8eb53219041b780b106fec00bf8c382d0bdec386e0bff828620bdc130b5911f81d6e702df9081fe90b20bfac2cf1002fe20e0b02f7a0e1b42ffd0a1841ab7064b110bdbd20beac2d6307d801d2c074a91f42e3d075b4400da9740426018b107bb02fe9482bbd0b88819671c00a0fc2825078b41a770b8a400befc38290e0e8386a
  | 42 => 0x10aed81eae072e02c270bf801c61dc8e54b041c3dfe542190400e2ac38f50e18c39260e4d839200e49c38e63230b3c82e290b7a850b8b02f7b0e1b81d2b0a2c41f260640bed029a00e2c4386f075ac38380e0d42c280adc01caf4a2eb9520904192a32592810e0e838390bea81c350e3d9ea02bb10729ca981d6c074f2e1394ec10adc02b730038a70e3c4383f0bfd439220e4c839230e38829262ff0b6ec387c0b3b82eef0b8942de60b89c2e280e39c1df30a8f42bb80a7f82d270aabc38ad0e1ac4b01c330e1f438f40a8904b41d760bc802ebd0f20699e61fad6c10699771fad6c10f87270a3ac1ced0728c1d370748832190a010beb01cf6063d037290a010be0a79ba5bed6c1dae964a04382e0da432806e54c82410698000e3a038360e3e439290e3e838b90a3f41b732f60bef120fd0e2f82f6e0bef81d3d0e3ad3ac1bfb0b6ec2fed0b3f838e90bfa9db0382f0e3a82e3a066c048019e80b4b02d3e07ff828a900b9321042e62282fe80b3f828ed072d81aac0b3bc1860061a01936242ce40b9ac02e614410b0841d9502010b5a82afd0bad02e6e0e0a1d214ca810b9941835069c8196c079d01cec0bfe5e9c1aa00b1d82ca4069a552084281854b10b042ced7ee0b9cea0b2c6c10699dd36a0a810a3bc00e3c039200e3c428f406da8bb42ded0e0d03869069c82f65066c02fe0eb93219042a74079b82ff306ccc1baa0748c1ce6074881d3ba4d862a0429d50201546210a05518c8281862cb1b064cac42c17e400386d0e2dc38f80e38838e90e2a02ef8242fab0bb881a02dac0e2e43b038ad073b41f2e0e2b038634ba060982f6a0b6a832e60e0173a0b4ac7cc2cfb0b4fc9f02fea0bfdc1bfd0b6c01ca507fb040bfac1be1071dc1c781770c2a7b0b793f99486410e3d018e60a3d86cc38e30e19c38e40038220e3d438e62e20b2c430bdcc2f3a0af9c28f511cc5576f0038210e3d038e50e29038a80bca42f6a0bcb42f2f0bcc02b7173f102cb0eb9651907ae5442410af9000e2842a750ab902f291f60bca02fe70038650e2bc38e00e38438a00a3902fa30bae81804bc20e2c42de60e2942fa55c386d0ea06fc54802e7a0e90eb601df00bdfc2da773f0c1cad073d01cb70038640e2b82ffc0e2fc38ef0e380387f0a38c2eac0b7882eb97c4b838b00b79438274fd7fd0bd841bf04ff0e0a01db00b48c1def06df8207e072d81ca00668c1bfc62b06ff41d332b8076d000e18c38ad0e2f838ee0e2e038bf0e1f828e20e2bc3882fa10b78c382c0e28ca9438397fc0ada42f60076ac2da00bc841daf0b4882a700b3c80261cdc1602d350b1b01b2d0720bfb6a32e56810bf88d06be4292b071e4b0b9d81841b3c0a2c4ad438690b0e13e830b7dc1afe1818a100feb53041842be70adbc1881ae13c00e2e838ea0e2ed90084320041841d33965b91b0455867b30038b70e39c38b8fb53209042eb40b6e4021950810bb95fc02ae20b1901af7072adbb14751074bd3328510a05ebea172c6c10038b30e1c8abc1be4
  | 43 => 0x100edb9304393c0b6f01d3213307a9c8075b81dab06ee41d6d0086422050a18c6810b7b41aa00e3ac2b37428630a050a0c4281963b10b06a0f2c6c1061b000e4fc39a00e4c01bea36d074c43935067a85a41d6416a069ec5c02ae2070c83835073b400e3d0393e0e5bc397f0e5c0392f0a5cc1be936c0e18c1ca00e3a9d0e1e45cc38fc0b9d02e750e4d039617180adc802a595010ac8838b20a2c42e285ae0bd841b220bfe0cfc7d81e3f00b9547042af2079f43864064fc3871501cba4438e30abe42de50a3f438fc0b6c429620e48038ff1c3081bb10ac90f0ac801d37401c2e07684cfc1d64069e01c2f167074e01d610038f10e4ec396d0e4b0297006f982bee0709c2db00e4c41af80768261d486410e2d02b230758818f0074b01c25064f82a250a752080661d8c641526310a0400e4d839670e5a039270a5ac1be13640bba02948420106be8392b0b885d610ca810aab802e4c94106d07c06ea019ed060fc1bffd84eb3b041d77074e83fb69601060b697610a81842cb1b0400e5bc396006ee41ba30abd850abc81a6ab96431904cc000e1e8393d0e5b439370e4f8296106edcce82d2e0e2d81cba0abf838360e2dc2d710ac902bb30e298cb42ebe0ac969f72168106ba0cb81d330699c1d70528631a041bab06dfc00e1dc393b0a4f81bb43370acd0021d50410aca02b270aebc2d6b0b7f82afc3290bfac2afa072d8cb82dff32b0bae82d3a7380abf42b2907f8c1d3006dd839317390c406dc050038bd0e49c38750e4e039680e4e438f80a4f01bb20a88c1d3d0acd42bae0afb838fd071a42dfa0ab941a3d0e2c42a6a0baac29310bfa82a243a90e1f02f2b0ac982b27329078a42afb0e0f02dfd0b5a82dfe32d0aca02d397370abf02b29074bc1b750a69c39300e4daec95a0429ac0b4b81b6ec54eb3b076bfb16810038b90e48c38710e4d039350e3d038ae0aea82e390e3e429a70ab842dfb0b7d838ad0a4b42a200a3fc2b220a3f400e48839330e3cccc1b0a3c84dc38f8202e300838ad0b4e02dfa0e4942eed0038b70e48439320e588392c0e4cc38f232f074dc38f60acd42e2f0e1d830bfd42df60838f70e0ac2af10e4901cbb0b5ec396013b0b7942ba106bf41aff1a62e7072cc2fb40e48c1c630e2b41c6f163072d400e48039610e4c8cb838250e0882fa60e48818c2d640038ff0e4c039600e4c4cb42fe6078842fa50839220e09038210e4841882d630038b40e3f8392f0e4fc39290e4c04901d343bb0b7ac4e02de20b7cc382800ca876041afb1a20b5dc1eae160064d81c280bf9438a985a963a05eb42faa7770748c2f750bde5ea000e2c438fb0e1a4392c0e4f0392d3290bbe42e2f075882e310e1d021c38750e2983842a280b4c42a2e0e3f81da00b6901a703828f70038b00e3e838680e4ac393b0e4b0ca01d300e3bc1a41f2b07dc828b60b7bc60b3dc2ef8070f82c2d0e0e801d949010e1c8383c0bf801a460b5f438734a60e0ffae588641072c838fb0e4f42b782be
  | 44 => 0x41dfe072941a01de0070b81af50780771a6079070b018e507a0039b80e7e439e30e7a839a90a7b41c633e60bda9db0397c0e6b828fa0add838ae0e4fc19bb0b9842b01ca8072a82c6b0acec1c2d06bd078c19c1dbd077f41db4077801cab0039b70e7e039a800754260439ac0e4f5d6190a810b8f800e6d039220e79439f50e79839a50a7a41c3f3e20e4b81caa0e4f02ae606abc2b7806de42b680ada82ef10e6a82db60b0f42df806a0a3d819b70adf01ca007a077e42f660a00a40ba802841ac2883b83f41a6e0638028c29829400e6cc39210e79039f40e79439a40a7a01c3e3e10e3b81982c87a02b439a90e0e402e615810b4d82c390acb42c01ce506ddc38f50a5ae596e52c10bcd439280ac942e3a1b70a5ac2ef80a5c83971076ac393b0ad981842e2607ae019b40a6dc3975065a019fe076e53077d838380bd8c50ace02e7d875942b042b2a781a6a1e8ba94219041eb1064a01971067f8392917264ca93a0400e3ec39be0e7b839b80e6fc29e2070e01b6906d8028b40e0d01e0032ea001658432a0619650ac10acc02a70865cb4b0438740f206cb9976a1281062f81daf062d02c620fed65805aa01e650b2c6c1102c700feca68041bfe0b0fa9db252c10e3f800e4e439a30e6d75bb2128106d803590ca010d76428042ebe00397f0e3b439b00e78039b10a6d01c2a0aca41b640bc8c1cb20e2f42af50a4e41da70a4e02af30e2fc900765220439280aea419a10778c293f0e4f81d78062ec369d4a010a68c3961066846071064ccaf7fad0c6410ad8018ba062ac1e7e0a6a4a0bbf41cfa06ce01d7706fd54a0c4281852b10b042c64062981b386d9ec1bed062c00210c8810e19000e39839a90e6e439aa0a6b41c233a60abec1b3d0d76528041fc39210ae881ab30b7ec3079e45073d4606ccc1d720ac881bf0528431a042ef70b180386106cd018ac67700392b0e5d439b60708039ba072a018b30baac1ffe00a943505e94a9418b30b8801b2e0b7f829a10bbd400e1dc396406ff8387a0e2a039690abac2af1001bfd073c01be7069075b400e5c438bf0e6c839a30a6981bfc37f1c38fb0ac98292b0ab9c1b360dc87580429310e4c01d6a065cc2976069d41d6e076d42831065d01807082afa5c2a29075b019f8070ec1d750bbc438ea0abec1901be50abcc5ec1aac00396f0e2f439a00e6c039a10e580df42ff60bc85b0abd839650b8edc068a42e1e061ec18018400e490396e0e5fc39af0e680393f0a68c1bf937c0e2a41b41d6f1a30e4b1106c0ba9039640aba41a02b330e38c2f720a388025d0cc12280e2d261d0c6410e5b82ebe0b8dc5c81b31225079b838a145f90292d0e4b02b22065bc38370a5c86073901c380adb01db1075d1c141d3e0a543280438f50abb819f6a5dc84a0438f11740b7cc1d6f401d6e581fbe931b10b05de8187561b6800e5a0393906fcc2b600e4f9e0e0f81cf60039670e5e039a80e4e0297c06fc8dd41bbc0acbc29370add42ae2
  | 45 => 0x10e2c82eab06fec1e790baa0382d0e2ac382b0e0b099820e0c01f716aa0a1f028340a8e029300ada829630a3cc1f3e0a3d800e6b039f60e3e83a270e8843a2807dc81f774c38fd7e20e5d439e207c941f680a0cc1f2407c8c00e6ac39f50e3e43a260e8d83a200e89c39e64230bfcc392f0e0c81e2b0a1b039ea3039eb0e1ec28fc4428af0affc38270e480292a0a0f038e90e7c02c220e2ed3d4d0be9c1bb80a3e8e14286e3c2ff90a6c039f30a3fc39f2061e42b685224fd4ed0e8d4bc8397e4f61090bed818a307adc321086013310619c2d28eb95219054841be806fc818a3079b149400e891080387833d33f4fc4b30039a70e7c43a220e8c839fc0e88c39e23ff0bc882efa0e7b41e270e0b8286e0e79c38770e3ec60a2ac38fc0e38039ec0e38470e2fccf2614c864106fbae5f996c106fbc1eb500a4324041a670798c3867742961b0418790039fd0e8b439fe0e6f4fe81a2607988296e0e0a439e20e1c81a2b06fac2f7e3371380e2e81be00e2f01bbf06ef800e8b039f60e7f439bc3f90798c38ba0e0a039e10e1c438bb0e2e4cd838b706fa81e642e90e7e4ce01b3d0039a00e7a838ee0e7ec3a2b0e7d439bb3f80bfa0296c0e4901b300788028610e6fc38fa26f0a39039e006f8828f1181db60afd038f50a0c42eae0e794321d0201078f828ee6a500754020428610a1b7a9950241078f828f1061ac2b3a0839e30bbc01e3d078fc38b6079801d760798438b50039f70e89c39b70bf9039bc0bfa839e40a3fc39e30039330e7dc39b60b1b039bb0afbc396f0afc429ef0afc838f00039e40e4c83a250e7bc39f60e6d4fc838cc1f90e6e82d680b1ac2b3f0e6e450e49c283c0e5ac2ba90bfa02a5946010ae8c2e6c075f7ae5086410b8dd30b1c038750bdd039e8067ac99cca02bab0a6901f65eb94319041d67075ac9902ff50039e00e4b839f10e88439f20e6c41c6b3ee0b788396a075b81d6d0aec82bb30b19d78c29b00a0dc39b50e4e82eb30bdc82f640bc8418640a7a81d7a0ae942fe40a40e4d4aa838eb0e2c02c603e227d1c1d65edb5439043f2a1e010e3cc1db7105982e230e7f02bbdcafdb5a0772b996c1128075f81bb0075f428eb0a3c800e5c439bb0e4a439ec0e7f039e60e7b42dff067909801b250e3ac38f00b4fc2c62077c428320e6c028600aed838fe0bcfc38e50a7948f8297d0aee01d3d075ac28f1067ac29fc0039700e6e839280e7ac39fb0e79439ab071941df00e6bc2c610a38438e40a79038f10aee82bb20b7fc1d6b0b7f838ea23f075b02bb5075b88f42bb70a2942bb3075b41e3300396f0e6e439ea0e7e839eb0e6a829ee07190f9c2e071ee0bbbc2ef00e6bc383f0b4f42b340b706a982fb70a4ec2ff60e3902eb17f60bef4392e0ba918a82eac1bf0a4c4297a076cc397d07aec2b6f07be829bf0e3b8606dd838f00c2bb90bdac18f60839630aeb09d4a902dfe0720e29019bc0b8bc1de1
  | 46 => 0x4fac30e2802f680a08838390a08428370a09c1fe60aea81fe8069c01fbd6a90feba780400e7ac39390e9983a760e9803a674630e3a41eaa0a8941c81e2d0a4f02d2e068079f028720a1f02cb006ea02ce007ab41fe707aac2f220e8c42f25628622383a326a70a0942ba80039ea0e8d039a20e9943a750e8fc3a660e8951882e78068fc1a3006df8ae42a240710e2fc2ea40bae01e6a0e8a42f6b1770b2d41c2c0ba941fb70a4b83a2013d0a4ec28710b29829b6077c430a1ec28b906ea41dee22707eec2f650e8c0387d07aa81ea907ab01eab0039e90e8cc39a10e9d03a3e0e9943a24461079a43a280badc1c029b56c38b90a4e81bc1ba813c0e7fc396e0e5d838bb0a1e839272260c01d90c0176c07eb4adc1b78068b81a3d0b4fc6841fbb0b2cc1fb90b2c01ff206adc1e7b0b5d83a2d0039e70e8c4397f0e4d43a620e9c83a3c0e98c3a2243f0a8801b81e670e89839710a6cc2aea64f0e6c03a270e2dc39fd0a4e038a806e998ec397407f8028eb0a1e089060b19439fe0bb97f72a5a4107bd839b90e391b9403a995c13e30c38780e1ec2a7007da02ba2062cc292b0a4e7fa9946410039e30e8b439310e8f83a6e0e8fc39fe07ef81a839ac0e7e41ff407ecc1ff607ec81ff80ae801ff707ff400e7883a2c0e5e839300e8f43a6d0e8dc3a3e0e7f50e99bcf9c29fb0a7f01a41e620e88438eb17b0e2c81ff53e0079cc39f80e28c2e6e0a9b42d6d07a883a284e408387507ef41ff7069941ff667e07ff02b7f0039790e4bc3a3c0e9b03a360e8f439fc4390e2fc3a2e849732a06e59482410a7e41982ae60e2bc2d220e38438b0079c0293018d98287067b0e28c2b7c06dd01ff90a4961ee94e816b0471fea5219042ef70db9748051cb23aa5e81003a650e7d589c38b2062a14c400e6e43a230e5c439270e9903a2e0e8d439f44310e4a850e5981e390e7e0393e0e2a438b7079e0292a0e1e85b838bb0badd60a1a8d8038e217277f0b9942d360b5903fb292011725b61a30b49c38b20e09018720b5902a0c8201061a039fc079a81e7a0b1fee1f94ec107ddc00e6d439ff0e5b43a600e8c439f042d0e18039eb0e7d1a9039620e5f839f56c1aaf07fa038221038be16e0b98438680b0b01f6d07fa82f3007eb01b370e0842a2b5b30e2c8cf02d2707ecc386707ddb73fade81b74e53b0400e6c839fc0e5a83a3d0e89c3a2e0e7b41e320e7c4393e0b3dc2c300b3d039e90b28c39f20e1cc1ee20aaf83834060ec38b50e1952e4386c63ceda9619042cfb0b0c02cf90e1b7ae5cc6410e1b800e6bc39f90e59c3a3a0e8903a2b0e7a81ca44270a6d438b4581e2f0e7b8382c0aef82ba70e5e039e5083870079ec382f06d8830e0b42ead0bff0392b2680e2b4383207f941f750e0c41f6b0039ae0e7e03a290e7a41ca30bcbc39ee0e0a838780a1f439f30e6d000e7dc38fb0e8a03a380e88909438fe07dddf8dfa839ec0a6cc382a0aef02ba5725
  | 47 => 0x1003aad0eab92a990a1e5d3294e810e4849b93cc00e5f83aab0eab12a02bed0b70e4811ac286a0a7983a6642a0a1901fad0a1b773ae5e815f15ab0e38000e5f03aa90eae50a51811a42beb0039e50eaa038e074c962a0438e25a8060e000e5e43aa60ead8c9cdbd1982be8003a2a0e9d039e20ea943ab50ea983a65073fd2881e280a1d03a600beac1aff0e1d828b100a8746042fa40e4a8392c062b02ceeedc9519041be80096513042da40e2e90ec392507fa42824003a260ea843ab10ea883a61073ec90bfb83a666380e19c2bfa0e1982c7a0e7e82ff410287007ba03872072982fa10c39fb0e9ac2fef0a08838f00bfc5dec2fab84c652a041aed065b400e8903a6e0e9fc3a3f47c0be903a640ad9c2e210bea438a306bb01ee3065b0d003a230e6ec39710e9f83aae067f81f6f0768198c39e60b3a42feb0bcdd4c439e30eac14d83a6856d0a50ca86480429280bfdc3a6957e007640207b6994e41066ec182c0e4a3fad90241534067841cfa0039fe0e9a039b60e9e43a7a0e8e51d83082f7f0e8f838ee0bbf828a50b1c828ed0e7c83a3b0e9802a720e98d5a039f357a0b7ec182a063d81afc00396b0e9e03a794751c20e8cc38fb07af03142c2c0bbec2a2507f9c00e9983a770e8dc3a3c0bcf839710e7c43a610039fb0e99439b30e9d83a770e8d91cceac2f7c0e8ec38eb0a28838770bbec38b4063cdd3258e8106be15d818260039f90e98c39b10e9d03a750e8d11c4286307aec1d82f7a0e8e438e90e1941bb67bf0a2804a838b2071f4e802bec07ad03a260b69418a00b4ecea41961a4c652a0400e7dc3a610e6bc39650e9c83a6c0e9cc3a320e28870e7802f780e8dc287e0b1ac38730adc81f6e202afd0a8b82f3907ba4500b6513042c6c0e1d42b6a46a0e0ac3a330e2bc1bb56a007b882d600e68c2d380b4f88cc207d881eb80a18018650e1881ab90b68838b20039630e9c41fbf0e3e039e80e2beea5cc6410e2c1ba800e7cc3a3d0e9b83a6f0e8b81ce846b0a1f82c6a0bdb83a290e6f02f740e8cc38730e8d438bd0e0fc38610a1e8283d07da838ac0a7ec1f6b07dca5d2d8ec10e8a41fbd07af838750e1c0aac00e7c43a3b0e6a4393f0e9b03a6d0e8b11a41e438a40e89c39ba0bdc8287c0bdb028780e1c4383d081f6807ed4283b0abdc1f690a7e41f7007ef000e7c03a3a0e6a03a6b0e9b03a2b0e8981bff0e79439b90e8c03a3507d9c3a320e59438a90bbac38a60e89c38a307da000e7bc3a390e69c3a6a0e9e83a640e9ac3a2a467079bc3a2e0a8a41d839b80bdc03a2f0e2c01d43a251200e4b42be20baf45881942a6337f0baf870610a1d8397c0e3842d3407d9860c38a70b4c43a260e3c82eededc9619041efe07d9838a80e3b02c6d0e2859e02d380e2a82d366e47c00e7b43a370e694393b0e9a03a780e9a43a2846567a074079b438f61e91a63f20e2f428200e88c8a82d78
  | 48 => 0x44802ee00e3842b7c0e7a83aaf0b7f82ebb141c38070e420b7d038e50a1b968039b207fadc9c607fa9d98392c201f6e003a300ebcc3b230ebd03ab30abdc2a640ff0b9982ebf0e48c3ab80bfcc2ef00bfd82dfd0e4ac3081f6d07c983abd070ed40b7ec1c390b8901b3b0e4d09d82db1067b800e9dc3ae10ebc82abd0e9b06fc39b40bfdc397f1400e9d83ae007be81f250bfd82ffb1000e9d43abf0e8b43af00ec803af10abd0183e075c42ebc0e2f43f039200b7e838610bfd42d600eaac39210a3902e340b1a4a1f3070e01f2372b181f6a0a006f0e4ad3a5007f9c286a0e6b9c9b29fadac17610c2eec07c8c1ef8b986519042c68003a720e8a83aed0ebf43aee0eab438be00ca871043ab10b8a02dea0e4ac392d6f40b6a8e0679c00e9c03a280ebac3afb0ebb01d654e80b7b439230f700a74220528c28fa0e2c83aa506bc81b640e3bd6a02efd181fbe0b6890a98c6811a9b2d4e81181ce4003a6c0e8903ae70ebdc3ae10eba03aa74e40f3071283aa20e9842943ab10b78c80b4d838b857319c882de90e3fd28028f707f901e250e3b02833781fbf0e3f81fbd74cb93a0438fc0788c1aee073881fba963b51b05caa4c6810b5f24c6d42c1003ae20eb8c1c8187b6a546410ed0e3f12e83a7c07ee018b50a0ec51e70039fd0eb803af00eb843aa00ec0ea942fe00e3e01c01f3a4b90b7cc18b40b7c41b286e80e486596c42c10b5f419ba003a630eab439fb0e6c43abe0ebb83abf0e9f82b6a242a7a0ade43a83aa32c3a7907cd428330a0a81fbb0e3d81b838f907ce12dc18b21e406c980369d1010e3f81fb40b7b95a438ae003a610eaac39f90eaf03aec0eaf43a7c4b9301cc3a02fe20ea84393107ce661ee56c107cc9b2828e70bcb82db50e7b42da50b7fc38f80b794507c881e3e0a2a840e2b01eff0beec38f3681f35642daa6ee0708429cc420106c8ae61cc6410e3e82dea003ab80eba03ab94b50ba06ff81efe0e4b41bfd07ffc9e92c418ac003a3c0ea9839f40e6a83ab70eb9c3ab84b44bc0ba8c38a407ea02b620ad8c2bf200b98730428340e4ac388282500ba9570402ea1dc10e7f43a6f46c089d82bb80b6c028290b5f039f90a0d039373038ec003ab34fa06fdc8061916d000e8dc3aa10e6943ab20e9c92bdc0bee028be0a49838f00b3f0184f9c393507bd82f357c282107e8c00e8d83aa00e7b83ab10eb843aab0eac83a714ae0aefc1e780e3dc1a03a760e4982f428bd071943a2b16745b0e9ec28320b0a42dab0e78c39bb0a0b42f240b6ecd07e899d8c082cfb0e4e419c2d790e4d000e8d43a7f0e7b439a30eac03ab10e9c12b419ad2b473a0a0c82df20e59439fe0e9d4392500a8761043a6a64393207eac3a76077a8282d202d7907fb01fac0a1a4282f06ed850eb852d919c35b0dceba7a046bc282356d
  | 49 => 0x10e8a0393e13e0770e90ea803af70e69c3aed0e4903aee0e4e42be30becc49d19c2d3608396a0b98839b50b98c2fb50e48c39600e6c400ead83b200e9b83b310ecc83af10b7ec393d0b7e02aef13d0e5b038377600ebb01ce50a1cc2f620b8803aed0e0c81ff70b7f839710b0d7b25cc6410e5bc39730e5c400ead03afe0e9b03b2f0ecfc3b300ebbc1da952c0e4bc4ec2f6e0e8e438340e9f438350e6903aea0e1f02e397f30e48439600bed039642f10b3881d02e730b6903961071cc2ee4dc9fb6b0428250abe4382f0c2df60e5b439b12b1068a420e0ac3aea0bebc2bbf003a6a0e8e42e3c0b4dc39655aa0a08c28a7003ab10ebec3b260ecb41da60a4802b620eb9c39b40ea0e8e01d320bb842d360b9e96a56c82e2a003ab00ebe83a680ecac3b2c0ebac2b2f52807cf96dc2aea1370b5071cc38310ebc039a00e3f048c2fb00e0a8382b141c630b7d439b1edb531904bb261f6d6c1071b428390e59c382a0e6c4187508ab01a240bd982e3807cec396107db400ece03b2952506dc02be7074a4397d0bdb400eab03af60e9903b280eb9c4cc2c438260e09c50e0b439ad08393f0e5881cbb0a1a42c2b0e0a000eaac3af50ec9c3ae65230e6a41f6a0e0b02deea4cb62a07fad88641072e028660b0a03825003aa80ebc83b230eccc3b240eb8c2b275200e4804bc38220e58438290e5e039a90e09018e70eab839ab0a0cc3aed0640e6981f67125061b818f74fc0a2c8286a4fe0b5cc1f350e6a81ae6003af10e8fc39f50ecc83b230eb882b264ff12e0b90e7e019c3ae70e5dc2b038f61b80be9c3a2c0b4942c7a0b9982e2c0b1ec2f753439a507d983af4081ef907cd42f78071a81ac00ea983a3e0e7d03b210ecc43afb0ec883ae14fe0e7dc4b42de91c2ac39760aac038f50e1b83a2b0be983a6e0b4902cb40b8ac2de60e6c880b88c2e311838f20e6802dff0e5f82df50bd9828680b99039a24fa00b51030419fba92cb1b04273e60383e003aff0ac893ec2dfe0e5cc39332e00a3ed5ec2af974da92a042de00abec1832003aa10ebac3a390ebf03b2c0ebf43abc4f90b8b42ff40bbe429838220e5c439ba0b9ac1f300e8982fa10aedc2e260b980af8393107fcc1d7b76e72f6710b6fc19b8075fc3ae6074d000ea803aea0e8e039ee0ecac3afc0eaed3e029438680e7c42de30bce839700e8942af4070fc2cae0e3bc2e250b4883abd2bd082df70b7f42e2b0e1c4283d4b40a1882def0e5e838ec0bbe02e2c07cbc2bb6003a7f0eba43a370ebec3aba4f70790a40b9b020e394396f0e3ac3a2c0bbdca07cb81c3e0e4d4af0283c0aff82ffb003a7e0e7b02afd0e5e039ef0b7dc38edeca95190580b7e02af30688ffb2546410abd0182c0abd400e9ec3ae50e7a43b260b1cc48839ec0e9901f240e3a80325d94108386b0e2f02f6d0e2f42c2c003a790e8c439e70ebd03b240ebd43ab40a0d83924
  | 50 => 0x10e5f839354680bd9c00e9b03b790ede83b390adf41df30b98439a70e8cc6944c0286a0bde03b3e0bff18943a7d0e8bc48c39630b5c92b839ad0e5b03b630ebc8396d0adcc2ffa0e7a02b740ad9c2f660adec1db00add82d3c0addd99400ebf43b670e9ac3ba80edc83b38077c95d439650b3c4393d0e9b820e1f4387e0ecf42bae1a30bfe01bf7074b028ba0a6802efa0b180393c0e4fc3b230e3c038a20e7ec29790e28029a10bdd438f85fe0e3e800ebf03ab40eddc3ba70ecdc2b7b077c55d07c02bff6b1077cc393d0e4f07064a01f6e07ea988c1f380bfb41cbf0e5a01bae0a2e41d7c0e1dc2c36181fbba4cb32a0693594a8106ffb597acec100ed765041bbe0adc42ced0adc038e3070c81960003aaf0ecc81dec0e5d839aa0ecdc39e10a10ecf000ebd83aae0e9903ba10edac3b720ecc41deb56e0e99f2a594e410e9f43b2b0e2f42bf80b2d439360ecd42ba60a19c2d690eba438e3068882f6d00dca86057d438bd0ece438bf0769c39be0e39c40e5c839f20e4ac1c7a0e5cc39330e5d039370a19428b162d06fa438ef0a18c2f6972a651a05ca98c6810bd98283d065b400ebc43a3f0edf02b700779838ee0087422041de70648c1f790e985cf438eb0b2881ba16290e2a82c2a0ad80296c73e0e3a763fada8106fcc38be0a5b01ca4076d03ac00ebb83b380ea983a3c0eda43b790ed8c3b6a0eca41de35660e8fc5d42b84801a0386e0e1bc3b2e0e6f82b7f0e2d83cc182d1ff0bfb82cfc0e9cc2ce10bab42efe0b9cc2fbc7db610fdc965904283f0accc3869383b320b9e0406d0e7ad7b82e300c20b8f039e50a2bc2dab561003b670eda15903a730a4c839ee0e6f158158800ebac3b260ada8197c0b6b039af061dc1875061d800eba83b340ea883a380ed943b750ecfc3b660ec941dbf5620e5d42f311710e8ec2e670c765180428bb0e5f03ab20b9b83aff0abcc18f50a0ec29740a2843e1d0a010a0e439350e5e839686b200a97420428bc07d0b8e439780e4947940372d541074f54e860e5ac2ca8edc5109064cad46c10a4ade8439670bec42879529a93c51b050a4c4281002d6606d5b9003a2e0ecec3b6b0ecf0307ed42e83ac2cc59c3a310b9cd4d03af60baa42d7e0b7981b6307b0e7e41bddc5eb400eafc3b290e9dc3a2d0ece83b6a0ecec3afa076d018fb0e3fc2da40e49c5983a303038600e6c43af50eb94383b0f8142e360c39720e5d7b25946410bda81fff003abd0ec9c3a2b0ece03b320ece43af8076c94d45903a2e0e20ea983af30a5a02ae7071f0392a0e4f4393f0e3ec28a40e5882bc3fae5e010e5b82e2e3340e4fc29230b5841a000eaec3b250e9cc3b660ecc03b370ebd82b3a5330e6e43b280e00ec802b6c0ab943aa40e6ac2dfe0e4a02c3a073a81f6a4c39710bccc02e588c184cb62a042e645ba3fe0618c2e280619029207763ff0af943ae9974b62b0419695680b5e400eadc3b210e9bc3a250eccc3af252f0b4d42df9
  | 51 => 0x55f02bf40e5b294e810a6bd8a8e9400ef8d6fc3a690baa83a375bd4bb57b7235e40b8a000ebf83be10efc43be25be5a10a6807b46e43a36529560073e42ca00e9a029a10b89029a3728003b650eacc3be00ef842be45bd0e7f87b03baa0a9e029620e8d429f6063bc18f0063c42e2687c963a042ee707490e8429ab0bbc82d217260a5f958869c00eac43bbe0aac9acd7d800ed883ab00eef43bed0eef96e8392a0ec89e883a320b5c02eb90ee9c39f20aac5ac98c800ed843bab0eef03bec0eef43b772ddcc2d350650e3842f7b7ae5370a2b5e843ba60ae9c3b360e9a42ca4003b600eea83aae0eeec3beb0eef03b7b0aefd6e08143b7f1e71200ee803a300a3f439f9283b760e4a05941c42db40e7e03b7d0b4e03ba20bde82d6e0b6d838600abf83a6d0e2a81da30ee95aa82bbd0b0f03a78068e3fad50e410718c2aae06ebc1f382bb062b02bb8072f01a72fe962190420e2e02ead6ad6ac6ae003b3d0ee9c3bb80e9d261fadac10e9d403ae61810a29c1bbf0ebec3ba16a96aa0fea8480400ece43ba30ea9c3bb40eed43b745b10e2947805ac2e7c06a0e2e83b790e8a46b04f83b3f0e2d42dad26a0edf83a3c0e0dc38394240e1c55d02a384bd4e40eaa9c0e9c03a330e9c839a50bec42a1d02010bb906ec3003ba10eec83b72078b03b770bcd03a210ecb03b7c003b360ee803aee0eec43bab0edc42bb55ae0b0c8ed83a6e0ad802b701bd0f6168443ae307cbc3a700e2d838b76028e00e9b43a3b061d42bea3028e10e8d01ff50880e7bc39b40e2c83281aac003b350edfc3b700e0c139438b60a3c838330e2c400ecd03b7e0ebb03baf0edbc2bb3079a039ed0ade838b50e2c03b790beb838320779c39320e78c2a39081fa60c2fb00bff400eccc3b7d0edb828a50e2d01e2d0bbf41e310779400aec41fa407f8293654a810e297657acec1076fc19ab003b2f0ede43ae70eea83b6a1b60eaf03a340e2c03b6f07fec2da20e7a02b750eab438ab0bea4306a946853cb1b0419a80e7c0007889952c42c14ac0e2903a2e0eaa000ecac3b750eb8c3ba60eed83b66072f82c270eae03ab00e8c039aa37b0a58439610e58038ac07fdc38a40e28c39e40adc52c42ff50e29c3b700c1fa80be943a2d953cb1b052a81aa0003ba40e3ed09cc4281221cf2c6c1069f400ec983b700eaf83ba20ed841dfb57e0eacc6b43984e090ebbc3b660ecf038a012b0e890393d0e5cc39720e5d03a2b0e5f839a662d0e5d43aa20e6845e420e0881ce507fc86b01ff50e69028e03bf003b250edbc3abd0ee803bb00ede83ba10ed801dfa57d00753220401d4c9810acb43ab01aa1350e4e83aec0ed8c3b391280e68c39700eaa039e10aee82c2f7ea102ce50adb028b80e5a12942a240a0bc2feb0e1f028bb0bfc01890a54c2810bd9d94ec42c1069dc05780e58c39fe0a0b001d50801
  | 52 => 0x10d4c02970068e98e42e6a003bf20ed803af63f80e8ec6e821681ad0720e8f83a27076dc28740b2b83b350f0d42ec2c33003ba70efc43af50f0883c320eff03be25ff0ef998082be122e0e49c3be71ac0710ea943af80ba65d0b7ecae02bb10a20e2fc3abf0e2f03abe07fe03ae00b2b01fa006b8439220bccc2dfd07d003ba60efc03b3e0ebd03c210f0c43c220ef842c255fe06e858983be50afb57485983b6f0ef983a760af808b46ac28f20ea9039bd0aaa9c0eef029700ed9490e8982c3a0e28802a595c10a4c02931302d620edb402ea5541203b310e8f03bbb0ea9d6dc3a3d0a4b02cb00e8fc3a3e0e8deea5d4641ba6510904029944c10e8f7b7294641061de5f294e81003bb90a4903bbe0e6cc2df20eed82df40b7d400efe03c280efe57d4187e2240ae9439fd0ed946bd4844f43bb3ba65319046841983c29063d039fa0e7ec28fa0b09ee98c42410a59839fe0a4fc1a7f0a4ac19f6003b7a0ef903b320efd43bf60eed41e6f5b5069a01ca00a6d02b3022117f0640b38028fc0eec02fb41ab0edbc1da90aaf440eefc2c340ec9c3a7f653ba1b0439f70e7e18c6e82c10a48039b60e7f439fb0a4f01a7c061d42927067cc00eddc3be10ecbc3bf20efb03bf30eec87f83a225710e3e03bb70eeb438770b1b03bae0e9e82a280a3fc3a320e8c61d6e86c10e8a418671a10e8c97a8186d0e8cc00edd43bbf0ecb43bf00f0803bf10eec02bf4079a97b42fbc060882d690aebc7f1a0eed02bbc2c61350ecf83a650a6a1ca83bab541f710a3842c290e9cc39ac066843b220eeec29200e7d42efa6e40a485a8144c5a03bba0bbc83a280e89c2b829aa0a3f42ee774ca63a04373e0e6c85ec2e390e7e439f7096bc29ae5370a6a018ee5725b1003b730efb83bef0eeb97ac2a7257f0eecc3a635a76316355a6163003ae00efb43bee0eeb57a821f90eec83a620b4bd8c03ba80a6e5694ebc5898d000efb03bfc0efb57a56b029ab1f80e9855ac29ac0ee9c3a2256f733003b700eee83b280efac3bfb0efb17a150eebc34421f71300e9802fb74028bc07db03afd0eed82ef56bf67b3c00ec9c2886847d84bc3afc073003b6e0eee03b260eaf03be90efe43bea0afb57981ae60bac42ba81f512e0eeb443c30e8f82c220bed4e0b58858402a611810a3e03afa2bf0bba82ef8079f42802ef20e0ec28b90aed01bfa1630a4dc3bb36bc2c3bb20a324393e205003b6c0eed83b240eae83be70efdc3be80afad79039f50babc2ba61f312c0eeac03b6d8c1303a3b0e4cc38e50affc2fb22c2d3f0b5e5ae828f60ebe02ea52bd07e0bbc3f72996410e0e028b60bb8c916013d0abc080bb9c2ef50eebc28060e4ec50800eda43ab70ef903be55e10b4982a6857a060943a39
  | 53 => 0x15ee0b4e01f780b4b10983a340a2a8ee4282d0ed8839a4075e8fd4f90282c07de83a270bec8382e0ebc01e736f80baf82f330b1ccf8439ac0ba941e3c0a3f3fb2c42413be0b984efc00eee43c230edc43c640f0b83bf4631203b660839390e4e83bf90b0f82d620eb9c2d346390b0f42bbf0b5e5fac2d37062fc2a600e6d42f4bf4fdc38390f09800eee03c220edc03b260f0b43c340efcc2c3707ab58c070c3b650e4e039390efe03aa80b5843ae60b4cd8e02c3c183a300b4d82fb50e4d018be0e4903b290e8cc39b40b0d43af04230e0c838b60b4f81eec0f09439fd0e99c282a0ec9c38386f80eff42c31079ac20e898392b0e0c029800eedc3b250f0cc3bf207ab0606cbc2d6222a0efb42fff6370a0ec2ff10b7d43b280e0bdbf82c2c0e88c1e690b0b400eed83c200ec903c2b0efc58b850ead020edfc3bf60b4fc2d300eb902d676360e7e42d340ec9c2d2a0b80e88c2ce20e7ac2d610e4b800eed43bff0ec8c3c2a0f0c43bf007aa98b440eef43ab30e4d43bf50b4f83ae30b4c02ced6350b0e439ea0e3c82d6b0b4cc2dbd0bb9818bb2f907eb43b790e6c43ba906cb42cfc0e5802cfd0b2ac37194a010a09539800eecc3bfd0edac3c280f0bc3bee07aa18ac20e4d03bf30b4f03ae10b4b828330b4c42dbb075c83a2b0a8e839af0ee9c3a2e07f0b09c2d620eac42ea40a28800eff03c3d0f0b83bed62a239083bf20ea883a3e0e6b838e843207c0e8b8cfc3860003bb10efec3b690ebfc3c2c0f0f03c2d0efb18a478cb1422380ede83aa10eabc2cb70b5b83be71b60a788a0778029eb0a79029e60e2b15f029e50ecf87003bb00ebf83c3b0f0b03beb6280ede0788a1701032370f0f43aae1b524eb429680e4ac2074c839fc065bc38ab07ee82c3b0ab0ec8400ed9c3c2a0f0ac3bea6270ecf03a360bdb88d890c20e9fc3881d6e0a6a03be50eab43be65e23ec203a311ed003bae0efe03b660ebf03c290f0e43c230f0a83be96260e7d8183b0b6881807808088d4392f0e9f81d6d0a7842cb10a3e83aac0e7943be40b28c29a71c3a2e0a8fc2e250a59829e30a6a5fb81d300a7b83b3b5ed0a5f85d82cb5076f55e440a7887b029e80ee8429790b5ac29750a7d46803a310e9810982f20003b650f0e06fc716d088d03b3a1b20790aa9438a87c1f2a0b0e03c3a003bac0efd83b640ebe83c270f0dc3c210f0a03be70b0ad8902fc2eef2331be18392d0e9f028f80ef8839741b153c075ac2ca10a5d82dba2fe0e2a8fa42a3d0bc8c387a0b4ac3b6c0ee841dbb17f0efc44915dc2f290bcdc3d3e94c86411ec064d41936082d680a794187d1ee63b0b9b000ed883af80f0d43c260ef958883afb0a5d07ac014840011eb0a7c03a79629061b43a7a0eaac3b7c
  | 54 => 0x400eef43c270edd43b2b0f0c83c390efe02c3c07ac98d4c1420e4f4393e0eab42d660b5b43aeb0b5b82d3863d0b18438770e2f42f620b0d439b10a0f439390638c2a640ecb82efd0bdf02ead0bd8c2c360bcd42d650b4f03ae00a0bc3a380e9b4fe81d7c12d065b44fc2efb0bda02e7e13d0e8a42e7f0b0cc2a35003bbc0f0983b740eca83c310f0e03bf70b0ec1eb16342c40e3ec393c0e4f43aac0b5942d6c0eba82d6d0b4dc2cf40b3c18f02c600bea838760e2f02f610b388283c0b5c828b40e0f02eed0b4cc2c2c063881b2d0ecb42f7b0bca02eac0bd882eae0f1a468c3ba00e2a83c290eec802d50dc10b58c3be3
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked : empty (outer blocks 55 500 55 0 start).last = true :=
  by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8 assumption9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blocks 55 500 55 CC8.checked
  apply CC8.premise_sat (g := h) packet
  · intro row hrow
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · revert assumption0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert assumption1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert assumption2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert assumption3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert assumption4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert assumption5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert assumption6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert assumption7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert assumption7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert assumption8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v1724, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert assumption9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> decide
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
