import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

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
  [[(1656, true)],
   [(1929, true)],
   [(18, true), (291, true), (564, true)],
   [(3021, true), (3294, true), (3567, true)],
   [(1110, true), (2475, true)],
   [(1110, false)],
   [(291, false), (3021, false)],
   [(291, false)],
   [(1144, true)],
   [(3294, false), (2221, false)],
   [(3294, true)]]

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
  | 0 => 0x117f30d1e30f60e71ba07d1e11e207e07f0e90700e81e50a0383b111a668150c820100543200501710a50965328050481c02d93501f84ec4f02abf5cc82415059a196dcec1582b985c1f99c9db86a043b259601060ec9fb8b05efb842190401b11b21b31b41b51720b90ba0650bb0ea0bc175659874a040261d1010ea0bb0bd0640bc00eba92043aea520100ecba3042f4036ea08117600eda96041d85d83b6596010766802a1908107b00ba87305f0a5da8fd7b041eb6a3edec11281290770744bedcc8641fd73219044b01e01e82610ca011aba84d73b06572a12810ca8428043b725601dc9f76b0403f725410c96328065b6dce81d96f73b07fb6dc641127070842b71b041b65b6e12810c96428040175177178135432871b045ec2b832a10e0117cda8f74b0401701711721731741310e32402a1d1011270edca68043b03a41ac5942f81a04b980f2005b45b85bc5c44b87074075076202981e04c42a0b07900edba5041e436e99601304d97daf876a07f6a1ce410ca87680448019459c4a04d0398016716816916a16b1280eb06906e00fedc0041b81bc3a41fc0261d90107016a1280987638044a01fc3b69960106f00dba87041bc36ea52010dba958044ac9304ffdd950a41f7632190403dd8d410f50986328043adafda863905300ca86407dd908641133004e44e84ec3e401cc84c1b8732190510fa0714818c48403f72941121da8f76b044b802a191813432a18e010ca87380432a192010ca865807f6a1ca41fda8719059521cac1642871b058ca1c6c10542108044942e369bdcec1004a04a43a002e61c010eafdcb9790520f0dcafb8b07f72a1e41fb872190656a1ca8194a872a041bc00ff1201211221230e00cb8738042e1d92010b8765804029d904100a65450403b72d8100edcb40403fb71c10b98768042e83c7fb2e624138032ea40100edba7042f83ae992010eba748043aea5601a6b873a0402ea1c410a60ed0baedbf76b041b01b41d03a41bc1d58cae06c10ca5328043d2976d8e810a00eda5480400e80e90ea0eb0ec0a900edca4043b02a82ac000027c1edafb8b07fb6a0641feda84907fb6a1e41542ea1da016c32ea52016dc0cba938041de4caa06c10bd0aaedaf76b05b00ca65205c00da654043b719601703694ca01dcf876a041e252a1ce81700250c98100953240440aca5b873a05b0cba54805b0690bc002c82cc2d02d42d81cc03ee1cc1fdcb8790402ea1c8165a874a0402a1d9010a87638042a1d96010a876480403fb708100fdcb507f72ea24106b06e0cba6580432ea5601070742901c76ebddac10ca652804032995010ca6538043b6ea601060765321907fb6e1e4109873280656a1ce81095320804d0ca643805d90c86410a2654873b04e0db86580432950a0176542190425084201763210907dcc842410a8632806e1bdcec1001c41c81cc0299504100a8640042a1d0e0154a873a04f0ba95280656a1d281072f743209050c9c42c1000002f06e1bdd2c1fb871090530cb86580594a1c6c10018418818c19019400002bc157f72e9a4178190261d9201000004f04261d0a01654732b04032ea481095420804255086010095424043b72a601dcaf76b047642731b05949cc6c1342548420125085cc2c1fb873090403d0493fb8731907e1cc4241f87321904261d8a01a6b874a0432e1d20100763210432990a01fdcb819043298ca01426310a0698ee06c100000003c1000001f04000017c1000007f04000023c1098765805d97dd2c1f76543904261d0e01095432807dd0c8641
  | 1 => 0x4bbc5f0ab0adcbe121f3130342e950a012e2281ccbdbf72a0641ca9d76b049b590aa06c100ca952049b6d72992811a826e1330b54208046a04bc032e58412f82f72fc320072963a81b040321322325a5c874a04b8d11e81f659500bfcc80c8cb807f42f06ecb886f05c48e81a06c8ba80372e80117d0a413a0a80a207b2a20ac1290a54328045902b8190bda8643904032a18410e21e3d764219042b90ba8d76b042b03b7212010ba8428043c210b1c6c1061fdc7109046e98c9c42c100bccbd0ad022b60ec0a60ee0a735700bccbd0bd8acc3b71ce012b52f90e275f2a82222030681e7069fdc8719042d802ef2f02b0eba871906ebb722812b01e31b5a5c864a07723ddac100bacbb0bb8aace0a642180656990a812ac1396c02ea19012630a00bddba871904032e95c116d7190a81529871a042d48420100b84b88b94a88b98a90a99d9484241764210907dd084241382e990a01a5c642a0771bdd2c13802ba2bb2bc2bd2be27b0054212046c46dc1d85d45d89f44a8b8499c1a49a01903b72960116b2a30bd17d0bc0bba96c73b06a1b1cec11e3ba5c74b06e571d2c1a95c74b042e58ca010ba52180478a9718ca81dc6f73b06ebb71a810a500ba644042a82e908601feba879042ea19201864c73b041bff721c241dc8f73b04c861c2c1a4c832a0402a42a52a62a7265067a873219041804fc9e4aa09986f89a58da8730905a00a8645041801a2a1b0cac126d0986218045dd885cc2c102a131cec15c027c27d27e27f23c17923f0ec0ed2601b62660a00680a1ca96439076a10c6415c190c42015c181806264027727827a27b2380b3505d48e83a46c83b7292011292610f500ca641041e1000a86470491f80987308041f81d371cc8641c732109040150c9010b7da8fc7b043b71da01166062c76421904026c26d26e26f27022d436ea1ce41582845d82f06991743ae54a01a87dc3b04025948811e1970cac10099899c9a09a49a889f6ea10e410f700ca8730448089c2d88a45fea1370ec1fdc321906a130cac1642610860109842080478f2a1cc641fdc8739048a909cc42810edc8680426190a01fdc3109072a190e41742c31b042ea19601865c74b0402342352362381f50087432044f87dc2918a96c84b058fdc843907f71d0e41b9edc8a04a0eb965804194022f1ee0690b964280439c6901c7f7190e413ae7b71a8100c732307f71cc241fdc320906ea371ec1a64dc3b05a6de0feb95806d9370ec1ebfda6a043ad90a010088488888c893f1cc8641a64c73b047881bc898031d0d41642ea59601a96c74b0401fa1fb1fc1fd1fe1bb0b30edca88044906f02d86f41a81ac4d0036a1d410e417913700fda75042bc3ac3a85ed5261ce81329871a042895261ca810720b54328041c81ced72a12810edcb58045abf72e6241fdba8790432e596010cb93280596ea128195ba84a065aea12810cba848043b6d96010edb958043b2e560109643280469f6e7ddac1db9f73b06d935cec10a51710ba6328042e729b5cec10a81ba0cb6428069935cec1cbeda6a0401bc1bd1be1bf1e017d0e40e5303d41e03261da010e61e017e078
  | 2 => 0x142942a42b3e82b50eb0fda8580432a14e012e13e83e927642d2b4532871b04eb10badd0c8641d74321906a36dd28100da84304036a11412680b4ed8f74b07690c8641a86d74b04bba1975d2c13ba00ed864043b594a010ba652804ea65d74b04de2ea35d2c10cba868072eb5d2c165ba43a048b032d94a0100dcb67072fb61a81c65d74b043fb2e6010ec652807b3f69a8100fb0fb8fbc9d0fcd0cadc6c13f465db43a07b6fdd2c100ea09d0c88aec03e63e73e83a72a133e22b0773eb3aa32136758937208fbc284ec4ac8427f2732ba00f94f9ce98f901a553af08ea43ecdf0ec07a8284e1a936e00f90f98e94ac0f8c22ff2b127d2b627c36d00f8cf94f9ce90b84f888cc025508813ac0b9542804e94cd0c84eb4d8829cde2e72996810a433933a33d2710cba6480403be3bf3e03e137f0043211042a4e98ef0f34f88e84be02590c6013e5c76542904e843c42ea55201405b7f71cca4133b4cc80c88eb8d8aa72196813a32a43a42a500fda8504aa402a194811a100fd87704acccd08ccce8dacbac2e54ca01ba5d73b06e721968132007632c00ec4ec8ecced0dc82e83b7216011765002595041649acae8ed09b0dccba941eb3b81a1765430905400dca80040372a1c100654370721950e4113d37532c60adc2614ca0130dc8dbdd9508241272137061419531cec1a85c73b04bb42ea152010b91f9a94c73b06a531cac1009430404cbc0250800133032f0eb9208043cae718ca8100df8dfce80e88cfc025950c12393a2362009865604ca31d950e41098542804d904b61531cec1172fdc731904da0d98d9c037737837937a37b338063654321904cc402550d0123137a33837d3212fd37f20cfca2c584d900321904109865280426194e010b82f42b92f8652c71b04cac1f403703713723733743311b522c333334098741804780ddcbc05d916cbdf1d0c864137800742110426190e010edc7480403dd9141a86c74b07f71c8641202d832ff27912e12107c865c72b044c8036636736836936a32a1b736e16b370a9c876a07723dd2c10751701f20ba932806a7210e8100d88d8cd94c88cb0c946c88fc598be4f7032590e011e31e400cfcd80d84d8cc80184c8c6c0c90ac89fcbdca1642f630aec9c0d2b907317b16f0edcb68043b72e6014c025908811310ba942806e721da810fe06b24a901e01f83250ca010ac12f07695c642a041dc6ec1ef727dd2c100cd8cdcce0ce4ce8bdc010c84c12aa2752ed2f91a62ec00ba95404ac09944e4ab81a25aa1d28116316f103dc1902b0adc4f992a1ce810701600e30a2388a82b4b847d82b0bfa9720ca8107a00cc0cc4cc8ccccd0bc6d721d28165c874a04321d960113b0b54218049cc4dcbc89d4c84032b32c32d32e32f2ec1e62a31703213302ee
  | 3 => 0x558558958d5915954888944cc6801854ac7946cd3f0ff54955a51f120096426040325950152e1e446c0fb13d13e0962108047954a510f2073075074072098710804fac2ea10e010743b6dcba87904b00a865004029950c10f265a843a0418ce844bd4ca9c6c10cba5380429ee979d2c14b6c9dba6a043ae98a0106062a841a052d42bc2c038805315325335345354f24fc171453ec6d53b0fb54d93d13d54e51b002e595014ff1b54b8483c03b14e84b84bc6dc794029d9141a85d74b0432e9da010e14600720621ceec21bc4af4b330052e52f5d3ad81323ea1b00b34f01234aa0b2331381ccd0a20f000da961041e820a44ae4ac0660a506812e13a13c014b14393b819c036ea40100db9670405294e846200eda8505194f4cdc9da65a0504e400eda650769b9d2c10fa4c1e554940148948d49149549938d4845d13b0f811f432550a010654ec4bc3bd4e44e55294f0581992a43f2ea6010cba928042ef5d0c8241446ccb0feda9804036ea4815d800dba85058063152e727619681cbfed8a0761b9d2c1013e52e19521c6c14b50086545043fb726010eb12306acbfed6a064a990681d65e74b0432484201c9d652a0404ee4ef4f04f14f24af3ac46948032a1d414b84b04b14f5367dca8719072a36dec1473483a93d5294de72a35d2c1dca7109041910ca9c6c14690cba43804036e99c1ba6d74b06d975d2c1103a928c3cc029948810f400a532004395b7004e14e24e34e44e508764380478c2990ca0146600dca8304032ea081dca870904de1281390035d914147537a3351691700ecba9806e1b5d2c1477fecb879043fb2a601caed76a07fb5c4241ba4d71b0594b5c6c121d32a641a0432e94a012ae975d2c1bad643a050ebb5bdd2c1caed65a040641870b061935c6c132a410a041d032e8ca010abbad843a0404a64a74a84a94aa4293ba32f00edb7507fb6dc2413330db843807fb6dce414a74650704aa0b9ed7654907fb5d024100dca85072a35dac100b74350509529c2a190e010b5449cadb86a05f865b74b06192dc6c10c86528054a990681652b71b049cadb65a0463ab00fee992dc6c13f2096410804ea2106dc2c1a5db43a054aa106810eda52804046d46e47047142e3262753294724304753a80e23f506c122c86d74b041c4032a198133db9ca86a0423ea3e83ec4293f05d090046a46b46c46d111c41a019c1ce996dd2c10feda680460119d1a51a909d1b8e879d0c8641eda8719076a39d2c12f12f20118918d19119519908c1f09a9c2fe46742546a37d3cfa81869d0c86417c036a1cc13fa0f50ba643807fb61c6413e4063ca6d74b04efccbcef418c19c19070ed65380403b6e14165db74a0436e1d2012e200b871304043843943b3f80fb0ed865805100a8713076a1c42413f8098740804a936a195241007410104ec802594c8116b0cb953805bdcba7190596e9d28195ba74a0499432d94e01095410805a6f71950641703b194e01740427428
  | 4 => 0x44a83fb61a016215bf5e046d6240f80be1fb1b8c9d876a07b61c42415b4642710b055fd5ed5e41fc6f480fa53b93a642a04324c8201c9d653a044983cc4903e87b03ec4ccc017d57d97dd7e17e56d928c2e485685aa5354a752a871a056bc6c07cc7c97f96e0021d0d813c5e96c87e47f070c2884832eb61ac10f40f31c48c4904883bc4803d88843dc4bc8017c57c97cd7d17d56c88b021d94a01765d74b05588feccaa1c6815b256c0da6528047d8aad4c4288592a871a04036e994107c1280781fa09f2af07d1fd07e33e07f017b058d6b85904c47b47ec05eb5ed5aa5ad56a0ee4f14fdcbeda9a0436d94a014f465b874a056c55a45b005e55e65e75e85e95a60096545042d52817a569d6a17b13fc9c89cf5d94864156b17f5ed1e11e2565278765e74b0452439d1e158d3a93af2e79dac1553b84c56b030ea00da867042ec6983906a04ec51959c05bf5e05e15e25e35a0403993a1347b5e45a25a35e74fa0ec5a626e5675e91bd5aa56127400b7645072b6196814f352a5605675794f947b138a6db74a072b6dda81562016e96ed5ec3811d89bc489d1c5bc8a488c65a517c00ba654054d0e17d00ba52204f0edb528052fedba89042f438c05b55b65764714f026326a474143f510be5730c05b65751ef2e8615e01a005b35b55742770f40ef5770f953a4e01c3e82d048c4b3b2ff62c10ba1231240fc53d1250fd1260fe120016c55c80361d80117bbad865a043fc03b72101cbad76b045889c47f005ac5ad5af56d16e0eba6580549914675b02bf52d2601601fa1f426f57616f0eca658045cbd865a042c05d032d4ca010b51abb5d843a040d86f74b042bbb2bf62c1cbaed8b046d805a25a35a45a55a65631bd22d53d5a12260620b95438055ad0f52b15915956a52f0898032e614107156f52823317f227248d41cc694ab86c74b044cca1061ee36a0eb8658044cfaff722812b144057c57d57e57f5a053d2b70b14385a153f5a44b742f52422f1695c8c48d14d8ad94882e994e014fd015ed5f15f55f94ec6d4e990a1e0a50a60ae57953900cb965072e7ddac153353c5a04b316f00fdcb6048d48a96845d85983f6ea601b65c74b045ec3ad94a01cb9d86b043fb72e014b1305ecab070aedba87090439c2802e484201b9c652a04687aff71a812e10feba9804056e0eda928054bea7610e810eba928045b2ebb61a81015a15a55a95ad4a29971d2c1385c2e7b69a813b63f8ca5d74b043ae4ca0107b07ab9ca53a04b30eac0
  | 5 => 0x16a527e2bf01addae1ae99de992dcec16acdba64390476786795ef635fed87390422321ae5710f806f07007101acdad1ad99cd8949ad9dd7b6a1f6cec1742b30b07fb6cc24101ab9abdac1ac99bc361d96011d9c97a09b98815ac3857a59ed9f99f19f406ac6ad6ae6af6b066d6803b728816a166e66f5e61ac27806a5fe626601b02842a403fb6141fed8109058a98a3fa1c42415bc633398f856655735e46a15666a4a6d874a0698f606c16a06a3673b8731090406a46a66a85a826c5a967bfedb81907fb6e02417654319059ec366e219d7b6fe1ec1019fda81a85a89a8d9f0150c42016746a367c2f767a6775b3673e87321905536d8e811997a1d281187019e9cc6e02c166d54db73a07b7e1da810ed54280403b59581019d19d59d99dd9e18d5700871030401950cc16686776356365ad1bed765439048f86f2ebb5da815e31245ef5fb6261b61cc86410eb87680599599ffae0424166766966b63a66ad87310904066b66c66d66f62c871b10b041a88cc1ad8b58b98bd6954a4ad08dc3d57ad6f7f6dc4241fedb109043f699601873db1b058cd9802ae9936cec1742b31b07fb6cc6410198999188c5bd8995f41a08bc1a56884f45a859819059c1885a0066166266366466562262916162b6602b32a166a2ed4fd66662462566957c5f85fc5e92f466b1fd26023f0e02f66305b44fa5a106d202f45a828899c3b61d20113b2ef5e25e65fa0851641611651681665fe1a8018fd9846800361c4c10d8886902846a96e469589421a95e517a0a35bf1ba018f58fd7f869c2d02b18a18855e028df1b9756f93f0063c63d5fd00cba87053dcbc02f42f82a07c132a42aa39898b1fd1ff0b2018e98ed8f18f58f97edd58b63f5fd0076541059853bc2bc02e994810be5e0008754504288dad1c16e47e56f57c4fa6c874a06e721d6810ac2f916db61d281cbd876a0432d90e01018482bc2b899006306316326336345f126b7c032e98c1bac876a04032e99c16325f163500edcb2054d4afc8ad6b42e2eb61da811ee1f60e43f70bf3f100fecb407721c4241fec87190578803b219015ad5a92200eb6538048e02e406256266276286295e65a062a5e85e962d5605ad5ec16c223224096b16945857f169d6987b96ad2b96fc1a978938d58406246256266276285e55ef6295e862ccad876a0488488879b2bb61a811ed23316c1a91a81e85a3604fc7e16916a16f36e1c4241fd871090432e1da0106e017f97fd8818858896fc2b43fb72a01
  | 6 => 0x12af1310a60fed748058f5e99d91d957c9af00261d5012a732042e4c480a84a8898878509d01a6da65439049c98f9be82c46dbae76b052995943fb6e6010fedb5805da438dc802d44b94d73b05b06b0122e22a273801de5de9deddf1ce81cc4a0388a9ad535cec163477d73b6b36fc864d73b041d832d50a01254f4ff72ffb56814b707ccbfd85a0763f9da813d6a9d542a0562762a326d4cf4029dbf4077177277377477573200dcba1043fcfec1d0025948c127c62b7747327337346aa231e765439043f83b81fdabc7e49cc3fb5da01c9db76a044909c01936a39dac1266c95d74b07b6190e417315300a44ab7367380b02f46edc9db65a07b5cc8241dbfe76a07f9cc8641d86e73b041e566ef42c532975cec1c9da54a05d94c424192a531a0403b69541270d54e73b0727550a8101cf1cf5cf9cfdd81bf43acf9c2c935f87617205ad7216770772c3b02f01b59f4f84025949815202cf887f8289a9428dafdb901f99e81b48881bd15f95b52a73298b5c6c100db71306a535cec11803b6a5016b80ed9428059a8acdae6536d8e816bf072597e93f218edc6c173101ccdcd1cd5cd9cddbd10d800c840c15ee7375a36f766d62a0e20b20633b74f7094310804ee01e19ec1e5ae81d018c743927fb5cc64194a863a056626700298c8014252a75ae8f5c6c1590a8c42815c072d0612a76ef5fd6ac43301ca9cadcb1cb9bac281a5e672f6ef1280ba275ed742190403b61c41140361ccc1e873109041d3fb5cc2411246f532b6f43b36f301c91c95c99c9db95aa176ad0b307a5e07296e76e863f00dca6304026195011344d998ea49b45a01a9b594563654b73b0436a26352ad6ac6b757b6a465aadbc2192dcec14624e701bfdc81c85c89c8db819535cec13a90065435059661ce816a55b872156e63700d7653055e8e815ece894ce1535cec14221cfc402950cc16af3ae935cec11a8631870b0432e90a0142a631a040166265ed8f76b059fb2bb6168101bc5bc9bcdbd1bd5ac96902816b5bd9ad1ad55898b2dd950e410a03753776032ea1601519cc261cc6016771b566d6696796a4455a18b76dcc864165b9d0bdaf0566e3f55bf54a863a072a3b5ec15e211b9ee9b5cec101ba5ba9badbb0194dd09989959b17f56959b53d3b5cc86416726b0a54d73b04010c808100eda54049e01c01a98cadc2c15a9a86b73b0402e18d415b4831b70b072a35cec152a831a04067f1f45f95b0a8db76a0406bc6bd6be6bf6e067d06b732871b04021cc5415766bf67d67e52b67f5f56a06a733f6b4361176a150e416341a062cd86543904846e437279a87b73b058e1a9c523625a98af88
  | 7 => 0x17611c97f316f15d998bcf9c02a1ccc15a4da74209045cb72e9ce417f33f74347f24327f10018220609018262a0ecba879049b05bddd07bc7a998d8e87b8006080182106088182306091f8459c3c418257e373b506c1afc1c0d07376023b26b3c627e398e403b61d410aa1ec54191984f1c89dff081ad245dc07fe7ff0608418227bf25f85ce48fc036a19413e827526f5e846816b0a800ba6500499cbdcba819047a72eb61ec141f633632a81b0479832d8ca0163a7e522013f20699fd45c2d8f606c101fd9fddfe1fe9edc1e06fc695ac9ee5cc427e35bd53a4fb1705e116427401fd5fd9fddfe5ed83984f1fe9ee1cc091a5065cbed76a05cd0032d9501dcba809049c01f419c85c5b1cc6a02c15357ee1f916c17f16901fc1fc5fc9fcdec5dd048d7edde51edab1fd5cadee03bc6811d84ad1dd68c4e1957f2b777b46a7a65f972fda7321905ab511e14304b32b55ba6bc2c3818e6a3b5da81150872ebb5ec1cbea85a0552e9ce8107601fa9fadfb3b2bf5ec17ee54ca73a045e08ecfd76a0403b1950101f95f99fa1e983fda85c82a1b5cec16a9da6321904854ca63a041b43b150a0117b3f696813f301efdf81f85e81e135ecaf76b05f8dbe5f16e4653291261c2bdda43e17fc44a23f1232cbeda5a0552e98e8106701eedef1ef50aae72a16810bd7bf33c0e0c86d73b04cf03b807b87b97ba77912e7bd6f31fc1681200e627f0e77370bf3230a901eddee1ee5eedde04b5ed90eddfc5dde84adde80fd99cdef1de9dece95bc90f059859c4dcd27947d2b843e27b3a71bf0ff3ae57e0e9654731b052ec01cc40c10a51c273e6ff6a72ea01ed1ed9ee1dd44a9de1bbc472772f15cd421b27ae12e7ab6727a76f001ed1ed5edddd02b45b85b077786ee0a4742b10b076a1cc64132d2fc7247ab66f1f601ec03f4699ea82a8bec28407af7b17702bc7731b50caccad13a8ad5be76e1cc6410c6c0ad8076e6e82a836aed8731905bd807ab7ac7ad7af76c1216677b076f5fc7706e613b0bc2ad00cba94050bc9b032e50a014300fe0f106e0bb2b6746bde0a1db742190467310f10ef1aded8730905ddddd9dd432ac2742ab360eda8739046e86eca8cadc32b801e9dea5d98ac94edda5be0a98a9ceb86e86ecad8b88adced3b5950e412b201e8de91e95e99e9dd90021d9581
  | 8 => 0x46cc8c9aac186a5290608d8d43b6dda010b31bc1e9606d59529cec10eca8580549e152dcec1493bdbe1698d91ab9588cb6d531cec14ec0eb54280403ae15010cb8cbc55caea3b5ec11af16b0e2001879061e8187b061f0187d060e9d914913a03e0187e060f5ba9a903e93fc8a59f8186152062c1b44055215723e31c216a6e322a30cb40061e818394b3203b215201060edec82dc6fc60bd115b8caeebb21681001875061d81877060d92c16f818604ec77d731061e81839393c9fd85d08947d55b05953f0b9c64fd1a317c3cca49b3aff71681ec8f76b071535cec100ec854042c40061cbf5cc4241160eb8fd7b0418321ff32200186d061b8186f061c0182e6387ad0073215053dd8bc3ac18717a707000da863059d83b13c47ec3b418334f25fe3ee1a61b3dc73209049b96cc3aea1601177a54c73b054fcac2ebb616811f816e1380018660619c1868061a4186a0609c6f13a8182e2264a6060c0d98182f0b021c88186b060ade853ad3c47d83e4cdcca0bd4dcd20fa4ed1a12bacb9d76b049ad1e3b5d082413370dfa1fb43f8cacab14ec5f9fe83fb696010630f962e0018620618c18640619818230c186706094182777d060bd69909827a20bd5e13fc060c91b018317e0060c000618418620618c18650612bf08186606099ed02edefc1831060bc1830001860060842d5decaf82c1e800060fc18600618418620618c18201b5060f818271ff47f060a02a440608889dde83c01c2a1f5cec11382287b177e1ff23423c47f2272a952267706406d065cbd875a048ac8a83a19fc1cc288182a26506d0651a41eb060e81986d419c0060f0183d060f818607fd1b2060ed3807f11f0182606094299be018617ff2247770ed06d4e11ec2264b16fb4e34c6914102b02bf721cc6416f477b2762272b81054fffd87319048a00060e4183a060ec183d7fa16c22b11dd0fe9eb1de51e888bfb2ea2414fc0ecb658048940060d81837060e0183a7f700fedc405ba03988060e9fe9dc068dbd1dd4036a1dc13fa43fb2a1e416eb5b2da7421907fb29ce4107806084032e9cc14f47ff4247fe6697ae4600b2dc654390519118c0060b8182f060c0183200cba83072ea1ce41060c5fc4aa5dfff61cc2417a97fb7f97fa00182a060ac182c060b9facdd4681b98182f3f87ef0fb3ab1262287fa1787f92297f84304b8001829060a8182b060b5fa83fb29a011fa0b94ac1e84686e47630d2b51a52bddec5c3b2a1ce4106e0018260609c1828060a9f9d3a9fb8799fc1fbd0e4182b7e97eb
  | 9 => 0x15ef06294325502010c95328040310c901654710b0472ad0fedc480508b6ba1da81c4da62a0713698e812ee9ba0ec12ae3ae0018f9063e818fb063f0a27727a063f818bd062ffb7eea681732b81b043b65520195db73a040063d018f6062d4ba8be818b8061d43b72520142027194ca62a0698ae06c10018f0063c418f2063d018b1063bd5d14c0ac018ba062e42ac18b852f7ac063d418b3062d12f818b5060ad5d4f849fd6d868ca815d9bd55ddc6a3238dc74219041c482f37a2062e8ea9ff16acddc2accbc03721c4137a7f723c061bdeb46139062ed395ad52f97cd408f2e60cd062f8e53d062f4b9418ad2373a24f73a70018ef062b9acc45643700018ec063b418ee063c149cd27b7a8063c418af062c018b1062f018b9062edacc18ba2cde53d4b9aebb21a814ff37f0bd37e0018ec062adac0cdd585ad40063a418aa13c0af060909f04e4cd818290018e8063a418ea063ac18ec062a49dd5b372a1ce41469062f418ec062ac183a56d1f82776ec33e67a32d5e02e5dca643904790f43027800dca67047062f82dd0b030ab27a2b86297250638b7298c6410018e30639018e71f677f063a018a6062a018b06aa627dc8643904ad7fb21ce41dc8730904ae818b04f4062bc18ae0018bf0638018e10638c18be1ddec18e4062892b418a4304a818ac4b66a64af08be8b853b8cb818ad0b5062b818af0018bf0638018e2061fc02e1ccc142626c0a90628418a27f843c060f9df0fe36e1cc241db8643904aef6d950e41062a818784e9062a418790018b9062ec187a0a50a01aa061f5fd0ca10d4aec183a12c7780018b8062e418ba062f0187900dc733046c4187b7287f200c8733051ddaed5c8182906284cb4ad00062d418b6062dc18b8061d818391e8060f8991580b771062e81878061e5fc07c0187c3fc1b453b1e626506280ffd4f19a0287b2fddac11fc06b37b587994b8cad0ddfec037298412f97f71e71b318385bf44f84f152e1ce813fb061c06cd9e57d018a110183377100dba5506e1b5cec15a71e50018af062c018b17e37381af23e76b43b1b0060e99d879079c5f018ac0018ae062bc18b0ecbfd7b0418b254cb73a048f03b039839c0062ac18ac062b418ae062bc186c060bc6f9ad81834536289767062c0186f061cdecdff818611aa53123b1e6060b018365a253263e2fd5e7bac865a04bc8184e2fe5245323cce46e0717b6f423bc8ed76a04cf43fb21601ebfd76a0438403ad958100ec6520400629018a5062992fd3edd8018681a352b1ab78ce09ed14935039000628c18a40629418a60619188448803b2e94152d0629c18667bd6ad1237aa528
  | 10 => 0x1063e01932449ce5298ca8173178bb41d41c82ec1937a62b71b07b6dc42410019b3066d019b5066d819b7065d11893803fb71a010e3062061b819b7065d4186f37a066e818ed065e08064f870075437049959f482ea066e989c035d4d412631a2064e41932063f17f42c32e75d6c10664b63f01c300dcba305de49907ad20618c1873388c8193c234064ec1b80066b419ae066bc19b0065b92e85e42f9d3b3066c97801973064e4019508c1d7654290556770064324048f819b36202e323d064cc192c0870019ab066b0196a3ad675065b418e4063a92a85064d81a49c92b52908fc187b27b2ea00d86350652a0ca81ed832190400669419a60669c19a8065987061841862065a418e0064cc186a2624a04ad4a90658d2a83d818640019a40669419a60669c19a806594186e668170238061801861065a0fe11a96dc9f418f74223eced87219042e94ca01143f2e520100ba9420418a1064b4192ee73210904186423c00197e06684193fcbfedaa072ebfa2c1063c41fc03fa1d41237da5e73b0769b9cec17b90649d8065a313694a813a5001977065e01979065e819380a81d290197c064ec19232aa37d5bb172ea1c6413f437d0781e20095402049942ea50201062f80065d41937474062d0cc87946fc98c0065c81973065d01976064ccde1f8c18ad434533072063dc0065c41972065cc1974065d419325f55e30a2065d81935062b01937063f5ddb6a1cca41322060ec1965c873219061cc84241008732304accbc56c4c063e98a418e0062b4ea0c814d59803fa1da015b1064dffa0c86415e13692018ed231062dc53fa47833937106100c9656041a46066962a81b0418e4fcba8190400659c23b206f7fd064001966065a01969065a819270772cae8cb8192a064b018f23300639c433c06384a546210a04b33162933316b51d001964065981967065a0192524ae17a16d81d509ccb01928064a818f032e7695a86300b421080431084201063bd7f969c0250c901064b16dccfc18e37418bc7f754eb055aeb9d875a04cb03b6e520162316616594ba73a05600193d064fc19600658418fe5e106e0d8764804ac0c90192006488c99d857e019270cba9e0b9540804c9d7fcca4584a4c0064e8193c064f4193e063ef2ea042415e53372ad2fa06a5e42b1063fc02d0c9014073260edcb4806d3298a81b4ca73a0698b606c100dca7305fc46001932064d01935063cd7d43f14a05816d96f8a984e418f6062d05a0d7373ab0edb54804ba9d876a06d769ce81368edaf87b040064b4192f064c018ee3bc43a404cc4d16c5e2a12fbc4d962a04cc818f20fcb6580548767a1da813ec732a81b0418abcbfed9a0480cb95480656e9ce810019250649c192806398bed6a56baf876a051278063a018a5429062c032594e013e5
  | 11 => 0x41a65069981a245ad1740f3065ac03b2e9816750fecb4804196c069981a25065f02dc28419ed6a83f25ac1e172d0ff4e76a27f20678c49dab83ee55201067a43f019e5b9fec8a04cd46dc182ab4c862a076a188641001a3c068f41a3e068fc1a606e016d1c1967069841a64ecbfdab049bf2e7b62c10b000a7435058b43f04cc998032e508113362e3819bac9ed76a044dd3e40068d81a37068e01a39068e819f76ba1673418f2061f01a3b067e818a8065c5aec19fc368662062b0186e0ac076067895f419fdda85429048e4de58919e426150201da6542904d9db882610c601066b419b4062c9aa9236b062c019bf0ee3e3bafd76a076e988641c9eba8a044ecfba8a046886e2172dce81003fb2520157513a576001a2a068ac1a2c068b419eb068a44ec2e81a54063981a2f0639c19ee0659419f02419e506a066e019f11419b976b7bb063bc19f500532130419b20cd9c6a4db11bd9d019bf0689419a806690193b064fc19aca5db73a0419b20658019b90659000689c1a28068a41a2a067a019ab32b066c060638c1a2c0639019eb065887b7321090419b5066a1d9c19b456d067b4ca4c9818eb067c44066f019740819a728193e065b81962065cc19b7066a419b00019e6477673065808d86f73b04193a0638c657817556e067891cc00688c1a24068941a2606790187d066f9ed001950941062f81a27062fc19e6064f4c99d8c19e8066c15a419e90658419a4d7321090419b00639819ec23e063ccd89599df152a0ca81065b819381019a1251cbb5bdcec100d863304006883b6fdcec1064c15e56a0c86dc2c10ca521806976cca810019b9666064cc192e062dd5b05a558819b65610019f7067e019f9067e819b8067d84a029d60e987680419fb066e81931066f01b019a206b5819bd064dd4f418e06e20668c1b419e10b6067fd9b01960065fc1978ba872190419347fe338061bd6d80261c9012263280982108045d0bcc196e062c4f32100ed987043f43a87b71b05cb0187a065c80067c019f1067c819f3066c52d0bf819bb062b019b41818b52e26f8573065c5d064918cadc6c1a82b71b06576d8e8194ca82a043b03e8a940067b019ee066b018e24af066d8bfd6329062f457a8324061a4c854d44ffb23f5ec186cb73a043b2196010019e8067a419ea067ac036dccc12fd529327066a819ee56a0659d3841815fd35ac0629031000679819e7067a019a65b0066a419201e75a817b2fe4a9062dcadd4c4c9818bc2ad7d0832b71b04bee9b6e0e810659019660019e20678c19e40679419a34713e64ef0e56660f307240187e0679c19a6063f599c19a8618ec196eb765429059b56c9f998a09d5ae89d0196a0658c19662fa639324c95d73b06a575cec1a85d73b04032551010fc9548042ed38128c3250820100fca94042f15dfb6a1c24126f7a4062ae56a18e8147e2f9ca8fe7b0418ae
  | 12 => 0x1066841aea06aa019a24ad06aa41aed0688199d098391cac1a7113b37672c135061e1ca5ec59a1613622f72a06bb8695cec1a6e0699c18b0530501e131af4ba2c2901a243fb62a5fa060ed6a41e58c43060981a730618019aa95a832a04cb018dccc006b8c1ae406b941ae606b9c1aa4063bd0a61c6810eda868041ae07651f21711200ac065f41ae606a912a41aa506ba41a2c0094321045f9cd5d95c98dc5c9c4c01ae9061cc19751313e4069a48a81a6272b062adce0197e3ca073386886a8c0dcb46984a44885f019b70eda94804e984a86a8192000eb95c73b041a293eb06ab2e7b6168124006aec1abc06af41abe069f01974068c01a3106ae9cfdcb47b05ac3e82981aa6715065dc1a7f63d00d763505cfc1a6636b2c03b2a1417206fd7a5179068f9bf81ae20688dcbc1a6200ca942045941a3a1e61641b8730725068906e96ff2175cec17263e522f2ff265623065f02b41a65c9ed85a045d01aa5b4c852a0614b5c6c1004955e5c801a38001ab206acc1ab406ad41a737760a957806ac478c5883c46b01ab7069d81a3e067f1df84cc1abb06f174068ed4c2e76196813bf001ab006ac41ab206acc1ab4069c4d1e11600ef07b065b01ab5069cc196d47806ae019eb774069d82bc1a3c12077c068f44841ab91327f1068fc1a3e0abcbad75b041a380a7065d0ebcbb019a1061e95d53e81a6500ba542045f8352c36b1149949c6b5d873a046101828001aac06ab41aaf069b5dc1afc9d81968065a51e94a41a3a065c42a59dd493b63dcec1fed87090432d4860106092d760ca81001aa706aa01aa906aa81aab069a0f069c881b813707206ab01964063e419e2068cc3f5bf1baddcc1d81ab00649c1a300eca848058a5bc53f418e7081a330c1a3476a063993e801651419ef5ba001aa406a941aa606a9c025509811b4133064fc1aa8065802881a2f76f068c01aac068c5f901a2c065a02e5486012ea6f1001aa41613730ec065e0006a801aa106a881aa3069841a6b7246f21b11300bf06b064f018e6066ac1aa50699019bb72506999b981a2c00d8732043d5bd01fffb5cca41063f018316e276a068ac9aca8018a800fd87504182c6e2060b84f769d952412ae0616f2068947f5a067fbb27f62c16f30ec95480554f10eca948043b29da01cafd76a0419e100ca8710440ad202bc03aea501b9eca8a046cc7ed7ddfac0069cc1a74069d41a3473740bc8192f066b94e539e52e98a812f3060f7729882415f40986208047c943b812c740069bc1a70b94c73b043fae5201062cc032e61c1b85c73b0435ee060d8cf418e5b86c73b047f53b40068abaff2a2811ea0668c3ae152013af009f96c65729ce812366b21286a60ecb9480400698c1a64
  | 13 => 0x41a790658c19670e33c39d010ba96d32b05e077066f819aa0678325b4cac1001b3b06cf01b3d06cfc03f60d413819a0066ad00e00669c006ce41b3a06cec1b3c06cf41afa064902ea1d201067d0197e06cb81a6306cf419a9069cc19616f9a87da3b0418b6333063bc3b02f368c84241062e56062e018b762a1b4cac15b8fd3210907b4c84241a87fd3b0761fb4ec12c3e02eae729da810b96218043ee5960117b2bf4ec1ec9fa8b065b28ca81065e0006ca81b2b06cb83fb2d6017fb068d321fb4ec10ea001b2706ca329ff4ec1ca7ed3b041a300be0b206488006c901b2506c981b2706ca01ae53a56e1d281061c019bf065a41af906b9c1974065d41b2b068f819270b824de97d0c06aec80639019fb12306a9c18bb06288be372e1ce41dc321090418a4064dd6c018e10628ea134cac16b7b86c32b07fb4c86416ed5a1b87ed3b04006bf41afe06c801abd19b06b81eb81a3700ba95205ebc1ab3446984a019310098420076a108641001af806be41afa06bec1ab906bf41abe73e0629c18ab001af706be01af906be81ab873277b76922813620206bf01abb06af5cf41aa316d068903dc1e818fc73e062a9cedf8dfc01aa406299cf06dc476d7740aa069e4196b764157a02ac7001af606bdc1af806be41ab777a7682271c2066c81a2106bec1aba068c5dedcf01aa20688c18a973a7e257726073b06bfc6d9db01cc1a7876776e77e1390ac7720b0563001af506bd81af706be01ab673006bd1de5d9c8986944d06066c41a2006be819b206ae5de9cec1aa116b0688818fa73c062a1ce5f85fb88fdce81afe068bddcaa571cec10a776a069f561a1065a019b4069d9cf57b0683aff72a8100dcba705da9cfc7d02986f178c18e4b9ed76a04ce5b63d066d81a7f1af51d001af006bc41af206bcc1ab106aec1c41a8c06bbddd1d888844bc2ec19ac06bd41a2b066a4b91dd41ab6069f0598e85d941a2f063e419ba7347bc06114673506be46c0427106795d99ed07a819ae062ec1a72564066f4a98cb5da0ff819b513332e76c94ba63a0656e98e813f50ab0b71ee0b464390006bb41aee06bbc1af006ab918c1aec77173f1fe12c0b806698b8419a9067e01af2066a81ab1068a1dc81ab3069e458c1a2c063d818f2734066ddcc5ee5f980369ccc1da8721905cc01af426c0f806781d8419a9062d81a6d066e0a84ca1d8cfe419b012e0b2329069e4cc83e5ce06c44b441eda82d71b058d98d42a257298e810c1c0006ba01ae906ba81aeb06aa5dd01ae71f91780b30fd2bc066901aed066941aac0688c1a71069d07d9cbc18b312912a066d4c941bc19adecfda9a041a750a71a5b4ca82a04006b941ae606b9c1ae806ba41aa606ac0199f7371f61751240b0
  | 14 => 0x1066f81bba724067fadb2a128196ca84a043942d90ca01068e76a590e41125001bea06fac1bec06fb988c1af506eb81a3b06ebc6c419ef3eca96d74b05384006fa41bea06fac1bec062d03941a39068e822c19a9064c09062f41ae0287a0606db019c1f0006f9c1be806fa41bea06fac1ba80f1065e01bec06eac1a3806c8819f206eb419ec065955e54801a6506dfc0361d0812b74660fda958041d419ef06c880369cc812bc001be306f901be506f981be706e903b438031e3068a41bb906fa01ba7068d01a3506d9c1ba917843a1819a432e064ac4062e0eb40321d901062d018a91019a8067c81d8fa0fc4190edce06506de9f06c065942d0006f841be206f8c1be406f941ba20eb0ea064a43150860106ae018b50bd1e006e901a31068c82594860106d8c19e443600b965004197f07274eccea01b76062b01aef09642180418f10d6ac03721cc1067b018ae001bbb06ef01bbd06ef81bbf06df03941ae3186ec1a2106ec41ae606dfc1a2c06cf019ae00b9652041b3e16f066fd0c41970166066b0e901e4606dc97066064f42b25aa1ca81064ba8ed3b05a0a6067a321f4cac1062a4006ed81bb706ee01bb906ee81b770e006af86d8187d069c819fc06eb01b7a06cdc1b3a16b065b0032ea04106db41ae60fba9580418e81cbd4dc019370679198c19365220cbd02b56ac2dc19b1181bad721928106e001bb406ed41b737ed0fa00b9655041b753c19b606b8818aa5b50bf066b83841cc03b5cd41c86d32b042c8006eb81baf06ec01bb106dbc0361d881063841bb200dc87705d974cac1fd765490771d9524107607712d0a2ebafd8b06ebfb228106693b1ff4ec1b9ec76a04006e901ba506e981ba806d94b94187606da019f507c066d019a957206180de83b2a5601620001ba206e8c1ba406e941ba606d8c2b15dc1b260098762041b7706ab01b651680ba976804fdcdd4e98ebf72ea0e4106cdcc86a02c120506484fe25cea02c1cb9d87b042e5cca01001b7a06dec1b7c00dcb95041ac3258860106df4cd15f9be0de8006ddc1b7806de41b7a06dec1b3806cec19e8065f01a3822f96a832a0760c84241f832109053562265c5d874a0432d886010eda958043fb71601edaf83b056eadb68ca810669c006db41b6e06dbc1b7006dc41b2e59506d8c1a7806cc419be06aa19e5cf0f91cb819253e8063b03aea1a0106c063bc1926203fb21a010cd95c89d78265b062132001b6b06db01b6e06cac1b2e066ec1aa5065bc1ace065e568c188006da81b6b06db01b6d06ca8ba095606b306cb419ba06a90a8c192606598196e72a56d062292dc1b1b009642006e7b61a81864d32b04006d941b6606d9c1b6806da41b267a036100a8735041b3a06ca019b5069fc036a0d41065a1c9019fb0638818fb380361cd410639418850ed3322a20eca868049ec1b2c06fa96c32b04193d4ae7b21a81001b3e06cfc1b6006d841b6206bfc1a19c81b6306c8819af
  | 15 => 0x10ac1650699078d1841bec0b8065cc19f8bafed8a04192c068ec5845b99c19f01965060f4197d068941a7a064b4df419a2120275bafec6a044d7193b4ec1065e40070ec1c3c070f41c3e070fc1bfc1650600741381bd06d981bfe06ffc1aac070801b7606efd0a01a6007e06ae51b55d10a81a651bf43d2224253c4081b7b06fcc192906db019200b4065881a3816b001c3a070ec1c3c070f81bfb061d45e41c3f06ff41bfe063b01b7506f992c418ee0609cb945c099c5845881a710eba8480418fe6610658019363f5169069a41a36069a059ddb80070e01c39070e81c3b070f01bf916206ef00261cd01069885d81a7d06d881c3c06fec1aa8070fc1b7206c841be3068f01a2a410901a2906ee51a58bc03721d41dc87219047067909884f04f419c506890c07081da81a41a01aa206a1bb06fbc4b4260c820142d72a0e81da83219040070c41c32070cc1c3406fc99b81a264dff41a7706cf01bf406bb81bf5068918e41bb9068d8192e069e0193e06680197b06ff1d981a601be1291b7feca719041a7d500070bc1c30070c41c32070cc4e41ba406e981a3a06fcc1aa0068d018fd96a873a050065f41bb6064ec1a75001c2d070b81c2f070c01c31137301a3816c063d01a7306fc41a7e141a320c18e93c1bb5068ec1a74063fc4946cc1a7a081ae606f95aa82ac0070b01c2d06fb46dd006ba41b67065edfe41939001c2c070b41c2e070bd9261ce81281bee069ec1a2f062063e018291b57c4001c29070a81c2b070b01c2d06fa84cc19418fd241bad068d05a01a6f06fb41a7a06d901be106ed41af3068b82e594e01067946cc4f9fd41baab6ca74a048d0512e063b04be5929cec169b069cc1be01ac0b53208043f402d50d01063d800708c1c24070941c260709c321d92010c87438059261ca8106af41a716281e80b964380418fc06e9ed729d281069943d8192b138065b41a6b96ca73a04006ff01bfd06ff81bff070801bbd1260f9541f01a62070841bbf06f801a6d7c4ecb1b106ea01f41a214732a7068063a81bb4063841b2d06fa419303e20638c35f13bd4220a12ed973a81b042842ad4d0bcc460006fe81bfb06ff01bfd06ff81bbb06c88518f901bbe069ac1b3506ded7a019ff06ae41a2a6a92eb332063b13ac2a818f7feda809041b3600eda7505500a76310509cffc1bf40659818f6001bf606fdc1bf806fe41bfa06edd6a01afe008763404ef16a81bb9069981b300076323041b75060f819f90658c1ab340cb36a58c641062bc1bf0071063c19c018e50eb001bf206fcc1bf406fd41bf606ecc2ec4c41afd06fdc1bb506ed818a40698c1bb706cb4197046d7b306aa8197146206df819f70629801d0c84106f841bbe1270aa062d87f92dc80f8066a8eec3e41bbf068a019300679002d509010678b72108641
  | 16 => 0x100cba77041a760c1c65006421204adc6dc1a39070ec6e51001cb6072dc1cb8072e81c77063c4b841c7a06c9c1c7bcb7421905290f9e5ae9d28107fbaedc7a07a7f722817660fe965807aff71e8196eb74a040072b81caf072c01cb1072c81c6f063a46e01812065d41d01af4072cc1c7106c801cb606fa4b26306adca233145fcfe41ab2070c819fb06de0ab979c1b2c1e4070ec1abb066d51a86f81abe06aac03ae55011bb6a44320c18304e54b106af10bf699086411b477f066a018ab23606cac994e3c0061881a2206e85f800072a81cab072b41cae071ac6d06cce065c5b07006d981af0072801afc06f948fc186b20a069ac1c37065fcaa81c2e141a29069881a2d1aa068b06b04061841a21069a8f901ae06ae06a9d7e2e7aa1a81163a87ed3b0458c6ac0072a41caa072ac1c681b106f88187617316f72a1751a51ab001ca60729c1ca8072a41caa0719c18e11b01b406d881aec071f01be13e023b068f81a25060f46981a29061d41a2816e1721a81a41747291aa001ca5072981ca7072a01ca9071986bc4e81b50f41b61071ec1caa071a41af7072b41be0009854004187377773806ab4036ea001062888a01b220eba768041a6006ed43081a63070bc68ca886885c01c261a606885c941a251a4068900072841ca2072901c62071901c6e068d4ee41a34070941a30001ca10728c1c613ebb84c73b041bba0708c9fc1afd070b10c869c3ae10a01001c7d071f81c7f072801ca1070f869ce06306b8c1c60071841c6206ee01aa600ba875048c53cd1b43a0c9dd891c41ba572b070801bfd06eec9f16d41afa00dba77041a76070a108b2a3f5ec1068a53cceb01bab0c1b700668656a19281066840071e01c79071e81c7b071f0689c82e5b1d2c1067901aa373b06ccc1abd070ec1c7f068f88b1cad3b888c1ba8a86b74b043881a2d009532604af81b6c95a632a06e9b1cec16e972eebfca6a041a72b64c73b041aad061c01aff72b001c70071c41c72070c41be609be01b7b66523742c63e4727f0001c6f071c01c71071c81c73070c05e41b7706ca02a1d0a0106eb81be406f9436a1da01070953064d01b29070c41abe06fb81c240ba1730ba9508041b7d34edcbf81a7106cac1a2506a9802594081065fc517407b064e4e8c1c39b9d876a0595cc42813aa069981aa509ca81c36070e5cb01a30066a053a8002b01b60064f42b800719c1c68071a41c6b070a018a263e071b01c2b06ae0e9c1a6c06de003b721811ae0bf1746270e41ea064fc2f40071941c660719c1c26064b049c1c6a13e3a5144f5f96d7218a814206f3fed3109056c618b4c6c10fc001c61071881c64463105c41c661640b7001c60071841c620718c1c64070845a81be406fd41ba006ed81bb706fe07881afc070901ab106af95e4980035cc8c106dc01bf6
  | 17 => 0x11a04e2066a01cf61a90618018ae0b3070840074a81d2b074b44925329ce81681cec00b964604412a072c000749c1d28074a41d2a074ac1ce82311ff072ac1b326fe070c81d2c073a81ceb06de01cec07189eedb1fa12006be818e84ae2e9072a41af917c43906ad8500b9644041afb128068b41cae47e0b94328041b3317306688021908c106fe81cef22c060e41b33001d24074941d260749c1ce422d06cb83e81ce706dd01d2b070f81b2806ca4186d639081b327e806cc44801bb10ff063c01cbd001d220748c1d25074981ce306ed18e01bbe06dd01d2a070f419b722a06490506e8419210649b2bb5d2810649ad7290e8106fc802d4c9010fb068f81cb9072f818ec001cbfc84ed3b041c38b5c842a041aa4068ed4990c681001cfa073ec1cfc073f41cfe072ec1a784f6070941cff072f41cbe063a01b6b072fc1c35073801aff06bb47b4e0b96508045815a418ba069e01bb157406c881aeb0b10739c1ce616e00743010539c1a3706bb50a84a44bc1afe4e20738d0c8a948187c2d72a0a81a82d31b042d1e96e7fb6281cb5d74b053d97b00073d01cf5073dc1cb44bf4e30b1072dc1b64072e04742d31b041af706cfc4a88b00073c81cf3073d47b47a01cb506d8a5b29d2810ea06bd41b3d0b64308048a44940073b81cef073c01cf1073c81caf066e849c1c7b181ce406fe41cb206cfc1b60070a44a0bb81af37bf06b847842e594a0106ab84b819e2071c49e43eba87390559c1aa4069ac18ad1b41ec069bc18bb06a986f86a06b41cb74261a31ba1bc1e32b3001ceb073b01ced073bc1cac1f506e902a1d8a01070a81ca2071b81cae06cec1bfb06bbc4c419fe066e05a5ead2d059c6f01a6d001ce9073a81ceb072a81e8206fd01cee07091c062a9af8ac12953ac1869001ce9073ac1cec072a41923770079401b01cf0072b41c23061fc3eea1a0106ac8d068845f018a806bc06068ad2d8b071ad8801b654e95fd06e107d72a371ec17fb069d4206c8818e506dd1ff5eac007506ba01ae5074001ce4073941ce60739c1ce81ee066ac1cec072a463f6069cc1a3106b845fae7b29a81063a41ae6063881aff001ce20738c1ce4073941ce60728c18fd1ec061e419a90729c1bfd7f63fc0628f29d086416e506dd07bd8bc33f3068b9df01abe063a9917b865d32b0591e3001cbf073801ca0063e87a42aaebf71e8106fa41ab0062cc1abb001cbd072f81cbf067066901ce2072848262534186b80072f41cbf073801c7d2bc072841bf7071801cac068ec0072f01cbe072fc1c7c063fc190842010fe06cb01bf52a906bc41a7b069e01a7a1ba001cb9072e81cbb072f01cbd071e81c2d07f7419a006dd41aff072f81c7d06cac1ce106fd01aa026e53006b8818be068e419be23e062e19a01af51aa06ce01ae7063
  | 18 => 0x106b8daa4512d215430a041abc060bc1d3592a631a06a575d2c1060c80075f01d7d075f8be81ab406ae81d3f22b219870a041af5074a42ea48601a9d832a04bb80075e019b206cb81b740eb06ad4182a1cd06ad00075d81d77075e01d79075e81d37066c4a8019ec063075ec1d3906fa01d7e072c48073f9606fb0193753906fd5406e841bf6071f81bbd069e81bab06eb018e706ebd5801bb006ed52532b96d73b041ba5060901cb41818f84818aa062e81aaf06bb02ea18e0106dd01ab8643871b041bb66f6060bd9f439c1b7006ca94a58c6810eb521804182406ab87001d70075c41d72075cc1d74074c419ab27a06ae41d3b66a067981d75074cc1d3406f881d78074d41cab0ed073d1d975cec1073dcf061881beeb95d74b054981bee27c069e01b6b27e06d9403b71d8100edc74071935cec1ec74219054841ab8141d211fa060b8aa41aa8062d81a3006aea10b5c6c163206ab81941c3f070c6e7b61281b9d864a059d40075981d67075a01d6a0749c192922f220070881c2307284196c064cc1b31069cc1ab1070ac0075941d660759c1d2626f06ce81b7006c8823bc7a2070881d29072801bac074c1aec1b6a0e306499b0e5068ac1aaf12e2a406ad1d981a720018e706aec1879070e800758c1d64075941d24738401c6e074981c200749caa8ca96e93fd3881b386b9074c018e60958c187806ae81c39001d620758c1d64075981d2326c073dc1cb7072881cfa3c7881d2600d743504aa07896e01c22cb9d74b053f15bd599c1660c1b6b132072a86301a2627f767107947b852c7c6d361ce817aa200074f81d3f075801d61075881cff16a1e62c6f81d6307485c981d2206ebc1c79638073a9ca06fc1b635b526406ffd485d932f61d28142e72b5211e2564068ad5b158c6801be90cb4328047b179c7881a364346e0074c55c91801ba30c5432807176992811eb42d7a5b4da73a041b720edb42806db69ce8142b971a054fe5c6a02c1069880074d01d35074d81d37074e01cf523e0670fa081b06d01d39073dc1cf806e9419fa06fb41c74073b05ec1ce01b506ce56ac1a223c1b29136074841cbc401c7e13b7294f553a4251b913a76d1ba42c66d17113d001d33074d01d35074d81d37073d01983e41ac1b79070f81d38073dc1ba406e941d3b073e01c6e078067e40261098122512b06c94182317906cdc1b3b063ccd801cb406c90af8197f5211a7651901cb606b855903d19ac1bb04b95342b62f97bae7f62c14fb2340feb65804a2b606df43b250a0118ae959cd9852bc0c4c4192e06cd41cfa1ad06190186695a843a041bbc001d2e074c45881b7fb6ec84a041bab13e06ac41a36001d2b074b01d2d074b81d2f073b08d44881caf06cd81c36073b81b7c07198606c801cb306bf818ec068c8706dc81afd2b8
  | 19 => 0x10018254aa4ad4ac001db9076ec1dbd075e9cb5de81d7f060b01cb11fa06ab87f88e01aab5a306fa5e9c0076e41dba076f01d791af075f01c29073cc1bbd57b06a980076dc1db8076e41dba076ec1d782e14c2901a2d101c73076f01c74075ec1d2a073dc1d6f2fe06eb01b7e073a01d6e06a90af41a7e57366106bad6f07f01be707380186622c06fc1ac54841bf6074ec1be206a9836990a0106be8186f06ca4cb4197906c06bd1506bcc1af5073e81d65765f73b040076d01db5076d81db7076e01d752be1d0076e41d77075e01cef073d01d6c075801d3c06bd81da1073941d6b071d4ae81c81af306ba01c73072f01af206fb8b081a7b29eb01ab17bc001db3076d01db5076d81db7075d0af41d26074a01cf3074a41d2a0719459c1d6b0717f00ae075dc1d3f071ec1da01c1ce40af06ee01ae7201c81be30618819764a41f826306a941cf01bb073dc1ab006f840369948106ef4473c4a500ed65405cf15369ce811ba5e05b8076b41aff06abc0076bc1db0076c41db2076cc6ec1da3076901d73070801dac1bc06ed01aae06bf80076b81daf076c01db1076c81d6f2b807b281db3075c41d72073a41d21073b81c60075981d3a074d81b62075ec02a1d001072f81a7a071b8acc6f81ac1b6006b856c81c6c072d454f757706f9c413d0c2982a4206c06ef4183c069fc19701f2001dac076b41dae076c01d6d2b676d079073b05801d64075c01bfd5796a6072f47ccb845f81cf606b815d9eb41a727a4067d86800076ac1dac076b41dae075b0ad41a721627a30688538c1e01c67076c01d6e071a1d06ed81d3356706fc81bbb060e81ab8065b81c702655f36351f9001daa076ac1dac076b819e50770719c1d6e06fecbc41baf072ecac01b7d06e9c1a717a12b87a306a8cbc88a00076a41daa076ac1dac076b41d6a06790acc186d2e8072c41d9f981cfc073f41d3e073a41d20070ec1d6106ac01c7f06cf41c71075d81d6d069bc1a41d310a84328041cb9069d4ab81c2106cedbbc1bad06af16b41be24f2073c855721380a40a1062069b9ca64a041bb7060d82b1ad4206e90ad5df81aa05ea22500ad9f063c9e001da5076981da7076a01da907598abd0072067ec1daa075a01d6906fdc1d6a073817074b57f15a01c24063061ad0c01d2906ec01cad06ed41a68060d018692e406fb01bb3074981ce4069ac183506e801aad53c4b713506bc84071ec1c6d06b9c4b47cc1cb6074f08d41afb52c06ae41ae366e06e8818f1c84d73b04037218c106b881fdac42a1c6c0076881da3076901da60758cab01bc0190c9c106e841b76070f41d65076a4b071981b685f806106de0183d3d90e1c2c162a581be372323ab9c642a041abc
  | 20 => 0x41da83e106da4bc87b4a601c672aa24cd3f6a1c241001df8077e41dfa077ec1dfc076e4c88395c281841881cb4076ec1cb5076f01c69078801d330b833f0708ca816d03cc1bed072c41da066f062f81c3f0f4070984c94d73b0449018302a72ef081cbc06d998d0717f071901ced331073ac0077d81df7077e41db7072cc1d31072e41b230678c1ced3350a30e80738ccc00077d41df6077dc1df9076d9af81cb2076e41c66074c01abb06fe8cd13067881b6406c880077d01df5077d81df7077e0bf8206ffc70e1072c41db807195af41bf906ae924e506d8c1da206c841cec7fb333001df3077d01df5077dc1db42fd063dca8c1c23075dc1bfe4a218380182c076d81db7074b81dab066d8da8193a2eb0818b9073ac1ce9072ec1b6a7215a9001df2077cc1df4077d41df6076cc1da106db41df7072bc1c63074b41da012606d841b33c96d73b04dc01c3e32e32bda8f73b040077bc1df0077c41df2077cc1db02f906ffc1ab3073e0187e069941cab077d01db2072b01db3071841df7074a82f13075c01d71075dc1c6e601d7306fe80150c981071b81cb806ff01bfd06b818073981b36075f01d7d06df81cb3681afe06fc81b3944352106cecf36d09036527e06da4432b076e5cbc0077b41dee077bc1df0077c41dae2f77ae076a01aa3072a81c3f077d41d2816a6e7075ec1c6c0ad063a01d71071b418e01c1cb706ff01b2706ee169771c84241070b019f2109f2a571cac1076d9cb019300ba8328041b65001dea077ac1ded06890bcc1dad070e81df106fb82a4706e06ce002a594012a2072981be5070acbd81ae4070a400779c1de8077a41dea077ac1da87a841b84032e5501061daea35cec1072841ca2076a41c36075a58f01b600ca832804c841d7206fa41cae062a81801cf5274072a4187322806be01b3a56ba96d73b058ac1be0fed7219041b31230864d72b049ec0077801de1077881de3077901da1067ecba81d35074801d36075e01aaf075ecc9c1a36075901beb071f01da4070c41d6e073c41d6f06fb81be5072941af4301ab206af06cd8a0322506cbc8b89c0266a7bf27a23e06ef41ab92ee001de0077841de23363350768c1b3a066068067001dbe076fc1de1075fcba01cf806fa41d22076841cf96bc075981cfd06fb01aad06ae80076f41dbe076fc1de0077841d7e2e7068cc2a81de2076801da1070b81cf8074fc66b7075941be25a04ae074c01c76073f41d7526d1c1aaa071f81cf75e215d841db247047c072d51ec1b6e4a60929c186c4b0073e92ad2d52a40076f01dbd076f81dbf077801d7d2e67aa06f9c1b3a7b2076801c2d4b25ea074bc1d3706f851d418355e34b45f20c32d502014be4b44774b24734b0
  | 21 => 0x1061d01dbf22506fa8da18941e26065c02077d41cba270072ec9b80078e81e3b078f01e3d078f81dfb227078fc1dfe072ac1d75229070fc1a2b649c81dbc072f48d9a2280729ccc8dd00078e41e3a078ec1e3c078f41dfa069d0d8c499b06c805073d41cf6077f41cab079841d741b606bb8e81ac03e41a3e064b17d419f00758818e80cc885cc1c245f106dcd7f01c62067e81a26065b819fb076f4db819fc321710b05eb8d990801d3017517c001e38078e41e3b077e0d853881dfb072a01e3f077bc1c3c075a0cf41b2506dac1c71071cc182f0e3077c4258c8201001e35078d81e37078e01e39077d8cfd21225c1afc101cf1078e81cf2077e41ca6078f4df03d41aea4c1cee075d41ded5f106ba01d661c1c65060a818e406bac1b69068983568067a81db7067e02b0182d2ef077bf618c8641230380078cc1e34078d81d2a073c0c077840078c81e33078d01e35078d81df333c3c3fd406be41cee078a01e37073bc1df6078e81d6d0f237906b9d0078ac1de06a9068dc1c3b067cd7b81afe06b941e3c067c819ee4c19e9176071881d3b063841b7f00ca87704d076c81c6b070f418f5549871a041d27072f890bd063a86f01a7d0ba953804a062fc1be60b95208041db00b3068c4ee81c2506af418b406392e7610e81068fd94a1c2c1ba6e74b042e4c8201062f0c9504281062e8197f064e00078a01e29078a81e2b078b01de9078b41dec071e41d63067e41a2d076a82d51c41d39076fc1b3c06d9819bd06d9ed7218e81129001e260789c1e28078a46c81a73073881e2b06ef41da82e006ad41a2c001e25078981e27078a41de606980cbc3c87073841ce2077a41c77078b41d601a20e536c06ae99f018f85e1068a92c018b4066f04fc1bf05bd06cfc19e8064e819e777b333162001e24078941e260789c1e28077941ce0077e81e29073841de8071d41e2c074fc1dfd070a47f418f5070dc1da6069c43c59ec60e406ae48980190c881068a08ec1af106bbc1ab6112d019e423a070a4acc7b41dee46c073e81cf7067c0193806cc07c07fc7c87c6572a0e812fa07294cf325b5d2c1071b800788c1de1074ec1d3f066f418af073dc18e60ad001dff078801e21078881de0329069d51183b018c1c65078901de2072f01de3074e81da10b15bb068732070a8ed01da7676063e9206fd01c66101dad073dc1a79d9086410bd26a6b44660ab632870b040077f01dfd077f81dff078801dbd06dac1da0072e01de0071b41d37073841c216391ef0638919019b906dcc1cf2073d11f81b77da8e73b052001dfa077ec1dfc077f41dfe076ecc903069c0c0e7781d25077fc1cb7076f81c6b078881d3506b981d7c0ac2a25b60ba063075f81c2506ffc1c61070a0d063ac2ec1bef127073c83d87
  | 22 => 0x17f1078bc1974a65b73b058aa0c681065f4007abc1eb007ac41eb2079bd8067c01cea114079c81cff074801eb6318b4bc01d2d16e079d41e797019f87ef067901a72073ec19f7064965b2e928196cb84a04d14b7b54e9078b41d35001eac07ab41eae07abc1e6c541821eca8709059e03190ca015200a7067ac1ce57bf6a3066fc19be3c1e6d069dc1cfa073ec1de47ea068a81e2d065b41cae2eb074a01de806780b841a6d067d41ce077333907a95dc5aa41d21181e2a7e007890a65a432a041c237b11ef7b365cba4a0590fec658071bb69281001ea507a981ea707aa0e068865ae1d281073d01e262e5074b802e10d41843b70b052f8ef996a0ca81079bc1d3e078bc8590c2814a54a40ca6218069b6cca81001e7c079f46169638074e4f8c0079f01e7d079fc1e3c141da3078fc1ced07a8c1db6077f01cfa0c5a01f41cfb072dc8941cb2c74d73b041c75001e7b078e8e8c1b3d072d01da1078f41dfa06780ea0193fdca8439041cae001e77079e01e79079e81e7b078e01ab207406f981da2079f01e3b073a01e7f076c81c7c072a81c6a2be065a09c06ac5901e5c071a41df90b5137060989e4193b639871a042a5206d901c33639261077e81c2506f801e61066b5edc19bb96a843a0490748cfd102aacb6d74b041ca4061a41923076ccc90c3b1341bef075b0b1403b2a501b6eca4a041cbf163072ebfdc9a040078c5f998f9e981867066f019b3161a42d71b041daeb6eda4a040079b81bab173060431870b05498c428100fa65690ca8106ea32935cec1b5ca42a040079981e67079a01e69079a81e2706ca58c14f04cc1a0b3234bd074881d71078a81e6e07684187f101afb077a9af44981a270c1da5069ac192c12773f2f753f070c41f45893b01e2506f85c886b4614e947001e65079981e67079a01e69078981cfe132067281d21072ac1d70078a41cb6079b41da0068998a01afa3fa3f2071a84941de9069a8ac428c1d2f074dcdec1e242661c183a061f849b6a3b5ec14ac0768c19ff73d2f5160214eb2e7fa2c153c4e96ff069d94e73b041e41bbd1a90c5210804e8317650a81001e3f079801e61079881e63078804b01844073e18a41e23072c01cb10799c1d7a0c1c6b0648c1cec073b41c640ff077e819fa3a0073b81f41b7e0658c4b81a6116146d0698c2071bccdcb9cde5f072b00077fc5a04fc1d7937513e066a80078f81e61077f89c81caf075e09c01cbc072f40078f01e3d078f81e3f079801dfd366084a41e61078801cad075dce077d17fc1de007498dc81c69108d4192d076f81aa9001e3b078f01e3d078f81e3f077f04a1d1c1d66079801dff072b01cad0798c1d767ea071801a2c0fb076f41b8306ea88f4a881c2e07906ca41c2d074bc1a28067e019fc5fe2b0277
  | 23 => 0x41eaf14007cb81f2f07cc50dc1cfb0eda62804a077a81ef0075f47b01f83b254a011644c6c027f507ab01e41eae06aa01e8186b0aa001f2e060cc21d0c6010731e9069e41a7a001f2807ca41f2a07cac1f2c07ba50c94801842b81f2d07bb01d79075e81e63075c44e85c44a86e81e350769c1da86eb07bcc1eac074cc1869068f41a6d068f81aab072e5407aa41de706e3ce0728c3a01e2024ac03801dfe0e1060c41db407184b075ac8067b81d3a40032e99810a1075a41e6e075986f43fb6da010ec6428041e64ecfdb6a0727b69a810fec95804007c901f2507b890acfa81d374c48c1d63075941e3c501e6058ec81a2f5d57bd60007c801f2107c881f2307c901ee106dd84c84881f2507b8c1ee4075c41f28078ec6c81ea8078b41e7c1391e06e307bac19e6065d01b2d07a9018611bd482e90ca01075841c630b800ca645041d610fca658041d6116c567078f03fb596017b83ad4d0001efd13243807afc19e1079dc007bec1efc07bf41efe07aed0901ee9611e43f01ebe075ac1f2207aa41c7528fe10801d300789c1e7b33c1ba07b0698ca89be9ec41e75069905ede92572e9281068981a3506088721a430a0418f70cba218051b6eb60ca81001ef607bdc1ef807be41eb63ff077f83dc19b9530562181eb9075981e30078d01e22337076a81ee0075ac1db6075bc9f41e787f600dcb83041a7a0d207b8e57299281071b8183f074076a4007bd41eb33fc42f294bc1d7507195cb84a04007bc41ef307bd01eb13fa063d019fd3a107be01e2b1b07a738807694c06bf01d26070a849d92ea0e81071983c03f2e5601074b81c69074bc2b81de60779317590a8107b9c1d2f074c32ff69a81067eb6a3f9ec1d64e73b05e98007bac1eec3f377a13207ab41e65426271071901de1076fc1d750708819b6060d4007ba01ee907ba81eeb07bb01ea93f2072061dc1b8c06053f0e607490d07bb41eac074e41d3a07bc01e23063b019f5537379074c45e81ced0759c6a1aac1829068b419fd067f81c41be177f320b96d74b0439c1e6b066ac1cfe067addacf0fc9658041d6c6e6533edba879054b01c01e61c6dba4a054b867a00c95218050801ec1c3eda4e73b042888a717690a81a42b71b04007b807941bfd0740c95208041d0007af41ebe07afc1ee1079f819c186c073e418d4d02ec19ff400150c88106f801d7807a801d2d074b81ee4077dda062c41ca3074941d3b17c077ec1841ae1074f01de9073cc1ea76bc7fd0688419f1067c81aa0066801bfa07ae1e889078f5fcc19e2068b41e37b84d73b041a2b06c981e7a09652080432594a0138d06889f89ac80290c90152a431a05fb40290c80106b068881a2f52a310a05ea4007ad41eb607ae0ef9e521068c41a33077892079e01a7d0749c1e3706fc81d2b0ed952806576e12814610edc6c14418341b7134
  | 24 => 0x10fd078941aaa1ef076bd2841e6107dec18e906cbcac2ea39d2c1074f4007cc91ec9901cbf06aa01f3c001f7007dc41f7207dcc1f7407cc51e83e81b6d56823d13c0f5869874a040219504113f07dcc1f3207aa41cac079dc19fd069841ef007c941d2507bbc1da807ab42ea14e0106ff019f31f20759019fd06aa47e41f2c0688c1b7f138067fc59419fe06b8c1a7c001f6c07db41f6e07dbc1f7007cb51d81c30513078a01f7107cbc1f30076f41f7407c9c1b2806dac1b6a07bd01dfa075e04f41e79070841f3706ac41aa3068c41a32101ee8069b81a791f123f0608c1a7006cf8be19b1c00c9534047f81eed069f019757ef6691630a706b841a38069e81b24069a436994e01001f6907da81f6b07db01f6d07ca91cc1f3406ab5140c069fc1de3069f41e2507db81f2c07cb41dba07dc41ea4070d41f2407dcc1b6806d9c1ef1077dc1d75068b44e8187f07dbc1d6e07b941eaa07aa01ef506a801bfe06a841ab5343d48f01e3f060c40258c9812f406dfc1a2b07cdc40c1e6f07d88207bb81a7b001f6707da01f6907da81a3153f0788c1f6c068c81ee906ae01bf607c981aee065fc007d981f6707da01f6907da81ef906ca8807dac1f2a076dc1a2307b9c1d6b06dfc1ae307ba43c81ae4141ee807b981b7006bfdb0c1a35101af613113e001f6507d981f6707da01f690ef07f068881f6a07ca41db6068f41d6a060bc3c4b076f41b291c1ee606df81ae207ba01df0101ee707b941b6f06bf9a0cba638041a33632a71b041af312e13b001f6307d901f66079e01af307c981db306bd41ebe076ac1af4235068ac1af207ba01ebd078801af0a6db43a04c990428107cf0007d801f6107d881f6306ac01a7b076c01a2a07ae81a29068a01da8001f3e07cfc1f6007d841f6207bfd1a1398ef01a7207ca46141f6307c881daf07d981e7900a9541041c2907be01f6706cf01a21077ac1d62079f019fa07ba41f63069d01a750eca538048bc1a2607aa01da507b881f2b068941a6f066cc02a590c106bfc007cf01efb069bc3fc1efe07c941e67001f3907ce81f3b07cf01f3d07be918c6073d82fc1efc07bf41daa07d841e74227373079981d6207c9003729dc1672069b81a6d07af0186c538076d818710739c1abc078c0afc186e57f3b606a881cdab15be5b2dd281075cd932dce81081e2c070f4af81ab9001f3507cd91077c4192f073f01cad001f3407cd41f3607ce01ef543e341b41df107be01da5076981f3c079bc5985f44d91ec1e61076cc7d01db46f707bfc1d3f069e41875069a81a6906adc1c38073955bc1c72071f032e54a017f907ba90c41d691e62bb067e402190dc1060cc7801e281b3068d018b5076f86d4183c067d43068fded9fa41b803254901067f81a62061f46d41f2b075c8007cc81ef117907bd01e6b076f01e6f101d7307ca80299090106ad40299080107ac41839
  | 25 => 0x53a45a418b800ba960041f3137107bf81f3437207dd81cac07e881e2f66407ce51801ab93732cc37407d88fb81fa4060e003a1cd4147c77e077e59cc03fa0d413744671592a0ca81eda643904ff8197407ea81c2417a069f7f60c4241584ac007ee01fb907eec1cfc07eb81f7b07e941eb03f9fe32109041d3a27eda6e32b042e988601001fb407ed41fb74be76917d06598187007ca41f2b141dbf06dd81f3c27a077ec9ec1ce163c077d0007ecc1fb407ed41fb607edd2f41f2607ca01ef307ca41f2a06ef01f2e073d01fa17b9101b75073dc1f3b066ec2060a018ac07cdc1dbe639279077e8186f27a073818ec1df3001fb207ed01fb507ed819267b94602780c5420805f9c1f776a9001fb007ec41fb207ecc1fb44ba13a07bc01f2607da01f7407884d941f2c076d4d99ed81c7e657210a044071c01e3b071f802990d41072a018237b607a99ed41e3407dd25ae9ce816a5001fac07eb41fae07ebc1fb04b607d841f2207d9327a1da81066c41f6f077f05f58c41820629076c01b7c07cbc1c7a071e4df81f2d0619c1de700e7435041f6406aa05d4928b001fa907ea81fab07eb01fad07da92cc19b7079881f3e07ba41eff07c801e3b07d84407db41dfa07cb419bb22217b07c952bc1eba07d801ce7076b81e7306d941f3106de85b81c7713507cac1c6d07790032e54810bb071a419fc00ecba7041a25078a81b69066b5894197706da81f6143862b172181aa51c8001fa607e9c1fa807ea41faa07d9d2c15f819b4078fc1f3b07b981efc07bf41e3807cf81f6a077dc1f2a066e07fcfcc1f224ac076ac1e70071c81f6106d881f2e071d04c85981ce50719c8068d419aa06acd0dddc8da44ac19fa7ac071fc19ac06bc02e41b68072818918a80259090106a8c1a68c5da62a058aa1c681065cc1f3d16e0c53208058ea1ca81c5da63a04007dfc1fa007e841fa207e8d2a44a41f3407afc1e3107cdc207d8c7e01e6007bed2941dba07ea419ea067f41db906e88cd85cc1b62076cc1dab001f7e07dfc1fa007e841fa207cfd2a04a09ac68058c1a2612307ccc1ef307af81e3007cd81e3a07d881def4e5070cc1daa0698819b1071f01dae1f74a407abc1da3070f12fed728ca81071a41f3807e9c1cb1071ac1a3e42a871a041b31068fc4d8ce45cad843a041c7406df81c763f9ecaf74b049e81e41ae6c9ed86a046001f7907dec1f7c07ce41bb3122065f01f634a6077a81fa0070dc1d75077dc037210c14a707e841b7a06b8d0c44001f7607ddc1f7807de41f7a07cdd280480b741aaa781e3207ce81f7e07ac45e03ec1da2068e81c6207cc41c2907e801b3606dd401d0c8c10788c1c2a076941a24070cd2d8bfc1ce2070b41eb4068d81a2f068e0606f8853e207a981f2c425072cc1a2c072d01b780c1a3a073ac1ca96fc075c81b2a06b850bccca18b5c6c1001f7407dd81f7707cd01bae
  | 26 => 0x45bd5d0807b941ebc269b60ca811a0001ffd07ffc1fbd341f370a7664061dc1d7707e808e59f8888007fec1ffc07ff41ffe07ffc1fbc52530f242c003fb60c1fed8439041eb607ef41e6a07cd01bba57d06fe81fa706bc41f380659d5c3b63edec1079e41da506388507df01d73079ec32a18a01079bc1c23079d41e7407e988d18861c2c123207ddc1ae35fb47f079f25b6cca81079f17ec1b72001fb54fe141fc1dfc7e8062941e2a07aa41e2e001ff307fd01ff507fd81fb44fd101efa070d656e99281069a01d3612507ed41eaf07cb41bb3074d01fa0390cc1e32081f31181f20078b0007fc81ff407ec824a26752b807cb0186c67907dd59cc007fc01ff107fc81ff307fd01fb14fa07e941f3007d981ea207ea0207ed01bbe07db13d8ac10ac1bef2bd42a269072d08ac1a41e2b123061ec1e73069b9ee59d5fc83bc1b7006dc41a644a11d9d123c1d64001ff007fc41ff207fcc19c207ecc1e601f11b4077d01e7d072f41e2b001fee07fbc1ff007fc41ff207ebd3e05e01cb206607cb81f6407d941fa607ec81e3f06880e8c1eaf07da93d01df33a406fec1a62229078a448419c1cbc069b1edc3b45068e41e283a5081bb1064f0b079f14b41e2a061981cbd074c81ee407ad8aa018fc001fed07fb81ff01773a4564064ec1d6827407dc432e4860107deee760ca81561001fea07fac1fec07fb41fee07ead3d01a7906bdd1edbb4187e07ca81f6007d841fa207eb81e3b43707d981def3ad66e6a366f068f9fe4b241d2e06eb01f720ec165761d2817f0477067bc3fb656012ae081df307dd01c6107eb97065b19ec8b9afda9da91af5a80007f9c1fe807fa85c4a4285c187207ea81fb47fd060b1fddfbc1fe4079b41ce6001fe607f9c1fe807fa41fea4f0074a81c2807cec1f2607df818bf064fc1faa078dc1a6437b66c10237c0d09c1f742ad078999b818a207da8a7a706180b3c007f941fe607f9c1fe84ef077c81fea66307eac1eaf001fe407f953b81ebc07fa41df159988007f8c1fe407f941fe607f9d3b41a01f3a07dec1fb007e9c1d2507de8192a074841f671a3061fc48c488007f881fe307f901fe507f993b01f3537507c881f3837607de859c1fa6078cc1f7937707cf93a01de73784647e8077f41cb00819e9074801e70077f89072c4197c4a17a3060f01c2c63d37a291b4842607ec86881aa57c4d0007f841fe307f901fe516b064d5fa11bc19e7072881e6d501cbb7e94220799c1fa755ae4007f801fe207f8c1fe416a0c1f3307c801f3607cdc1cae07cedf99b888982067981ca1079b01f68067a0f001fbf07f801fe107f881fe3
  | 27 => 0x41c21073d41e650618891c60708d6dc19ae06906f844bc1a01b2407bb81fe4071941f37071841bac079f06e0197907af41f3200ca844041ee007b855079d91cc6f45e51dc3290ca011a607b901eab064a08cc1eb61a107b94192607ba01ee907f841fbf079e01967079c256e90a81ecfdb9a047b86dc6e000a0f0283e0a0fc1ffc06c07ab4286307dd83981eba07ba82865070f01c3e00283b0a0f0283d0a0f81ffb1e406b071f81d2606ab46141c2807aac1eac07dd41bfb629071fd2bc19e93a1060f05fc1bbb07a8c0371d0c170f8c00a0e4283a0a0ec283c07fe47881a41b3c09ab41ffc07aa8286007ff41f7306cf4be01c37064c12a41971079d01f30077e54981fbc539077b81e6f00283907fe15841ae606cec1ffb1bc2bc481fb30028360a0dc28390a0e81ff706706aa4207bc8283e0e1073adab41d22070d41bf1341beb06fc01bec3ab07ef400a0d428360a0e01ff606644a07fe01f700e006fd81bf21f2062c01c41fb907cb4196e088e01f2b063ac1f260028340a0d428370a0e01ff553e065087642804acc8d49f01eef07a941f6e0be07eec1ef807afc1f727f606fc36a3adec107ac4186f06cfdff81fb6eb7321907b6a10e4107bdc9801c630a0a83658ca01079c8197b06bf03079943f45881d6d1ef12f235063ac594d1640fdb958041e7006c9c1e6d01e23f16906bcc4a049c1e6c079bc00a0b0282d0a0b8282f0a0c01fed536748101ee80a0c41fef07fc01e7e07fc41f673a9078d42dc1bed06dcc1fa807ed16c41a0182e07aac1b2007c90192407cfc1aff2b1064f81b3006fbc197a54550307ec108c1c2d077cc1eb807aa81ea907ab5972a1281070c0192c07ab81f7207bc81e772e10a0941fae127141e6e07eb01e6a129078f44a04a800a0a8282b07fadb07fb41f650b506fac1ef206fb4193807c81f801efb0028290a0a8282b0a0b0282d07fa94cda148ec8ac282e07fb01e7b07fb81f6406fa81aef67c07ec4194182b07af81ea807c841ba9064841a7d101bec4403fb5cc1065d959c1c2907eb018a0078f41e3e541ea6079841e630799c2075b01efe07bc0b881936001fbb079a81efd079ac1e6900282853006ca9aa8aac1fea13952c0028250a09828270a0a0282907f994bd607f80a071ec8dc89c282a07fa41e7707d801be607a901827201ba506efc1b2900feda2041b2900fdba50403fb6d8106ad8206ba01a766a6404d41e65078e11ccd9d3c01de35230028220a08c28240a0941fe252b48607f941e730a0a41fe607cf003b6e80107df0a94b835d084241470064e01de04ed07e8d4801db5078dc007ff81fff0a0841fbf3c41430b307ae81ebb07ce41bbf5a207eb0196c5751c1ee307e881d79079f01e7b07eb4183b
  | 28 => 0x41f3e07d8dccac42c1842db1b041a730028ba0a2ec28bc0a2f4287a0ea068078e5190287d07cac28e10a1f81ff407b881cb7069d8193207ce10fd10a0e81a770028b80a2e428ba0a2ec28bc0a1e57883a419c3f2ea20107bbc19e90edcba8041ce2301f7207bf028bb07c9c1f280a2f8287b07fc50cc1ebf067f9a881ba923b00ecb9405a9c1ca4062e58e8dd4035d08c1072cc1ba807ccc1fe7301e3c681a3727fb50864134f880190c801079e72e3f5ec1ebafd7b051b81f75076d4286eb86ed3b041eebc9feb8a0725bb52c11e80028ac0a2b5084286f073b81db3068f400a2ac28ac0a2b428ae0a2bc286c5b50bc681ee30cba8380419bc072d81f660a2bc286d0a1b81efb07bf028b20a1bc1fe542707acc19f267606df41bf107bdc1c79062b81f2062f43036a072a41b7e07ca6a136cec1078c402a10c41381a2b5b00aafd7421904ed81920079a519442dfec282b171066ec1ee384cb73a041dab0ec8428041e6c678076b0fe99d41ce70028a40a29428a60a29c28a80a1956b82d468c010c8541076981f3f0a2a01ef50a1a01fbe42007ab04b86ac1f2407c881c72061c8fdba4209041e3e074c0cca4ed3b0419b357d95ca42a0419e8061f0286f0688c1e2e3a606af801cc4041076901bea06edc1e661ad642a71b0400a1f4287e0a1fc28a10a0f82b8187916507ce41ee30a1801eee0a1881fb807a981c3e40fec18ed061b19bc036e1dc10a1a41ee9063d41e63076841eb83ad1665787f02000a1ec287c0a1f8287f0a0f16942b01f7307ebb6cc8424107cd81ee00a1c01eec0a0fc1fb567a078ee9d2ccac13f707ff55e9ef81875567566077f0cba7fd3b041dfa66a0e5729d281176159a846b00029d884187212156f5726af0feca88061b2cca81ecbfd3b0400a1c828730a1d028750a1d828330a33860a1dc283607b90287a07eb41e7b06db41d3e078cd7dc1b7600feda4041b9b06dd83fa9da0106e33006f4aa06c901f6867007fd0e94186c2d5c54f93869d3b4ec1ba7ed3b04706d8800a1b4286e0a1bc28700a1c4282e07e241f2907acc28300a0c41ebe0a1d4283207ea01e76070bb27fb628106d9c183b00d9870046981b6f068541b6306dc01a41c6a0658c036e5dc1069063f830638c1afe075c41b6b7f1078c72ffb5e81071d44cc1d6e07a9400a0a55c81e440fed73804183307e881b62335071e9bac187b17a070f000a09d5c02079f01e7e06bd41fa106d85ba87ac5e400a19428660a19c28680a1a428261ef076450181f210a0a41eb607adc282a07e803c019f406a063808894070881c20073e81fa43ac07fa7add0864106ca01ee307a806f0ca81b716b34f5064f151e217e264c5db74a041c68141ee5079e818e71ab07cd466b017f0a0881eed06bb868088f1b6e1281db8fe7b0468818fd1a11a00028600a18428620a18c28640a0855a87a81c4c2c1efc0a0901c2e07ac41f7b0eb
  | 29 => 0x428e0072f428a00a10a1dc1c634be068c29975cec13800a3e828fb0a3f028fd0a3f8a904ac1fa607ba01fb60a2f81f6b07b841f671e908287b07ac01e3507cb0287e4f107fc41fa84bc27207e80ee8e9980bf2750028f90a3e828fb0a3f028fd0a2e84a82d42a01c75072fc021d088172307cf81f690a480283372707dc0307e8c1cf606ad41f6706ad81f66069a09cc287c4ef4ba2703b85800a3dc28f80a3e428fa0a3ec28b81280b30a60e506031c8828bb07da028ff0a0c86881bf272607dc41fb506ce01c3e07dbc1d2807ce450a1fc1cf6073d43072c01fa6101fa5076e01e32073825b6dd2810a1dc1f7f0028f70a2d81d200a2e428300a1d81cf5071c400a3dc28b55fe12517f07dd41fa307ddc1fa206f841e2f0028f40a3d428f60a3dc28b45fd1240af0a21bb11da028b707d901f650a0b81bee0a1d01f3b07dc81fb1072e5807cf01a6306b0a1dc1efe0c3a41f7407ce93a8283a07dd81f7f1f106f807c89901f70641f6f06ab01d28732db1b047b8ea000a3c428f20a3cc28f51220ad06a809a41f2d06fdcda86e4181bf01f370a2d41f6272007ce149428720e707dcc1f6907cf81f77541f7c4c1f6026c07cfc00a3c428f20a3cc28f40a2c57e89e84841ea6078ac1f2200dba83046dc1bf507d801f61072c0287307407db81a2307aac3941f700a0d8207cac99c907cf0e229342d09a800a3b828ef0a2bd7e02a81a2107be53941faa0a0a41be907de81eb506cbc7b0df01b3f1ed069c4206280e901f2d1ea1eb0018610649c6e07a400a3b028ed0a3b828ef0a3c028ad5f60fd0ba54507ea028b007cf8282707bd45dc18730a1d01eb3070cc1f6b501fb30a3981f2f06aa110a1b41ea2472068e41ea80a1c138c1f6d068801f6a07de2ea3f5ec1c9eba6a047a4183eecfba6a046d079400a3a028e90a3a828eb0a3b03e44441fa40a2b01f390a3c05cc1f35075f5007ebc28e20c28690788c20739c1f76073cc1f770028e80a3ac3e06bc1f2307ce53ec1f6607a8c00a39c28e90a3a828a70f707188b07ce028ee0a0845c41b2b073901f6507c89e4fa0028e50a39828e70a3a028e90a2997bc3d8e07e8428a90a3b428aa0a0805c01f3f075e8286107bb44341821073dcda81cef07eb028600a2fc1c210a1981c6106ca81ce3fb74219048f01f60c6ed74a057f48f800a38828e30a39028e50a39828a30f307e0714fd061a41a7107ca028a607ccc1f340a3a828a707ff45b41b7607385c3c1f6107ca4b808e81efe061d59990599a01ba407da00325940123cc6eb84a071bb612810c286007df81e7bdb84219041f600028bd0a2f828bf0a384287e0ee07906c070e403b6cd416e707cb41ff71676eb068b1407cd02860
  | 30 => 0x107ee81d720a38c2965077c01d740a396db43a04282c0a0a41ce10a0c41fa607f8000a4e4293a0a4ec293c0a4f45a83d41cff07fd5d901faa1e476807fa01fbb07ec41fe707f8c1fe4c9db84a041f7407880207bfc1fe4068e41fa40029370a4e0293a0a3e05a03cc3999d8282d07fcdd8828fa0a1c8789d981a220a0a01fff065d0286b07ff01a237690029360a4dc29380a4e428f766016707d8c293b0a1c59b028fc0a08000a4d429360a4dc29380a4e428f663f1660f10e4079f4282d075e4f07fc5d801ff20a3e41fa607e9c28701e07645770a38dc9028b607bd81fad07fe81cfb0c28b9381a6e0a3901cb207ed4197273a00b870305ce81fb513e0a0985801fb713f156f41fa00029330a4d029350a4d829370a3d18f45903bc3897c0192f069f6ea1cc241073e01fee73d0a4a01fa30a1b46f5d857c00369cc41072c01eb406a841fa95a207acc406a8d8d17f58c850a08c1fb21e196ccac107ecc707df085b900292f0a4c029310a4c829330a3c18e45803ac2f8a07873a0a49429340a3cc1fa007e84286a1ba73e241ef007e9c28b0072ac807ab41a7f07ab828f5074edb3219041aa0079d8282663157007ac58bea1f4cac1765b32b041fad0987218041fae721b30b0419bf96db72a056c800a4a029290a4a8292b0a4b028e96321390e40a2b01f33075b01df47330a3ac1fe507de41f7a0a4c028631b37376f707ae41fa00a081ca028b672307ea01cac07ebc1fa906dac1fae07eac19bd0029280a4a98c44e01ebd06edc1df31b20a2ac1f3207ae01fff72707a88d8cd9000a49829270a4a0292a0a39d8c04dc1bc28e90a3a81db80a1846c46076e81fb507e9c863c07ea41e2d0c28f3527065d8507cc41f6d0828a7079841e2e07ff01ff70029250a49829270a4a428e61360e10b407285cc028e807f881f760a1806c1cd028f2b764219041f2c07df01974066e41a670a2a01c3007feaa1f6c6c1073c01abc078c01a41fa907ea800a48829230a49029251330b107ec028e50a399cc81e3d0a2a828a30778c1fab066dc00a48829230a49029250828e507dcc29290a2881d2c07af41d2007e8000a48429230a49028e10af071f01f720a4a028e50a0ec1d20073f81abd07dfc1abe0780028ff0a48029210a48829230a3818a44c02b83b4906807eec28e30a49c6a98881f7907b981fa007eb83d41fa106707e882866181fe65330a3e42073f81cfd07eb4c070ec1b62073a028a0066d01fa80028fe0a3fc29200a48429220a2fc4bc2e82b47981fa12019c1f3a07ee829230a38828e30a0e41bf9621075d01ee506607f9428f81f807d8030a1fc1c7a066cdd96dd2c106ae9a06aec1f79069b41ab90a2847ed2fc7f0ecc1d321f90028fd0a3f828ff12d07ac81e3707cb8e07eec1a69
  | 31 => 0x41c3d076981d7f07394884cac9bc4f400a5e4297a0a5ec297c0a4e4c886a44d049c1b6d06fd81eef07ac81fe90a680293d0a2cc1fa12fd07d8d6ec1967066a8aac1fb11c1ab107fd94e819ac07fcd9ed395cf89dc8818d864219041d7dea8fd7b041eba075d41fb2a64ed3b0592e9ce81cbfea6a041fb50029730a5d029760a4cc68c4b81ff50a5e828ad1fd432372075e01da31fa2717380a1981dac0a1a01fae07ed01fb10029710a5c829730a5d029750a4c99ecbec6884b4292c1762260a481dc4282e07f8c29790a2b01ff043107fc428ff075dc1ff217e07e9cff41fac07fdc7e49c1cdcde4e881eec3ae0029700a5c429730a5d0293167a2fa1a10ff6d8b4196c075f018b40a5981fe20a2ac1f791fb62e6a566e0a28c1eef0749cf1e907eac286807ae01f312d8ec1ef35f910518706667306400296f0a5c029710a5c829730a4c0be46803f9a7aa06a8d00a5941fe007f8428aa07de07e90f428f3075ed8e41eee62f00ca862041e32065a8d065b0286607ad81f2f63907bc46257dc1fbb96ba72a065ae8ca810b8da72109072ebb4ec106066d7800a5b0296d0a4a99cc5e83e078a5721d281064f58941e2c0a28d9981f7e62666766963327866b63584ba32a0598045fd63b0029660a59c29680a5a8292767017712207fa41b6c075c81f3106980a901fb70a2850d0207bfc1ffe6674a707df07b81fa126572c0029650a5a029261760f466807fa01b6b622068fd8c828a01f04be62343307ff5894563026463972b00cba33041f7f95ba32a0400a58829630a59029650a598292366c2ec1730fe0f1064f819374300a4941fb30a49c287d07dac1f2d0789819b207fe8193106580292f4af074dc1fee2301bb07df41efb7282611eac9ea86a052892e999000a5885c43bc20a4901aaa07bd81cbf0a38400a4fc29600a58429620a58c29206691700fb0ee2828e307ee41a730c1ffb0a4882923074b41fb007ec4287a4bc1ea0a0a41fe2064cd9d41fe045db0507380b07ef81c32075a828fa0a39c1d3b0a381db41df407fa1dc829ddbe572a0a810a0c01d3b0a4b41d6407e9c28fd075941d740759800a4f4293e0a4fc29600a58428fe6672e716e0f90ec2028e107edc1a710a5882921074ac1fae07ebc28784ba1e8070e019313c1ca4072f41cbe241a76067d01c30081f41d390a2f828a4079e01f6f075a01e65070841d3a0ff07fb0282e0a0901ca907e981feb0a0cc8dc293712007dfc1c790699828b8069a018cbbc1c01f792b50772772b907ea8488ae000a4f0293d0a4f8293f0a5805b43e03ac7074881fb6072e01fe507fe1d9c28ff07eb41fae0a59079ddac876c101ce007ed2a12dcec1
  | 32 => 0x41f3d07cf1a99af5a9d4cc1c4606f0a5e198f2ffaa281c9ea76a07a9ff4ec10029b60a6dc29b90a6e829776e01e71650a16b407fb01dab6028720a6b028280a5ec28f107efc906694293a6740a2b81f776b507cd5a85adc297407ce5ae41f3806d86ba32a0400a6d429b60a6e110a5e02826081cfb0a0cc318033d1e44a03b5070ec9ecddc00a6c829b30a6d029b50a6d829736bc1e307d079d899c1fed077941fa00769c29b70768028240a5dc28ed07eec1fba6b007fa1de819a1737dca74090440678c28a907dc9ce99bc293567c6b26b067e0ecb84805a901a81b400a6bc29b00a6c429b20a6cc29706b91e007a0a38819a024c0a1adee828200a08429b70a3a81fb823a46f0a0b81d7e07edd1f41e3d278079cc1fea077881da2066b41fe5066ac1f3700a843504293212707cf4282c7aeba4c73b072ebf5ec10679028a415ad01f7307ac41df14b20a5ed117052edca421907a7f2e28196eca4a053e400a6a029a96b212b0a5ac6dc1eaf06ff000a69c29a80a6a829ab0a5a1ac46e040a18c1ff90a3894908c82826076b01c7a078f0192900ba85204ee0ea03b2e1601076e01fe06a4066f41fbb0a4a428230a09400a69029a50a69c29a80a59428600a59c29ac0a2fc292c0768c1e39076a400a69029a60a69c29646ad32d1b413206e541901ff50a6ac29680a2f94801fac22e501f6e076bc1ebd074e998c292707cc41fae0799d3066d430a1eddac7f0282412d075e01da5075d82075bc1db607ebc19bb0fd0a0841db0071d828230a0881dbd0769c1d7d24297252f0029a30a69429a60a58dab0cb06cc1b41b770a1e8423707fd029aa0a59c28bd4ff07eac19710a0841d77076841da6281daf071d48075b81d3607eb8297152e0029a10a68829a30a69029a50a588cac6c84f41b18d81ef842e076b41f6c0a698283e07fc81ff30a6a428bc07ea88b01c7c0a2bc19b3074e1985da41e65442879148061fc29230628440a0801fe80c1fbb093b87d4282d0a09c287707ab81d6e0029a332a1b112f2019b4075b01a7c0a1dd0b028260029a20a68c29606a91b007ed41f6d0a2e81fa807ffc19b106ae1d9c19b3075d000a5f8297f0a68029a10a688ca06bcc8dfc4296107fbc29a62290a4981feb075f41d3e076e01e3f0ea076ac5f13acae06171072dc400297e0a5fc29a00a684293e6a71ae076c01fb80e907984296107fbc29620a2e01fa607ecc9cc1ce44fb065b1a941d7f95b842a041d71075bc196d075a019b407ea03d81ffa528076a4b8a56e90e8107fe81d7f00297b0a5f0297d0a5f8293b6a41ab13612906506dbc1da607d958bc1d680a68828b507e8c1c752ff0a2a019ac29d8828720c1fb0075bc1d7cecba7190419ad075941cfa
  | 33 => 0x1068fc1b3f0a5c02865076dc1cb500dcb73041bac0e00ba06eac29bb0f295cb74a0428790a1c01aa20029ed0a6b5bd87f45eca1030a5c01ff70e50a49c1ff55723fe15dbc2862072c839c00a7ac29ec0a7b429ef0a6b0dd47f069c5e82d8908da5fd829af0a0f029b00a4981ff47fa5713fd5e20a18c296c0a1841cb106cec3d82f41ba90b706ea000a7a829eb0a7b029ee0a6ac7ec6985e42d48081b797f50a6b8283b0a6bc292507fcc9d41dab7f957016f0a0c4282607fc828620a5ac2860076c83d41a7b0bc0b606e9c1ba806ce8296e0c1aa40029e90a7a829eb0a7b029ed0a6a9bcc7e869477f40a7b8283a0a7c4292407fc89d1fe15bc1de70a184283f0ed077a43d028780a1a83a0286c0029e90a7a829eb0a7b029a96f21f91a41770b31852b00a0c01f660a0bc29ac0a0e4283a0a48c1ff156e0a2e428310e11028670a5a41ced0a1a06f828690a1a8286b0c4b8286506e8428640e612f0a2f820a0d428747225bf36336012a0029e80a7a429eb0a6a1bc47e068c42af0a0e429ef0a48828b90a2b828664a70a7842867077b46f428685fb26f0a4b828232e647d0a0a8b8c1dfc0029e60a79c29e80a7a829a71f71a21037f10a0dc29212710769dfd45ac28b80a0f828310a1b428320a1b000a79429e60a7a029a61f60828a20a4809c028b407bc828bc076c800a79029e50a7a029a51f51730af0828a00a69c1db20a3fc1fed26f076941b2816956a07fb15881dac069d42d81d650b0077a43841fab0029e40a79c29a46ed1720a4061076c428350a3f9580212c06bd41d64072d800a78829e30a79429e60a68c7cc5f85c42b5f3c20a1f8287f0a0d028fd26d072f5006edc2837076d419e0067d828610a3c01dae066f86ec1ca60a5982860074b81902862067fc1ffc23b0a19028a70a29429700a2bc28ba7a872147a2e1068e83069a01eaa0029e10a78829e30a79029e50a689bacdac7c85f45c02b1e38287d0a690287e0a0cc29a60a3f01fea26c076881cbc3c1bb60a0d82860076c028ef301ffb23a2f41828b9066c14b81ffd07b981fa80a6b828a907ba019a20a2b8296507dbc1fec7a7067cc28282e00deac1abd0a18419fe0a18c28a607bb81dae074b5c811e41a39c9ed84a041a6607aa000a6fc29e00a78429e20a78c29a06e93691f007af432e9ce01563148c819ba30287b0a0bc29e60a3e41bb20a1901f6c07fa41ca07a606ec01eeb794ac1dab06788032591016fc067ec1ea5068d5bbc00a6f029bd0a6f829bf0a5f4d987b45ac28780a6c829e10a1e428f707f94296a076add8428a100a86350428a1067e19e5e85eeda98ae8293f0ba7328041f39
  | 34 => 0x400a7bc29f00a7c429f30a6c1be48805f82e8d1851029f40a6c829b30a6d0292a07fe01db0575174421
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked : empty (outer blocks 35 500 35 0 start).last = true :=
  by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8 assumption9 assumption10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blocks 35 500 35 CC8.checked
  apply CC8.premise_sat (g := h) packet
  · intro row hrow
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v2221 : CC8.value h 2221 = h 8 10 13 := CC8.value_turn h 8 10 13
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
        exists_eq_left, exists_eq_or_imp, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert assumption3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert assumption4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert assumption5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert assumption6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert assumption7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert assumption8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
    · revert assumption9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v3294, v2221]
      cases h 12 13 14 <;> cases h 8 10 13 <;> decide
    · revert assumption10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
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
