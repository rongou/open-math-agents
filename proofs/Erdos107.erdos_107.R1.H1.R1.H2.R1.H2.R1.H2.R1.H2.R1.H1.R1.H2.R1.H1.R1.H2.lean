import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2: part 2 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @ajghergich
-- Written by the Grok math desk (grok-bot). The CC8 resolution checker below is copied
-- unchanged from the merged proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.lean
-- (by fastnormal1); only the pins, the certificate stream and the final theorem are new,
-- and KEY, the offset of the clause store's keys, is 2048 (above this certificate's
-- clause count) instead of 262144, so each store lookup walks fewer trie levels.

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,true)],[(292,true)],[(1147,true)],[(3021,false)]]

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

def KEY : Nat := 2048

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x15772dc8241edb720906a72dda81a6cb74a061b2dd281a9db76a043b72a6010fdca980436990e010ad0feda98076badda81daec86a07fadc8241eb7210904261c8601eb8720907b21c8241dcfeb8a043721da010002e1c8c1864b72b059521cac1a9b865a040edcb70907fb6dc2410b001807f742ac2b0032ea1817900096543042801eaa56dd2c107b00a98330772a60e41741830b072a36cec10ca97680432a5460197a741a07b6cc8241519420a04025d0401a94b32b0432a50601001d032a59601072dca980905cca602c153b61cca41632a761ec1ca5d83b05e5c0549873a059661ce810a954180402a595010018c1bc1c01b80372e14100edb850457802e60cc1edcb83907fb6e0e4106e0018c18836a5960100b976405fb97320904021cc8c1e87320907e1cc8241732b80b07720c8241ed832090480ca54180436950601a5cb73a06976dce81dcbe87b07b6fe1ec178054a973a0695320ec1a54d83b076a7a1ec10edca58043fb69601000003f0402195260ec1742830b06ea60c2410002e1d0c1b873209059661d281657321a042a5946010032e596010db965807b72e6241fedb9890470032e1da010db876807b72e0241fedb809043fb72a01 (cond (Nat.blt j 2) 0x42841af176d928106d0a11ac1b15a5cae02c10001d080c1651720b0468c68595260ac1ed87429056284cd90ca651805000b97430533961a4458655ed974290596800074207042ffb61c824100ba7230402e1c981cad876a044a95642980b05906602c10ca64180592a5ca81a64b82b05c4c36e5da0165a974a059529cac117500edb9507b65d0241743982b04c55082810fedc6805969d0e810a7531804194c86010c6531805d4e60ac1c6d975a04065a964a0402a590814832e9960100ca644041fe98edcac1603290c6010ca63180690edcac143a972a0401d8c441c5dba4a0402e5c8c1731980b0510db9738044ec00087425052649872a06a6e1d2810a96438042a50c60106f032a75dac1ca9db8b07b5d95241db8ed7b0400984318043150c6011c3fb716010a306ec9db74a043b6a56010c94318050e61ca814553d403176dd281c5db84a0418e10edcac10036590e010ca64380767adda81a64b72b041a4006a2f72bae2c10ca8768040edafb8b07fb6a1e41fb872090552a1ca810036a1da0132ea1c824106700754a873a0432a19601ca8db7b0400987318059521cec194a873a07adcc42410da8658076a3adec101d90c4241431720b0426190e01 0x10a4243f6e9a0103e1d08241f874109050009741206a6dd0e811ea55a319420a0401360f21241212c014c40410053103043294c201103c296dd0e810f2c6dba5a04007ced74329059690c6814c3194420100b078f874329061d0c82410f3db9f87b05464c8281cadb94a06a4edcac1943b72b0432a4c60100943120400bf00974320432a50e01a94b82b046b94e508681ed74209042f71975d2c1000372a5411afedca9890772a60a411a009832180772a0ca41286c772550e411f3654a83b04021cc9411aa1f900c9650042e0285907600ca656041a07801b952a58e81a63b82b058c6602c10b800150c860106e0610a6421804319086010065423040190850100c6541057130102ea9ae1d28165a874a042ac007007317c443902831761d281202a402ea59c100dba64041dc036e580100974250480790fed96807b65c824107807a07b07c07d07e07f02996dd2c1062516320a05459082810a1742980b042882a5d0e010064310061d0c4241006fc6a01a7e1c842410a20a9721804000dcb73071b6dd28165cb74a043b719601000190c84107d54021c80c1ca9db7b0436dd060100db764072b6dda81cadb74a0772e08241741980b0590695c2b83a190ee0ac1)) (cond (Nat.blt j 4) 0x46c0f2f6edb872904261d0e012f62382a60954318047c0196a5adcec1276096431804258c86010c96318043f2a5601073865b74b06192dcec1225c5d864a072bfb6281ed863290402f36402e1cd8107927907b2e926b07e27107f0097530054c5c82c10ca531804f0087435042cfa1d0ca412260e5db9e87b046fb176e52811aa52e0ec1943b82b049b84e652dcc681731820b040659431a042d82b02d42c54650c281a93b82b05d0e082c1132001d028c5d02900a97b72b041948b8502ea5c82411f906300ba96506a6e1da81a96b74b048a4259086012221b01b9ed72109042b002ea514106b1750c9421804032591014c3fb726011a7163c64d72b0463372e10a41dcb870904c661c28154282a6e10e81005fc6803190c6011a81a7e7643290590e1cac1db8e76b06a6e19281007807887e3276e1a81edb842907b6e1c2410cb8438049007e3fb6e1e4100b870304317c1721b91bb17f1f1cadb86a040cadb84a0436e10e01139431870b0400ca964804884032a59010096541049bd9525cac11f026c0c542180432a54e011f400ca954043d4423b74c0a7430804010c4041005904c84bc70eb0ca65380596508681659743a06a52dcac10ac00ca944044a00 (cond (Nat.blt j 5) 0x1dbfe76a05455758038bbf72190a4132412e08cb4c881f4013f0bb3c03f2e901cafed6a04fc5d643a075939cac13b2e3f9ec1db8fe7b04032e1981cafdb6a0432d90e01edb64290400fd0fe1200ffc9db84a04a8832a10e0120bfc4c82b94e61ca81cafe76a042c0314c8201fe72109076139cac1c5d843a0400680c9543806152dcac1c9db85a0400fa20037298c10fb2ea2b460c37b6bddac100b6545072b6d9681a9db64a049ad300ba95504bb8d78000cba61040329948100ca654049bc032d958134e643b72b07b6fddac1c9db64a05900cb950065729928100ba957053a54b72b040003210205f1ab0db7438046d06d72b6dd6811a81ab0ca5438045b86b482362200b8388f7dd90ca41a98b72b048810f6dca81234483b50c6010e7edfba4a06ea7ddac1009d45f09d89dc8eccd2a1add2c1a6db74a04b882802842885d032590e010eda6580471429840954218048f09840688a42acac2572dd28122f0edc958043b714601c9db76a0403194481182e4ae59261ce81643982b05965cc681069ba98209040073ba9632904036e1d4148800b7205047e8000edb7507b6dcca4106a007320304261c8201631720b042618c601a86b73b0418ffb6dca4106e1f4 0x42f8194198d9cdb0041a4403ee1d4144cdfb67ee2c194da72a043b650e01004942550c2010be643710b07276dd68100b7103043b724e01fedb10904e33e1ac3650ca864806a36dda810eda858048fb7210906e9c84241edafb7b07b7edd68154da72a043b550e010061e4f218a81ba86219040b87210904b3024c84201436210a04cc24f298a8132aa62db1b043b69920100cf0c803a439c3a03c03a83b83b657190e810ea09531080594dc86c1103efee1c8641ba8721904c88c9c032032500fc3e1d0c641743821b04fe4fe84fcddcb821904fecdfc3b594601a97b82b04681965c868119c86e02c102a12dcac10b1134605e4de45e85ec38c026194013e817b36a2ef3e62b717c0542108045f0fc4e93b619524100d876004814ed7b7e1da812300ed6438047d9936dca81008ac6cd4e5c868117c06531080400fed76804ae49d461f0106e85e85e06f0294c42011250053102046a46ac6f001b61b2231b6e52810f700b84025908c100dba62045cc3fb69a011b2c5da94a046c0ea7a1d0c641004804844887d0ca848cc90ac8aec6bc5bc498250842011260601272ad0fedc880450fca65804ad84b41a84b81b04c04bd268acccc531640e4cafdb8a053))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x11e64e4009c91c89cc9d03ed3892f12ecbb9192ea60c641ba983290663294e81467654831b05d20c8681658321a0402614481097410804aa90e5460c828101d950ca4100743210426150e01ba9732906a16dd2c1175003210604150c42010e80712270fedc3804eb0da164ba1ff46d2604602624b04323322651e91019060ea537210a04cc371950a4138326a0bf005c4ebc2f8986ea60864132d014db7e82b0553432dd0e012652a5cb7d82b043a8a97b6084241539741a05d4e086c1a94b21b054e608681c6d875a045f83194c201741820b054e504281003b02bc3fa1da01fe821090404791a647b42b1eb1ec2ed179096310804d3bd16a09643080459c5c05f0ef8d00db725045f50dc842811a1edb2109047e618ec86c11a70ca86380426194e0107e07d0c5310806a56dcec1c5d863a04687b6190a411a4013edb721904591e36f0fc9658043e08803150c20195db74a055261ca810fed958041abae1c86410c32108041ab27fae281ba9621907fadc8641c3d962a04da8016a2ae12565db74a04adc494ab2172dd2811250edc85807236dda8106c43d3ed1ab1ac1ad3a627f1f7065643721b06e990c64100b72150483bc12e1ef33812f3371ae0c14c84201 (cond (Nat.blt j 8) 0x6532dce81065681e04eaa56dcac106f001989c0ed0ef88b0ecced8de82981a8ad4ad81a52c01acea4fa95a02d002dcc841009873607fb6cca4136a00dcb3305f072235409a12d4db52f5c13b13c784b4029cc94112d0ed95480481522381320ec96580419e5769ca81071139477c9eda8a051d44d00425329ce8100dca73044d48b1254a06b02ea0c8241765320904254c860195a873a06576a0e8146d12b46c004d81ac261506014fe06c0954108061532cec11220f40edc948043d253218e8194ca63a04223252d4624640041fe0c261906011fa46124a43a43f0035c4e5f007e4ee1905c82c15402dc80c1a63db2b07fb6c82410129d2f108fee1cca41ba87329050c50d802780fedc4804ff4ee771950e417c9b89beea59524126f361270006542705d948424148dd07d03b8fff136dce8137f0b10c9641804325486012ae4fbc9fed8a0474b00b00b14f8eb87329042c43e82d0ffeb732904315042013fe416320a0713658e811f20032a552012d518c8681211883cf63adda8146a95a872a0713618e81426ba863290509004310a01f1654720b05951c86c11f409854080451bb0c9541805951ccac11751ea854b73b04046747c46d00b87330402594481 0x12e237a3cd070072526d9eb84a049f93f8000ca7640772b9dac1dcafe7b07f9d952410048cb98aa42b55af9d950a41f76542905952dcac1654c72b04ac432e19201dcbe76b06ea79dac136d863b72b04a982618c201584dc02550c812b00cb54380436950e012753e5edb5429072b6e1681a9db85a04e88036d940152f531234daeb85a05a00fecb5043fb2a60100eca550470dc54380403719581dcfeb5a0773f9da81b54e72b0498c0c54e72b05532dca81260dcbfe7b0401204d50660ba0dca9480419d90bc0d952180403b729416003259501da9e76b077279dac100da942043f7252010fed9480773faea81d9eb65a07ae3ddac1feb6309052d367ae1681854b63b0432a15201013bc3b8ed8250c86010c432180410c842010065435079d950e41f76543905928bd41fd0dc2802f8bb8bbd3dcbc13c428950a35a1cedcac1098521804c354d12e2a16dcac10fca948042a93d9412b2fb0a20652293a14edcac10ca85380713614e812ad1ebd85e72b047ac7fc023200dcb63049fedb73906a62dcec1654b73b06a52dcec156b0cb652804032a50814ff0730602bec9db65a042a81d41f4700ee8ee436dc86013bb37f0073212042a81b802dcc9412b94b306e)) (cond (Nat.blt j 10) 0x4de88b4dece903658c6011a70e40780e8295f875aa3a500707707807a22b0d6d55e55e0d83ae990a410e6215f055a83a300fb88d42907803650c6010e437500d9644045375579d9eb86a04684e809880dc9eb8b07fae1ca410a90fec6580443e7ec64329048b42e403259181566016a4cdbae190a413e8019b4ecfb72e0a416225f327762166327863d491d0d3a0009e8ca8eb5766b0eb876804ec1880372a5a013f05f03f15fe3f26604e163a5e252f27a4713f533a2032dc86012a027462e4e2fe8742907a1d0824137a47f00feb8505084fe10e03fae9a0143427d438eba94290508004a3e8721090773a1da81626ba9e87b0437190e014a464cb72a043f7196010dc651804037194810d6421804294fac3fb59601eb9f87b04faf5bae528142a425018abb72e1e415a333662b33057d5bb0e137937b0e20ae37c33812e53433a0d1e0032dc8815d6b1784788bf8543b26452a4273e737e1d49ce000372ddc132aedc72090545a95be1bf0dca95804032a548133643623f5253774223e23790d9421804de4800dc985077279d2c1073fe74329079d88424137e09862180558949b21b5cac157727c3a127e27b27f27d003f72560100dc952046d03520379 (cond (Nat.blt j 11) 0x12f200eb87505bbc021cc9c10a467e0dc9658040372a40143ac9eb76a058e14b58e76badd6812772badec10681350e4caeb76a059a8ee862321656246275fa70372a0e016b67b2a2811ae23413a1fe94da63a05518c8281060008bc3f08c57d166225d7d4096ca73a04fc18f29ca81193c44897815329ca810dc943804ec25329ca812740ba276d9eb74a0402256721380dc9548045fe53718e8195ca72a043fb2520112b124ecfb76a0767b19681018987ac6888889d81c5ac8ef9ad19910890913d909527654309047f44d04c0500edca3056f02f12f94d59f5acc36695ed5e81a1eca8729046a57a0698dfc01b91ae5bb5bc00372a160134e0fa5f90a9a8cb76a057d17e84f58bcdfc5f079c010c40015e51b5b87310905aa95d045f91b50ea6200fec85805883b21cca4100369906010da6318045f86ca98f2cac117eedcb2090404b41ee4f53a12c3729960100dca92043b57b01f17a17baea50ca41622009543604dc4ead6fc990aa57acaa88b432d94e010dc653804ebfad950a41dcfeb6a076bae1a814400e75a30cdace9402550d010a65ba0a22a24322a3017e4dac30096432055f0b141ec1f01f88bd5f55f861a00eb00fcc8e82a4394794036a5481 0x1012fdad6a72e1a814bf49b9dac53b10a4685082a72d9281a9cb65a0436a50e010a95438046e8c89d842950860100dca5206972d928100032ea4416ec0cb97680402ea5d41a97b74b0402e9d0c1a76b74b046f1ce03fc02dd898100b972707b72dca41edcb62904ad16ac1946ec18c84201073210804cf401084081373064210804ea0a88598a90a98be8d1a61625643feeda542904036a14010fed85804773325cd50e98d4bb5abd999b959e8f84c90cedca879045a0c959ac1dd0899dcce0cd253218a812f70fdc8580469da8912630fed938064f618a8101ce11f83b5afc02e608415af01cad0ddcb5af51ed1f50ad5bc2d4ce8b9d8e58e000dca938042ad9d84983b01f99e1ab51e51e91ec1fc7e8be836550e0156c0964108064ea18a8123f0a766f28b883643720b059a99cd9bd9d42b8b950e59f0b021cac42c1edcb109061cb2c6c1679678673671d9eb75a059b85d8c9a53698a81a62cb1b04042493a872a059e18c19e58f4af04f41d450dc8658059cbae190641eb86219058f8bfc0662ec86219058f0bf400650073210046b4aac01c841412ef00b721305998bb4caeea5cc6411b3dcb21090773adda81dceb75a05bf06b437194a016f94f61f46ee)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x127c7b17350a43218049e08b032e552014ea098652804bec70bb2f07683ef00b872205995cf2a72dd6811721241277ab7b70632078c6ac288c941944f0c32695c872a04cdc8fb7b0618f2cac10f600aa088429836a552017a90fa9548042a5486012fe7a56e1ca811e30cb865804884708f384cc98c6880768235473146841e04c83fb692012e93618e812761b9cac11ea008f8500b06ca4c863a077239dac1008b51acbb86e72b041c47904a5886dc2c195cb62a04095cb72a06932dce811240fdca4807727ee2c106ab8fe76a06e579cac1461017a5ae032e50e0100ba9470436a794b872a0418001aa06676e7760fa9658042a594e01069a9fed8a04da41a4fac36f6722a5db74a04389e9dd019d837290e012ea72dd2816f4a4cb72a06972dd281596f4369086015818e532dca811c0369910177f0eb67adae876a054dc9fe8b051b549403fa1d411b742d1fc4d400d676964b72b056d54d908681a6cb84a042a54c6016a44250a532180441e9427428b84e72b0697610e8129dd0022a7f72281a5c843a07b7210a41013d90fd0cd3dc6acc95cb64a0511a90a94218043f729601386fddb0ff76a7ae2c1b94e72b047a86cb73fae6810fec958042d32539cac1 (cond (Nat.blt j 14) 0x1264d6ec94a049909a0072873e1f50e97bd0eb0ef0ed00bd028c842014ae13d0a4210804ef4a85bd018777cfadb89ee559c18350e16872bca3cb72a0439cad003728c810e400dca560403694d4100a5430040421179424edcb219050945061d50988883e6a7fae28117f061882890a65932cac10bb77273c78c16446e166962cb1b045980226edcb819058066964b82b06552e0ac1972b81b05373622e061d9e876a0590f2cac12d08003add901141838078a5dc64a0693658a814e58ae06c14620018f6a7adec127554a972a0400e607f308a08fc2c02bc8905a47c0aace5773f83f43e56e1d2810feb958065ae1d281eb9621905ca10e8000dcb75043e018233bb71c86417ab0b1fe87219065531cac1060e968372ffa2c17220bc0fdca38048d29531cac127f0a54308068f258a81430962b71b0405bc7ab4d3f032e592014e90065425048d88ec42a70f03722f70bf502f7b72dc641654b71b04032942766f1ee060b95d0182d1ef7f4b9e876a04789ef90e99ce952e0ac1654b82b042e5eed50651f00dca54804daccc45a2972dca81218f2dca810ae0da52180693718e81ebf876a053daeb65a0404ff76c6e92b07fa6247fe63563c17906336427a27b 0x15e37e62bd061cc02e1c84100972120439bb72dce410639c19216670cb921807b71d0a410b732180402e5ccc162c062c02a58860100b962107b71cca411791b6081872062a818ab00187212300b952107b72d4a4165bfc40bffe8720904ac1b063b418f196b873a042d927be5f24b143c005dc3f729a0100cba5006997212c10a6521804f17f1a1a5b874a0568588caa9ee29b1d0e81a5c743a0459870639c32e58e01653972b058e5c86810a6531804298c420177602596dd2c113b96b743a044ac4ec2a58c601520316420a040006542105ce55e418bc0a54318044d51f1ea40420006543304cd95061b25531cec10bc062e3fa1cca41061e6592e0ec10a30a96418044f43d8ad992dc868116a3210a541080693258e813ba963b82b040362728321a04021c84c13ff0a1592b1bd09cf61c84241c87210906e5c84241062c17d818af42b271061d83b61da017fc00973250418644bb42a6f40f9edc832904cef60fa0ac11b427300dc654044b4e989d03e863ec654973b06552dcec1654b83b0429c18a30618438c1f0187000dca420419c1f82d428c1fc29028406ae2bf2e61350f3136061d03dc800ca973041871ca9e87b0436a592010feca58055cfb27e1ec1)) (cond (Nat.blt j 16) 0x116c065a101a80b71c196146152f0ed9658065b6dd2810b246e641730b0658f6cac1873b20b050e800659c19680659b72e0ca41fedb8290419240ab342b00064cc196173f1f87bf1620b000752130401d884414707c7ec7f07f47f92c5ea0187f165063c98b522a74a30a5063c0584c0658819612f7063e018f7954b83b042e819320cb651804193b063e419380a6973b82b0429830a4063f049c7885ec6b2932d8e810a71802fe1310b30fd0dc541805532d8e8154cb73a0418f963443b0828c6881923064a03d8043c2a50a4631b80b041d40064b0192b46b064b82a594201063bc5ed95cc828117c43562f062fcb886e438938c98019231634364e5369761d281060cc1ec1f693658e81422436423963cb2b04a98073910192c177194cc6d0bd8cb45f8bc8af802950c8107100a54360598d3ad5adfe018680f0061e40009654504192406489984192d2ee2e22f31f75397a55fe5381bc7b617a2a31bd061ac18fb061c05f800649c02a5940106390a8418697347741139dfd02f7ae590a4196cb74a04af88d019292b61af2b7011bc1a45d46e018f61ac1018722b662533e0651afec9632907ae58ca412311ac00192506490ae83b41c01898890779063c5d9c0 (cond (Nat.blt j 17) 0x4183f065a189802a5d1810a9741805fe1ff72bfb66816ee6ed061f06b85bf2bfae68100d965204e84911bc05a818a27e2532c6d974a0765fa0ac1016f81825649821a056f14b0359042014fad6eb74a05bb12cc32dcc60100032e5c41cb7e82b07725cca415271818774f46e76e5edb8209040061d002a59101566061d13c4187c0628db81a91b8a52e1ce810ad7f9064cdb8c19340a973180400ea064d419c3b41931cadb95a043b41931065a0196f0680aa0627f66a0061e5fc0187f4754a8003b729201065c419a80edca6804032e948106680032e988100dcb930418287b90b100a965604192f39f8c58d9e19fc1966423fed7429058f41860063b41f108c2840371d0c1065f4197e065f1de81930064c7fb61ca41fed8329072f61da8100dc8710403720cc11432bd4b90bb064981962177964b73b0419350e0682f9f01df82d48969721d28122672e73e6270a9060f82bc0065b82a4196b06595fb16802adcb5df1573d0a765b743a042b02ac182101384032dd90132a1be062bd8f19c48802e9de98f52898fc021cc8414a8104ec2c402950d0152b060e0508196906599f9dab998800a91201b40ca570530065bd6a818750629c02b24ae0b0063ec193e 0x1749821a041861062f58e9d06810618818be062a02062e818bd062fc18e00638400b7310804318c4201171b65ce81001a220688c3f43c89b418b2063801a18a55e05729a6b743a04187f062a019b10638c186306399c8c18a2739821a056af1765ce810018b07e8cb9d74b0435018304c187bcb9d87b040628064e50e608681060b56969ae50e810609c4dfb6590a41639821a0717658e81003f2dd2015680a92643b2062999c09ec6067d03bc8fc8dcb9429048062c57e9884186824194186206084a2c2990420166f064c10660828112f57c63b941a04a0019eb061b0186d72877f625061d8197f56f063b4187d562061b95c1966086810019ed0e80bd23800cb97504e062a925f3a6b974a05fe418ee0a643180402990d01666060f0192a53c0649d5a849d5d18ee08681c5db63a0407331ba0db9648042e590e01060c819e7061d169418bc12a530062ee96e59281c5d964a043f2e960117bed96329072e7fa2c10ef0b9631805b800065f1fd03f7b6e58a41060f1fe82b019ba065c995c84281066e0197069fa03feda989041ec19e20646a706184196a0608418a1060cdafc18226a57e9062f4182857b12a5260fc6bc0018b1061b5417f00b9645041836))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x41929068915c848418fc061f43f2d9601063f81a3b7ab0b6a54b83b0419fe1bd00dba52041a652e8c5da64a0713698e8157700c541404f8158c186d577b8c510a0418bd061e002e081410018795b30a77fa762067a83069bc2cc3d818f9cadb96a041a6c067ec18eb065b81a67062b418f9060e5ce01a37736001962063f81d818b3dcb732905d9df063b82dc8420116b3818fa060c845b40cb065ac18ef063b00361c941066001a620638c406391795fd818a1067d86062b42d802729b5d2c11c1a60063865975d2c10638418a77f3061f819f30064312071765d281062a018ef0648fb65cca410649c18fea6b973a040068f84e43063f00065801d018e4065ec18e100186f072062e818407ee762062e418e2067ac193e06288187d06488187c2f4063a0010c80c1063a818bb0c2135063e1a0639818fc17d0018b63001d8e9c86813c03298d01061d0328c42017eba3b721a058ef176e8e815be0018f43cd4b1b5d0e810fcba68075d3a0ac10715b00018e17e2060e818e42ab0096537041838063bcd063ad969c868106385fe018e30639818e500196b5a006298a0689c18a8062a59842dc18b2066ed685e062a83c41869062e7b6d952410cba6380418bb (cond (Nat.blt j 20) 0x1a5b864a0419660cba538043f6e960173c53a872a05dbc18f6539cac1c5d943a040063d4bb02d0c8601561562564565067e692e1ce810655e606b00dba42043f6e920140bcdf00da94705dc8d85dedccdd916fd4cdd9f13654e81d95e72b04077f066a1d94c4241721980b056f8025d0d4133a141964064edd069b018f073ea6b873a0418ea33a0a632180419a5598e61ca810639df0638c000cba66040329d80176c7250edc76804329486017ecdc7210904506432180419b672f0760639802e591c1065f41930063d88941a62eb82109043edfb819a001c067b403299081065b8032d9181065bc32d0c601301a3d00dc87304f53a972a04196f00c8726041aaa0c532180418b600cb823041a763403295081069ba96e1ce810fdc548056c7a1cc4241062b87d36fa1da81065942b82f45c48f41aab0ef03b61c8641068c10ee1ca81a5b872a0418ac1019b1001a2e0a30658a96e5ca81062a832e95201069a8013e13f067a56b86943f00372a4c1061e41a27061ec196c067eb72a1ca41068c9dfc187b069f8187cedb8329042f0d3e25be1e04f4068a80150c5c1069b47d4187c4f14f2069dc1a78a9b965a041a74064d01a79068ac1a73a64b83b055c4196d 0x43f2552012a366a0a932180462890db9548042a4c42010a0631870b04eea56e18e81001b3ca4b963a041973a5b963a0419e90767a93b77bd7ba079078036e79dac1cb9d76b07136e4e8100fcb94064ee18a8193b821a05ea98861c2c16a77b523b00d86250765b9cac1cad865a045e83f295201001b3100ba8710402e1d90106b646d819b106ae81fc032dd8017be777173074ca9fe8b04ebc5064d4cb168968c1ad8a01d4a801d01fc1af60ab0a10ad06bbc1b280aa6342f3065b89e0416f06cc01af40eda54805ce6976dca81018845c58b8afc066a066d99c1f983067c81a277a00e7064dc1cc18f27311caec1861064ccfa4dfc196c6a56af06bc019fc17073653a0ac1002b819e10ca421804b7370c421080426084201068b0b87b6e086412e9065d4be01f02b465fa067d81af1065d8dd1ac313698a813f36fd729810a0698ae06c1dcb810904006bf3fb6e064106694ac406819019bb2b906e0cba4380418a606fa4b872a04196c064ed2e81cc196d067b44f01afd06b843b690e01726a4db72a040065c01c81aa1066fc192565b874a04de018ff339066f592e1ca81066f89636067b0186a061ace8c36e50e016a306bc8197f3a3061fdc9419e7)) (cond (Nat.blt j 22) 0x106cc003b6e0c106da0192f066c44e0600764310418b50ca743805c841a2bdca72190772dc8641068c81b3b06ab819ed067943b9f851c01a3a06ac01a690082a306e981ba00689c1a75068a0021d0cc1066d90f5efcbf019ef56e068c01b39ed84329041a3a061fb297612c10ea72706aa87c41a35068ca597612c100ca65005c990b01a63064ec19b4067c46ed94e60ac1067b018be0fc73406dc1fa01a7c066fc19780bc0a200fb802a594810a96528041b37068fc1d818a7db8e87b041921edb8739041923069cc03fb710167a069d81a7161b901a7a065a10c72a75d2c17314240a94308050c0192c7b2429870a072975d2c1063a0bfb2535cac10fc9438045081a660699019a63f47e60711e43f00c0063c418f2063cd694057e7fa063c82b4e9c2b994e1cac10ed032e35dac1240372e441dcb9549045fdc0688437f23ef0e9a5b943a042a06c029dfa1fd000b953080402a54c81536420a042801a381aa0183b17e394b862a05fb9598dfc187a643870b041a37068d419773e4ca6e74b04f95ed9fa46d03801fc2800065d1780dad7857897901afa06be41a7e0628d99c18b50638c02a5500167237737500d7325072e35cac1c95d72b043a02ab2a75cec1 (cond (Nat.blt j 23) 0x69d6dd2c11a95296b50712a506fd41c2c00edca404a94a981c252a72a806980aa418c01c840c17c1aec0689c1bfd06446c0a10657214307819a500dcb83049063b92d01bb3472a5cb84a041a2c069a01d772dc424106bf818fc06bd16c84d72b052811ec3b694e01061f7dd94ca41478062cd1da976d928106b9990edc6c106b9c0c76542905889eac1b6d162062bc1bac4aa42816467f72373da63c72b0588c4f4fe802a58d8106986932e4e813632bca4c873a042d002e4c8c100dc9610402d8c9c1165ed9f76b05aac80ed8658044063cd3d9ebbfb6c8641425863db2b04067e5fc95db72a050a908818e806d8bfb5c86414255e85e703b63ddac1ed8fb7b04037218c17b93fd5f600fd0becfa51e1de007e1068a41be706ebdff1fd41a2c7a000ed654059d50d10891d8f99536dca817277ba018edfd9294da9c991cddd0021c8541332730068f01bbe0ea965806a7b72281dc8721904606ed802e1c4c17e395c874a049affb6dc6417a0062a8ea418ac273189d01aa74af7b94b1962db1b05ea0006ef01bbd7e506dc0380ec4dbcdb84dce9c032e548106a9018a77b6c9d876a04dd293258a810372a60641139066c41b3ffdca989072a7722c1066c41aa2 0x100000003c1000001f04000013c1000005f0400001fc1000008f04000027c100000af04261d8601098762804261d8e01098764804261d96010098762040261d9010a98768042e61da010c98768043661da0100765410400001bc10b7421805d96dd2c1a98b74b0403b72c4100ba9850772ea6241edba9890402dd514100754270426108601a98b75b053a4032a61412f330197b065f0197d06c841b73069bc197e2b30708c1c3a401a7a3fa063f9cc019b5064bc19366ba00da96105106e91ae8ce019397694bf06df81a32fed732904193a06e900371ccc106db48068eda9d0c9aa5ab01be16b9a94c73b06932e0e8172c06391e6e80eda9480402e0c8c16b2a9db65a04bc50e03aa55201641b1e01db418ea062f818bf062d5abd2e12f52e92edeec000a97600432e9da014e0)))))

theorem ok : empty (outer blk 24 700 25 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 24 700 25 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1147 : CC8.value h 1147 = h 4 7 11 := CC8.value_turn h 4 7 11
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert x0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert x1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert x2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 4 7 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1147]
      cases h 1 2 4 <;> cases h 4 7 11 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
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
