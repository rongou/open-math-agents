import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,true)],[(292,false),(1147,false)],[(292,false)],[(18,true)],[(854,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x40138096310804013612006531080401350a9210804013309821080401310a7210804012f097210804012d087210804012b0c621080401290a621080401270962108040125095210804012306521080401211240c321080400ff1220a321080400fd12009321080400fb0fe08321080400f90fc07321080400f70fa06321080400f50f805321080400f500fedb50400f300fedb30400f100edcb40400ef00edcb104048032ea441003ac03b6e141003a403b6e0c100c00ba9850402802ea60c10038c03b6ddc10038403b6dcc100400ba967040000005f0402ea594101500c9860040540365d90101300c97600404402e5d80100f00a97640403803a1d80100c00d8760040280321d80100800b87600401802a1d8010040720098764040000000f041bc0261d88100194031950410018c0259514100184025950c101f0096541040740219504101b00765410407003d94d0101a00c65320406002994d0101600a65320405002994c0101200965340404002594c8100e00965300401c02d90c8100500b64300401002950c0100214014000013c1006543504000000bf0401950c010040098726040000001f040261c90100e00b421304030021084c100a00842110402001d084c10060074211040284004321204020000027c1004321004000000af0440032102040000007f0400001bc1 (cond (Nat.blt j 2) 0x1009a03d321908641009983cae1908641009908b4385d9508641003e7fb1d824100997b6dd02410098ffb6c424100987b6e04241008ffb6d04241006e83b65da01006e03b25da01006d83725da01006d03ae5da01006c836e5da01006c032e5da01006b83ea5da01006b03aa5da01006a836a5da01006a032a5da010069c3f61da01006943b61da010068c3b21da01006843721da01005fc3ae1da01005f436e1da01005ec32e1da01005e43aa1da01005dc36a1da01005d432a1da01005cc7843e61da01005c46fc3661da01005bc6f43261da0100312900212a005ac6e42a61da01005a46dc261d8e01006d4261d4e01006b83b594e01006b03f194e01006a83b194e01006a037194e010069836d94e010069032d94e01006883e994e01006803a994e01005f836994e01005f032994e01005e82e994e01005e036594e01005d832594e01005d02a594e01005c849826194e01005c049c21d94e01005cc261d0e010059c37190e010059436d90e010058c36990e010058432990e01004fc2a590e01002123004f03d426190e01002122004e43d421d90e01003cc584261d8a01004fc261d0a01004f4261d0601003b44ec261d8201004e4261d0201003982618c201004c03194c201004b82994c201004b02594c201004bc261c8201004f83d8c4201004f0318c4201004e8298c4201 0x100a8772a4ca41009fcb8baea4ca41009f4b832ea4ca41009f46b4afaea60ca41009f4af2ea5cca41009f7b718ca41009efb2d8ca41009e4adaea58ca41009df2e18ca41009d468fb5d8ca41009cc687f1d8ca41009c45ffb1d8ca41009bc5f72dd8ca4100d97fb6e0641005cffb260641005d0d87b6e60641005cbb2e60641005c772a60641005bca83aea6064100ce7b6e1c64100cdffb6d064100cd7b6e106410059c9e2ea61064100cc7b6dd0641009d2ea5d064100cb7b6d8c64100587f1d8c641004ffedd8c641004f7add8c641007b6e9d4c64100c8ffb6c864100c87b6e0864100bffb6dc86410098aea5c8641004b6ea1c864100697f9d886410068fadd88641005b6dd94864100bbbfb10864100bb3b710864100babfad0864100ba0bb7b6d0864100b9bf2d0864100b93b2d0864100b8b72d0864100b832e50864100af88a2ea50864100af3fa10864100aebf610864100ae3b610864100adbf210864100ad3b210864100acb7210864100ac3ee10864100abbae10864100ab32e10864100aa8386ea10864100aa3f9d0864100a9bb5d0864100a93f1d0864100a8bb1d0864100a83edd08641009fbadd08641009f36dd08641009eb2dd08641009e2e9d08641009db25d08641009d3e1d08641009cba1d08641009c361d08641009bb21d08641009b2e1d08641009aae9908641)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x400c3ec36e9da0100af8fbd2abb6ea624100af0fb7b2ea624100ae8faf72ea624101293fb6e1e410128bfb6e124100ac3fb26124100abbb726124100abd1f3b6e6124100ab7b2e6124100ab3b6a6124100aabb2a6124100aa372a6124100a98edf2ea61241011c3fb6dd24100ecfaea5d24100ec72ea5d241011abb6e1d241011a3b6e5524100bb119bb6e1524100ba89e0ea6ea61524100bafb71d524100ba5183b6dd524100b9fb2dd524100b97b65d524100b8fb25d524100b872e5d524100afcdeeea5d524100af7fa1d524100aeff61d524100ae7b61d524100adfb21d524100ad7721d524100acfee1d524100ac7ae1d524100abf2e1d524100ab48daea1d524100f9bb719524100f93fad9524100f88ffbb6d9524100f83fa99524100efbb699524100ef3b299524100eeb7299524100ee3ee99524100edbae99524100ed32e99524100ecbb659524100ec3b259524100ebb7259524100eb3ae59524100eab2e59524100ea0ca6ea59524100e988e3fa19524100e908dbb619524100e888d3b219524100e808cb7219524100df88c3ee19524100df08bbae19524100de88b36e19524100de08ab2e19524100232b00dd489c78eea19524100ebffb6e0a41006f7fb260a41006ff72a60a41006f4bbb2ea60a4100e9ffb6dca4100e97b6e1ca4100a8ffb68ca4100a87b728ca41 0x100fcaa1ed0ac10148ea5ad0ac101486a56d0ac1012f13fea4ed0ac10138298ed0ac1012fa58ed0ac1012f218ed0ac1012e8fa1d8ed0ac1012ea14ed0ac1012e1d4ed0ac10169250ed0ac1012aa8ee5ca81012a28ee1ca81012a24ee1ca81012928ee54a810128a8ee14a81012828edd4a81011fa8ed94a81011f28ee50a81011ea8ee10a81011ea4ee10a81011da8edd0a81011da4edd0a81011ca8ed90a81011ca4ea1ca81011d98ea1ca81011d18ea50a81011b24ea10a81011c18ea10a81011a24e9d0a81011b18e9d0a81011924e990a8100be118a4e950a81014a91998e61ca81014a11994e61ca81003dd1898e614a81011818e5d4a81010f98e610a81010f18e5d0a81010f1d4e10ac1014ae90b206c1014a650b206c1002869d2e06c100fc9d4ee06c1011b6a4ae06c1001ee9cae06c1013fe50ae06c1013f5d0ae06c1013ee90adc6c100cd1d8ed06c100f91d4ed06c1010fea4ad06c1013ce10ad06c1013c5d0ad06c1013bd0ae1c681013b1d0e606c1013add0a606c100ed94e5d068100d8994a1c6c101394dc590a1c6c100ec1d4e106c1013910aea6c8428101389d2c84281013814e48428100bd98dd04281012f0bd18dc84281012e94dc8428100bb52ebfb6e624100baffb2e624100ba7b72e624100ba3fb6a624100b9bf72a624100b93b72a624100b88fcffaea6241) (cond (Nat.blt j 6) 0x101ae9972dd28101ae19729d28101ad99725d281018d6a5ee12c1018cea56e12c1015d49869d6e12c1015ce5d6e12c101ab2996e12c101aaa596e12c1013daa1edd2c101a9a996dd2c101a92596dd2c101a894d2196dd2c101a8196e5d281019f996e1d281019f196a5d281019e996a1d28101a819e19661d2810139aa636cac1016da9cf6cac1016ba8f6e4a81016ab0f6a4a81016aa8f6e0a81016aa4f6a0a810169a8f6dca810168b0f69ca81016924f69ca81015fb0f65ca81015fa8f65ca81015f28f61ca81015f24f61ca81015db0f658a81015d30f618a81015cb0f594a81015c30f6d0a81015bb0f610a81015b30f590a81015baa4f2cac1015ca98f20ac1015c258f20ac1015ba98f10ac1015b258f10ac1015aa18f10ac1015a11d9d8f10ac1015824f2a0a81015918f2a0a81015914f2dca81014ea4f29ca81014da8f25ca81014f18f25ca81014ca8f21ca81014ca4f21ca81014d98f21ca81014b28f258a81014aa8f254a81014a28f1d4a81014a24f1d4a81014b18f1d4a810148a8f194a81014828f2d0a81014998f290a81013f28f250a81013ea8f210a81014818f1d0a81013e24f190a81014e6a56e0ac1013d14dea4ee0ac1013d85969cee0ac1013d25cee0ac1013d298ee0ac1013ca58ee0ac1014b6a56dcac1013a14aea4edcac100fe14a6a62d0ac10149ea5ed0ac1 0x100e8f276e9a81011eb276a1a8101e9b2b61da8101e932761da8101e8aa761da8101d9eea721ac101d96ea71dac101df2eb21da8101deaa721da8101de1cfea6e1da8101fe36e7a16c101ceea6e1d6810188263f7128101ed997f6d28101fc36e3b12c1017f3663b12c101882a63b12c101ebad97b12c101eb2997b12c1017d3663ad2c101ea3597ad2c101e9b197ad2c101e92997ad2c101e898d9d97ad2c101ef36e7a12c101eeb6dfa12c100cb6e9fa12c101deb197a12c101ed36db9d2c101ddb5979d2c101dd31979d2c101dcad979d2c101782a63712c101dba597712c101db17fa197712c1016db2636d2c1016e2a636d2c1018ae9d76d2c1018a65d76d2c10189e1d76d2c101d831976d2c101cfa9976d2c101cf25976d2c101ce97b21976d2c101ce17b1d976d2c101cdb197612c101cd2997612c101cca597612c101cc29975d2c101cb99772d28101cb1976e528101ca9976e128101ca1976dd281015daa632d2c1017a69d72d2c10179e5d72d2c1017961d72d2c101bfa9972d2c101bf25972d2c101be96b21972d2c101be16b1d972d2c100a9ee9f212c1016e6dd7212c1016de5d7212c101bc2d97212c101bba997212c101bb2597212c101baad971d2c101ba29971d2c101b995e21971d2c101b91972e928101b89972e528101b81972a528101af9972e128101af1972a1281))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x57bc02dd08c17fe7b0752841b052e29ae1d681015bc3f6e1a0138dac32a18e01011cd5b003f6e9010fda868043f6e9a010fdb438071bf6d281062d57af2bf6da817787626a822f23517d00c642404036e114100db745043fb69a017e6cafdb8a043f6dda016fa5fada8eb7b0400fca93804eb8cd18845cb2976d2c1061e9ca003f295010fca5380403f29981a6fc53a04187c014f41e0189ecd79d4a0bf060fca63805ce93c42fc8cde812dd1f5bf8cfd0ac6003fb29a010feca98053b82f01d1df5fe54912d32a761ac16fa73642722fed87219051e0ce8006383b6ffa2c101bbbb27fa2c101bb3727fa2c101bbb2a7fa2c10018b8edbfd8b040062dbb6ff22c101b8bb67ee2c101b8bb27ee2c101b92a7fb628101b8aa7fb228101b82a7f7228101aeb27fae28101af2a7fae28101aeb2a7b62c101adc18a4db9ec8b0406b6da9ec8b0406b47e5ba9ec8b0406aedc9eb8b0406afcb9eb8b0406aeda9eb8b0406acca9eb8b0406aaa9edc8a0406a2d9ecb8a0406a6a9ecb8a0406a4ca9db8b0406a2a9dcb8a040061b3b6fe1ec100186adb8ec7b040061a36e3adec1001866db9e87b0407a9ba9e87b0407a7ba9c87b0407beedf876a0404aedcea86a0404acd9ea86a0404aac9ea86a0407b6dce876a0407b4060db6fa1da8101ecb2fa1da8101ec36ba1da8101ebb2ba1da8101eb2eba1da81 (cond (Nat.blt j 9) 0x51a1bac06b00a91002e1088109fb4ba1d1747e72b469b49984389e6bb2e41e44ac43800036e11c10a65b017416e7ed6cac868018277e5661232bfada814af6ec1eb32b7ba00db6470400fedc980503e438c218956c85f0192f7e7071c9db76a04ee4186e17276e1a8152a63bdb8fe7b0418260608129db99cb8bfc784ac72bfb5a817bd017816e4ef72bfae281073017d857643ad060f94e41a467ba0098630050c10d8ee81a83fae1a0176eeb87219040760062b8a7be0ca9638053f0498ad90d9bcc03b70feb7680418a55fb3ae061dd389e0fedc38058a93cc3dc3872bfb66810accafeb9a072a75dac17b72b057c5762ec1dec432e98e010feba680402a58c0142b6a46a000d8745046a32a761ec13fb2a746f013d0e98b0cba308043fae8e0100a6302044b51f7fa1d064100e874507fa1c8641478fe84109069ae1ca81629841a04182a013b8ec8eb0677f26c4402e108c15fe060b8ff54a610681fe852190436e58e013ac138014e449dfa13fc1b9d991cc04a41051d50690d68c2f82a019dfe55e18b55b818a436206c79fc5e853b89e8eb9390e98266129f9dde44993f81b5d951c801b145da000fedca8043fb71a0170263d1ae138062d5fa5d94e011fd00fdba3804dd8d9187f34e83a82589c477300ca9640515b612d529063817b8ea432a54e0143a3327ff008f498e996d0ac1 0x106a061983b418e806c57f0ae0bf62537b00192763206590187f33e765061949807e02bcdf9ae43b54990a818eb00192800feb8504032e9981060e818320c18a233b3350618869c1932feb740904cb00060e168c7cc032a580140036e10c137b2790ac27b2ff32372a062883e42a42cd61dabb2a7612c10ac47e3324fa4a6da7e84b04d94369d4e0152c537420a053850a6042817a50019a70054302055e87a81867065a4bd9ee42fd9b4bd36a7a1ec15214af3374bb7a2743810b05d0a042c10097430054e5082810ca943805bec05335731e3063c9c80190021d08c16ef19ec41cd698fe91f92912992a018ab0fb0b86a96ad00dba62043a558ccbc37f2c6d875a0479018710b5453e1ded38007ae6624f10b800975300418b10b33fc006f558c1c928402a58c810c96308041cd3dcbb42c42d5a8168dca6106810763340a97528055dc000fcba70438d8c94f458418e600fdb85057c03b818232fc5660c3a803f2990106f7ea47923d6f200be8032e98815b71a507f061995ec1bbb61d064146e4240777e396b875a054dd0428107b061fdd7ee8e81fd841090403f6e541d96f75b041c8cb805f4078062d13fc1ed007c7c03fb288139adc7f88a1efc87a5134145eb25b6d2c141ce17acb94025909014c2bc18797ab00ca86404d7ec6aa2270b20af01fc403f259015bb2eb0f55802e1d141)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x176f26e6b00f6cadb86a0400628418fd5b60fc37e3a41720619c73c4dcaeb8b04186e661061f16a5da90d45dc8eb7b0418f17e10003ae1d4163a7bf061e418ef5a6edc8749043d90c4006185788788385aa03b405b531de0cac3f71da015b076f2a0dc7eb4b0772b9dac1062f418a71b73ae9a81dc6eb4b05facdc919003ae11410fdc938046e805ad5abdcaeb4b040372e84100dcba60418af061cc3f718e01066c8ccd0ed0d7717ad2c106895ed54c83f714e0133dedcb7190772badec13f574067d064f43a04942e44916a048403f72d8107c0aa0a9606f46062f018ba3790688819e406280187e1282272230ba36f29eb1ea9d81cf82e4ae4adc3fb5da0121e845ac3ca8db7b044f02ac4e418762bf00dd256a1ca81061d019220b87342653b500182900b874305ed86663061e08842d0473a7382b1d87eb4b043fb61a01019cd98018754723b24664700b0063ec18b91276f356415f9599218ad06c13ad01fdd7b018750b94e44ea4ee6f321c95c9e1cad06c13a1060ab2bfb628113f0ceba1d6d0ac17e0060d81981d818b601cc5cbca9b65fad2c10fed9680405e5063a90e5cb89ff25f6d2c1062c4325d4e0153d00600eb7450418e672843500192d064ac19d9807065b18d01966181a98807b82943a32badda81cafe76a0418ad5e2063952e3fadc8641060a825a90b40681f90be 0x52b46a82bcaa40063bd8d9bd81a2a0a367e42c00dc985041fd3ec19aaedc8219041a61edc954905cf12f52cd2d4c4730dba63804af99626edcb4190418a8975b42b045452401863069cd965d0a810cb95380419b3952b41b0404a0a6c975a042f65cad06c1065b57e007e633d0af0633018b6062d0ae56fc6fc4e8192648ffcfb588c5d130fdca680418a900fdc8404037210c1edc871904e9ce941941968063f0ac4c5f9edcb81904187b0cb963804f8c34770b5972b81b057c00edc974907727a1ec1575060c806f70fca86805ee8c6ef16e1f6d2c172100db875048ecfc419767a673c063e12fca946e03f72ea0134c01bad07bc118944c018f46bf3ef0fca968041f04957c9fbd40fdca3805606f47f67f01ba0dcbdb86a04032e180144606750032e5801365066f81938063c1b18eec4063a170003b6e0411fd5d10fdca980477b3edcb87904d8cd84c063b2a72e1a81a96cb4b049ec182c3b909642080564fadd0824106488000fdcb4043f72e2011746be0179de90979785ea8cec44c49c800dca6505e062ecea0eb85f01871087c8c18187933866c064ac18a75b477546240d063f5fb4033b498b51acce43f721a0135999eedfac18a5063ece4601230075213056c41968064a0cd596610a810fdc968057b406b900fdca2056e5bd199c192a13d1018b40e9edca62904d16210193d) (cond (Nat.blt j 13) 0x41856815f01a312c1cc372a4e010fec938048c9eb86a044066880329d9010fbdcafe7b04183c00ce81a77762472dcfebaa048c7fae1d241066fc07a077957d0ed234015f8cd970680c2e3f72dd2410b847100cc95d0cd01a7154372d0a014cd19de4f78455cf4cb419767e4dafb86a06e3fb1e8100a0ccc08ecb87490419b601ddd5b8372e1a012b95736036a18e010dc8638076bfb2281766015c5b00ecb75040372e181567327069907fc187a46343f3ff0aa00db86406a76e1a81065a003721901065ec193f3c19793f8dafcb6a04acb8fe7b04186f019c4c841a3e00fedc005ac1f841d8ac019ad0669d8c018b57b1061cd0e0be8fe019630fecba804372e8e015a600cb641044061a8697723f9ec11fba9dc86a0460371b9d2c1cb6e74b041931a9dcb6a04d843f6a4e01dafec6a0400e1714f14d0806584193f2f410197b1ec430082dc707707606b07b2ee2a47a50018fc53b5330c197a1eb42f52f06790bccfdc9e76b045e5cc1fccba85e81a41d01d47fc79002f16a10e5078edcb74906a72dda8100ca932042c49a85d5cc000ba5548c19b27234331c2c01f4efc60fa9638048e08e9ca090a6edc8419041a39965c82b065b21d6810a6066f9a847892f4040207842e4fe066b51f91e9fc4533a2ee482f96b018b90609468c042d6fd263081858c418b61731784ff0f25a35c19b0 0x10bcdafeb7a042f018bb3e800032a5941062fd1b819f13ae78032dd14100b7420053a04bc4b8372d0e0106d881b60061e0183200dcb66042d019ff0b50b10a8063dc2a40069816f54dd8cd900b720307f72c8241a8dcb7a0400b2066067c8e941a3a06ac8af12062d91a43fb21a014019337e64e008198a63c0019ae6f106400b74270403aea141067b81ae9067b01a360a20600691370679818ac1a406690eec5b5ddc19b26bf062804068a018fe063d929c19ba33ddcfea6a07aa3edec102a1fad2c1c87eb4b04cf1599f01f91f8cf3866250c192462f4c18a6dcfeb8a0419717660c19ab6b8001a224bd06da019beec87219069b21d28100c3c19fd063b407be06a883fb2e6012ab0a15419e137406ac41abc068a41ae449fc58b96a0e20606bfc19b90dca538072bae1a811787640668dac3b2dc8641220a5cb74a057e818e71819f701ee1edc3729da010dca868056841abd76f4a50dca6380431fa1ff73e0638c197d067cdaabb2a1d2411fa5f500187516dca7eb4b072a3adec15fe4ac063c406b50742018743eb13d066d01aa4066c019fc06818f066b0187247947f12916b0fdd9eb86a0773ae1a81131065a03fb64e01065f5ce91a8197506385a8819eb0618c4e539001019b006a8019ae0640761461c2066a1dad1d4b125061b807aa1ff7298a411201c1a300618807a8066ac19ad)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x16690dcb968045fdcb419043068d1d847f41a2050700b984304193b6e60372fa12c17ec067dc5639841a05b8d6064e0032e1181dcbfe8b04000b984105ddcc066f019f87bb1f76bd012f01828064ada63e00cb9620407682386dda9d800372988153d060b43e167335419ee3ca4b94e9060941928064e8e00dc8450403b2a5410b8558f4021d04c1063f40372d0412545bd72d965c42b0419ad00cba32059cc1ae61eb2ea067b99afb72e12417ac0dcb7680400ef5c03258c8176932b0fec63805ec8eb8ed84f81a250feca38056bd0bc8c81924fdc8419057a80067d5ffc872573b52f12148d94c9c513700b963204032e614172b0dcb638042e03a4eb18e0aa4052b2357f70aedcfeb9a040067b1fe43e0cbdffc2a58c2016fe528065a4606b7ae0fe0b8067ccb4a47f0063cc29403b2e54162762d00cb932065b2dd6816336650b10ab0b30019e772e5247f406cec1ac381fc9d99fa0ee81a71067f7f721d24100c87450403ea59010f73277a7ec874190418fb067ac8ad9f85a7b21042410dc963804a8c1aad7e6dbfec9a05da4a80aa98b407fe0e306d941a6b0688c1a7506bcc1dd23b4111e818e90639c3fb2e2010b77fb060d1efcebc2d419f8061982c440e0dafec7a0407fb7fc3b1182d103ab77f0b50679018e46f14737019f600da76404036a19012430e3062905a02b82dc19ea (cond (Nat.blt j 16) 0x55edcdc19ee067c95df72be1ec101cac19f81387353eb225068c01a720606a9065e807be72a235061d96804d81fc1a6b067dc4ddcd0fa88901a2f069c5f6a8065e407bd0628c5b9ed4f14ac836a58e010ab1ab1210fda63805e9c2bb6bfb26810a8061e01a610a207d01ee5ec4b00dca66041aa100dba66041aa206aa96b4187d06f883294e41b803fb2d011680a92ff7ee3e072a0669c0069b9eb45986143e8decf9dfa5ca419a6066b14cd5dd5943fb2da017b60dcba6805e9d706753f065f1ce72a7a12c16f0001a6a00ec985045854814c019a17247e81622ae1019711da881afd01ebde9d694187506ee85809fc1a42881a01981b7f0fec968042ec2141afb06f9da812f8196b01fcc1af00985308053f14b15b8196d065f5a81a99c829b2e16817bb06c6007ac13b25ee9df8ee3b2e59241063d1bf44f019a006dfc197a06b19d8d58ee5f212c16bc6a8cb7e84b041970375067e1fdfb25c86410a9753805dcc06fa066dcfeb2e7a1ec1069c15c40061e9bb9de83944ccd4ea4f251bd81a7106ff41e0b081a2f1446623c02ae066e819786f73ad3a3067c8193cc97eb4b040067d84c3b2e08641fdcb81905163906598bbcfbcfdf72fa1ec1069941894c14a1c91c89bc98ab25fa12c1dc9e84b043725ce01003d988a9f2d0a812ef741aee2a43f106890ba8b001a326e2064dc032e5101 0x106dec0325d141069981d0ea4b4af0670686630c1aac066810f54941a287655b37b30b97538041a4be8bec00629f2e5c86410b006088056d5f53eb710ed6ac1a2400cfc1abd06fc419ff5ec06abc1aa197cb84a041b803b2e5c112006cecbfc8b07b2ffa2c106a856e819fd067dd7b9ed0e8365fa12c10a90d59d6b4f945cb6a7a12c176a001b6e06bf9fe528c8a9b637001ae3060a81922620063c01c3706700fedc6041881e819700649818334213f506df9df418f9fec82190419f9067f419f1070a0cd5790de81ab506acd1e8032e08c106bc1b85f7ff75f85efea5f212c1fec974904029d0c01069d436e90e010dca438042a4032a504134029d918100ba741055dd3bc57f16ffb2dd241069d56a96f9e901e9cf1ab1df858d0a6cb75a04d06bc369ba12c10185373b2e6813c3b2e8e010ecba6804032e50c15715b97250db7538041b3906ba4ae9f911b8aec6257e8a01fd523919c1abe73b0a7420804029d088100a7426047841b695b406b951a83fb68e0100dba320403728c8172367d4bf2b45f3fec8109041a37b72c81b05dcc3b2dda015787be01d8568c19fcec9f87b0401803fb710143a06ac41ba50699c636d00ecb940568772ba1ec17a2fecb819055edd8c07e27e41a11750bf062a96e880698c372a5a0100ca96204032a5981322238501ab610c85ef48c41aaa0c1a6e0a2)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x41b33068cdda81ac313906a7fe06dcc1b371ba12c101fd01876cb87219041b320e406a8019fc5617fb164062d418b93a806bf02dffb1042410726a2b92c41b0402a5c90106fdc006cfca06dd81be6065a43841e81af206ac9fbc3805b41b304c1afa13a00fecb5076bb25a810b10b3157a57b4a72b7f50fd32e061bcd95ab65cb2c6c1842b10b07fb2c4241001b7e06f80029d9441541a3d32606fd41bf3061a9d90029d49010f726c0019600b80b70b307100edc9305f94f063b418b7a97cb4b05fa8a7ec15afaa5f10ac100dc962041bef325081b234ac3203c034307e002c42b41a2d068ad5d14c0c8c000cb4230513f806bf40070b129d2b4c80036a5881019941935069a818213e7069a002a1d1411c1a2d06bf529babf2e2810fea96804006ba01ae446509efc1a62068e11ed69508c0141ae506b9dee829d6c8187c528570422068841a2712421cf81bef2ffb2e1241fecb419042fa14ad06c1001b2206b841ae300b984705ec42884bffb2e5241068f5ee019bb061f01872061d94881b41ab93fc067ec18b60fea65c42b06e1f10ac17b406f9cfb0fac006bf41861601ab0069c18dc1f83c0db98957eded41aec06ba81abe070801a2e57d2f0403b2e5a01089622388bde980068a003a1094100fec8504be003b208814620feb968040321084106abc19f1b97ec4b040060e01b2b 0x106dd99e419c1b22060fc0060d01b7b67a7b206b8c1aa3060f16b0006e8c18e70be1b712412017e0c1bb06736bd081fc48c2e85d9aa4186d060ecedcad81ab047f060950e42f05b01b6467b6a1061bc183d001ba20bd6bc1230be0ff06eec8d4317d1b607e1220b9dcec96a045d1aa41bae060e45c82941aae060ed0dc186d16a679001d301210bc0fd06ee48cc1cff074b438c1c273ab06edc19ba07391ae83e4554183a00a9744042a5d0e0106be41af506bb4eac1b6753653a6ac0f506eb43c828c183c6b000a9426054941c346bd140074b018be06df01c233a706ecdad81ced0fd0f900ba97104716e6a3679060cc280183506bd81af206d9948d4dc1ab20efb95c84b05ae8d0629ae4b206c1edc810904e94e98025d0c813a70db9438041a7f00192d060ac19ec066bc1cb90ee065fc1baa00ea964041bab341bad43c06fec18246ae0f500b874104032e114106abc1ae1060a8182c068b418e4063063a15d01a310650600e67aa070bdac81dc43b7060b91872c41b051b9c875a04187c0c006dd0e990f036e54e01070d6e5710ac1001bb10ed0a80e906e947fc29c1aff101b7112c064d00325d4c106ce8031d944106e06a9d1901822069ac18bc7a206c8c1bc1920001b69065cc1ba000da964043a42903941ba11fb06fbc1cb70a306bec1d8032590417f76a1061e4021c84c1101b35) (cond (Nat.blt j 20) 0x1278a72cb1b05cc8006ee99f470feda98048070956e01b614351650a7070841c6d659db67b21a8106fa09d018f53eb00da93205fd8186006b861cb2c6c1da8eb4b0429c18640a6005804f02883070816cc9f14bce9c4983ec0372a4015b02e41f67fa2b806b8d9d804c4f84e819e76f71661f02e6063b53ed106b082802e44901bae27a52d5311fa1316731f30ba062bceac1be272f065ec006481206798fd4bbc595bd84f41cbb084c4acc4c16b14a110019e50af3d12e44f91ee1646f513c19052712f141d7306085cb41c74064ff2e1d0641d87ec4b05bf418e7b82c41b041dc00639c1d419c1ba6069c16d46e01d818e50019e00aa067c01cfa12f28032e10c12c7a018e513e6ef1360f113206e801b7e00cb873040372e0411bedc8ec4b042e9fe06cc1b51a418e0069fc1c6dcb106c1111c019b93f5965b82b076bb2e681071e048d1f1bddff4193d0019205363e97f20018f10c19b71e0062f4f98b81b9c4b84a8ff9ad4bbd1b06e818e50638d3dc6f02d7fb21d24157c0f87f20608118c1ae156466e06eec0063bc1d2e068a05072a81fcd98a0dac4efc3e021380af06ee00074b5b9018646e053606c940063b41d2c06898307d201ca83646e306b981d018610098741040128124074a83881cdb846881a8707606ed0de84081b780c990cc40063b01d291271428846ac138001d286bf 0x4bb3ae3f1ec1feb8719041ca806ac0193106dc81b6e5fb6f5179070f018a9667001c01c6d074f41cb573273806880036a594108af01a8183f101b2a0739080778c1c202800719c1d60071ad7f969367b2de810698c1b782b807290b9800699419fc00da86004fc41ac1c68074e1ccdcb41c64072c0183b0608c1b262c406ff0609decae1684ad81a610363b2de813ee06dd01ca0001976bb2e2810629c1b600019ec06bd41c27064d00076c41a3e2a9065071897d41d32074f41caa42c071806885f83912541c7e071f01c68077901af2076dc1cba45ae4032e1981070c419eedc9eb6b04e076e81afefecb21904906099fe9e80febfae08641060685070d1cd5ca7fb2a1e41743b10b0450e2a82cb1b040daeb86a05006dec18a401b070d1cbdaad3d9173d2a80066ae281c71071dc5dda070dd7a870b917300a963704aac9f979cdb1aa5c941c2c3f606cf8e83b23edec12eedaec86a0500018264be2a8722369005071c85c95070c9797fb2e1e41fecb409041af400b74030418226fe2a4365011070b978418c1ca016e3b5134083a81af2062f418212f32a3001a29068a01c65389401c2d5e006da401d9084116c0ae2a843c3b3272273070a01c74127679a87cb4b041bbf181bb35bc2a07fe061d8187206ba499369bad2c1da7eb4b04906ffcfbc186c67c063e8fc02bb67b29a810ae))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x10e20749c1cbf072ed9c8816107e1803b72941330181cb6069bc1a71da9ea6b041d91983339426071cc1effaa1d24162d32c0ba7ef062bd1901b7a0019bc0be072ec1dab1fb1b61f7101e8cb41cb37a600edca30403fb294113b073e41cf37b047906fa41be12ee438628772072940066ec2ec1cb866b1f8075d831eb0b41ec5f737506ac4d9c19fb06cb17ec1cf8073c8197b063fec74090418f206eddcf9ac01ca5001ab20b9072d81da6063481cac7a1069bc4283073c1eb41be4a8ecb7a0400610b7072d01da4401caa069b403fae9811f300fecb7041d70665067d4cfc1c3c0e6141b6c2ea7b21a810fea93807b3f2d28116106288006aa83faa1a01672b87ec4b06a1fb12c10fea638053ac1c3e00a8632041ae7066001aa400ca86005fb9fc87c0cbc6dafeb8a041a7b001aa006a8520a8072958e01ced1e52a72a850188032e1c41069f41a2b071a019751211cefec72190443019e606efc2dc36e18e0100c7420041b9fb0006f80196306dfec8719040069e8a8403b6a141069a82801c7d630075e06f41be37ea5e0da9ec7b076a3b1ec106cd4036e1981062dc1c6833863ddafeb6a040072c81cb4181ec1c781b8625daec76a0468803fb1d41fec74190418b006dd5bf19b81c63001a6f069c01dc1c74627201c6a276277daecb6a076bb2de813c1ab8069af6badda816403fadd41 (cond (Nat.blt j 23) 0x177e4c1eb306fe41be376c060d8344e081b37069881ba1063d1bb15301c6d067919e9a001b3307607977d0eda63804fca8db4b04197b0eda76805d801ce377c071c41c2d065fb29f6d2c10eca73804329d4e01ecafb8b04406be81d79074bc1a224f8c9eda6a046d4e981c7a062969cb6c6c1001cb05720eda9680419a6400079ec1b41cae06d89ef432a50a014fb075bc19b44f94f506dcee1d0c241072e0006a666ca9db4b041b70065a419b1001a01ce5068a81abe341922063e8192800b9423043b6a4e012436620779c1a3000ba84305fa4fd81965065a53a01bf40018fe072953cc18ee075fd5e450c197c5676b62003ae1c41077b80062070d56b198aa76dd28100181ef2a5f6d2c1068a41b74072b12ac006881e065b0193c3ef7e27e8068a01a3a63aa9db76a055800072edc06bdc1aa41df901cbf201a38183b6a1a01a87db4b07f6a1d24106ee018eb0639418f73b6065a6a76dd68157f001af206bc419f9072d819f75c1a7f072e81b7e1ac06fd372a1d24100ca9850402a1d0c146d000003f040329d8010edc768041a83b721a0106be7fb6a1e41feda7490403728cc100dca7104406ad25b29d68152e0edc9680419380658018b66f006ea40074c01ce60a666b0edc93804032a4c010618c18b9c87db4b041ba5002070f001019b6003075e80081d7b008802001abb1fb1ba 0x41e2606ddfee1d0641fcb8749041c64429629741a05fd82c019220edca380400e07a80758c1b2606c89af99e02b81cef0ed96380403b721017aa067d819f4071ccbf09ec0076802f41de2224077e01df6069b6a5f60ac1224074fcbe81afe975d82b059cc1cea002e81ef30708c1d6f076fc19b60679018ba00dcb23044070e8506bfc7d41d3c069a40076bc2e05b01d6d076f43b72a6013eb0a5066cc19e1a6dcb4a041c370c1cfbedfcb8a041afb1f1074e01a65002d1e881d37069914ea1cb706c1b42c10b07fb704241002c01da7181d676f40729d3164078c41cfd6ac4f606ab32b6dda81065a41c2e7a5ca6db4b072bb61a81066dc3b2a4e01002ac1a6d0a706c841c01cfe2436a7078b01a7563738182f5b943c060fc02e5d141063061070a400a906bfc1b81cfc1c1cea346d41a7306a941cf6072903096b1b066dc19e1070a01a819330779000fc06c77a065881c27001b610a706bf41b01cfa14c00feda7051073ec1843b6a4201064dc1a2b070901bee77706187b7f69a81301d29001a650748828d2f01c41b6c068effb6a1241edafb8b043901d41ce000dca930402a610c1fed8749042070d419a0066d01e0a941dc1b266e4074ec007d56c7f9073a9bbc1ba45a0066d41c700679daa59f41d227a5001b3607907c06bc81841ced00fea85041aeb073c0600eda66041cff)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x5d3800fe120075e45070d41d6d071fc256c068b81db3066e95981afc076d50ed2066c82ec3908ac1dbf0710606f60c7064e81881b60401da3069c00077883ec1e24266078e81e3806abc19a926733d4b2003f03f81db10c1c7d066e01d6b56406be81db34394019b00b90e22296f406f7819a6078d41c330a14803721cc1061064dd5a400fa0f90fc076c41d69437395881af85eb06d0819b6066b98d82ddf903801a32076ed8e5fc01ba279869be83a84701968003e41bb6075d03ec1db03bd0e2075a10d8d56106bdc1cf65ea078801b0190c0b67e33803b66141074fdfa01d7d06aa968076f80e800dcb43059060bc3a83d01933769fd87219061cb6c6c1076d803f66141073fdfa83f658e01239068ac006a901d6106eb0032e1d4122f461cb75309041a20076c65b6dd6814c00779c3c01f29070e46901da5077d419ec067e818f05d8074d41e6b6dd001baa0ef3b106f17606e84006ea43b81c5f073a41da33b00b55c1f27070dd6f41da1077cdcd818a87b6076b47e41e257e2fed8219051395cc70da941cfc3c19fb0688c8a48c5b9dbac1cf63660bb972db1b0438cc53f0648800e80eb733076a96e81da0077c1c072888fb87219041a205ada6d872a05898bfb84109041e2906db84620181c696e67fc0b6064a080039039c1ce26019ff47b624240299490106db19fbb7f2e681 0x10c1e35002078e0013513806fcc2a50f954c1da5259d41ee506ed0300edca405112507547d06fa42dc1daa47e1ec067bc1cb8001bf106fc04d8406ef81e3d4d10768d5f01b320af074c43f03843c419e8068f01cb50fd068c8307ac69f72d2810a2072d81d7a0a106dec9c41db806b940134442944881cb9401866004cc4381da057906cbd00a433a3e40ea9638057a41aea06b802ec1824a6db75a041c6606a855f41db406dddcbc3fc1c5c9c196b06dc401302c1d7d5ff342841c2b081a66073b41ce766a073aca941da30b00e372e0fe072d4c061880076b84bca075f01a3d00b8725041fc1c2932e1c02e084c1071d81a3f282bc1b27060dc50e07f57ed07188036d09c100dc42304ab1ca43e41cc7a65cb2b04d881e712a6004a42a03075f01caa066d401280708c1f63078fc1a3e06fac19b0060c81ca7072a5fc3b7f2ea810ba001da306ba048c488498307706bc1af01c2d0e2062a8507acd2dd98c1a2a068f81cb7361061a0dd43b729a010f3001da2121124120075078a4406bb81aec6ba6b8070acdd418a67760778c18aa661068e81cb1072d418680c1a3c06280cfcdcc3c81903ef25f612c1361064e41ab34e4004881cf5069b1cb9c881da7060a800ff0fe121076d81e26075b959d0f01afd4c6072801c36066ec19b30bc0e507780356d068bd8f8206e9c3bdbfc1b677c1da4) (cond (Nat.blt j 27) 0x12c6172068f81fe5073d43d019ac0f6068c81c71074ac1962064d8187e5ee075cc8c04f36a3edec1076d2a0b6c6c1066e019ba4bf0edc63807b3f69a81061e01e3101b1a5101c01801b419069c6069068e41d28062fc5dc1a21229074908b41e72078f01da4064f41931179075b9fa7b6bedec117f17b067f018fec6da74a041e300041a300fdcb1040086885c0006d8d7067064741c3c1a15ba4ed4a7077a8d281d22062e418b70628c1e26edfc76a07b7f21a810758bf21c8641141a24069ebf2dc864142146a073810ff2a3edec1078c7b7f29a810638c006cf05e905984860c1cfb46207e8ff2d8c6414e5062bd3c41ef40d6c92b44d10f818ab078b82ac7981c2d2284bf001b3a17845058e78407bcc03fb71415b0068a5b8489019250648489b2e3f1ec14e34e4078ac1d390788c4c478c18bc005d41df214300cba8505dc81b84bc02c964c441c2d3c5cc1c2b0a14e1075804b818fd06d078a1efd0d01cb4edafc7b040171257281c62069f419f706b070d8407f074f818fba5db74a041f6d0eda538040070a544c916e441c3f0681344b40ba063f01db3074ec7c90ec1d77069a81e00081ea400307e8000c5ac1b33004341cb90077bb00607bdc0141f2100507dd17bc0141e760080788401c1e22006079a40141f6200407d8c0141aff074b80141f7f006063d40141e21004078d00 0x1003081c71003286f84f800c1e81cdad80081e5ff8009a1b4002386d000c21ad0045c288010b00da934040089170001f01e911b4075201a81c935227fc065881bb006ca9bf81b3c075ec4b45e01ce9074d41cfded8fb7b041e6a0799818a9063a6a7b61a8112652a1e20ea95380449aa576cac17ac060801ef50f0dc8fb7b041d26eafdc6a0419f8061f801ad34c063068fc1fe6074b01cf60f5066b43dc2079916cc4801dae06adc0301c670750650720710670691ac060)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 28 700 29 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v854 : CC8.value h 854 = h 3 5 6 := CC8.value_turn h 3 5 6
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v1147]
      cases h 1 2 4 <;> cases h 4 7 11 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v854]
      cases h 3 5 6 <;> decide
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
