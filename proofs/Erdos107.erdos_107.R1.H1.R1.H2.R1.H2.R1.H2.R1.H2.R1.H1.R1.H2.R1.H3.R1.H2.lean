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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,true)],[(292,false),(1147,false)],[(292,false)],[(18,true)],[(854,false)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x436e1da01002fc32e1da01002f436a1da01002ec32a1da01002e43c03a61da01002dc3b83661da01002d43b03261da010030a20020a3002c43a02a61da01002bc398261d9601002b4390261d92010020bd002a8384261d8e01002fc261d0e010028c26190e01002902ec261d8a01001fc26190a01001f426190601002d4261d0201001e426188201003bc2a4c4201003b4254c4201003b026084201003a835884201003a0298842010039825884201003902188420100388294842010038025484201002f838430c84201002f02fc28c84201002e82f424c8420100307b00207c002d82e414c84201002d803fb6d41002d003b72d01002c803b72c41002c003b6e5c100188032ea541002b003b6e14101e00ba9850407002ea60c10029803b6dd410029003b6dcc101600ba9670405002ea594100600b876404011b0098764040000000f0580098762040580261d5810140098754040480261d18100000013c10096541040000005f0402ea4dc100f00965330403402594c4100b0076531040100261c98100000007c10098724040100194c9410000002fc10065323040440150c94101000c42150403802d0844100c00842130402801d08541008007421304018019084c1004006421104030000027c100432120401801884101004006210204000000af0440032102040000007f0400001bc1 0x401aa1f6ba963290401a91f4ba953290401a7134ba853290401a513aed753290401a3138ec753290401a1136eb7532904017f134cb7532904017d132b97532904017b130e87532904017912eb8753290401771f2cb653290401751f0ba653290401731eeb9653290401711ecd86532904016f1eab86532904016d1e80fef76532904016b1e60fce7653290401691e40fad7653290401671e20f8c7653290401651e00f6b7653290401631be0f4a7653290401f8fedb8190400ed1f6edb98190400ecdca98190401f2fedb7190401f0fedb2190401eeedb82190400e41a0ba982190401eaedb721904017cba972190400bcba872190401e4edb6219040176ba962190400b6ba86219040125b8652190401b3dca42190401b116eba942190401affe842190401adfe742190401abed742190401a9fc742190401a7ec742190401a5fb742190401a3eb742190401a1db7421904017fcb7421904017dba7421904017bb974219040179f874219040177e874219040175c874219040173b874219040171ba64219040084f8016e1280717654219040175fedb709040173fedb109040171edb8109040067123ba9810904016dedb71090400f20dc97680400f00db97680400ee0cb97680400ec0ca97680400eb0fe87680400e90ed87680400e70ec87680400e50dc87680400e30eb87680400e1) (cond (Nat.blt j 3) 0x1a93b62b0402b2a3b972a0402b0a3b872a0402aea3b962a0402b253b962a0402aaa3b862a0402aa93b862a0402a6a3b942a0402aa53b942a0402a2a3b642a0401e72a0a3b542a0402a42ff653a82b0402a22fd653a72b0402a053a972a04027a93a872a04027c53a962a04027693a862a04027853a942a04027293a642a04027453a642a0401b326e93a542a0402702eb653982b0402fb643982b04026c2e7653972b0402e0268659872a0402be267639872a0402bc266539872a0402ba2f1439872a04027e260659862a0402602bb653872b0402eb643872b04023c2b7653842b040101d85b000caf8008afc02372b21e8653742b0402e3742c81b0402e1742b81b0402ac653b71b04022d652b71b0402bb942b71b0402b9842b71b0402b7642b71b0402b5742981b04027b549871a040279629871a040277529871a0402ad642871b040278653870b040276653810b0402741aa653720b0402721a8653710b0401a8642710b0402a826e536210a04017f2a8fedb98904017dfecb98904017bedcb98904017afeda989040178feca989040176edca9890400c28c36e9da01005c88b89ebb6ea6241005c08b3b2ea6241005b88ab72ea6241009d3fb6e1e41009cbfb6e1241009c3fb6dd241009bbfb6e0a4100583b7260a410058b72a60a41009a3fb6dca41006ac99bb6e4ca41006a772a4ca41 (cond (Nat.blt j 4) 0x40437ba9c75b040379435a98b75b040433a9b875a040431a9b865a04047bdb9e84b040479db6e74b040477db5e74b0401a595da74a0401a395ca74a0401a185ca74a040423a96b84b040421a96b74b040361a86b74b0403fda95b74b04033da85b74b0404243f6659874a0403a6a3db82a0403a693db82a0403a2a3dc72a04037ec3d872a04037ea3db62a04037e93db62a040378c3da62a04037a93da62a040374c3d962a040374a3d962a040372a3d862a04037293d862a04036cc3d952a04036ac3d852a0402b136aa3d542a04036e953cb2b04036c3e7653cb2b0403f7743cb2b040367b63c82b0403662fb753c82b0403643bf653c82b0403ef643c82b04033aba3c72b04033aa93c72b04033c953c72b04033a853c72b0403383b3653c72b0403e3943c72b04032ea3cb72a04032e93cb72a04033053cb72a040328a3c972a040326a3c872a04032693c872a04032493ca62a040320a3c962a0402fea3c862a0402fe93c862a04032053c862a0402fa93c642a04023d2f893c542a0402f6365a93b82b0402f7a63b82b0402f6953b82b0402f42a9753b82b0402f236d653b82b04037d743b82b04027d339a98b72b040337a96b72b040335a95b72b0402e4333a93b72b0402e6a53b72b0402e4853b72b0402e233d653b72b04036da43b72b04036b643b72b040327a95b62b0402b6325 0x72772e281012bea772e281016d7b6ff1ec1016cfb6fe1ec1016c76e3b1ec1016bf6e7a1ec100ea96b7b6fddac100ea3b2fddac100e9bb67ddac100e93b27ddac100e8b2e7ddac100e814deea7ddac100dfbb63ddac100df3b23ddac100debae3ddac100de32e3ddac100ddbaa3ddac100ddb6ff9da8100dd32ff9da8100dcb23f9da8100dd2e3f1da8100dd36bedda81013d72fe1da8100dab72f9dac100da372b9dac100d9b7279dac100d915976e79dac100d8b2e79dac100d813d6ea79dac100cfb7239dac100cf14f76e39dac100ceb2e39dac100ce36a39dac100cdb2a39dac100ce14d76fb1da8100cdb67b1da8100cd2e7b1da8100ccb63b1da8100ccb73adda8100cc36badda8100cbb2badda8100cb367adda8100cab27adda8100ca363adda8100c9b23adda810129f73a1da81012953f76fa1da810128f2fa1da81012876ba1da81011ff2ba1da81011f6eba1da81011ef67a1da81011e727a1da81011dee7a1da8100bbb2e75dac100bb32a75dac100bb2a771da8100baaa371da8100bab2b6dda8100ba3276dda8100b9aa76dda8100b93236dda8100b8aa36dda8100b8b2369da81011872b61da81010ff2761da8100ae11a6ea71dac100ae2a72dda8100adaa32dda81010deeb21da81010d6e721da81010cea721da81010c50f6a6e1da810129f6fa1d68100de72635d6c1))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x432e54e013e91b45bda5b962a0403b0528061fd87219046846a46bf2b6d96810feba580432e596010ca5428072e761ec1a5b974a0403a85324af374347b834b1eb872190558c9011e53f8e98e9c3fadda014e822d43c37d377348ac7dc32550a01136c9db75a07276e16814a72f62f80ca853807276d9681cafeb8a043dee179d2c14b7011c0df534a22f32ed2e730d9522c32a596010ca930804784b9c02e1c8c15a137236c4a50ca9538040254c0812f41ea3b95a512a4fa0fdb858072bf6e281852b71b0432a14a0100fa1198dccdd094782e90fdb65804590c324cafdb9a05b3fafe872190403fa1d413614a800b9530047983f6d4e0100f850fcdb03f6dda014702bb0fdba5804af03f6e92012e10fdba68050ac3f6e8e010fca658043f290e010fca538043f2a4e01179ca6d74b051d41d8029909815a40f3566ed8721904ba3b6188641337cad865a04062bedbfe8b0404fddc9fe8b0404fedb9fe8b0404fdca9fe8b0404fbca9fd8b040621edbfc8b0404f1ed9fc8b0404efed9fb8b0404efc9fed8a0404f1a9fed8a0404efa9fec8a0404eda9fdc8a0404eba9feb8a0404e1e9fda8a0404e7ca9ed8b0404e45eddb9ec8b0404e3da9ec8b0404bddc9eb8b0404bfda9eb8b0404bdca9eb8b0404bba9edc8a0404b3d9ecb8a0404b3c9eda8a0404afd9eca8a0404b3ca9db8b0404ad 0x10a600db65404bb82a101d6c14e60428120fc4fa50a604281ed972190431508201c5d974a0405a442c0a219bb91c4329906010ca5308069ae5d2813e1972b81b0400676621e98ae06c107b2be07d1fc07e0feda5804036e9401001ac1b11a11901b8021c40c107a5a0162962b81b0436e59601010815dc194fc4ac419c1a01a51911801a82c41ad4e10d01b0aecb8f65b9d2c14350a96438058a0fdd6a5b864a0404ea4f03fc3fb5735d4d92b9148ec42d88c489403b6dc414ff00feb7504dbcda54c82dc4b5c63c1ab7c2eb6179d2c13f03ea00d865005f0600fed658050dc2cc188e0690b94293c2950420100edb610761b9d2c15fe00feb65057a656e19281428fe641090432e54a012b3cbfed9a07657992c1012ed2fd384fb1590fb4847f288d8b24c52706852f2740701c3f29da01dca721904e802948807d13bcd80ce82a03f8d62d17c402acf88ef124d0bd0ac29d6ca5d74b05c0ac00a5424045802a97cd484dc8ffc3fae4e012ab6265004b94b553e3e70fed768054803fb72a014770fedc98048b426150a01794949a81997f50ec3fb70e0100feca205946b4651e40f4cafed9a072a75d6c14b9cafeb9a042a429c2f56f8e9402a594814bd0a9542804fb032e996013202ceb09b02a54c20100a95300403b61c413fc3f80cba538041a3b61c42414ee3ead95e74b06e579d2c1277) (cond (Nat.blt j 8) 0x43f724e013a80fdc658049a57a89dd591c84398cbd7d8cc468f73ae1a810fa9658043ea50e010fa9538055b0c956e0ca40259098179aa5abc70fdca9804032a4c81dcaeb8b04fbc032a14813d68c3f7216015ac2ad3b300882a72d96812b74a4edcb71904047900feb85047a84a51c0fe832e19601edcb8790405645ed4754760b15b05280b50b30b22bf0b40aa00fecb6041e82d5e5fe57b4600f92ba5e7591b1198c983f0b98898f2256a1d2812f920900db743045992cf2a36dec10bd0ca86580424b54a50179d4f91bd1c17e55d90ec3d0ad57899a114610f72f5feb7409042a96a72575d2c10fc9538045808e03254c2014aca95d74b04f4622bc1fc4fd2b40a9671326243fb64e0148b8fb69c424132a862a71b0405355be4664670a24f92b00a50e3009542404b0e467227106c5aa56a06d2ed3b957e0985308043912972bfb62815e506c0ef3290188918918d6e83a803b661412290695a4155e8b9cec4ebc1a82f839d9b8c9c3803a83b528bfadc4241011810fd6dca956c9ab95a039a5aa1d281563feb7219049ac9a43fb6a60100c96540432590a011fe0b76fa5af95da64a055983fb656012f4220014990e10dd6bd9c92c01d03fb716010760725714e94e14bb23a16a078079ca9d74b054c04843fc4d58d8ff41e879d4d91981f0ded70087215043942988988b32a7a1ec122f (cond (Nat.blt j 9) 0x11652a35123ff3f93fb0fec65805bec5981f158d4fc7d8500b7415048143fb24e012f2579d2c1634013ec2842ee572dd2812e74fe45ac59b1cdc8eb7b05d0dc8658053bc04f756100cb93205dd8893cb71a0548f72fa1ec1dcbfe7b05b9d0b01e98af21b9d2c1c6eb84a050993f594ec0eb86580405bf4ee4ef6660630643ee0682b02c9c84067065383d82c989d1910f8fd371b9d2c106e0744270734fc13395cb64a0404eb5bc4ec0600613eb0652bb63a375214d85809cc56a333196b874a07b72e064116e0a96418054e5ea840e83fa01aa58fd6e13a139dc74f9c184aa58a8add8d8dc49bc2b4590db4037261412761ec0c1c45812f92e01c01f05b94ad4dd90fdca3804fe4053900fdcb4043f72ea0117c3ba013893856c98e565d83bd68f85b2b163036b52c13600cb95205cb568d42867002a595011b912512726f95c874a0656e1d2815223f300c87230419cf4b4066012ed6b08fd04523b76ba50c84bdea5b1cac10650616e1a9cb86a0618adc6c14bf3ee789a161b2018bd2e16a12dcc343f724a0100c972105cfdad8d3b738fc4ed4f2775f82a557272f0f433d62433f544e960ca9438048e8be8cd9090fc97a40329950112d496e16d0032a14014aa6b9c5db74a0550db8658043f714e0123feb8621904f9804ae57e6254ad0fdc76807b71c86410fdc95804e983f7252013ab 0x17780691e81430bb1bf0a10ae0bdedcb7290429d3c848dac5da44883015e1bbcbec2a8ef4ecc4883f82984855f9ac2e1b9d2c10fc76b1bc5a50ab003fae060127000b8211043bc3c41cc3e2a572cac177f019915c95c54147b5ad03674539064087e07adf26d3ad0ed015c1ba0021c84c16725370a27273b5dcbfe8b042c07fc6d01f0db01d9f019815b5b955b96e1bd58a1f946b07a5ac0fd4281bdd16745391f23b32fb3ef0f800feba40773faea810fea85804372a16013c372a56010dca9480403b2a1c12fe3ec67b524122095420804391dc801d080c176bec8621904467453b0feb86807ae1c8241003a81a82cf73fae28101ad94fd4f96a5b997e5ed85f4d2dba03fb2a60100ca9520598d7ad4a06c4f07e7a93a25ff0e7119fc480f912b078d2a82f4372a4e011e15337680601e40e557c2ad0fcc9eb85a042f079879c05393232ff00eb87505d0dca658042e772badec16f23b463f0fec858054b518cc8df7805342b82d78c2e9ee12a81db72dc864136f014c9ad837254e010fec9580548bb25c86414fb0dc965804be0cb03c86fc03a1c94100b8721042d403ae0881017eda894a94ac5c03fb1da016682c031d098107e7be00dcb75072f71d2810dc743804032d048100cb72204b46b7bb0e7edcb82907b72c86416b93eb67416907f0645601f92bb21c82412ee293e006774fe520)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x117123b23d2ed518e950b337f2bd4cabd5e406e75f40fe5d9ad806f0c03b2e1413a746557b23b0b163801da9b957cd588655ce5aad1808c51e8ca970fda9380559436a14e01376bfb2281dafcb8a04a36872701b817b500630fecb6805589001af17b1af9d8d78c1ace6a443922a0e372a491b85c74b0418002e1940101ae5aed7a5d818f403fb218100fec8404967f4342250be72567b0f03626ffc85e74b043d437214e017bb062982880261880114182442f2290e9b95c74b0436e54e0136bdbfec9a055909e806b25bf0dcb7680597559bb2dc86413715310dcb8580407336305bc256b42ad6cc18db0ee00dcb8404da8032e18c142b1ff443f25721928147723f9ec1edc8719057beeb2196816ee414cb6e74b0559007756284c0372e9810e500dcb94043b18d0ce49dcb9c0372a50100cb963055dc032a58c1a9c965a0402e594811721f10dcb6580436e996011d5f058002a54c815ee0dba53806eb2596810dcba3804552852aecb8719056e805a4dc87219048d0f8cddc3fb2ea01016842d17b1ca486242a72675691f67ee147ec8c9ce4f9f727a1ec10b807f2251794e05f14aa0dca638043fb28e0137601bd55f8c9588159458c7e82c098ca8d7a0557556f1ec0e112800eb873044988b8bb9ad773fae6811e9019b5bc95ecbf97942b5d1f66bd38a008742504182557156b56777a 0x49d08c036a596011ab060adf98b64de4dec8f05989bd1be5b21d281962cb1b0697659281edcb1090429508201872b10b044a8066d66c7e406700fecb504191ad03f5db98ccb81622f7700757fd60bf1700edc8704cac18b772d773060988dd17297bdfeb872907ee1c86411eaecafb8b044c69b21d281269721d281a5d874a04c26062062843a4a80eca958047c436550a010fed9e875a05a907e49813efb7204241a62c81b0407b6598936ba1d68112346a721d6814fa2a243895d874a04890063b7b25461687f24a01721392bf17c5f663f57e6ab2a00dca53806576dd281388850434daeb75a053d4b018d98ddeb9100fedc40403fb21412e51620e6fec82190549d08c03719501061fdbd5cd57e802dd09412b85355397e94770dc53080403714d011672b467400dca30048b99f43fb68e015e90eca5380508a972dd28100da6540436950a0101becdb01ac1fbfb2dca4157d006c8201895df5899be02941a01cd9402ddca17b43e0d0dcba5804372e9a0107e0a25b50673f72aa6e077200eb872051ca96e1d281a6b874a0403b2e1c126500a54220481622be161b5c874a04372e5601060843b4372d4e013a7ec9621905680066c66e5f90ab6fc5e1cba7219050c96b85d01bcbc10e3b21c864101b9d7dddb99ac1901d83b9cd5aac18a25ee5e85e40e630480f0c3fb2e60107442f461) (cond (Nat.blt j 13) 0x5aed8a98c02d42982cdb13e6ac1aa3fe5003b729410ad17f00dca32048f96f0bf8c808d88fc79c7b5bf4eb9b9dfc488418ad5782e601ae1adc182f060b82c828c2c1813b6a91a713f062981b46949ecf4791b75a3189f02aea77196812fc2fe234005430205be8ead2855d46f5d0ec42c1862cb1b0419406b2060a82b41f81a09d91d02aca1b257e0a16fb4da88b063fddd5a81a91a99aa8183a76d064a8bc4ee91d836a54e010da943805f947064b81bc8bc03659501062d91dc99c036a4c8156866824b7bd062a55c298ac42c14797d3a62cb1b040372140117552917601aa9aac2941809b91b8b132061e41d828c02dc84c11a95771776f26790cb96380418f576b12c67a1786a0060c1d8c192000fedc6048d46bd48f6a3adec17e7171ecafb7b0436a1960116e4e213c3b673523c26d26153e95dc74a05ba1b9298b1c6c1fdc71090406a16a07f807b0796e9060a1cec18f82bf06c7a9132060f1e8d9a070ae0a2060c372bb22c1060ddfc07921cb2c6c1325872b21b04186c1f33c5ac5f55ae1771d281403fb6160113833c137388a581342774b73a324067a67b0756e312c77d6622ef0734019819c1a0cad5b91a8037194812a406423d141939061f003590901d6e874a075badd2817e967b060b86b806757ed67607006232606130cd81fdaf849dde18f4ba81b8b28025949817a1 (cond (Nat.blt j 14) 0x12e94fc08b4224243210f43205be0018e77f27207746ff061dd3c5d064f09c121b10608056611242ec4c5d4606199ee15b4cf969c02a1940117518700c871504f53d53f5b10ecba5804bf43c10f0380dd03d000638dfb9dc1bf1bec1873643b2dda017b35680098650048acc37353f0a72e6064d8d16f56b33f0087651043cc390197e36017073d7391712f7061e1ca4813800b953204fe530fd0e4fec810904e9e58b206c153d0dc96380436d50a01174b5c974a0406f23c3b02f48d418620618018a3b9c875a053882c4ab62c81b0438d68c006199d8dbbcc064ac02e1948116353f33323e0dcb8680439daf8cd0591c73172d165272e1c4241429720060a803fb1d41fec7109041822b62c71b0441281272f8064a76bb2e6817200ecba38042e99d95e94f000c19220e046f3e766943516013101b95ad85b02064842fd9988a04fc4904c0f990d006e4060ec2f82bdcb02f01905adaedad4cc8226d53526e32922701b8818dae82f41e02b90d054321ec08a9911eb282d97b8b01b8818390bc0774330626af0ad0ba1651b44296b36b972a061a5df019393204250b1637631215a4fa515099d59c9e403b2a4011a607f183faa4e0126143527001afc18360b90744307dac1ad9c9c1866779064d8bf50883b2196011c2b58cd8b559443e53502635632750eca938041ef67aa1681176001832 0x41831062d9cfdcf91066bcc73007c0657f75ac066384e4197b4f0149a12b8df418a53230ae5e40fd0b02440d3d1bf02c4bd864fa061f5d17563c0db853804073d062d0182f73c07a0637f55aa0643c19ad30c847cb862190418a225cb42ad7843e82b47dc19e7064f04d819784ed00dcb86049912a8de57882dc616b5be0e0064bddf432f2d9ec85a053d58dd8017997eae0b1c6c14f706f0018ae737060a5cd81d1d7ef5a47890669c6061f4dd56f81973131464145ecbb82cc036a14811666a9061902ec032dc8c15f64d3d00733071065c0183c1418ed46bdaecb8a04bdc006091cc9cc58061e0196e067c4193877600964240419ae5b25b60be378468722cb872190400629818217a372e72f06c5418757e757c36d5b6446956065ac4a49809fc184780ea0182f519c04cc90c19ee064cc0299090112e061f95bccb8182646d73e32501e8418f47ff72d72c0629049c1a937e557a508f9f27d1be060b5266e1d557434bd54a0021d0841062dc1862065a04c0e955c42e4be0187236a5b338688b32a76c0db530804232b0608d0b11a95f9cec4d1ae15a8becf0bd3a2015af2e58864100ec873057950ac3ec07263b71fa0f32af00ec8220509c3fae560100c872104c91387fb1c86410018e97f472172206285cc89c8187f506cc18221d98df21ee95bc923337b5670af283f15a4036e5401))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x5af8a1a137d5be014d42e419b869ddc1a35773069064c4187c6e11f1176605a59ac187e7635e12bd0ccccd918c6576d8e810ac3e20a57b701de54cc2dc19b661dd41a33771067064bc187a6bf1ef1745859d9a436d8c20100ec877059a4684187a73f5bd1252b9573d9ec75a04a7600db6438040190c08108dd56d8d0ae6b61683bc6327b1374063c807e87747730b1066c1276f068b5dac1841929061d1ae47a5017db6c874a04187573a5b83b71e95b20ad064905b44f8186b4b27a30b9743805bc6db25d281743810b065cb206c112f01db5f88183e0639549c03b1d9010aa2dda01a26061bdcd1d91a5b23b11e3245d96b029c1c459c4e998018fe066a41922061b5ac87884e0dc198845ae36d6f0a5b964a0418642ea1630fe33cdaec65a044ac4f81f17f8021d941a23061b1cc5d8575af0f7063fc186a0a70ecb95804289aa84f003654c8162f0fed5380757b1928101d9018bc7650dd8019fe0619dcb1cf125aa2a63aa0f2063e0182b0fed8680509028419a013e063cd19418b43642a727a129168789f0cb01a2553f6c0060c418350a00697fb5b0065fc4f4df81a95066cd3d0926c4b248547a466204d9888300edc710548559d0dcaf40060cc18b876107e065f434784c19b13819ec065853c84ec726a4b04641345ec29cc819dfe56b8dfc187f0781777a1a9db85a04e9c0 (cond (Nat.blt j 17) 0x17818510688bf2d886410f80fffedc81907fb71c641065d83060c7b7f2ea811715fd0018b54da64193a71f8c19332c192966a0628c3b6a16015e925ee5ecc3aa1960122000ea87305de43b6a4e01a9db65a0508cc84183800eb87104cb41a271a50ed9538052b7b7f2e6815381f9063dc04018ac7ba7b9064c5300cb7640418ff00dcb63042b7f21c86414a4065b02a13bbb7f2e2810dcb848043b6a5601065858e61cb6c6c126e064ba10ac42c1003064a0fbc00c1a2b0030689800deb818f80020619c00c19310044ec0037f00020678401a20807a61200e40678c195e89df81a60074062a4193c5ec76e0629cba04d1bb07f018c5cc6c074370a55781423a75e87c381ba05e8fb98d98e9f9c2fc49807fa7a57a6063f4406477d1a00621724365771829038de841a3f062a1db41cd7acfa87f06bd794381cdc2a81937062f019e2064ec18a66eb1fb171061f93957e5ed9c95cc4ff40325c8c117c1370b3375daecb5a045905dc2d58dc07a37a20e0066fc185df81a3c77a070064e018a36e81f817d7c5c19c85bd0cd5d0b0c18e106295da97a0b901a6b069a41a6406989f9c41462bb3ea1db9101a73a3b96c74b0407a00be066f5f77c068e9de01b8193606285b987d85edd16e6701aa0628dda1798b894e8a246069a41a67069881a607e50db6108040190818100b641404f940190c001 0x10a6060d819280af060b59ecd18bc41e81aa0301e1fbc1dc1d999c1d5af4197c742b10b049dd9c019b03c3b72a601a62db1b043b724e0163b761001831060c02a818bf075069ec19a395e874a05ad4ef43fa54e01065bc193707000ea8710403ee1d41060913f81b41c98f9a994a803b69cc15ab0eda658040060a428c1dc5e5fec19321e20678fb6bee2c100284197f063b018742019bf53f062881b000000fc1069c58d12acda03aa5960153946b531483b72960163409ff1cc05a03f800608c197b060901f419761bc2a14f53661bf0ed965804e1b562e2bf7341b6962db1b04197d0018f1060841e819780774018e500cb86504e066d59941a620628018f636100ed87305d9018233fe4642747bafedcb89040372e1410eda538043b71da0100dc873044065994d40372dc41a5db74a04bfd1b4346a62f11ca40070061ac196e06d63c7b226f066b0187773c3391f60edc958051ad8b51a1c9c3b728e0101fd01ac9edf94cdc8cc006c7f2061b4390d8dfa800639018819e4068065a5fc81ac18b669b062c97941938068b19e4b00b762105db89528060f5443620506688032e1c416312c02e1c9810a755fc5cc0cc94064ec5b3b73e1ec10018d60689c03b21c412803b71cc101fa818d4cd5ad4f4288193632d061911c0ce9f8400622c5d98b9888186346f19f80ce54f02dc8b47e5cf00)) (cond (Nat.blt j 19) 0x1edfecaa042c89c800f2067c03bfb73eeac15ab4ff3f86fd0674f44f8001969067b818770f06bc0648d406794193b06b8da901b8192524ae5ac81c41906061b836a20ec9638050ed3c9bed08c19b642506a4265676a70bb5a56ef1000659c39418750ee2b706f6b0062064dd80643f51819a3069bdd7aa1e86a4067c1f06385cb74a041a819b4edafb7b040067a41872061c43ac19e0065e9488ffc03fb614132c067f8cb42fc89019ec001867060a5080ffc0061bc2fc3a0186e6b467c0666a83019335419b50a006aa5bd803fb71412660c20a855fac29800bd06790186d0e6066cdbc8ca0ca5bd1306a9c2a82d02bc2b018647bc67e6be0c182a132102e051800bc0678c186c0e56b1679063066c9bc4c9cca1bcd206a99a9512e10a97e10ae0abb72c10b059f3fb7042410609e18b706c10c18606ba0ed8658044b42cc0061983804e21cb706c10b100ed872040066ec18640618c2f41ab006498192807300cba6505c1f06a8066d429c1aad6934bf2fe4282ff66e1c196b1fb872b71b047d419fb066f5a0b0602903b61d201a6d874a04e0608418a20c4c42aff2dc42410019300b72a067960b3599ddb40064bc2d9a882841aa7060d0807a089fd9e1730ef5fd81f9007d48196b140060ec0372dcc1fcb721904abdebc0064ac2c82a49ed9d1318800dca7305db5ad59ac3b7216010019ad (cond (Nat.blt j 20) 0x15ef0818ad1ad5f30b60e80b85e70b9001a32062e84d0197f694fd7b8b3fc520268078522063eca0c4068d8256b12906b077004c41a31062e419ac133062e8197e64fed48418fa0772674ff294f97b4900b72150402dc40c1068ccbdc18af428082c8be819fe07a2a00fd5a90fe6352f6067d00068b819a7130062dc18ae1c197b58fe13f02c82f438d789f89b9803721c417e9fb862190618b6c6c15a506d0f9ed8fb7b049ec19f3004a418b212b2f12a10c9e818a90f74225a362f067b8bc03e18957a42b01e02f9ed40068a04a8197540fc93d94d41b819370818a20be0c192b5e40018af129536560069955cc00689818af068944984804941a6e1285e8067ac19ab068a0197338fc13d02a88f01b019fd009543004bb53d436e50e013f02eb062dc192700b87030418e63fc3f42802619001069fc02a59101062e02a5082012c3b91a15e95e03bd7d803ee18c15fb00fc867056fbf19082410a00edc648042c4037218417b70018a30fc5bc066fc1aeb066f475ba07d0af5ae7b6200062843c818a20fa067e419f80f80fb06599b9d7b418fc301aea067ec197e064a019205bb066f0185fddfc5ca419be061e418733f25f33ea28d9d6ac84e71f10ea9538053a0036a58c11eb5e50e595db64a0590edc2c1069bae1b1d2c15b40770a95a87b0c86d74b0400f10f47ea7f00be4200bd0e4 0x400c2204a400c1904403b001c6cc4d001ca2ab0070760ea1b6cac100606b17500949dc00201a2637600841d800206ac1a30009106a82fc02520ed930804024192e069b8024192c64dc0020192b068c0025000b821304025f7a20080601a1fed952904025c7ab0087418720074919401c18402e18941007703654c2010056969c0119565004391b40101afc004063b000c18f100206e900212106067a891710874418f7068815f92e8ced5f03ccce98ac3c8f8588cac8dd400819b900306d8800d7147900085ad3d0009df000818f2069900081aa6001ab406acc59ca063c05a49065b0196a065c019e676f00b98230402ea08c1063c818b5062853b89ed090193a068e83918a69b6dd281003065f00141b6800513c4a600806bd402441bb008106dc020192a00706ba40181aea00506bac0101af60065213040081b7f004d834bf062d018a600862130419e0001a34136062f019a107a70ff94882064dd6803a95b40068cc18bb1353019a06cff54842dc9a55801a71)))))

theorem ok : empty (outer blk 21 700 22 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 21 700 22 CC8.ok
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
