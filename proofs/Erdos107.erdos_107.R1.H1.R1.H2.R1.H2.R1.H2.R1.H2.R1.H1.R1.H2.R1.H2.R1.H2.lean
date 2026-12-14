import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,true)],[(292,false),(1147,false)],[(292,true)],[(1385,false)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013d0a5421804013e0a9321804013c098321804013a0a7321804013809732180401360a632180401340c532180401320a53218040130075321804012e065321804012c084321804012a07432180401280643218040126054321804012107421080400ff05421080400ff00fedb50400fd00edcb40400fb00edcb10400f900edb9704030032ea441003d403b6e1c1003cc03b6e141003c403b6e0c100400ba985040000005f0402ea60c10029403261c0101200d98600404002e6180101600d8760040500321d80101200b87620404002e1d80100e00a87600400c1c000cf00206000907200987640400c18c011e00306b00328009d00000003c106a009876204006b00c9651040069009865204006700976520400a700edb450400a500edb430400a000cb74504007e00cb74304007c00b974704007a00b974204007800b87470402c02619081001d002dd9041007009764204007000b754104070029950c101a34025951410182c025950c101600865410405001d9504100000007c1009873204000000af0402594cc101e00b74330402801950d4101a00b74270406002dd094101600b7423040000004f04019504c10120074212040400150850100e0054212040300150840100d00632140402c014c850100900532100401c00c8408100000027c1000008f040000007f0400001bc1 (cond (Nat.blt j 2) 0x1009c7fb6c8641009bfb6e086410038c68aea60864100682ea5c8641009a7fb6e0241002f099fb6e60241002ef72a602410098ffb6d0241002dc5daea610241008fffb6cc241002cc5caea60c241008efb6d0c241008e7fb6c8241008dfb6e08241002ac5aaea608241005a2ea5c8241008c7b6d0824100592ea50824100286ea108241008a3add082410089b2dd08241007c85d9d950824100897b6cc8241001e44e2ea604241007fb2dd04241007a85b9d9504241007f7b6cc4241007efb6c84241001bea6084241005a03b65da01005983f25da01005903725da01005883ae5da010058036e5da01004f832e5da01004f03ea5da01004e836a5da01004e032a5da01004dc3fa1da01004d43f61da01004cc3721da01004c43ee1da01004bc3ae1da01004b436e1da01004ac32e1da01004a436a1da010049c32a1da01004945b83e61da010048c5b03661da01004845a83261da010030bf0020e0003f45982a61da01003ec590261d8e0100588261d4e01003dc580261d8a01004f8261d4a01003cc4f0261d8601004e8261d4601004e0261cc601004d8261c8601005dc36d08601005d432d08601005cc32508601005c42a508601005bc2e108601005b42a108601005ac26108601005a431d086010059c29d086010059425d086010058c319086010058429908601004fc31508601 0x100da4b9bb619524100d9cb93b219524100d94b8bae19524100d8cb836e19524100d84afb2e1952410022b900cf8aec79eea19524100cf0b832dd9524100dbffb6e0e41006ffb7260e4100780dafb6e60e41006ffb6a60e41006f772a60e41006ec9ebaea60e41006e49e32ea60e4100d87fb6d0e41006d49d2ea610e4100cebb2dd0e41009c2ea5d0e41006b6ea1d0e4100baf2e550e4100ba49aaea550e4100a86e5d50e41009fee1d50e4100beb71950e4100be369950e4100bdae9950e4100bd0b9f65950e4100bc8b9725950e4100bc09b6e1950e4100bb89cadd950e4100c87fb6e0a41005c7b7260a41005c8bf7b6e60a41005c7b6a60a41005bf72a60a41005b48b3aea60a4100bd7b6e1ca410059eea1d4a4100bc7fb6d0a4100bbfb6e50a410088b2ea50a4100bafb6e10a41004fc7faea610a4100b93fadd0a4100b88b97b6dd0a4100b83b2dd0a41007daea5d0a41004ceea1d0a41009c7b2550a41009bf2e550a41009b47baea550a41008972dd50a410088ee1d50a41009fb71950a41009f09bee5950a4100abffb6cca410078b2ea4ca4100aafb6e0ca41003fc6faea60ca41006f2ea5cca41003e6ea1cca4100a8fb6d0ca41006daea50ca41003ceea10ca41009ebadd0ca41009e32dd0ca41009e7fb6e0641003a7b7260641009808cf25950641008f86eee1950641)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1658321a0404ab748321a0404733f7654721b0403f5653721b0403f3657431a0404a03f1657421a04047e2f8637421a04047c537421a04047a527421a04047b3e9657321a040475742b80b040434659820a04043f3bc654820b0402f2617420a0402f0617320a0402e346efedb9890402e1fecb9890402bfedcb9890402befeda9890402bcedca9890400c3c436e9da0100ae0ddd18bb6ea624100ad8dd772ea6241010fbfb6e124100ab3fb66124100ab3fb26124100aabb726124100aad0dbb6e6124100aa7b2e6124100a9f72e6124100a9bf6a6124100a93b6a6124100a8bb2a6124100a8372a61241009f8cf7aea61241009f0cef2ea6124101085093fb6dd24100ffffb2dd24100ff7b72dd24100ffbb6e5d24100cc7eea5d24100cbfaea5d24100cb72ea5d24100fdbb6e1d24100d84fd3fb6d924100cfffb2d924100cf7b72d924100ce8fbbfb6d524100ce3fb2d524100cdbb72d524100df3b725524100cb4f9bb6e1524100caf72e1524100ca48e0bdeea61524100cbbb71d524100cb0efbb6dd524100cabb2dd524100ca3b65d524100c9bb25d524100c932e5d524100c88ba6ea5d524100c83b61d524100bfbee1d524100bf3ae1d524100beb2e1d524100be07faea1d524100dcfb719524100dc4e9bb6d9524100dbcd8bb259524100db4d837259524100daccf8ad6ea595241 0x157e659874a04042ed98ec3b040432a98db3b040430a98cb3b0405a3654cb3b04042ca98c43b0404e9a97b83b04016fa75b83b04057b654b83b0404244e3a98b43b0404e1a97b43b0403fea87b43b0404bda95b43b040564965b43b0404ec865b43b0404b7a9b853a04013da7b843a04056953c654983b04056753a654973b040535538659873a040536659843a040534659743a040574db4eb2b04056fb74e82b0403e2c98db2b040539654db2b040537654cb2b040567b74c82b040565b74c32b04047ba97b82b040479a94b82b0400ffa74b82b04052b654b82b040473a93b82b0400f9a73b82b040537743b82b04046da97b42b0403aaa87b42b040469a95b42b040467a93b42b040465a94b32b0404f94ec654982b0404ea653982b0404f54e8654972b0404e6653972b04046e653842b0404ef46c654832b040471653742b0404fdb74c21b0404fb743b81b040431a97b31b04042fa94b21b0404f687b421a0404f4a6b421a0404f296b421a0404f086b421a0404ee37076b421a0404ec95b421a0404ea85b421a0404e875b421a0404e683b421a0404e473b421a0404e253b421a0404ad4a0654981b04047e653981b04047c659731a04047a659821a0404b8639421a0404b6539421a0403fe653821b0404b2758421a0404b03fa658421a0404ae738421a0404ac538421a0404ad3f4) (cond (Nat.blt j 6) 0x40568da9ec8b040562dc9eb8b040564da9eb8b040562ca9eb8b04053ad9ecb8a04053ea9ecb8a04053cca9db8b04053aa9dcb8a0405f7ba9c87b040632dce876a040630cad876a04062ebac876a04067896cb85a04067696c875a0405eba9b875a04067296b875a0406b2edbf84b0404fe98fdc4a0406aedb9ec4b0406acdb8ec4b0404fad98ec4b0406a56a8db7ec4b0404f6d98eb4b0404f6c98eb4b0406a2db9e84b04067d6a0db7e84b04067bcb7e84b040239ba7e84b0405e767adb6e84b0404eea98dc4b040661a65dc4b0404e6c98db4b0404e8a98db4b0400b1a87db4b040622a95db4b0405baa75db4b0405b8975db4b040633c65db4b040631a65db4b04062f622965db4b04062d5aa865db4b04062bc65d84b040629a65d84b0406275fa965d84b040625c65d74b040623a65d74b0404a698dcb4a0405ff65dcb4a0405fd65da94a0405fb65da84a0404a4a98cb4b0405e0a95cb4b040578a75cb4b040576975cb4b0405f1a65cb4b0405ef5e2965cb4b0405ed571765cb4b0405ebb65c94b0401bbba7c84b0405b0b95c84b040568b75c84b0405e3a65c84b0405e15b4965c84b0405bf65cb94a0405bd65ca94a0405bb65cb84a040523a97b84b0405a0521a95b84b0405381a7a75b84b040536975b84b0405b1a65b84b0405af5a2965b84b0405ad65a974a04057b5ab 0x147a1bfa65b42b059ffae10ca415720c65318048a84b803793a71256340ca9758041a41e001bf06fed87439048070675667631004320704dcc4a55896d87c402fa5f95fd06f06d0c65108051b04ec4cf1b61d681675ed84329053d8010c80c11fb61cca41007532104194c8201a65b43b047f03fae9a0136b017d47e1100fc46c5aad3f91b0fe4fddd8d9b02ac1dd6a9e315f0ef72bfae28127c0975218056e91f12c17a18a0bc725f6d2c153d4eb1ea1e43d7c5000cacfe8fb5ad86b403f6e88100fdba40403fae9810fda86805400feca00506715a100ca9640432a5860157900986120480fdb868072bf6e28143e2715ae63e0f34e05321bf1b95e63b94a45bc14b94400688ec3b61d0a415ba2e3065310804c5d0828100bf05f8a3e63686a05a5311e4e817dcaf0d805c080fdb9680772e10a41a6b875a065add46812a600bdc414cbc1cd10635ec3e146e67b1731d1d02e4adffa1082412432994601281e56e0e9402f43b61760fdba68043f2a5a0132a06e5e76613bc46967616e0fdb768043f29960146d0742b03a000d874504299442015b1ed842090545d08281015fb727fa2c1015ff2e7fa2c1015fb2a7fa2c101c9bb6ff22c1015d3b67ee2c1015d3727ee2c1015daa7fb6281015d2a7fb2281015caa7f72281015b327fae281015baa7fae281015b32a7b62c1015a5bd36e7b22c1))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x1759843a0550730745d86402691440b90a173419cb0fa419d1dc5ad1ed9c1dac1a072b70ee23f0c98c3e03cc1e002a5d4c166152f1202fa36c72707901dd099d29cf8dca83fb726010fedca8042d41f43fb71a013e406247666b0087423043a08fc3fae5a0172923876453d00db764041817d9f9801d509c172b46e63d0fedc5804036e98010600cba658042ac3fb69a017d4952dc180bb89f9bedaedbdc1871769d28157e007432107b69cca417c181bb13066064486e4afd8432907add4ca411c29d4c601ed9752905e7c29cc4201c6d973a05ce608681014b31b6dd681224c6d975a07b65d0a4100b97500656e10e810a974380432a54e01ca9d87b0400674114806ba00d84250714f60ac14c69403194d814018ce34042122346337f0736dbb9c943fadda016d47a75b74fd0a2eb87429072b6dda810673c29832e98e0106d00a96320539d1e7ae9d0a412af23f6bc6b8eb72109054fd969d0e810ca743805900c653404c55082810c63108058e60868163a721a07b6084241ca7d82b0402600a10ca6538041ecc954a08cdab14d08ed3c124b80a92a32f56b0fe821090403ed1ef6287c76ba3310985318053141f900a02346616a10a6531804c3a5eb8532905ac6db85a041c4ed403e8683fae1a016b439888cad898cb4c9d9819880261d4010ea3c1c83f1946010c652180403f29901153 (cond (Nat.blt j 9) 0x100ed985043fb61a012c3fb65a0123f6ec00db960057f59bcbd8be9c8c58458804ff4bd061adc90ff53f5cc95811d51b48ac7eddd1ae05b0032e59815fb4ea2f20cb651805d993dd177025b916a04875b43b04ff83bc3ec4f448c3ca14ed0ac15c4f5bf8494bc446e601f9c184186a12c3fa79bcd3c21d6d0ac16e4572bfb62810e14e60e20973108071b61ce813e6013d5f88ad5c06195ab938449cfd44bd77286344b1dcb8749072ffb628118025d4c8159bac2a4f91d4a102c150bbc1d0a076463c6da93a042e82e4c65482812ccec03f02c04ed6a62e17363eb1271374b972062c060a4bcc3e8b94ef5cca102c106f0ca951804025cc48106f00975120432a4c60143ac6da95a043b44e9464c8281feb420904ccc06f742e7370e3243af1b6e56811ad0ed07a95b873a04076442175c783d403f72d810f00b876b07e4b24ae6a767d1a247c60f80ef83298c60112915bc94810dd0d47adcd03b59e16f29ae14e814aa0eb3b0731097531805d4e10ac101ea0fdd39ceedbc9bd1ce001d508c15710ff27626c274659cc3a1d85587ae9d0e411bd7302c6159d04c7a1d4ca410fca76805cab29f612c12be7c06ee2670a9753804ed95ac3f4a537420a04aecacc3194c2010f36f90640f4ed97329042a5cc6010003a109417357fe2640a7521805593ae5d4a41618fc4883d7fa10ca4107c2ab 0x4d8448801d4c981779007653105981da8021d09410fc7371eb0ca9638055a59d82982b0384f57f56b134060e5990cc43fb5da017fb06d73f22e1c842411640a5198e5d4681639721a061d6c86c1c97db2b05bf00336b87420905fd04b84fcaec2835d3acac120700186057300fecb6055c03fb25a010b87ee7aa7a84710732dda959dcf0672a1be53d32307a0097534042d0325d4e0106006153d1a273237b6befeb2109044dc4e01e01e61cec86c1001839007543505f99d917c8894f7f86200b853932132322d0ca753805be43fb29a01ca7e84b042e804695d7b9680885eb0da5fd9fd18f17f1f8803fae14133432215ee42d94c601164753982b054f8a9019403b610c10630af01cf45060f55ecd91ef47f1fbddec667d5f91ddfd181de4da85a8a8b29b612c10acca9d84b045986a891b358b281f0d3802e108413993a301ce55dcd81ee5ddf72a5d2411f7678007642105de50e9dcf29f6d2c1ca9db4b049cb29b6d2c10ca7518044dc4f868996a5ce811aa3596a50e81008420305cc6602c1432980b059f0329cc60130dd805314335e842f76a7ba6ea17e513f55d8b8d57a8feb84290402e108c15296f230afeb4329058af25fad2c12650c97518044ac4c8cc8cd0014c4081b87310906e10c82410c973180545cc8281620016f402e10cc12f928cb5db84909944b05dc4bc4d006f3)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x446a5077743982b0549ceec3299420100eedd0e082c17b313063f3e64bc2200054100054650c281741820b05bd8025d04811803b53f725bb18b9de0021cc8414ea4e87ad12a4781fa5e012c009741005465082810ec0ca941805185db003b05ae07367b874b32b06e1d0ca412a8061a5e9d8fd8e4fc8fc31536cec11236e66e47680098512053c9460c82811f100ea81b45a018610818ef6752a47a36a90e53f46e71e932200ea459c18600084321048a1e95a8debdeaf72e0ca4122c0a23b508798c9c5e05c1d00e98183d2262a816467d3ee3f01ee6a5009742304c95dfb72a50a4166b438060c4ad74e82b046d129c8b47a46a42b9087729d0a41dcb8209042a90e608281517430a04037e13c06aed74209042a5d0a0c2c17a13227277256ff1bb3be430060dc1829422c5d743a04037a4f6064a00150c40134b1a28753109061d0c4241063ba7420904a80369d0e0119db85b0036a5c4147c725d97310904025d0c010ca943804066b6eb24c16600dbc192500543200401d4c4c1006531305da599c4a85d971747732ec13d1f113575b843a04036a061dde856a99944a001d50dc12c96e4630263ca9db7b04fe8183563d00db877044f43d0182633d269009742505d0a602c133d00a753405b12f174721980b045b0036e5c0133c12f16416513c16f16d13116c13001de0186e5a1 0x40429669063b07ac7987907946a43ddca818340818f61723232b6010a16a02fdc85c8d9a8aa0192432a0ed7431dcd4eb87e419c18e70f507f0fb753b21b040064b90999987906066e8773d46806385efdd0a042c10f10a91310a806291f88182c5250a52354ab3ad0b61ea7fe0e9da9eb7b054ab176a52817b400192a4221e00086427056066d40218c841737462062eca80c89bec38c20734a60609de0a06003ff63f509fcc843895fcd062f81d819b51df988b12cc8bc51f50c974380501f6c97d82b042b438548c3951e438fee0842417fd00fec18ba1b96fa0b67f47762f50b96f0db8210904fd11e07f08847d003f91c18b82fb523753821b048a069c46f77f16bf2f2a9c653a0488978402a58c0127c1f8018d4fd47ac71ed0a50b922019e81195f7ba874b21b052e8bf871eb00fcc2d9c89be9295df9d99ad918dae8021c84c10db963805fa87a1bc18e5d068143a009743205917e07f539410a054dc842814b37b200fb09b0bb9b9c2bc6a867a56f34a847e6f972377773f6b342e7e51e36eb009853004343522a1f3531820b047d003e9062914d5019c0c543080447ef2403e72672e96e20aa1a506298186606e06a005420405d5dfb451c3f08b13e9bf50a018a10543108051add0e086c1dcb8219040673368061f7b5d0ca4100f80994ed0021d0d412c187a6119597dcc6082c1) (cond (Nat.blt j 13) 0x107c062bdcb4193f6685e80a96318058bcedc197b710ca4100ca962051865b2dce81a97c43b05f57d064b21ced0ac1063940066b92855217228068c418f6061e818763633656e5edc874904197e75a83b71d0e41dc7e84b040371d1410c752180419330818ef063ad8910b81c1a6018a33a41e40018745f5062061c0cfcf0fdcba8057c0186d416e018f33d191189832b36aedc974904232c062e86b9aad1c418a006d01b916d8ca5dbc18715f20dca7680418eeedc420907ae1082412fe00c8421069f2e128146b061b8032e08c11ff0a97518056cc69ca952dd2e7a1cc4241e843209046a06a65cee0ac10030639018e662763542f063801862edc842904cc007661003f72d010fdcb7804bddae00468543f7196010fdc6380419eb067b56f3b72d0a41060e108d0843f71da010fdc9680403258c81edc742905ea9c89ad18e4cc54fd3cd28c98419f30648018fc061a032548601515edcb809050cd3955721b80b05699971d0e81233063c12dc0254c8411244be1bb72a5e410fdca6804fd29b1d0e8126d0a6310804984042522e1b04b3539721a04c65082812b600196243472f066e59b0cd0031d94410659ba1d082410fdc758043f72560100dcb7605bc1a88bfd6953851c48bc03ae1dc10608418ed063a41835233771edcb84907b72e0a41428974b82b0432e58e012204744a42230f2 0x10dcba6805042506b064a1100da964041ec36994601ecb420907b2d0ca41372539066b8238192e73b53b064f819686673a73a603b21d4a41ec8732904193b06595990e90e8c0064e1d8548401d90c4106085ffcc832e1d0a411eb064a81928569131dcaeb8b043fb2e2010dc943805e7f93f01f41aa772de8100dcb84043f6a5a01063e36bfb22815407374f70b34b34b11e700dc9640437258e010fa653804ca180dc65380403ea59013ba1c0190c5810ba069e8c55042812f9b87410905fc94e5d06810dc95380404ec5f20fdc94eb2b043e06fbb72c8641066a54f806654e972900ba971041a293819e8063bc18ed7bd4e44ba065841a6f069b5f8c02e509c137500db975076ffb22810f5ec8742904f88c7e13b72ffa2c13ff72e024107e3c02e6084156753b53f62957352b2e80668372ba1ec10a30dca9680469f2a7a1ec11b64782f200a653404b982980063b52f003fb700100dc98504ea9b06f7203b8066f03fb2ea012018e013b2e10a410dcb768052a5ed01930012d8da82abf72e0a414a753b064b82e3fa1d0a41dc9e87b0404b2370067dfee1d0a41feb874904032e1041064a2a5f2d2c167400dca940773faea810028c18419247d22dadd1f5cc01fc1962062c84063f86f419d19c1a4ded35cba45f53cd7b4193e32c007532304cb3ae1cca41063b006e870f78192147a)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x1065b0182e4211225ff302dc1aaa0c19e46ad214bc02e109810b40640675663a00b03751350018661e7061a0036dd981edc9429043fb2da010db65380549c0067e419bd6a65280ae0dcba5805d4a7a53b82b054f8fb402994d8137712c36c01eb819f50a85490659c1837538064dd0901969148c81a6210ce06064bc18ab66006bd0bd8eb4fd8193b6bc0ec6b80ae064d44e25d6e0ac10f4066e0bb8bc9a8cf88dd4f8e9b25d6813e92382390018a45e50a9134014f819f1062a54a01af00f330bc8193d3a907b6c0067c325fa12c1764102a5d4a012e8066c8e999f4d3bc36f2ec5353bd24f913f41e53014e8192f064c41831069fc6b49b0cc035a214ce9c42a4360649c3dbb25d0a414f522900febb210ca413752735214273ff227064909a89ac0069ec19e90819234267680e2065cc196f3a16780ae3b7065e4ee00535069e899c021d09c17ff064a4fd83ec84209042fd3f4fec88cabc99c077e06794192b6ac0bc0649cfd019290c3b80372e18142d064c1d94196e37c380068f419e32b706b813b13993a0880b90af4ded9cbb25cca413b02e03b101db94b81d01cc18fb066069cc684980e0669d9b1bd9bd01d81dc40ea4ea0a11fe641c0988371946010a226007e2a965cb43a04f064ddd895881965065bd9b8eb8eb40068e1aa5dac19a46f30737372b206aecdf59a40372e981 (cond (Nat.blt j 16) 0x17ef066d83d5dbdcdc197c7690f706cec19f429fad3adedc2e908428c95e1068d0716bedcb409058e0bd819b9067bc19e7fdca84905a8dbbc3bdd84a969b2dd6813e043d5f265cb83a044aa0cad02c12e401fa5d8419f253b07e0eb0feedca84904c9019b37be5be0678419eb6ea42a42901f9dcfc28cae94e43f03a40066e96981a61068f41863060fd7a09d802e60cc1062f018227f86b90ed065c82c01828ec97439041e03b819fd5acedcb83907b72cca41066a47d005a1061e03dc39c1d019764614637e3069f41a01aa1066a019a6061d818cddd55e906b56b2711dbdc2fc3b4197433717706b895e403a1d1410656be943b82b043725d60147edc9e84b041c597250e81015ec1b8197043d061c8f5e306556526b00c8745043801841a7a06685c370065fc186f5760e41c8065ac183d62e068a460c19f16b853c0e2581c92f296e5ce8157332f12b42a42d06599e841ac4a4acc0065dc18755ee5f60e0edc820904df51edb842e994201001a02edc069d4197c5cdac196a437061b095bd7c197a061a95c4372e5a01b97c84b041964060d82f54e54f498c18e4063f19dc9fc6061b9b061c0a0db750804b0db651805d6608281b6c975a0400658d0c1853823e067954c02d81992c15a0c90ffd089084193b0fe776001802cd4069b419743cd8c19720618958c196242f408f510698c193a 0x1539079077001b247fc5fe060f9c501a717a6067acef1cf85e1d06eb9e069bdd81cc01a37060d01a290689d24d6c116fa241a250cb85380573657f1fecb409051b81b25f2d4e81852b40b04182600dc9620419f03aa3397ab317520a05ff8ef47869b65ce81001afc060d97d9fd01a697a072800985320436e54e013b2736068b419e573416e7ae065cd306e901a6348afecb8490418271e70ecba680419f77ec526375518c06ec1fc1a753fb7fc2d192e5710ac1b93c42b04d80d8836e4c601001af45ee060b81a61301a3f3ac7300689c1824067e7fb2a12410eca968055f819f56fe7a672c068ecb00fedc40469c032d08c1fecb4290438437fd067b9f8d3f4db3fb1082411b13f10018274bfdaecb8a043faa5a0100feda40400608df8578c1ae91391297818c021508c13a0068d41a33068c5bc01b7272277c0985218044ec4a5db4f06e15c8dbce5add4e8196b853a05f8fb2e14a411284ba6ae066d42d005bd7bb7fd068c1ddc495da41a985670b95f7069c17bc1a62765066a8decfc10f860b872b318420a042a58420196b831a0418efecb83290419be0a80af01fe16e01a2b7720b07640653766f81326a8963b42b04bf44841a620dcb85805eea9add4e81ecb874904ce538007f37b16f312d0f97a37a91a714a8c032e580156e4b896cb53a045b7b72d0e416ac5ea3e30698cbd80)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x41aff068ec1a3706d47d5c032ea18107723d07d07807e416c5fed6dc03b710c11e30feda58050b019a4671b85c43b041aeb1cca01be26ac7206a04b3975b43b041af40f24f6a5db93a06e5710ec1b97c43b0436e5460106ba8ee4ed93d0ef01e81c80060f998018a006acdfe81bd1cdfa81a31066fc1af34e1474532840b05b060a419744e576b3e4007531004f88186a061a0fbc3b2e5a010c1d819ec973c42b05ca1eb0288063b061ecfe5ea4280284288063a061e81aad7f407806aa4706806900cb84505c062e81aee3f706f941a7e767068c0713206194de44ccef55bffb10ca4100cb433052901aea4b83bc4bdb87c42b06e1f10ec106e069e12dc0061d0306be54a94c0dd0036a5881001b38060c18c818723f006ef81a77068e418fd551941c41be206a8c1aa507049706a261cad02c16bb068f0194198ea9cb85a042a548601101ae24b04631f42daf4fd1f841a260da931805ad8c65c828100182a06ccd8b1ce81a81881a3300fecb5045f0e43e2d0063fecb43904700b86550773ae1a810fc6f00cb851804021d440163806aacf901bb2069ac18f1069e59b01f06941f41aaf36063a4b7067f69b6e16817b73ea00182263606aa402e14d413696f706ad81ab40985108059a0d9c1e46841a6333c018841a74062881ab67de9d77a972f069c8efc03fb71815bcdcec96a0470f333f 0x157ea5cb73a055bea5f612c1243abb2ffa2c1fecb82907fb2e02416b546f731b80b0773ae5a81dcbe84b0519c6a86ac9a50cae02c13ef003c82a81a6d06cd41ac19ab6fc6fa0ea06aee972e1281feb873904fa4faa10ac82c15a14623ebfecb209041a7d973cb2b040060b018ee6ae061b0187c1a51f81f006ec01bae77e00cb86504c803956a5bdc8801aa4001ae36ac0633b8068ddd801b3b068fcc06ad40210814106689bccdb43a41b700e5063d4c06eb4d6a71f506ac04e01a6206de01b2406c894f59f41aa21021c6001b6506d85bb32e5d0e41063f81a7a00399a898a86811b59a95dbfb21024101a981b6b741a39181aaf0e0063c01ba81f0068f5f906814dc53bc008d72e5d4e41069d55c05b9766a43a0db75180578c006af5a88182006d9d9068d402a1d14106aa82ec18eb06e8c7ac1a387bfcb842090402e1d14106a901b6c53162100a65120436e9460152e0ea651805880ef01c2806bd59b82a5c86013a006be0e9c1a246771280b9282d369bb12c1d97ec4b056c53a5d973a06976dce8110ec48aadcf20ac10699ffb20824156103210c82411210699019ec5a53a1200242c0032108c1b97c42b069bb21281069803dc03fb21410679cded0916b96b036dcc601a5b943a06dcf10ac13793a5019a81868062a81aa10a80a042806af41abb06ae5de019e9063ac18247f47f2) (cond (Nat.blt j 20) 0x4193d4e200da960057a90f01af35f2066872e10ca4106ec8006cbc193a6fa138130062e0b06c84406ed41bb1066ddcf019a90668499002a60cc106ce81b24feca839044b5bf85dcda81b7120197d066ac1aef4bd065bc06f7064dc4d44b43b5cf4806bf819979c2b81c3c42912f6b30ff06fbd0d81ae4067b9cfc1a3806a53f36a07776106c88a1fa23926a06bb97a52f19e47974cb2b07b72c8241fecb2190610ec82c1843b21b04dd0182e5a300182f5a45a2001b2412e061901ae30a70679dce03f965c66e816c73206ead299dd98d9ce8b6e22e62a0060b968d68406ef0a612d06a881bc1afa0640618c1ae2301b680c9081af60fd6e76e127f001b25064b81b2f12c0e47343b0124750cd6f87c43941abb2302616a627e001b2812b062eca060ad0c4fc81b68062ac29048c1ba806e9819aa6fdfec6439048dbfb2e0e410ec651805bc9aebb72cc241842b30b0406e70649c495c062d44060950ac192106d802f41f81a7a06706bc9cb43f45081aee070b163f91ea0ff069d88a48e99841abe4ac5b900490183a06ae41c2707d066f5cb83d0c35ae1b811f05a01abd4a93f14abda9e84b0406e43b0060b01aeb30006bf81923121616060dc1ab60b9062841e8fbc1a6e77706dc819ba72b0f9b97420907fae5d2413e67ff06cf95ac3e9946011ba063571feca649047b86e03b2946013f4 0x4456e5790f1178062b84c1c98306cc41b2f5fa5ec6bc4ff62862c0ed2ab5e306d841d82881ba7942b80b040738065e05d81d41bb10ef06bac2e01b6316e72a46a2e417023b2ab27a01cdc19770ee06ba82dc1b6217516d0c1d01bb0061e424e47294692e316f23a2aa279005d018aa06ca43b45b1cb91a0b885b9899bb81b2301cd43b01ae80b506cf85cc1bfa16f065fc2d81c3727f06bb01bae061ddc9d389cb41b266212230e86fb5be0db7538059d000ea090fc1941abe073a5f9c006da43a41a2977a3f4170168641bf71c1b73065a01b3b16c065f01966070d01b3727c0689dcb86fc27240a90ae001c3e065ec1c33007541704025d514106ea1de4365d06014a6068a47c0036e5dc10ed06fa019b601cb1306fc438c5a85884071bc1ba5776068b41b35166065d88b81c2e06cc49d87b81a217a406f9dca019e377076e1b946ccb973290419a872d061c44ebfb0c82417244645bb01ca418a5401bee0e006881dc459c8068a81a243a506cc858c197322b070ac1b2e2734e9067f9dfdc946db2e5d0a4107f06be41a6d067ad7d019f90b4fec8219041871060ac36d9420165b943a04e9829d0c2013a6cba7429056d04c9bf4006f9c2e45801b79061816d520b651080435944201064e9ab026f26fa06bdd38c7e1395b897b83002d84f44d50ec9c43a7fb210a410819b166806ee49e40))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x1fec7429040063f019ed06780a2b9071941941b84dc6f86d96d0b9036994e0128036a19012771b82a4441ba3069cdde9dc08ac1bf70748c1a792b93ae0c5062d823672af5a706cf41aa32b11ab001bf607488eb83060f40070ec183206a941af10693b0032dc84241edc210905186a5f70ac1001ca4070f1c065073e01c3212e1b51ad06db99cc19e1071e4b848e55b4b5ab2bb0a6530804906dec1a6b7722231024fd062d95fccfc012c1b3069c1fac1b81b6666107812173b753820b041840773070e04a9806da99bc7181b78069a1dbc880184add69c6c46a41cf4070b819bd071d48d55a4af41bb40a3069b9fa41b14cc1b6422d068d98fc1825fec8749041b15eedb21d68133a0ecb638055ec02e58c8101db89c019a207e06ebc0063ac1b6262d070c81b6466949b073b81c281241ab1a3114c8036e98816b67662e7069841b71066804e29b61d6815ba0018e8072e46a06818073ac1c25070bc1b61666066d01c6c22c5602b406ff44858e01a2fdaecb9a041b1fec032e10c172c073e1d882e54860123f32c069eae97212c17280dba538041bbc0a743180402a54c017b90ef75d2608281539821a05788c69d0281431820b0436e8c601bac843a04073c283cc1aef0b20bc06d946438570065d83070845d819a60bd070f8036e18012a547a06bc97b41bb406ec82d1cb41b3201ce88 (cond (Nat.blt j 23) 0x100dca9704badadcce16a80372988177e5f83280ceb4fd4fc4bec1838a97cb2b041ca24ab4a9017ac187806bb41b6f06fed4c5c82c1001a207e01fe4c5dc1be7074953c87e02b81d61071ed0cc2941c731f638a66141db89070e425d0c60106b80cbc1bea2c7d1dcd55841b23ab319740a04b874b20b043a40a9cb43a06a4f2cac1431b20b0439407b8067e02981c6b1f62c5bc1cfd4ea1f01ee1ae3296a806e95dc14f0cbd8e41f41ab732b63a2fa06fecaec1af306f8c07b7067dc7d4a16e073f13a47bc6b4ca07b4206ad8ca818f92f906fc0ae819ed06f880067d9ed87d0916d073ed3a07b82901d37071c50a47b01c2f3e806adcc98e06f87b2bee2c11ea7692cba018bd3e2a94cb2b04bac0064c419f37b31f1185a81bba073e13947ac19270a12aa0dcb95804ae5cf8bd01bb10d6531805d94c907070aa54ec86c1874cb2b042f00067b81c736030ecb76804acc1caf17b067dd3b5a8c0067b0d581c7107107a074b41c67070fc58c1ceb06bc4717a4ec6a2141bb106a85e81e99df836a54e012a33bd0095323041abd0da9438045f01a7c062c4dd58a807a806d076070ecaa819bc06f941be15f3063ab2e1cca4162806fa98a40064907401c6b06b0740749c1c6113d1e41bc6a2067c0356b6dbc1e80c841a7b06eac19ba00db862045c5b4e45f403b6a5d241da9ec7b041bfb 0x1074a475e5076b03141c2c0608dfec1b7e4373ea4ef3f207d08fc0dac05018261a1d2e0ac1070a9afff21d0a41722076ac1af35e200b842505ff4bec0372d0c11003c1dad071e81c667f300b87250419a2070940349074f01c687b9369076881aee000003f0402e1c9c176f0edca6804036e1c015f34ab5f2061dc1923002074ec0081bea006065a801419b30040678800c19e7002072d402310807f22280e0075cc1cad0b70650678019661e814622013813913a7ee7e6061e018723e9072c447e4061b01c6b075e41d7706baccfc187022a3b55f94ba3330d7ecef4eec1a002a54c812af3ee7ab5b63807f022e226063104d87f827e2071a4cf42f81d71072ac4dc1876061b97dccc41d772281e606ba41ca37e4066f83061c01da01e23b5061c8196406f8c1d312720b56716247aa356d4fb41a078c186c3bc008b4188196306f8831360bd072887f5f9c19bd0cb653804186e075f99818e4e841d6f072a418740b35e457b57f3e4064c19c19bc07ed22b0601e30b20bb075b81ca81a406b90ae888c1bf4074c802e1c8c143f33d4fe6bc22406ee5ea1e90be0606f941be35e257937c06599ba1af96c497a66203300770fc0f70f80f900b720304fe0b537410a04ece106c82c1639841a0407e70b52251fd686f41bee3386b717e074b13e47fde8cbc8bd4bcc19a50ac2b4200372a401)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1073a802a5d141070841cbb068d01a38077f01cb5149072dc6060b0f8cecbb73eeac119eec1ce21c1c2277276a1281001aad07b073981a35077e41cb2076c910bd259edfcbaa045072cff2d082410609dfdc1b83b725a017b6072f7ee10824106ff177f9001d81be506cde10ad02c1063c41cb8071c3fb6a1241001a63075b01cc1bc1a71257a41cf83bc679077c41caa072f99e15a97dc4b041d7d06f841b33fed4209048cd6a418eb3e200dc423048d88e81ca522d0dcb86805cc6d02c1a6cb85a0418aa76dce810635b74f700183d069f41ac1a69181dbe1c0150c481315430a05394010c404106fec1dec6ac081c3f079154982f01cb3065f0ccca071cc1b295a20019019c20cbcc1bb006be018b96598819a1001dee065c818f006eb40065060dc1db8073c8f06bd81c3c4aa282001901836069d850eda968042071b8197706cd8e941c3e0c0062069a81a64070f7b6bee2c1001d3f060068f835b9072ac19740778aa5f6d2c1071a9a8c1b2057901a060c1e076dc1b2f33206bfd189cb1e88f4dfa954e94e0627363064e10f6a536cac106df80069b8182e70dc82c0fdcc9c196e4f1076d41b2d37e06bf5ba9ea83b658e0100ed964050f43b594e0143806de8187da97db2b041ce94f24f0014401a27074c018295d2076a81ce42e3062a4aac18a3076e41ce826900865270402e18941 0x5e9c1d660ae0aa063b41b380b006f8818af43b0619419bf070b01bbc73c1e44fd73e002e01cbe06da41afb064c0c981d65063b000c1af50eda768040082d419ff003071f40081c7e002c81cb8185081ca906fac1af506598c8138018e60018a30b106b8c406ca01cfc06ca81cac4f6fb87439053d01d3d07006ecc18e606ea97db3b04006b802b81902721063996d81d37063a81872069a01b7f441a22066f81bbf07295b98684e07006c54b06eeca072a41b80072cc187f0ad0a9063078dc1e39101ca4075b01bf606cf81af006885ce418f907f2fb073b81873061c41f01e240679c18e1fed8429049c01c7d77c461074e4037210c10648c18e7074c1af1ac518818770619418ff3754670a05360a2001abc0a6061f02a81801e34141e2306df41b7b5684ee37e3ec06dac1ca506eb41a81a1de1fb818a007f07b26e062f81d374ef063992b82f81d2f6b0461060d82854d54b025f54680bf06e0e00708c00a9a93db2b06a76d0e8107080384006ae02981dbd073c419b6069801afd241d2f06edc76fa072ec6068064065341cb972b6be1790c1bb3fb87329041ca0065002901aa2681e2e6e86e1073fc1d29062a8beff2d0ca41060c4182107831f8418bd06edbee10ca411c18800a106d881af23f20629c1cfc001ab20a0073ac1db71818b809e06206d841af13f1062981cfb001ab107f) (cond (Nat.blt j 27) 0x41a01e350d8b81a747ac0758c1b200a807d073074a41938a7d843a041a31075d9dc01e5dc41d32001ac1a2c079e81cb7319fc2064d01a285f862577f6240018ed06906cb41dfa06bac1a9c0680f50fb0f7072d8b67e674079f4cb41a2d467079e49cc1ab77e7281e26071a81bbc5ef0679419e707580260c420196db73a04183376d0ed9618042a019b60a927b3770ed00dcb73043ba9b2dce810da6318043068a419f90748036e14e0162e2ed2ef001ae3075e1be1be58acb84006390180185f0f206ab9ef81e29060c8183a074dd9c41a267656f87662657e00e70e30e9061f800638df077c120ef6c181e0f166a079cc1aad7bd1a5f6d4e81101d75081bb1060d8183867666f72d068904f1bd9ef839438439c187c0018e106afd906aac19bd4606f472c627675a7db85a040062fdb381cf670d6839c3b40261cc01067f002e0c84106fb81aa77b757f078e65d76cec1a95db3b051ac6070e01baa00db43704cc56f10e41d2d5f4060882a54420176a00dc4330419aaa65c43b049d84982f02e80062d922510e4067d01aa07b0077ec1cfd0609018fe1bc5ee7b20b90b50bb061c0799d9c02d080c15ef070f25cf6cac1002074e003450e00639018b600b4323041be20020bd0b81f000331a940081d650090b520a0bb062b4021d0cc1078ac1b2d06cac1cff0c1cb17a6077c72e1d0e414fe 0x40103203aa9f6d0e8100317e061f80101c0388aec00c385af8432090400dd25a980081df200206a1724fd00350aa5c973a0401422aa005782df2bae5a8100465fd400d82e60025dfb0006078f1d50bd064ed9b01b198800c2c94c97d84b0400860f500216b16000350fa40111063f400c2b0588fa000819230040ab5bf210ca410030779400cf065f40090067c800c5484ed30b03c4e943112470af07799ed1d9ddf8192d4e66e47b51fbfc84209041d7f063d18cdd004341a730070ad4e00060ac3f50050ab6bb0063c4ec2c00201a6a007076880244c819220080649401c1d7700612e00b9841040144b41dd3ec0104ac1dce980184c5ef40144c01aa400412f06f8000c4b81c77002077b00081d2300a07aa41d62083f8007712a241e61344079d41d3f065883061a99075bc3b65ce017b706cac2cc1d3477d068f5df00063e81d81e2706be04a01d472c02e1cd41064fc1d3c6a007aa4ce41a3906b8dfcc1c7606fa17ec1d6c06acc1aa91019e30fda618069b6e0e814d3801a39068a41d30498fcbf8c8001243ee00cba62043e03e8007006f066122071063d01a01abe7ee078e5ac81e7b3f646406fac1be37f07b0061c03dc3cc1cbd0e80f9974db2b041869062b41c7a07189a8128c4dd4802064ec8888841a2f5757a401c990d85f54c5d02c11284ba12912a001cff0630fe)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 28 700 29 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1147 : CC8.value h 1147 = h 4 7 11 := CC8.value_turn h 4 7 11
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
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
