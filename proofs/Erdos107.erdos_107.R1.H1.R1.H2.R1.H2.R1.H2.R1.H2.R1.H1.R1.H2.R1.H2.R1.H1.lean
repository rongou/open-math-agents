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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,true)],[(292,false),(1147,false)],[(292,true)],[(1385,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013f00fedb504013d00edcb604013b00edcb404013900edcb104013700edb9504013500edb8504013300edb8304006300ba98504006100ba9830407c02ea5d41002a802e61c0101b00ba9670406402ea594101700ba963040440365d90100f00b97640403402a5d90100c00d87620402802e1d88100800a8760040181d80261d90100224009a00000003c10710098762040000005f0402ea55c1001b00261d581002c403659501002bc03659481002b403259501002ac03259401002a402e594810029c02a595010029402a594810028c02a5940100284025d9581002e403b6d0c1002d003add141002c8036dd141002c0036dd041002b8032dd141002b002e5d081002a802e5d001002a002e1d1c10029802e1d0810029002e1d0010040098746040000001f040261d101001f402dd9041001ec02dd504100194031951410018c02995041001840259504101f00765410406802594d81018009653204006d00b743704006b00b743504006900b74330404c01950cc10019402dd09c10018c02dd09410018402dd08c100b006542704024019508c1004009651404000000af040259448100000013c100654130405001d0850101200742120404001d0840100e0054214040300150848100a00542100402c018c850100900432140401c00c8408100000027c1000008f040000007f0400001bc1 0x1006947d4261d96010031f70031f40021fd006807c0261d9201005f87b8261d8e01007b0261d4e01008c436594e01008bc32594e01008b42a594e01005bc26194e0100788261d0e01005ac26190e01005ac26150e01005b06f0261d8a01008842a594a01005a06e0261d8601006d8261d4601007ec3a594601007e436594601007dc32594601007d42a594601004dc26194601006a8261d0601004d42615060100698261cc601004bc2618c601007a42594c60100680261c8601004b025d486010078c25948601007e436d08601007dc32d08601007d436508601007cc32508601007c42a508601007bc2e108601007b42a108601007ac26108601007a429d086010079c25d086010079421d086010078c359086010078431908601006fc29908601006f425908601006ec35508601006e431508601006dc29508601006d425508601006d82a4c8601006d0260c8601006c825cc8601006c0318c8601006b8298c8601006b0258c8601006a8314c8601006a0294c860100698254c860100690310c860100688290c860100680250c8601005f81d0c8601005f0190c8601005e8150c8601002983d8261d8201004ec2a594201001f426194201004dc25944201005b429084201005ac19084201005a415084201005a830c84201005a028c842010059824c842010059014c842010058810c84201) (cond (Nat.blt j 3) 0x43c6ea10ca4100e9fedd0ca4100e97add0ca4100e8f2dd0ca41004d2dd90ca4100dac4b5d950ca4100e83fb6e06410039372e6064100de4df3b6dd064100ab2ea5906410048edd94c64100ddbb6d0c64100492dd90c64100cec3f5d950c64100dc3fb6c864100dbbb6e08641002c6ea1c8641009f2ea588641002b6ea18864100d9bfb6e0241002af72a6024100d8bb6e0c24100ca43add950c24100cfbfb6c824100cf3b6e08241002849b2ea608241001f6ea1c824100cdbb6d0824100cc7add0824100cbf2dd0824100cc3b6cc824100cbbfb6c424100cb3b6d0424100c9fedd0424100c97add0424100c8f2dd04241002cb2d90424100c8bb6cc4241002cadd8c4241002a5d94c424100be6dd0c4241002a9d90c424100be3b6c84241002eadd884241001fdd9484241008843b61da01007fc3721da01007f43ae1da01007ec36e1da01007e432e1da01007dc3ea1da01007d436a1da01007cc32a1da01007c49843a61da01007bc8fc3661da01007b48f43261da010031ac0021ad007a48e42a61da01007943725d6010078c36e5d6010078432e5d601006fc36a5d601006f432a5d601009d03fa59601009c83f659601009c03b659601009b83f259601009b03b259601009a837259601009a036e596010099832e59601009903ea59601009883aa596010098036a59601008f832a59601 0x1269651720b04026c641720b04026c631720b040263657430a040261657410a04023f657310a04023d657210a0401f64b0fedb9890401f4fecb9890401f2edcb9890401f1feda9890401efedca9890401ed3b84a6edba9890401ebdca984904047f4a2fedb7490403b2cba974904047eedb87490403aecba9649040229feb7549040227478edb7549040225dc8754904043d1b9ba8654904043b1fdfb765490404391fbeb765490404371f9cb765490404351f7ba765490401b1dca983904037acba9439040463466edb7439040376ba964390401ef462edb54390401edecb5439040370ba954390401a1ba85439040423dc65439040421ba654390403ff1e1f7654390403fd1bfb765439040432fedb829040176430edb9829040174dcb9829040173eda9829040171dca9829040428edb872904016bba87529040169ba86529040422fedb429040420edb94290403feedb84290403f9feb74290403f73faedb74290403f5fcb74290403f3ecb74290403f1dcb7429040324ba97429040135ba87429040320ba96429040131ba8642904017acb7642904012dba854290403afba654290403adb8654290403ab16db7654290403e0fedb3290403beedb83290402eeba973290400ffba873290402eaba963290400fbba863290402e6ba9532904013db7653290403b0edb43290402e0ba94329040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x40339a98db3b04037b765cb3b0405ebb74c83b0405b5654b83b0404fca96b43b0404faa95b43b040371765b43b0404f6a9b753a040561549873a0405a9654873b0405bedb8ec2b0405bcdb4ec2b0405badb8eb2b0405b8db4e92b0405b6db4e82b0405b1b74e82b0402f9a98db2b040579654db2b0405abb74c82b040337765b82b0405a7743b82b040336643b82b0405a374b872a040523549872a040521639872a0404ff539872a0404fd439872a040565654872b040325653742b040561323654732b04053f654cb1b040571b74c21b040320b64c21b0402fb765b31b0404a0a96b21b04047ea95b21b0402f5765b21b0402ada83b21b0402f8763b21b040561743b21b0402f0643b21b040472a9b431a04053b74b821a0402ea64b821a04053846ca9b421a04053632076b421a040537468a9b321a0405352e264b321a0404f8539651a0404f9654821b0402b9653741b0404f52b7654721b0402b5653721b0402b8643721b0402b1657431a0405222af657421a0405202b1547421a0404fe2b2637421a0404fc537421a0404fd2a7657321a0404f8536421a0404f94e1546321a0404f3742b80b0404f1741b80b0402a0641b80b04027b765b20b0404eb741b20b04027a641b20b0404e7743b10b040276643b10b04027464b820a040276631740b0404ab26d654720b04026b653720b040 0x100aa53a3721d0a41c87db4b047e4f9d6b145d0828100bf54b99e09dc9f528c2f400feca68043fb2a6010ac27407c52b2fa00db877059c002e1d1412fc0b81f24e7010eb6e7fa2c1010e32e7fa2c1010df2a7fa2c101bbbb6ff22c1010cb6e7f22c1010c76a7f22c1010a7b67ee2c1010a7b27ee2c1010afaa7ee2c10109727fb62810109ea7fb628100fff67fb22810108ea7fb228100fe7a7f7228100fe767fae28100fe727fae28100feea7fae28100fc7a7f2e28100fd9ac36e7b22c100fd76a7b22c100fbf727ae2c100fc76a7ae2c100fbea7b7228100f9f67b2e28100faea7b2e28100f9727b6a28100f8767b2a28100f932e76e2c100f8f2a76e2c100f86a772e281016aaea7ddac1016976ba1da810168eeba1da810168767a1da81015fee7a1da81015f32b65da81015ef2b61da81015e72761da81015dea761da81015d6eb21da81015cee721da81015c6a721da81015b95caa6e5da81015b55c2a6e1da810188b2b65968100df72636d2c100dfea636d2c100f932db6d2c100f8e9d76d2c100f861d76d2c1017e71976d2c1017de9976d2c1017d61976d2c1017cced5d976d2c1017c5976a1281017bd9769d28100ece9d72d2c100ec61d72d2c1017a69972d2c10179e1972d2c101794e9dd972d2c10178d9729d281014aaa5ae12c1016fce85d96e12c1016f596a1d281) (cond (Nat.blt j 7) 0x41e155613fc66362b407889e1200bf54c16a1cedb918b95d14ac180de4ce449f2a76d2c15ef00db845042acf8d6b9be86ac4d5b2df1ed0b106106413112d00b96420548019819dbcc02e50c811190e60ac1743982b0592e527706706846106906d630018ed88c8409c0b00bd51070483fb71a0163f6e73dca8fa98e5884d98d814cadb76a041ac0325958100ca656055993bc9ec9cc2d438402dcc941eb72109055d09a4021cc8410c9541804329506013341b06b5ed8732907ae1cca4134e00d8742052944c772e0ca414f6a54b83b041f53403e404f92e66b90fedc98041803fb72a0162f00b643305bf5499a06f2eb07357817312b66c0fd0087427043fadda016a85f25385204ef0fed7680432990e010dba658043f29960100ca65404aa88f88f0ce01cb2bfae681ca9db7b075d3a0ac142bfe87429042a5d0e010ed0e90097423052f03fae9601dcb94290470ca53080696e50e81439820a050e6086813fafe821090455e8009d14d908281008720306992e0ac13f501b913b454640b44b82459b276dda814fe0fc9638048a81e3ae1d0a41019dcec0cc8b98ad1be88b08a16bd4ad49d6ed3f53ecdf03b8588c9002e1d4c15a0c9db86a053ce18ed0ac138fcc02f45af3665bd1f03f200db42504ddd0bc4f4584784258c4201523315420a0400fca768043f2a560100ca8710656a1d281 (cond (Nat.blt j 8) 0x16710c543080767adda812a6b87210905b810d884281c3d962a052f4052a52c5e31474384005b25bc0bd7b90db4318059c6db43a048f432590e015bf6730aa0be14036e1d41b874209046916a08d90c83258c60132524d00de16ec2dd4d14c878003ae1c01dcb842905cf5ced6932a7a1ec10b84b73f10bf742980b0439c2a54c201103a698ee0ac12fe206316420a0404ba4a8749820a054e6086810c5310804cbd0c6082c10ca6318069ae10e81015f0da42943902981d83fb716016b30741be1b46212cd0a67a20db430807176d0e815a96630a51968d5908984d82981d03812e01d82a14806b8036e11c172c573ca9d84b0429c2a0f802ad7dc2dc3e82a82b82c82b7ae5d0a411755350af0b0a53b82b042c52b02c8077b5a4102f05f42e7b61d0a412200fed868056806e405a7007642104afd8916c89001a179dde81a46c86e01e02dc1e43fb722016a67db8868f2a75dac16b3374741e803ae1d413fd3ab129674628666537c95db4b0401d0c841439173c9da76a0725b6d2c10fc9518043f254e01578d8feb7a076bfade815f8009643405de802594c01c86db4b04fa09ab276a1a814bb864db2b071936cac1873db2b061d36cac10fc64380403f219011723fade81a64db2b042a019f2bf61a81003f6996010feda680596a1ce81da8eb7b0400793340766bd5734fc2a80ee 0x12324b25fe4bc060a4718186215cd4150c42014fd081851005f83c94a02590c601012c02a85848b97e92e0182509843180425d0c6016300ba4ac13e0bb060f94991d1191d9c5e81cc3f2592016c1cc794b07478010c40813717618e81113b53bd53258e816e944de01f0ca18ea1ca8106b06c00183843e34db9481d8418783aa006310204e0c96108071536cec133100db32505698013413317207d22162566c0b00d1a4cb55f55ec1fd396a5b6cec12c1a0013117077006a5f977213207b1ff62366a37f6327b40ae066067068c5da63a05607c4e23a21282401950c412b743b435b87320904036a54810c96418041ad058c828106c0c54108071765928101be52b874329053940190c841c5da84a05ac03ae5aa1d281018d048c589d89c5eb76412406d1f15f55e51ab6247a607f4710a00fedc4805a6e36bd4baba65329052cf63adda81541b16007631105600da65405200643120480c95318041d12cae98c4241b8731090432a5520100a643504a8160c54318040005431205584cd52f4310c42016fdc4d863a0713694e815129994e1cac153a872a0432a19601ca8db7b0405ee6ae4a506943b0ee0ed12c5c6ed6fea76dda810feda98076badda8100c653105a911ed572800db975056c1ca5dac1943fb70e014bf0c9543804b78cd8c99188fba643190657699281c5da64a043fb65601)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x142c28996ecb4a072d0c8241cb431090401d0c4017330da723534cb87529059cc1a8057ecb87329059c41a006e44327e5424005310204372a46013fa4c01d508c106495cd9c994bc372a1a0106100edca405bf8182e77a76676876a1730629b2e3adec1064a87cb4b04d32b66995a873a0500eb23318f95a843a041936a3ad2c15bad0c82414cb63b873cb2b0406ec00b432505091bd418257b716676973d73f27c67057cb843209065f6a128197ca84a056071654a95cb4b065f72d2812ff0fdca98044227517320a0402d080c111701ba0369d46012fc1d8b88180569cf2cac196dc84a04369cc601dcfeb8a0769fad2c1feb432904067c2b813826a6647e94aa0e20a5431805f0696b677c139523061c01b81b418a90a5ba74329055a1d00a8545043729da010dca85804e0cb62b176bb2e2810158d4d47bdba3723adec14c36740ba205abb2d0ca413c99c38802622720feda5807b72c8241843cb2b069772128102a5b2d2c1a9cb76a05b561000372a4010dca94804372a56010ad5331e24f2a3adec113c5261e995da84a04036a11016b70b30da431805cc6c82c1236d9eca4a07fb2c8241a43cb2b040095431804b73e22b63342fdcaeb7b0772bae2c163d96ca74a065729d2815ef6f4240372548106352e0a74fa0a900d9644043658c6010d9431804fd4cc55dc04b40ae1641650e0 0x7b6bed2c101cc1d95ee51f9dbc187f0a0060c51c01b819667731e07e353e0609d7c86fc3725460107a06288187406f065cde91dd15f5dc14965b2e9281065b1dfdee507692a50a10b7281c802a1c8c106eedca729065729ce81ba7310905dd578801d8c84107b7f0ba43209041c25b290e81dcaeb4b04073a47306099d809f0193b768061e1eb85286d5ee0dfdacc1a840e3edca84907ae1082417a601cddc89cf51c01938765061d5eafb6a5d24118184196577676656f061e86c5ed14bdfe0cd41822401c818bc07d06907306a2240dc8758041e807346ff7c196377446d76456d061e1d886bdec94b5fd8ccddc818207a656beb875290526ac0bc07f06f36c07201cc9bf51ac19330da951805c06581dbdcedd85ff5af1e953b86b1ebde9dbd0cc04e97b095be0a24c032d0cc13610fecba807fb10ca411a7d96ec4b0761fb12c113e0e5761ce81441a1cc558906a20790119c18f37e22623ed35d904a406f450193876746632837c37e2617e13ec7634682626f95603a1d6d0ac167f0c1d806f20734819367654607f34647793261a64418d0a8437a37c23f7bf3ea7614662606f753e30667e075ecb420904cfcd841999cc1b01affad08241001801c10f5fc10fd185dd868c4063b5ef08f0f9dcf80150c40146219bcccf2e1d4424106101c85bb0c064c1cfd0e9ca5fb45f1dfc1928) (cond (Nat.blt j 12) 0x5ddc2dc19bb7ec4e57bc5e5550063c03b69da017b9226060a5690186d7b506394fc01877066b01827060c5ff5ffc182163822548ed100681b439c90d0e50e6000003f043b72a601ca6db4b0729f6d2c1ca8db4b04329946010ca753804329d46017f14e22e5842b20b05ef1a8519596a10e81060e42e01882fa9cf6cac101da9dfc84b87ad1fa7fd578061858b060eda9580469c2a419ad7be7ae5b70eda86805fcea1f6d2c10b2065bcdec18682c1f81cc2b027a22be0b90ba0a367b108a9b9c076677b112d1ea47d9fe6a5b6d2c11a33790a5066a5ee01fce97b7f2e2816e401de12c5e987cdfd95c4183a062d94e419797ec0630680ea5f2d2c106f06618701dd9d852cd2bc1975009631005e8c18b37e90600da931804197506407f0668ded1e916b418b81ef7f256d060d8dcdec823e73e906c2ac060b1ee10ddeb92ccab5d90fb59ed6ac18863af1ee6ed6eb6e12c99c3f41b82c14dc2e407734ac7a1062c5f9de1ee7f156c060d54d04062fcb432907b7f2ea8101ceddc12a5df87adfb95a418325fd1ea36f07b065fdeb835a7fb8752905c6e626218076e4a777e3ad065bddf07a5fb159c18305fb1e82cdb5f91dd1cf92b5ea10c41826289843b721a012ae95c873a044fb87329057bbb6bee2c16e101da5289ddc791f9d588182b77552a1ddcc183530299fecdfb43209065b690e81 0x46d0857b72cca41a64cb3b0405bf07006f06e00dba46048c4036991012a533d72d066c1bb7b5d0c64147a7ff67275df9df05cc6b99b0584372dda01fdcb42904a2002dc84c1874b21b054d025d042010da653805cc19d90f0ce037298e01336a63b41b040edcb21905d8018ed063ad9c89140060060d0254c4201a65b43b0437299601a6cb43a043698c60157823c00b7203069932cac116701768ca07e8fc4b94984688988c858cdae419681e346500c95320554662251b8223017558064b98ec19a806180c987e07e419743ef0668803ae1041474065e402a5854100da912043f6a460174da91a043fb646017fc637cb8742904be9d89d804df6bfae281eda8429058b98a0582a7adda811fa00ca912043bc03aa448100c9610045b003a485c10edc618045c48c610f886c100dc961065aa10e811afc5d963a040117fc00c19b2002066cc07a40e4060bc182d4f64f2067a1fa5f9dfe418f73b8578062390b0bc461e2a97db4b06a76e1a81865b42b06196d0ec16bc7ef2ee01d4ed7e256f0d7bcba92dc6f03b6a460101df434eb066cc18267bc063b04153bdf8074252ea0bd7f418186a4757ec4f12eb7a2fcb420905701ec1ded3a419b106091ee818eafed9749043b6546010c2e419bd7ee7be5e7063c9711ef08a4182c06081fc84983a57a453b795db43a04506194747029f9d3b007ac)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x42cdfc87a400e10e26e14fb0689018ac061d158fb5d0ca41065d41937fec2109059b45a800bc0a60a857e3ad74dbc9fca811d819ad06884d0698002a58d416fb4e900a9531056e9c88036d0d41062a01938064d819347a16796751cce7b7294e410ef33f5b4eda543904036a14010fed85804206288cfc194cf41913ac00b76bc3a07e81f8002d96cc6a87ac1e19b418818c8dc18a06bb0a637f7e51bc6b506b065066874cb3b04369906017b92761b16ad018882c01839066c42c42cc1e8e85136306527300da944049cc19f4066a1ad40365d0014685c02618d81063d0d6a932200dc9420462468c79056b407f3787be1b51ac00fecb505ecceb3b21d0a4100eca850400a9061d4183d7786f8064fc192732c6625745c00a90aa379067b1eedabdb94183c061e1bdd360193e06480260c42017a694ca83a054d400a7edca8790479cdbccb0183894a873a05bc818fb002842901ac1b4dc8036dd881333263264065cee76dda81065e1a950e4197006790ae4fac726c26e7ebb4d963a05d3658e8100fdc94054d0183141a93ee1d0a411b37afdcafb8b04007b060897ac1f0e23e3c19f72b300976310418bf53a36a066f4036e54811f9065fcb52f1e86bfb4da63a04035d0d41064b018f4063c9dd58d58be952c86c1a63b21b0425504201365ed7410907b5cc4241060f418616781317a4672 0x59e0fb0ff4fe043f9a6b943a04036e940106684990cc52e0ad403f73f87f13f93fd0678006a61341370fdb768041d018ad46b366068b8036dd981063ed8b8d3b7301a6b3e7062b818e3067c419ed0ecb768052955ec490183d72b2818394e3edc84290470670680dcba58054e41a18857f454e30699018a50dcb65805bd81b8fc41a793ef33206b6623350db631806db210e81004b81a62062f019e6575060cc188fc998ccac18f46273b0edc8329054d17f019e9062a018a2daecb9a05e237004a84ad9e818ad0087423041a018a347b0fa060cdc8418f0623008742504eadd8019e5062810f8ce41a213b90629018b7066a41a3d069ac035d09415617e7fc87429040321d14107a42f46ddbfec8a04187823000dba520477037690643b15f36613523216393e73e8964b82b05ef00066d8197eed7210906552e0ec15e90a9541804000cb9650447419b1065ddecb96439055fc2a5906010018a0062a018e00076431057a02a590e01cb9642904197f5f2606a5b843a065ae10e813c2a58c6012f300c843c21b053066910e084281953b82b05ddc00ef0ec536061f4196f7f400dc82507b7208241edc821904021c84c162e5b6edc2109051ec372e560195b843a04bb18a4294c4201b73c21b06976dce8100390385ae4aa0df81a2a018c838038c1d51e8ec4a8c184a912373147d1b8826e8) (cond (Nat.blt j 16) 0x42801abe43a064941936065b81a2806af0186706ba81a6a37d77f062cd37ed0e84356773518094343b043e42577346143b4392b2bfb668146906180182e00cb825054a7b65d0a413a209821080772c842413a317fc5d973a042ba5cec86c13a56e200192217f1a00be42d0a9063ec18fd064b81ab6060fdbb472058a5d2e0ac107d16243867a0679f6a7a1ec120aa42ac0372948137c182dc0063f85ec2e90a429418f9064a81ab2060ec03fae1414a034e890b9ba3b72e0a41edcb42904d07713ca5cb43a059cc19e00b2963b82b04dd82900063e05cc5d8dac18a10b4064f19bc1b8fe1eb4b063ac02e591c100db941043cde773129063ad2a4e901a6c424063c41aa806ad81b58068a019f0067b81cc1d1c9d5f5ca6592e0ec10fa63c00db65004adc1e0cf1133eed64109053d1da8295042014283773f9dcbfe8b05af0032e94010fdca5804016b6bb062985a418ee16c59dac3f2dda011200a906389280dec1a633fb5c19316640633ed06a84ff56a81aad00dcb9304032e61417e07306b26b04e046ccb9d76b072e76dec10a400db96704036e5dc13edcb8db7b04fc0dacdb11801a763ba06aa81a704fd4eb73d00db654043fb59601158c428819f6066f108e992e0ec1649821a04329906010018e013d6ad13e3f655607c069d0fc018ec066f95f5ff4036d9041743981b07b590c641 (cond (Nat.blt j 17) 0x16ee065c81b2b0645e04a500db645046acf3e1721820b05c860c2c10f2473721b80b0418ee1a6063f018fa062a818a400d732507b72e02415f847b3793f7cadb65a052911ac187fc54d73b05281c86602c10689819802e5c80154a972a04ed8036e494146dc4d963a04193b6e50720079c7941a3b069ec1bb4064f93f0196206ccccbd006eb1b91ac32dc842413b3721b10b05c86c82c1fb72109051905e18f18dbb72c42412ee3f936edceb76a0402a58d0163f52b529068803f7196012a93724e81a4d863a064f21ca81863cb2b07723edec10dc86580401b61b806e941b24320066881a2c068c81a34065f9ac4a064bd3b4193306bb02e97ad0f89dccd90f548d4853e54ce5761d2810feda4804b8419277af1653a0a5d874a0483a10660bba4d963a04cd5aee58f2cac12bf006c86bc1af40ab0f0065e01960064a5aad39c21300d188197c065910e44fc3c90dc1a66068b82c97959ec4f807725e0068b5fd801af1ae1b0065b03b819766a900b732104192a064b11f81e5eb85908062e14a11e10ed3e93e04f8ae819204c40698c1a29062b25932cec11660b400764110401ab1ac064c86a91d53d418fd50193a061accc5fc42d25b2d0e81502d02e020e53aa6e60c5c0adc01a86756a5161964cb2b0459c01a76f7064a86946a1d063a418fd0727a713d0e6063fd2f4ee01aa043807f 0x1008420305c90196006e841b6b066c9e887dc19e3004210005f008210505bea56e08681180372d0c15f077a1f4066981972069e42cc2ed3a82a58c20113d63b820a05da85a45a5cb63a04ce43882c43813980066bddf08b41f019a85ea068d41b634bf687883f4594182c1419a05be1271a153857447b338a6db43a06976d0e81069cc5972e58ca41765137008a55b85985f4192e5b80f70ecba58053985890b1d8c3e83e40227066d418e00ae4eb55bc85850add8996e10e810f71330f61320f8065e43d15ac192b17a00888895dd019eb6fe066803c01ab906a841a7f069f5f0fd4a745bb8b096806e87d58b0192e0f9060f0192a62e0ff1790f552e56c065e0cc02cc4884ad2b818f60b60088889019e006685dc419ea6fd076065fc6cc3064bd3b55bd5b4cbc19750a8077204a82d41e2e1d0424100880889dac1963065dc19e86fb0741b1065fddbc3e92901979537065f7b72e0e410a84c2be5cee0ac11266b9723ed82109042c00360c9411a9532cec1a54d83b042c0c9c2b81fd2d00065f1da87e07ec19b71db9019e16f4543cd1f41a6d069d41a7706fa01b314ad065e01a8036d51414a64213623a44225734b0477062adfcc18314ae3f30ba47e0bc4a354a973a041b4385cca602c13235773e1c4da63a04de4de1d06082c13f4062bc0065dc7d47c87ccf0ed0699c1a7106aa419bb))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x41be3073063a839819f2634069fc1bad529067d01a25068f458998949c19306e46e21a07661c1b3152252347e00fedc4051f93c94f54b13cc1927572061bc3f14bd4a949d19c3e032950e0153a4c19b665dc14db2e76d2c152b4ebc5d743a050c6602c1475009b89c41a3706d065e8192a6bc7606be17a06ef419ec067fc4f03818f14853385bc1af976c148981bb56b84bb208424100c821304ca96d85ac6a4de86c05d74ec2b04026d0696b806d843bd49819fb6ba17616b76806bd4197806ee419e80bc6384fd061b81fc032dd88176b103f94914b43bd48cddd2ee975d0e81a6d743a046901ab24690f4177009a419f776406dfc19e67b622b0fdc768043f3b71d0a41a6c743a06971d0e8106ab45fc3bd1905c8006880990181abc1bb0181b380e64fd6b116d162068a9ccdacc196f06de819e17b1226066fc19f20b317a43b821a05cb841f84c1d4899d881aab0ed1703f046273b821a045f2972dce815c3d4db03cc3913e40260066ec1b760af6a70648c5d0196513a1b456b5a74ae36b55606aa05e83a90fc5b4023f066d019b27a85a41f41b36a6065905cc006af8531df5bd40066f88f42b01901ae706b96952e0ac152113a1240da64380419ae36653c5ba4f300197423a06db81a206a94fe7710a951080402e608c106ae146a37754f765b820a050ee082810a5066c57cc1a3e 0x146aa4c963a04197f963db2b0402e42e5071b41a61062e5a8c1aee06ab1efc4e018fb068fc1a7406fe81bfc064e51ac1935064c42a550e0100cb8750403ee1d4163e5f45f02f20fea658041a2d62f06b2ddcc19bb0659dc972136cac113e187aa5b61d281964db2b04c06bcdeea9bb612811f83297210e8100ae4193d7a9643821b07236dda814a7a5c864a05ca81af500192b4253b9421a5c874a0403721cc1c87db3b07b63edec106a88fb8196b843db2b0721f6cac1a9ed84a05ca02a50c60100ab0abc1a757a8068a81a2c06f941b690fe53a53b4b6692dd4ad9b18a1594187a060e818a85ab06adc1b715245ae4a4064d9ba81af1feb832905ab58e58dc4affac842410a947e560064810cc1c3200b843004eac49802e1cc8119cf1491180fd31765d281731820b07b65cca410a973180402a3068b0a981a235ff5a562f47b061c54f01a34069b01b261ae77553f53747e4aad97eb4b05f98491ce60868101fc8a8ca805ec1a6977c52506ee54d5d0a082c117900b83250402e1094100b872505eb8036e1c010a9640804356217b0ca64080419ef6257e152801fa81bb152d068a41a6106c8c1aaf77606913b06bd5b99da8247f47a4a11a84a01a7624067b949df80027727a067dc1afa06cd0187b7bb1b447d65ac5db73a043b7296014a052e7bd531066dc3e807e6274277065f819a0) (cond (Nat.blt j 21) 0x41d199c1d41c6a072dc821090548801c841417a506dc01f81fc284606e889b83fa94e01065d93b8182ea5ed74a041e4197fb5c8241079864d72b04032c7a606aa19f01c63066881ac1ce97250e8107cc9ed84a041c01f41a7c06d841b2f964c82b072536cac1234063066b190e1cac107195c864a04006bf1fcc1dc9881c802950d0100c90c8c02e084c1066a81c3b06a8018700eda658041aa10639d9f41a2d06ba9ff45d8193906ee81a7d06af81c3806ee01ba006df81b78068972e084241fb82109041d818e3a64db3b042a54860167b67162dcb3eb2b041b3332e069a81859b070a8225066123241b3b09cc9577047d5655d3b1aa9fa181b06528002fc2200ed954805fe9f98f4ea13b77695d872a04f06900be41ae17f4069d81c2f581baf06ddc1b7506dbc18bc08ca99d8ac0ee84d9cb9f907f402f806ad81ae07f316c064bc1c2e06ed03b7292010a2383f421377e21fb1aa72c06790d9c5b58987fc1a641c02f52f6069cc1abe7f116a064b5bec1b3a062e41a716657e93218e81008632704021884c10a96218041b30070a12621068fe5936cec11f909d9074e0066b9ef16dc690182c00bc105ff068f42a5502011f306091fb9ee9ed8ad92f819a896d872a0618f6cac1703b61960100bacba84fc192206e9c0372ccc1062b5bfe5532cec1549821a051a03b72560117a5b07f2 0x4a95aac1a77ec8732904006bd8db4dc01ae76a506c896809e09e41bf0062c41aeb06bb41afe5656393606e96bb6eb5fc47b6b906b8481e710aa8006bd4dbc1ae621a901b2157f27727806fbc18b006ba81aec06bf41ca5147a51e9889be17ec03b725c106af4333e19ba69761ce811e42a700da4db0506b8da841afe57c072881ae91e65ff6f55f8070a81abf06b9c03b6a54147653526306cc4183a1ba06be41beb071fc1c65069d81a740f52361f25e0067c9e898bcc80a8418a0062b95a2576dce8127c2a52be2ab26600da4ce446e406998c9c1bf11e100da0d9cd981b2e061846e81ae106b8c1ae506bd81be8071f8197d064ac193b069c5b84ca8a06be818372eb53e3386756e306accddc1f5ad43c5db58fc3b71da011c19fe067b0bf818321018a82a1873b21b069721ce8100d88ca50c6c82c1061fa5b6d0e8126f001ae736126926a06bbc28f1d36cac1060ec3ec3f01ba827a07a53f26d00cf4cf8cf01aba064c9bf01abc06489ae01a6806c9418381b1065d01ab806bb41c7307398195b06791a066c939019ae066a9d0f6cac107a07b07c6b966b36d00dcb23041aa86aa0edca38043942941a351c1bee06fa81be606f90197fa54cb2b065532cac107c0a54308041c49881864620527068828f258a81962db1b04033533306b9019a906abda8cf06ac419296f306cf81d81c6c)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x10626be081b3b5b9070a418e606dbc18781f87746390c9075e0aa41b7d06a98183406c91d981bb11b6072fd8ec1ab406ac84cd7f9f819b56b418e45af5ae7326355468c03a50611f777363800db726047075d8a9c1b7b06db41aa4060c8a067e818a006c901cbd074b819f6067d01aa023d33c63653c0c021d0d4152b06ac44c08b43f98c96b98f019716231205ff6390fd2200ff00e948067e12981b201f47624f206eb41afc6ba06dac187e06c881cf3073c4197cfcb842907fae10a414eb6fc6ee4ae2271ef0ed628edc8729041b704ac4bc001cb5684067d02f41afc06bf81b2f308063b85073b419f0067b93a82f96e018326fc6ec6ea069f8cfc7b12b01af2070cc1c2b070a41c272250679019c1a07e41a5394aa818ac56b56f1e056d962cb1b0693658a81001bfa17a064fc006ff418be2001d0c5c1081aa5521334070c01a790141ea5f006889de831774e4067b804c7a41af76266f35ef068841a33073a1de5d0e086c10eb1750643108040190c94100dccdd81bf6062dcf06bcc1b2406cf01b280619418b326e207071c01aa1069fc48019fd7ad2ac062e418612b0579098895f98b0196162f0f31f21f50018e437500cb823041aeb35aa569078c1caa62606bbc7ecca41cb8065cc247f064f5aec9a58ccba1c8dc9498c1ae76322b1001b39061b01aea1c5a6d0f086c12a92b3 0x167606965706bbdcfd9c950649c35f656b6af3b62ee73172772f7612ef4f106cdc2a88f48f8c801c6e07a17c0a1d74eb2b044e4007d067068dd352d06d85755cf59c01aed073e04801b3f2337a106fb01b3b6f906dc81b76068cc1a31061d44857edcfdcbdc95cb42a13bc1b352d14f109843080418ee222248be9536cac1071b04db613acac1d87eb2b0697610e81070b4be41a2257a23656b0db865804b9e97619281b86432904006fdc2d4182c2f52418a6001b3734b73307306cd41ae3741b6c0689d7c5c953948f9999c8c1b2b0feda38041a280f6734201ced068b03d41b670dc87480448a5721d28196c874a042bc1bf207e4fa2bf067a418270638568168c7d56881c645a45e8f658a81012f13881bf00ae07c06094bb818bf061fc7ce1cb2c6c1001ac1b2f14372b63e06aed5068941b2d22176f081b640688419ff06aac3bd7a53fd2cdcb5bf41d92f52fc8d93803f12e803b106cdc1a81b2e10036e094172963c06ae41cfa4c1b2b1ff76d06ee01b765356795a63a02b8061fdbe5cacae6e10c424106c801cc42272bc5ae001b343ab3ae3ac06ca419c7f5dac1bb606cac1b74381d7d06aac72b606d80187d2b7181cf85a36775a437e843b21b05c99ca18e5bd81afe08ae96b018e82253724b900eaceb08d088a5b210e810692794b706ac21d32cac10018f806cace98ea41b20) (cond (Nat.blt j 25) 0x10e306c881bb100dc871041bbab753109059b81bf906af818360e5002070b80181d75006066b401908179c018ffd7dc0141d6b0064200688c0141ce70057b30047b4003073a80081cf100fe4fe0fe81bb406ea154530618c1d6806c8ce1781a4064fc1aa906db418f91c30619c186532328be002994c415f807184c98a8c03f73f63f54c1bbe063c5106ec818613c1d66305d8688193d06cdc7e4506c841aa72c8a018e106dac1cb226a072e091802e0c9c106dd002d0c881071c81c70075eca91cc6e02c12fb16f063e1aaca985f87e403f33f23f106e88f341afd06eb8183d2c1d62205c85f81aa31c89018bf062f4193906ccc1cae06ee818ed266072d05cb3d82b041a6806dc01c73064d25cee06c132c08183d077071b818f32a31f61fa17b6a800fc0fbcfc4fb8c281bab060e88074fc516f17b064d81b3027306be81cb1fed8209041caa067c46942ab1d360ac106db1aa06ada945e003ed3ec24706ea01837141d3c085b05e0193306d841ca2071d8183b2ec2f700fb0facfb48181af6101d3b06e9c183614e8818340dbd3fb720a412e606bc403e93ea3eb06e946060d033a0060c802e109c1074e0306d1741ad060dc1c7210bccbfcba01aef06cf4cf9cbc03e706e8c4060c802e1c9c13f7064c45c86ac1b3d0b82108045ec006db0f981b3d06d841b6306dd01c6607f2356fb7b1 (cond (Nat.blt j 26) 0x112d0ae1e6001bf70783797224a54e016e081dee069e1aa4196c0d0c4046d07299991ac1aedcddd801af5063fc006c07646f47d069d92b9459082814a90c9510806569d0e81063d69d36cac106bc0046946846706f06e46a06b07106fb018436f7077cc187506ff16e01cb4781a6f3ed66006de4242b061e5b9dcc5bd5f4b942f167066959bc1a3d23f001b81a01c3b06fe5ce81a7a069e0310046806c06d0677c1aad101bfa698f81c3a06fe1ce41a79069df2b6e1a810ca653804006106946546206c06aa81dea701ab806ac01b3e5ea1a35b25665ad5a406abb2976d2c14c1d7417c0edc658056b41bb27720fec658045c9d874a071b61d2817ed2c1c7206a9c18b75e60eda948041a7c4ae63606db8197a06bf0043e681956ad9dc6ac5069ec1ca45e400643230403190d01071cb1bb612815e31a9069d81af2070a55d4006143763100c9632041b2e5e8065d003190d415f800c9646043250c601069f418ad0fda94807f61c824106bc403f6a1c106d80042f00ca95006572a12817265ee00e06ed503d642c42f7a833706f855f41a340a10ed06d811890a919c1c7911ae836f67ba069c98fc1c7fcafed8a053ddc88042d4545fd62401042c068c41b3b6223af47b06b8c4a698f6cac16727b46306bc62a676010a41ba9450a81ce4068ad0e9ad9ef54ec19fd00b7655047e418225387fc 0x17af0fec95807b2bee2c1ec8fb7b043b2a5601061a000b84b40b30bb06c9dc67a581b216396eb7fd06b7606bb6bc5fc060b41965481ae706c941d3e073b81bb306ec48a31761d281241be463b7a9073a5a9c32a54e017a6c96db2b054e5886810a36b30f1c5d643a0592a1ca81d64eb2b05cfb2bfb5a81012ac2bd506f892a02c803726141201afb070f9bb0c06bddb85fcdac57c8193b06af41d341fe06e9c1ce46b273666800ca86605ce8306bc87dd8c1be9be19a9bd2a5b612c1072f800a24432a10e01a84db2b0426e06e8072ec1aae012902a01fdab01bf162d7b71439004a04a30a70a80aa07e141af06ba7ec5eb064d1aadaa98a01af666376a66406fc18b1995ed803150d0166bba64329059d41aa8629074a5bc87d58a03841aeac5d843a0400a50a047f0a307a07f0a6251f1ae01ab8070c57b41aa476806ec1fa1672b09731080772a10a41101e20083c51e12d5db4a064b1be80141c220a00a347c070b9d95f95a91a8ce91cb0267062506a8c8a81d240b81f0011e11edd88182606ab9b881d2506de0007e47a7637e309add189eb588daa818250034760769dac5d801cb706ab00081863011d81f81a6a3b5001e91d938e571d0e8113013606be8006fe81ec1e11d0183f069e41ba573d727cafeb8a04dec1ba26693f60dc8d9ec199a8dff999d7f01a7ac5d873a048801cfa)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x11211230a64f94b311cd41b35076d82cc8d01afd07f7ec1b7066ad29d8b43b698e0152b00ca9520418e17775e20b54ba0679400ff0f74f90fd075dc4813d9cc81b3206db1d0665280b007c662181bb006df819aa1b4072ac1afe874b20b05996a873a0401d9004106bf5f983259020106691ef000f24f40f60f80ef0fb07e4f160b9018ed0615231ae0ab07c078906d5406be41ca65f606cfc8c81821070fcb072a094c036a1c411c9801bf6a3edec10c1af9a96c74b05cb01d2352107181abc182006c0b023f0b7003b81e81c270ed06707291cc81e01e20513fc2b81d266e47357345585996fb3f69a817e40a000ca76405dfc0077061814a41c3c06bd9ca01d23003a65b69d2817256bf003a13a83b83c43b139d706bbc1c7c06cd48a1fdc1b3d393e42858cc1c9ac01aeb06daea590c641066d97e9ec01b724f9070e003259101064fc19391bf6a6073a03b650e01075c432a19201ba7210906a36dda8194da72a041836edafb7b0400bf0719c3a12f83941b3414e4f007862a0696a706fc0210fa41b6206cb1999a847fdedd4c13f000e74e00e406a06fbcd068073d99a1bed99518dad81ca4071b14bde8c1c83254c201002f01a01bf54bb0bd4be0e5541c7272006fbc1981dee00dcb96053b01ec1ae47227216b10ec643805e8dea0186700ec864041a3efb864290489dc8727b61a81 0x5c855cc3b729a0167363452806ecc1cf6401b6b7a600ea864051ea8fb7b0530058c1c6e541bae06ea9b909f56b8256e0c3d8016227b062e53cd5e41b71060d01d7c005914e85841c6c4c1ba827b5ac6e2064f88e81bb06a6067b81be27a806eb01955b03b724e01241d7a0095434042550c20106db4197f4fa069959afb7edda810ed6538041bff5680688ded5fa5fb0b9152a1ca817240779dc964f298a81a62db1b0401380be13b563324064b47b9c26c1f80718ca06dfc9c968dae4193523177f06e8c182a17e6d5bc4b5994a841ba5073a03a990e01777864cb2b06a7b61a81a9dc86a043aa54e010fea95804dd657190e81eafdc6a05dc40131072c44a14ac4c84c04bc1c3a6b106da1d901b64433072f508d2b9c853ed5e94e497720e1070b818b80ca7438055a95941b270bf075e877fa114e47b868418bd53a062cf29f6cac17ba7742263c1b3863a721a041db26f5004ac49949c1b244f700dcb860474bb070ac1b3917d076c3f2c84241002ed4cd2e41b3706d9dfd41cf6004a449049d4842b548c1c32072d52995c93cdbe59c5cf01b3c06ee81ba84e8214c8187e154f841e1068f81cf386db43a042076908d41a275624b706bfc006cc9495fc81cf3013f84914802a8372e1a014b60a27ef1ba066ba18ec86c15e64b34be06bec19e953e072b83b618e010639801224fa4fc120) (cond (Nat.blt j 30) 0x44dc6b06c46d16b4d06ed01e355ec7e606f982a01cb21c1cbc7355307a357d224062e97f01cf85e8202072c17b57d02a419b8066e82b81dfd0aa06ea801ad1b05ac1b330673452f062e41cf71dcc425d0c20107995fca1d370ac10a8fedc2090419b4b43c20b0405a71ab1a31c1bac074e41f3006fd81bf22e428b9418b4073ca5b72d28196da84a057b01beeedfcb7a0418e71e26f1073ac1aaf96ed74a041c6a743db1b0405a11a306bc01db706306e981d3306fc01bec00cba7504900dcba606a372de8153306ec41bef078a01d326e906e9c1a2f5ba00da86405985794d8f2a3edec1078562edfca6a059372ca810ed643804057812217517d17a681b7d074a81be367a0a006fac1d2e3685a7065c44bcac1d232358f403fb69410b66003729c41065972b69da8185ca74a05adc3b721601076c596b2369da8106e941ba1532684b41a3d00ed654041bfa0ed54380419e954da72a043aa196010aa06ddc1dfe0748a4f218a8173b06fe801670f656c169171569381b71073f81bbf57b1236b5067f41bf12300742a433c06edc1d220084321055e41e4ae070eda838043b6a16015a5a83cb2b041b7506dc43b72a201076941cfb06fa1cb9f9257299281015945805b15881b6a073dc1bb4a87db2b043802076881b77066f59d4285c855d1c88056356016a06b27b06da01cf506eb81bb2134 (cond (Nat.blt j 31) 0x41bfc079f5a071881c6433207df01c680fd062818d1bd41aa66f77b618928186607599cddcd4981bf41e25060b01c6007df8807c943f72560100dc9540403719401452c4f074ec192f6f1366c96eb4b04913a1c4f1bf88007d0cb76bb2de81064f84941d3a007c07c85e17b87d41bf3076801c3b4d8b5ebc183f070f4cac1f75071843d818796ee069fc1d3f6f073072e2396f606fd41dfe079d81f6b060941c3907dddbdfb2c842416fd743cb2b05b80b241ef8074d52ac19293601036a10e011bc6f8721d6ec84a0418e8135007901c32a84cb2b0437210e01064f3213acac1ecafb7b0418fc001c3107db765bad2c111b885005b07a46f476217a306fa41e6a074b5eb25b72928196dc74a05c6fddcfeb7a04895da43a04ccb693acac10078c5996f06f86dc3901d2d070bdc07ce402a5914106f8802a5504107988e3aa5e96ea17100edc9404bc57a5c881d24176281bbe075ac6a1aec1c24069a81c2200a842305be83b81c3d00b2103072936cac1dcafb7b043d04c41c7c5f106cd81d6506ac15d657290e8195c843a0690f6c6c12f296eda4a0418ec073e001b61b75af1b41ad5b013a4002a590c10d6f8dfdafd6fd781fa01be8166132066a09a42dcb9c1bb6078dc1ce0072f9cdc0372a1414a673353106295ded7f44e56f01f2f56e061f82b01aa91641690a5065d42982d029c01b3 0x107aa4d2c1f6300da96104036a58c1077843b6592010d964380436550e010d953180418a2733072c01afe7fa062901cbc0ee6b2badda810669c023536e07bb419a04fe066b1fec1c647f2079bc18e5769d281018bd8b08d9a079941c34077841c7c071f81fb8137074062e9ce0206281fc1fbdd881c620728019e273e07ae41de373706b8018c3f84800232075a58b88ac8cc8c01c33077801fb77371360dc9538041e7d601e63071f0da81c7a72f07ed01c818b8072801de300da985043fb6a20172b0da9538041d2306aed7a8b25476a13d76d079a03c41c3d070e41c377f646a7ec1e500da65204036a14810fed938040371958106bc55bc37150e01072b9ec55329ca81069f4581f841eb4070b64f618a81076dc1cb07f100032a1cc10c05be516d41eaa070cc05ff1fa070901db1071b1cd41c6a071b8192a1f2cac15d4067adcac5076b803594c81069d83fb54e01078e81e34d5ec84a05bb459818f9001c777b5a8cb76a0436a19601017dc7f02078b41bfc076a41c64701c6a076b5aedbf01b78070801c240769c1dab078d41c747be7e37b97bf7e1007e07e87f46817d87c41bfb076a01c653330718dbe01f7d0fe6c18a10759c1c69071c41bfd63573807ec81e7e6f67b773607efc1cef06a9c1867077b872825b606bc41da6076801be70726ba3c01f717f1f91fc5f506fe81da7))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x173b079901ee2072d4066e2771fb2781790b6063f1ac018317a407a9c1c7c06fd81ce206892a772de8107891de11805844fc1a6762e078e01afb019bc9c59b09d85dc2d018fa071d01e2107fe01cbe771072f01e81ea57dde02060bde881ca2073801a2277e07be41e2377706c8028c4f8580027227066e0738561340b3071cc1e20072f5dc1e07907a901cbb00eba7504ea81cb807fd05d418f876d060b81afe062f81b8b072801cbe07bdc1e21641c760f1433633281837d9ea86a0767b29a8112c7a100feca505cb9ea81a657ad229077dcfebaa04ef6993acac1c64eb2b0773fa9a810dc643804023f26826666406f079e82072d41df8071b45b02a418ef071a41df6072cdd994072c4e841feb072ddd901af50650609418b5304a83e9ea037a70fd7a4728008f899c99598c5ac2a018ee071a01df5072c9d953072c0e801fea072d9d8c1af40640609018b42c4a41b81e790f94a314182f060b5e9e576a0e8195dc64a05e903e990f2cac17a0724077d01c690098d8fc9841c64077c41cac063b859c29018ea072b9d84f37c07f981cb273f06bc01801820062c0706a072a8a076a1e90b078f41b2c073a01ab606ad0cd837250e0107bc036a1920194c872a045e0ec0191d925329ca8107377b0dca84804023d23b26063923e07e070f81deb072a1cec9064376072981fe0161063901cac 0x5981ef01e828247e0066a419a1ecfb76a041ee8077171d9ec65a045cc1bb60a3061d93a01f39061de4f698a81a62cb1b0402aa078b1a98ab4aad0458076dc6b83ac1931062f5f9d60619d6b81e382fd076ac1a3977a7a324746c08283b072d59b19a006a4078acab1a94a88aa5ea49078dcbf01a387ba23a281eef061ed5f4369d0e015ac281f2e061c4fe369facac10c1e7565a743a0599092c0065c81b6c065c58ec5e81a7663c01a801862067fc1cb3874eb2b041f293f3019f41e242a567e2a227b67c401daf1a60e3064a418b57bf7a2209a74cb2b041e2f2f4068c1ec88c81eed96a743a041ee6061c9690032d09412c183c632218f698f2cac10c183c072b41cbd06ca41e6c0a6310804196a010f98c98f18f81b63061dd8e0027b6770bc1c1838241da6071d81ce677d078a599c027a27d2206760bb181837101838201da717e0648418ad7b7073a4ecd8ade9d8d1e89eac2061a1dd81ffb009c19d07fd9cc9d49e98b1195dac262f06d807076902e85060d999c5f419202e906ca1cf90ed8d58d0ccc026f27827927527427b181da30b91018356660728c1a69069d58bdfe57fdf88ba19bdab01964079981965009b81df927327a673277141da20b80c183466517b063f81ce600b7635041ca506fe41efc3af7787720a62e606c8c1afd06c859b41e240a0ac1962061a1be81963) (cond (Nat.blt j 35) 0x4187306fec182e07900d498062cff6990a41dafb76a0403fb6881076e41d2307ae0701bad225068bc582f451ba9653f2b9064ed9a418af008732505eac186a062b418b9074841bb53ec065bd9e0025504812730dc941804307ad01db906fc59fdfec1da16f96fa0659e53298e815ab2bf061a8048bb01ea46e86e53cbbe1d36cec14e5077a94edc9d6a41ce4065919f1fe1bd9bdc008ba818fd0086e32e96e530bb0f072f81f7b063b018a60c1f230da9548041b6163a536073a419ad6b462e077cdfa81ce36797f56737b86307e1077a403c62e7071e81af651dac287c06ef01cfe065a41df26b40023c1de30020a1d00101ef60052e6068f0015aecb94187e0082e4071b8020b841c79007071e80181c7b005075b801c1f2e00607cbc0141f3000407cc400c1f680020a28002b92b66b21ba0f7064f41901de307784188187370fbdee02072ac1c37073fd895f8c1e64066c0197b5fc6277a66267af076dc02b56b12b86cfb83d81841872063077801de21b9064f01d24063a1fc9c302838073f018367b1060e41b6207b9c6061cc1ce4074881f3b07bbc1e650669c6803f6a56017e5daec86a05a801a624237b71fa00dc864076bfb1a8106906701ab0accac165de076f46d03c419370638dfb47060c41aad66e060d01ee26723e9701cff0a0cdeb01cf7472060e81d2d06de41b436950e01 (cond (Nat.blt j 36) 0x41ae806d06f07a2b406a8a5769ca81478001f01dae07d84806a06d079070f1bfc0643071bc1c3b076c41a818c1f622b1078e698f6c6c106f001f3c6fc063078ec8a0abc0078076a9e07cf41901f39241a8d3c37255201177081f3a6fa0a4061075078f429419576418733400684073c1c6a070d819819419de741a5600a7325056ac187806fad6b821b806b403cc1ae158400525695ca72a05af01ac3fb652010a1cce00db0182601d9cdac2d418af002a3b73eeac1001fc18a5001f81aac001f818a2001f419b201cf418fe001ec2995fc00a507a0648000a407912c0028c1e0192801ce028819b801cdc2849dc03600a0061a8007f16000280198007f94ca73a04007d06c001fc1b66001f81b67001f9cbd5b8007d72e56c001ec1ce6001e81ce701cb41d2c01cb01d3100cbdde4032c7a4001d9c9d59c0075726563001d0ca498c00690639c006c6ba0019dcfc00684200019db9000647a901f0d95218040743254860100c810e80069061ac006200431000400616dbd8195f2ff4c198bf1be01e290789c36740da941804ae4d06f814c94d41828435060add981838060fc06f40632fa6f62fd7d16c185274a078941e275682dd91ed418740638f6bf2e28106ef81cf20d954180419776a029aa5784182507ff89f018e00ed94180433f094da63a05d84197d060cda85ad1a883858fc19f0 0x1003081d000c28400c1fbe0030a4e000c1bfb002071d80081b81a81e41db7072541ead07aac1c1fac1916062c59002901c01db607d941a8d243081d01e6a07191c9c00760627a97aa001b81f637d468193606010c843b7252010650631c03729cc1001e419f90ec9548041c3e))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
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
