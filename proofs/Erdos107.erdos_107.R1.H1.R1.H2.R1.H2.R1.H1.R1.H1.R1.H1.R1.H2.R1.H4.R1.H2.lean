import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,false)],[(291,false),(18,false)],[(291,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004f04f400000bc113d0f413e0e013f160987b42b040261d541b98760906e61d9241db98769040261d9410bc0bd13d0a872180432a1ca010ea8728042b002d0c941217640a0485d5028106b0a7985b43b06e6190241caedb9a0661ed92c1987b54b06d9084241dcb640906d50842410a864280661f2dac100543250429d50a01a8edb6a041d950e01fdb6409076d950241a7cb65a05b0f8063ecfdb9a041983b260e01983b42b0400fd0fe0b40ff0e80e90cba878042aae5750ac112000db941043b43bae5bf52c100fd94506e5bb52c10feb98804e187ecafd9b04928beb6fd4b0723ad9681001d03b2a1e010ca8538043b6ea201ecfdbaa06a16d0ac10fec8780432148601c8eb95a0400e60e70e807f06b0ea0a00eb00ca98406a32d9681caeb98a04032e5941a87cb6b0402e594c10cb6528043b6e62010edca780438c39402a14d010eca758042d43b2e62010cb9838042a0c860100a875207b3ee62810b187cb65a043b214e0185cb42a043b721e010a8521805485902c1db96409060e590a810bdc85d64b04c342a595201879654a0772a582410a8742804025d80c1421760b0402c2a81802ac3b6e56010ad0cb954806a32e56810a854280595084241d54210906e5b552c1009654004007d07e07f5828000001fc10a0582861da592c10a20edcba80400001bc10a1dcb96290418c1900190c9410640076422061e590e81a96b42b0401d0c941736d084241739642a04036e514100974300432e50e01001c470726a1ea59681074421650b076e594241001a41a81ac000013c106b06c00000af041b36ea1da4100a875704036e5941a75b42b041a41a81ac032ea0810ecba880432e9ce010690edca88041af729d4a41761d698ac10ca96380616a58e8187a963a04214c8601087321805cea58a81b96210904019084c10a964280402e590c100b964504036d90c1b94210905d4e50ac17c321d4e0100c876306e5b50ac1fd4210907b508424100fd645072a7b52c10feca7807b2ff52c1ec7fd6b05d72d0a810ec7538040000000f04000007c1000003f04000017c1000009f04000033c100987630432ea620100000bf076ea5da41dba9649076ea5824100a975205d6590a81421960b075908424175a942a06ea7592c1 (cond (Nat.blt j 2) 0x1007d07d45dc6b2a1ee56c10c7e04984c87ec69801f11a91f31751f41aa1f51bf00b9657045ac48c3dc32a1ce011211751f617f12ffdb9649044fe1e594e81122dcb9649045e80194c9411220cb9538044e83ec3d878048254f50ac1c8ed95a0448001e61e70ac1e817f1e916b1ea1a01eb0edb948044a03b44bd6542c45b47b46d980ad5c69c32a1d20100ca872043d829c2a03b6a62011310b75d8645c5a6ea5b6d2c179f0f5542e02edb0be0e10ca94380402a59041da9fb4b0729b6d2c1a85db4b0432150a01c8edb5a043c832a5960106c0ca653805eecfda6a043b194e0107200dc8650432194e01ba865490432a18e01006c46c81dc5a86d04d86d45ac6d85c01c0036ea14117e17f0790fa07c1371381b800edba4046804a41dee61d52410eda878041c44941ca1da50ec1875943b0428bed0842411390763218041d4c86010a200db54504036d9141cb6db4b06e618ca41853942b042801fc28c3b72620100edb840661f6d2c1c96db4b06e61952410ed863804036a19c1a65db4b04a0fa0ea8538041e42a194e01321f2596810e70ed9658069f259681170c85db4b0438bb3f66281d96fb4b04017312b0f712c1770fa5b2a36d6c1a8c965a06a3b6d6810b3b965329043aa1ce01873942b0429cc86010fea878069f250e81dc9fb4b043a994e01a7c653a071976d2c1eafdc6a0400e8caedb8a042f44f02dbb3f6e2810ae003945903e85943a05a36e7d92c1fdb9609043c45b00250c941 0x1009f49f89fc8d8888a84a888fc3bca8c894a942f04068a97db6b072a76dac1173388948ac89c990027a27b16027c27d1ff27e27f00db653043d03b6e5e011bb0fedb98045cc9f49f87fc9fc32d90e0116c220008743604984a908ac8fb6d884241b65d64b07f6d94241fed6509065ced8ac117016d16a232a7b5ac11a50ca9738043fb26201a97b54b0725fb5ac10c9742804026926a26b2221ee26d26e0eca988045ec1d85908a9c26e270dca97690402a1d8c116a0e50a974280402a5cd0100a9732043b25ce01483b29ce01c97d64b0729f6dac126e0ba44023e23f1242601f72611e32621f82632651e51e600432170499772d95241dcb650904010840c11e90765408044e47bc2d4015040410054313047848943b6d9201db65109054dd946811e0a9b643a046e401d94d811fb0a93218046f001d90c011e093b642a0402dd08811e00edb93804036dd1411bd0edb738046f9cee50a81dcb9609048dc02282290ee1ad22c22d00542130401d484811ae22e12312600b654506d976d2c10fc87edb6a061e590a810e872180402202212221b92231a52241ba225485f07b87bc5c8f2271a71a800ba9670489c5803b6d96010e91ef1af507b85943886b69f2e5681072161075dca8769076e58ca4100ba9530432e54a011b500a975004025948811680875218046d08983b6e9e011ff1ad1ba1bbba6d42b046f07a87ac7987b07b479c3fb2a2011e71ee1ef1f01f1)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x100bb0bb4bc81c41c81fc02eb2ec1b12a42702ef2f01e70732bb14ab48b81d4bc49ccbcc5a9e1b26c29478029c3e47bc2ab25f552c126b1e71ea1ec1bc0ea5a1fb2da816325f50ac12e32be006b49b0bacbb3f6d9524126e2ee1e61e3db6f54b05b00ba4bb2d94842412802e22e31a82e427b2e52672e627c2e71ae2e926926a2ea0a70a81e22781bf26c263cb6d54b04abea2d90a810aea8b643a0432a086010ae227218650a042bc8c0026194c10b0dcb96590469888c02ba2bb1a02bc27323f2be2742bf2771a527c00ca980047e112bf2612e10612204098c9a4191a2a93032590a01fdb97590470710690730e5b97d54b048dc6cc6d86e06a02a5c8601b97d42b04aa8ab0abfb27f5ac197cb42a041c402b12b21772b32b42362b52b606a0642b72b82392b91e7a97b42b0419019819c325c86011a11b11af1ac1a9064005d08ccac8acc8d8adbfb595241ed6f54b046b3d50842411a800aa8aacab08bcab8990abc99c3fb6ea012af2b144ae08fc981864c2ae5f592c10647c189e061706f802a722c2ab2612ac1bc22f2af00ba87306ea1d82412341ff0780681e41e500b8747041e6e1084241008432504623f00db975043f032e5ce01a87b64b04a2c8a49a08d5ce594a81235 0x401ee2ad32c2e232d2e52b03300b033700d65450428089c2a08902a84875948424100c94c98af8ca0aa8ca4afcca88e80261d4c1875964b04ca4aa8aaccac1fea1ed96c127c00754260452b500a976504bb42a498c2f0bb0ad8cbc7e07d8bac3983ad0e1d0a810ab0ca9628047e88f82ac2b4b9c7cc5f42bc4b02fc2f488802fd2fe1e32ff2b63202a23213221c8c81d4c8cc90a90a94c943dc1d9486011270f70781f92761fcba96549043807dc8ecaf43d0aaaa1ed0ac11ea0fa0c872180450f71a22e20a10a7b65d42b05332706b2ee2a82f0401a02c82a8190498198bcc2dc19c02f72f81bd2f92b02fa27c2fb2b12fc22c06f1e32fe27e27f2ff073072271dcb87690540701e6a87b43b04af882350ba0bb1f52ab1f227f2765438038d707d0e523e0e726883b642a043a03b6e0e010ecb838046f48e98cb9ed6b05606456e3590a810cb82180402ee2ef1b42f02a72732f22f32b05858088c198bd09d8bd85b44b4d2c1de5ced0ac1081d430782772a32fc07c07d07b747b429c7887a82a43ec9b841f10ac) (cond (Nat.blt j 6) 0x100dc0dc4dc8dccbd4dd0ca8dd4b8c8e0bd81b8dd8ddcbe0de1e2fb60de4be84b0bf216590e813383372ff584b4488cc2e9f596c100c873404ae450ed6428041f03f83b45e92ecbfd6b04d8ff595024136023c0b70b600da4da8dacdb0dbcdc0dc8218036836922e36a32136b2ed36c32236d0f80bb00edb6404db4db8bb8bbcdbccdcde190613cdc0bc4cd582672ed3342f32642f23723302e81233752f70b273a942a0439cc9c2b2e9f592c145500bf4ba4da0bf8da570ee2ec36c64bbb23590e816cce88ed65409048d02b82bc38d6d97e42b0765f992c1fe42109072e7f9ac100fe6450402222e136036123c97b654a04b8cd8c8e02f0f21100ce8cec880cf0bcccf4afccf8bd0cfcd80d84b84b88d88036ea5413623642f62b23670e1db6532904ac83d36ea5964116c3200c9653804d0fb0fc2362ec749650a048c8aa0b97950842412b50c83218043c41f8bd02d018ee9f552c121a740a0432e88601bad642a042883fb72201cbfed9a072365ce81d97e54b0401f02af32e2e432f2692b23321ee2bd2bb2b90cad0ae82d42f42acbe81d4aac89c8a88b07f01d81dcc80c84c8803b591410bb1370773240e8078 0x403af3b02753b13683b23343b33693b43645ced4ed8cd8cdcedcbc1437d37e402c05d84e0bc81dca9ce8002ea61c12212202721ed22422700a876504980920cf08908a08a46acbb4dbcf4502a72aa2ad1fbb965409049f86b07e61e990a8187a942a072a76d2c11ec87ca96a04bdc7d323b6da812bf1eb2631f01f222d1f100caceaccb89d82c8dbc2e803a53a626b33e3a832a16313828580eaccb0cb49e8025d8dc116410a84a905a4a80b9088cd986c85982fcaa3725952410ec96380403a13a233a3a43263a533b3a636f0fd12a3a73283293a92fb00976470459c9e8c86e5d04241a87b54b042f83a1d060107f1292792bd17b3661fc1ab1f80b732c2a10b113c0b400988c84e80cd8e84c90e90bf8bf49e49f36e59524100df0df4bfccd0aece84cbce90abc1e4037937a23f37b33237c2fe37d33337e00a87550402a1d44137d37e2ff37f0733327ce80cd832ea0e013360fcba880402a60c8132837f14bb4e88cab990842413a22ed23732a3a412f83a942a061ea50e810ea7cce8c332101ac9c49b85ac1b03d03c82844841901941992))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x100dfffb29da4132f0ca753804824a00fe4ec0df0fecff06d06a86ccee44fc788ffc79c9d86e06d8db9094a975b64b0402e5d0c116e0a97538047a0ba47983b2a16012213bf85a973a04bd85fceeb6dfd92c1753b62b043b6dd60100fb8fbce9cfc4dccfc8ea0fcc5dc02e5d90116e097321804ae0dccfd0ea4cac8887904cb2e7592c12a03bb371364130a8b942a047f4d904b543a516c12e0edba58046be96e5ce8124294c8601367538742a0421d50a012f9a8b975a06a16d92c1754960b048615028100f80f84d94f90de8f94c84da0fa0cd842f5a8b654a044ec32a10e013380e000ef4ef8efcdd8f80f84ddcf88de001d950012fd3e23e33e406737c0683313e53e73353ea3361780a213d0eca9b654a041a802a508810a80cba42806eb59528107036e0661680ab0ac0ad07900200ed8edc9f0ee0dbcee4cecee8eecef0ef4cf4cf8ef9e22ea5902413bf2272ea12d1f4ba8764906a5b552c11f32a43343622b02a30ba2b30bf0bb37c685e0abcbccdd6a5b592c11b21b00ed13a1250b823bdca9649045a8b9c59459f25bb52c11223a71210b9163133 0x100f99195198ddc9b4af11a4d88fc0ec89b0ffc1a81a404604614623f93e54652633e61a84682bf2d0c0706e26e06f428341b7725d524146c1fe26a0eca828043b2a0e011ea2e5ce813addb9754904cf0cfc043a43b3bf43e3f443f1ed3e046232f4693f72393280a43f50721ecfed6409046b04c4ca87850c0021c84811a417b1a5a8b652a041c0ea01c49884464064010d90dd0e0fbd0e4eed0e8fc10ed0908d4fe10f0c890f4ef4ef90f8ef0c90f80f84280fc46e0f887848905e01b8ffc898dfe96d90e813e52273a806f229214dd90a8106f2ff1ee06136837c07222c17a1791751771780741fa0730750703b4010d4fb0ee10dd0e0ffcda0fd45ed0ec78118bd908424132a09c010c50c90cd0d0ed90d802a61c412a223c3651a84364373b84381b21eaa97b64b04ef44c47a032a60e010ca985806165d0e811b8839742a04fccfd0dd29ced8ac1a8b743a043b69ce01a75d64b046f94e5d0a810ca953804c1b91bbed621090727b6de81b75d64b06a2dd4e81753d62b06a56d92c100db74307b5fd92c10c954280727b5d681) (cond (Nat.blt j 10) 0x1011e91ed1f11f51fc19c5b12812852885ad28c869502810a60b8011e11e51e90c51ed1f11f4ff91f91fcffd28372e5da414a03f74a6a9b973a042c818c02a60c010a23e84a21632a00c5a05a45abb65d5241011cd1d11d51d8fe11dd0b51e0799b0053212044b11e11e51e87e9085902c13e247a3b22a8bad652a042a594a012a416047a4794383e83f53ff521760b04cfc8b0029c848142e00a7524043fc046f470447911cc1e11e98011a91ad1b108cfbd1b91bcdfc6c8fc02d08949b51c11c8798ba42ac39cfa8f90298416b43742f22643647964d887dc8ac8a420761e307533f07707827807936e43207b07a07c011a51a90891b0fb91b508d1b87c81f47a81f8cd4fc11c5098ea09fc984fc86bc1fd0e4fbcf891de1ce58ac11ad07f3e227b1ab0b24231ea1ac0a022e0a10a90a23e80a30a437c0a50a60a70a80119d1a11a50811a8fb11ad1b028d0a46bcfb49ccdf06fc9a91b51b8fbd1bd53f120886ea5d52411ff65a3b90f83af0083212050b469c6a124352e03c325d4e010643f3107e07e8c13c3b543b26f422b75d42b041b32bb6de81 0x1013c53c93cd2a93d11d93d53d8bd01804ec4991dd3dd3e11e11e53e4db12c0bdb2a1d8e41430fdcb649053f91f92a83b7296013663e74bb4783be126266dcb63290553be3664b50953218044988e01aea16d0ec117da95b63b0448e9725ce810ea9758042a61460107100875120432e61601517640a04ebc2a54420143f95b721a0434b84b94ba1baea9fd6b04d1c04794e3465467cb7d42b06972dce81b73d42b06a3b6de810fea85807abf726811f3012e52e91c92f10f92f52f90fc48d1811853841a4ea918c298ae08951943980261c8010a14a14e54682e34290a298b652a043aa086013f9a87ed6b046b48a12b08881e8ff88c078079e0ed94a81b8d652a0478404b24b34b44b54b64b74380fc26d4b84b94ba0f306946d4bb13d0cba858051c44f49bc3811c91e76e9d824142a0804af4b04b14684b24b34694b44351f74b54b64364b732e1774b827642f26d26b0eb4700652302a71bffecb969052f0af1726f4bf16a13d53a942a0432e94e01ba5d64b05d06582c10ca7418042e0c86013c32950a014731350760a414192eb65d68116717a0a700d9743072bb5d6810a8012950f12990a129d2a0025d4d410e1975d64b041812a10a12a49caed97a041fc5a12b85c432dd4e01065bad942a04032e5d01ed9f64b042c85be0ee50a81170169)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1014dd4e14e53c14e92f14ed4f0ce92f4684bc93d91dd4f54f92f92fd4fd3c802ea5cc15653622ae0e04e03351230634e2008753004ec10b819c2a614e014e34250fd859642a04407fa97ed6b041f53292951edc0fc4a333d4f01d0794a14aba9ff5ac1014c14c54c93a54cd2d54d14d47a88a0a8d2d9346c4ef514dd2dd4e149c02ea5dc153e42032e703e0ea82a6086014bd40c891c41e11fcce51f93b149d902810ea753804a62a71d4e81551d11f82a60c6010ea983804c6148281a9edb7a042a4c42010e493b721a06a32dd681066014952f2a7b71e81eafdc7a043faa6201013fd4812e1489490fa92942a1d4e01a8cb97a05291495194036e5cc126900dcb9704fb11b8025c848100dc9770518832e48601a8c753a06e7594a81c75d42b05198c8004f44f54f64f74794f94fb47c47e2e22362e443d46743c3bf2e82e6013cd3d12b13d91e13dd2b53e0ac01891e51e91ed3ecb8d2c94892b91f91f44ac9ac32352752e50bf43c0b8742804b984b11947fc7f4ef50e9a0ba222221 0x1015c15c55c94a55cd3d55d15d46e8dd52c14bcdcd5d95dd3dd3e15e028d4acbb1581b3e21a837c2e84ea1622f20fa4fe0087422054881f14ed4944f8bf05985a030bb0ea8428046c13b86a85a1d0665c5912dc58d4d92cc9015b55b95bd3c95c55c889cbf53d55d53ec5a8be911a86834384b51634b64b2b9d654a053b06a05987015b54915b93c15bd5c0cfd2b8db95c93c93cd5cd4ed3e44f662d95281985b64b053a53a069458c44b213f0610631680663c02a60d8133893b742a0405684ff5694eb56a56b52556d4ed56e444844faa0ed8ac12c1885d85901bda2e5c75d64b0403b6e5010610ed975807f72d8241dcbf64b041a1086d82c13be0fb4a632d0a81014fd3d95813895894945dd3904ca96dd0e81172df592c1541fadcf58ac1014e54e94ed3c94f12f94f54f868d2fc5b82a14fd5813813855853e0cf81a91e55a13d01b0ec538c5c41b419c3114841b85cc38c7ac1c04941d41cc3aa616014314230731d24290754b423007652f07707c07a07b) (cond (Nat.blt j 14) 0x1016894ed69549d6994f169d5b8e947b15c95854a54a96a8cbd4f4bf8c914e05c4be93f0a902c46f4cf8ab4f0cb8438053a930c6f548478c99c294de46dd6bc49cabee35952813300ec4c057f5a15385a25245a35395a453e5265a753a2fb3212f74f90ae1ba33b2aa06c0cb85380441ab0fe1a90a23761b45ac1bd1b51242ac246f8ac03a6e3650a81a8ed97a04484057b57c46157d53457e52057f5355a00fa875973b046ad5a14e568168548548968802dd94014ff4f3166527565564853962b0401d50c414774f716911380312136f1ad1b45a50fd4f62a5b85d64b04057557657752e5784fa57952f57a2f656336053457c4fc57d2ee0a21673694b856133243e3223651a16c1c851284e510057457557652d5774f957852e57906133233137753357a4fb57c00a873604d8d58c4e0bbd5843f53b4280cbd4fc8e4bb05fcc813ccd9d2d991af985b62b045f45fc68e4edd4a8106e1244e1 0x4056e5b85b956f5ba53c5bd3ad1eb5e3147b0be005b456d5b75395b856e5b957356f3305a453b53c5bc32c52e3362b63600e357d2bf00973250558d5fc688d80d92a1ed8ac10b60fb3aa1e85e0821960b047a11d6a2e50e814f91362be2e20fb0fc1ad973d62b0531345005ae5af5b05675b15335b25b31e33b15b45355365b60097635050943f0a56c3b24ed4265751e713c00543230559cca02fc3804aea16d8ec10e300a5434047894913e81c95e8cb05d8ab0321d0a015335751781e21335370c7a5cb94a055e51b01b593640e106e0eb3690ef0ee0f41a50ed06f0169d5816a96ad6b14b96bc19ff721da410670edc858053cc19c05a45a55a653d5a75295a853e5a91b90f352a4e53a71ee06c47052b52c5ac56357453f3203262fc4fe2a60b31bf5320a9843804ab862e80d4d540902381700b04ec1b037b2b02b138ad0ad478cb9cccc7886fd48c4)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x405f25f35755f45aa5f51605255f75785f828ae0a895e9098c86813f55b55fa6205fd152cc05ee5ef5f05a75f15735f25a85f35f45f55755765f6178cb9db6b04f9508c88d6f55997ec02ea50c15664b085a943a044ed698db488cbb4dde96e50e810b62245bc0c02e5d5013fb017a96857ad5b57b16897b4fadb2325ef56f5f0554a502731385a82744fd00a985204abd7e15ac1c0021d4d815afdb97329055d4da16c49cc6d1324ef47ecbd57cc4e4ef04e8eec4e0fcdc86582c11e1a5b942a048a89f89c9691500d6525044f49d56d07ac58c029d49812292af22a5611fd1752b21641661e01632b4cbfed7a07235d4e81d75e64b0405bf5e05e15e20cb97580458178d790513e5ed087e0ed94f0adc89489088d7a979d4c405bd5be5bf5e01ba5e25e300dba75057ad5ec9d57a179569005b957253e5bd5735be3353bc22357457b5615e15335a942b3e55a733b2bb3655a21d5a56946a1690d98da8d8881b01f44ed1fc1221b21f6753962b047e94e07d0413c47913a1b700dca77046c47805d8f97b3f6de815b4073 (cond (Nat.blt j 17) 0x1018b58b98bd6c98c579d8c97ed7a09e8eb96d58d51fd1b05408ec32a146016504a75bb4fc3330d3dd1815f85a15893f4cd2165c8681378622323652018b16bd5b53fd3f47f8062962a5e262c5ae62d62e23813f62f5b05b16311fa32a4f907d5b84a1ba85329041f81f44f125682665ea4a333d018a16b18ad7858b0c951f56bd8bd7d93ad7e006266285bf5ab62a5e062b2705e12735e85ae62e47823e6354655b01f32601f2204f13d96d51f528578ca4625f74ea0c7642805f6cadd1971fb6da8127c46727d0ec8758040321d481ecfda8a043fb1d601017fd69188d6e58908b4c2695ba26c5a762747123737762e0eda858056a07aea1f6dac12371ac1e94284785ac4ed3242783a606200db963058a7fb65924142f56d5314ec24c8f21fb5ac12f25f13265e3973d42b048017e15f57f16c97f4fec1ad6818817a019514715e023206d00854340401d50d0100db9610465b023322d36d22300ca852047815f978078ce84dc0dd95b872f63a006c5bd3a537d652d54a83fb21601173c8ed97a045dffb6582415ff4b55a45a24fb 0x1018f18f58f97d57859817d99858ac9c57f8e90ef59918b53c51bca997dcaa4b3b443a62c1149d1c16b88896914b4d3343af6333a9163839721a045905996b1198eec7e432a0c60123a018e58e98ed7c98f16f98f58f95f0f8d7ece858fd98198548d4812b0ae8c854c429d90a0127d1d0d98a05339dca9749047c8a8d4a08804a8fc08a94f56808dc21a13bf3aa20dc806365bb63a63b151898f90d169d8992c51857957d08ff29fb5ac132d62c1f31f4018d18d58d97b56e58e49855dcdf18f044fe4fb4a74b343f2790d0c8f9d4a51887d8fcd4e0dbd4d54956947f45f849c06336346355ec6365b86376385f537b63963a5ba63b4b21bd66216062043252127d5ee0a60e8753804ea90c12b4ee9784e94db03975b42b04cd47dc7cc7b0fc0f914d54990fc063063163223d6361ed3e63e45663e93ea018bd3d58c57a16d18cd8d12a17dc9a46f97c56dd8dc2918f96e5a3342432a1d6015e94a02663a646d1fa2420a15fb3634a93b63375bd3a162417a6262e00f74fe16417416e)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x1019e57f59f58818898918a198406776785fc67b63167c4a33ef4f06656666558d9fd9a0025d4d01009864705153d2bf4f34a84b35a900b984104bf958880c4c96dd4ed88c036e11414ae019c99cd9d18ad9d57dd9d98b19dd8bd4f4bdd792e5f50ec100b9755058fd9d99dd7dd7e19e13ad2940350c9416601f95fe3384a66651ab14ba9f5e0293b429d486015715ab203155d4626a019b59b99bd8999c17c99c589d9c8fd98f0f952812ac32a1c6016735f36740716295372f15be5fd4a24a15fb0fcb98804cd12896f21e548681a95b42b04032a1d0106e479571db95329058f498f2dbf52c156d019959997f97a99a57fd9a986276336381d9b58e540087534058b51892fd7ccafcfb47a01a54bd1e0ba56d87981a96acf9d6d51bd8889b403729d410d1c4263963b63e63f660661008805b99802b406655fb666669caeb97a047855b58dc1a0063f6606615f86625e46635f966427444f8199579979d99caf19b97a402590c015f162f4f34712a85f94b02ab22b350f11f4c62c2bf4b95ed0c9e96fcdf8ea40195084157f2ab6225322bd 0x406a96aa6ab6ac62e6ad6ae6af6b06b16b820bf16c56f97b0bcc242a458d07e5ac9194ae19c49d8ad89bcfd18a8b9406a86a96aa6ab62d6ac6626ad1dabd8c1ac0bec7e16c19a16f5add7acbc9166567667732d5fa52367963756c4fd5204ae4636b266d23a66e219bd7e59c19c52ccb0e40ed67a22c67b22a67c0d2d8267e5b12660ef152a4067f6a26a36a46a501a99a9daa1aa5aa9981aad98dab1ab5ab9abdad4acdd6d90a815206346b26746760c32e9d6010eb26267b37c2ad07001a8da91a95a998a1a9d8f5aa198456aa62b6ab4af5ed5674f84fb4a963b6b34a54b067a67c01a89a8d5a1a91a95a998f1a9daa5aa9ac41d019092d1c59c19c53e99ccc36a63d6ac63f56d3275f46334a81a54e05b56671be608d002a595010a96538057c58bd6aa1d650ac14fd0a9521804d9d1e115b2ba8d65b0594f50ac16726735a85d6a55fd68f6ea152414e15aa5b35b5019e99ed8cd9f57fd9f98d19fc99da81885a895918816f59a52c36e5d924166a0be66b) (cond (Nat.blt j 21) 0x101b85b89999b959edb98791abd6adba56e42a94d16999c14f29fb6da811b506e53001afdb81b89991b8db917116adb9d9f9889bb87b12f8026190c15b9087856b54c56f568d4e59b406bd5a36766e06626e16e25fd1306646656e53fd4a263e5bd5ba01af1af5689af99d5afd985b81b8569d42f143d6e26e36636646e462467b3396eb66607f66f66d66b098bc7a58946b8416a5fc12f3fc4a163d5bc5b901aedaf1af59d1af9981afd9d5b81aa5aa98b59e1699343c2f06e16e26e35366ac00cb984046b01899a55bd6ae9ced0ac10cb87380435fc4784bd5775f65a55e5b87d42b05ab806b66b76b866f6b963b6ba6706bb6a4628009753004d4365a06bb63c6bd4ed5f16745fc5fd746ed698a2a62ff5f5670cb6ed4b07fb2d924142b6aa5bc4201b800cb982051986e81e0032a5c411b84671ba4241bc6224bc1a51bd1bb1a74a1b93d42b042a0c42010cb931804c654828101ab1ab5ab9995abdac1999ac4ae5494b859a55dd9e99eccc57f9ac98cdad09c99f19f48f14236115858dd5f4188fe0fe5a89a8c19d7b189158188803aa610162ba96ed4b056a0b5ad373 0x406ee6a66f06f16a76f26bb6bc6746f56be5236e36e406f0a35f80a85fa62a62f62b63e0a063d5f06e76e863863a63b01bb1bb5a95bbd9c5bc1a99bc41f16d1ae9aed8f9aa56dcdc5bc99cd9d1bd01f9af59f5af0db49d9b89b8d5a99ec1925d0842410a15f60a65f866362966166b1272b16b45e95203b45226285ee63c6e563b6e663663963801bb47b9aa4d9406e96ea6a26ec66e6ed6a36ee62c6b76a85b56706f11a74720750c962936456567801ba1ba56b9ba9a85bad9b5bb1a89bb4bf51a4181bb96d1bbd9bd9c1bc0d95bdd9c82ad9edae55f46d06d4a35ad81d0da46998acec002e610c15b14f31c2c0cc589c7e558d7819d96e2616d0ac15ad4ba4262af6675e35e64ab1b92306374f16a40b61ba1bb2f300ea7650402a5d1413e51e25260dae9aedbea6fd4b0479006e26e36e467b6e56676e75ab5fe6696ea2756321ee1ec1b862b5e81b91ba1bc1bb2a01bd1bf2241be))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x101cd9cedcf89627623c87d42b0407347357366ed7376b97386ee7390ea8758059d9ce5ae9ced5a5ca9ca402a1d5010a863f0a963d00a8532059bc02a58d01520219edcac4ba1f2d0a815fc620dc87649042d86a9385cb93a04025c844100b9325076e484241003fb29601a5c963a052ecde007267275ec6ab72a6e072b72c6ae72e5ea6b96b76b56f8753b42b045a86b42b76e5d82412f167e2b473367647d12d4e02f501c8dc91c95c9daf5ca15f01edcadcc9c0ac6f16f26f40ae6db817b99d54ddad19a88fdac8ea1685a22660809be973ec5380a407a0795b701c89c8daeda9daf1c9dafd7b5ca99a41a4694a0a467342b4fd0b55ef483114dc1c199829dbf17872a3596c16714c072552421ca19c4962901bfdc81a91c8dae5c9002a1cc814f85e96a67265b40650b0739542a041982b419c32e5c6015bb4bc520625b95d43b06e57592c122f7290a36e937f66c6eb0c06fa6fe53047c52e6e201be5bf42bdce5486810a87108042a1cc60152a5aa5ab532640b069f2e4e81064719320a0406f36aa6766f56ab6f66301be62d6796f92a167b47ca9cb65a058b58f18fd3cd8c95ad9859fc28d980bb85d42b058c96b81c97e13cdba56bd8f321750ac1 0x101dcddd1be1de1b6fb1251d8f8390abcc9d90281078859321a0432e546010a8510805464c828101db5db9dbdc99dc1bc9dc5dc9ba5ac1dd1bd1bd5dd50d58f8e956a5cf9888bf5bdcce48e4ce8bf1af4032a15016ac5e86fb0a72352a62a72a92aa2ab2ae2ad2af4b82b026601dadc91db9dbdc95dc03d0272a26f6ab6f27737395e76fa3e601da9daddb1c8ddb5bbddb9c91dbc3cda998d9bc5bc9dc9ce1ce5cee1da50ac162d5bf5dacd6f9784c6ac63e6331323363a36af1801d8848163973366163c6646635e7667dc96409059a03b258a0166a7c1800258c94101d91d95bf5d9dba5da1da58c58c1badbb1db18a18f16e56f17858adbcd78198178d6ed6fd98d8fc2954989dc3fa9d601a5c943a0697218e815fac86db4b07abf7228101cf9cfdbddd85b8dd89be1d8dbed8a5ac02a1d460172b72c7636e46e57655b80a46a472e3be2636216ec0cb8758041c96c5ad16d37261d24156156f59c8cdd480ed117e83ac681d64c86810ab3a972e4e811b5497e44dc401ce1cf5d836e1d92416286240a1) (cond (Nat.blt j 25) 0x407a47a573d7a77297a873e7a93756e76b77aa72b7ac66e5ba67c70c6d0855895919c01859d59f5a8188dd76f67879f67f07e07d6a86a56a301e8de91cf5ea1d819b9ea5eadbadbd9dc5dccc4f012b6f56746700cb9828040261c84101e81e85e89ce5e8dc95e91ce9e941f83e097a67277287a86bc3717af5dca8ff54854f889cbfc58c8b8ae5ccdba5dc58007642005bdc266a1277306e76e636c72e6f23b96f12a506506c01df9dfdcdde85c8de8db859ce1d658ec17247a566767306b6e716636a3b711da95f1bc2a7b6da8166966d67567d678a5c983a05a801d19fc077a77b73377d6ff77e73477f48029d4c8136a6bc6ac6657207a16635af671414dd4e56499a9d919c99b59d59d17e19e1367a501cd9f41c8077877a73177b6fd77c77d0760f077f6ff7207a06b87a77223e2ca87649055f0aa0d91cfcec5cd9cc8ebcd8d9c0aa4032d91415f272530aa57b8aacc9772d0ca413aa2ad2a92ac2ab0ddb1dadb951b4389af04c0b842c0aec8fbabf2e681 0x407b67b77b876f7b97ba7707bb086fdcf1ef1ef5cf5ef97a16b93f1cbdcc1bd47a95f1591db0fede8c4fd2d8d80a855c95d1ddd2887b92e91c92a129929c07b57b667b7b776e7b873a7b976f7ba7bb7bc73c73d7bd4436f433f5ad4fb72e72f5eb73b7e47a213e2285e71ed57a3fa6b572b4b522a4b93602e47704e000cba80050fddd11811ecd8007b37b476c7b67b776d7b86bb3dee5ce97a5eeccf56ad3e5ce5f896c84f1cf9a80de1cadbf1ca5ccda880372e54100cb96305a881ddc91ad8637e2b46794af6a36af854960b05cbc44e0a8ed65a043fb2ea014654fc01eb5eb9ebdd99ec1cc9ec5d9dec897b37b47345e37b53377bc27813656b76e37546c52546001eb1eb5d95ebdcc5ec1d99ec4f98314c86011dcc9ccdecdba9ee9cd5a90ddc3b2e96010fcba58052e4dc43fb7160147cc5d983a07b661da4101e95e99e9dcf9ea1ca9ea5ea9eadcb1cb5eb5ed1cbc3f428ce19c5266e122c3240736ef3765634222be2336ee1680dba19e99b9bfdbf59edce19bcdc8efddd85b827725a46f867267667e6a16aa28b07e6a96a6)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x101f9dfa1fa9db1fade85fb132ca24c8ddbdfbddb5ca8e76b6ef2f4421620b05df0ed47e1df5a9d7b1be58917e588c6e5cf01a9381d998fdb8c9be1e550e810ec1ea37e67b6f91695f153d5fda7b543a05089be98a9bf18af23b59681fed6209058f254f58ac15fb3661f17ef6a5a7b943a05ba807bf7e07e17e27e37e40c27e67e77654326a86b573973728bb0401d8df89f8ca7e67ae6b647847301d89f85dddf8897e57ab7ad6b547747201ef1ef5ef9dd5efdd85f81dd9f8486a20df8dd8dd91f91bfddc9ad1a95cd8795ea129159968d69c9915916895ad5a9e9d5a55b1ae1bf1085691af08c4fb58eddf92f16946b56a13812fc56b1dc96509057a41d9afc07ba7bb7737bd7be7747bf1851e37617e27776a57aa5681213ff09be9681dc0b9c701ee5ee99fdeeddc9cf9ef5dcdef8577b10789dd9a91d85f85ea558559dc81681685ae5689ad88b96954855f5c845bd68d6cd698376f7705680a96518051fd3894c06a55a0073c2e47a447e6ec 0x10018247bc06099ea018277bd060a01bc19d71d0f5ea9ead0dd7ec182b43906e77c060c5df5b9ddec1908874960b05ae1adc1e08e50e92f93c93cce941e41eb2fb662813a6cbfed8a041e761f992c1c5d873a0407fe06081e8818217b7060881a4185f45e9418255d034590ce44895f942621a63ec22f764760321725133775987d64b0576226bd7a02a56754362710a00e1359b50d15d09cc3803a9aefabf6e2810e20f116cb93d62b043c4035085417ef60025084410094213043b1aedb908b803650481722cbed64a0697b592817a50fea52805e8a972d0a810e40eb67f1f001fc9ea9dd9fd5eadfd9d55314b104e0cb55c887f97342f517a1277753e022376927a6b25f766a42b0750b6b87d64b05abc3902e03a49b1ac07bb21f592c101dcdfcd24027b6208cdcc4bc9dc88dcbc4401fb9dc9fc5fc9944f7ed7f57305667737f300987430537647660e901fb1dc1fbde95fc173cd4e956c1432e5d2017727f272d1732ee1207627a07a176076a6e86e7083c460ee6a00ed01fa5fa9e89fb1db9fb5fb9534c2c31307f176f72c26c41bc5d921f2e56815ec2732f53b76a97376a6) (cond (Nat.blt j 29) 0x40060e5fc0183a7bc060edfc4183c0a307b06b6c8060f9ef9efd1ad8bc97ff060fca46d0a27b0061949b1cfdec5beceadebcaa0eb1e80ef55941a002e1d50134ce4021d51812b87be340372e1c13e742127d4e24237a835e8432f33afcbd975a056acee0f400060cc18347eb060d418367ec060dc1f81d81996060e5ee51998a8183a07d7ab7ac7aa5cbf57b93cf65fd92c145af82900060c418327e9060cded418347ea060d41f01d01cc1914060ddeddee11918a32e75dac1060dc035d90c10792f97a77a87a60c23311b73fb35ee17b1fbd1a0fe91994813a93fd3f80060c418320818354bb3fc0c0060b5f94182f7b1060c1f98183141ecded1891ed41834060e9bc1bd1a88ad5a940060b0182d7e4060b9ec0182f7e5060c01dc1bdf3c18327b27b343f6237b4060cd1841d8bd9e9018392607330a8752804cb5e91bb8ef5e897989ecf7733b05386ddd03bc69c82b337e53b942a049c8df83b6d4e010ed9858072f6616814e70cb521804e82d7650a8157c3a9 0x100186f061c01827061c5fcc1828061cc2e82c82c42881c9f6047f56665b4060061d81855b02e4cedfe59b47dddd9f99ced0cdf91d81edd5a0019508c10be57a515ed307e0cb8728040061b0186d06090186e0609418700b70af07f06f715061bc2b5fc998d6c418735690b6338773061c91fc02e61901060c9281f8c026180c14f7438061dc9f9f8df85efd58d086182c128ef01b5fa1ae6ea3592c11eb3bc7657e60b83bd4fa2f23ef060a03b2e9e010fcba7804ba14d9cea10a810643e70c7321804fa03fb71e01063c7d853a07617992c100186006185fe018627e40618dfe418640ab0a30730634097e64736375a50619d1d54f42a8cb1ee0186d7677b97b77b50645397bf66b5b77e77230b75428041fcabde9f2df596c16f33e356b06e6346f26330ecb73804695ccb8d65b04f802e150a010ab72cb7d942a0432dc8601)))))

theorem ok : empty (outer blk 30 500 31 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 30 500 31 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hmem
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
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
        exists_eq_left, v291, v18]
      cases h 1 2 3 <;> cases h 0 1 2 <;> decide
    · revert p11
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
