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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,false)],[(291,false),(18,false)],[(291,false)],[(838,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10038c3904b419c3ac1840325d941b973219043b25ce010049c4a3b2bee6c10ca96580493d1002f02f41b82f849049429c1e59879643a041dc2a21f2a568100db64506e5b6d2c10098765076a7ed2c1b965219043b2a62010edc8780403b6d90100edb94050b986549072bb6da81987ed6b0432994a0100ed986069976d2c10ed865804037219c1c65db4b043b194a01ecfda6a0400a50a65829c3b43bc2ee1ea596810e87328043b6e62010ee87edb6a0661ed96c1308ecfdb9a0661f2dac187ec96a043b726201c96d54b077259524151200a07b3038438c3b72ea010e4dcb654904f472db552c10060bd0bf0e1fdb6549076dbd52c12fd50c86410000000bc1000003f04000017c10b60b80cba988042e76ea59241ba965490403b6e9010765438043b6a6201d54321906a5b552c10019419e1ea50e81603b72a201ca9db4b0400a90aa0ab0a10add432109042b43258ca0101e0feca88043fb296014297258a810a875280429484201440619000009f04280284000037c1327641a0428832d90e0107300b9647041cf6e508641876942b041d884201db962190418dd72d8e812c192a1f2dac10eca8580616a58a8108521080549d906810cb7528043b1d4a01b75d43b07b3f6de8102e1f50ec1390600000000f04000007c1000004f0419c1a01a661d90641876964b06ea1d9241db8764904032e594100987630419402e591410ca875807b3f6e281db97649043b21d6010cb973807721d9241876cb4b07b2ff52c1fd4321905c3802a58d01db63219061f2d8e810a8732805cca506c134b0a9320804294c8201db9321906972e4e810edca58040372a14100c3500a9632804c85902c1326410a041d484201db941090614a506c1b85d43b0432e14a010000001fc100000af04000033c175a963a0400001bc1b96d43b07b50c864175a943a072a7b52c1 0x401701711211b81ba0b807c0ef1781bc06b0a107e70c9d506810afdb65419042a04982a41d04c81c85889005b45b86d46dc4e01e43b05d46e6e61d8641301f431d90e0100764320590b2065078584d82ab6d9042410a30a412d12e13da5c973a042a1d4e010a87438054c9d86c1b987419045f4c9d042810058858c3cc3d03d46a86b04b6e61d92410e96438045a03d06b03d41c03dc4b03e43eea5b6d2c10f9683dc1b42f403aa58c10f400e9765043a5cca01a97b43b043aa5d601975b43b043a594e0187e965a054c9906c140013517d16b0c87328044a21f2a5a810f706e004c84cc4d03945e85ec5f03f4036e59410a00b1c7edb6a044e02e45f1c0af0e87528043fb1ce0100dcb63042c03e83fb262010fac97ed6b06e50c864100c9732041a429c01d4c8415821d4ca01db432190727b6d2810fec75805d7250e810048848c2cc2d02d45a85ac5b02882a614e010e8743806e6148641582cc5ac02ea59c1987b54b043aa14a01b543219042cee5950641ba65419041daa3259681683b2a1e01003d83dc2a03e02a44f85803843b6e5e010740f80c96438043f1e0a807d987b43b0429d90e01ba964190402a5d941b9864190402ea5dc1dcb6419042a190e01281bbf6d9064106ba8edb6a041a03aa1d601ba732190480bc0ca9738042972bb6e681ca7db6b043b29ce01) (cond (Nat.blt j 3) 0x1007f47f87fc6c099479c99899c7a06ec1ad51e10eb00db963048906949a372a5da4122406a581887a87ae1d650ac11eb7c7b190764108047947c42a5cca010087324047b821c842011ec0075210041b4032a1481dba8769043fb216010fedba80721fb5ac1fed964904cc8ed97a048f3fb504241b97d43b065d7506c10cb97580402312322331b45c8d76e5902411a92282352270079c5e08bc8c08c46c878151c8cc7c17b96d64b042f46805f9c12a22d064caedb7a047808cc03b59141ca7ed6b0401e21e317317522a22b22c1e51e61e749300a8763048b4032ea0810edba88045e511a3dba7649045d832e9d6014d613a1210a80b7224006f06f46f85bc89089489869c48b6e61da41164227dcb964904032e61010cb87580451e2caeb98a072bb6e281b96ed4b0488c6cc01b41b51651671fc17e1fd1fe17f0a96438076e590641b96d54b06e5b652c10f91b81fc1b916ad943219042a8025d91c117d166876943b045aaa1ed0ec117cdb965490402a5d0410cba858042a594e011250ec0730a287a963a047d36e58c6411671f4177ca7ed4b045dc5ec5f149d8c6810ca7528047a801a21a31331351ea1eb1ec16d0f20ae1210fecba8046a43ac7b41842c176003ae584100ed9660418002e590c11a70757403b2d8c1120072073443fae61d4a41b98754904c0fba7edb6a041ec1f82804c83ac1ac1b41c82e83e2e61cc6410a70ea731806d0c842410721b907387c943a069f250e810fec878043fb29e010ae0b70bfc8edb6a0432194a01 0x1007f09b47f8accad0ad42ec7d0adc8942c888e9f2e56810e00662b8c96ed4b069f2596810099c9a07e07e8abc8c4ac0ac48c82d41fc4dc6c4acc9c02d82dc6c04f88d88845887fc2f43801842a594a01131865943b0418019432ea1e01063875943b041a81d4c82012a4db6521904010c814160032a1d010ca865804032a1c010ea149f8010c404127b0b7a86b43b04218c4201008e48e88ec7b0a84a88a8c2f09886881fc788a949f04d028120cb9838049f20ca506c10ca83280432a14a01a85b43b043214ca01c8eb65a0442a026407e0feb98807adbf52c1008c47889dc9e0bba8d43b0531b7781d418032e54a01c8eb95a041e018323b65681952d41b04022922a1ba22b1bc2712722731f407706f1b22752320780790620701e30cb9858041c07801f828402a595010f20a95328041c01c41c89d2e5750ec1263a8cb95a042a14ca010088888c8906d49a89ac9b07b48b01c01a06ac1b41c41a41a81ac19c8e07b88a002212221b22231b426926a26b1ececa8769041b88a06a49b01bc1c05a44c419c6e83ec6e01d81e45f43ac1943e9f1ec0ed11a0a9752804032e5d010e6)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x403282aa32a2ac0e82b814cb03a43d080f50f7759632a04bfca9dd648428106906a00af4af8afc9c0c94a9cc9caa0b88ac5efed42190448801950cc12e32643272a70e326500db975040350c9410cb9828042c43b2a1ed96c10ecb97d41b0421d50e010be009732206165cca81db9754906a5fb5ac10cb932807fb59524122e7594e812a51792a61a80097522054dd906812a70a0a8b752a0429c2a084201829531a0402f02f22e82f4f43210907b5bd0ec1b9d632a0432e4860100972100485d9028100a84a88a8c8d0ba4ba8bac9b03bc484aa48a8bb44903c06c83a1b2650e20ca9aa32e5e8127426c482a4bb82d4027f2a02302a12322e72692e82e926a0ed0b7648a0bacaa03b83bc9903980372e5c126d175238dc98769049b48d45c89b83cc9bc02a589010f50760a92108045981d84a4032e94814029d4ca015c9802a1d420120b98b94adc626000a532406972e4a812b1b92d41b04abcaa0ab4ad82a4296e9750ec1009cc9d0af49ac9ec9fc2a882b62b4759320a04aacab0ab402712722232732242b923b2ba2bb0f427a0e00e200feca4048d43c09e07e4af32dbb52c123e0e10fea988042d47c48faa5bb52c116223e148fc3848cc8c08d49e4291d4a506c12af0e90e72ab27f2ad2a42a52a62a7 0x100b90b944f4ca4f2e613e0a0a85b42b047dc32a5d60116613d13f16300cbccc0b84cc4b88ddcde4be8c9c32a60a012fa1360076412054c9d06c10a13342b53781aa0af00543230459ffb29da410ae0a7543804c907f8c884b04f81e0325cca010751fe079b9d643a045904ec1c82801ec3ec48c1f41f81fc03272b72b82b936e2f036f3700e332f17517613f26f0a6207d8ae8dc87f4bd4b80aec884af8af45f003b7280120032a61010ca873804cb4c0e11ee0e20e50e72032a1ca011291af561e594a81879632a04d84d80d883803a002ff3202b02b13212b236736836926c2e32e40b007f32816e16f1382683272b32a836bdca9649044fc2c4acc7d4ae05947e43b729e010b112d2b5a96b43b04da8181a642e823281312e812500bf0ab0bf4ab8d8cd90d94c905a85aca90d9cad4588accca432e5ca011702c014c84c11e4879653a0402594c0132d0a873080432e54e0132c739652a04cdf6e548641526410a05ce54828100bc4a84bc8a8cce0ae8ce41d94ca0107713e128509e0ced71360a60eb879532a040254c881782a1c86010a8720805ca54c681729530a054c5902c1536410a043edca4c4281b93d41b0402e42e532e17e2ab00a987104bac1b0025d8cc10076530046b022ed0f80cc841bc42a906b06c2fc06d0f53222fb070) (cond (Nat.blt j 7) 0x4037837932932a37a32b3e23630aa1f84cca59068132024794dec02590c812bc0e70f93620cb943804ead806f0f900db9450402a0c90126810cdc4906d0d9c49aa2d90e81124dcb6409042d403703713213223233b83b93ba33b0770a226027f33c3683783243bc006543604a88036ea441269feda9690451aa0bffed640904ee93b97d65b045b42a76ea5da411ac0b42645c1985c1c00da4da8becbf32a7b5ac13702fc23e06122e0ca97280403663672f72f83682f93ae3303af3b036f1b51b61a117f2af16b33536e2fa2ef3b23203361ad0e92612fe0ea1bc23b1b90e60610682fb1670edba780469c5d4c8c6e8da81a0cc432a50a012311761bb146843f032594e0187c965a048b48f0f1be1e033a17317132233333933485c962a0403603612f23622f33a832a3a93aa0a5748c06d8d94da0ba4eb02a0036d08c132b1670e223a1730e31b42341690087322044a4019500c11c8a0c85502c1a8b653a04598036d94c1b65d41b042adca59468122e7d116d00cdcce0ba0ba4ce4ba8e80e841a489ccf032a616011ab3a317633e2bfb65d43b04c848884fc2e01fc2e48bc8aa9d6d0ec11833740875218041d45a85a0c2290ac07e (cond (Nat.blt j 8) 0x100db83bcadf21f596c1d65e43b0403ba3bb36b3bc36d4224234243a52aa5c1d4d8d098990dec4d07c8ef81904f4e984ac4f82d0abc30e20ec0a654206f13558fe84dc4d803b93ba36b36c4213a40722ff3e136d48fbcabca0b21fb27f1230aa2b32403b83b936936a3ba36b4204214223a32a8541ccdb0d85090de47c0ef018cbf81884ece90ec0190fb84a44f01942c8ab54a5906810032103076e4c4241406a46c4036e5541203986bc2836d484241064a97b52b046d1d6590e812ab0fb1f3ba9d43b06ea7596c123fb594e4106700cf8cfcebcd80fd4fd8fdc9e01c87949f4d84cd8fe550c84241364db6540904024c8541a9b653a0432a4ca010610fa0fbcb9d65b043e003a63a73383ee3f037136a1370613ae3f21392ec3671203bc1271bb1af0f61216c865902813e512212100e90e94e98cdcfb0db8fb8dbc7a85f40190854178eaccb0fbc7c4e9ce2e934498dbcf3b91ad0f4127406b81f49e09f9ca5906810a90eb829641a043e216590a8137718926b0f311827636407937497b653a065ed90e8132600cb8f94f9c3bcfa4cd7b5bd52c132b00decdf0cb4cb8f8cf9403fb6d011aa1e03a232e3e616a46e5fb5ac11a21b61ae3e7 0x1010cd0d0f90f950d4f991ed1f11f4ff90e90dcde45950ecf9cef0ffd1a48f772d94e410a5788f4a0b1109805f03b6e960132b0a12334293f9a5b972a04042f4303e13e24774793fa2a72714333754373e30e63fb23923a0ae85a972a050950988c01f86dae9f596c100a97220432e9ca01010a90acef10b0ef51c91d0fd44c8bd50b8dc02d10c8ef8ecd088fd918182340ed5802ea5cc122b6194c82340a8a9b972a04d3802e5c901149a6a2e5ca8117d0a600b9820043b6e0a015d60a800fb8b0a72803b33b44243b546a3ec46b46c3ed0042103043990a0ed4ea91b772e582413e1075754960b072e750ec13b616aa9b932a045bce9c59c02a4c801348f832e8ca013eeb594e81bad643a07f59042412e300fdcfe0ea0ea4fe4ea90fd181184f883fb6e2012262e13fa33c3fe37f4623e242cdcb9769042e5cca010b87328047f42d888772e1da410cb8328043f2ea201b8d653a06e3590e81cb9fd6b072e7f9ac1cbfed9a0403b590c100fe64507f90c8641d97e43b0432ea0a0100a98220419432e08601b8d972a041887b82a18fd6540904de803e13e23723733e337442942b3ac07c3e937542d22f3e532706b3ad3f71322ae78e896379203fb722011f00771ee1e92211f53a41f74390c842414180780caa82904cbb5950241)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x404aa4ab43d4f24f44754ad2ba2f01353f036150ae138002a1cc8100a873404d8c01d4c8810cba738061d2586c126300a875404a881a09f440acba7d64b042a4ca9d0681012852890cd28d0d13a53a93ad1b122ef4a82b143542a33f3b5dba9619052e42a0c8201a5b643a060ca586c10fedb58042d4c82010fcba58042c2d7660e81ed9876904047747842842947942a4bf46200cba8404bb829cae11e46a02dc284ef11f90a832e1ce01484b0cb01d90c201602a5d0e01261008532204214c82010a10a4ed64109048d421cc4201085310807b594c641b87d65b04d982f0a10288a8f6e5d0641db9731904ca09cc0ed9741904c989c7b65cc6410119919cfe11a0fe52b92bd2c10c4b98484ab11b8fbd2c91a8eb10c91f01d0ccc4a41d41d829b2e7b5ac1071701c840a60702750782732bd07600a9852041e8823207907b07c07d07e0a8c8d975a042cc04624633f33f44643f54aa4ab4ac42d17400cba96051a1194e9c3ad1a4eacfd4fa92b5042d26947706f12406d0098643041bc1c0e4211ba1bb0632c3b6e160100b98520616590e8123b189f89fcfec18418818c1949e83c89c51f42e72a7506c1bad632a0402a484010cba2180404231a2a8b975a04cc429c047e4a04210694a20eb1b04761b1218640a06e358ca81071 0x1013c13c53c928d4e12ed0d83b6e4e0100d64320402ea1cc14f54761b03330fc0fd1200af0b00b12eb0b63220f923a23e013b13b51f51f91fd4d14d54d92dcd90cb87f90ec036d90c113e4f347f0a81a206cdba9609043c84f001950c4136c742b41dc3bc2a550e0117342e00a9430041dc32e90e01ba9d62b043a8ca584281fed610906e93586c132a410a05506582c1741960b04ca95068176e97592c16d832100a973205d6990e8130ed4ea21f2e9681012e52e91a91ad2ed1b148548948d290ce4bfcea45d01d07ad3851b51881d4c9cffc5acac81f4adc20cbe8bed1f45c1a1721aa3f312928ecce98b420307b44c8d3713ed38f36c012e548148548928d3b94912549d858cebd38404b74b84684b946a5204a23371e92fd3a7172072a87ed6b052ed2f90fc1c8ff0db418c8e4abc8e81e8eacad0194198eb03aa0ca010c974380458cdb09e419819f6d94c64107c06906a3711ac012c92cd18d1912d11953e93ed3f11f403fb71011382e11e32f73a13f74b946543a3312a14858c806d1392e84bf121732961b04ea9398df61d6592c12304731683f6dba95390478849ea6d90e813653e10754108061f2d968133e) (cond (Nat.blt j 12) 0x10159959d3e15a13e56b96bd6c14c661cc864156907756d4ee0be3fc3ab74599080025d84c10e0420008753004ff518c2d4fd46f6152586c10b9543804288ffc38c3942e150e0100b9832043b6e0e01cb8d65b04d0e9014f14f53b94f93bd69149969569949c7dc3dce890b15913c13950fcea9581288019084413f2682a610e010a90a2065fed6219041bc02e990c106d549d95b82842c0fcc39801cc84c10b13350b2b97d64b046983e8db43e4e1370b2009760304c85d82c1987d64b072f6616810f4b87d64b042f61ca586c10cb5328072e3592c1b5d643a043b6d4a01083f04d04c82a82ac052b52c52d4be57357457500b9871042d92cd0d8dc0dcb72e5864107aa5b973a05584f9a96e1ca814ef841960b054ae10681014914952d52d94992dd5b15b55b93bccc94a51cc8d985c7f9a36a37246a52c4b84ad0f43bb1331f01b3a87b64b04021d0c010cb843806ea1d86414428d4e4c9d84281ba9610905c184a83fc39c2e5d0e012fb0e10e00bf13012d328741a05e328410a06e13586c1013e53e92a92b158958d3909a88acd9c6910fc32ea0e0133e3e85201a240690bc4b8479019c2f01f0bd82a0b8c1901843855063262db97609055fed64190498ae53586c1329410a05505d82c1329541a06e57592c12ee 0x405fb5fd3782bb35100832110462fe66dd7592c1325410a044c8ca15068142e17592c1071016b56b94f94fd6bd5817d57d97dd5e0394bcd5854d97e4afc3b594e01b84321905594acd3e81c89ca62d95281a97b65b054a2e75952813f85ac23343f1352341360a0752961b06e3595281b7d654a046881a20add06810e63690a831080432dd0a01cb7d65b060edd4a81122432510b060edd4681751960b04052f5e65671a40e0bad654a04684b842f9d52586c127216e015e55e94a94ad4b178578978d590690ea4c3a75a152d0fa346a962300ea4351270be0a97538043cc48c28402a5cd0100a9830043e86986a449c45a4b8d973a046afb65d524112d4260ca2ba149b05a005735745245bc5bd788a4b884a4657b4251d5fc453f2449021d04201015c55c948948d4916e56e96ed4f0d115d15e54943a454280ec42c1cadc33a10f2390b50ac38d08c9a7b5950641164015bd5c14814854894e56e16e54e81e8ab4b327651a055c47e54889a09b03989e76e594641fed65190508c9a509c3ea1e59528158ac463a25791f71bb0bc53a42506e739420a042f1509842c1261739542a041e0bfd297b2a58641)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x1017c97cd6917d16958f16f42b929d2c95ed2a43c42e43d03e372d84241984b61b0405ef5f05a05a15a26375b96386395ba4354bf0a243d5f327a5f75a34a617c5bb0770fa0a42e91252b616344ee09ecd80606842633552f0ba17dba9761904a952a90c0025d4c0127c3372f93390fd542761b043ee0e550a8116d0ed1290f50f90f80f7017a97ad5f15f58c98d16d48e8a810e17b89d54c15f82a17e0dacfb52849d84ed706316b33042c2793343b53366210ca853804032a0c810eca83806a16d92c1636dd50641fdb941907b3f6ea810e10c874380723b6de810fec8380405bf5e05705715e15726275a96286295aa5e607b0720ed6438057995c959f72d9464152c1e91be4240b50f31b55e126812e4740f700b9732042ec3803dc2a01e54ca586c147700a9530041e018c32e94e010fe1340edb73805d0a586c10a470fe43ac998c842d47982dc32e14e01103e02ec7989907a4cb46cd32b2df592c13210cb7538044 0x405ec5f33a74ee3a5017b17b57baea5d5241dc97549055c95e4bc56e97f006376385e96395ea67f6a06a16225275a663f5eb5e05635b656a4f756652ba97db6b06a7b6da8156f43e00ea98404bb43f95b55c48570257c98a006336345e56355e667b67c67d5fe4b6b964109051c98d54f96c58e97996ed9f86fd589598fdd6d589829cc42015b65ef4b9dc96419055bc32a58e0156a56c5f356b57756552a5b153a5705ab56f018b98bd6fd9d99e17e53a03e13b95e19e96bd2d2e61c86414e45f94bf0ea87280539d4f94c15854c958d7912fc062b62c5bc67367467557a0be1d2b858425aa253ac4d97dc062a62b5bc62c5bd6736744704fa4790befdb964904b912b0cc58c56f56c93d11c0cc83b2e6201fecb6490432d94e013e63e15bb0645733295e45fa63c5f2333632634018958999bd7c11cd8a57c425c2d406246255b55b66265b766c5ee66e5ef5741365305a30fedb98058982fc2d95c96dd6b158d2e04b82e12e92fc4e4ba84883857c262d90e811765a30e90a98328043aa60e01b987609043b65ce0107536436a4fe975d64b0429aa7b6de81b7d643a050985b64b041b1600b753004215082011260650640edb53804662f93b542a064edd0a81b54d61b044c909d84281) (cond (Nat.blt j 16) 0x4066e66f620670621638db642190568d9c19d58857d96859858ad4dd90a810f53234725b90aa56156210066b66c5fd66d5fe6b36b56365775ea1275ab0616735ff5f457e52b316918dd88989148149c4a4d786d83aa14e01227612e140c3cc325d4e013b953f06a06857f57d5ec63d53e6270a746f5b6019a19a57e57e97edac1ac98cc3ed5d179d9c17f15ed6a0852825684a6345ff598852d920948070199d9a17e59a57e9ac1ac58c93a802d90c816330655265745ef22a0aa0664fd3b01f532916536e715a06c55ac3aa10e010a0a8b654a042d8eaae5d506413af0198998d7d19917d5aa9ab18b55b97859a97d97adab968802ea600152100dba95055cc025d8dc14f64675f6578355cd7e12b57898cc95e45fd575193c455f90ea5f552c14641ab5ab53407c533018f58f98fd7c18a07ad5dd9817ed798bd95b15c55e98857815e57895cf25f552c15be57d (cond (Nat.blt j 17) 0x406a36a46346356a563666d6ec6ed66e6a6079644d9aad8dd8b14e95cd3c84dd09909ca0d6e56dd4edaa99dd9857739642a05ac0ce0fc54d0807d5351381312382301ef3394a85785ef5770e001a85a898c98cda8d8d1ba5ba9bad9b19b93bda943907b04d18d58a94e19b44d43943e48bc44e23138c8f48887c9abccdcfc08dd4cd6ecce9997b2ff5ac12a9fd65419044b84d4067e67f62f6306a06316e76e86696a332d13a13166b2ee63262753566a1ea0e213c1f817d0064316043d4f9d34f822b5190b868f8cfa4025d50410ee123385d0ea02cf594c86413a5019e99ed8b19f18b5b8db919959f41c1013662e6235311e54e056a4e93fd4e83feba9ed6b04c00eba86043ae1ce012a610894480db08b52b88cc3b2ea2010ecb858048e08e4c23f019d19d58958999d989daf18f9af5af98fd7cd3dcf66167c6285fd4e22ff5ba53a3e426c32b1e81730ea9858043aa4ca0127e4b4388d8efcbf90ecc8491256611be0ad0b62211f60e43c5d42943aa0c201839420a044a029b6e55064137b0a352b 0x101ad5995bf1bf5bf99fd7e9c8148d4915fd9b99b14a8ef406b36b46646656b56666fc6fd67e6bb63c16f0a9069405f4598f3b122b4f93f16b65223b056a52136c56e2615f01c8b059c82bf269169db97409076e5c864147a3a60a97208043915a84e4ef001d08001221365d65420905580706056c0e423001ab5ab98f98fdabd9819ddbd9bdd9e17b45a45813edac4ce19858d85855915a058cfcc7f8694ce53919f0bf559c7fd4fcee06c0590e94595191f16601ab1ab5ab98fdbd1bd5bd99ddae96e02888168258d53cf72e596411a32676ae22442e5b852b56242f5661612273f13a05651fd53d0f00b75438043b2dce011292f59504241ec9fd6b055948a43b260e0122a01a95a998d9a9d8e1bb9bbd5c19c4eb5b1386ad62e5656a95752601395284ec07e07f0a04656b16b33b201a91a958d58d98ddbb1bb5bb9a1373ac638574138095bd9c08fdaa5aa0f4e652707e63907f43f464))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x101bc1bc5a85a89bc9a8dce1ce5ce9aec95fc66f5736a473c0b05b00b15a76a76a90cdc9aa19e1aa99cdb919d57d9aad9daa1ed52c112e5f05bd66f62a67b6b367167301bb9bbda81bc1a85cd9cddce1c1cfd895fa66d0ec5716a273a28dc02b82bd9d9a959c5b89a9d9cdab0025950410d6e99ad3dd9b58d59e52b4d8d7a0ec96cd3e024a85bb6286b166f67167401bb19f59f9cd1cd5cd8fbd5bcff94b9ce18e5a1579c4a93d5585784db99a99b0888eccdc0e919f0ed4ea9291480ed006ec7337347356b663156073756e6f4cb4321905795784032d914129a94b01ba1ba59e59e9ba99edcc1cc5cc9acd63f05e163267c7346fe62e56b6f15bf6af00743230568946370edb9580599429ee54c86415a55f356d66667c5f456ffb43219056fd9b19f43b6a1e0162b66663256a66863656cc96db4b058dd7997a19ea1e550e81a95db4b0432a54e015fa5e9b65321904df18a98bc2a194a016345f4ca8db6b04036a19c10b00fea87804ef98c02b95983a994a010a7210807727ed2c1eafdc6a069f194a8162e 0x101dc1dc9dd0df5b894cce9c3b25ca010ec01c99c9dae1ca1ae5db9bc56fad93546c163b0737821cc820123a56672c6ad7704e917522f6382b66a76f86e20b70e20ea23c1a60fffed5109076d9442410dce59468152a3fa5275f766e5f613f01acb72a5964166c13d5f4c96ed5b0406fd6fe6af6ff6b07657667675a0619f01ad66b16a60bd0be6b46b6298b58c5a81a883b99099f4901bf1bf5ab9bf9d91d95d99b9d9e9c85c91999da19895c56ccaa55fdc9569994d7dd7cd43a95be66496edb4a05ae19f9add9e98b2a1f6dac157966567f3e55e873ee61da412a7ecfda8a05765c95807d4b657d3ee73a1439d8a92f49b58b41d4c42015f6b9853190406f56f66f76a873d73f6e063d56367467e7615f06296235e272b5e36e96306b962067101bd1bd5a99bd9a9dcf1cf5cf96fc188d5776fd6646730f26fc6a87605eb0ed9438056cc2d0036590414fa6a96ab0d3ecfad88d6d02f17b5880ed43ca62d94e8167d6793b86746e53756af5e74f75e663e12f) (cond (Nat.blt j 21) 0x4073477c097f4ef062ed2a23294a44a34a501cc5cc9b91de9dedbf17f19dc1fc1a8698fd14ec9f09f4f802f0bb50e0ec14f0fd8dc007307316e377877977a6fb07e069119d97eddf15d9880bacfcc99803f59141761564084a42e84a0c989e89ecfd5adc072f6bf7767777786f973563a5f967407c77a4355fe1295383ad5393a33f36e63a401cb5cb9af9afdb81dd5dddbe18e5ab04ac1ec199b85de57b43b8ae82455ed8e99ccfc1aad4dc4b5ab44b19d498d8a085f875ad4fd1ac1c84ec5889bc4f94eb14e0e88fc9b94e8c072c72d6bd6be72e6bf7747766f727c6386ab401e8195cd1b81de17b15e98e59c83b578cae4fbdaa94d84b1ab04ad9d076275f771ad1ae1abdc821fb2da816ad1696b06e96785315342b911b8ce84fc14d8ea85c97d43b065f2d0e8173b73a 0x407677686f97696fa7af7b07320b50a06d6d9dbdbedbc1ab4dcd0a823ea5703fe5a95773f62b32b22724614b84b401d99d9dbe1da1be5eb9ebdcc42d1a7695b576e6fa6ef6364e90cbcdab19e89f17f93a94acbe0bf55bd0fcff4457663b27163c01d95d99d9dbe1eb5ebdcc18c0fbcfc1aac2cc1f9976d6ee7b156f5ab245320fdb976904dc0ad04f4fc12d50f8fc58fd2dcfa0abc313e095b55e5c95dd95bddd4f8dc7807637646f57656f64a173776b6f77215693fa6b01a101d89d8deadcb5794f95d995ad7e43bc07617626f27636f47a97ab72c66d62c14facbf02bc1e9d95a9dba9390ac57e10915ac99540ec93280596f8c9d643a0727594e813e22a92aa6e84240e91380bf38073d73e6ee6ef73f6f07a57a67a77280ab076458d99a9d85a8dd95bc5b99ea4be17d0ba88f0dad081a5672ad0b736c36d00432010402e10d01fec976907fb2582412a6432742960b0490f33bb5fe53a32b641a0466ef3ac5623b643efecb969043843b2cca013e4cbd643a04a80f889fea3b6de814aa3b71a7)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x101dd1dd5c95c99dd9c9def1ef5ef9cfcab1b8ddf1ca1bf5f812984d50acfa5cb87d83895f55fd7919b4fcd0f5de0ffd5d81cce62b16f2786a8090812e831ed01dcddd1dd5c99eedcf5ef1cf97d83842b1dd9bf1efdae4c809ad0d81c19803a48e4e84e88e8c427e3245a35381e45a13251fa3b437e3a40733a70caac7d7b59442413a401c89ca52f43cced807707717227727237b87b97ba73b0be5f37246f93fb6b62e40e626837e43306d2aa37f3a02ab3a337b330371532960b048dc45b05b172d1b6ca9d62b04dd86d8dd0ac8dccac4ca5946812aa2223bf2ab1f34b32a62ac2ae2ad01db1db9bfded1ed9cdcfec2e829418049dbd5ee1dc4a815e97848dd88cbe4ded5f10bc1a4de4df0ae1137f6953fa0cf849ad23691724e382b731a041ac8806fc076a76b6fb76c6fd7b27b37b47357220b80a379ae5bcc0359514127d5a44303786af4b342c0664b53792b53f71f037c5c6e8d985bc32dcca011b436a2aa1e54bf42d 0x101cc9ce53b4bdd8d007a17317327337e876a7e97ea76b2b87a776d7347ec4b217b73a2220ee0745f007f3376e67129d6a98e0e816ad1a4b07e0a101dfde81cc5cc9f9dda5fa1fa5da9889db03b42e01cdccdfadb94bcc1f16a492ea4622eb42e12a5e129780ced0ad299db842b77392213f45aa4681f4ba9d54b07f59442410fe76143a43601df5cb5cb9cbdd99f95f99d9dcd03a81c06fcce1cc17ad0a1b89dac1e4acce14fbb6ea552410c3f1cfd0d10e0fd36ea506412a92a70f301de9f89d90e8839c1b57a1afc1d87a83ec07797e17630e606c1bb3345e74a46be0752b10ba12a4311e973c3a10f901dddde1ca1ca5ca9efdf81d897e83942c01adde9cadaf58b90e81d1684dbc9ece919c15e4547e4f85624265b92aedba96590484a20dcb8238a98fa0abc07757767267277777287bd7be7602a072d6e47780e306977d7296fe5a562c66e5e442c5775e36bb57e3232ac0726621cc987998a0bd87f0899384f9cbacab9aa449c34a1) (cond (Nat.blt j 25) 0x407b47b57667b67677fc77e7fe77f3dee5cddea1be9ccdda018207a073973267a7340aa6fc2c2f09736760fdb421907f6d902417336ac4224a35b46f57aa7a736f985b42b05ea00214848152a7f00a98218076dbd0ec198b632a0407ac7ad73d7f47f67771c3b25d6010a57b06f17f74bd3fb42a7777295b56a55b672b4f576c47701fc9fd1fd8288285eedef007a97aa7ab7f17f27f3774117bd9e49b9ec1dd97addf5ec5fd4689689bc5eb9d9da91dd435fe6b636d5b35a70819819d6c96f9da9eed6d01edee90a048c28428c07397f07f20d2bcdc5fd12e909d1d16cdda407397f0092a85fc9b1bd079407a67a77377387a87397ee7ef7f073a72f7f20bf07a092b97b19d97d58a45f97b45fd184681de9d917d99c5d80685599cf97f1585ced2a4791bcc07a57a67377a77387ed76f7ee7705f36b27a94306eb0be07973972e7f13326755285290610f36725af0a206a7c70a163d6b96bb56a7ac7793374ac763db642090432e5d2017b13a31f45ae539642a052b84d049c22ba2240c5f56c8284d46b (cond (Nat.blt j 26) 0x407e07707717e17720609c1828060a5a7767e67ad773060ad3c5de1ad97bc615a84a6ba11cf86e1abca9197fb4e377d4bca96cb4b05fbdfc12a8182ba7cb65a055955edbd53e86a95c407bc7bd060999f1ba9ea1fc807bb7bc06095e99efdc85e9dfc407ba7bb76b76c76d0608818247a555eb9cf47f5dc57f1f89db818264ec49dcdefdb9847a66af77e6b06f54b309c81ce1a9d791ce9c89ad5a812ad0a9ad0cc1299ded7950e51c807b976a76b76c0608418220608d467b76d060953adad18ba596d0ec167e7366a54a97386a06b25224774a4060995c007b77b87697b976a7ff7a10608527ab76e4735f97365f776b0608ddd5dc1ef1e8c3679ba9640905ac58adcd1cd92e5285c8d2a47d04192b5d89cddac128d8d1eb9eb54c1fd892807b57b67677b77fd77f7ff7a041ee5bedea5cd1ef418217a17337737356fd6b0096f96ec1cdc892a1281d843112b1cd856af4a26337ad7ac52f7f5209 0x407fd7fe7ae0619418660619dfa01e1d8dd9c186952f6a07664af5b976577c72b6a76a85e14bc7691617341f21f116616977616716516416801ff1ff5eb5eb9ff818640619418667e70776f67ea766061a14b9bcc4e5bdd6e1d91d95dedaf1acdade61ee12c127100a87520418247324f773173572f00a7531043fa9d6010eca75805ccc1833a5c843a05a8858323b6d2814b21b6d2c1eafdc8a0407a5060e8183b060f1ef41b56bd87f97bf060f9ce9bb577711eb63a2b71ea2306fc08363b060a1fc5ef807f17f27a2060e5eec183a060ec1b1dc0183d5237e06296e869f856bdf895e5f8c8060cc65b15ac01fc1fc41838060e4183a7bb06b6ea7367f776f1e96387f8060f0ad58a47a18e402e5d8417ee00cb76505edc182025ffca7fb87cb43a0407ec7ed7ee060d1ed81835060d9edc19c3b2d96013616397f276a6335e4060ddce4ac1891ee988c78db89eed6a5ef15cdef5d6a58a81060b2a32d96815e75a80dfec18360609f21750ec10609dfcc182920182b060b007e77e8778779060bc1830060c418ae5bf52c14e3765730060c93e0aadaf5689fdfb3ee62810ec865804786cb43a06172d0e810ec8528041825060901822060814a18c68163b)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x100182f060c1f801877061e018797fa0aa7b2272060dc187b56107167d08a2f46ae72413572572a6e30787ac00182e060bdefdf801830061d81877061e1fe42a59f097e56707b1060d8187a56006089f9decc181cfc1841833362ba8762905b8dfe58d850767aa7276a27ab7ad1230a411999994895ff9ffc9adfd8183f0ff060fbb1ff5ac175cb43a0418250608c182206084182001ef018727f4061d1cd9ea5dc818766f24fb62c0a076506089eb1ffcf9c1e41e01e81ec182107c5a4061a81f81f40060a4182a7ba060ac18717f3061c818737f40a46777f7773061d54edc81c91795dc44bddc9ea5aa1e9dacc59ae59086414fe4ba12f1687e47e57731696f6131776065060d55758642a05db018690018260609dedc1828061b8186f061c1fc42841b1ef5ea5fd1dc018725387ab6fd4b85e216455bd9dd5dd9e95de5b981adcd5af5fc9ac058dc85ab5b84183c12c987db4b05ab7ee61ce416a30ed985805de0589ab0877a6a8061945a5c95de4776577172d77b77c15ce9ce10060167ecfd98a05dbb65bed2c10ed96580407ff06081ec018210619c1868061a5fa81e9cb1da4186b5316a2060a1d9dbd96ec7d03aa196017231f216352272776a16716a 0x400608c18b9062e83adae58b42d82d4cd49a19bc28418a6060f0186f00186f061c01821061c41822062e07e818237f867d2300b56b56b626800186e061bdffc18700608418b6062dc18390e906095ac018767f75a000edba0054a5f43cfdcb6490554fc1a426609ac8995acd1e1ec82c90d4edd9a87d50c07d90bd1ec7e00061ac186c7fd061b5ff818b3060d418b5060d8398df5dddfa8ab818737ff7f4062dd1dcd89cadfb08b003b2e501479779672764060843b2e0a015be0608931a07310ae5363b43c2a614a0164fecc5d90281dcb410904b060f99a03a9d4a015b55f8eafdc7a064cad06c11f2ea7fd6b044d01874c75d43b04183b00ecb74072df50ec10f50b198b752a041839a9db73a040060f9fbc18a406298183325f9418a87fd1c0060ec183c7ed0ab3f80ec9858056f87a06eafdc9a040060e018397e97ea060e9fac18a00608818a20b36b82fd1707e1062915a9d91edf72d0864116e4e74266f707c7b83a27316ff5245e9062972db50ec110182e0c298fcd4843faa16017705e601f98187e060ac18740a50a60a8001833060d1f9418357e6061ec187c061f5ff82b98d5ac4be0183b7e77bc061fd3a968dec8195fa9798785bcdfb1791db99bd4c0182e7f1060b10edd4a8100dca9704192616d0ec16f65b43bf72523072622f5297647fc) (cond (Nat.blt j 30) 0x40061f4187e060b8182f060c018e50639818e7061a03e018a57e7060c418e95af15c80186a3f106285f8d0f838d49c18693e876a6a7349f49f1ff0d888b0fa57b5a994814b08a1afc7f85a1ad13b5dde1f2e568195b643a059d93b568b597d0ec15f46a54f9001879061e8182a060ac187b060b018e10618c18e20638c18640f42bc06284182d0608818e55ab0619cc23a5306bf76933e5fc7e17740ab061a018692c9cc593fb2dda416e01837a5061f1ef818647656a26a10ef093a1dc8fb95901839062a9a8d3dc5a87c85c80062fc18e10f26ae0ed33c0638dab07c418a91690018760609c1828060a418be062fc18e00f16b620182a063896a08ddd99abc9b8182b6a40bf7f37706bf6ae6ee0619c1868061b0186d0dae5ae82b418e10638c18e4768876ed4b0400609418bc062f418be060fc3bc186c339063816982f5fc5db9ca9ab8183d0629859818a5069061b81a80061cc18740609018250609818bb062f018bd0ee0b90b815ef41827062fd69418287f276a0bc763338630118bdedc28d8d9df76ea19241328641a05ed18f02b018a3664 (cond (Nat.blt j 31) 0x100183c061d4494994aa502aa6a543900a9854041e80062a018a9062a8183b063c418731236ee36d30bac18b07f2060c418ab6f773f7ee62b11ed51a5ef58b08062f8fc5699d8da990832a3b5ac17e446b06e1fb6a017237f4232214b30ecba58052bdd9018bf37f0018a5062981836063b818701206eb36a062a1bd16ddcf10c9fac18ac061c89f99f91a50d5dd5cf5eed9a858d0e10ccfcc03fb2d41672436feb6419059c83b21ce013f877c4f26b94384397606ab0018a1062881832060cc18a3060d018ea061b03f056e7062a41835060a96cc18a46f07b57386ef7e74700dded3c4fb08a48a88ad2c08b90bc222c27a4ad22d46a67f4654640018a00628418e9061ac3ec42e36e63650628dbbc9e85adcdd9e5add1910d948d0c08b5aa5cf92a48840061fc18a0060c018310628418320639c18e8061a83e832e2364060cc18285b106289bb9ecd1b90b14a9f957a58f48a9b84fe4cf48805a9db12a04664150c99e93c7f594c641 0x10018ba061a819221346775eb060d878c30018b8062e41869061a8186b0648019210648818a31330638418372b6061b019245ea7af778279465061bc187176c676060d41839432b965319042bc785f959f018352a6060ddb57e52a0018b6062dc1868062e01869063f818ff064804c418bf060d4ad018be061a8183f06489eb4f85f99fa8183909eadeb1da99d10c018ec7e47b17351bc0018b5062d81867062dc1868063f418fe063fc18a0130062e0a91f841834062f818bd061a4183e06485db1fa1eb1fa5dc018387720818eb42f7ee7f5773673063b9f90183a2a67f47e076e7b0063c5ff5fc5fc9fc16c96cc0062d018b50619818b60619c18fc063f418fe061fc4bc18b72a3062f41824060cc1868060f419207e376b4616797ab7e27e47e876f7af060ddff018392a573c0b17fe0b073b2a47e60b20b96721be7e973a0053216046f90a1ec80062c818b30618c1864062d01865063e818fb063f0187d12d732062d9fe018350619818fe7b55e44227e100ba761043903b2dd60100ecba4043b2e9e010e40ecb6380468c182b4277e6061e5d6d90e817e92307e83e27f43fadb6310905f84ed9e990f84060a8182d07c072))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x1001875064ac18ae13e087f818622e1060c8fb8fe4b88b8c1a5af9b27e0b44720018e20638c1874063901875064a8192c062b44f418ea061d8186b064b8199b08c9418e51fd7ee06184a8dde56fdff4187964187b7f6241865062d9cc0182877d063e10addfc182220182a7bd6e00b37f877a0a97a006191ee018a7063eddec00638418e2061cc18e3061d01929064ac18ac13c06568c9018e9061d4186a064b418e41fc06180a898778061e1fd48061e8186472f0609c99435311c18297797bc15ed818a57b77fc5ac5b20b27a742e5baba9741905df91c00062fc18e0061c0192713a7b94395f106180df4183d00b653504183e511c50b00062f418be061bc18bf061c019250649c18a8138063804060f0187b061c41866064a5dd1cad4b49f9fc418740618018760c18257f37757b8060fc2902b91b45ed1ac2b4c133134dc9741905b95de80062ec18bc0648c192506298182a060edf50bf87d9f9c183a4820608418397fb2a50018ba062ec186c062f0186d0648819230649018a50638c18bd7e62b806388186e0618c19267ed3e527b7ee061c418737ea14aa5be818ae061e02a9ec519dfad9fcaac27f90df95ed418220b27f67f32795ab7f57f7 0x10018f1063c818a20628c18f3062901939064ec18bc16c40c73706294193d6233b6061811855916e02a590601063d04d81836062f1ef4242672d064f818f84af2e92ea4667ea5607271687255a76f90018ef063c018a00628418f1062881937064e418ba16a38a735063cc4d418350628c193b6213b4060f818bb43f7bc5624ae5b646319fa55e403b7190100dc653055998dea1f196c1071062ab2a7596c121ca019396e76e60018ea063ac187c063b0187d064cc1934062d45949154e9cc018ee130060c15d018f2061f9fb4ebdbc818b672a43e43a6958d2a4b8dc85f6f463b0730638c18e263156d97b641a05bc978dc995f9bf598818b16f4b72d41b06972dca810648dbb400639818e7063a01879064b8192f064c018b116114186f060d418e910ead0d9df5cd4182c3f13fc0c6ccf8d891e8418fc4744605366cec5bf46c4ef971b246233232b741a0400639018e5061d41876063981877064b0192d062bc4fc36ff3a9063b018785f6063a0182a43477b53726f7261af57b4723af6fb5347be43e7b10693f76e06bf536) (cond (Nat.blt j 35) 0x40062c8196873c3256b36b10018ff0648018b0062c41921062c81967063a41968065a45e9e68c7a2062cc18a8065ad8c4186e00dcb9304182a061f4bf10d01866571060c4fd5ef9ced6cdfe57954b598c196c163061fd780a7f82f80b30e96737e65eb0b50b6103bc5b92c43ac2e018f60ba7200c2fea7b2de81063ddac02f42e80062b418ae063f818af065905ddb2418a562e061ecbe82f95bcdf02fc5b86c80063ec18fc062b018ad063f418ae0658c1965063985d9a5880730b406290196762d061a88d8187a2f956e7bb5e20e15ef0639c187c00875220418f20a952180656dcca81a8ecb7a042e4196573442d987b64b04bd4fecbd800629c18a8402062a4ad84fc3a00063d018f50629418f60629c193c064f4193e16f4cf061f419606260618c409ce9cbdd94183d7777317ef06588ee5d9818fd72d73b73c5e006585190bb4bb82883bc5b819305f86311386b267c0018f3063d018a5063d418a6064ec18bd064f0193d16e48e0dce5cb8183c0629c187c064fcee1dd818fc73a73b7307ee4632ec6382ed5b50639dccdfd802e508c1062c018849418e207d0e516c (cond (Nat.blt j 36) 0x40064dc1938063a4197f066841922072064062d9fdc188cd98ad0f0cdc0064d819370639c18e8064e018e9065f81920066806c41d41c418c18ea062fc19a2668062941862062d4cd16a51b0187e061a5fd97f5dcd7ac1831062dd9ec19a4060c17e188c03fb71c1ed6fe4b05cf0192006189ff15b5da01821143fcb22237476308484192c7367b254006394197b060062c868d3c0032614010f8c9ea85a040064c019310638418e20638c1978065e86ac1bc1add06390197c662061fc183c062bccb968cbc1fc0183e5f7063f1ff418b1060a9a95fe018b3064902dd902011c187f0609018f3162061a87a17e98804805fd3883a5fd4325cc601c9edb7a04192800db735041925064903e57ec036d8c416a56a600192a064ac18bb062f0192c062f41972065d06941a41957062cd8f01879062a4ca03d55f5faa61ed0ac15f0063d418aa0608c19247a92640c19210f61795f40619028418ee4656d8ca814419680ea063c1ccc18818400649c1928062e018b9062e8196f1a2066062501920062ed8e4187606298c955e9f9d7b818a8060859f14dd9028136a6dd4a810e80edb928072df90ec10bc0f44b60bd17592b731a048614c2816a7 0x1001938064e418e9063a8193a063ac19a00648819a20648c6cc1dc1cc1942063b018e1066919a818a76c1864062dccd91b818a0060cd6ac186b42f7f87755ed17d5ff56767d066983064062e57e848da0ed332060c83bc3c16a1895ab5e1291a84eb1250f2064c1ce83d1d0f97019326eb0f80f5))))))

theorem ok : empty (outer blk 37 500 38 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 500 38 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hmem
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v838 : CC8.value h 838 = h 3 4 6 := CC8.value_turn h 3 4 6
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
        exists_eq_left, v291, v18]
      cases h 1 2 3 <;> cases h 0 1 2 <;> decide
    · revert p11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert p12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v838]
      cases h 3 4 6 <;> decide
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
