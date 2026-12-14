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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,false)],[(291,false),(18,false)],[(291,false)],[(838,false)]]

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
  (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400b90be0e00e10ee0610e91bfb5946410e9a87ed6b043a4d0ea84380400b50b60b70b90ba0a30bc0bd0e00ae0e20e30e5432651b06550c86410054323042a028c38f6e5946410cb954804014c84c1432961b042802a595201879654a0428019c386a2d952810b7db952190438e10e54ac10ca843804207b0e30e507d002b02baa32e5e810be0b60a87438065d0c8641002902982a01c42a82ac2b83b6e56010cb9538069f2e568187cb95a042bc036e58c10edc87804321d0e0106d0ad987d64b042b7654c8641502bc3fb6ea01a87b64b07fb658641243b2a1e01ecfdbaa043fb21e01c8ed95a0432a14e010c8543806a16d92c1001c81d01d81df2bb6628107e0feca78041f83b729e01ca8d65b04dc85d64b04becfdb8a043b214e01001a41ac1b01b81bc1d41df6ea586419643219041da1ea592810cba87804036ea141ba8d65b06e17592c10a854380400610630650660edca8804329d4e0100da752041af2bb6de8100dca77041a83fb2a201c75d64b07b3f6de810ec753804051559761900000af05a6d4ca586c17c18018418b72e5864106cb643219041841b41b83b6d9201b97d64b04036d94c10097432041b432e50e0100a9871076ea5da41b9d654a05d654321906a1ed96c10875438065d6d92c10097532040000000f04000007c1000003f04000013c1000005f0400001fc1000009f04000033c100000df04025d50410a954380401950c81db98769040261d8c10cba988043b72ea01000006f07590c864100d654506ea7596c10edba58043b6ea20100ba951072e7596c10cb97480432e6120100db975076e5d8641b75d64b050c9d86c1532761b05509d86c1a8b753a042a5d0e010a832080402a5d941832961b060e5d0a81ba961090509d8428108542080402615041 0x4017b17c17d17f1a01a21a30853208041dc6a06a81c44d86ac1c03b41d42bc1d82a1d4a010780af75a943a042c01b01c46d0606b00a75220432e94a01ba5d64b041d81dc1e81f01f82cc1ec1fc1f4284280017917b17c0cb7528043b1d4a010ca7528046846886b44e04e84f001701711731741751771780a606d17d17f1a064321090468c3b6e9e010f60a013f17f0640e1a5b943a0402ea1c410f5068a8b943a040294c981dcb87690402a0c9810a52108042a08420100987570614a586c10cb85280616e50e81201840214c8810a8532804a0a6753961b06a3b6d6812819cbb5d943a04c82b531a04013e13f16016216317916a16b16c44c9504281741960b04ca1d06810ea8328041f6a3b6de81a8ed97a045c5e56e3650e81cb7d64b043b6e0a0182b741a0401301311321341350fe13713800a754305d52582c113c13e0cba75804036ea5410e813df64321907990c8241432610b04036e9d41db96109061d6592c1975d64b04585d52586c10770a875380421d4ca010cb753804ca950681581c832e8ca015c32ea0a01619752961b06eb650e8182a540a072fb65e810cb820807b67d92c15b2ffb5e81b8d752a075d7992c1003d03d43d83dc3e03e43883ec3f0032e5941120009876504480484489fdcb651904384488026184c10097613041884850ca186c112b0f90630087434041a550e5ba9d64b076ea1da4112c00a943404032ea1010cba838043b2ea2010fcba88072e7b5ac13bb59442410fedb88072ffb6681432510b0421cc8201732961b07990c8641d97e64b06e365ce810cb8328043fc02a60c01) (cond (Nat.blt j 3) 0x401fd1fe2202212221eb22422507422a22c22d0af26112f1ee17023ab7d943a044c03d661ed92c10612300edb98804036e50c11ef582bc18049c8ec3c419019819418c1e01843b6dca01007dc7e07e87ec7f07f87fc6d661d842410a917e06c225226233879543a040190c8c11e52250ea128b95d64b047945e76d8c86414cd0b006cdb9f64b045cc32e54a01171174205ec32a14a0117ba85b63b043214ca0117ac8ed65a045ebfb584241952d61b0401ee1f01f117ca8cb95a047e06a87e46a45f06805fc3b214a010079879c7a47a87ac6d07b47b87cc7d47d81e04cc3e06884e4025945412221bb321ee50e810f80f20f13432e1d6011380bb0be1bd3829d50e014483ce3018432e1ca010078078478c7907946b879c7a1d1ef1f00720781b11f112e529d6d92c11ea602dd50e011f00ec606bb2df596c1304c03b2dca010edba38069ee50e8100b87220429cc82015c2c029c84201dcb610904029cc981a32b61b0401b31b41b51b61b71b81ba1bb1720e9ba7d65b0478078478819002a1d4810cba7280432e9ce011e00a5122b87d65b0438c02e61cc10e400a9730043b82a1cca010098735047b85a85b05ae152586c106700cb984072e7592c1747a41f83b2e9e010fcba78072fb6628100a8722061ca586c100a852204c3428828c2982ab2ffb62810b72108043fb6de01d85e64b06df614a81 0x402a02a12a22a42a52a72a82ad2ae2b01b22782b11761f32bd402a5d4a011b42e012800a9432045c832e90e01075ba4d61b05e143b65d601bad975a0468c4945fc517c16232a410a04027c27d27f2a0974d61b04a9d4a9d06812a716c12112200d974305f0ca5438072bb5d681009c89cc9d09d49d89dc9e49e83a09a48c02a5d4e0127e1a02a02a11a31a22a21e42ae2af1a4875943b04ac47b02a610e012620660cb975806a2e5d681327410a043984b44ac3b6e16010640a9841960b072e3592c152b841a04026726826926b26c26e26f0c9743804a9c03b6e90127a1ed1f12722732751b20eda988043fb26201234139a97db6b0725fb5ac11ea1aa0770087432048d1d4b586c100edca00772a1da41dca9769046d432a0ca011b1a8b743a048d2dd3586c100db74307b5fd92c1529741a0727b5d6810ca95280432550e01a95b64b0402322352361ff23823900dcba0047bc98088498560bcca5d64b0480feca58041b029ffb2e5a410ecba5804022c22e22f230232233874961b048e48e82f07ec8ec4805f500a126e247a6e9f592c10b5b87d64b04ca9d06810651290a012c0a11300bd06e2690730fe0710a60fcba58043fb716010a6c5d872a0761f992c10088888c89489889c8a48a88d88dc6a88bc8c48c85bc4d06f87cc8cc3e05d76d0c8641748f84aaa1ed0ec11341061750cb73280461f92310631c1882cc3e80294c9010fc23c)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x402f12f62f80fc2fb166009543204b942a1cc201739542a076e508641739420a05509842c100bb8bc0bc49901f032e5ce01585ecbf4be0b8cae4be4b909c44a87907f003b65d0122826cc8ed97a04025cc8c1db9321904216b5c900ba0ba8bacbe0bcc3c0ad0ad43c83d83b2a160126e0fec85804032a1401a5cb93a0402a14c4185ca83a0402e12e32e41bc2ec2ed2f827f0ed75380402ba2bb2bc2be2bf2e12e22f22e72e82ea2f52ab2eb2f72ac2fb2ae2b12b22ef2632b507b2b606c1c90cb983806165d0e8113f2a52380e62b700adcae0ae4ae8aecaf0a94af8b90b94b98b9cabca9c22ef2f82f22f400ad8adcae0ae4ae8aeca90af4af80261d1c11af2e32e42e52221ad2702a50e22712e623222530aa2e63592c106700cb9740432e6160112b1c7a21ea596810cba85804ab216a58e811369753219046b8ba869c689d6a5928100ab4ab8abcac0ac49e8accad09a88a0ae8aecaf09acafc6849f02e49a0af4294adbf6e58641b963219043a02e21d658ec11a407532080439e614c86412250cb85380402a52a62a82a92aa2732ac2ad1bd2b42b513d2b617b0f90fe0ff2751f813bd97f64b043f660e012e72e517a1e7120ecfd98a043fb2ea01 0x100cf4cf8cfcd80d88d8cda4da8daea6dd4e8136b0a93208048e489e4edd0a8100cdcce0ce4ce8ceccf0cf8cfc6f9e3783643653663670a032f3682a63c32a616010ea9858047a0e0faa9edb7a0402ea5c417b72e5da4154ac4d22040f00cc4cc8ccccd0cd4cd8ce0ce4ac04e0cfcd80d86e61d864113d3213612ad322a97b64b04ae04f82fc32a5d6010ea975804984daf2bb6e68126d1b34ee5cc8641985b63b044f402a615010680a95328043b2a1f2dac195b743a051fdcb619047ce972dce81db73219047b83faa1601eafdc9a0725f592c1a5c973a04032332532632932e32f2f133006500c88bacc90c943b6e5e013272a432c2ed32d2ee32e2f027f0722a609400bf0bf8c80ba4c88c8cbc89dccaccf04a0bb0cb01c8484a844881c47d4bb87cc2b8b178281d0294c82010720ca8758044dc2a1d42012ab0f1759320a054643b7296010e900dca8504ab721f592c10ec87580402f32f72e02f92fa2e926e2fd3223332ae2e33230f83242780f90612750681ec70b949e8294b0ecb978049ec5b81901ac1b020ff1ef1ec13026f) (cond (Nat.blt j 7) 0x100dfce80e84e88e8ce90db4e98e9d12323b43273ac3ae3af2ec3792ee2343703b02f12373713282b3009651104bb0d2bf13f1302ef1c3acbb8032e60012f1fdb951904ba0b94b90ab01d8d836d948641dca961905a32613813a13536d0b3739652a04037837937a37b37c37d37f3a007d17f1343ad3203a53a73a82e513536936a32113912a24db0aa0b841c8cf0c06efdb65190661f2dac1084c4edc4d84ec4d1632200ddcde4de8df0df4e8ce94d98e9819c1d832a5ce0106933d303b25ce0100dc8dccdd0ddcd80de4de8e88afcd8c9a8ac8db0d905f49b36d9442413ae17898b654a045d84884c4036f37037137237337433d37637737a12b3a437c37d37e37f12c17c3603a03613a13632099c9a41d05d85d4bacda8dacdb091bafdb6109041a0cc80372a5c10e4dc96109040325d9410ec963804497b3f6e6816ccc9c78036836936a36b36c36d36e33636f37037300b9613047e8df0dd0dd4dd8ddcce0de0ce4de4cec1ac1a83b6e4e0116d5c5b0b889e8d84a9cd88e946a0d8d63a740e90021d4c0132a0ea7538042a614e01985b64b04ea8e94ea0ea4837e32922d3c3b2a62010fea988043aa60e01124a97cb6b04c89aeafdc7a04c9ea31d4e812263a1 0x100f84f88f8cf90f94f98fa0fa48802c8ee0b80fb8fbcfc0fc4ff8cceea5d82413b13f12b62b81e612d2f407c3a507d07e6069428c2d4e908ad007f984b61b04e8490a983280662dd0e812aba8cb75a04fe1d4ad86c12a60a82a507c2aa31d0e8100feca4047ec7f64b041f099ce8803be328410a049541760b0403b43b53b63b73b83b93ba3bb3bc06f0b91bb2673e93e13e33e40a53a53e52aa3a61ba3302e82f52f650efcf98ea0ebcec0ec47d913f53f307e3f2070379071072301cc5e41dcde0ff050750763f83f607937e078dcbf64b06a32d0e81432b61b042b403b03b13b23b33b43b53b63b73b807d3ef3a73bd3be3bf3e0a97ed6b04e9ce80f80fb0988f90cdcce0fac1f4b8cfbc1f81acfc5006d3f30f706e328541a0402dd4c810740730edb538041d0fcc78ad53586c193b542a0403a93aa3ab3ad3ae3b03b106900ca9840432a60e010783b53b736e3b83e43e300cba910432a612010f227a3ba18f94fa45ac03a63a83a93ab3ac7c2a4ec8ed0dd41d81d002a5cd0106b932b61b0403a23a63a83a91a83b137237b1a72fd2803a13a536e3a73a83b02ed3710922fc37a1a62f51a72f0))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x100ff90810843b6dd6014283e93eac9edb7a04ef86d4e8c2a9d2a700fd8fdcfe0fe4fe8fecff4ff90dcba908cc95091095098aa0390fb8fb46ec2e488cf9d09cbb03950acdfc484ee8984fa01dcca8198894c9cca46a058c3ace00b74340462e31c40ec20ad82148420165a4302bf2be0ea752804380189a0610b46c2dcef5c2a200fc8fccfd0fd4fd8fdcfe4fe80261d541302f0fa07f0ff8c80ffd081084a8ccf90b86d82d0fa47f8f89088b9cc94ed4c848f0a91098f8c38cafc2fc8803801c8580c88c9068c4f8288dc1e3eb3ed233450bc900b8730060cad86c10085326048842e82ef6dfd92c1eafdb9a043accd8888824a994a1cc681b73d61b0403e93ea3eb3ec3ed3ee3f03f142a3f63f83f927b3ba3fa1ef0edb7380402dd4d41184c02a614a010b20be607f2dcb586c10be0e02b3a5cb72a049f94a1d06811ab00f90f94f98f9cfa4fa8a8cfc4fc873f32b02a2185 0x404304314324334344354364374382371ec4653b833f43e4602e21211ed3614214613634221e250ebc4d41f4ca0a908d8eb08f48fd243b46242442b42c0e8743805455242c12100b9741046f91b04844886c0c5cbe448c036e1d410edb838061fb29a8114fbc5a88fb72984241283b2a0e01832a61b05b542ec1b8042742a42b42c42e42f1eb1214364372b91322722343f84382fd06d3f937950b848d88a81dd9972b61b06972d0e81608e29725ca810721231251240108d09109509909d0a10a90ac4a08a90c50c90ccad48c0fd10d0be4fd43d50808a50fcbc48c83dcdfd700db9710421e606712d2e35c484db08e06b03e5e74180af1f0108d0910950990a10a4f950bd0c4fc90c83cc3d03d8fa82d44882e43b25d6010109109909d0bcdb0fc0fe4cfcfc42bc2c003fe3ff4204214224234244254264291b943f0ef1ba2b14333a642b32d42d42e2b03f51bb32f22b3ef42f2f42f63a71bd33143022d1b03f2842961b04fe0021d09813f80872108048f5b439182ec032a60810730e50740f143e3478071e12e8090d8e2a81b4) (cond (Nat.blt j 11) 0x1011ad1bd1c51c86d91fc3ad1e8edcef4a991ed181b490f46dc68c7f46e06c8eb12b89a833ab4ac37e26b3bf4642762783ea4391e31fb172173a8cb93a045cc698046946b46d46e46f4701a11fb4a00e92242fb3f04782fa3b53aa1b43bb2a447933e36026a43e6501b52681b717838f90af8ef4fb89b11891e8dc49d0b949d933e8437245c0bc0a985c4fecdb0984c8942780eda87805d6484281149a45c6972e4a81061b92d61b049eb2fb592810119d1a51a91c91cc8d00372a1c116e16f2343f90118519519d1a11c0bc90c9886c13fb009621504ce61d658ac127c075210804be4998043b43c43e4604614624631ee4730bc2ee4703e336a46b2ed1a7742961b04dad1accc0eb4836d4303e32c036e51412690c87428046948e06811f0eccff10a8980d8402d90c413b0111891a50ad0c90cd180ccd50a586c117114ce818cbc01a4029509012272681761753e1174010e50ed0f1190e86d90c824142d3734253a90e3010d50dd0e50e8fd918918c5b108c3b5d4a012733f72be3f93fb 0x1012992a12a52a92ad2b12b4b90bdd2d12d4bd12d8fe0df52e4900b943405398bb52ed3a0c9d506814b900b983004be92b01dc1b49ec2e150a0198732190432e1ce01cb8d65b04047d47e4a24a44aa4ad092e8fe85b92d4a912e0047c47d47e47f4a04a14a34a432f4244a93ab4ab4ac3e94ad0fd3ad3ef3af4c44bd47647333133447222e237f543219041b11d36e7d52c11e73e33e23aa0fe23a13d23813a426011e51e91ed1f11f51f92812852908d4afccb12b904210fa4a63a84a74a84a932b4b14ba3ab3aa3ec4aa4703ac46f4ab32e22b06a3311e60fd23617c3710ba23846d4b3fdb97690478061e74bc4734744b41e10ab0a5105c832e34674b62e53f84b83313332a63623e22ae1c824392e75d4e8124a00cdc3011d51d91dd1e11e51e91f11f52d92a92892912952992c50e48ec8e84d48f08bcc8cd8c047447547647747847947b47c16e46a3aa0f53a34a34a43262bf2ce95294da8f8cb852b0e9cadc5dc8987846f032e60a014b72ac0b82a136147d23a33d32c3bd32e2a9829541a06e53586c1754d61b042f0ca5042810cb93280403aa6101a9ed75a06e75d0e81235)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x1012f52f938138538938d2ad391394fcd3a8fb13b13b4dbcdc0184fbcfb90c0ed511ab4fa3f04fe0cb84380428c2a9194c9c294ca4dccdb4dd89b13e89c03a94ca0137c00ea85404de5090bc0de03b2e160126f00cb85204ab2e13586c10f51f737f2611f23e01223fd3a4012d92dd2e52e92ed2f52f91d138d395398da0fa11c939d0a53cd2a50c90ad0f12c1380b1bd3ae28c84c8cdb4dc0bf4c88c80cd493b133e3ba26a37737526c2af2f475b872a040372e1c11e11e22300bd23acbd975a04ef032d4ca013762b70edb528049814adcc681873961b0404ae4af4b14b24b34b54b64bb4bd4be3e04bf421f643209053a90a50cca90bc032f13232af2ea2e82b13b62f532a2f2012b12b52bd2c12c52cd2d12e52ed2f0cf8ef91a12f4ffd3a53a8bcd0a10c8a8cff928c8f0ec0cd02f0e9cbbcbc0e8882f72f92f82f632b1023222ae2e92e72b02f43b52f1329012c89809541960b0404ac4ad4ae4af4774b04b14eb2fb2e82ec4b84b94ed2f82ed4ba3fc4bd350c4c8d38064bf212cc1f81d0a88bc452ee3e52bf2f21e553586c100873250492ffcb8d95b046 0x10148548d4954993bd4a14a5643752f53134ecd1b8bc90e50e90ecfd94c8fe51c4b950d8fef6e9842414730f94372a387a943a04a8c1cca33e0087326042814a53e94c0db4dc0dcd1804909b8dc50f14c4dbc3a1cca010c87328076ea5824152587ed65a04cc21f2e96813a527e72a541a041c41be1fb6568127f3f94203fc013e13e93ed3913f53f8b52452600ba96705188fa9498fb53bd1950a8fbd1a51a09e09e6eb59528146343400dba650432a50e01d653209046850bbf59442410cb6538072a7b5ac14b7ecbfd6b0404ec4ed4ef4f04f14f24ba4f34f44f94fb4fc37e4394fd2a833252037f521070dcb960904fe91cc0372e4c13f8dcb9659046e0d8d2e4fd8fed0f1498fe8fe46dd4a8199480df4dfcff08d42c13fc3b6a0e014c3b2a1f596c137c37f3094e34364e1525277b8d654a050f0ed42ec3aa10a0100a84240418cebcdfd4a2df5952815254230cb742805d46582c132582b751a0404bf4e04e44e54e64e72fd3f54ec4ef3723f14f04321ad4fc375714802983521523782d0ae07993f49bcef14e1d0a8113123947f) (cond (Nat.blt j 15) 0x1014c14c94cd4d54d818d3f14f14f91ed4fd3a508d1f92895814a09e0052d52e52f5315324fb53453506253a53b53d47a52543f42253e47d56a56e463112811894809f9190f2b02b1291b91bced0e889995acdfd0e8af4029d4c0137b65498dad0a2eb65ce8142d290a10b0edc052a52b52c52e52f4f85315327d4b51814dd4e14e8ef0bec9ed488ffd3994ed0fd085088bb8a425539590b518d191194cd5090b56747d56b1d3f4612313d42933e1373b33fe4235661018050fedc88051a11b72365d68142c3ae00ae89d50aced4052852952a52b4f452d52e6c25345355364733fb714dcff91d90ed0810cd1e4aa4aa935202fa4624ef33c2a742a3ac0149549949d4a14a54a93cd4b14b5a53253353453544edd3f4fe93854d8ff50810e8cc0ffc622d56256347843b5662b543e2764f80fe85a943a044dc4c50a14ca986c10cba53804eb8fd0fd8fed4f8ec09c183f3 0x1014e54e94f54f95815841b8c095995a4fac3ed2991acd1694f556a0fc3755764f74340fd4b50fe4ae4bf3f656b5333783a7014e14e54f14f54fd5801b4b53a56556846a315a55d53d92d12f8ea02a1d46013bf10ca15954bc8fd5e13d8cc0cb90ac01d4844143a26237432e3b52632e10ec872804f80ac4af0053453553653853953b53c0691d4e9585589590f98c95198852c56557123c4f23a44b05752604f34284ba32d32b26132c372005421304fb4314842010043215050e9d068123e2ac32a0fc2b443232000dba450454e24713a5325))))

theorem ok : empty (outer blk 16 500 17 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4]
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 16 500 17 CC8.ok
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
