import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H3_R2_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H3.R2.H1.R1.H1: CC8 linear-resolution certificate + geometric bridge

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
  [[(1656,true)],[(1929,false)],[(1657,false)],[(1673,false)],[(1110,false)],[(1963,false)],[(1401,false)],[(564,false)],[(2748,false)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10ad0dba818043f606950281ba5c94b0400fc06a135173783f80372d88106030d38f0b1404851484b1b003e81a06e84d05e140edcb68045d49c943209045ff7250824117d1a01a11a23c3aea1a0183a942a061aa50e810fa0a90aa243add8e01dc76549045fc00f17c6c44a8c582d94860100b6534065d4842410b632180428ee31d8e810f283a752a04ca1502810eba838042a05cea17652c11710039d51a717912213a17d06d765c94b04371d8e0107b07a86a753a058e1502810dca86806a17252c100e1680fedb68045d7b719524100dcb6006d97252c1005c4185db250e811750037c4b41c5d53242c1003b85dc4cc19c3b7196010e11c037258410770bb0a02c4fc1e458058800eb000004f045cc3b03b459402a101412401d90141328760a054e1d828184a760a043bee9f25ac10ebc9654090429c2c82d418c1a5d07a06e06d134128077b8c753a044d41bc4d84e000e116a0e413c0e6cba760905c00a87010500ea085ac2884ac28c39839c3a43b04fc3c000be1670e1202d510a1070078504c44125130072128a8d964a041e439cb0620839461250f300295a06b6c00bb0a41640be1360bf12c0fa0a50f713a0720f9a8c964a041d83903ec2602a99073002f0384c861c2c10f10ee002dc5802e84c82f002ea148112207a0085322042f02f4c869c2c10ea0be12e0e1283984844c83b03b83bc49c3e020f40f30f70f5003c3b73e5ec1764c90b044d400b11390b212b0b40b60a10a20a30b9532a70b04f542961529c2c10b85418047183a419037294e0106e06c071dbae97b041d82e950e010eaa54c90b0439800f90ed4401301331280dc9658044d04a4713320912d001b84b829c482e9f242c10a30863218065d8c8241184b848c4c04941941903b81981d036dd4e010dc7538044b7b1d50241fec960904494007e06607f0a34c3b83b72d6010e10e32c1b41b81bc1c43add4e01071101c99da85409041cc1a43b6a0e01074075076077004843841b0037258c1fdc960904a0e90ea0eb0ecfec76090771d502410ec75380400720fb075581882fad71d0e81b5c763a043aea16010e2baedc7a07fb6582410e5c7d964a041d88001ac3d01b83981bc29fb72582410a7302842a9455628184739a0b600b543406d75d8e810fba85806d72592810a59643209042981bc0065341981a965d96802e14d01ca8540905b45c75e7c1800cb85309054111001842e836ea16010aa085321804e3eeb25968100a75300436e94e0101a000002f05a781e03fb6d60100dcb82040372d481b8c943a06d7250e810b83218042d4c86019653209065d4c8241985320906e32596810875318042ea14e010b8543806a325968185a764a04372a0e019764209060e9d0a81536421a065d08424100000003c1000001f042a400001bc1000007f041e4032e9cc100cba75040261d5c164321090650c8424165321090421d90e010875328042a54ca01cb7640904025d4d4197531090402614dc10db7658043add960197321090660c8424100a7320042ea0ca0106b065edba70905775c943a06a3250e810660eba328043ee8ca0164adcae97b07fb7242410dca85806ebfb5e810fedb8804ded76409042e14c601b8d765a040383b72e2010edc75807b6be5ec1312a8d943a06e31d96810eda858042e14ca0185a743a040740325d18100dc943051fdc9409043fb72e01fed940906ebb65e810feba880403fb2d01ebfdc7a07fb1d0241dc76409043b1d960100000023c15036e8ca0100edcb406eb250e81edc940904028d00dc9740437250e01343f6ea2010dc765804aec7640907fb250241dbfec7a040000005f0772590241ec9640906eb725e81dbec97a043b6ea201 (cond (Nat.blt j 2) 0x1173c97640904cbcea8ccc03213222ea17b2383aa32337c326327581dc1e01d8bd01e8019500c1976540906619502410780086536043ac4e190087636044ccbb43a44c82e44865d5042410b9d97540907a5d50241f975409072dd50241007540305d52502c1754960b06e9cc824100732030402a5d441175173cbae97b049db2e9d0241cba7209047fc890b94021500c100bb0bb4ad4dd4bb8bbcd9cbc0bc801d50d012f9dc9753904af1d6550e810a607316c2ad2b90098547065d0c82410eb9843209042ea10e015c8c02ea146012a7276859321a04036e9cc1fedba7907724c82410edb85805f07ad97320907e5cc82411660fe13f33032427132fed9320904c9ae1f652c11ff658743a049d82ea196012e3a86d93b06a1b652c123523600765370462f3224225732c90b04c6190281a8dc73a042ea0c60100ce88d899098b1db652c100ce0ac8ca8bec5946840372514185a943a041985dc19c4d81a002ac2ad2753352ae2af3272b02b20075430041d4c860127d005320304014c814127e0085430040148404133fb729e41fedc96907fb724e4113dfedc95906e9f24ec10b42671f60c4889c82f89987e29725928123c2aa0e71ee009fc9a06d801950dc10b90fc1a21ed1a31fd1fc00864340468c021950411a41a5009ec9906c8c909f4bd89fdc751940b054ca502c13c2803ec365d0e010a41692bd00ca971041ecb0b207a765954b041ef2e1d524112e00a753404029d450112f384c6db254e8126116f008320304018c80c10aa008210104018840410e7009b48d83b99006532505a6c2fc288026b2341a22f426d26e2e60ed940804037251c1dc4320906e9f10ec10a7321804c9d502810ee0097545041a7725d52410f300a8753042f82d421d94a01009808a4ba498898caec0255000100954020402508041009430104025d41c1009754704527fdcba759042ec29d50e01fed970904d60b0742615402361ff2bf2382392b123b7170b700765310489b194c8241071008765404021d8d010ed9658045941a019ce0876418048eb71904241d96410907590c8241b75c64b065d7592c11b10bb289f81b03ae10e01289fae3259281b85c64b046ccc615028127d0eb8318071d7592c1164007b41d365d902412adb8ed97a047883ae14e01008807a44dcaa49ec895ba976549041ec1f01f41f801d950c107e00ba974041fc9c32e9d52410e60f00a00ec122585e801fb1e41322a41fd2761ff220fed97690403b72441fed93090403fb65410b0fed9209049a01e003725cc100dc933042c0037248c12621780e400edcb204032a5d81b87c93b06e1f256c1ba7c95b06d4f24ac100ca943042883e821cc86010875438046fc1b802d94d81fe9754904394018c81410c21d94e010640650660b6007949b87a06d94c9902c1287b868061771650edc738048ddd725928100c9732048d9cca582c1163006fc9a08e878c91c3f8031500811ad00c6401043dc2f69db182c11b500693e5d902412488401b9dc73209071d7652c100c7530043d43b714e011a4c5d964a043b85a0025d8041005ec025d90c11acfed9649048ec6b6a365968116f1ad13716d1ab17e006b88dc6c06c48a535d87421d48601060521640b0418001d900c1ba7c64b046d3190c8241006a45c400000fc10be2301a92221ac1ad00a76550765d95241e97654907e5d95241cb76549065d9482419765309072eb65ec10653218045c05c45905cc369d4e011730660097403054c6502c1761940b06186502c1732940b05d4a502c1762940b05d96502c100a7610042ea18601bac973a043b65ce010076320058e9d8a810ba321804ca9d028132a650a06e9f252c1cba65490436e98e010bf286c3fb655241fedc949043b698e0100dc953046abf6995241b8c953a044c818890fda838076a195241001dc7a46ec5906c46805f3b7255241b8d973a043729860112ceca654905b328650a043b2a0e01a86c95b04006f1e11b313ccba94090471a81731b66c5 0x6db61ce81c87e94b0721f652c1d87e94b06dbb20e81baedc8a06ebfb6281832c90b050ec03fd3e63ff4204781eb2380a87658048cf2ea1ce41ba8c97b048c03d42f49c90a10905c43e48dc03f93fa3e24a23fb3fc4743fd3ff0ba87680402ea1d810b407a70021d94811e423113e22d0097543046c87e86cc4b84bc2d04c07e44c454233e73b93e51671323b83af133410d04d941752771b04661c9f88d91d10c4eb0dacaad0cccc8efcef61a9d0e8133be94320904dc4ebcdc8ff4eb35dba52c100fc4ee91e8fd11b0fd45a1d17e7829d4c601785a0f841e88b46acf986905133e973209048c09c5846046e42b3a62a53643b43b13e73663653e917042f3abed9640904fe2e36596813e83ab3ea3bc3eb3e9011d4fb919c025d0dc127a27e32a750a04643b26ccbad65b07b65d42410fba53806ebfb668100f951b8f9cfa1180fa7b72e9e4100edc950518bb65d524127814fb01be5d7992c13fd08cdce8cea0180de0ab83b9e00f80ea51a50ed080a8cebcbe8025d80c13203763a700e9d19d0e4f882aba5d902410bb3f937f3a533300ef0e94bcd194ef8efd0dcf80f84025d94411bd0b0237238ba76549048e46f401d951410bb164786f48ec3fb65e011bd9764329043c50a3b65952411753f2584b4029d4c811620a7530804021d4c810ac12b16e3a92330e20072101072e9c424128025d8d410097637048f821d8c20100a763204980018c4041006320104ca95028122313c13a379b8d963a04fa4bfcdc09849d89810a08f88d402bf4314232314272ac276db8e97b04bf4036ea00142907c36d060309cfb71d524131a540a06eb1d4e810dba31804036a3a33a43af3730ec2243653200740f32ff2733bf125a86c94b06a1f252c10e70e600d9cad509ce80e84fe4e8c3fb72601181c87f0681d965d2c1410a0ff4c1a10b658ffc1c8236e1ff36006e00d90ac84a07fca844db6bb25e812f82232f907127f27eec7654904ffd080037842137a37b3f337d1661b31af13517d0b25c5f0a0ef125369d653209046d04c8bc83fb596010741673a0ed64109047b7990c824116a06f16900dc97606e3725e813fe0dc973804bc4bc8ec4fd06c8ffb1d7992c12f33f700dbcfe0dc4dc8fa8df4df8d84014c84013321e20ea3725e813f91ccc0ee479088c7948fcddc3859237207d891281049c036c3f536e36f3e706738f975c32b0478fb10c82411a0edc320904dccda87dc3b0540feda8804369d9601da7ec4b0403643ed3663673bf064601e8dcb2e9d4e4133512000a975304794c981f059940d87658047975cb4b065d710ec1c9732090480f7345d21e9d0e8136e9f712c134fa8033b3e433e3b63603e73bc3e92fe0dc743804e98032dd1c100ba743046bc7bb2d0c8241fedb749046b88a0d9cd802ab2e9d92411ff85a763a046f6ddb10ec1169fc43209061f6d0e81edbfc4b0402f82663b83323aa11d9650ec13ba2202f11e437a00cb4bd8990ed8ea0cc82905168c976549046a86ac4bcee04c4ee836ea1a01208c436dd8e012a82a900ca4ec8caccb0e90cb801d94cc12f91650f62a313f18cc8683d90c8241975c64b043ee5d7d92c13b12a53b3edbf97b0402ec3ac37e328)) (cond (Nat.blt j 4) 0x43fb25201018918957b54edab589d9fc02a61c4100ba8740436a1da0100a8764042a1d92012244231a30097645049a25db252c176dc94a051e51ea5d950e414ff976532904032ea5410a86438045f99e40371d98117e17f0a5320806e1b252c11ab0dc64380402950d011ad4e0a5dc94a0436e946010fdba580485eb1d100c8743041dc1a86f468c29d086011e11ae06af942109046e43cc7a92daec76a046a7b1fe52c1014859942b41a86f57a06d81b805b25206640a9241c49e02b01c86f0c501cc6d4d0aacb92109050162fc92109044b2e3f25e810ecedbfc9b07b7ee1a8164db92a043b590e01017857896a97905d45f06841f439c398743290581ae13a0c4016a13d98e82881b46c8029944811b41aa765921b0436990e0107d136fe921090619324ac1b64c92b07193a4ac1daec86a0436d90e0106f071016d53b18f96dd8c10e02a194e010dc6538072e195241077468865c94b045a05e037250a010d65318045843594c2010a87528045804e9d4e442c10f94c58059d8452a049835948601142950820106a477874c92b055c01b002994c81016a15c168869874209043d3a508424198421090468596e10a81690012e56944b01942a1d0a01743c92b0436994e0157da6dc74a0429908601015942b43d25d908641686012c57d6e1f252c122870036e190170500cba650529405764ad12a131b8dc94a04a0db65380528996e1d2810dcb638043fb2da0100c8745058ee10a81fec91090610b246c10128edb725281dbec86a068ed90a81ec8f97b043f6e8e01dbfec6a076ffa6281c65e94b07fa5082410158d1e56f429d082010a642080661d0864112b65a874a042e994e01014f149593e10a874080520ee2e816c2e70f72f60ef0f63c29cc42010c18c842010b10ad0ae014e548444930092105043d02ce1ce486c10ef0b11805364fe875942b042a0a0a7521804298c8201a6b873a05486502c10e90dc9528043b3fb255241014b8299cc6502c10a2077873942b04052a46152c5a5209753940b04025081410094207041f8188ef83801a81ac1b01f3fb250a4107e07206706d731920b043881c02e41ac052443b5ad52652757f529074753942b0401d4c8c100c9423041e110ab0097431072dd0ca41ec9432907f250ca415aa0620b865db74a0520feda58042bc03594c81a5db74a06e3b25e810fed53804295086010feb868054ebfc97a045d5eb74a068f550a81013c50a113c28c84201068065ed94219043fb25e014c2a6197652c1fec4219043fb68e013c1fc3fb61a01d87ec4b06997652c1a3d872a042994c201cb87219054dc8428103250842413804e13f853c0653108042994c60137607800dba62043fb69a01daec98a0558920c1e41c0bcb87329045180ec8742907b21cca41317420a042a1cc601012d52ddd4e486c1537421a04dcb87429041b419804b147a0640e223d06d06506c53706e0fdb768041a7b6dd5241a6b753a059763942b07b2508641ec942090403250941054210804c5508281ec9210904298c4201763921b0404a44a546d3bb52d4a64a74ff00321040400c84181004320304010c8141654320904010840410a600cba85042845c8be4be8beca80394489d96612c100c987504288bf403a61d4100f9875049f838c6cc6d02a1d8e010a87438043a0fd8298c86013730c6321804358c860100a643404029950416cbd402994d0136c00c65340403594d014613260a87538042e87ec7e88a436e1da010eb876804190bd4b4bd293e00372610165dc94a043fb6ea010fdba68043721da01dbec98a07b21d52414ebdbfec8a0404ec4be36d4e23b933042a00de53afb6fe62c10edba68053b0533136e6d2c3721d5241ebfdc8a05f0feba680404e54bbedcf98b061d7252c1badc87a0404394214e143b4b312b32ad94320904194bb6ea3252c1ba6c94b04029d0d0165a743a0402a10d010eba658043ee9960100ba6520436e996011e90a8321807aebe62c10dcb658052df6eba62c19873209043fad96010edb65806db21ce81 (cond (Nat.blt j 5) 0x10b801de8183a7b4060b1ed80190c84131880fe82efe5d90a4100c964505efc036dd9010b31b41f8085320805fe041993724a811f31eaedfcb6a0407720621ed0864318044a449801e01e11e3edfc96a0479079407a56bc060b9ea018207aa7af00a764004371d92011310dba64804032dd9c1cb7632905a13813c13f0c4acf0f3061005432104d01df9ad418277a07f97a30a7431805fa43badd318ac1104b4f12c5b3431620b042c4214c42016fa2e71b3067032d884241fc621090403f25941edbfc6b04191d36d8a8106501dcdaa9ff1dd9fb9de03fb2ea58a410b31240e5123cba762904486129d8e811d69c36dd5201543621b072dd4ca41084310804df54c5882c101db1db4dda5d50ca410602dd0e486c11a11a244067e76a7e200ca96305b842a76fb25a810b80096543065950ca41f96432904036d958108542080570854318072ebe5ac10db54380590e486c1175145dad5324ac154dc92a07b7f2d681140174edfc95a05536e4a810ed54380407bd7af7390a5b74c92b045b45bfb7f25e8174db92a043b5d0e0101cbdbe1999ee1cc5cc9ea9cd0025080c12b11206803fb71414090eb161439542a0403e551414f200c95450403e5d5410bf72753c4263307829d50a016eb77479bb1aa04bc19dce534f906e0064211041b02e43b25920101c95bb98f1eb9c9dca1e81ca84e001d080c106f437943a72b0436ea520112a4446fd0af36a72c4f00c2d83e02e02e83e42f83ec3b325fd96c10ed13d01c818ddea5c8ddedc94c9c2a1eb5b8c1b41c42b81b82ac2c01cc2c41e82c81e59ec06ff6e87a877a06507b12212307d06b32614fd4f44712b1806e76357a7720779722fec9759041d14b4c90296a4f24ac13f26bf30e144bc1a01a72ebe5ec167e6386760740756f46f6077127079edfcb8a043b61960101be1b85e85beddcdbf5bd84b0c3403e5d14167a7633f469aedc0fe75ca2ddb252c101bd5af98b1bddbe0e801e833ea0eb0ef4e352ce6543290406f36bc62a77c6f676e6f76f847d2fa07b7743a74f73e96b67763adcba932906196a4ec100876560436e19601602b4025084c16ec16a122421960b042a099c01d0c941b75c94b05cddabc3c994f24ac153a742a05db5ac16d836950a01daec65a045399abb1be52c124037259010dc642804901b8db95d4e58ac1753c92b0403258941daec75a0437259201c76e94b0659084241087642804063b63ac75e94b05d8006b86a15ef7616bb7336bd0ebe974209072dd08241f97420905d0a582c13e5cba96090490fecb88042f8e6ad7daf0530b62dec9620905c3780db743807b1d0824173601cddac5ca5a9e16a592815eac9643290406745e27346ae7266affec920907b2be5ec162c5e66249654209042150860185dc94a059fda85a8c21908601129443614c6010b086dc94a049bf5bb292810ecb8580436194601273a43c92b0616e90e8165a421a04198067c6655b372567f6f76a107865ec94a075bb25281343725d20132d7263333200da743804369d0a01743962b059d03590860167000642030436dd92010da7648072dd882415ae08762180725884241019b98dd695bdd9c19c5ba59c80325d94136206200c9755041880325d14100c974704032591c143700ca7570421d502017821d50a0100c654504015080417595084241ba7c65b0725d4824173b2bd96c1370438752a044b50e9d4a810eca9580436e10e01c9521090436e90e0100cba97072e908241b97c65b04369086010db9748076bb1d281db9e65b04bb612e54a81a8dc94a042a108601015998c4afb6e3b1ec1edb8759040325d4c1975c94b0421d50601e65410907d9504241c97e65b07b1fd96c1 0x100196f063a01961063ac56fd1fc0869ccf4985ecc98c18ad4335320018e7754962b04c23416a16b431061941864ec7542904196a01fe4196b06394193d0639c7bc4b45d550e486c106f0dc954804597b27d96c1230dbfc97a041965c9fe65a071d398ac1fe62109040062e81963062f018bd064d418bf2657c1805a7fb258a4122926b1fa5ea84a963a0616a58e811ab0876208050c0187a57016616f06a16b16e16cec63109042e818aab75c63b07b1d4ca41165064e80061edfa4193b062d4192d062ddfbc37258a01060b07d07b45bc037195816e70dc54380479471141b55ac0601730c18a84f91ba0638048c49cbe90a420642f71251262ee008b0ae86d86d4016e1641731741751790018ac061d419350649c18b1130063e018702b3f9653290403e5d9415a7062ec7ec6d45e018b442416f001872064c81924062b94d158cd57012d00a74320418f447626f061b11ecabfa594ca41473064ac03a5d941367186c7b1d90a41764c92b0418b5064acff87ed94e486c1431920b044a4006284192a063f018a6062ac187a1661623fb168754c92b045b81bc7c42e9c00da54604b947871d3a4ac10018660649818a0063e3e5d0ca41e974329056b0f0ad009621307e5884241007642704371d8a0143a762a04fc0186f23d6c4dc03b1d941ec7f96b07b18842410fecb5806d5318ac113500db754076ffb16812f153a4ac12b400186d060d81870063a07f8e1bc2fd2790864208042f4523310029d90814374b500dba640438cad448cac8f9000e83c0063c418e3061b450e6061844a8484f887b76c92b04c53ec76e92b076ffa5e812ab00182d0619d2b801d90dc10bc0fc3bd763c92b04aa818e600ba641049a0d0b6001829063a41863062ec18641b82818e400a765207fb1d8a4143142a00a864304322408edc3d83fc2d818364a700183f062dcaf4b229076001824060f818b600a64320529018330fc0f343a621a04ecee9b24ac100182076e060e818b247f9765429048f52803dc2ac2b86c616990e813af390850a2997252c1d8eca6a04f1b427a1b71bfba4c92b046c47e46d007fa768062e81833060d018ac060d48b46dc1e92f03fb652011b7d97e65b04359082014bc3479002a5d0c163d4344e1baec97a041e94893984f12cc6d46dc9769daec96a053986e88c91d428028c9c217590e81ca9210904fd43fb61601864a92b0763ae9a810d8643804006091fb5cec18ad061fc0325d8411b57271b44be0b30018227eb739062ac182406094187d5bf0097647040325d0011a8009743204021d500100a754004371d520107542080401d50c810f50dca548041ef1950ca41063c975329046d87c86e10a19ed49c7a86ec036a5d811be1e01e238de8f86ea3196c11e60da8548076a3b1ec10feda4804036e9081cba43290469762109046850e1d8a811b3b84c62b0612e58a8121401faded1c885f01f8c0a431080428007ec4646128e129d4e811b50da42080491c5e4031884c1fec621907fb084241da9ec6b04743a962a046a407e17aa6f8172074c976209041d41d807e17e2060ea5d718ac10c6846940060e2e9318ac1a4b962a0403b18941db9ec6b0407b87a16ef06185ee9eec18337bcfedb87904316b4ac1ac1ad16d16f5a51705ee173f654329045d42d85dd3987c85e86885f868007b577e6ec060f818307b97ba53f5e500cb97604eec4f01835061856e002a5cd814a97760dba8480438838c39020f812e0bd1301be7e30ba6300b9))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x400689a590c8641643910b042812d019fd742c91b040067fc19e806aa01a22069e81a24068a44ccca929616990a8183a642a041b01f1432700f964505be7b6fe5ac1068b01b41b80067e819fb0678d6b82e1d8a015b9f976219056800067dc19e0064b819f9067e81a725b85af0e806a952843a8bac18e406494bed7c4dfd7f92b4fe0fe57f19865d9506411e13fd3ff0a5410804950a009410104a48b4a706757e432c91b04b30d865c43b04d0019f1067c819ba064a01a7a067cc19f4069b019f6067dcfb41a802550c817b77292e73a600a97410403261141060848ecbb5691edd6a0c90a5af5a60bf069f11e018bb5f5063f0fbcfc17cd7a18e06e4fd5290fdc029509013002e190c10a52108049f94321905d5740b86528043b594a01c87f94b050dfb7f21a810019e5066b818fc069b819e80698019ea5a0069c95e419650db752804b974321904db814c842010612713e95e76a2067cd7a763b25e812ec066901d819eb3340854308050dc84281232e9c864106a220e9d8a81063e9206806a06b83da72a04fe03fb60e010019ba0668c18f10698c19bc068d419bf363756a0cad9856b519018e8198d48a59d07cb74219054c41cc6903d819ea2e40678d0d884281064cb76219041d818f4a7db96a0418cfc80068c14e56f10f54fc0066d0197d068f419b6066dc1a2f066e4197706906882169d0a81066bc2148420145d4a586c197532190489442f326c065b036d94a01066e65d9486412b9066fc00639019b0965c94b047fc3810c9842c1cb9610907f25842415cf940066a019a9062fc1a31066a819ab0688c19ad066b9d950ca412651b01f223f9854329040150c941654321905dc96a42e1d9601063f8d88cf4de820c842014b36b20da754805518842810dba95804e9cda450a743080468001d50c4106a3335a4481a2b061f01a2acb752190418fc00197b065901a24065f4197e067d819a047d18b32336728dc09ecc005420304dd46b4ce818018793b63cd5650da84380469d2bc036e8c81a3d752a0418141b3001979067c4cb0c855f58a97f72e588641fc96219041a2262e0db965804ebc0065c8193b065d01975067b40365d0012f933d366271c97621904dac2ec68d600edb9504eacd883fb5d2013331c0150844170186c0659c36ea0e0100cba87054db2e1086410a842080400678c210842010a42108046a3fb1882411add7ec65a045e7b6588241105bded46c97f6129d8a81da7ec6b0400658802a1510116c00a843204916c0eda43804aa4d752a04b00193d066d83b6e8e01067a03b6dd201ba3c62b0548fb71886410a8430806df719681435210a068edd4a81c975219040064c418fa061a019ba064cc1934066b019394ae5d3c93a43b6e96010edba480419bdbac876a07fb721e417fa13e4f800a543604294c86013326f95305322bf3212e11352e32e676206480b9cba45d8584ba8bf08afb73d96c113c2bc13d0dc843804032611c1edfc98a043b610e0184d962a0613714a8117fb718a41fedc60904595487182c13ef00192297dc65a0613718a810ed97480469fb67f1ac10018fb0639018320669018fd063f81976063fcbe002ea1c4100ca8710402a1d0c11ea004210504edc01d0c841cba73290439403b72401097a4ba8bb9b89cac8840063cc182a065f018f5063d8196e063dc18f867d1604fa27b065d168d69d68b23725e816f61605e8062d458419752222230dc86580488c180590aa403b258c100ec96505ce590a81009643204aa403b659c113d2abec9632904025d8c4108763180505b016d064d418ad1118c8a86dc8a10e5886812395342c18af7b533f15ac47d44cd50e58ac12092c196e34c (cond (Nat.blt j 8) 0x116657e0edc868045a01efb73e52c116513a65dc43a04006ca81af3069841ba506e9c1af71fa52c1186f85d5af402e1d9010e012f7250ee9724ac113d17a13f1795775be014dc036e94816e262b53b53a001b7fba8c93b041ae660006c881b2406df5c9dca41ae51b706ec01b6e06dfc774bac0298c9010063213054d88428106000321020421d4c20166a3a4001ae506bf81b7700a76260402a5898169b2e91b55a00fe0fd1791694429d4ca0136e06c9c806df41a82fd4a9d06810bcedc7419065d904241bac743a041b7106ca8ca90428122e93246c1061001b6d00c764504031d90c1edc764904406db41b6b06c90ca990681732910b042c1b001aef0bb1230eedc6e94b042ac006d941fd4e990a8106ab81ab0001ae8067fc1b7106ba81aeb06d8dcc01af24ea365062d8d9c1811f9bbdef81aab17d00dba84041b7506d91026016a4ae1305b2e98864100a862304021d898108721080449802a5c9810a9210807b7248641643c92b04ab91ec5e91f86edc9619042e81aba12c13d12d13b0bb12e063d41b3c00a752205d52586c106ce0288ca950681066a0006d8c1abd06cd419f7bac964a042e02e44e070fd0ac001b6106aec1b3306af01abd0f646323d23e137367edc962905fa10a819f40fb383e002150c810d8543805d0e442c10fd479edc9109043f4299186eb1d9281b8c764a06eb1d96817ad4773ff250e884281427a5c764a06e8b246c1d8eca5a060f6e8a810f10019e106ab01aad06c94da0d881a6f2ae0c006aa41a72067801b3206aac1aac06c901866061c0ab518c18e03660dba548044a4ac75950ca41069b119b25f596c100dc9650772588641bac974a04025d88c14691741ed4652e106bfc1e7b71882410f1ba5c62b042d80069fc19b606a841aa20dc9408058d41b204ef00dc942043b7252010094323045ac2ac294911b8c1aa547d061a42060e108c18b24753a80019b1069f01a7d06bd50c02b02e10941afb6a13790f93292f8068f44bc1afd3ed08ce0cc819f543406c0fb00a802e81a838800698419af06c841a7a069ec1af3069f51ec01d9504147b3a27b10b5061f0cbc1af80032100042d4150c420147c32e00a765005f667660001a73068f019aa06bf01a7606bb81a781ec0f666127594a743a050e50e4842816644273704fb16463d06bc8197f7380697401950c41069e86912d4ded1d4031d90412e2479067a9a004321305d0a5ec9321906594c8641cba4219053c4b0b7ba8c96b057f83a02e1d0e01065b599860fec8680589619724ec14780a865280419330b900a5426041ec0068b5d47a479dbec76a055a42d697724a810b5078001a61065e01a6406af0036ea0810688c1ae36fa06ab018cad42bd0ca442c11d3c91d4de91d01963764c91b05ff94a990681652c91b0436e94a01375064a036950e01001a22065c030ac0dc6528042a93d53cc006aec1a6837b06af80068d819ff06ac41d42d50f58ec1aba0699d8f43ac1ab9686cc6c8f06af40068d419fe065b01abe068dc1a3806ac19fc1f99f50dcacc182363c067e03a81ab806a843061b0bcc8f82c950d842c1121066bcfcc2cc4064cc290006af01a35068d81aae068e0da440b2e94321904f44dd4dec9610904de029c288a98006ae41aab068d41a2c17b2588641065b0dc81ccf079762c91b07b1d886413bb4e006ad00068b81aa716983a962a0568f2ea58641180068b01aa42fdfec9219047c47dc298842010e2381cc19ea0bc24536afec961905d0a586c1432961b041a200a3 0x1001c723e657b086510804014c400151a320a065d0c424107f00a4312041871001b28071e81bf4071b01bf567e06bfda855a440653208041a73064a81bf80708def41c6e00a7322041c6b001b2506fc01c6952607906fb15a0c06392196a52c108653080402194c8108653180436194e01753920b054e9086813b5fdc9209043b614e013b485dba4a04006f901afa06f981c3e7677ea6a653a872a0588d8f661c8424146533a5a810285cb61d2482c172131a740a04cf8183e070f400719c1c39ba7c92b04eb01a54e9c8681060edbf41fc006eec1ba406bc81bbe070d8029951414393a10a643180598cab1680029d0d8106b99dfc3070d49fcaa50071981c3606a9517bf16f06f81799ef4ab8e8d6fdb8d8941bb6d9421090589d8dded42ac006ed81bb706dfc1aed06ee41c310a034507a73351f5f74eb33b33c46f7bd16d06ed1cf9cf7723a5ec172f5ee7ba5ec5be3a0864b92b057ec1baf5fc6bf00dc864057f81aa05e063c5e35e40af060b57cc006ec81b7b06ba41bb406ed41c2d067b5bd18ad8fc18b437d06ad81b79426170069fc869502816bc6280dba218041bae63625396eb1d0a81bac642a041817898a97902981b83936dfa52c14f506cb8371d4a015fa06aa19a46667070bdecc58c7e17e402e1d1815fb625001baa06dcc1ae106eb01bad07095d889c49ec3b6e8a01070dc192706f981c27069daeb250a817af13f341bb07ad5fc27e37306a916bdacc299486015f406e956ed087242c15f66261e007b65dc42a047803b594e01001ba306db01bfe7704272fc7713f156a7760a93218049d5db979dcc1cb42273070c01a6f1ee5b02202785a9001ba106e881b6a06ae01ba406ff01bfeedc93290491ec7340b87638047f44dfa5d8ca416f2f976329041aa15a4061c16bdc91c949cdcf6e9724ec15ac5ad0785bf6386a25e0fe94329076ba1da815e0777874e92b041d16b16b4006d841b7b06fcc4e4186e06cec1bfb33c3643ed57f06ea4b0094325045103a01b3e0af580294c8c106dc4ea2e8f24ac159fd000a50a62f114006cf01bee4c2d0bc9d92486c13f953a641a04bbc1b3806cd8006fad3b02a1086482c15a35eb06cd8f479139068f1298186c4aa136060a52a4006cdc1be965c943a041beb0dba30805fac029cc481241b3200a5302040294c481068d81b2e0bae96530907e594c241653920b04b904b594e50ac10760772e02bc14c8418622e25ab7ff4e100e9425051f95e04b91fc006cb01b657af07b53a762a041b7006cf4dd03edc9209042898f5ab8fa0006eecca4cbd4e98868131a420a04f94006c981b6006ee01b65321410b0596a50e8106ee4199cb81bb772706e001b3a06c8c1a7106f8c1b3c06cf41bb506cfc1cc19aa53d06098391e914f9194eb402a59141064f8fc4472719cb03b250e010658003b724c122a1e922806f941a241a3406d43bcc894f85ac5d85b461aa73516f2d69c006cd81aff06ce41bb1061c05d03845d46d4190c420153c3ee73a2f773c7281ea06f8dc841bb22fc1390764fc5bb3241f0001b3406bf41a6b06cdc1baf2ad1b77224fb7275be22772006989bed5e5b8932ff068e14ec1827007653505aac5c82e438f650c86411211690e85b8976321904394029909815ff00a6322044a43c41bab6eeb190e8115b987fc1bbc067ec5e858870e616472c1681a1)) (cond (Nat.blt j 10) 0x55240078849170280075e81e23075f41df5075fcf068d01a2100ec9450458d552dd710ec146e0da53280790c84241336badd681201da614ec76e43b041dfb077ebb27d0ec11680dc932804096321090480dc9638041df7001d6e077dc1de9075cc1d7bb76e43b045180075b01df5075b81d6f0779c1d71660182e7d0c84241975f43b041a67075ec1d77068e0c85902c10876328040074c01d6a0778818e443d074aee9710ec1068cc1aba00c432507fb10c641062e040ab060cc5068d46001d2c075941d66381a6206ee018310a712d0aa48626b068942c018e00749c1a3006adf25d8ca41da9ec4b0418300eda6580419faa6db43a041a30001d601fa568066a9907495de819c19f875b942a0696e50a81072f0369486014f7dae965a07a5bf12c1001d39074841d3a076cc1d3e064ff2ea1ca41fc97549041a3506eac18240fd07ac97210907b71086410fe07b0087212041f65d7b12c100fc74506ea3a5ec1447b14ea14e50ac11418e706fed8fc7b041e45a86203aa14e0185d942a041e9f0019a50db85380450754ea2e5968185b942a042a1486010103b4b96fc4b06e5bb12c14419be067d7b7ee5e8175db42a043b5d4e01001d220748c8a019e206d3f607392a16d0ec13c61fb0feba58042075a0182421ce802b6a3a5ec12c36a0860106c0028cbdb7ec4b076e7b12c1074a6a36e5e81b76ec4b041d600fda858076bae5e81dafeb7a07ae7f12c10018a93e2441ea96e50e8100db9430418fb67f12c1701a803fae901068eb7fc4b041981cfe001ceb073b01cb406d941c22073b41cee075981cf1074f03b725e010edc988043b725a010759403b7250100c97630419bb6bb0679725d90a41c9743290726195241c98754904ecc1d700edb978042981aa106bf018e60ea7658041b35cba874905eb42a548601975c42b04026149c1c9821090587fa072e7f1084241dc42109043b710e01975dc4b06e5b712c1a7edc4a0710c84241a8ed97a0550ea8218072ea18e41a8b942a06a2dd0a81070b6e7b71281db9fc4b06dfb71281060803ae58e010eb9658041cbc3e2c963109072594c641b76dc4b054bbabf6de81073c83faa1601001ca60729c1cff2370874218057fc1ca0c974209072ea19241071d9459082810ea8658043ea196014a8087510806a3ae5e81a8edc7a04dc71d7486c1fdc76490696dd0e81fed210907aff72681b74ed2b06a3fade81001c73071d01c3c06ea81c76073bb725d92417f806d067977250ca41141cee060c81cff06ca018787fa061d8197343c0659018210a6532805ec8c85502c17fa7e37e606d8b724842417e77ea7e9001c6d071b81c3606e901cf6071bc1c70073a01cecedc9649041b2eedc942907727b12c1edc432905d92502c1301aa306bd1d9650ac1201afe0dba62805ffc1afe0dba61804029d8881060062e0029d8481009762504b7b6769421a04930b38d4900b211473259cbc1ae406efdcb9cfc1b677f4064dc1868001cbb0ba21a650a05cc02c2eb254a81001c3d070981ce6070fc1c60072e01c62064c021d94601067f018613fe06ac41863060bdca81bff176072fee9b10ec10097525056721940b07727f92c143b1084241fe4210906e9f10ac100e43250772790ac100a721206169c8681dc9e43b0428436e14601bac932a06eb258a81321940b05886502c17a87b65bc77f3e585b763a051fdca0398187606fbc1bf1001c2b07291d6508681659421a04406fb18dc00709c1bef06cf41caf070a41ca1070ac1abc531479068ec1b1ed5fc81af37bf06af9fe4ef5f9c1bed63600fdcb40418791b23f267007288187100a751204187506a841aa23ef064d54a940e862b06a95fc9e841be8665539008543405b981c2132a060a8187d063e575352c032e48c1066257a5976e92817968c606e66947a3fd43a721a0763b2da81cb7210904fdd1d418fb63d64db72a040072941c77070815e16a21b6e928162752356a522573062995e8006ff41c7542b10006f881bfb0b913a751920b058f03 (cond (Nat.blt j 11) 0x5b001e7c0799418e07418b60a3576001e7b079f01e64076c81e7e07bd83bd0b819f8064068f01a3356c0edba18041f28074c403fb70c1bac421a0419fc00c942707fb710a416c19fc069f43aa1da01061d81a7a061f99801b68061f019a0065e55add93abf2628156e0fea658041ea1d7712c10722c18b3a5b874a0402a1d10106bfc3b6e12012f2e10ca41cb86429042a10c601063c250f086c1a6ed74a04e743dc2b040075fc19f2242a19460106a062d945d0c28107a0edb8680650f082c106bcffb708241a5b873a061cf70ac1001e29062901e4032484c1874dc2b07b7084241001e3c078941d73078f81e3f07adc1b311781790699c1c2a22106985ee01e3917e1bc078c46e86f99986eea3b6de815311bc1e41bfb74dc2b04afdc2109040078e01e21075bc1e3a078ec1eb3545cc1b2dec97549044885cc5d01a62070947f01a3c06bdc1af25f97b3062ec1e340b0078b19841af952d077ec7bc6843061cfb6bf26c11600f707a81f0a60a307406ea80078dc9204fcea86dc4b046c86dc6cea3fb5e81a8fdb7a046ccd1b63a5d7086c163f66e064df5d3b0ac1a5d743a04007adc1e3107aa4406ba06b81df107ac41e7a07e06906ba81b06b0506e88907b580078c01ea800db9760440da8658041ae51ab077b81eae079dc606b9ffb10ca4102a1f712c11a6edb7429046c01838323dbfec9a04192cfec7649058cc0078901e25077b41d3b07ab41e27079fc1e29066a81ea53819a8068ac1824068a57bc1af7060ae5d94c641064b81c0f0649819274f91bb07ac019be065a10066de1d6e52c10a875180470649c1965a5db73a041928a65dc4b041921066a4196e60299442010053102051cb731090419620659c0077ec1de4074c9ba93d41837243b61da01261f6e5281060e09062f0183d0ba060ca9b6e5281060d8187c001df7077801d2e07a801dfa079c81dfc06880ee01aed076e81e7a06ed94071d81aea7feca943290418c03250cc1063e018f9076e48a46b57a9d97712c1079a0192115b8d3b8183000ed76405bed976e5281060c43b594601060060d5db4182a060bc0079e41e6b06aa81a770da75180444fb657321a0545cc82811f8001db5079d41def0799c1df165da73a061769ce81069d578f63adda815e576a060b595d08681cba9219072e9d0a415e076f772063a35badd281001de4079b41e3f077a419ef1a906e901aa4069fd6981e68066dd4cba942904193a3c1da70065321042067cc1dbf1c5077cc18bd079bc0077841e6a0778c1e3c0779be5d4ca41101a7a0699c1936062ec193a064b599c31d3e1987b1d8ca41077c01e66001e67078e41de353a0c1e65077bc0076f41e66078e01de206ae81deecb76429058f41db94f4663006431204c5908281c943109072e508241fc942090436e50e017f2001db8078c01b295a1cb943290418b7062e32e990a413f3068e9cbdaec1a6d86db94a05fb80075e81db30096423046a41dad0a75108041da4516320a0418ac064881d72069ec0076b41d76078d81daf076c01e28076c8010c85c1063af2d084241235743942b0402d0c941069f01b69066b909c1a690ea069915ac036a5d01065ec1c4da41d6b078d81e2b066078a41e2c2099018a60748c1d2906a981bfd061d84069881a2f405172181d284eb078bf25bf92c1c75e42b045c40078b81e20076a99e7fb259241078c41d24068b75c42b07fb6e524116c0e907d001d6a078a81da4077f0aa4800ba757042063f41d64069b41af4063d0186f166705a839c1801841a3a062069c40075fc1e28076841da2077e81da40ec295975e43b041aaf084078ac1daf076ac1a6c597001d7d077c83fadd6013c1dad301e23 0x1063a41a7a2af0874318048eb2ea15241401f77a5b764a0418e106adc643190590f086c1a5b964a040371d94100db963076e7f1ac166b14bb2dfb71a812e10eb743807abf71e812be12b12a001f640ed1262ac2b02362be00ea854054e1c86812bb0ea531804498ba0007c9c1f61076b81ba827a2bb0e4001f3d07c981db707f981f3f07ee01f62071f403fb6d4100fedb3040372e84100dcba304cd41fb600fedc7041ec1d26073e01d7306cf5d273063b018ed7b8181da8070901c37009864704700a9763041e01dab1c36ea5a010688c18fd075cb9752904007ccc1efc079a81fbc07cd41f3607eb9c087640804187807cf0ac1e8c18a7785b47c41801ba53002a5d8410730dca9680436a59201063dc31fac97542904a065a83e418a823807c9c1f78001e6407cbc1f30063a01d647af736778c95432905cd818f6060b01b3d065a03dd6e836e55201063dc8d72e58c241267343b6a12016727697b27b37b5b9fc65a05ed4899fe4007c9c1e3e07ec01f2907ca81fa259edd7062e1ec018b9081d3e21cc0192f063996a41c37001f2807ca41ce36631f1070865d6d92c1262061fc1961fec640907f190ca41062b08b578debc1f6d00eda8406176d928107db4cf40078dc1fa907c881f2307dec1f25062ec1d377b27a272976b7b4062fc18ea060801da4064f00369d8c1063ac8f25d318ac17a87aaed7fc6b05ea9fb8007bf01efd078cc1fa507bfc1f7707c801f21072981d2c00cb97105da2a6325ec106c841cfe07af5da402a6108164021d9101060f81f2227676913300a974605dd02a508601775066832d90ca4100b654504b009654504400ba76305e881e2ffedb7690418a2071b83061e4007bc01e2707de41ef307dac1ef5481ee9061a9dc85061e11c81e6b0699c19eb07df41f217717a106ef430749de89e901b210818a17a306281e95e98007de01ef207da81ef406284187a06181ddddd0007bb81f7707bc01ef107da41ef37a662b21ec018a0079b8187f061fbfadd8a4177325dd01a3a0649819272c007ad41eef07d9c1c69fedc929051890cdad1eb418b26766b36fd001eb307dcc1eed07d941eefcba964905ea0183e060f19813bc1e264607ab2e70618c1be600db654041cff7ad07ab32dd50a4107be1eac1920eb7f96b0403add4810c18ff67f7ab3a400cba55041eab01ec818ff00ed75605eb5eb8007aa81df807da81ee307b901f3c074c418e406eb51ac1b2b009654104029d950177726d4c2a01d75001ebe07afc1ea7077d41f6707b841f3907b881ee307382e5d9524106ec81d3b06c901d3c073801b254e86a80638c1c68765964b041b61069841ce000ca97404032e5d01069801a6206edc1cbf06c9001508401060cc1a7972d0db761804036dd88106eb899419a5069ac19222770f5301abe06eb4bac50c742180418e9637421a041b7d075adb2ec100150c4811c1a2d0fc0fd0fe0ff063c0007acc1e7c07cf01eb607cb81eb80ee1cbacba4ba802194d0100d876407b63e5ec12ec85db74a0419b17fa068a0218c4201068a818e777b001d90bc007ab01de307cd41eaf07c9c1eb1062ac18ac068c3b6be62c1cb87529041a3d141a34065b419ac069f45ac02e5d041064ce9b6dd2810ae2f0064b3f2590a41760721063bc0b87c74b06e1f2d2c1067cc192c067c8a067941d2700753210419e9067b819ed0ec0ed0a9001ea2079ac1db907bf41a63068e95cc907cc01d392c1a2606aa41a32066f419e42fc30d0628c1a2b23c063bc18f1781b314870a500541000440a857b0ebfc941090419f9763941b0419fa001ea0341a312b7067b0032480c1060)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x10028390a0881f700a388283b0a0f028b40a0f4283e374067b41d2e068b80329d9c1062e01c6307898ff41e73070f41cf80e876580581660639c1d23dcba7690419e7061a44fc2860062fc19e83b40edb628049c0036dd8413050c19ef079ac18b6060f4187f060f819f306181cac1eb80a38bfb69da410c3842d018766f7067d800a2ec28340a0d428ad125074b419ac0780e6ba7dc6b0428bf0028310a0c828330a0d802a1d5c100a9853042dc5077ac1d2936b974c42b044aca1b8131ea7fc6b04dd818fd3a837a74d962a05cc0007d84282c0a0b41f81e616ec0b2060cc1875067ec2d0192a721061b42dc1af872472572d72772972a00282a07d80282b0a0b0282f0edcb98044078fc18311ee63196c1602e610e010028270a0a01de207480d881ac3a9d0e01a7edc6a04007ce428ab0a09028250a1f4182b57c061b419e1067b0182e07cd95f41ce100ba9760428af0af5c49018640a1d4c3419e438eb0b3d00028200a0841fe907cdc28a90a08828230a1ec28260f00eb361072ec58a629d968100ca962041e2200ea974049d819e50a30653f29884241060b80190848100a642504182d007642505e90029d91810a10a0881a2b201ff1065c83ac1e2f060855c8186306788182407cb15cc298e0fb0eba43804286b0a97438043ae5d201743c62b04dfeeb71d281dc7f65b04007fcc1ff4081daf073b075c1fa30aa6c007c9c1ff207fcc1901e276b27f956a067855ac1f0007fbc1fb807fc41ff20a1a819a0cb9762907725d8a4100dca9506ebb726810edca8804614193007fd0183b2a90c1f7c50e0a33d036607394dbc19a507884dd4186c0feba4805fcdfe81bfa7ff001eff07fa81feb0a18c1fe1072d4196207eb02edfc81dff06fe5fc418287f4060843aea1201001faf07bf41fe807fa419e95704f73233650b92018a7001fae07f9c1fe80a18001d90841362769642a041fe032587edc4a041fb707dd028367ec072908c81fa6fdc4329047fc1d3536c22e87eb94a04007efc1fa80a1a01fe20a0e87eb2a1d0a41141f7023f71d8a41076eafdc9a077190ca4133707f94d80bdcd98ce0af8007e8c1fbc07ecc28262f607df81fb77e407ebc007e88286207eec1fbcfedc76906ea371ec1073fca075d0a882a8bd068801508481064c01aa47f92fa161071ecc8019e96bf3350087432041cf1142a588601081fad0a080bc01f7807ec5ef81fa9001fb307df0283c07ed81f6507ff428261a0fed962904192e07bd8bb8192707ef0007de8283a7e3216420a041962060e9ce40259094107ea01f6107fe4282207bcdad0007ddc1ee50a0dc1fb007ec4021d5081008754404029d5081065981de20ba854804ca0182c7b37f57b4062a9a841bbb1750def0193c19cd42b59b9aa018341dab03ae952011c1ffc35ab88001fa8064e5fa0031d88c17e06a507fa8dc65a04007db81fa707ea1edc19377306691aeb7196816a600ba54405a9c7a4d962a0693718a816a6060ac007e881fa3399fdf8d50f18ac1069b6eb71528167e0ba42180693714a81001f7b07d901eb207df41f7e07fd99b04899b4282912400cba4505eac990af0be0977d064d41db17fc7a34f47e57a47a64f5061e81bab63c0ea854805ebc196a7ab064adeb02a610e01119bc27bb141a6667267367567b678677001f790608598403f1d9416782692e467167b67200ab41ea9984c62b0771884241001f7207dd01f7507fb41d2f074c01968975c74b041901c6ccb9754904ab4025d0941 (cond (Nat.blt j 14) 0x4706d99dd400a18029b20a4ac292c0a690292e064c819e17f606ba019bb84a752a05eb400a4a821d0c2010a94308041ab0070a72e58824106d81dbc00a0e829ac0a5f829280a3f0372152010829ae6a40a6c0197106ff5f8429af0a4cc19a376c066cddac19b7763066d400a0e029aa0a490297c079f88dffb724641564853c92b0420bc078ec28f7079e419bd0028350a4842f1ef419b36f1767066c5cfc00a39829a60a5e0292143800ca763042aa9f1d96810a5fc1d22075a41d680a1a828f15fda8c765a05c8c28f473e0028fa0a68828fb0a3f029740a3f428fe0a3fc6f43842fc1c7f07a8c1f291ff065981c01efd0a4dc180032dd8c10edb76804036e9c4161ff81cfd00a8755041b9fa429a316c0a3ac1e320a6845a41d63078cc1d3307ebc1e7322b0a4c81eb2fed9329041faa075daa1f24ec17c1b2612a31d9281065c01e2e0a184021d0c01061d800a2e428270a3cc1d3a18283f2611c1f735260085323041a2f86dc75a041888078f55ad9772128120c06e07e078a42901806b8c6108281070b400a3ac28b40a0881f69064f41cf60699c1e33075b000a08428ed0a0e4293123b0a4d2a371da81078c619764ec1078bc03b6190106da01b2665dc74a06a371d2812f50788596ea1281658721a0610f24ac1072f01e6db72128106e0b642180400a2fc28e00a2a01ff60a5a028e20a4e81ae1073901f2f06b899a41d2907cf41de16ea062a81ae5079a81c6407b901c670a0b8292622706fa81ca5071e430a5adf07de47d42e990e0107dd01af106cd81c6806e841b3f37f06d8400a4e1eb91ac1faaba5cb4b06e971d2c126123a0028ba0a28c1ff10a58c28bd0a4d428bf06a064e8407ca81abd664074917ad7a81ebf00cb647042073801cbe076edb9018a407ef48841be407dcc296523f238001fef0a58429660a5901f721ee06ca01835078801a34074e400a2dc28b807fb829600a2e428ba0a4c828bd0a3841ab9658764a041a65072f41dfe0a5904b428210a589cc41df8078cc7b028f3a87c92b057dea1b24ac10c1a650639c1d41df013807feeeb719281065c81e000a2d41c41a04b01a5ec2e37192810b84218040210c841a84c92b06a0f24ac1077a41dfc438721a04c61882816370028730a4cc28ac0a2b429250620799c1eaf0658802a1d581072c02937077a0293500da871041f62078986f828e507cf8032a4cc100ca923053a81ab9101cf00a1fc1a2068182707fd6eb71d6810648c1ffc54a762a0570fe7a20028a30a1b01fba0a29828ad48807af81f2607c84186e853a92b041ff11f3067f2eb71da814bd07ea81b65281fa9061b8031d094106c851865a74b0437298e01541cab4b563a721a041bf61f000287f0c18fe0a18019f6a85c93b04307e8c19ab00286306a8480a3f81cab07fa42877063b000a1f028e5061941afa7fe07fa07a828e085dc74a041afb066803b61460100eda64061b71d28146506ad019f1319371ca8100283c0a1d41a7a2b40a3dc1fe200287207ea4287500c8760041f757ee5a106b841eac0a1b81af2742c90b0402a19501071f028bb07fb418f6060b8ad9e9c00a0dc1fa50a1c02871072e16c02867068a819e8064c11b03afe5d50a4107f901fbca54c92b0418ea07f84b00c76250418f1721c90b0418f14af0028690a0c81fa00a3c8286c0a3917cc1e6c0754218041a6a067dc029d9101078d41ea2063a41c6e061ac1e7e0a3d4186f0649428f3077905f428a40a0b0283f4aba53c92b042e94c6010e30dca848043a210e9cac11019f4063d818f8063e5d8b242c1f9762090428e507ec000a0a42863061c9887242c17ea0dca4380693258a817e57b4edcf96b0428a30bc72000283b0a39028b600a8762041f77071841db70a3a028e6 0x15b50618840739c90029ec0a8981ef6070a930618800a88829eb0aaac2a250a9f42a2706881c72a0618418606f2076b01ee907bab2d0c8641181ef442c4418380a2dc1ca96f6077bc1db54e200db9860426e77a2002aa80a8882aab17f1200ba632804182ca6dc43a0400a4cc2aa50a7fc2a7762d5ad07e0a2cc029950c107e201dbc0aa9c28b50fc0a2c428e8874c91b0418287230ba53280437294a010eda5280697250e81a5dc43a04182c6ea0029f40a7d829f7076d01da8cb87539072e1d0641060f81c66c94321905d4a506c11418ea070b0fdd0ef2e50424100b9413045fedb41904507af400a7bcdb403f25141327410a041eb90a8732806e1f10ec10029e70a6c028fe0a9881bee070d01c36706075e81f73076b81d7b0769c1da80a1f81d77141d3b072d9b9cc95042817e0762941b04032504c136506b062f8dccfac00a78c1ce358db818bd3723ea0028f90a9ac29e40a7942a3d0a79c1833073801cf3cb9421904b075ac1ca40a87418041ce20dca658041c38073e801d0844100cba67043b694e01070c42075f01eb9071941ce1073901c69639070cc28ea068dd09800a3c82a363770628999c1c732f100c9215041e6900c9103041c67149076ccab6d874a0400a6dc29b80a3b829ba0a8c81bf8071e4b2ed24384dcc1d78061f81e660a1ba8edd0a81a3b872a041cf0b7dc94a054dd08281073c06942c10b0418acfedc10904ee21cb706c10029af0a3981d6f0758dfeff2508641068a41bea62b3bd0029ad0a8a01d24639070d41874075841d6d0028e30a8d429ae0a89c2a3812c0a198b881c700a1881d73071bc1979074fc1c2412f7fd63a742a041c730029aa0a6ac28e10a8cc29ac0a89429ae0a6c01db3076d21eea16812200a5fc2ea14a010a4e828f30630a5ac18b01fc0098545041df5065f018c1ee60a8cc1ee707d91e80480286107c902a029e407ba41e295853e81350a9538742a0428f5070fcbdd6f21bb216817a600ed866042fd88400a5b028ba0a699f89f86610c86417b007af828e9a84c91b042c1e80a078881ee90087650041ee707ff96c40194c9010a3b829e60652108041e650a7a14a1d068100c741305d07242c1fedc41904ca1042812829af0029610b8643806e371da81fedc7490428e4a8c743a07e5d906410a6a430029720a2a4297512206f881eba0bf077ccf76506695207ab9ec428b97717a00a5f1cd4ca1906810a69c29aa7a8069ed99829b8a8dc43a0429ba00296f0a5c0293807fa428a60a7e029710a5c829ea0a5d5c881cec0776727ae070ddfb81ce7060a4182a064210804250842010742108041937986542904e981f3907e981d700c87658041e2a061cc183e06e1b34402a614410a69c02a1d4010dca958041b2f185075b81eaf0a3e42ea142010a4a4193b859210a0429f173e0660b273808621080400a4b0287a0a5948d9fd01afd7e40029620a1e429640a59429bd065d54e1d8a81548762a04293600a8534050cc36a14e01060802a150e010759069c02a10c010609c19650669c197e06c8c182906c981a3c060e8182b466a4b752a041b770609cc8400a1c4293c0a4f429b5081d61065988b4196307dc400a4e429220a1c029e20a4ec293c0a6d0706bb8196322c63d07dc18ec196206691fa81af8068e4e065b01e69077e19dc1e7500ca95205fde12a5ca81401aff972c61b072e5c864106093fb71864106084490f0a7891c41b7006c8000a6f029ae0a4dc293807af419a023d144378062c3f1d90a410a58c9a3b6ff1ec10a6f429bf0029300a4e8e00292f0a6e029310a4c829aa23e00ba7650419be0a1ac3d08fbfb6e9a410087624041877064fc1ea9065ed9a81ab46ae76f0709ddb0182784da72a0450c1f62061a3f2588241)) (cond (Nat.blt j 16) 0x7fb7192411a13780609048c49697718e81002afc0a8a1d8f246c100c763504031d8cc1064b51a7fb718e417ea731c90b04dc54a9cc6810fb0fd0ff002abb0a8a429700a7d819650a9842e994a01271002a27008654305c8c29f80a7dc00abb82ab70a8942b770abc02b690abcc282e3b30c29290a5b01f350a5b428f10a1e41feb141c2406f942a6eba8c95b04193e07f8c2cc9bc0061b80372e5817b2002ab30a8842b730abb02b650abbc19290732108041968067d4307e9d4a89841bef07f9baebe5ec107bbc2af906cf029e9073bc2ae4075d419300a7d81ded06cfdd9400ab9c29fe0aba42b620aab42aae0a6d01e760ed0dca6480402a1958100a7656044a01ce50a7c81eeb00b76560419780a98e0e950a810a7841fbf005421307e5d48641002abf0ada02b3a0ab8c2ae40a5e4032e51c100c9744042b3e0ada41f6d0a10bb07ba028ab0a1f41ee20ad849bc1ee42a606cf42b6b065c82b603a2680194c8c1ca65329041eaecba63290402a18cc107ef92064e030aba81fb607e93e5d0864107e842ab4002ab70ad802ab90acc82abc101db506fd83dc4a81ba6073cc199db6e52810a29c1bb0064801962063e819640a7cf2594ca41002ab40acf42b2f0aae5ee1ed818fe063e32e9d864107dfc29f0087610804eec1bf8066c96421904412406cf029a6fc6421906ea7192c10029e50acdc2ab10aca41b7d073a96b836e592010649018a90874208042aa80a48ff190824106cddd76d928100a75440428e0071a01ab2002aa80a6fc2b310aaa82aab0ac8c2aad0649418f9532641b0428be07dfd8f973219041fa30aadc2a2678287b0aac3190c8641002b2d0aa9c2aff06c9818e30aabc1c3f0b40a407d881831079dc20e40f74ef0738000acb02aa60abf82aa800974230500b80650a0f14ac02a1ccc13840aac850acb801d94981fec941904a002a7e0ac9c2af90aa8c1f6c194dc00a9982a7f0aa8002e9d8410aab5507de42b29063ac19f307de3e594864107dd429f6759643a053dc00a9e42b220a9ec2a7c0abd02a7e3a9062d840603fa85a942a0530639d0063a01bbe0aa893a418ee00c96440418ef002a780a72018e585a732a0400abbc506ba4607fa1b002a730abb81b62072bc1da0066d83b5d96014bd0aa91140286152bcb632190440873208041ae5732941b041fe35800a9b82af70a9c02a710aba42a73101bb40a9e32d9086410a39418e300b96460428e30a18418e3062e818a9062ec18bc002af40a9b42ae60a9c01f3700b7643072dd9064185a762a07fb6d9241326410a0418b575db63a041dc3b5d4a01075002aec0a9982abe0a9a0407cc41f341800a9882aeb0a9942abd0a99eddb10ac1062acfb1d893e9db6d0e8176dc43a041f30fc432190400a8f42a260a5d02ae60a8fc2ab80a98828780a2ec28bc0a18018680a1886d41e6407ccc2aeb07ce836dd8a0107ccce989076c17d82fc50865328059bf2ea5064107606b0f786a752a0400a8842a3a074d8293e0863208040218c9010710f30723b7068071c836e50a0100296b0740a706c8c1c704624636b1002a330a8d029fc0a5a82abc0aab82a380a9c418e90aa078e81c33070d02a1d82010a87628041dba070cc1e36769210a041c337ba072d828ac0a2b828af060ec19fb0a0d403661d41076dc297e077d4e941de938293300c765505db084281765cb4b0428e6fedc219042ab7241c78071e88101cf3074f01d7f763dc2b041a81f41a01af9064901dbd4384316a743907198f981deb063c41eb90a3841d81d650759dd4f042c107a079002a280a7c4293f0a8a82aa3061e5be01dbb0065326041fb3076ec1de7077a028be076dc02994901073d41820061062762c41b04e982b018ff3b442c00293b0a89dcb01863 (cond (Nat.blt j 17) 0x41b428ec0afec5b400afc02c790afc82bf30b1ac1c72068bc2bfb0a85328041daa1ff1ef0aff65d6d0ec1c97531907fb1d4e410a2b91f028e707bb5500c432305e8c6b859ffb70ca417346ba0afd1af428b672b0a297b6bf1ec10b0cc28a26f30087322041e242eea3b1ec14316f700a8531040294c9010a53108043aa0ca01067e725cc4241730528731a05bd03b614a0185d943a0400b19c2b700afd02c310b099bc400aef42c660aefc2be00b0e0b07aac1a2c0fd4aa721759542a072ea14a41075d959829a20a2db25d08641068a0287f0b1a01df60db9738044067e02be41351b9c97321904287a0af885905ec28a40a2a42873a7db43a0400aee02c3106f804894d018ba0a8e81a64062e01a6285a962a053b41ae8169126a7db64a041c60002bb50aed82c2e06a8b2d948641c965219041d7308752080418f40da7528043a9d4a016275791b85c29770a2a65d7152c143efedc54904706ee2ea3716c16a36192326f517194c8641068a41ebb0aaa42b32a8db65a0429fb6b3070d41aae464069c1bdc1a770fea838047723002ba90aea819e60aec841231a70a1a44b8287639bc9b9c00ae982b6f0b0bc2ba80aea428e2481a251b61221a60aec029f6c976419043fc2bb0005320204286673c0a1cdbb8b0b0c8036e9d41b75dc4b043add4a0116eb659681d96fc4b0429f0ebfd97a042bf10afc800b0983ae94a011a40afbe97650e816ae001db60a1ac1a2875db43a059d44d99dc00aabc2b7b0afcc1ba1067d41ba4067dc28b41000aab82c200ade82bf20a5f01d360a6b81ba0002aad0ade02b79661071d829ad06f8400aff82b770afc04074c0297a0a1c02a7407b0a9d82afd3f00a79ff1948241652c41b041a781fa0af99af400aaa42bfb0add02bed065f65421907195086410a69c1a67074bc2a6f0ba8308042af7008430204fa6a3715281064ebf7184241543c61b0400ada82b330aa842bf30adb02b6d0af942a20075801d6e07c841dbb063b21f7252810a680ef41d60074901cafba7d65b0428a73b206ecc0150c8c10679150d8cac1654310904ef019f922c0a0916f81c65067901a340ba8428054bc2a63074d02aec002b630ad902b2c0a9e82bec0ad942b660aef82b670ada01ee90a3b4297306ec029671310a50a7e42978076329074071d0bd402a1d50107da42bf00a2842bee2bb060b028bf0a38428e04782630adfc29750a388af4032a44c1482b6c0ac9c2a6707eb82ab600cba570452892c19bf1fd066f429290a2d931029be065ac2a6406f0aabc1b2d0a09c2a650dca62804182f62a741a044a07905e400acf42b260ad802bb80a5e02dc18f20ac8818428be064f02b67064807ac2be10aab000acfc2d484201066a81ec02d50901066a019b6b5c974a04288193a0a2bc2aa80a08000ace02a6f0acee14aa46c10086526047cc40a3d82971063ec8e81929065e82b3000ba832042a3e0acb4d06fcdfbc2b2c2fab8dc65a0400abf02a6a0a6c42a37066982aa20ade89ac219482010aacc2aba752c90b042a30002af90a99c2b320acccb065bc19af571071c0abc2a7f0addd2841b35a8dc75a042ab7070dddac1be79754219050982b2a065ca10aa46c1064b8ae49a0ad8021909810ac8c021509011e8b8dc75a041979063f43b6e0e010aeb4adcaa60ee98a81065ede969b594a812b2002b260abbc2a3d0aca02b290ae8419a3065dc19340a0f01ba80ec0a38c1964066a42b7207ccc1ef40085324042a7106de819740aced40a39418ea081a7c070bc1982ac193c061a42aea12e12d130002b240ac9c2a730adac1feb0aea050acb835bd0a8d0c432940b040632c90b046002a370ac8c2b7b063f8197642e761c90b042ae452a761a042e950a011260a1f80062fc18ae0b7 0x10a8d5c90283b0a5e21b6dd6810a0b836dcca010d86218059f61a9cca810adfc296d06cb4287e2b007f8800b1d82cff0b1e02c790b3c42ab10a1ec2076ec1dc7f42aed0a5c42c7d0a1f42c3a0b0e42ce2002c750b3f82c770b1e02cf0077076edd6590a810a5817e800b1cc2c3c0aea82cfc0b1d42c760b3fc036ea4c10a59c3f4293463d0a1dc2a1cb9efc182a4bc0a97b907fbc2c367bc0a4deea770ec10a93208042cbc87a742a04025cc9c10b0802cb873a0b385cf1e842ea08601a8d942a0400b1ac2c340ae882cf40b1b42c6e0b39819c19857a6077fc29600700f6079853ec29660a4b01c754b40a8ac2aa607ea81b028b70abbc6dc1b41db16e40aaec29375f10a5a98d83a52d42ae02b007ce5ebd7d9ec9ed43a803f191410afc030eb0a8e81a5df697650a81002cf106db43a82cbb0eb0b2f000b19c2b7e0b3c02ce20b1b0286e502cf50a4f54b0c07cd4014c84c15e406dc8029d0c01428078b0b6bb202afb0a9e85d81d7d5c2c2c602b322a700a541404aa0029484010adc418b4062f01e77075b42960076d3adfe52c1102a7d0eb6538042ae000eb7640400b0fc2c280b3a02cba0b1901e66067842c700a6f01d6a0669c1da50769000b0f82c270add42ce70b1802cb90b18c2af807df428ee07cf02ae20ad902bbc07ec8029d8c010abd42af4062ddfdc2a78063e42bb86b906dc1e182a321c2bbd0b3a800b0f02c250adcc2ce50b0f82c3f0b2dc2c610ace019a0077fd606888ffc2b6200cba470460abd41f7a00c9741042701da00aaa829265e00a9d42ab80aae4293c0a4ddfb029310aee01fae002ce20b2d02c3e6bd90842410a8b7b27d92c1069d02ce4002cbf0b0e02cb10b0ec1d2d075b02b23069cc2933074b8293ff9521090418a57f80629800b0d02bfd0adac2cbd0b0d82caf0a5cc2ce00abb829b156a0b1c42aea0a9a459418af0b2801d6c0a4e02ba93450acc030a9bcc0a4d81c217e63b70aec98e9d4a81002c320afec2cad078e429e79652109042aa60afd84d429b2075d81d770a9e02b7f002bf90b2ac1efe086521805969d0a81181e350759430aebd1dcae8197fa5c742a04c002a6b75c942a041d70078fdd7190a81074d018ff1300b1c529c9bc92000b0a42bf20ad802a6407bb42aa70acb42b783a9002c2a0075325041f256680759c2b23078ec2b760b1b8e8c18fc26c185002caf0b2842c6418282d0afa42bfc0b2c8a842ae00a2a000b0942c260afb82b3c0b2b82c270b2801e253ec078987d41fae0789c282a07ee01e7907ebd18918c01d90c410aa881e2b07c882b2007eb02b73079c41e3807d8c1fea57a079d018f90aae81fbe074f01a3e269068fc18a107eed4e82c617b207590187f3a0a5dc42a042e948601002c210afa82b380b2a82c230b0902c7c73c0a3d86077dd2c428fc0a3881c2b46a0a8f02826c64210904286e0064325041d650afd42a6f0a3ad6951a400aff82be70acd42ca70b0802c790b08c2f25f21da81738076c428f2077cbb725d64106bc01c7c4650a7a829bc0a8dc28210a2f02cc29c298292c0a2ecad82a20077904fc180d07098286a0648028680afc8afdbc018fe466feda879041aac0af88980b07cb08725078dd7841ae20edba08048a3b762a048bac210a041ae75a31ee068b84e1dca5d770ac1068ac1d3d765ba5c64b0459859e9765928106be800acac2bf60afdd2941dbe0a8ac1bfd002b2a0afd82c6e5b906ae81ae1ba3c42b041abb57d06bc01c41abe0a8a41bfb002bf10aee82b280afcc2bf4069b85ac29ba))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x42afd0ade0296277c067e41c82afb0aac02dac0a59018a50a9e42d33064a594f10ac10b1c1e00dca750560a0a419227b90b384307a8418d9ca8d64b0400b4882d3b0b6d02ba9182cfe0ec9658046137ec9fd4b041ac19f29750ac1283b294e01002cfd0b6bc1d320b2f81802ba51400b6f02d350b6b82d2b0b3e140eba538046fed9759041872ebb66c1ed42109041e7eba7ed4b042d2206df04002db60b6a02d310aebcc0b5c82b7e0b5fc2d210adfc18f50096403042e1486010b3a54c5902c106de02e0c4201feda749060e9c86810b2bc00b4982cef0b6bc2da10b4ac2b7bd652109072a3596c1081e6a0a5a02b22062f42b7a0b4c42a350ae982d710b4d800b6b02d250b5f82d272c3b02af90abfcd0b2c72bb65e81ec7f64b043fb2a201002cff0b6a02d210b5e82d24536cbedcaa042cf64250b2a0507fb0019484410adc96ac29fb00c6325041e620b49803190d410c3902af00abc44142ca10b5b82bfc0b5bc60b5c42af7002cfa0b68c2cfc0b5d42cff7780b280607983590842410e20abbf727d92c1ed9f64b042d6a0afe02d6ba8c753a042d6c0abc800b2f82d7e0b3dc2b65fdc9649042b651428270b5a725bb52c10b59ffb5082410b5965d750ac1002d796ec76d0b1f81ce50b5902d6607ff71d750ac1c96fd4b07f5084241002cec0b2d42cee0608c18260a79c2abc0ed078c82b3c0a7ac2b6107ee81830060cc18340a3060d85aeea365ec10b1c429000b3a82cb30b5cc2cec0b5956c82d670b5e020a3bc28f10aaa029e50eb078c02b3a0a6d81820002cb20b0802d720b3b029be0a4c0293162e060802933061dc00b3a02ce90b2c42bff0b5c42cea0b3ac2d630b3b02cee0a4942a64076f0de81ea60042103041b632c28f30aa902aec0a7b42a200b39429f70a6981dfc3a10abac1eaf578202ba10a0981971181f661d4ca417b800a8751042aa406090e9875409042a710b2e8286d061d82868badc98a0428370a9f82a6f0a1b81fb90a1dc1fb30a28c28a4002ce30b39019ea0b3c01921d650ec1002ce00b3842d690b3882d3b0add81eb606bcc1e6914029d08810880a29828a50a1e400740b3a5c002cbd0afd02ae00abd02aab002cbc0b2f42d650b2f82cbf0b4dc2ce00b3842ce20a3a02a790ab8429e207aca5d69d2c10a7d02cb906bb429eb0abad7841d280b59c2abf07ce01df00a8e02cf8008432504032a40c1064d0306ff98754904287f0a1f82872002cb70b2e02ca00afb82cb90b2e82d320b2f419bf0b38c2ce50b39c80acd4283f0b098287d0a1c460aecc70a9064c47a028a50b3d42b3a0b2fddb42cea0b3acc86a42c10b4d21f250e810b3b8371cca010b3b8bb02ceaec7f43b043b400b2d41fa00649d50b3a82cba00290b002cb00b2cc2d2b0a2ec28b5068f428b72f20a7b029f8081df60b2e81df50b2dc2bf70b1d02cee0b3f000b2bc2cb10b2c850c2cfb0b1cc2cb7765767a6c943a05d95d9cac42bfd0aef90b800b3ac292e10507b84186a3250a81002c740abc82bf9001db4065fc2cf10afe02cf4218640a06a3710a817000b1c02bbe0ac9418610076527042baa0afd42ced07ae81cb8426767065ec2e988601a6dc42a0400b28c2d2c0b2982cfe0dba4280420689029ff0aefc19ea0779c2901de8061f400b2842bb80b4a82ca30a8902abc0d65328042caa2270a39c2837061ec00b4a02ca10b2882cfa0b2902b3907ef8198788192932b3430adec014c848107bc9fadcd029607277240a2941abb0b4b02d2b002c7d0b1f82c660aed02d260b2802cf80b2881f6b00532160470a5c42afa060d8296f0a09018f606e0065212042afe07ef02b327e80b2b8283c (cond (Nat.blt j 20) 0x10780a8b42a2e0760af882b770a20b9cc196c0638019f00aefaea710ec1062b080a3c401d4c8012a21a507a062b418b80b8a4c0629418b90b8b02ca40accc2e690b99c41ac082af50af882c77066ec2c780b9bc00b4e02e230b9f0f9c2870068d42d42ceb216530a0428f8002c790baa060b3cc2ea18a010b9c4026189410b2d82e6f0a3b81b02886c400b7f42de50b4cc2ea50b7f82dff0b9dc2e2200975230419e20b3dc19600c2c770b1e419b50abb82c7d0b9887b46842c7e0b980286a062c42e2e0af1a50eda868042cee0b9b42e6c3019ef069386b800b7e42ea20b7ec2dfc0b9d02dfe0a89019be0ad84a0e90afbc4a765c84241975d43b043a03fc3a44ac3e9c860106e07cf29dbf52c10b6e42de50c2ae20b9842ae30aaf83a02e27eb7fd4b042e68002dbc0b9f02da50b6b41de80e60bd0a882ebfb1e81076842d70c76ed4b042da20a59400b7c02e790b7c82df30b9ac2c720b5d42e35341a018a60b88c2df70629c2dfa3770b8dc50b68c2e632c2e62ed9f43b042e3806791e0e51a385a932a06a364ca810b8dc00b7b02d7e0b980de03882e351c2e321018a5b76d43b042dfd0b9842e3b06606781d724ca81018ca506c106281d7258e810b9c400b79b1db50ec10b8f4187e061f400b9b42e3f0b7a029610b6a01cba0b6d01a63b85c43b04c5fa0a9103882be20eca858043ae146010acd419b10b2ac19a9002de00b6a42de24ed0ea0b8c81ec03650c01c75d93b0469c19a60ed00c7650045a82cf10b0b82cf2b5c963a040258c9c1066c41f6c2c2d6c0a4bc2d39060baa1b50ec10a79c2e1442010b2066a42e23002db80b6842e610b6eaa1b10ec1a85c43b041c02d340b5a03b72960100edca40429280b59c2e270b7fa971d8e810bd0b8941b85f2086502c10e113f166c76d42b042c2207d8aa3658a810669800b5e02ce60b6c42db2063997942aa40aaa82a710b5841b3c1b0061ac18fc0a5fc6c418f70b5cc1d7bba6dc4b0400b6b42d760b3902daf0b6c02e280a4c42063902aa20a9bc29b2061a438c18f5063dc00b6b02d750b38c2e350b6b82daf0b89c2b6a0abfc29b3063d029b15240a08018680b0a02a7f0b2a02c2e064f42d94ca010b0b818a50b1f02c62b6c875a0750c84241060fc2dbc3e13e2c87d43b04293d0edc8580429a80a5ac296a0b7df727d0ec1065ee1724ca81002da40b6942d6d0b2ec2e2d0b6982dff0b6a42daa0a28818760acc429f00a6d41a029ea0a9e42c200b0842c220a7ac2c230aa98193e0a9dc2e300b0982ab50a4b02deb064d82af7dc94109042df2dc96549042c730b79c2b3d063a82878065b8500dba85042dc1b383710a4a82934076cc28f50a1b82b2d0a8621804292b0b1f4286e0a4d428700a5ec2c7b0a4fc29620a1c41a740a6861b254a810a58cc0a58800b5f82d670afe02cb50b89c2df90b68829a744286c1819180b1d8507d0b0dc2df00b0e82c2a0a1bce0acb42c3c0b1ec2d6d6e0ea54a816c2d250b0f6a3654a81218650a044bc00b58c2c61702c790b2802d690b3e02c780a3b800b5882cb00b8896c03b728e011c2deb0b1b02c790eba828042deb0b1f42882dec0b3d7fb1d52410a3a82c6d0ec7638042c6d0b7ac2de5fdc9549042865a8c952a0400b0ac2de40b0b828630095325068f254a81bad953a042c22002be80b2942df70b5c019350b1a858019e80f407ef42e188601143b729a015a3a86c42b0490b0fc80b3f82dbe0a3d86a6c753a041e41f000af8c2ca00b7c82d6b0b7902d6d3f72995241ca8d97b0470660b6e403b65141064b82bf0075078b6c753a042ca40b18a18e50ac11c2ea18e01316520a042c22682cea7000b4a83b298e010eca8680429b30b195b842e18c601002d3d0b7982d3f0b6e02d610b5881922 0x42ef40baf42e2b0bbdc28a507e9c1c7345e9c1faadc743290429ba07ea02d0c420107cac80fec748043fb2d201b4c763a06d325ce81c76ed2b065cf486c1069d80641e330eca848042ee2002ee90bac82e200bdc82f640bcb83b2e12010a0ddacc2b2084ba53a0402ea108100fec930430a1d81f78d976209041f7907de800bab02ee607bd4b079b92003f250e010c943180402a50c811000bb802cb47ffb590a410a0dcf0a0c400baf02ea50b7cc2ebe0bafc2f37070d81f2707dbc02550cc1d97f65b041eecd962109041eec0afd48974d62b065d758ac1a8c974a041c345af6ed73a627ca4d62b06e325d2812c2823ecafd9b0400bcec2eb40bcb42eb677fb58864197fd65a053ba9ed6b06eb25528184a962a05cc57fae325528107fec2824ec9fd6b043b290e0166e002ea90b9c82de00bcc82eab0bab02f240bab42941c3c0a899db59c42c333ed067802cad068e42ef80097433041941882ab20bcd82be73003725c0100d9763042d2200dc767042c730b380cbc2e7a0ba882af1d9764290537ad0bab829fb281a227376ea068dc4079e41b41a2e00d62130590f486c107cd42c781e6002db80bca82ea30ba902efc0ba982ef51702ac0a6b365d50a410b2dc1bfa07ccc1de02dcb80325510107c9327f5968173b0a6ac00b9f42db40bc982ea00bbe02ea20b3fc2ee20b2b0e0b1ac2cb83270abac2e720086531042e790aba0b073062e829f3068c94d62b042eee0b1e81a01a2e0bbbc5a82c7b0eb8638041df80bbbc2e3f2fb060b8297506fdb72590a41008764605100976410419f50b8942ea16bd0b1c01ff1102cae07cabf588424172400fd965041efa2f8732002efd0bbbc2e790b1a771d50a410b7e42ee9002e720b8ecfc5d9250ac1067bdde800b8e42cea0b69c2ef90b9c82eeb0b9d42cee0aadc2cef0b1cc1c7b078ec2bfb0badc2c7506a7b8cba9549042aa01c1a2f77a869421a054e5086810689c2d370b3ee1aa54e8123e0b3d828bb0b4b04bc02e18d010b7cc4a858e0e9d8681002e320b6802ef20bb9018018a70a7802d3c542ebc067f029e20b4f42ebd0b4fc2ebe7bc0a59029e500ec974043d02d3f0b5802ebe002e670b9a02e300b5f82ef00bb8829eb0a9b850a7c028690a9b029fa0689c1bf10b38c1e32d987549042bf27429bd0b4e520b1ac2ce80a7ec5067e42bf30a9dc2d370a78829bf0a4b429e10b631080429300a98029350a89c2a290a8a000b9902e650b8b42d7b0bbb42e660bafc2b221a42429e80a9ac2a1d86010a9a029ed0688c2cbf0acd9a0a6e82d363d0d42ce5069d2ebb66281067d42d330a58429af0a6902d94c6010a6882cf80b80a89450a7d82a24dc8732907721d0a410b873180429a80029ac0a68c29a70a6a000b8942d730bb942e3e0badc2a66082cb80acbc1a6d0a4e93061e829b30babc19ef0b4c029a9069c01a73002e3b0b8f02ee40b8f42e61068802bfb0b1d86d975329042dfe482dec0addc1e2f008751204fc94ed2b065d7486c10678400b8d82ebf0b8e02eb10b2e02e7b2ce0b7e8293407dd418753418740a6b42d29fdc9429042ea80b0d02a50c6010679c2ea80b0d029a10b9f41ebb0043103042c440b0902e3d0096413041eb83bcdc962090400b8c02eb90baac2e35082ea60b9881eb1061d41d68061dc00b8bf71d8ca41dc76429041d65061d000b8b42eb50b8b82e320b6f82b690b9fe16508681fed94290400b8a42df20bac82ea40b9d42b7d0619018670669dcc82c790abd41879002eb10ba8c2e7a0b3c82e7b0adf02dba0028f50075425059c400b8942e260b7b82d3c0bab82e270b8a02ea00b8a42e2a0b8ac1fe3074bc4fc2964072841aaf1690a8c42be20b0a82b3e0b88c7b0187c0acd42ae4843942b042c2876a0a0b1ad44ec2b632a20a106cb02e32164)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x42fe50a88c2a600bfb02dc2fac0e9002ffd0e1d838670befc60ada0382a068d42d83a1d9364ac10e90eb2f20c8842fa207fd01cda92e9b64ac11dcf01bc00bf842f2f0bbeaa35d96810a5c41fe2002fbf1b60e0e029fd0e0fc00bef82f2c0e1f82ff812307de8383c52e0afb9a0b0f41fe00b0fc296f0b70b62840bbdc7f02f7d08286e21b2d500386f0a2b41a2e07fb99fae3b69a81101a000bfd4383c0bfa02d2f0730771028ab070801ba5382a3a0b4e802e1918106bb8edc6a0400bfc02ff10bfd428680b64318042d38b64d92b042d350b7e0418c002fed0bfb82fef0bfc8296872d4adbb692812c38350bf842d2806c0b4d41c02d331c1bf9658431a040210c481202d38851920b05460c82810b7caa0f64ac100287a0a1f81b78b84c92b05961086810610b651080419e6002faa0bbe02fe40bba82ee37f81e87630b86538042e1946010a79a5d9442410a8882fae22607924dca4d92b047002fbc0be942fbf0af9c1ba10b7dc1d692200b4901a7d0bbc01901f9c0b09960bb942ebe7f30bd90e0a4e029680a9802fb9b86c74b04036991c1ca6d94b043b29960114287106f981cc29fe066f171c882d7290e8185a421a07293a4ac1002fb70e0bc19fa075809dc50640b6fe18ea4ac1a43d92b041a2585a431a047e400a28c2aac06cc441f800382a102828074ec1fa97d80aaad4590c28185a731a047d400a1941bba0670a7c88a64d92b06e3190e816ed2a2ba6e92b060e988681002ff10bdf42cf10a48c2190c20107ffcf06ed02db1c64d92b04cb5c643a054e1086810b531080400be842fa40a39c2fab0bde81ff20bfac2ee5da843290402590d41101cef245c82daafed9219041eb60a0dd8c6482c1074a406ed0b8430806a1364ac10c2da5001dba0bdc1d0e482c10bf842da3c76d92b0400bcfc2ead0bffc2f780bde42ff10a0b828290a754080429d50601302e10c6010a091cc610ea4ac10b2972ea48241066ac01d880c10abb1505882c1546310a042e1042010a9a6129cc681002f6b0bcd02ff40bdb42f6e0bf981f7d77107df801d949417720b2982f740c2da1b8c754a0508dae828a8078a01ce60ba9800bfc42f6a0bdac2d250a080b0a3cc1eed0b007bbc1ef04a1ba7d96b07f648424107895d0f64ac16b600d7545041cb400dc76304abaed75a06e3b5d2810bae03fae16016bdb85c94b0428b9002f3e0bf9c2f600bee46c74d62b042eed302f2d4350a1f0197e753d62b057f01feb07b911d42f323428af0bccee3b5d6810bdfbb5fe5ac1002fe20bcf03902dc2a4035d888100fd765041ae1061ebafd7b0403b64941077d31d364ac1643d92b05a92e31d0e81b8ed64a043fae0e01002f2f0bbe02e660bee02f310bcc82faa0a91ff0aa00d9765042daa00d9755042a47f82b380b3ec2d680b1d4edc60f4fd97539041fae0bbc02efc6e50b3a42d22498f02f780b1a02ebe0bb982c6907c843d03d81ab60c1e85ac2bad0a2a02a42f362bf590ca410b9c828400becc1eb91390baeb1d3b4ac1002f280bbc42e3f0bec42f2a0bcac2fa30753208042eed00875300401d94d810bbeb6594ca410bbe82f210a10bcbb6590ca417691c1ef8066282d3a00d9545040365d141baed94a041c7a07dade9019cd07cc81f330b0f01adcdc267106d0bd94286f61bac1b81b01eab077002fa80bc841dbe5f8241a7b5884241002e340be982eff0bc802f780bc8803aea1010bdc07adcd8c9c1f350a89c2cf307d0b4cc1c76102b340bd841a41c419765d0ca4107dfc1fae7a90a607e801f9ee02a28002efa0bb8c2e310be8c2efc0bbf41eef742d31071d01f65d954329041818943d62b04507ca81a01f2bba7ed6b0727b596810b0c83f2552014c0 0x438720c00e3a438b20e080297f0b1882f240a2d000e2c42fff0e58ca90f802c6483a741a060e9906814aa741920b042cb10be814d9042810aff42ba80038ac0bfe838e60b9982d2d0a8d81d7e0e2e82cf70038e20bfe4396b0e39038e50a0b42a73063a82dc98038ec009652506e9f58ac11a40818eb1af482a3a07ff42ef70a390292b3000bfd82e35007543704914386616c1d5e800e2982ff40e59838bf0e382ea764ac10b31a9442d2630297a0a49c297454a753a047085a4296e5770a3b441838630038bd2271720a9971f659681064a000e2ec182900b84340418297a13af1800e2e418a40e3f41f750a0ec182722300387e0bfb018e00a4e469060a5a15c438a45ad0a39ceb440e0f418a3edaf65b041f73b8da54a04182400393b07bd8eb05b060e19800e2ccfd42e270b9b8680025d09c10e1fc20a8a8907fb44e818ff3000e4a82a220a9feda9690429fc0e0d829fb721960b042c263a73a50038ac0e1d42fe30e4d401950cc10e2d42e21062cc2dfc0a3f438a617a0a2f445e416d0a516c0b09033a30038aa0e1cc2fe10a89838a70aad82ee50eb0bca01cbe0e3c4ac400e1c828fb0e3c038312b01220a28c2c5ccdfb02dc3fc00e1c42fbf0a888387f0a1cc38f10038700e2a801950c010b3c029f90b5fc387d0e3bc00e4b838a700da963044f829f707ba029fe0e0b018380e3ac00e28c2fba0be942b029fd765d94b042ebd182dbe0c18f1542ef43e607fe01d3d1690bab41ba2754d92b0400bedc38a20e28c1fbd0badc28eb07eebb67d96c1a8d954a0400e1f438660e28028b00b7dc1dfc4018ec00387c0e1f438650bbd839250e1f8387f0e3dc38a200975330438a9007532704af438aa0097325042f750bdcc4bc2a2a077e02929063a038230675360b6d402ea11011b30ba841805fa5e9c02610c41068a0021d0481342ea00f82483b90b8c801d505c10fd0a4b41c7d0b54308041dff0b20e0ba196486c10096437042db90f50b6e81fa90086430071db64ec10b2e419c00e1bc2fa50e1c038710e1d0292c07ba42ee00639400e0d8386f0e1c2db6a128106591eb403b69d410e2c828bcfed7629041aab073b84a0383a0bfec00e1ac386c0b9de10f64ac1b87d92b05e9ad0f24ac10edc848043064f40372a0410e2ad006a95d0a39800e19038650e198386907e0b6c870ba4318045c429e40e1c43b729201008531204beaa1764ec12c18b60b54318041eb9002eb70bdd038e60e181ec90e188681f97210906e1b64ac12c19ab57300ba866042ea192010b6802c31986432905bb6dbb612817793ddded72a1281a64c92b04bb8ba400e0cc2f6a0e0d42f8ddc2df07c1eb607eb028b71c383d184802fe3b6c743a0438220bcbc1a733c387900654230429ad07bd429ab0a8f43ccb9430e1ec38270b8a86d92b042b82d781f00b5dc00e0bc387b06f0e1c42e6a0e0b000bfdc38300b8e42c429210719c2b7b342d750b5d82c3b0beb0b0a6a82a3a2f1069d42baa0ad0b5f800bfd82f640e0bc38300b1dc2c752030b8e02c0025880c1202b790a2c82fe10ab0bef000e2d0382dba7d92b043dc2d02fbab5c764a0438720bfe42d5086010bffc1a69854a72b04386e0e1c400bda990e482c10b8c02bc2b01d757760038240bfb438ad0e098382e0a1d82d750bffc386b53d28386e0bfe842070b8bf6a18ca41070f02d6b0b65308042d690020b8b03b82a03c1cd82ff00b5c1c020c6482c107df82d6e0e19c00bf9c3820065c420a10adac2b7a07d0b5b800ea0a40beb41ec1f00) (cond (Nat.blt j 24) 0x10e2d839a20b7a42af20a8f82de707bbc2a6107f8089c292c1730e4b400e5f839670e89c39a00e68439f90ab0b8f42fa20669029b00a6c419a60e6a020a80bea0dd418ab0a70aa0e4c0a8c39f20bdd490e7cc1eee0a8b419ed0a494292607ddc2af10fa2210abe0396d0a3fc2a640c39e4108147003a260e5fc39f80aa0b8f02fa107b0e7c02f7c0e79c39f10bdd01eed202a2c2e50a49029250abc03e41d300abdc396c0a3f82a63b8c543a0439e20eb54380771fe5ac100eb75407aff716815fbc54d92b048c800e5e039790a2cc2b210abc039e22380bdd800e7f839770e7c039790e5e82882e340bde41abb0b3e4d2f72e9ce41dcba749042ff52b72ea52416f20ae94287b2f3dc97529042ce92e92630039700e5c439390e29c39f90e5c839730e7ac39740e5d4397607d0b8bc2f7406ad83982801fea0a8bad950ca410a5e01ee90a6e82a2707fa98a58a82db90b8bc1fef6e70a5ce1e9d52810ea7548047e4297a06f981a770ae8019710a5e41a780a1e00250c8410a1e1bb0513fb72de41064d82fedcbadc9b042da243a07b9419e243b0680a4fc2ab90e3c82c6523c07fa41feb07eb818800e7c839e40e5b439ae0bb942a3d7fb0039310e1fc39f10e5a8396b0e78c396d0750b89c2f6c062079ac1fe70a0882d08420107fa150bdb82f710bfa7a5fd96c10b9dd007b9429f607fdc01d884c107db9d8a486c107eb81fa70e6ac1b7e1e70e5d41a3c0eda548047c82e600e7c439ef07b802f710e4eee0f24ac117f00b84300479c3b2d0e01543620b04282c762910b07fb64424100dc91305d8b646c1a52d91b04183db4ca52a0429b7cad765a0438a7065bc00e4dc39e00e4e4393a0e6c81902df60bcec2b3f060b028a20a5a81e750b9cc1830060841ff66a50e1d019256a6068d828320819a607f8c182e1f107f942b730e79400e6fc39380e6c4393a0630b7d41a7c0a0c8aa87a9edc6a072a771ac10a8a1f9800e4cc39bc0e4d439360e6b839370600b7c910bc8c1a2b060b1ff4a060a0287e0a5981ff2079c40329d9416a0063f4386f6a10c037299410e1942a257e30039b90e4c839330e6add0b7bc2f3410a901f2707e801ffd060ac6d82abb0a590193c27d07febf7188241dc97219041964072e439a20039b60e4bc39a8682dec0bcc42b3500d9623041fb82fc962c61b049ec1ca25e0235072d8397f0038f30e6cc39a50e4bc1ea9d976219041f73fd9621904397b0e4e8397c5ab0038f00e0f839b00e4a4392a0e688392b0e4b140b7982f2b069b51809fc19eb0e0ec1eac063bc39b50b4847e76d90ca410bea0372d92010e2a83b72d2010bcccb00eda95042fb30e5d82f220a09c19fb0e5dc197b0e5e038e8dc9632904025d8cc1141ea00a6c429332f1fdc9629046ac29b10a6cc29b50a6d838f50a6d371d4ca410eb75480439740038fd0e69839200e5e039220a1a02aae0a4c0bb419ab0bbd028370aaa029a21b5272066e82af8dc9f65b042c290ec743804397127e1bf2a60038fb0e3f038fd0e5d439201c2e2a00a98550403b7258100fed93042f212ee060901e42fb30c7f0396b064c4196f0e5b019ff0e2f0283f843962b0428300bbb49ac00e5f838f7082db40bbe438a80c00e0ac397d0e3dc396f0bbe42ab34380a3f400e3cc38bc0e0a838f60bac81e07b47b838e8077dc38e907106a00654270440b8b819ea0a4942e6c0e4e41e710a49001950d410a6bc29a4062c419600a69d9220b4c753a0400e3bc38b80e09838f10e5a829284c037249c100d9724042ef81b91700a7801c7700dc21306d4f086c10bc8ca079a828fd762920b042979064e420a5fc297d42e0ba9c2f340e0a578880e3d0293c075e43931 0x41f7f068a41fa00b8b02ea00bd842a6f00da8430418fd063b828e369dc819ef0e58419ea7730e9a43bc00e8943a7e0bf8429600b8a990bcfc00e88c39eb0eaac3a240e9f43a2812f0bcc82ee10e0981fa10076521041a350aac02e280bda76a190a41086410804e5630a95438041faa0beecdfc2a82f370e280270b6000e7f839e60ea9839ff0e8803a230e7cc39af00ba8540418b70b9a83a6f0e5cc18b827f0e0a8a8c7b419b10bce018b9064b01dc2c7d0b9987066a839a10edcb380519c7cd2d46a6cf2a0a81843910b050e0842810bca82d91b0402a007fa43b71d201063d80da854290430039290e7d039f50ff0aaa86949f81a610e90a1cc00e7c43a7a0e7cc3a6c53507df41f3c16a3724c2f2d0e1cc39fba84dc2b04d3e4764c21b05f9438f00e68800e7b839b70e4943a770e7c03a690fb0bab42ff20afd82bee0a3d42fad5fb07f5320beacfa01e9b07bc42d660a2a0010840810628018a1062881f790a6e019a106b80db8292a070ac1c280e0a01f7a0b7d0386f0a9f0600dcb9104307acc2f2b0e8cc1ae40e5d03a36072b422890039eb0e9d03a660a4d828aa3bb0e4a000e7a83a730e7b43a65c9da84a041d790e8e0d88f80ef83a350bfa02fe90e8c830a4d028a83b90e49800e9c439ea0e98c39ec0f50ba9c1b2e067f41cff0aaf0187a0039e70e9c039ea0e9881d773b30e8d818e33be0e8e83a3b0b6dc1c350a641080420e7e03a3c3ba4039f00a0bc00e7943a6e0e98039ea77d0a0bc39ef0a0b800e7903a6d0e8fc39e92860e7b82aef3b80e7d850039ac0e9b039e50e8f83c02ea20bf9c4f03a2c854a92b041bfc07f0a9ec1ee40e8b82e14c201003a690e8ec39e44a60e990293d06bd83973067dc3a340e3a439f90e8d8282107dc0c0039a80e0e43a680e7882e291a90acc80190c541da64329041ffe1360a098707ec018be0e5c2e3b71e810e8c03003a640e6f43a360e6fc3a02e7a06c8419f00e99c1f3d0039a30e98c39bc0e6f43a350e6fc50b8902b2d07c941ffb1330854108042fb00a089d52486c11f50a08b71d886410c39e90e8b400e6d8397f0e8fc3a310e6ec39e04429a20ab841e650beb42fb60e7a07cc39fffdc921904ea43a2b0039b40e5f438eb0e8f439b60e6dc3a2f0e6e039b90e10b9cc2fb806be93b4cb01a78065f01ceb0e1aaea7252c10c94218042c3a0aba02db900dca91042be40660edb758043a3e0a2ec18bb00db8710428bb0b3d4a8438310e4d02b038a00bef838bd0b6a520ad801f2e0a8fc2a3e202b43a220beb839373b60e7e43a23064c43a24242bbb0acac70aca41efa076b42a710e6984a0297a0be9829720bfa854750e7d419e60a4c039e80758830e6e42a590e010aae4cd839e00e6883a240a4b01de90a8d4292d0039af0a9c8032590010be90df02b42a323390a8cc2cf90039ab0e8d039ad0e89839b033937f235dc762090439380e6d02a300a8c42cf7074f4994296462d0e6f000e5c839ac0e8909ac39a20bea42df30e7d42a220a5d42a620b5d41d3c242bf12800e5c438bf0e6ac2c82fb237f062d42c419f70b40bed439320e1f0393a0e2a4ab439fc06788192a0eb86580439fc0aecc2b231030bdf81ef2008643204397f0b7c000bdf440039a40e2ec3a2d0e7fc39a846a0edc7680439e9066e838a7064a438ac0e5ec39bc0bef82afd0a9942924074d82afa0a48429220a8a800e68839fd0bfb040e6b029fb0bbcc3ec9902fa20e7b8296e0a8ec2d6e22500eba64046d43ad90e01003968))))) (cond (Nat.blt j 37) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x10eab83aaf0ec9c3ab00eac46e42f6b0e2c01bf20b2d01ac2eb30b9dc2cad0b8d42cae0bac42c7d0b2bc28360bbd82bb70e4a0392a0a2dc2a770b2c838370b8c439b00b2d419b6061f8392e0b8d01bf42a50b6dc4a82cb80e5f57903a310708b6ebe62c10e5e039b90fdb6580439a4742e3f3003b661010ebf01cb0076b15e019803ae9501ebfd98a0403ad94010c2cea078e4d861d364ac12000eb65180402994401a6e651a0403ae9981003a7f0ea806b06a51d85076895b9c079f150e2b4db020b2c42cfa0b8e48003a670e6d43af90b58450b9b82cf70b9a82ca50b4883a6e2b20b394bec3fc1f722fadc8f97b07aff71a81003a640e6c83b247b40b9f02e74183a76102d3e062f2d721d281074ec89c03721c413c1bea4000e9e03a790e9ec3af30b2e4643a07ae0296b089f42e661000e98039ae0ec803af20e5c90dc2d3b0b7c02db04330e4c82df3067ec1e2a07aec00e9dc3a3f0e6b43a790ebc419b70b3e82e620c2cba0b7c82e9946010b4e02cb60b3c02e630e5c10d50c42dee003a750e8f439ab0ebf43a770ebbc1e272f707ae0d848108b48fc1be5062f42cb50087425042af72620e88c1eb39843109043a6242e0b1e419f60b4d8392d0b6ac00e9c83a3a0e6a2db210e81143a600b1dd0c02d340b6a42d3365a872a04392a0b3a81eaf0b7a019f342b003a370e6943af70e9c43ae90b6f42ffa0e00b4c41c6e06efc1d2f2887a70b9bc2e671321364ac11019ae0b3c48e02e392260b4c6d7210e810b1cc3a3c003a340e9b4bb838760b2bc1e742aa0219364ac12bfbaed86a0419ab003a300eb881d6a0b8dc4eb8f97b042e320b2a440b3a82caa0e72e927a0038bf0ebb83ae00eae038640b8d43ae946010be00eb864042e2f0b2987c83902ce7077d82cab003a620e5e43aeb0e9903a650eaf43a660e99c5bc2f210e1981ba80b9ac2e6c0baf428230a5a8382134036a1cc1da87329076a1d0a413310e38439300e1b839e413c0e5b42e39085bc2afd0abddbe42af21f20a98c1aae0eac838ef0eacc1a7906adcb80ba83a240abd10bc5802af50e8d02af31611620ead400e8f83a270e5d43ae70e9803a610eae43a635a20bfec2dc3ab10e0f439320e7c0393f0eac81a78067803ab32bf0b80e0d42c6a0aee82d82bb8078f02b200e8d46dc2a290a88438790b400dc87505cd00372a0010a6f43a75077bc2c03a660af0ad9cf903a6e0e8c03ab20a6e81e770ab8c29bb003a3b0e5c83ae40e8f43a3e0ead83a3f0e9805a02efa0e0fc1ba10a6982bec060ac28630d87628042a6d00763270429e2738762a05d21d8a810bfd8036a1d4163c0b8f57e82e7e0e980ca01ff70bdc838f10e2e2a365d28100dba6707698842410e9e039240e18aa372d2810e6dc3960255d82b680c3a280e79039ec0ba803aa50e796ebf65e812ea003ab90e8c83aab13d0bbbc3834182abf4200a6dc29b83780ae8c396d0778c2baa1a90a6c42af67220b60b70b8143aa3c7ed96a043aa300ec754042ddac43b150e012e80b7004d83836423064e4abc4e0392d0ea8028700b50e7ec2d82c400e8b429680b60ae94382a0e4b508800e5843ab30e8b03a2d0ea942ae80a8cc1fa40a9d42ae2543a62b044c0393d0e9f038280e9f41aa10e9f839ee12d003a280e7c438a20e4fc3ab10e8a83a2b0ea8c4d42ee70e0b02c3007cadd802cc842010a1982d7f0a385b062e818bb062f0293300654250429f1062f01c64071842ced0bfd038610b8ac28a407ecc292fda87319058c98ac1ce61018fa0a5c02bb60a8e01f630d5a42e42ae3 (cond (Nat.blt j 27) 0x4ba03bb00e9903a66066fc3a240ba882e2dbaedc6a06ebb5da8162e3194e810ecd43b620ebb83a68218540a05be6a35d0a816f9ed7f94b042d77003b620ecac39220eeac3b396380ec803a640e6dc3b310e6a43b3e0eea43aea003bea0ed8cd0b2999a5ca839370e4f4383d0eed03ba866b083ae90eeac3b3d0eeb43b300ec944003b600eca43aa40ebd02fa20b1d0861d82816f46f3003b602a80e9f439360b1f42cf0003a740ecfc3b600eee003b2e84100ecba3041b650e8bc3aed0e8f03baf46000edcb6042f670ee983b360eebc3ae0ca010ef9d00ebf4020c84810ead82c700eb82180419ad6265f80e890197b0e994b0edf109ae3250a8107e802d6a0b1a42c6a07ba447380064213042c7abad964a04287c47c0eafc2c730eae83a730eea8397e003b330ebf03a6a0eef03bae0ece03b3d3aa0b0f82c6e143a370b4e86c5bcc3b194e01dc7f94b042db197652c1003b2f0eea8396a0a2803b610b19838a00e98c3ba5dc6f94b0400eed83b2f0eea039afcbad94b04383307dd81f7c07e943ae88601003bb30ecb43ba50ecc83ba80ebdc3b640edbc3a77dcba7090400eec43b2a0ee8c3b2c2350bf9c392c071b86fc1b3d0998528028ad0020a2b0b9c3002bfa072b9ca400ec943b260ebb8397f0e8f03bae0ec9c3b280ee803b2b2320e0d42fe40e4a42d2d078f01e3d06cec3ba2078f81e3f079802ffa0b3e81e630e3cc38e50e5802f2a73207994b0a68b290c8641734064d19a0282c0ecc038e10bffc3b320bf983b3407985dac18a0dc432190418e6c983219043b2c062a41e6c6b90bfb9df81e6d079c01e6307a91d801e6e07dac20eec03ab47a00a5c01e7c0a5c43b347726bb0e3c800edf08b81ea1a8b743a06a2e50e81121079d01e72079cf6e5042410ecc01e75079e325948241079e029d48201079e018a7003afb0ebf03ae40e8c83afd0ebf83b760ec848a0382b0bee888c297a0b8b0293a0ac941867c985329041802f6706bf81ffc0a6ac19ef0acb4283806e8f2610864170190d0ec8c3079fd9077b43aa0c201102b247ab55ea42cb3003af80e8b83af90ebe83b720ebf42fa506ec01b3d302ff2985c64b06ea3192c10ac842cb00fa8548043aa10a010a6ac18337a3d65421905509842c1079d829e006c801e7c079f882429bf972d61b06dfb59681fed61090400ead83b680e4f5da48a890bdec1ba6079d77194ca4106cc42af87650fa8538041e70079d81e780feba38068ee5ca816f1972d41b06ddbb52c1fed41090400ed801b2f079ac29ac076e5cf9bd01dbd06e8c1e301c00eb9d90f10ac10b0e01b29fc64309041b7b06cb01e680a6a43aa10e0173a6e9a8b964a041b7e06df01b7bfdc4219043a65078e9cf800eaf83b670eb803ae10ece47ac3b6c0e6fc39bd0a48829ad0bea81aae7fe0eba01b240b1e42fb9003abd0eaf83aa60e7d03b660eafc3ae00ece03ae10eb8c7a82fed0bdf079438e10708c2ce50a1c02e3a0f000da98404d17306bc45d03d42c700bec42cb10e2a838f70bb84293a6e9767077982cf806a90293b0a3ec2e340a5d82977065c42ae6060a01baf065e82e2b0ea7538057fc19b00a8982c6c0abb81abf0ab90283507fe41b642c1df306bc41df50e7bc1b680e2ac037188c11acfed6209041afec7ed65a0420bfd019b10668829771a9060981827003ab90eccb2ea0ca41cba842904197a72e0fa843804297f06af81e39a8fec7a0429a0078f8296f0a6881e60b7ec65a041978002ba50658c00e9e43b390eac83ab30ecac3ab41bd0bdbc38b406fd82a57a50a01b74069e039660fe0ff0b38c59429bb0a6f01d8282f0ad802ae20acfc50b8d2eb2e1e811670bcab6e1cca41db8742904392f37f003aac0eab43a750e78c3b35 0x10f1d403fb6d010bbe82c3cdbaec9b041cb50a6fc38f90e2e038a5003ca6142bf21c2ef80b5b000f2943bfe0f1dfb2e9da410e4b03bf4e975429042d74003bfb0eff1b073b038f400edba7042d72102d6b0b0d800f2803bfa0f1c83bfc0afb03ca30e29803b259c10f1e41eedec643290439ee0e7a82d6f0acc400ecac3c7d0efd83bf70f1bcc8438b30e7e02dfc0aff42d2153a0b29c036551010ace767b19681d9fe65a042b7f1e1073d2e5318ac10fba43804036e508156100fdb9507727996c10f1bc3c78003beb0eed03bed2f800db972056c43bb04e50bfec3be00ef9d59c3bf413b65d4a410aeec2eb7e6521090400efa03afe0f1c03be90efa83bed2f40e3dc38a62ef0e7ad4dbfed9a0438240a9e0382150036e60010f1a263725e814c3eea12010bff42db84640fb84380447260afac2cef0b0881c3fdc7e65b041c6fb8dc74a041ce306fb41beb003be1072c81bae0b4e43bb8003bbe0ee9c3af50f19c3be00f0e4bac387d0e7883c2f0e18803fb7101dcba729049a83a3e743a380e7dc2fe10ab9772ea1e41181f3910397853c0bfe81c6d0b4d5ab02ff65e40b4a8a0edd41fabdcb8549043ee14601003aef0f1843bba0eeec3c332e50e1dc39bc0aef1bf029320b3942ff00aea83ee952010bfc800eedc3aed0f0fc3bb80eee43c310eef0b8c38e60e1d4af839ba0b5d02caf0e5cc39740bfd439ac975d94b052ec2ee86a60fed988042fef6bc07ff82d2300da9800403eea1010edb03eea0a01583bfdda82109043b740fb8538043ee086010a1a83ba2cb8d42b05aed9fc00eeb03bad0edd43ae30f0d43bae0eebc3c270eec43bb22b90e2f03c1b954902d6a0e98829310a8a02ca50a954280439680e5a42ce10e3903ba90b8a02ce043a742a042d346f10bddca0e5942fb10a7d82f330bebc2f340bcfc28a30e8983a280eab8197c0e8b03bf12280e9ec3b2f0eae090bde0387d0b6c428340ede82aa007fd02dbe0ece84fc2db800dc745041e4037210410e9d7b63e52c1076ba1d7652c10769820bdd81ea90a9e42f690be9005640be984ec2fa3873d92b06d721ce81003ba20edac3ab90eff43a7d3e30e9fc2df2067e02ef60a1d83a3d07fb02fa00baec2a750b99800ee843b6a0eae03c2a0ee8c3ba40eff03ba52ae0e18039a50739c2faa0e2f42aaa7330650ecd0a0e88f72ea5a416700e7f1283f65d52410e5d59c0393f0e6e802dd940107fa1a983b2d96010a09c2ce30a9642804397a0afbc39f10b9a81f636ac7725a56b0079a9cc1bc440c2cb43d58c28380b3ac3b2a0ed853abb1ff52c177a66776f003c230edf03bf50edf8a9c3839073803b6a0ecf83b680ef982b295b94e8003b7b0edf0a997c435a30a28400ede03b610eabc3c210ede83b7b2a50eef43a690ebf43aa6103ba05f0078b83b7f0ee896cc20a2817b835a2078bc386b0efac3bbf0ef856a83bea0ef8c39fd07db43be43c3be272c5ac003b770ed803aae07ca43ba00e1e439b2003b770ecfc3b780edf0a8c38a60a1f83ba25ec078b43ba60e1a43bbd0eea83bbf0eeb03be10eef83be20ef8000edd43b3e0eff83b770ede150b2ec39e50afa080e7e03b390ed9438bc07dcc3b630ec9438bd43707ffc0371d0c10be861a9d0a8107ef42da70a0943af14730e38e5d7e52c1403be500763250418aa0e5f02ba3432763d92b05892e3b5da81003b6e0ecdc3aa50efdc3b71067a43b640a6f0607ee01ff80eceedb250e810ecf03a6a0eda58e1d0a8162a06bb820e4b039a70a0a03b606620e7841f250e5a83bbe0eefc00ecd03aa20efd039e70e7a41f250eef83bb273d0e8903bbd0ebcc39f00b8f0861d02815ef6fe003b320ea8038ba2039e70e1ac2d70)) (cond (Nat.blt j 29) 0x10a8c1c0b9c5d6588681b5d743a042c2ad74e62b0400f3883d6b0f3941f85bafe97a043c370f2ac3cad0f1c52e42e6c0aadc7e96b07fa5882410b0a800f29c3d670f3803ce10f4e43ce23eb0e5f43ae20b0e4f0b19038fee964329072ebfa6c1074a03c6c465ff2d6810e7dcb4772be5ec10f0843cf8003d620f2ec3d340f2f42df80b40a88c3cf50f0803cf7003cb80f2e43ca10ecc83d610f2e83cbb0f4cc3cbc0f2f8f9439e80e5dc3abc077f8036a500100da942040365094100da74404e582d360f2903c780aea82dad12a0e9c439ed343bff0f1b839f10f1dc372e16010e3b99eda6de865943b0439ee0e7e890f4f828680f2801abd0f1f83f72d6010f1ec3c27fe974290438f097eca5a0772bfa6c10f3b0392feca8429042e2906ff81e83cb70adfe64329043aa4dc9fe6b0400f4cc3cac3b70e5a43aae079d01e7abafec9a042ce6003cab0f3d039fc5ae4038f1003ca70f1c03bbe0f4c03ca90f2a83d220f2ac3cac3b40e6dcedc3a2a0eb89facaa83cb10e5f03b230ec9038ee0ec982c72077b0392c0e0b1a8438f00f38c28f30b884d3d00bbac6082a2b0e4d43d330e4ec3d2a0e5f43961070a43b7d0e4b828be0be883820077e838230e5f83bac0f4b8392f003bbd0f4bc3ca80f4843caa3b30e5943aaa077b02eae0a0f028340eea83baf066dc3bfc0f28139c28bd0f3981b310bfcc2fff0f1c6e3729a81edc7529043be377c0b1c60e994681003ca30f4ac3ca40f2a03c780f194f0f4b83bf86620a0e03badb6dc85a0617250e81003ca00f1a03d280f2843ca20f3e83ca30f2942ea60e8d02d41a710e3a00365d10100d97460403661101ed9420907653b0ac1ed9432907b6484241d94e62b056e59917c002610cc10e6c828dee860f1b03c2827b0f0e402614d410e38e14e486c10b1f81bc1c300b1a43d200efa83cb00a0a83c3e0f2c81a7f0f1832a3a5ec10f2b03fb296010f18039e14f106e9d1d01be50b7a400f1c43c720eea03cfa0f1cc3cec37e0e4c03a750b9e43cbd06f0a09c293b061dbb7261e4100cb94304292300c94320596e50e815c3c7707206d00c6433041d7a00d96440767b19281143cee096c829b4102dfb0a6c83c350b6e42c2d0b1e83caa064003c690f0c83cf20f1ac3ce40a7a02ba60b6a02dfa0bdd02de30f0bc2baf0ecd83c620e28ee9ff9ac1003cf00f1a43ce23740e4983a6b0b3d829b10b6e83c3b0f0f800f3bc3c680f384dcc39250e9abb71d0a412c3c3200b853004372d4e01082ba00b3c829ad0b6d83c370f0e800f1883ceb0f2f43c6643b0b6f10e83c3ba85c74b04aedca769043f72a2010b7c371ff9ac10ae9000f3983c3fedba769043bb20f0d418c2db6003c3b0f3903c3d0f2d83c260b6a83c7b00fec950403fb19410e9c82b7f0eebc2dea0b883b71d8a410a69c00f0803ce00f0e43c3a0f2c83c3b3640e3d83a3b075f42e3f0ea9c39230e2842be00a39828322429690a6a01b3e0eeb820f0883c770eeb521038680f0d000effc3cbf0f0e03cb10f0e83c230f1fd1842a09d83c330be8ee3f65e81372e976429043bfafd94109043c6f0eea03c2d260ea50681a54c72b05ca7b71c82410b39938400efe03cb80f2a83c336f50f2cc2960203c6f0efe83bfc14019508410aeafb7190a410a3b41ca8063e8d9038e70f0903c6f26d0b38cf8f2a150a413697240f0984366002da54ed0ecd01f43c6d26b0f096e3fb5e810be8cd9dc8bb5d04241363003cb10f0a8cd76ebb1ec10edf42ba3e975329043c230e0dc00f1e403b6e8c11800efb03cac0f0943c260f1f83c273300e3883a27075a42e2b0a69c38b106599fa820e9cc38ef0e1b41da90f2bc2c2d07cfc38340f08000f0883cab0f090cbc38e10e8983c2c00964330767a592810b58c5103c74 (cond (Nat.blt j 30) 0x43d770f3a82d03d3e403d600a4fc3d250a58438e8543cf2583da7003d3c0f7f03d750f5d83dee4a00e8c83b770f0a4f8439f5282fa60eaec2fef0e7d029fd063a03d610649c3d3f063ac3d3d0e6dc3ce9003dfb00e9745042a690f39c3d210f4ec3d3d003d390f29c3df90f7ac02dd4d8100ba7330402e1ccc15450f08c39ef0be8030f58c1c740f1d83a6f22906486a31d0a81063842a640bfa000f5b03d6d0f5b83d710f706f983d3b0f5cc3d7f0f6903da1003d330f2843df306fac3ab1069ec3be70f5803ce006f943c757e00f0e43c78003d320ef8c3ca00f7c83d6b0f5b028ffdc9e94b043de7060f4d183be52c3cbeca86549043c72060943eea1a017690f0d418230a676a00fe94505ed02930063e429320a4daa324ca810a4e43d340f18438620608000f58c3d640f5943d660f5a51c03b23071a83bb80f4e41bbc0e0c4283500985250429290f4c9ec4292a07fb401cc84c1063d771f90ec1a8c732a0400f49c3d600a3e03bea064c1f903c3a063caa31d4a81003d3d0f4943bb60f4f83d62469736527421a05cc5bb83a780efa41c620f08c28f5064b400f4ec3de30f4f03d3d0f5803d300f3d0282c0e6a01e83d2a07ef41fe5003d3a0f4883c700f7883d3b0f4f03db40f4fd19839f807dd01ab80e2a02ce20f4dc3d41e630a3bc2d6b0abb01c6f4b20a20f9683d295c3d2f0a6943caf0fdb538043903c636c50c0214c4c10c6003bb05b56f60a59040b6bc3a7e0e6dc00eebc3c6c0f4e16cc1901ca8072883a710e9f41c7406fac852e003cfd0eeb81da006f843a700ea8c30729d6c96cdbd01c699865329043d2e0e9ec2eaf0e6d000f4cc3d340f4e038ac0a7c82fd4d16c400f6e83d330f4d03dac0f4d50f839f0079dc3ce9383b420f5bc3d6d0a20b2dc2903ce10a1003cf90eea83c670f6e43d3244297c0700f2983cfa0f0ec3cfcb5d643a06d7721281443cbe4870e9d81baf98653190430838a70a7b42f710a4d95b000f4bc1c6b56356456b0e9ed5981ca0003d2e0a4e42de407cbc28be0bdc55a81c6adc7e92b055a03a66a84c72b04000ca8650439a80ba8c2da00b78028ba0bdb53d3593a4ac1071a6ebfb5a81003dad0f5fc3d287ea0f5881c3adbaf97b043f6e16010c3c780f3b2d7650e81603003d200f3a43c370edf42e6a0ed0e4ac2cb50e9a039a1003b790f0d83da80f4843d227c3c750a6943c2a0e4bad97652c10f2dc02d94c81082f7e0e1dc29bd0b6d829260b5d94f0397e4ac0e99400f3942da00e98d90e99160e5f6a1b24ec10bd841ba50f1e4387706e981e6e0b2e82c7a0a6ec00f38c3b740f3f439644e40064323053883003da10f3e83cfb4250e6dc3afc07b882d220a0d41bc3ec3ce807ba43ce25400f3dc3ce00f6803cf90f5c83cfb282e360f206edc2a610f4cc3c6d0b4a43d350f3843ce3215e420e0070993bc3a330f2bd2e844bc0719000f5fca083cae2c0081c620c40b5e55d05003cf40f3d43cf60f3e82a350a6d02842db95734b7578282c2c3000f3d82f7407180a538621a052d55c6590c42410180f2ac3a2c4b34b5843921b041c3c0a28800f2dc3d770f3c03cf10f5a43cf20b5c03cbe4e735ed2ebf71e810f4ac20b1a02c730e4b51074e41883a290630f0d000f3b03d750f3bcc0f1883cb60f2e2d75d9281b5dc74a07b5d8ca410b08440f291cb820bda82a2a0a6a42dae56d0a9d400b5b050b6b75d3a4ac10bcb400f3a03ce9 0x10f6e03d260f9e03e6a0e2c82dbc3a10e1a81d720a8bc39687ab0e5ac1d730a6882a33003dee0f7bc3db70f1a03d250f9dc3df00f7c43e690f7c83df44fb0eab43bf20e7dc39f80b3d83bad062a01a8ec96202ba17e80f6f83cea07db02cfa071183ca443c43d0749038210ec0b5dc4dc3bc2dc2e200f5903e2e0f3e43c450f4e43de400b8536045e43a3b09eb42ff40bb0f9c43b350c3a6e0f8982f690ecf02d6a0bc003dee0e4e42e0297f003db40eccc2a210e9b02ff20bd9c2e640f9bc2d680aaac2e82d6a0638c00f7a83db30f4843de20f3cc3b6f0bd903de10bab158c2f660b6d42afb1be0b59c3c2506adc39640aaa82d680a9f99a42d69003de90f7a83db20f18c3deb0f7bd3d8297f0f9a1efc29e277c0ec98283b0f1dc3de1651940b043cb00a6b419ba0a68800f79c3de80f6c03c610f3f83e700f7a43dea0f7b53d019210f794386d0abc82efc0dc7428042b782c297cedc9419041ac3e6400984030460f6d028b60e3883dba0e7d43dbc653941b043bfe0f180297d0f1bc3d390f3b84065dc18710e2d038b1066d41f418a107e062803e220f70f38029acb6d753a0429add75e42b0400f0e83cf7060bc18667e407a7e3003de00f7843de20f7953b03aef4e70a1a89a429b4321840b0429af0ab981ec2a60ca010e2d41971401901f01d63070d800f9943dbe0f6fc3e374e90e9ec3be042a0e8f81cc1c83b240f6c83ae00e8f43db40f39450f6cc20f7901c6c0f7d43df2003dbb0f6903cf20f6ac3d3908392f0a9dc3ce00efd83cbf003dba0f3c43e630e0d82eed06a0abc0296d0f4c03dfa071941aa70f2f82ef10efd400f6e83da20f9883dbb0f6f03e340f6fd3983a780eef43d71603de9402ce30f6dc383f0bbb8446e07fdc296f0e0d44fc2eec0a8e83c6f0e8ec1c01a4296c1620ec843d2f0e7983a3a0f7e43da30b86428042e2d4f64ac1071883dbf0f5ec3d35074f42d760f5c43d700f7d839e6003db70f5fc3c300f8fc3db80f6e43e310f6f02a60283dac0f5c01c2f0ebcc28a80f7d43a9f07577e243c39759321a044902a360ebf43b3500c943005ff83b6f0f4c8392811cf250a81061b5dc73a041883d7c0f4a000f6c43e3a0f6cc3e300a5e818200a5f0196572a3258a810f49829a60f5e82f610f5a75db90ac1003db10a0e43de20a5fc3de40f79c3e2d7fd0a68c196206b003daf0f6c03e284ba00ca855041a6d0f5e829630f8ac3aff0a5d82964b53c42b05fd82ab30f5bc38a30a0d829a048297c064fc1a000f6ac3dac0f6b43db00acf4392708fe5cf9e803afd0f5fc3ae70a58838a87f50f5b800f8c83dab0f6b03e240f6b92d83a680eeb50f81fe70a4fc2a2a0f0fc2ebf0e8ac3b29072dc2fbc243c82a83cff0f7a43d730f5d42a440f2c81d2f0bc8c3da00b9ac2e6fb54dc2b041a7f0a9a01f6c753c21b042d260b8b800f8bc3cf10f5803ae30f795db81d800f8b83da70f6a03e200f6a92c83a6400edc75043a200aad8032dd4c15002e54c8100b753204025d4dc1141fbb0b2ac1aff0e3bc3d7e078c84f01eaa0b2b0025cc841ca87329043db10a4d13dc39c4fae171d2c10a7f838fa0f4dc3aba76506d003d7e0f5fc2eb12ca0a4cbb7250e410f7e819620ebb818038790e1cc29330df983d3f218530a0428250f6b4192e6dc003d7a0efcc3d7b0f5f03d7f0f4cc1bf200875220577e7064b027e20eb8039c3bfb0a08c3dab65a003d600f5e43d7a125d790ac107fe429610a08771ff92c10f3cc39438e90f49800f4f43dfd))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x10bea82da80f8c439760f8c83d38003ef30f9b03ee50f69c2ff90f98d8802fe40bcb3b5d50a410b6989c060750839e30bc882f2e068942bb10e0c000f8c43ef10f9a83e6b0fb8c3e6c5750ec9c1fae0778c2e310c38ae00e9625046a02bb60e0b82df20b8bc2e79003ee10bcad0ea486810aeb4382c003e2d0fbb43ebf0f9a42ee200dc756042db5182f2714032dd5c107dfc3de30aeec1dbf00a5423042e73082e2a0b8c02e290e0a000f98839ba0ac8039ad6350bb9c2ee6003dfa0bc942f240e6e400f5d43eb90b7bc036e950100dba56042df80f8841f6a0b6c82f210a7bc38a20b6f42def0bdf82dee0b7a400f8903d720fb903e3d0f8f83eb60f9802cf1343bbe0ea943aa3103ebe0aff02cf00f7f82eaa0ebd42c03d64077841d6206bf02fb50f7fc3065fc2efda8c543a042f700b5dc9842ba41f40f6842db00bbfc29ed0bc801def0b6ec2efe0b0842f7c0b7ac2de70b7d82dec0e2802ded003d700f8f02f660aec09b82ba30c2d73003e380f8843d6f0f8ec5103d61076f82fb20c2ef60bd943e3026d0ae882bb70b5c82e6ba8c954a043b73003e38065e83e2d0eec02ef80b5cc7e83b720ae803e760f5f41b2d0bbec2db70a7a400f8d83ebe0f8dc3e380f8ec1eac0f8ac3def0edc81ea9072bc2cb00ea8c3e747fd0efc84f000f8d43e360f8dc3e3a0b1081eab0f8a83dee0edc41ea8072b82caf0ea89ff03bf113b003e330f5a83e350f8d83d3c074e82fad1fc17407bb3a5950a410b5f42fe30b9943e2a0aec82c240edbaa1318ac10b5b81da2065d5ba42f3e271003e300f7e43e332fc0bdd42e620b98c3b6c0f5dc3de70e9c82f642f20669419e4003e2f0f8c03df80f5983eb80f8c43e320faa83e330f8d54f03b3f0ebb83c3307dd438375a50f8e419734320f1fc38320ebefb65d92410ed9c3cf00a6f029e300cb953041803a340af91fac1bfd0e6d83a320e0d829ec0f2a82c380b7e039b40f9a43da30f7dc3d380f7e43cfc383e2b0e2a82f620e2b419741c40f38c38390f4ec3c65083e352b70ec8018a3003e2c0f7d43d630f4a43dfc0e6801ca20e0cc38a80a9d81daf66d0e5802df90e58c38f00e8aeeb61da81003e2b0f7cc3eb30f8b03e2d0fa954dc29e00b00a7843ea90edf4397e0ebf429f40a7c829e2143be40c3d270f2b43be50eee418ba0e4a039200e3ec39bd0e89438f8875c42b0400f8a43e2b5350a2ccac829fd0a7e42b30061f84065a0187f003e280f7c03e2a5340f6dcef040ad0a6f83ea60ebe829f10a7bc4ac1f42a1c86010acb83ca90659828b10a7ec187d0a7de1f24ca81003e240f4ec3ead0f89c3e7f0f2e83d280f4c83df20e7c44a02aae0f8b03bbf0e7c838a00bcdc2afcdc8e94b0429b60768c39bd873c92b0439f3b5d873a043a230e88000f8843de90f1e83d370faa43e230f9ec2bb30a7801f685f90a6d83cb60e7ac3d240e0b03d2e0e0cc2ff10f3e900f7b84906a15fc3fb5da01144d81d7f0c20e18038a00e38839793ab5ae003de713b0e7b04e039ef3aa1838620e19000f7f43de60f8802f2e07edc02a1948107ff038600e7b42a2410387d0e1884e44d800f7f03de40f4c83dfe0f9d86dc3dab0e0f0e88021d51410e2f42a6607fe83b4307ed02d2a0a888383e0e1841d390e1f890e79839eb0e7f2ebfa62811c383f003de10f4bc3dfb0e1a0392c243f721a010e4b82e9942013a2dcfe97a05d96482c10e0e02ab40e0e81d33d84e92b06d7610e81003df10f6e83d280f9b03de10f0a42ff87b16320e18430e2d42ce4badc86a042a3c003df0 (cond (Nat.blt j 33) 0x43e6c0f9a83a6e07aa800fbd03ebd0f8ac3d2f7350acac2ebfb86d94b043a6c0e1bc3eee003ef20faec3e290fdb57fc40f4b5ccc2b280baf49b8386c0bafee17652c10e6d43eaf067a5daa0e9d46810bae42af8003f780fbc43ef20fda97f03bae0f3cc90a4a4024840c10aa842c3c302f700faf83eb2005321405b983f39b85c93b0428f0b5dca4a05d0f246c1064c8386c221735b5da43a043d7693a4ac10e4b800fac03f700fba43f625f40ee983ceb0add82fa00ebd03f330a0e82f6e0e98c3ee40e8d3b5d90a410eccee35d8e81622066f60ea486815fe774620003eac0fcf838ea653a92b041e61074902f690fafc2e3f6af0fcac1e250fa802eab066e9cec00faa83df80fda83ee30fb903f3c5ee0efc43ba00f3943c640ecac7a41ae30ad00653270470689138c3c7d2a47bf07dc83f200faa83eab0fab020bdbc9e8383307fb8383a0be883eb76392240be948842a7306edc2e61003ebf0faa03f680fb843ee20fce83ee35ec0edf828250b0f97fc1f310b7f0386a0e1c00365940100d964005ad838370fca43b680f9e2e17592c10e0bdefc3e7332e0fbfbb72a5a415fc62f0e0a0ac9f0e8d000f7c43f630faf03ebd0fcd43ebe0fafd79c3b790a0802f780b0d02fe70bc942f7206dd03b650bab0bbc2ebe766767503df70bdd6df2596810f9f802dd508107cd81f3c0681420b7c91003eb70fa803f60312079d03b710838684ed341e280b8c8297e0f8b58943ef7003e7f0f7b43f3f0fae42ee80bda41f69142e3c00b8546043e2b0faa43ef50fa8000fad03e7d0f7ac3f3d0fad83eb75e10f1ecd241e711438650bd9c37c3ef40f8abb6e9ca412ae2c1e710eb902f680bda400f7a43f3b0fad03eb50fcb56fc3b710f2d9d801e7076184a973a0450ef91d85d91d8839ad763766765003e790fce42ee27f819398036595810b8a81e20b8d954a043e240fbb800f9d83f360fabc3eb00fca16e83b6c0f2c5cf02f3e0a39c3a29003eac0f9d43de30fcd43eae0fc9c3eb05b90edac1ff2065c83ee82ec0b89ca9d59fa58842410eaf07f8383c0bcf83f72d201e976209056e82f3f7b8003ea80f9c43eab0b09c1e6c0bb9c2ebb079ac3be42800fa9c3e700f6f83f300faa43eaa0fc882bf10b08c3e3e0b0982de10b7c838380bae9fe82c277aa0ef8c1f2b557441b63249a43ea100dca82047f03b600b7b18f070c9ac3dfc0b8c55841e6926dca4e62b0419a6003ea60fa9d6c43b630fb903fb6d2013ad0f58ac1077cc02e10d81075ac19795f5065ec00fa8c1f320e0ad7d04003f280fa843efa0fa8d6b03b3e07f943ebbedca329054e451f1003f2623f0f9dc7cc19770b78c19751bb974e62b06e35d0e810f7c43ebb003f230fbd43e7e0fdcb88043f728e017ed239077a42d37003f200f9e43e7a5a40ecd83c7b07ca98d9c9438220badae365d281edba969043eb5003e740f9d43e3d0f6ac3efd0f9d83e770fbbc3e7a5a10ee903b3357c07cec3f220fbdc2c350f8dc2ee32360ecb81f7c202fa10bcb02beb2a90b9e02bbe0afc03e2b1ea0afb42bf30b6b95fc2dbf0e095f9c2bf40b6e81ef80e0eee9f18ac10afd372798ac100a4321050ea5ca810e0cc2afc5e4752960b043aee0a9c0c69482810bc8c00f8d83da40fbd83e6f0f9c03ee80f9c43e7257a0edf43b2c0f1c41fb30e1d419b14700f0a82fa3083ab40ead41fb20eadc29fb003e6c0fbd43e6e0f9bc3ee70f9c15e43b2b0f1c01fb20e1d03ca70afe41fac0e8fc3e76082a6a0fae02fbf0bfdc2efb003e6d0fb983e2f082bb5 0x42ac3f3e0f9ba0ea5ca810f7e02b36068b41a680699800fcd83ea40fda43b7a0fcf03eebb8d653a042a01de20eb82e3698e810e79c03b69941d65e94b0400fda03f310f9fc3ff10fda83f6b0ff8c3f6c6750f09c28ae068bbb72a1e410fe8fb729d2410f78c3ba61f60f5fc3b710f49840e788ae432a196010e2ac3b4ad43b720eea42c770f6e83fae068ec2db30fcec8b03bb30fbd829e80eae429f00fb8c00fd903e7b0ffb43f660fd9c3fbf1c38aa0fdb81b650e2a7990842410fda83dba0a1c7727992c10ee8838eb1330fcf02f43fa00fcf83bfc0feb83f316f80fc9b5d7992c10e1e43eb60c2cab0fbe038a00e1d43c6eb8d753a042bb90fe803eb60fc9c2bb10f8b42bb0003fba0f3803f240718c00fcf83f270ff9c3f600fd843fb90fd899ac3c6e0eff43d620a29039660f6b83c2a0eea02aec0abcc3c7d4c9203f7e0fca44c0c803f380b90efe1bd040eaecf0f1c03df40f08c3db40abd07903fbd0ac9c2af6068d43c31fe43109043cf70a95318043f310ac842b2d1bd0e8e83a310fc81ec01c43c29066903ab00a6bc00fcec3f240ff903f3d0fcf83fb66680fd8c2aa80a798f943c2e0f3d42c630f3ec3f690fdb81ce7081a310fe983db00fe9c3db10f1b400fce83f2e0fdf402594d41d76e43b0429e90a7c400fc803fe00fce43f3a103ead0fe8c3b7b1e7068b839b30fcb03a350a6e83efb0a78800fcd83eff0f9b43fbf0fce03fb100321030450fdd7b6e9d2410faa83fa00babc3db10ede07903d6d0fbe02eae0f3d039b02fb0e1b03f2c0fbe43da9068d43ea92f606cce97250a81ca5e42b042afb0abf400fcc43efa0fee83f330feb18f83efc1232f30fcac2b03beb6e7083c630f79c3da71b70fec03c240f3c43da60e7fc2af80c38e2073a82b270689d9c43f25003ef90fdf03f2c0fbd03eff0e4dc3eee0fc903f730afb03b3f0e6b000fbe03fb80fea83de50efd06d43fae0abe02a770f0882af70abe82afb0abfc6841a290fdc81a2700831040419760fbb00214c0c10ace400f9dc3f6a27a13f003f2e0b2f83aa81000fca83ef30fcb43fa500cba83043aad0ecc03ec392b0edcc00fca03f290fbc43da20f8fc3fb10fca83f2b0fe8c3f2c0fcb98d43c380ef9c3d2c0a1b839300ecc43b320b8c03ce7242abe1ae0fe9c1c6c00c9844041ca6062d82832063f42b20062e82aa506ca5bdc386d543642b0425908601edca9490402a551010f1803db107de01f6e0efbc2ab10aae03de5063f7b6ea524113a0f6b03f620fbf03eed4c20f4f43da50aaf03a2006bd03e280e5c419e5062e019e1067e800fc843eea62e0a5c43bf40ab9800fc803ee90f8dc3fa90fc883f230fdec3f2462d0eefc3d240a1983db656e56f0e4cc2e295b50b8ac2ba10b8b01ca02690e60ad0f0fc1819d83f2a0f5c039230baa42ab50096427042f310819e50fcecaec3d7c0ba94bb09c03d3a0fbf09c83ef426f2fa0fabc3eef003efe0fb9c3e350fe9c3f200fc843f3c0f898b803ef8079070bc3bb86b4083e740f5ec2ea42eb0f4e43f6a0fbec3ee20fbccbe400f8d03fa60fbfc3f200fde18a83bbc0f4843f3d0fb9c3e280fba0880507ec02fbf0bdd829637300b2a4025d0d41303928b6dca4a0419be73d09eac2bbb7690e1f4296e76b0658c07a30e7d9db5db81962003ef90fb883e300fbf02203d760b9fcb983d340fd943ef60be8000ac983f640faf05082bb86ed0b9dc2fae0fbb43f3a7230fcc02c2a06fbc0083eec0fce5c8838370b0a41bee003ebf0fbe03f719653109043f240fbc83eba0faec3ef0)) (cond (Nat.blt j 35) 0x42ea10e0802ea5baec65a065fb196810e0802f6e07fb76ba5d2810e09839ad003fe46ee07fb838230e6b839ac003fe00ff843fa90fbdc48690ff883fe3120edbb43c7f0f79039e8bada97a04486b06f8c2afa0f2d039b40e5d03dad0f5fc3be40b8f42d6c06fb002e61d412c28e70e4903fe80acf0382f0a7e42ee90a9f428e80bba83dad0a3a460f5ec397906c8838600e3ac2fe80e6e0ff83bef3e10a0a03ffe13c3f416907cbc20bca42ff10f3e81eb70b9f4382107eb82d3e003fa60fbd03fe00bfbc2ffe0e1c03873063b03aa4b4d973a06d0f70ac1973c21b04297e003fa20fbc048620feec3fbc6e60f1e03dbdec97429042af500c97430428ba3ba0a08cdcc3ff70a084eccc803cf30bea030bf8418b20efa03fad3bf06bec2fe00bfdc28ac0bfa42f65ba7ec6b04f942e7512907c9c0120f83fb86e20e0dc2cbd0fde438ae120843f6f0f3c83ff4065f4af800fdf43eeb120f43fb60fedc482f0e6dc3ca00b4f82af00b3982af10a29c3a380fec41ffe0e4b83fa90f1d82b6c0f1e41a270e79c1ffb0ee943cf10ffcc197c2bd003fb30fed03f7c0f8b43eea120f03fb50fed8482e0fee5b803ce30f1c83db70e6ec39710baf438ac4290f5c028640f3b03fb10e3a0b281cf606de83af20b0f43ca63220f5cc3bb8082b200fee90f43fbd0b2ec90f1d4483f003fb20fdec483b0fed0482d6bf0f1c43db618483e0e59839a70a5f03cad0f0b8ed41bb307ff03ff20fdf038f80f3e83e220f1f83cb00f89c3aa00abdbb71082410adec2afb0f1d83bfa0eefb65bb12c10fcb83b240c3f740fe803c7d0fda43f6ad76ec4b043fee003faf0fec03fb40b1a82aa00ef883fa406a902dfc003fad120d83faf120a03fb20c38f306eb81ac1b760f8903ca80f68b71f992c10e4d43bb30f180482f0fdbc3c660ffe03c330fdc01b760eaa83f2d0fcb03c3d120cc00fdd048340feb448266b80f1a83dfb0f1dc29ff0048330feb048250f9817c039a0003fa90fea83f720fb8048320feac48240feb43fae6b60f4b03de40fecc3bef0f1f83e250f8983e270efc03e280076423043b2e120d048290f0e03bf10ecbc3cb90e2b83b3e0ed803c6f0efcc3b6200ca7470403725981ca421090439f32c3b220f8a060f5903bac0f0e448280f1ec3f680f0fe14e90ac10087536043db90babc30f8e43ea70e7d03bb00e2ec39ff0e6dc3f210fda83a60077e43e7007c983b320779c36990a010fac039b70e8bc39b80e8f400fda83fa36ae0eb802b3b0e9fc30f89400fe8048290ffedab4397f0e68039a10eca43b240e7b000fda03eb60ffe9ab03ba60f0cc48220f1d43c390fa943c260fbf43af306d8c3c760fa903e370f09c3e36120983a72120943e2b0ad8000fdf848276ab0f0b43f690b2e0036ea1810ba92a2e1da810aff839e8003f7b0fd903eb2120903f7d0fdf83ff66a80f2ac3fa30aba02a260a8c50943fae0fff43d350fe9c19f10acb01d610da732807b6d952410f8c0036e98010ecc42b330eaf02b350effc2faa0a7fb25790ec100fecb60438e586dc95a0439e406bf83aa106bfc3c6b0edf01dadb87e43b0721f90ec10ec9c3b30003f720fdcc3f3b0faa43ffb0fdd03f750ffb43f760fddc3f7867f0f2883c310f5d828b80e5e82c3c06ddc3bb03230a1e2e6325ec10680ede83d300670a798392f0b7b4386a3e70f4b83bb00f2a83e330fdbc59438a628e0f3d03dac0fdec3dee0eee028b60abfc3ee70f2c03fb10fcf058c3f6b0ec0f9e43c2b727ed765490420aaf4fe83d2a0b1e03f7e065c03fa306be800fdbc3f380ffe03f710ffa99f03c2e0f7c830f8943c340ac943fee0aadc2b290e9b42b3b0f9d43eed0eb8c2ea7 (cond (Nat.blt j 36) 0x14b30e7f02de30baedd0c8424184321090439354b20f7e828670c483a0048e4122d91f848ac4e30faf40120e848231238c483d122d4483f066c92bc3ef00e5c290c842411218439e30f4b12e43c3e0f1800120e048210fdbc48e1122cc3e730fad03eba122a43f29066c12b43f664e206ab80120dc4838120803f6e123804839120e848b2120ec483c7640f59c3cf60a5f43c7406dc0398286c0a50b7a83bb439d9c3dba0f9c83eba06ded8e848610f1f43d2c0facc3eb40fad43c7e0fad838220f2f03bbc068c43bbd1238c48b80f39c3ca00eef83d680ed8839b10a6d43bed0efbc3ca20bd8c3bf10b20ba0b80f0f83ceb122e83d2d0f3c450a9c83eed103b3a0c2bf70ecd42bf10da7618042e000fdb048be120dc48b07620f3d03e390a9cc2c690fcac2c6c2c00fff43f6b122f44836122bdd843cf30f8e048e10f2ec297d0fae02bf40ee882a720b1ac2c680048330fda848bc120d44836122b848387600f3c8293d0e9981fb50a4f82c690b1a82c680b1ac29a20aca829a000543020429a2143b340b1802d7f0a6942122fc2e720a690382b0048ba122b048351c39ac063cc3efe0e0a839a00ffe039a90eb9002994c010bffa98f246c1003f650f3d439b70f2d440fcc839a9063c038270e5f763b1da81fec74290400ffd03f620ee883b260ee843ba50ee90297e0ee9c3f300f4883cb3122c80120a8482b0fd8448b3120b0482d12294482f7370f3a41ac3be22c3bb00a4c039b2122aca0bcc43c310f2f83cb9122b43fed0e1e43ce4082db40baa81da206db839700f2c429340e8f42dac0b68419b90ecb42f3c121e03ba10668c19f70bda43ba4003ff2122c8482b120b048a4120b5cd83ce80f8b4296f0e8c42801a23075b0487706ed419b80ee8080a99020f9e43cf50f1cc2a33004828122c4482b1228c483242d0839b3066843b2b0f2bc39b70e2e03f650e6e439ba00482a0e6c038ab84a743a0448720f2b439eb0eca403b250c10edfc3b2042500e96440403fb2c810ae0e5c83dfb121dd0b40120882ba007b0a4ac0120843fea0fce048aa1208c4824121f0482572e0f3803e250a59c3a2907fa03a230f9c42dab0f1ac29ea078004820120843fe90fcdc48a9120884823121ec482412095cb43cbf0f89029660e8a02b3b0e6d03cf50e7d43dee0f0942e7e1bf070b510098747042b3c0a4fc2928120a42b7d0a2c81efa0a1ac39740a8e81a029220e6a02f780a9e039e63c2fab0e7c880a3c83cfa0eca8397953e0a2d870a2cc20aca4382d0e19c3b250a2dc2cfb003cb80ba982b2a0acaea2dd928153edafec9a076dfb1ac12438380e5b02b29b74ec2b0400b6e83fbc0f2cc28600bae400fcbc3ffb0bff01b3c0bfec2d710e0843863cb54329040150c4c10e2a530e6a038a0142db7121a83cb0ebfc65a042b22daeb54a07ae7f1ac10e6f8383900486d0edd82ffe0bad02fff0e78c2afc2400fca03ff30ffd0ff42f7f0f3b038a406cd400ffc03ff10fee43f270ffc83ff3121ac3ff66fd0f4803caf6f80f6b43db700987430402a5d08107fe439ba0e6a42e6e0bfc81b320bfc438700b59c2ff70e3ec38390bfe039e80e6f03bff243b720bfeaa2e552810bfe839be1039e00eea003b1d8c100ec7670439e60a79840bff038210bff42f790bff828780a1d000ffa83fb30ffb44865082ff90bfe82ffb0e0802ffc0e5f02ffd0e6bc2ffe0bffc2f780e0c800ffac3fec121902aee0bfdc70e79029e40fdba48043f6e12010bfe02ffb0bff42f75003faf0ffa03fe96f3121a42da70e0d429e10f2802fff0e78438260bfe0018841410e5dc5 0x41e760fce42e27341f377e00ad0049a4125d841259c20bac01e750e8cc48e00fdb43d350aa6eb0048661259449305e2123b849620fbe594a506c1100123e448e11268448fa123f848ee122a81f714a40afa8496b852941b04283fb650641124f83e60124b02dd50b8840122f8482c125f848f87aa0094215042ea800932150430fdc43de60b7842de20bca82de3061c81bc1c0492908483e12294493d078b01d019b45b15a5002d4493e0bd81f0bd840123c448ba125e848f3125b1ff83db00fbd42d03eb11248c6124ec4879124f42f3f123b42f601550ba981e6b123942dfc123a048af0a40fcb81f2c764910b06152a46c1cba9109040125d848f0125a048f106ecddac48a05029240b7f849610e5d049261258849630a80bc917803ba0120842eb20049750af242902121fc487e124e02f3a582f3b0048b4125d048ee0ae30487d07d90493e06b883e3c0f8d4710025040c10b7d5eb81f7a0ab124801db006b124cad71d8a810bc81ebd69c1e780048eb0874108041ab50659848b5121dc2ea9c74d91b05ea80122b81b81eaf121d82db50048e5122b4496d1239848ea2c5122e848764703ae06c124dc1abb0f8d43e2e06e0b7bc206d07ab848750b6d00123982123e41bc492b7a70ba940832910b041f697a506c004969124ec492c00da8550430b9d01e39da532190448a30fcc03cf806d6ae003932124a002e19501124943ae8dc76419043e2c6bd1c01258c48bd124d448be7e706e80486d1248028f1124b8486c0feec48b2123cc4930124982e6f0b788392f753c91b042e7bfdc91090401258048ba06f0e4f8ca14c681123e0392b06a901c448ec123fc2de7083e27123f848690bbb4492a124ac492c0eda56a42e7b0ffa80122e01aac4a30f1fc3eb4074e048a2066980121f43feb122dc492f0770f69c3abb0aac9d9724ec10bc982da20bba83fff0e4e9cc41de30eb6528041831123a01aa00f1f82dbd090481b3c515b13570003fe8b8c742a06e3194a8157f5a05686341248c0122bc4937122c048b1124a448b27bb0f5b43eb20710bee41e2d742931b042ea90edbc1df6e9742190765d086410073215042ea10b9883df10d874380439af123c0e9c3dba0fcac2ef50a7e82b6a0f7943df10f2d8212394397d0a8c41cac0048710fefc48ab1248c1ac48ed120b4b065dc4838343cf00f5ec3aaf0b5d82aa60b5dc18802d4c8810b5dc1926060981d6d00b8326040218c8810b86328041a720bbdc2e084201122e55ac2dae076cd4d43c6ffed7429060a990681a8d743a043b6a0a01004927123e448a20b9ff71d0864106d8c48300a2d048f1120bc48f20fe983b300e4f8d00487d121944925121f848a2065ac482c0fdb8380523c3eeb0ec842dab123904872204871120b448e5009853304d92614c8641123b0be82d4c8201069bc2dac0f789cf14e190681a84d91b06a0f646c10b68048ab07bf40120f448e0122fdad02cb00f9d13982e29077b94d9082810f9c90fc2d7efd9641905d0a442c17350fb8e153646c1a64d91b043ff707aa82e730b83208040121b43fa4123d84870121dc2e6c0a5ec20e780392e1219039ba121843ca10b9a048210f81238048e10048f50fff848b6122fc3fb0fed9619040121a83fa1121b0486d7770f5e8d12f00532150418e80eb531804ba402d4c901068d4024c40c1731960b041d2b0c2934121bc019040410b98c2e340a5c83e3c120e03e3b120ec3e630e6dc3ff8122b83fa800482c0b5b82d73122b003ae1501122903e61122b9c981ebb122b1d0b646c1528641a06a1b5d2c1003f7512180486176b0f5b83cfd2071168819b6)))) (cond (Nat.blt j 43) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x44a27062e43e6b0fec05bc3ffc0f9e0806fa81ba50c493e0a094493f127fd0d43ffd0b70719c493607cf81fbdfed4329041d35079c4286816507f9c1bf00e306f901be70b1900125cc4a33126b04a25062dc3e690feb85b449f60fbf83e7707cdc1ca307dc42b2c120cc1f3507cd83c786af00b8524043ae14a010b0526310a044943fa60f1f03ff882a731a043ff8128004a2e16806ca8497b127c039fa07a8449ee0bfd02127e44938127e02a3e0ffd82c048ba0ad125e401269c59c49f90ae80307cbc2b01e24077125e03cb1072c41cb7127e81f71d750ec10049a2128ac49fd1269c1c20fdc9419041b6f0abd03127dc49b3cb76319041f380b0e41f3b00497f0e5dc76319041f390b0dc0125f84966125fc49a30bcc81ef71250bfb81df4122c440ffb5d92506c1dc9641904298496f0fde83f7b00497a1288c497d127d4497f0eb8049a4dc642190524c3f6e072881ca3123fc49ec127b449ee127bc1c790fdd449270048af12884497a125ec49f3125f418a50f8dc3f7c0ee804ec482e7e652a0eab83a6f0e2843b225ef0f5943e3c0f5983ebf00a9436043ebf0f691894283430fcbaec9b04396b06cbc3c7f0ec9428042e3e0ec9418058ec49e80a5f83d641249848750ec74280418280b9882faa0bdc04a2166800dba650449be0bf80496edc93219041a71474126d82fe06390c2f260bf881c3a123dc48b0fdc9619043fba127980125bc4972127a839e40bcc43125e42f6e0bf942eb7dc96109040125b449f6127a049720e9e02eff0ba125fc3f2d0b11278d9802d848a10bcc80125b049351228c49f5125b8496f1279c4bf6bb71e81126c81869064843fe90e9d43e670f6a82fa2143fed125d449b0123c01ff9fed764904493807b901a28124126cc1e30126d41eab126d8fcc1fe3004969125a848a0127c8496b125b049e4125bc18760f8a03f6d12c5c4973d643219042f67f643219043f3d0a9d43e630ffa43a6d126b0e0ef124f480e9123bc49631d4ca586c10baac48240f900b8324041fa00e382a741a060aa58681741960b043ab00049ea1258c49bc061b83e200fd942f380ead04938124d448eb0bcf03dc7b049b4126d40127a4496312292a17592c1124d84933082f3c0bce83d47a849b2126cc01279c492b081c680fcf449b1626120fc493a00493f0ed94380449a40f2125c82ea1328541a040124ec49e3124f0493d1258018670f9a82e62125984968125a83123b049a40ef126b60ca586c10bcd81c63125bc49a10049e1124e8493b126cc18650fb126902fa61229049a30e6b42fa7125b8492c0beb82f28732961b05d4e586c10bccc2fa60b5a049b4125b82e7ab8c752a04496f07cfc2cc49a8070fc497d076ec2de0a94c681004933123f0486a126f04935124d849ae124dc4938061803df20fcdc2a790f60fe8c3a3e0e6989125e03fb5068983faf0f5c96d4a068cc182b0fbcc1c2407ab42e220eacc3aa20b8ee16e50e8185b762a041a7f124ff65d4c641125a01b3a0e6dc2f7f2765cc424130f078f43b1d4a01123cc3b294a015b307cd6971d0e8100492b123d04862126d0492d124b849a6124bc18380f7a83f2f0ee3019fe0fe9c3d6ad976419041a2a060883eea06fec1ea40b7e42e32124e01b34d97321907f50c8641075865d7f52c1124f44960181fa00fca858041b653af00fca75043a7dd975219071dbf52c10e2c81de96c00e5125b82f70125b42f71123db65948641004920123a44837126a44923125ec38c3fa2125f403b72c01122903ff0120b4b0b6a57aad7250a810f7c448eb123b01f01de40faf849301049680a01229829fd125aa0aa4c68182a941a0448f80b4e105e40af0fbec70f9b44965123cc4967 (cond (Nat.blt j 39) 0x1129804a61653d42b0590f50ac17a5120c9dbc1da00e0a40128904ae4128f44ab6128fc19680fbe82ba10097413045122a82fff65d9241065d83128c4492000eca75041ba61c1893071a1dc5dcc0075942cb477219dc12004a360acfc48271298001d9058116f070901fa407efc300496b128d84a370ffc82faf075e02fae00496a12af04a35128d84aae065803ef2120dc3a281c18390fecb380429fd077f01ba8128ad93f2ce81fd65219072ebf66c1cb8d65b041b75128943a7900496412ad8b21cf9d99d81da327b59281fd64109041ba1070e9dd31d7b52c17390ef940128a44ab2128ac4aa4064d83ee8120b41fb207f881f7b0fbd42c43b6f004a28127c44ab1128a84aa3064d43ee7120b07ac48aa120d32765d281060b44a75b3c972a041fa50838750a2a4387407ebc2de0121f41fed121842f280a1881fbf0fbc82a240edb02b8012894493c12ab84a27064c87a0b121802ee1284926126e04a781300a0d8029d4901b3c752a0429c84201065a8487300ed96505ca590681fed6419043ffb0eee950a506c107abb1f655281065fc012a9449fe129dc19290faec4820123ec48f10a0b41fe30049e4124c84a760b6d44123f03ae98e0183a652a0448b00049e1124bc4aa1127e819251bb126ac4a6b123c048ecf1d8a810a0a0283307efc28b40049f6127dc49bf124b44a7f127e049f9129c449fb127f019230fc986e438736f4074e9fe43fb00fecc3fb40fcbc383407dd56843f32061120c44872121cc48740f8f448750e0842db007fa048780fc9c2879129cc4a3b7fc1239c4aa40fcd44a3d082efe07ef02e27644a240f195e0a1bc4a691201210049be124b04a7e127dc19221b80e19880ffd048a5129a03b660e01129a048e8129a448fa06dec3c6300865240428b014282e071c48832941b04282e6ba0eb76280448af124c01c7e071f04a670ec76280448e80049b812499d07ee41fa10bafc1bc1f71123981ba8129941c7b1239c0126dc48681249449f0063ec48a70f9129801ca9122a9d96506c1532941b041ffd122a83f7b0c2d8c820117e072a09123a81ca9122ac49730049b31219049211ad0a095c94037104c1b32c41b0402d8c98116234594e0a08c1bea0b6903b698a01a6d953a04416712296a3654e81328651a0449f90048f9127904a3d063be0a9d468182a651a043f67121dcc994428107f880120e048f51299c49e01278418eb1a10bb981fa40b7bc49ec0f0b46125c44a310e9128c01c7907da5d4e506c14c3cfe6c3cb2b6c752a042a02d884201139862941b05506ef44f0487a0048f01298849bb128d018e60f9e03fbd06af848ad0eb8628042dec0758848a2121840129804a32126ec5e83df40fccc3aab0acfc1dba0049b6125fc4830128fc49b8126e44a31126ec18e30f9d43fba1797c4a24128943f290b59b7250864107ecdacd4903f750fdbc3efd07cd4806aa03df40feac1ca606e126fc48250ac07cbc2ebd1278c2c3e06efc2b7b50c86410ad0a73208041d3d0a1c018ab081f3f0c38220ec882c02cc1c7d078cc39a8071f04a27073983ce0004a3b126d05d44964125b0282b0e69d0ec1c7c0af0e5841be1079e01be20ea004a3a126cc18be17407cf438200ae0b10bbd4306fbc49fd00ba856041ca3078d40128e01b34127e849f83049a31288c1cbd0e6900126b84a37126c049b1128a449b3062ec3e6d0fec85c44830128ac2c049f3124cc4a3c0fbb520bad849bc0b0dc30ebd049b80affc19c1a01f38ba7d64b041cb6072dc4a2012884493f128881f3a0bfec1cad0e08c2ffc0600bff41e2d0a01288c3fa90049ac125d44a35126b849af 0x10f9ac3dc3ebf0a3f039b49874109041ff007e8c3df90fb004ae0127d8a8818b90f69c47b077807fbc3da20f7e03da1125e82935004abe127d44ae012ce4a84193e0e6c43ea5061883e710f6f0392f0f7bc18b8a3b652a06cf194a817f3060d81861fd9420905eb0012ae84abb12a8c49f112d8c4abc12af44b3512b8019e70ffa83f79122f89f439290e3c0293d0e5b81fa007fe81fb00e3b81b6779f07e846f4293406df049a7121dc3bed0e6ac2cf40ffe4d0fb843ea50f2ec3cbc0fafc3f24124e049be0f38c19380f398606bec1e7a5be0f4a83b6d4e010beb42076a019390f4c84970004ab9127bc4b6112cac1caf0f7b030f5e83d7bb5d874a043d7b0b0a01870004ab612cc41ea90f4d83d7a0fad039a9004ab5129f849ec12cf84ab82780fea03cbc0e3d09bc29340e3cc2fa40e3b0186a1299596a10e810e4803e3e068cde908e1d85cb03e6900a742405dc5cb02c9cb42cba144b260fad1db43eb14beb5c872a05d96442c1872d91b041974004aaf12ca82db20f9fc3e720e6883ead004aae12cdc4ab1066ec3eb70fae0486d0e6dc2079a4292d0e3b01d2412be49a03fea12be84a3e137129808c84a61004a76127904b3612abc4b28066e83f6c122c49c018a70e3b090e3ec49b60a8b001d084c10e2a01ff50ab8c18ec122b038ef0e28c4af3122ac1ef80728c2afb06cbc49ae06d981cb312a942a2e0f4c838afba6d94b041af3b3ca62a044653a72b042fab2370b5a88e698b646c1065b0006ba03d6b06ad699764ac1004aa512a984a6e123fc4b2e12a9c4aab268129ec4a370fbcc29650a4804a3812be03a7a0b3988a01c7c06ca04aec122cc1b2f12bbc1a7d0f4ad4e190a8106ba83fee069b03fec5720f5a01aa3a65c92b054e084281853910b041d36065941d3b062aed72a0a81004a7f129a049b612ca04aa112a884afa066b03faf0fcf848a326206dc848fb06dcc48a600dc967043ea9121b0483e122e43ea30e3f01d6f0fa943fe66c49340e69c40e3b4393206cac2a550601005431504483906e887c82ae872a0e3a83fb80a4e44a72125065d0293c0e2ec0129904b24129f44a7e066a08f8019484c117717a065c9dfc1dc3c3c5230790fed828f30838f9125e4497b07d983a6f6440049b0129ec4a7c066983fa90e3d81dbd061f048360075427044841b7e004a60126b84b20129e44a7a12bc84a7b066903f360aef48e841239c3c7a0e085f16e0e8802bb80eba81b7d0ecbd499042810e1129a84a6ed9741090438f4061bc3b449741f3124f04c81be3061f01900129d049ab12bf44a7612bbc4a78066843f330aee88dc3bba129f840e3cc186e0e2cc497314032e8dc1061e41881cfc0a8f84a6c083c2e07c8de881bba075c01be1124e80129d04a750eca84868129a4c129981be80049a8129cc4a740e3b84a81db51219c01269c4a72129cc197d0fe808cecf250a8106d06a00d972505dfc036508413c5125b038ec00b83220438e9d953219044a38061b802550dc1004a69128c84af2129ac4ae4129b4707bec1efc152071e0493012984386406efc025d84c167f590864107ed8483d77a0f0881b72d954219050c00125f1c0f0801da97740e0c9eb9de00129904a65128b4497b12bb44a661299c4abf129a819710fc8c486822712acc3fb70b7d02c01fa833e06f5ef0e38c183e0e28c3d620b4d82f200fac44a3a0bd98193c0a4e5c0be8838b3069161125943eea0e0107cbc1ef50e8e03b2e0e0107bd480a0a41ce0c94d61b041fe30a9420804197d3c1c6f137784a6a0ffb508641583bfa76e76f7a8772004975)) (cond (Nat.blt j 41) 0x450fbbc012ce429680fbb820a5d0416f004b39129bc4bb3069943860076b82ee9079e049ef076bc3efcdc87419043efa004b3712ce03e340a5c43ee91a40f8943e2c0f8983f310fbe83ef80fbe4012cd44b3612bf849af12ef84b3712ec04b3b06988be03f3e0fcfc48f41600e6d0286d064bc3dfd0e5d03a610faa41df20f8cc2e2707be41df3061ec3fa212cac4b8012cd04afd126b84a6b12ef44b3612ebc1a610ffcc49382f7127a819a2129881ec1882ffb121cde0bb0e69e61948641124843f380e6c438e00fce83a3c121edc0e6c8192d0e5c83943c660b5b520f3b83b37079dc3b369654219041fe20aea42ab11cb00c9742043a35064f4412de01ae70a1cbb5fd96c112e00dc75304012cb84af712cc01a3b067b0a0e70e5f90e1d8681128b0486912ad418f9004bb50075426044b27b3c742a044a04a2b12af44b7d069c81aac2e012e542961b04012ec44b2a12e8c1a350ff9c492c0e49028710e3fc4b6f06798306eacaf84a53d92b041fa812ae81df6004baf124944b79124984a2712be838fc0e28c012bb84a3c12eb84b282bb06efc4aaf06ae01a6d12bf42bfd12ab41bbd0acf01bb40e5a41babcad965a0419e6b3ca52a0419e6067a819e7004b2212bac4bab12c904b2512df448bf0eee81ff5284ab512dd43af706e941cf9124c0496c067844801ffa0e5c828632b80f0a04b690a0ec1bbc0b78c1bf3104b6c12be019270a5ec486c0a5f429e2129e4021484c107e065ac3da706be438740b54208041d6c2b0076e819e40649c192a002a7e104afb12a9c1fb106ca44971128840214c0810a29194e442c112bd01be4067841be310012b94a8020f688382c0a88c4b650accc4af3064f049fe2aa12a90ab03920067801b64075073004afb12c944af41bb12bc83bbc0a2844b3e2ab06f8819bf06f85d4b646c1004ba212bec4b7412bf81a260fee048fd2bc06ff84aab127e84b6d0a9e04af50a0e038ee123e449e60e1d81bbb12d881de8128d83bba0bee0aa439630e3b0196326212cac4b6f004af9128bc4ba112be84afb12dcc4afc12bf44afe0689448280e5d41e3c063ec48b507fac48310e4d8297710396026b142bb50ebb41dbe064904aaa12db02b2f0e3e44a2112db83bb92612a8004af712b804a2e12be44afa12dc81a241209cae818f2122dd50d94ac14370efbddb03f7b0f9ec49fa0ffa43dbe065d02fe50a5d439340fb9028260e7a43ebd0c20fbf560fa8038b10fbd03d660bfa8012bd44b7e0fbf83eff120c45f80267278072b419fa004af312af04a2a12df04af512bd84b6e12be01a201208c3fb2123dcad81a23121d8492e07acc49ee075a41e37063d84afd125c43f3a125c838fe0eaf83f780e59849f70a7f42d94820100b652406a6d94a81065b829fb0054202044d4382f12cd8e0fbe0406fd049f0065bc4b631269baff1da810f60e5b5ed8393f128b44abbc75f94b043924004a2312dd44aee2af12cfc2825067d81b6f123e840e5ac18e6066ac1f9106ef41ce37bd124d9e941afd0ea07ff002e1898125d4a442c10eadc9a04b34066b81d7f063d01da4063c4012ba84aeb12bbc9c4393a12afc312287f65086410fb004ab0127f84b622aa124c41a66128981bb8141af806bd5de5ee03e20fed7549048e03daa2640fac82268129b89983b82ff12790a48401279ea35d4e811aa12be80127e8296d0e3ec48680a99449e5073a8012b884ae312aac49f912dac4ae512cf43ee9ba8c76b0428b10f9a8387c0a3f43d300f4c4187f0bed4412cd07b030e3fc2fb1 (cond (Nat.blt j 42) 0x43eb30eefc3f2a120f039f5121c039fb0f19439fa0aaa839f80e3cc012ed81ae1121ccddc4820128e03fe512084482207a8c2e2d0e2d83004c2e06b801d01fe30fee848671309c486d130a0180012ec84b7b12ed04c2d3750730e8c43ee36c3d660f69c48ad0e98c2d7c07fe428fe120b83afd682ef4063f42bfc0a49c3f6a343eb200c6427048130981e3c0e9b43da45c2ea800feda404486a0fb9828290baea8f5d8a810bcd110efdc03fae541063902a72fe94219042d7b85b964a043fbbc964209043cf1004baa063841fb2102eb43018e00bcdc30b69418f80b5e43b362bb19086410f3bc00e9903ebd3ae144b28002a6a1299893ac0bad430faf04b2710013084a062f41fae07ed4b102eb000db974044a6412c94ea82eb3b75ec4b043eb9004ba3edb9419042eab1690fadcaf02d7d1018b8063c02d710ecbbb6dd9241ec64109044971004bfa0eeac2e77ec65319043be6004bf8784bf2078a03120dc3eb30ba9c3a2607eb28ee50a810fac42ea5004bf60eea42ea80a8f83ba70b9cff194c6413a8004b7b06a99a129e84bed775129e039bd12fb8393a0eef048330e8d43a39004c2112fccced9130903f7f120b03a2d12fb0483212fb43fff0fbb42e2017d0fab439aeba5c42b04012dd84b7712cfc4aad12ffc4b7812fc44b7b06a8cce57123e449b112e803fbc121ac49f2127cc49f4127d439a10ed843efc130884bf7120983fbf0fbf43c7c0fbb83f2c0fcb83fe10fcc0fc440e8ac486c0e4dc4bea120c04beb0c39f50849fa0fff43eeb0bcc05ec29f9004aac12ff84b7712fc01aa2120d04979338583e730b6cc3eea0a7a02fa90fff03ea20bea82fad0fac82dad0e6e039bb0e6e8012dd81aa10e7945127e03ffb004b7312cf04aaa12dd84bee3360fbdc3f7a0f5cc3d740a58c3efc183f26123fc3f270fcb83ee80b7ec3ee70bcb43e3bec432190433fd0fcd84a290bce0296d0f984396c0a6b429aeec941090400a3c83e631a50dc953804012dc01a7b3c39bf12d803dba004b6d12db84b3612a904bf612dbc4be812dc81a7a38f903d230e68257725281123bc49a70fdcc4bf812fb43ffc0fc883fb6560112dd449e8127a449ea129bc3d6b0f5b03ef40fc8c0371d9010fc903ef10fcc43efd0e6ec4b3c0f6d8012da44b6a12cc849e312a804bf212dac4b6c12f90cb0a1360fdc03d6a0a4e03ef20f5ac3f6e0a4e83fb31279449e70ecd03d700f5c849eb0fb843db69864219044bb9128a838a90c3efb0f99839b90bbf83e790f8c049fe0f6e02ff4061fc4bbd76a083f3816f0f8ac29be0f8a8012d9c4a7e12f883df10e8e84a750f8803df40f7f8012d984b67129f44be1069cc1ea10fec81e350c4a330fcb43ef50e8e42e990a01004b6512cb44bbf069c4c9c6c16803eb8875941b043e2b32a751a045dc4b7cbac953a04012d804b6112ca44a7712fa44b6212d8c4bbb12d901a6d0fffc49640b2983d68323062902db5060e46a819b0065d44b43ee60e20a4c849e212ef49884ba512b941966128c4d12ebc48b30bbc06b028a40b6dcc0fd9c29300fba43d620fd943eea0fec43eb40e3a8396b123ac293e0bbe83e280a78c183e123e850a5c428f20a5f03db413d0a5e0393a1a607a8048ec13f0a4ec38680fbd61ca506c1127d85d2db21ca8187c953a043eff077a83f3e0fc803f21004b3c12cf44a7312f944bb7069a41dba1bc267074a84baf0f88c40c3864076c82f6d0bbb41e7c0a5cc49f3076cc29740fc802975dc87319043ef00fbf8012ce84b3c0f8e029750fbb45c048e6 0x10e6a04c3d130a81f66104c3f0a4c41f2b13284372e0e01edc761904706ef44c6d004ceb131904cbd131981b6f124844a660b6a04b61068375edca919045e04bb60ba520807b2948641004c3e1309c4ce7132e44c62131d05131a04aaee97641907b65906410f2bc496d131e028bd130d03dab12ec44bb3121d81f3d06bca5e94b05dec2bc01338c4c3c130f44cb5130f8ff43a39e643219044879125a84c750f6a04bae4fb0e5f0397e0e8d84c72130981a41f3a2f5ca5e64b04eda0a950681004cbf130e04c39132c44c3a06d8c48f5128e8fe43dc03fb7181061e5ff3f72e9e41129b438fb0e2804c7012ea837214e010a9d44ba8131cc3fb6ce0112ff40372cc811c48eb0fd9d6b003728c8112ce42b372829260e9fc4084c6f1ee12cbc4c690eabc3a2d0e794b844c2400fc920fd828f250a810eae02896004b64130bc3a7d2be13097fa59524113076d0e5e84bad240130ac4c2d3ee00eda7704d0eaa41a241bc0f4f41f81a764acf5d4a811c4c2312ccaa1724ac10acbc2e150a010f3a03a76131a83a77120d8ae02cf60f5b44b6efe964090590a442c17660e5cc4ba6752c91b04012fb04cac130944c7e06cc048e21289cf984bff0e7e01b2412d803a67ed76219044c6512fe44bfb0faa0ec03a263b2da6e94b04396fb3da62a0698b246c1004bfe12f9c4ca7130804c21131e41b2b122f44a220e6cc2978f653219043dbe10ca1d86811b52ad12fd12f84bf60e7ec4bf8832a91b044c2532e0fa84eacea4012fe84bfd3bd130c0906ed75e94b052e8eb0ad44a3637714f1308c39f84bb12ec0e532960b04ad6a3254e810eca82804012fd44bbe131f84bf7131c01b22122d049f9ba9c76b044c3d06db84beb12ff838ff3250a8bc3962854c91b04012fc84bbb131ec4bf5131b4ed4387c062f44c2b12efcdc0372a0a013a42ae532610b04512cb52c84be482a761a0439ee12f9801d840c112fe0483e0e3e61529c6c10a8a0012fb84ba30e4bcaac39310a89c012ed039ae2fc0f9f80131cc4bec131941af7122a449ee0f7c8eb42ac18b03419ff0a212af84b7c12bac4c3e7e60e6ac4c6d130fc2cb10b2c848a40bf981825060b81e77127c85084aa0068e028ff004be912fac4c6406bd8eb03ee44a80a9f43ee70e294483507ae04bae0bdfbb27f9ac1075cbf99086410f4b4012f984baf12bf44c6f12fa04c6106bccea44969128844bf0120b439f10eec43f3e0f9b050fb8429680fb902fa01fa12bb02a691eb0e9940218c9811fa0aa882942a2112ffc2fa232a651a043ae98a01129e8012be44c6b12f904c3d06bbc48a112798e941a300a3cc4ae60bfdc2ffa0c482e281eb1fdc7549044aae120fc292012fec3a600e49c012f884c3b3a30a10e8c43e350e8fc392e0a3fc39e412ab43fac12e9c3bbb53a210a043a250e4cc3935004bbe12e9c4af51319c4be0130e41aeb121f449e23a107f069d44862204a744350f5d03cb50fdd44961127e43e31131a84c3f07012fa03ba912b894e4842810fcd43e63183fe612ac44abe130c4397e0eb982b3f130c848770bfd43d3b008642204021d09810e3e439fe0c3a2c0e8e839bf0fe9c3bb60e8860f724a810e7fc39b312184012bc04c3406b98482512ce81ea8079904aa60f7b83f680f7f80130cc3f3c06c004bb712e804bb9130c8de818829b5126943fbc0e8d44877143a36083fbe0bbc83be10b2a840fcbc012ed84bb7130fc4bb8130c44bbc06b8c48e606af8de41dc4c2a7b20e5dc4c2b121c018240608c3ff5121904c3a083f2e0a9a82ca90fac4483d0e7d848710e7f03c660e7ec2aab0e7e438f4004bb5130f84bb7130c0de01d82))) (cond (Nat.blt j 46) (cond (Nat.blt j 44) 0x418c1b002ea190106c0fea42fea0fff84829004cad12fec4d6d134fd29c69429f80a7d438f90749438fc0fcc44133e802a18dc10ede0a844cbd0b1984c390608c4bec0f2c02c8ea429b90fe9c2cc1abd0ecc9efc9d43b36137b3d652a055e8012fe04d6a1338c4d3c06fb929068820eb942a20122b44bae0fe943cae060f44d21130dc4ca80f1e0492d1230fdb83f3612fbc3a2f0e38c3a350ec9c3a37004d69133884ce306fb528c6843b3f0ecc4492c104d200db8328044c35103e2e0fec768044bfd132ac3e260eab40132984bf4134e12804ca80ada01839124e43caa07fa04bfc0fe843b51c0de448a90abe10ec39e843d004bf3134dc4ca312ea4486b0e8882bff134e03124e81f67004bf2135904cbd132f84d3606fa11f84904d67134f03f2c134f449b10edc04d3e0f7b82c3d0e3cc40ece83af90ecb03aaa0ebc83c341268849270f8883ef10fa884ca2baec76a0402e9910112e984868004bef134cc5e43abc122903c6f0fd944be60fda038ba0eac43afe0ff004cb7132804b31135804cb9134c81be4125d84abb0faf9e944aa508765080448bb0ecd02b6d0e98c48bd0eefc49fe081b6d52d004d3e132dc4d30132e41be2125d04ab90faf51e05d81aea061079f03fb30ec982ef6062c03df412cdc3b340e6e01aaf0a7b84d260e5f03a61133c439ff130ac2af7133d42904c7f132802944ca15c29a80f7a2cf150a810bbb839f50f7d01b730769510b0cc4a2e203fb1d60100edc77042132b04bbb0aee44caa132a43c2c0a6a5fcc0172132b42c250a7c3b1d0864162b061c81fb1125a831246bcb8fe97a0418f0063b8007420706bb80134a05b81e41874121dc5e94b040371d4010fed7580451329189429e9125904b77101aea0ba530806e37296810b18c046a0e6a4294012ebc2bad131f84c7d0eff2e3b1d6810f0c80132904c6d134b519c5944ce2131e84c3e06aa449250afc42aff0ad904ce37e412fec8842b610fca828c8a5d764a05ee6e35d92810fea002d508811a21802e109814301cff839ee180132804d28132844ca54621600ffdc3b391c4cbd130e41aa40ace9efc4bf60acec39e00f5942bf20afb02c34070b449bb0acf00372948106a9c1aa6fe96219043fa30e7af6a3a5ac1a82c91b06cf6a0a81004d22131ec4cf406e984938129f420bacc40afe01ab8127cc1bf2069dc1862004c7a43b659210a043d300ff904c6b1338c4cb9004cff131e04cf106e8c4935129e82eb00e6dc1ab50efdc4c6d0a5b40133f84c77133c01ba2124d04a794381361238448a612388021d4d0106edc48e20e5d82ba4131a849b0083fec0ecb83bb1077d4187b069c83bfb12bd82eae13394393b06acc39b512fa84c6b0efd44cb4132dc4bf50736f1004cfc131d44cee06e804932129dd0d84d02966783133904af5122c8fa448ae231122b44c6f122ac3af2d653219040133e84c73133b01b7e124c04a75434122b848af0e4e0d0ebc03fa2069aca12f983131b44b660a6c0f99d0a486c112cf439b1122a82be47b007dc43916004c6f133e04c7143222d131a41e7e12de02b760a5943abe1c4c670e09039b2077e43abf0f6d467e5fe65319042a32a3996c1123f83fb28e01a3c752a040133cc477e268123980130c84cf20ef8c39250ef91ea9ea44bea0bd0f6c40133c44c6a1338c4c6c06dd449270b6b90ac1f2e1329048e43bd12a843ab67bb0eadc3f72ce01e975219049900131944c2e133b84c67133804c6906dc84924129a428200e7e829bf201a87f83a3c (cond (Nat.blt j 45) 0x10a6984be3134ec4a24a7db94a06e9fb12c11378048720bce00134f04de5134f84d3f136dc4d61071a53fc2cae0eeec3bf60a5b03af10eeb42ab60f4c44963137a04dbd132dfb25906411ec122c04dbe132f03c6d07b942aba0b9903ea1135942ab0ec64209044884b2f127ac4cba137840137884d3b136d01c66127e04b3d4fc1fa32612ab04960084daa12eec1be8125e01f2007ae849741269448b12f7125cce944971130b83a03bb8004d38134844de1134e84d3b136cc1c65127dc4b3c4fb125d57dc38ee7740afb048360e7d0bfc382512694182ea710ac10e8e43a770adcc3a780c20eed83fc2ab113584ef00136fc4db14f933b0ede83ba5131cccb83ab2004d354f8135acbcc306cbc4e82aaf0076411040136f04dae134dc2134b57b83b00134c84d344f5134a84ac3a750e39c3ba10ee881ebc0e90b8ec4b23062a11b3f9904241004d31133e44baa1319c4db9134c84dab134d04d35134d81c3d4f31f1128944bac12eb44baf0ecec3cfb122d83d2512ec848a8122944da1120b838220e3a84d6c0aeccb0b2a04937244aa376c136bc4bf20bff4d902b610e3f07132984d700ff133ec5134a84d662ee135bd784306ca83ff8b3d762a041fec0adac1fed0afb02af7004ba813194db0cf5fa002618d4107fac0133d41c394ef3310eeacd844d84bea130d04f0fa12fc2af44aa0afa4dac2b68a6c953a0430a7b40133cc4c61136941c374ed0eefc4a2032f0abc83ba90af9ccfc2b661ea00a7620044da50e3905984be0004cf1130fc4db1070d53ac4db4136a43bbd136ac49fe32d130b83ba71641b90af942126c04daf127fc2aed121f02b640abc86e02b63004cf00f2c44c2c0ad8c487b1b70abc42b62004d261349c4cef12e804daf136841c334e91e713590e0afa03bbc12b944ab29875219042af5122b848b90709448790098637043fec0c4db0122e86d448bc122f848e0123844875122f44876121de9add4a810ffc83afd0acf82b3f1b3004ceb130e44dab135f539478dcf84be40acf8cc4cdcda03188420100a83220478002d8c90100c6524044d7a12ab44c2a131d04c2b130a40133f44ce6130d04da6133fc4d78134844d22070a849bc12c853806f84bb306dac3eb30f8cc3df40f3c819c4aa012ce04d271258c4b7912de84b7b0eca03ce8130844b7f125984a2e121d44d6e0fe8c4d39063682be1134ec3bb3076fc20ffec3b6e0f8c03b7c0e8f880b1c40133f04cfd130cc4da5133f84d77134881c294bf1bd125a0412aedc8c4aa81238c3fbe122c048b60efbc5edc8549043fbf131c43ce85428ee1309829bd0ff8c4bea4a3130a6db214e8122a3303600acd429bd23b004d74122b04967124804cef004cf8130bc4d731b9122c04cbf125c84be50b875380448a6122f82c3a0efa80130b44cf8135c52e43ff40ed9c3e350f8a448281209c1af00fef83a37071d439a206ed492e50fe9acf190a811308c3fa200db766042343fae0febc3cb01680e8a83fb10fd8800bfa8036e0c8100db8660402194c0100d8635040133b84c25135dc4d691af062d438c400dcb86044d2d0bf9048a71318c39230fe983ba20fcf6ebb21a81123cc3fb0180130886b041228c03b6e80156edb8e96b042fee074a830fce43fad1a3004ce812ffc4d71133a84d631a9130f82dc4cb212fcdfac1ce70fcf43a360c48ef2280fcd43f38083fac0eeedbe43934004ce812ff83cb40fea82c6a0fea42b3d004ce612ff52a469c48ef132f03bef265 0x41cba129b04bb10bbcc3fb557026e0ecdc4bb00fa983c2d0ac943db10a3c41e390bad83faf0c87648044b7a12f9c2eb60f9a83db50fae43df70f09c3c290f0b429b90f0ac48bd06e98018c8401384caa06bd84ca00b8886137f050b7804d26083b2a0b1a43b7d128fc4a32129940136a84e33136b04dad138941cb7129a44bae56d26b0f3d43bee0abe02af90c2abf138b43b6b129903c6a084a310ede848ad0efe82ca60f1dc0136ac4dac56c0fe8c3dec0f1e03c650f1d82fa40b2903f750e3980138c44daa138d02d780f7ac3c72004e30136a44e22072d04a6612eac3faf06ef03004e2f1388499c4c28067bc0136944e2e1369c4da8138801cb2129904ba95682661278819ba1278c393b0e9b030f0fc20f6e03be912b844ce2065a81bbb0eba04de50f2fc3bf5135c01efa0f1c81e2b004d6d132ec4e2d137fc4da85672650ec8c3e34301c610ebb83137804cfa0eb944d69135f01d370f6b02d61137905cc19ee128f9be04d6f063901de1128078a8386b0f1c41c66141c67183af2004d6c132e84e2c136944dfe1369c1cb0129884ba72640ab8c3eb60efcc4f83ae40ede83ae60e7bc4dbf133e42cf70ede44ce0135a01b680f6ac2d601378c5cbb65886410ef9819ec128f1bd849b60638802e151011250789c38680718ecf694a810718e94b246c10ebb40135f84e27136804da1137e44da2072ac4a3d12e882ee456123f2849a574cf02a6a0a8c02df5126e6ebf25e810f5bc4bff137b819b2103db012ae42a300f1a83084d770a18c4db9066f41c38138063c0dec4dc0135d1d983abf274014f83c35070d44004d631388c4df5135f83af9e976219043ae3136d44d71135cc0135e04caf135e84d7b072954ec3dab12ad01c380a8ac2c7106eb8372d0e010f1903b64b4c962a043be60efb80135d44d78137c14e02c330c3da80ef903c620085426042a270f0fc1ae00a8980135cc4caa137f04d75135d81ca0128c84b775362340fda0d803f6d0b0c43c62127dc2c680f69819b30eac430f0a0cc42a25065d849ae136c818eb0a8985883d650ed80a16b0b0f83c30fec6109040137b08c82dbb0f5f449290f5f81a7e0e1ec2f3f0c3c3a0f0ff6df996c10bcfc2f6b0fdac3dac0f5f83c2d122983bfa008c048290efe02f6a122943f6a0f5f40135b84d6f134dc4df7135c04d71137a44d74071ec4a2d12dc83f7653122f125e84b2b0f8982dff12a9c69403ae9cc10710a4d1e12cec4ba8125c95127c5234c0e2a03f62129a03d770a5f42f370b98049e912fc449ba126ec487e06d9c48e50bf983a6f0a6d03bfe0b1883aab0c29a70b6dc3cf907fe04925ec653290419785710f5e04d76130ac1aa20e1d82f670bcec48261ec0a5d00137d04d6d071e04a2a12dbd4b88b03c2032913584196e126984daa0638c4e849aab3d972a041b3a972c41b0450eea7b12c1182af11600eedc3c37004d67134c04d6a0bcfbfb104241063ec1ca3135c029e2004dee1359d4a0486527e121eae9f652c1d75ec4b043bb113b0eec83c32004deb136f44969137b83bf7004d61137a84d63135904dbc071b84a2012d954901aac082f7f0c48b90afd02bf60b8d02f7c063f43d36137b44de512190483c137902c3d0be904d6b0eea83b32004d60135844d29137a44d621358c4dbb135981c6d127fc4b64523120f83832130d4d9449ad134d82b270aac83baf0e9882b7c0abe44a2c5ab135a8196c004de8135844dba071b049fe12d8c3f67122d02b7f120fc3d340e0b03d69)) (cond (Nat.blt j 48) (cond (Nat.blt j 47) 0x449bc127de9ae50e810e4b00138884deb134e44eab138904e25139f41d2f12b844c26120a9794b8c1d82eb30b50eca83c61138c02cf70afc83c2a12f843844af70ffdf25d4c24112bf02eb10ffdc4ae30a9a84a7d0adf42c312b00087320044e2a00ec745044e350da8328043ea0ca010b99c39270f8ac2feb126d4492366f0e4983ff0a5d762a041e260f0c82a14c2010f3a93a818a40db8528040137e44dfa137884d3013a884dfb137f04e74137f84dff074984ab812ff448215bc2ba06d128944bb60baa82b04b320ec843c380f0dc2c78127a0b06c9449e406beaea310ec1cba8309042b730b09c39af2a60aee84e210adf81af9ba8dc4b044ae2126b838ff0e3f830af98369d8a010aee849fc0e3fc4c740e4803fa912abc4bb50e48838f20e4903ca30e48c2a650e4843c640a8ec0137d04d2b139bd6dcad450b2d9ba03127ec3ff4127e76a3b12c10afc44937124b82ff5004df2136ec4d29139ec4df4139b41cff12ac44bf60ffe96d41982ea312b9c3ca3127f449f70b2bc38fccba8629042fe7004df0136e44d27139ac1cfd5b30b5a02a36127dc3c3f12b943ca10a3d039b5004def136e04d26139e04df1137c84e6a073f04aae12fcd6c8ac018c4bac0a20f9c43af70f0b84967137f43c2d127e0a0fe802cac06aec3af00086424042bb912dcc4084e7a12a884ae412aa02bb6127ec4ca40aff84ce40aed4382c0affc2b790b1c44ba80e6a09f5712aa80137b44db6134904def137c01cfa5b02ae06112ea82803af50f0b03c2b12b884aaf127e160e6949f04b35a85dc4b0449f912a984aa8004deb136d04d22139d04ded073e04aaa12fbd6b9f07e0ebcc3c2a137e44dae136944e77bafdc9a044abf0a8ce5db0cac1fdc32190449f3ba7dc3b044b2f0a5c40137984daf133f44e6f137a04de9139841cf312a944bea5a92a7681e43aee0f09470fde84abbec97539043c7612b803fbb12a9c4ba5382cba0ad842bf50e5f49d02ba80e0f84def0adb0392f0e2d04ab1128b98d84136a04d7f0b0f819e813890021d4801136b98d83cb3b5d762a042aa9004e6b137904e3d073bc4aa112f983fea5a52a3582e730750eba82b7b0f0c43cb10a8c83b26130d04a7c0e3bc38a20e2fc4b360f1c04e2d127d84e220679438eb139943ba875b943a0438f20eff8386b0f5f438a80e2a40137804cf7139a44de21378c4e3b137904de5073b44a7f12f902f265a32a1501cc3e620eba03bff124e04dee139b04e61129d04e631368c4ab6129e930b2d43d6a0ebf83c230b80e5ec4c770e5c58dc2bf00aef84ba0244a67124d4386826f12de839a60e1a42b6000a8631042b6c1c48ad0e8d03bfc0f48830f9e84d3a0dc9618053988004dbf137801cea5a0441c03ae50eff021399029a70e0e91dc2b64004dbe136fc1ce957f401bc3ae40efef1d790ec1129b3f90c86411299c38340ad840139884dbb138d01ce6129e04bbd57c341b03ae10efe04de70ad902ba00ad883c280f0a43bb00c0136e04e61136e84dbb138cd5ecc12dd41ac3bf70efd84a730fd844aa4130bc4de20acd00136dc4e60136e84e32136f15e8b06a0efd8010c85410e0f82b3826626507e902f291803259181065a84dbf0c2b700e1b90dbb1d8c6410ade44e3b004e3c138b84db8ec76419042b6a138e42b77004db40ee87b258c6410f0982a58ca01070882b6a075004d77133944e37136c04e29136cc1cbb129b44bb2571081843e3e0efe02bea0add439e20add18942bac138c84a69136fc3ba2128d44e350acc00136b44dae135d84ce4138d84daf136c04e28136c44db3 0x1131c0487462f0e00ff139e03cab139f02dc1841ca1120cc3b330e9f439fd1348c2c720e89c4d390acbc2c743ad0a0e849ad1050eee96b03c2e16d13ba84ee8004e6c136884ef4139b44e6e13b984e71075e04b7b12ca84c6f121cd8b82fc3f84e770f2a84e7b0b6060072803c654b100a6424043e3316c127e44d370b1c85120c43b310f0c02cec0e9ec2ced0edcceac2838126ac0294c4c1083bb75a90f0ac5a84ee713b94013b8c3b76ba3c91b043b7413b8c0139984e67138bc4d7d13bbc4e68139a44e6c6293270ba129c84c230f912dfc3ca50f2902ce56c4a3d135c44d35135d01afa06fdc28bc131f83c353b3063d41864061c44a37065e84a203b6129a16bc4a65872c91b06db61ca81004e63139904e2c135e84eec139944e6613af84e69075c04b221319d898c902dc4a6f0f612df03b6b0f2884e710b3884a6c12dfc4c223c4cf9072c43d6c0c4eb4133944cbf06abd4ec1d3b129b83b320076321042cff12ea84d380b0b40139844eea1398c4e6413af01d6e12c804c65121a58902d44bfe0f40f2803c7f581c76129f84a7f0eeac8129b04c7c12ea43b28129b820b3f83b620b0b00139804e61138a44ee9139884e6313aec4e64139981d6d12dc188cc842d04bfd0f3139b03c7f139c03c7e543a04e7c136d84ea0138a84e2b104eac139f84dfa12b844da7139fc3c3f23f139a83084e760b3c16803b6b0eeb82ce80b3800139844e626220b312ff03c83c7e0f1f540b3b04e780f0b83c210ecdc3bad13b8c3c32004e276210b20f10f1f579c2c28137dc3b2e004e60075a9880bf82c43c03ebf0ed9449b5483eb213aa04ea013a988f1db250a810f0bc6cc496e0eea9d7650e810eff401388c4d7113b8c4e3c13ad44e3e0759c4af9130f848625fd0ae0ed0ed883c793c1c6f132dc4ba5134f84e760eca82137f43b210adac2c20004e22135c04ee2138ec4e3c5fc2fa0ad12fd83b03c780f1dc4daf139e44d64138904d281359c28af12e804b2c0e0dc4a2712e843c280b1ec4a665b65b50b3904e6f063a03b3107ae16cc2ce607ca29b1d0e819763109056c899d6d60a98c681004dfe132bc4d6c13af84e37138e04eb0075897e0bd82a43a03eb70ecf43c74126b4a42212ea12841b3312fbc712cac4b7d063c02cb6865942b044e730b8132c04cb10b2dc03f250c1132d44da9065cc03fa51c113a8c4d3d079061bb5d790ec10b1b42c62477b6d752a040137e04eb8138c44eaa074f04aee130cd7c8bc040c2bf6061ae1aa50a81139fc2ceb132c01d26004df6138bc1d3a5f00a10e00ecd43c6c138ec2c690aefc2cea0a6dc0138b04eb5138b84ea7138c01d3912bac4c300bdc97bcbb42802fc3b340f1ac4e3a0738c2e6112ac14138983ce22c40c4a35128d84e6287ba83a043a82a640a9d00138a84e2b13acc4e2c138b44ea55ed2eb07e12f9c2f43c690f1a07126c04a3113ad849e0120a84a2f126d049e2127903004d6007d0bc12781a8029aa004e28138a44d3f13ac44e2a138ac4ea3074d57acba41f02ec3b300f19c1cc2c380b09829680a1f82caa0e8e439b9121f1ac02cab132fc2c3912785ac4496c125b438b02b80aea8adc1ff612f8848ef0c2c3f0b1802c61ec873190449bb127900138982c35ec874190449b9127880138904ded134ec4e261389c1d315e72e50780b70ecb03c630e4fc4af90f2d43ffa12b993067b44a290eec43bfe0ec942c342b30b9b83b24) (cond (Nat.blt j 49) 0x43cad6375ee13ae03bfc0eee42d2e0b4d8013ab44f3613abc4eb013ca04eb1076e84b6c132c42ff3122d59c0db84844c6a1600eed43cec0f3ac2881ce2644ab61c4d63073ec3db6184d2f13bf81d04ce80edd04df913be02ba913b8c3cfc13b982060d44e7813bb44e23133984aed0e4c09a01a202750f40efc43b2213adc19390b2d83bbf5a20eff82cb5004eac13cd44eae13abc4f2713ac01db912dac4cb066f36d120131a44fc3bb40f3ac3cea604ab5184d62073e83db5144d2e13bf41cc4c6c13bd44e791ee5680ae8c2b7962a0eef89a819ed13ad82bfbe965219049cfb7184241139f84aea6ff00c9613044ee55742222b957657e004f3113aa84eab13c8c1db512d9c4cac66b3690fc131944ec3bb00f39c4eb60f3982134f84a7512b9c1af45a012b8c3b770eae84ee313c98013a9c4e70136f84f3013aa44eaa13c884eac076d04b66132ad9a8da03ec4c6413a0eebc3ce613ad43c83ce507c4744c4ab0131982cb712fe81cc1ba50087622042d7b13180392f0a2a43be40b0983ce917e084ef706ba81d34134a02e2807de44d2212b950d95f828b00b1b04c660a5dc4ae113ac02c2d0b0dd3cc3ff5139813d8013a944ea613cb84ea713aa04f2013aac1db212ed59a03e44e03bad13ac43ce413acc4eb507a444ae206385d904f244e94b40b0dc9b44ebb0b0d84eaf0b0b04b710e8e8e131944ce0084e680b0c049730efa56b43c6b139a8013a904f2d13a984ea713bfc4ea8076c44b636673650f81370eeb03ce313ac81e50142fae103125c82b6a0b0bc4e3e13b8c20e9b43ac392713b804dfa13b884e6e1c38828bd76d0e4f4013cb019f3066dd6ec3bb5004ea313a904ea80f6135396b16a82cfb139d84bf613bb4013ca84ea313a901dae6643620f51340eea43ce0076060a44e6c0e9a84ee10e8137dc3924004ea013ca44efb13a90d843d04cdceddb44ee0139a84e6b103939632940b05d9ea3258e81139c84ebc13ba44b6b004e6613c984e7f13a801daa66033e0f11300ee943cbc13aac90bffc40c496b0b0a04e3713af2e9ff92c17650e3004e7c139f44ea1076a18f83bc4b83ba313aa470b2b169568c1ba00b3d04e6f4f5139cd3cc49702ab5f94f6004e7b139f04ea00769d8f43b84b43ba213aa0613af6e35d8a810b713b917dc2b3f0b2a968c1b7e0b3c93cc28e4125b8aa53d00139844daf13c844e7a13bcc4e7c076958ecce43b04ac3ba013a984cf50b1d84eb40e8a42c3e126e44d2f064c84d380b7e8496d0e8ccaa04b327654f3eda6549044eb75f5b8da62a040139d44e76138f84dac13bf84e77139e04ef0076898e0cd83a44c321280fbdc3b7d0f2d049ed0f2cc1a91884a7c121d82c64127f84877129e849ff0b1983b65123ec4cf1133c84937133dc49fc13b983bb60eae51d0029d080100a43250420b28d2fc18af0a6cc3a2d1239c2cf60b2900139c84e73138ec4da913bec4e74139d44eed139e01d7f12cc44c766353330e6129f84c2f12512eac3cb10f2c02cf1067134a01ce0128f44d761298481c4a69138f04d7d138f84d611368028e83bf12d943c610f2a450f3942b3862c064841c270fdc768042df1dc8f94b04187b129844a2a3e0129c83bbe129bccb5d872a040139b84da513ba43c290adf848be0f584187fedc8749040139b44da313bd44e6e139bc4ee7139c81d7912df04b2b 0x1004eb9137c04f6213aec4ebc13cd01de612de04cbd123859f0de84b44c7616c0f3e03cf70ae073b81944ae24c4d6f0749c3de2484d3b13ca82804c79133d03ba01c3ca80f2d850eff04e2f13be44ea410213c943f2e13c903c7b13c884ead0f09c2fe70f1f83cb80ae984ee30efbc3bea004eb813ae44ea113d844eba13aec4f3313af04ebe077944b77132f048e067b37912c12b904c7516b12fc43cf70f3d82d370ad073b41904ae112fd12135b81d260f7851134e84b2113ca41fc4ae3131e04cf3130803b7f12b9460f29c3cb5103bfb13bd04e2e13a88343f079139c82d3113bd84ef70b4f04b39137fd9e43cb713b883be3ed76419041e83c790f0943c7a0b4dc3e610b4fc3be113bb42d64004eb613cfc4eb813ae44f310778c4b75132e848be67937712a131cc5a43f380f3d43cf40ab073ac1884abf404d6c074903dbf3c4d3813c9c1f44cf10edf440f2943cb3975e94b043bf8138ac4e7f13a843d240adec2bb10adf2d7258a8113c804e6f072139b83cb30f213bcc4ebe12b8c013acc4f3c13ad44eb613cb84eb7077804b72132dc2ff9122ed9d8dd049c4c701660eeec3cf213b843cf10a8073a1f12af04c72344d69074843dbc12ddcc134d44f2407a133b83b7a13bac3b671c4eff068d02d2c064f030ade59b44ea1139fc1a23139f44e29133b3a5cc8641068942aeb13bc04ee813bac013ac44eb2139e84f3a13acc4eb413cb04eb513adc1dbe12f844b70132d448b967437212512af45904bea13af43cf013b842d300a607399d12ae84bed0f6e4b1359c1cff0f6e8a134cc4f2207812af04cec12fe43b78852961b049ac3bf30ebf04eec138980372150113bb44e7900dcb50044b2f13b9c4df5139f19bc4ee4))))))

theorem ok : empty (outer blk 50 620 51 0 start).last = true := by decide +kernel

end CC8

namespace W93Bridge
abbrev Point := Fin 16
abbrev Coloring := Point → Point → Point → Bool
abbrev Packet := CC8.Packet
def Outcome (g : Coloring) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    g a b c = true ∧ g b c d = true ∧ g c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false)


private abbrev On (g : Coloring) (t : Bool) (s : Finset Point) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z → g x y z = t

private theorem spread {g : Coloring} (hp : Packet g) {t : Bool} {a b c d : Point}
    (ab : a < b) (bc : b < c) (cd : c < d)
    (left : g a b c = t) (right : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
  · exact ⟨h.symm.trans left, k.symm.trans (h.symm.trans left)⟩
  · exact ⟨h.symm.trans left, k.trans right⟩
  · exact ⟨h.trans (k.trans right), k.trans right⟩

private theorem card3 {a b c : Point} (ab : a < b) (bc : b < c) :
    ({a, b, c} : Finset Point).card = 3 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne]

set_option maxHeartbeats 1200000 in
private theorem on3 {g : Coloring} {t : Bool} {a b c : Point}
    (ab : a < b) (bc : b < c)
    (sabc : g a b c = t) : On g t ({a, b, c} : Finset Point) := by
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ncc : ¬ c < c := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> first | assumption | contradiction

private theorem card4 {a b c d : Point} (ab : a < b) (bc : b < c) (cd : c < d) :
    ({a, b, c, d} : Finset Point).card = 4 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne, ((ab.trans bc).trans cd).ne, (bc.trans cd).ne, cd.ne]

set_option maxHeartbeats 1200000 in
private theorem on4 {g : Coloring} (hp : Packet g) {t : Bool} {a b c d : Point}
    (ab : a < b) (bc : b < c) (cd : c < d)
    (sabc : g a b c = t)
    (sbcd : g b c d = t) : On g t ({a, b, c, d} : Finset Point) := by
  obtain ⟨sabd, sacd⟩ := spread hp ab bc cd sabc sbcd
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nda : ¬ d < a := not_lt_of_ge ((ab.trans bc).trans cd).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ndb : ¬ d < b := not_lt_of_ge (bc.trans cd).le
  have ncc : ¬ c < c := lt_irrefl _
  have ndc : ¬ d < c := not_lt_of_ge cd.le
  have ndd : ¬ d < d := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;> first | assumption | contradiction

private theorem card5 {a b c d e : Point} (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) :
    ({a, b, c, d, e} : Finset Point).card = 5 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne, ((ab.trans bc).trans cd).ne, (bc.trans cd).ne, cd.ne, (((ab.trans bc).trans cd).trans de).ne, ((bc.trans cd).trans de).ne, (cd.trans de).ne, de.ne]

set_option maxHeartbeats 1200000 in
private theorem on5 {g : Coloring} (hp : Packet g) {t : Bool} {a b c d e : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (sabc : g a b c = t)
    (sbcd : g b c d = t)
    (scde : g c d e = t) : On g t ({a, b, c, d, e} : Finset Point) := by
  obtain ⟨sabd, sacd⟩ := spread hp ab bc cd sabc sbcd
  obtain ⟨sbce, sbde⟩ := spread hp bc cd de sbcd scde
  obtain ⟨sabe, sace⟩ := spread hp ab bc (cd.trans de) sabc sbce
  have sade := (spread hp (ab.trans bc) cd de sacd scde).2
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nda : ¬ d < a := not_lt_of_ge ((ab.trans bc).trans cd).le
  have nea : ¬ e < a := not_lt_of_ge (((ab.trans bc).trans cd).trans de).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ndb : ¬ d < b := not_lt_of_ge (bc.trans cd).le
  have neb : ¬ e < b := not_lt_of_ge ((bc.trans cd).trans de).le
  have ncc : ¬ c < c := lt_irrefl _
  have ndc : ¬ d < c := not_lt_of_ge cd.le
  have nec : ¬ e < c := not_lt_of_ge (cd.trans de).le
  have ndd : ¬ d < d := lt_irrefl _
  have ned : ¬ e < d := not_lt_of_ge de.le
  have nee : ¬ e < e := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | assumption | contradiction

private theorem card6 {a b c d e f : Point} (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f) :
    ({a, b, c, d, e, f} : Finset Point).card = 6 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne, ((ab.trans bc).trans cd).ne, (bc.trans cd).ne, cd.ne, (((ab.trans bc).trans cd).trans de).ne, ((bc.trans cd).trans de).ne, (cd.trans de).ne, de.ne, ((((ab.trans bc).trans cd).trans de).trans ef).ne, (((bc.trans cd).trans de).trans ef).ne, ((cd.trans de).trans ef).ne, (de.trans ef).ne, ef.ne]

set_option maxHeartbeats 1200000 in
private theorem on6 {g : Coloring} (hp : Packet g) {t : Bool} {a b c d e f : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (sabc : g a b c = t)
    (sbcd : g b c d = t)
    (scde : g c d e = t)
    (sdef : g d e f = t) : On g t ({a, b, c, d, e, f} : Finset Point) := by
  obtain ⟨sabd, sacd⟩ := spread hp ab bc cd sabc sbcd
  obtain ⟨sbce, sbde⟩ := spread hp bc cd de sbcd scde
  obtain ⟨scdf, scef⟩ := spread hp cd de ef scde sdef
  obtain ⟨sabe, sace⟩ := spread hp ab bc (cd.trans de) sabc sbce
  have sade := (spread hp (ab.trans bc) cd de sacd scde).2
  obtain ⟨sbcf, sbdf⟩ := spread hp bc cd (de.trans ef) sbcd scdf
  have sbef := (spread hp (bc.trans cd) de ef sbde sdef).2
  obtain ⟨sabf, sacf⟩ := spread hp ab bc ((cd.trans de).trans ef) sabc sbcf
  have sadf := (spread hp (ab.trans bc) cd (de.trans ef) sacd scdf).2
  have saef := (spread hp ((ab.trans bc).trans cd) de ef sade sdef).2
  have naa : ¬ a < a := lt_irrefl _
  have nba : ¬ b < a := not_lt_of_ge ab.le
  have nca : ¬ c < a := not_lt_of_ge (ab.trans bc).le
  have nda : ¬ d < a := not_lt_of_ge ((ab.trans bc).trans cd).le
  have nea : ¬ e < a := not_lt_of_ge (((ab.trans bc).trans cd).trans de).le
  have nfa : ¬ f < a := not_lt_of_ge ((((ab.trans bc).trans cd).trans de).trans ef).le
  have nbb : ¬ b < b := lt_irrefl _
  have ncb : ¬ c < b := not_lt_of_ge bc.le
  have ndb : ¬ d < b := not_lt_of_ge (bc.trans cd).le
  have neb : ¬ e < b := not_lt_of_ge ((bc.trans cd).trans de).le
  have nfb : ¬ f < b := not_lt_of_ge (((bc.trans cd).trans de).trans ef).le
  have ncc : ¬ c < c := lt_irrefl _
  have ndc : ¬ d < c := not_lt_of_ge cd.le
  have nec : ¬ e < c := not_lt_of_ge (cd.trans de).le
  have nfc : ¬ f < c := not_lt_of_ge ((cd.trans de).trans ef).le
  have ndd : ¬ d < d := lt_irrefl _
  have ned : ¬ e < d := not_lt_of_ge de.le
  have nfd : ¬ f < d := not_lt_of_ge (de.trans ef).le
  have nee : ¬ e < e := lt_irrefl _
  have nfe : ¬ f < e := not_lt_of_ge ef.le
  have nff : ¬ f < f := lt_irrefl _
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | contradiction

def GeometricAlternative (g : Coloring) : Prop :=
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  mono true 5 ∨ mono false 6 ∨ joined 4 4 ∨ joined 5 3

theorem geometricAlternative {g : Coloring} (hp : Packet g) (hx : Outcome g) : GeometricAlternative g := by
  dsimp only [GeometricAlternative]
  rcases hx with h | h | h | h
  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,s1,s2,s3⟩ := h
    exact Or.inl ⟨{a,b,c,d,e}, card5 ab bc cd de,
      on5 hp ab bc cd de s1 s2 s3⟩
  · obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,s1,s2,s3,s4⟩ := h
    exact Or.inr (Or.inl ⟨{a,b,c,d,e,f}, card6 ab bc cd de ef,
      on6 hp ab bc cd de ef s1 s2 s3 s4⟩)
  · obtain ⟨a,b,x,y,u,v,ax,xy,yb,au,uv,vb,haxy,hxyb,hauv,huvb⟩ := h
    apply Or.inr
    apply Or.inr
    apply Or.inl
    refine ⟨a,b,{a,u,v,b},{a,x,y,b},ax.trans (xy.trans yb),
      by simp, by simp, by simp, by simp, ?_, ?_, ?_, card4 au uv vb, card4 ax xy yb⟩
    · intro q hq
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> constructor <;>
        first | exact le_rfl | exact (ax.trans (xy.trans yb)).le | exact au.le | exact (uv.trans vb).le | exact (au.trans uv).le | exact vb.le | exact ax.le | exact (xy.trans yb).le | exact (ax.trans xy).le | exact yb.le
    · intro i hi j hj k hk ij jk _
      exact on4 hp au uv vb hauv huvb i hi j hj k hk ij jk
    · intro i hi j hj k hk ij jk _
      exact on4 hp ax xy yb haxy hxyb i hi j hj k hk ij jk
  · obtain ⟨a,b,x,u,v,w,ax,xb,au,uv,vw,wb,haxb,hauv,huvw,hvwb⟩ := h
    apply Or.inr
    apply Or.inr
    apply Or.inr
    refine ⟨a,b,{a,u,v,w,b},{a,x,b},ax.trans xb,
      by simp, by simp, by simp, by simp, ?_, ?_, ?_, card5 au uv vw wb, card3 ax xb⟩
    · intro q hq
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> constructor <;>
        first | exact le_rfl | exact (ax.trans xb).le | exact au.le | exact (uv.trans (vw.trans wb)).le | exact (au.trans uv).le | exact (vw.trans wb).le | exact (au.trans (uv.trans vw)).le | exact wb.le | exact ax.le | exact xb.le
    · intro i hi j hj k hk ij jk _
      exact on5 hp au uv vw wb hauv huvw hvwb i hi j hj k hk ij jk
    · intro i hi j hj k hk ij jk _
      exact on3 ax xb haxb i hi j hj k hk ij jk

end W93Bridge

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H3_R2_H1_R1.H1 := by
  intro g
  dsimp only
  intro hp hm5 _hm5f hm6 x0 x1 x2 x3
  have hout : W93Bridge.Outcome g := Classical.byContradiction fun hc => by
    refine CC8.refute (g := g) ?_ CC8.blk 50 620 51 CC8.ok
    apply CC8.premise_sat (g := g) hp
    · intro r hr
      have v564 : CC8.value g 564 = g 2 3 4 := CC8.value_turn g 2 3 4
      have v1110 : CC8.value g 1110 = g 4 5 6 := CC8.value_turn g 4 5 6
      have v1401 : CC8.value g 1401 = g 5 7 9 := CC8.value_turn g 5 7 9
      have v1656 : CC8.value g 1656 = g 6 7 8 := CC8.value_turn g 6 7 8
      have v1657 : CC8.value g 1657 = g 6 7 9 := CC8.value_turn g 6 7 9
      have v1673 : CC8.value g 1673 = g 6 8 9 := CC8.value_turn g 6 8 9
      have v1929 : CC8.value g 1929 = g 7 8 9 := CC8.value_turn g 7 8 9
      have v1963 : CC8.value g 1963 = g 7 10 11 := CC8.value_turn g 7 10 11
      have v2748 : CC8.value g 2748 = g 10 11 12 := CC8.value_turn g 10 11 12
      simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · have hx := x0.1
        revert hx
        simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1656]
        cases g 6 7 8 <;> decide
      · have hx := x0.2.1
        revert hx
        simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1929]
        cases g 7 8 9 <;> decide
      · have hx := x0.2.2.1
        revert hx
        simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1657]
        cases g 6 7 9 <;> decide
      · have hx := x0.2.2.2.1
        revert hx
        simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1673]
        cases g 6 8 9 <;> decide
      · have hx := x0.2.2.2.2
        revert hx
        simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1110]
        cases g 4 5 6 <;> decide
      · have hx := x1.1
        revert hx
        simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1963]
        cases g 7 10 11 <;> decide
      · have hx := x1.2
        revert hx
        simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1401]
        cases g 5 7 9 <;> decide
      · revert x2
        simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v564]
        cases g 2 3 4 <;> decide
      · revert x3
        simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v2748]
        cases g 10 11 12 <;> decide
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
  rcases W93Bridge.geometricAlternative hp hout with h | h | h | h
  · exact absurd h hm5
  · exact absurd h hm6
  · exact Or.inl h
  · exact Or.inr h
