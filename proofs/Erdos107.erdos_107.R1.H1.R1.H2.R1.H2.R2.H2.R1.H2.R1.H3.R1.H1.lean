import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1: CC8 linear-resolution certificate + geometric bridge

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
  [[(1656,true)],[(1929,true)],[(1383,false)],[(2202,false)],[(564,true)],[(3021,true)],[(1111,true)],[(2219,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x46f06c86cc6d06d43b3f28c864100ca323043c7b70c86410ee0ec006dc6e04fc6b86bc6e46c06c46a42b02d3728c86411621bb0ad006d46d86b06b46dc6b86bc69c3981f41fc2801e8288028c85410a31b9006cc6d04ec6a86ac6d46b04a43c06b46942b43901b81e81a4407907d00dcb92041f81abb7294e41006c06c44f84e069c6a05e46c86a570ed1aa0f91a20aa0e1cba7539042a81a8019509810750652108065ae9d28106107f0b20a82438838147120bf0b90dc5428045c42f55a74c31b0440986218043b21a950a815130069c6a05f85c02ac2b02c02d426188201627410a0401a41a513217b17c17d2c5f84cc021d4cc10b496b754a042902e8fdb875390402ea144100b8762065ae9528107cfca543906df729681005ec5f04a448c5c85cc1fc5d01d50ca011740e30ab06d0ae87dca5a0490ac76a542a042aa94b0c6c1cba5439041f65ae94a810b8001dbfb614e4100db85304017117216816916a16b16306b06c06d0a50a40a3542c31b05d0a8c6c187dc54a04261d0a01005b05b43d058dd16e0a978025951010680f77ee5b152c1b96ca5b05fdc5421904037295410059859c3b84f44f85a04fc5804e0029d4d4107600ca731044c1909cc6c11200be00c73130470977d90ee005845884e04e44a858c4e81f84ec261952011320700710a50fd4c1984981cea1908641069865dc3b043b619201075004f04f43902c83fb72e011491c013a13b131132123784cc2c04d04b01af6a1d4e4112600964240428c1ec8443fb6e6010feda8806e772a281eda753907b728c641b9da76a059004c44c82e44a04a40261d881504a44a848802e5d9017c1802ec3b72a201cb9753907729d4e41097542806e729da8107747728c4241004a04a42d83fc4804844883e8029d4cc100ca531042dbfb714e41fedca390475935c3b6dda015e19370ec100b876005700db8630403b6e101003f83fc3d43d8261d8a010f60f70ef3989d506810dca86805d8a8c6c1864a31b0618a8c6c10be123fca753904f343b618a012a1b715281fedc309055070c2c1003c83cc3a43a83ac3b2a1d4c641ca87539040328c4c1fedc319061d770ec1b75dc3b043b61da010b7542807b7f2a2815bf28c42410039c3a02f82fc3a43803843b02cc2b418bf728c641003943981b42f02f439c2f801d950410be34e964ba3b0419036d95201005421106a1d4864196b752a04258842011992dd4a81426531a04372d9201b65ca3b0400b90610b10b20dcba8804032e8cc109642080436d90a01425310a06d9328ec1a87310904372d8a0162b731a058ae8c681db7ea3b07fa8c4241002b02b428c2902942e61da010a5db9ea8b076fb2a28100eca5307fb28c641875a31b0550a8c6c1429751a06e72952810db94280400a10a207807907a07b0db75480592dc868164b751a076dfa8ac1875a21b07fa884241001e8000017c10dc876806e721da81edcfa8b043b72e601001d01d4000013c106a06b06c06d00a8755042590ca010064324065ae15281064210806a1508641001b01b418c190261d8e01064065632750b04c9944281875a10b06d97286c1feca10904006506670e0677c9a76421907e94c8241403b590a01c87fa5b0619314ec1edfc86a04079f5561c1817610764a53b0619294ec10dca768048fca7519046019690440261d9016914bea1d4641fa8643905909d46c109864280404d428b30dfa8750906a1fd4ec138f0104472092802a1d4c1fca75090729fd4ec1282e9cca0100b3000001bc1000007f042ea1da010987548072a1d4241a87c53b04c85d42c10987328040000000f04000007c10987648050854c2c1096421805d928cac100ca32507f28c8241fca210905054c8281764a21b0425904201 (cond (Nat.blt j 2) 0x12a5bb552810a70abfed510904db09873d51b042b0036c36d0b72fa3633643352703651f33660ae33e0af138584e580b41ef644ec9f89fc836a06b3ee9f70ec11600e317f1e016217b135873dc1b06e97706c1a7dc54a069d370ec10eb0a31e2c5431090429403653662f32ed33c33d33e33f2ae337481f6a1d08641ca74219040261d1011b70984328072e9d46411710631270651610e946c148033e33f327262404c45b4495f873c51b068c7142c10e007b1b700ceccf0298ba4b8ccc8cccc90261d860123e2f033333407c2a332c17307d1740f9126a964219040190c8010b7005432004014c8541123ca54219041f46e0190c820112317b00fca55044a2ddb14ec12306801d88441fca721905600ca315049a0190c42012c036a1c4126300db871043b69ca01fed8519065ae1d281feda51905d0e146c10ab007432204684c901961ce946c100c90c94becbf0bb48a0bf4bf8bd8bad6fed875904532100a8733043d7f29cc64113006000ca511045ec29002a72f726830c9d4428186dc73a072e9442412270a0000294c4412c02f92fa2a72a12f12e22621322c5c48f21a90ca8196ba32a06e9314ec10f596ba42a07f1cc8641fca4219061a9cca8100ca745043d859802f02f127e2e72e82b91f42e917700fca75041ce58a8c6c11690ed9628040190808196dc74a07f1d0824117e00743200402a1d041874a53b04b9729fd52c1627431a061ce8c6c1f5431090589cc428100b84b88c26f2b82b92e32ba0d9876804ae802ea614126e0f800ba962043d4210842012700f80b42108049b591d4ca810b7076141bd92614e81964a53b06637296810a500adcae000000fc126423e2ad2ae27f26c2b82af22c2b02a80ef00ca98504032a4d012650053213047d06c03f83b72d2010edcb88048f40294c8c100a932304ad2e72a1a8100ca534049c869059c3c3f729d641dca75190403729cc1dc532190591d48281632751b0591d44281feda75906e5b14ec1b94c53b042618ca01dca5109040258c981b86c53b047883ae19201862a51b06d3218a811f29ff56c1fd5321906a1b54ec1c86d53b048ebfdc8a045009d89dc9b49b89bc7b09c09a03f2a1201ebfca8a043fae5201b9eca8a06e7b6a281ca7ed5b06a1354ac1fed520904026d26e1fb26426f1e32670a61fe1601390dca848045c803b6e5010a70ed964804223022e26f5c2c43c8688680026926a1f71f126026123226b2622631b223b1f80a20a300ca83404032a0d811f8a8532190403214d0100c875107fb71d64100cba7704eca76439072dd90a41344f889428c29020a72c5e05d8023f2601ed2362372382392316cb30d39d69e872a31b04188261c820107ba72c10b069cb142c106bfedc509069cb706c1badc53a043b69da0130e008d88dc7908b48b88e08bc8c08a1200ca75507294c864194ba53a04036e94c1a32c51b041801881903ae9da0106522e94b732a041961f714e81a32c10b07f14c864173aebf16c1edafc5b068cb706c10feb76806dfb68e810089889c6d06b87f87bc5bc0250c90100a83230652e8ca81badc73a04e3d01802618d8141100ba73604260c8201b7dc53a052007f47f86947d07d47d87dc5987bce0f932e9f14ec11e129cca81007ec6887c47d00372e081b87dc5b043d07b87c53b05ccb146c11f4007d47d85f47b07b47dc7b87bc4f879ee8f146c1ba3dc1b07fb714641fedc10906e9f716c196dc53a0652e9ce81532c10b0729cc8641647320a0401ea1eb1781721e11e21b31ec1e31601271e41330ab1bc17900a86510410c842010edba88043843e190e2545e8250842014900b90b20ec0e20edb94806e9b716c194ba72a049875a32b0479e1928cac194b752a0402e9d8011a50986408042f191c842810f2a72c31b043bc01bb 0x42bdd0a946c187dca4a04b8c042e42f332335762a51b043948f5ccb042c126042a0ef010ad0b0ee5088cbd0b5094990ca053bb3762f478fbcdb8c981a81b8cf821f817c2b3272361363010a90ac1941990a25f72968106210d84cfc1b4af451870e0239010a10a4ed8ffd080fc4cb10a9084df9088fe89848fc7885a01e4c94ec4bd0cb89907d0f009764104edda181885b5094fd0dc8bc0fb0da8c881981a8183294c424133933e33c06a2ba427530a0509cc4281a53c10b042e88cc04224233aa3f93fa3eb3b84243fb3fc36b3f43281ee1ef3e73e52653ef33a3ee3382e60e3875c51b061d71c6c1875dc1b048b88bc031c40c10c8c98c9c42c10a217c00ff0ff4ea8ff8250c820123122e23000fe8fec00000bc13a73f03f12ea0987608042fcbf0eb8fe8fc41a0fc8fa88c48c84e0790d76a432a04029d8d4100a76450729d88641a76c31b069db14ec1a76c10b07f29d96412250ae33332322032806728fb8a901a8c98d1bd1e5503f21f694e811e60974328041aa5fb6928100fb0fb44dcde8f8cf90ed4f94d889ccf984b8ef84bc89888c6984b1d2e93752b81a12f206c1a21aa1b80b46c627026f1bb00dba550432635150bffeda539046d003e93ea3e03e13b22ed3e23e33bb1b510f9c3a03a48fca53190520ee26332112700f9cfa0dd4dbcef8efcae0ec0bacf81726e3302211fe1a112760b90dc0bb401d4c881097532804f8c390bf5c2fb0fe9768065fb6d6813189d4c681103714ca012bc0a41e61a82c3f88d88f29d314ec10ff0fc0670fe06906800efcf80db4d9ced8edcea0b8cee0998ee4ca0ec46acaec0314c4c11ef2f123307c272271874dc3b043e72950c64107723fcba5319045236627430a043e550f042c10701e900ee0ee448cd98d80ebcec0e84ee8ec48fcbd4ec83e8c84ea83ec6902808ac8b08c0bee1a94ca812b22b31e822c07526b26a08ba89849a098c8c098803643ad23dba5dc3b06d5370ec123796b542a041fc03b23b30fd36033a3a93aa37b3ab3280e9876804eac3ccbe8e8cd807a83d07ac5ac3c7fb720e412ad33927c1652b6405985b85bc5f0032dd5c122e07917ccb5321904d881e83d83b6d4e0133f23007a00db75104036e144117a0712e3e9fca8a04b8092222ed0b30c20b41f717a0661b93a817d006a0600ea0ea4dfce80e84e88de85f541201bc17f2bb1b91b8172ba4dc3b047f02cc0369d141a42dc1b04033232c37c2ed0ad0af16d0b01b31afa42c51b042c82cc6a07e003a23a30ed33037937a36b2a637b22937c0e43740e500c8753044fc5b4026190810680690ff06a16d06c0e822306d16f2b654becaa42cc7ecaac3fa58a01627510a0428a1b71d2811e1b714e811ab1631a7742c51b04de48bc2e02d42e82dc2e50c7142c1edcf54b043710ca0100ddcde0c94db8dbc9ecdc07f8dc4da4187b14c864116b532c31b043b46a65bb15281ed7fc5b045a8a9869068e5bb5d28113c1e7542dc1b05d0b706c1)) (cond (Nat.blt j 4) 0x6e76a1a813223672fa2f9014a94ad2e14854893cd3814b148d490188195a2a42a92e83265262ac764c53b043b6e1a01b9dc76a04d8e52ea0e8194b873a072a0c864132b94b832a06e371ce81014854892bd2a53e13e4fc93a92dd48d3e93ecce8fcccec032a1cc165a6dc27a7c9fd2b018172644b333b0084324052c099729d90a412fa2e81f21fc36a1314ec1a86c53b049e83aea12010ba864804cd92eee7721a81fdc8759041c4a9ae7aa1a81b9ed86a06a1fb56c1864d52b07fb548641013c93cd3a53a92ed2a13ad3b1390c36a1f1d6c1389ac9c112be2bb2e6269da7fc5b040371d541073320b9edc7a041c0afc1b6ebb716812bb86ba53a049e89bfaff6a281013a93ac8d51e11c93853893b138cdc53908b12f11e48b4032ea00100ca8750772a1d641ca87519072a1d4a41a87ca5b072a150e410752108051b8700edca4043b729a014ac7863771ad07013714c82412f02ccd0025d510117c0f13727804bd4be22846b4654b44b53e13641ff2204690edca98072a590e4137246d0f7543e81d4c42013fda96c52b045372fdc54390714b4c6c127fb4c4241012d52d90f52b0e984952bd184db119d2b8edc5a065fb71681203ae1da010ef17e0752bb335dbafc5b07a7f6e281012bd2c07e90f50dd29929c3fc3e61da013351f03f71f196a542a0426150a010fa337b54ed3b0663ae968198feb5a07aff72a810129d2a10d51f83dccb97cb85319042614ca0198edc5a0565c5dc04a34a443147a47b46c3a74a547c47d2bc47007d4333ee36c0b6ca8643904f972a1d0e4100ba864043b6a1a010be3330ba642806a1f716c1a64c53b047d0f0b707947ada8731904047a47b42842236b37e47c2b336c2b11ba39098db47b4b94842a10dc50dd0f8d8c7acef42d82e6e5f296c1dca531904047747842546e46f4604794704714690714270aa2631eddca74390518802a1d0c14623e032943a071dca530904047347442146a43c3774752fa3b0329cb9643904ca4ca803150d4132bdca543904ca77150c6412e81622e7dc53109042b4046d46e3fb3f546446533e37146f3e30bd2f43aa3b62a72a42271ad0be36a00dca8004ce0888a0654324292bf2e0062242a1da94ca8106336636714e8c388e842a02a443ae17f0aa0b1a53c31b04194bb4df42be59370ec113c011a11a4fd8fc10fd180db0bbcec4d902ccdec2acbc832f42fc2f32fb2f12f90119d1a0fd50f8dacbb82804d4bad09d4c6812ef2e92fa248d4be41f4df003b6a10101191194fc90f0cd4da1198ee89f49f89ec690d84cc07e47e83b65da01703729ce0100ca736043729d20142606a3fd584a892a71b100a7323046cd0f44b48d3f15086410ce845c9296dc54a04d26c010f0f910d0e949d859c598816822537216a26b33e32e3729281842a51b065ae10a81010e10e4f98f810bcca4cf02a10c89c47c82a4cd4f84cf818848848cdc02bcdb81d61f72d6812bf0aa123964b53b04ae448c89493790d0d0207922b26a36922d2660b00ee1621c2c8ba81a81e81a403bd42d37e16022816126410025cca946c12630eb010cd0a50b0ae8032944c1 (cond (Nat.blt j 5) 0x14315fa23b29c8641a72c51b055cbb714424118dd21ee94e8100a751307b6e94641017d55f50cc3a151473ff0db87680405f35f457b5ea5bc5a93345ed84ba73a05094372e120141100d9847076ff2a2810fed8480436e19201ed8751904db8d98dac05eb5ec5e25e35b45a15e45e55bd00ca87107b2a1d6411240ed5e53630dba84805798d9c03b6e941edba75904fec3afb6a1d64196ba73a04fdc3ac2e83658ca015a400db942043f6e52010fed948076ffb2a81d9ec86a07fb21d641016f16f55a95916cd6d16955c96f96d54c96d96b8fd4fcd54a24a642b56623c28391256c1d5bcc8834b757d0b45a00e30b64b32fb729d6413354a733a0e0016e96ed5a15896c56c92ad6f16cd6d16b12b1281056a26530cc908c4f803728d414a4b9dca7a0769fb16c13774a6016d96dd5914f929d2e96e0fbd2a11f0c0c61f22fcb97dc5b051f864f81f4016d16d55894f16ad5f56d96b908d4f88d3b721d6410bb2558d5d02ad6802b55ffb71d4641016c56c94fd4e56a15e96cd6ad1dd0801f94ec8c4756127cedc5319048ec0314c8c10e1d87ec5b04fdc2a03fb61a01c764219052ad5e405ab5ac5395335a25ad4324e83fa461462b96dc5b07b7150e41016a16a54d95fd6816a96850bd6894dcf88efc4bc38ea1f2d6c10e50a706b5736c3426539387f07f4b084dc2acc2672660169969cbc54d15f55f92a96a15fd38d680ba15e0efcba429c2fc38d0f25aea1281ca84219049b8dc49c0bb109c9c4dcd2808bcde48c0ee04a0ed6e5bb16c137aed8fc5b043c92d4ec8fdc4909810d84886d431af37322137800feb940405a05a152e4715691f03f84e32a91681fa2ac1fc98eda4a046cc8fc6f2e1370ec10ef015f55f8ba14ad5d15d55fd5d95dcafd5bced8b802d82e02e95a511b857b579511e4484eb8fc88ed0c43f6a1f152c130b4bf96ba72a047986015e95ec7a83b6d520198edb5a072d5086410ec015d95dd5b95bc2bcbfdc32190528aa1f0cac1a72c30b04cdc05725735204fa56956a4763f94bb1b12ae1b81b73f5015c55c93fd5a14e91d4fe0a96a532a052ccab08aff150c6412ae3663ea0f1ca8621904056d56e4fb56456553647156f5665673a60aa00fedc3054e45993f12dd0d45fc3ad2bc3b06ad0807fdc5319043bc3b451a6569ca873190459ff14c42411643600da53280403341c056656753d53e52f53f560fca8759041d4c8d4c83903983a15843a958fb7f29a8152364dc53a059371ce8137136d015855894e14e54e94eccd8ae6a1ff16c10e4edfa86a043853f8cd993694e81014f54f93ad4d14d54993cd4fd4d94dd4bcdd8ddc1d5e07607807a00cb87704ad8aedc2a04ef3774ed2a27cbf4ce0ca50e9300c753004cc14cb146c1532c21b04ac7fb7086410bc369764dc2b04c0b637a37b2b2ca8721904031440c136512e761da8122937094b872a04053253352952a52b52c52400d8753048bc6fcfd6e7b5da8186da53a04c98be4180bdcdb612e9ca812bc0edb8480418ccd01f005243660ae 0x65d6e8ec10755f1128668673eca31090406f96fa6a16f06f16e25fd6f26f36626eb6a80fe00cba73041b9b9598d7f5af9d5ef5e6edca3090559dd0b7672854a31b04b5fe5ff721541a30b061b29528186ba54a0437218a0100b86220773faa281660fea753904adbea76a0436d9060101bb1bb59d1b8db91b95b999ed5a818802ea1801dbea86a05a636643dd60b854280550a8c2c1b7ca54a06db29528163662b751a058ae146813e1468c2c10db74280509d4428101b81b859a1b899f57e96dc28006bf6e066d6676b66b76a86e16b84206b96286b166e4f81240e40742108050899c53e401d0c90106142353b5b757952f4914fc6e21fc6a300ba762041d56cc4916a8372dda0150372e520107a6614a8c6c14fa94b852a053ecb753907b6dd4e41edb853904029484c10e1edba219072e1d4e410dcb86804296192e8ac10f14f394db72a053cd0b72c31b05101ab5ab98d5a91a95a99a9d7d96f890681d8942e806ac6ad63a6346a36a46756ae6a56223ed6a65f567e4e563d5a65685bdea87539053f58891dd6811afb29d4e410735b00630feca88042a9887b6e94e410e90b50e7875ba3b0652e94a81cba321907b6e8c641dbaec3b0538938c029cc4c1fec32190478139191cc428194dc32a054a7f70c4241019f59f98ad8959d19d59998cd9fd9d99dd9bd2d83882898b91e6a1d4ca4168031d4c813264700ed3f30e200ec75506a1fb16c14e21fd0e1764dc3b0558c3fb5da010e12c6c06c86d10dcfc5190fd873e5ae94e814641ab0b40b50b60b7d9ea86a0767a9da811f3ea7fc5b0429f6ffaa281019c59c97e59a19a58e99cd9a8ec99ad6e998c6a90c436ea1a01247bee9fb16c14b2d9eba8a052c82bc510066d66e5fb5f566466563666f6663ae6675b663f4a65fe4695731d8cd0e403b29d4143906d6310ad4af0ab94da72a052bd0e72e9c8641dbaec5b0436e9da010199d9a17d58f98fd9a5980ea19857e0ed56a19b18afb28c8641433067d7eca5a0429a535d4a810198d9917c57ad9951f02a01a003294d8153d626154e58a03f72e601dcae53b0772bf96c178063e63f5ec5e66356366275f46606375b437f63863047706316043a0750a427f0ac07452a5646234a15d288694dc53a041f9e6418cedcef04078681a4261cc2015bb29cc241069018e98ed7898c58c98ccded8d168d8b061c1b883bc38063963a5e75e16306316225ef63b63237a6335a262b47278e9c1fc3f72a2010dca828051e91efb714864138036ea1010dba748041a3b2e9d6412f4ba7c52b04eb0eb402a1c8413b0fdc5109040261c9013b109821080767b2e28100a8213041b6e8b146c194dba2a04062962a5b75b16206215f262b62257f6235fb384ad0941801bc1dd3d51b03721920106314c09438f5a04153a34524c06276285af5fe5ff5f05bd6203686215f962594d873a050ec19d54391d6066eca751905737f64e90e9c06246255ac5fb5fc5ed5ba5fd3655fe5f62f55ebca7fe5b051843d8df7f94c864106106248e8721b94ec10623a3d9eca8a054feca759076ffb2281017f57f96ad6957d17d57997fd7d95cd7dd7bc03b72d010fe3f80624e843f5ca))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1542a10b059953fc07e97ea7717e07e17e252a7e37327bb73372796b532a053c90dba950864177400ea755072dfa96c1db8ea5b043fa9da011f0fea320906e1f28ec1db5ea3b046d25b6d52810aa01ef9efddb1d99ed5ed9b89edd3fd995ee1db5a908a5aa18b8899ab02e8499ce8ff4c95c845841950b0181cecb543905e00db8550429c7a46c2e1f296c101ee9eed495da1d89ec5ec9e8daf9ef1ecdbdded13f1c8d9edeb1da57c97cd3f47fc6fc3f038d9c08d98e52888c18bd8b4036ea40162d0feda9804189aca1d690ec112b1220087431040372dd810660baedba439044b58dcb77a0f96ab1fc6a20be6240fa17472f66641cc03f8032dd5416670dc7428045069874a31b04032dd1c109bcdad42ec2f03958b1ae58ac07af7b073d7a66a07b16366ec7a96a1065420805a902d0dd92e8ff0b00cb841050a8c4281286e7fb210e4112e0fa38d0763007aa7ab7a17a23b37a37a41ef6ba14194c420176a310a06596e8ec112401e99e9dcd1cb9df59ddaa98b5e816fd9e07ac6ac3a03e8f63e1662c7b99d04a5ab610a8c6c17216e867b36d4af3f3edb843907b6d50e4100dcb86046bdcac3c5714d801b65f72d68196db52a06d4b0c6c101df9dfdc99dd99bd2fdb9fb65d4e4117175a70077c77d72a72477377466d6a07754bd6237766e572b5b51e10be0f0413965b729681724066405f0289a8838dbddaf99c4bc25ae14a814a4372cb8543905916d61601de1de5c99c81dbddc19a5d859f1dc52e57fddc9da85f5ae401d50d816710f05e75fb463eca5439044ff67f2a2810075420059a9bb1462807a975dc3b046832e1d0e410ef0f50e26795fc86ba52a057a407707716fe6f87677686747727696e64b15f76ad76a6b976262666a6a0005431305313b1280dba328040372a10113617a6f60bcec8753904032e61413865f654c5f40fecb98044f90f5532e96da54a057eb697b0ec1fec31090407667676ee73d73e6374a76af0dba548059404e7fb2e8e41ecba3190767fb22816be0fd9768058dd701d81d85bb9ba1cddce0da599128579daa57aca5e91342cc90c2f85f137b70c424135ab0073e73f6ec6e673573636766247f5e56a700dcba105da88428100dca560403714d41eda543904036e94815e1ecba539044ac3fb65a0196dba4a072e90864176a420a05a802d85ba2c31b058e65b6e8a8167401cc1cc5af9ae1c9dca18858d1cc9ca56dd9b5ca99e45d44d5932a6e03631c90fc0e913d6ed67b5f9299ccb637159802ab2e8c424167c0965428056de5b6e96815b801cb1cb5ad1c918c19d4da0dae5f6e968137101ca9cadc85c89cb1c8dc91bf1891bb919078dbc16f8037295c12e417a01ca1ca5ad9ac17e5bc58b1ca85b44b4c89ae0c46e3633646f56735f10d9642805c959a80365d90136500a5313057cc2898acbf6192e8ec1a86430907b294c6412fd07267a0043100044b825d04201cb87419072e1cc6415b22fb01bf5bf9aadbd1bd57b9b99885bfdbd98e9bdd6f9ab14d54d97bc58bb6e9964107562c0707599d7958fc4623079 (cond (Nat.blt j 8) 0x5c478063808ec03b728c1731779060add91ffc7520116d17f4f0bc00b543505dad4ca8177322516c0f20018be062fc186c0619818b57af0629df89d9418b87a422eea54319045191ec6a04f52842fc3b43fc2c43c9d8a842c10f27370018bb062f018690618c18b2062cdeb018a4762062d418240603267a54f7060943a08adccdff83c61ae8ca81727443d321fa96c1243b824771a41390fb0bb0018b8062e41860062c1ea57e41821d97ea5b04aaf663a96c1176432175853ba1b07fb2e86410018b3062d0183b062a818ab062b17d018ad0618b2d4c42410b53d0b80062c418b2060fc18397a25f277746c3f876500a3103042afb6e842410a34e2542ba1b04388372d520147197dc54a045dc5b0a805affb2d4e410018aa062ac1838060c818a15eb7314f83ff0ac1c0062a418aa4b1060dc18310628018a177a7ad060fc18ab062897a9cc1f9818a37f2060e1dbce6418666fc6fd4e50d75328042594ca0143d6f773f2676f27751781ef7ae72a7ea0ea0608d6c44b8032e154176dcb5a044966372d68100dcb84048b458cfe037214a01d7ecb5a07b2150e4113d13f00187f062817a8182d0609c18777a35e17655e21018650c03294c817385f62ef32f4bd7e100187d061f8182b060941874061d41866061fc18765be061dc186f060b1d8c010c84812222e77662b706188785dcc78878d3b87d5bb0b637532a21b07a94c8641525532ca1b053b079c03b2d54106c532a10b04010c808156347c46194b753a0652e14e817bf07007c2a10ba1e42681e52b56b775aab2dcc8641001872061cd6f418207fa061a4186a060eddd81828061d0186b061b16d1eec18217380076531047dccdc03194c812bb0b873a0b900ca7320418357660eca768048b9381af96d12a41b41b82d94ca01060e8186b06b4677fd13e7b8009642205cd45991fe19328ec17b57aeb74ca3b0459ddbd2a46e8aefb694c6410af00dc655049d437190a017dfed91432d18d19064d90f286c106b68d00186506198183d060f9fea8731905be118400618c1864060e8183b060f0183d7f20660670680a00018620618dfa968dca0250c420143e1ca883f650a011edd9fea8a07fa9cc64100183d060f9bc45f21f29528161f94716d00183b060f01832060cc1834060d5fa87852b51d9b060e4ab10dd0e07060853a10b04e4614f286c194db73a04372152014c5a3fa94c64100183500cb85105c00dc85507fb14c6417bb0fec86807b21cc64100182f060c018260609c1828060a5ef81a4198bdb6ea5b041afb72842410db7328045adde192e14e81b73ca1b04d427001829060a81821060882d836950a016bc167ea87439061d328ec1db7ea5b05ebbfa95064113500182306091ec5eadfe9fedc9c18257fc6aa7fd76c7b26e91a926e6ed1e347556943e0075324042dd4ca01075320805ff8cfda8c18ddaad5328ec173d5dd890f89c120ac6756b32054f2a85310907a94c42410b8532805901fedff1ea5fc9fcdfd1a89fd5eaaa150c64125eb36e3b16c101fe1fe5e99e81fbdfc1f85bf0dad9fdd85d8836d50a0122400db854056874ba3b06152e8ec116453036986b542a07b150c641543ca1b0663fb168166b7ab437543a10b0407ee7ef7767e67b752f73773872c21deca2c2947ece13e1e20b93b24150b286c1edb531905e9e1ad4ca81 0x10618418f3064fc1936064dc192f0608c3b508cea0182731ca40329cdc13a20618866a257713b5780b50b6064a4193a47b0c2536063b018a7060955bc187f57b23853723b2b9062d08e4da4ab05a08fdfc14e403a606094ad1ef9b23768ae0187900193a064ec19320648c183e064cd5d419380ba53280568cd90bc5ed1ec58d55e19e3b14c4241001937064e018e5062fc192e064bc1920064e41930062b41931064a42f1c8d885789c9188f29fb16c12ee7b998ba54a0418ad063957d4d8818fa84ba53a041921364064832e1d4641001932064cc18e0062e8192a063ec1836064d0187b7f80b72b837d7fc0b453c063bc18ff3d6f4e902e8ae4ba9decb6a32ae2803290d41084942ec2f17f8187c061bc0064c01931062f818b80649c1928064a59c4192a061e418bf0b55fa6eb6fd6a12ac67970567796dca4a057f019c7e82e4cf02845d54cae86c13220dcb538042d80064b0192d062e818b40648c18f5064b81926063e418bc061dc8a5d9328ec116227b0fec7680418e517006288cdc0371100064a01929062d818ff064a9ebc02950d41063adea818b70019260649d4b818b4062b818fd063f999c1920061bdbcd9dcc2a22e12b0327061f8b887c4cce5b5d528116b062d49d4888006490192552c063edfd41828062e819266650618418fe0b436f7ee0a606385dddde15801f41f92e89f531b8062b4d307d5e9c42202a1061883299b53f0ab9280790b83b214c641061f47880062c018f97a94fd5675f50019210648818af063e018256624747a8063ec298db1fac6d418aa295811a018647ad2061ac7ab279322061e46ec7b25b6e168127e96d542a044b3553b0ec147398fed5a040063f018fd524062a818a4063cc18f47ed063d58f5e8c18f60619418ab76dca5a059906853cca951c07986ecadc1f0ad88886e989498c6e0688bbc68c0063e818fb63b5e6061d8680884794bec0063e418fa0629c18a1063c018f17ea63a7a0063cc186200c87550403294d41854ca3b058fc5f13b83729520147146a1ef1e01b512f0629ddb85ca3b0402e14cc11b22e70690600670660018f2063cd8f418a0061e818e9063a9f8c18bb7f6062a018f4063ac182f063b18d0183b06285ee0288cf44e9ef04ec1d002a1d801062b9d9018be765060c94b14b43c41ac29529c9a9d85ea4ac41a4183b1d3ac18a1060f1ee87ac2994929d90c641ea7643907aa190e410a4764ba3b047a818301e823323d7f252c0a41330a50e52fa062842ac2fc2b42c42cccb82b97d9fea7a042dc0063ac18ec061e418730638818e37ef7720639418347b12713367b54a1264060d5db8182913b6e1d64176c23053c0ec094e0182d52933b0a87605bd0f00048c18761260018e8063a41876061c018bf0638018b17ec061f9dbc18e2060c5eb81b41e0ccdec81891f8985ce1e80aa0183276b1672f5061c402e1d54112d237180372d501337dc5ea3b0439d491cf4c0f3fea3219043fb73fa96810018e20638c1870061a818b9062e9f9818780639018bb7697ff062f0182b7a807232d7ac061fdcd5cd818234fd4fe0e2)) (cond (Nat.blt j 10) 0x15e6274737066d019775ac2ae563a762109043d83d4fb85b8365886012ab6f8feca3090510019ea067ac1978067841871598ca54309049d18217430a0419600603f587ba42a0400679819e7065d0196e066f419be066bc18ea065f019e806780192f16b1764c662213f1602aa37727a065bc3bc3b81ed7842a1894a88183e10183f067a400679419e6065cc196d066f019bd062d819ae0679c186c064b856215bf065d4afc3a590a015f72bf0cdd4ae8ae4186fcba530904183b060f019e60019e20678c1970065a819b9066e819ab065e019e4066ec1869066f0192b1671723dd9084241066b97f47844ec1a0ce88b8d96eca5a056e018783a00c192a0f42bd3263301772263ed17e57b061d0bfc6e86ec6f019692f12ffa94c2414419e20019be066fc196c0659819b5066d818e2066dc18651632c197b7290e412e42e72b900a5303050868c2c15765419be76ba42a04186e48c3201b487ca42a06df290a810658436dc86012e81b3fea5439040066d419b60658c193d066b0197e062e4183c13a0032103056bd7cd5bc182c061a0500ca545048fb29084241064aa1ae90a813be3212600019b00ba5428061ee95281066c4eefb294c241064940066b019ad6f7064d019a4066943261da01061c5bdd79d712e87a532a05498261c8601edc98590485d4c28100dca900551ef3f2061810061c018ac06d0019a506699bc01933064b4197c065f4196e0669c197e6e6065fdb9c18ee065dc186b12a32b3f01ed061bc7b81a49a4dc4cd8ec8e6303f76fd12d32c3ef7ee2c4a0032e95c10625f72fc3a532426f081934065a41968065c4cf419706650019a3066901931064ac197a065ec196c0629c182a063b0dbccd0ec1526f56727000a74230418366ba874b53b04369cca01096a9aa4ce5fedfe0d6bc6bf63b00197f066801927065dc18a3063a3693b0ec1cba4319065b690a816b8062fc0065ec197c064a41923065c8197306590197d065d1af01822065d418e4065b448199402950c417676eb7660a61e02f606580ba819370659c1c89dc1a81bd99c1b0490994db848fb2e8424106d06c001978065e5b8c1920065bc1970064b8197a065c9ae818e1060f9aec4a0f8c780785c23c22c06484285af96d03c43c820a030d001977065e01925063fc196e065bc1960061ec1979065c1ae1ff819710638019690dba83804c9daf16c41963065d19d402a14c4152b5bf426064e93c4cb9fc1fb41925cba73190589d4c2815b26b2edc5309050a9bd98fc5b04eec3f658a0196da74a054cf2e9d0e416296aa016a50100065b0196d574063e818f40658c19646ad7f30659818b50f123033837900cba53041c5ad01dc7c46c4bd48d8c9ccfcc987f88988a43b018e74e000196a065ac18f8063c81961065881933061b9fc418b3060c08b8cd8beccccddcc2265b023400ba535056a14912c1f85ff61a9d0a817e10c83e022bba7c54b04c800065981967063d018376a71f5b87c54b055e3b15086417f500eca5504aecd907f54847f25f69528100196106589a88cd43fb2e20122b5241f87f11f91fa00193f0658018ed0639c1936064dc18306a07e6062a1fa87a88d4d813f40064f8193f060bc19606a42380609c8e418a123300193d064f818eb063941934064d41926 (cond (Nat.blt j 11) 0x1068f1afc1a717e6066c9ffc196046c6b73ea1a8158995564ca53a04006aa41aaa068dc1a3106a801aa17ea064c019f2065bd8e53d819731a3067cd4941960064b04fc6edba50907b2e9424133a33e00a432007fb2942413724a6371370001aa406a941a32068b01a7b069f01a6d066a01a7d069f819ed069d88a419ee3cc86942c141106a81dae8ca81063e8193606a80fa07a5ef2df28ca813f10b743280418aadb7e54b052b03a43f6dda01db8f54b042d90380069f01a7d068a81a24069cc1a740699419a0069d41923069d819e5069b81a2b0679802e94c016b60ca5328058c00294c8810f0069dc3728ca010f04beedca50904196e00a75030402a140c1435621750b05085d42c1421850b050d018ea064982ea10a012a77ab3e10aa061ee10e942c1fe54309051f02e10ca01db8e54b040069b01a6d067e819f40698c1a64064f41a35065c01a65063cc1a66066d419fb1f15fc4b90620630b900a7530041966ba5c53b0694c842410a5061ba9cc84241066c818eb2686a8063fc18bd0699819a60675468d0a1426a063f1dad50a816b53adb7c532a04d062f81ec9d01bced818704732819ef2019c03a950c10b007e3760bd071a87e42b0432150a01fe4210907723f96c100fe545040068fc1a60067b41a36068dc1a38063981a39067b99cb723a96c123a06b0a8064077001a3e067ac1a34063901a375ed16687c542a0403214cc10b3260074278700068e81a3b068c8193e068cc8776240068e41a3a7a40679c19e1068c4192a068c819af77b063fc192b77c1be4ff0b5343675068dc40ae081923062a019255e1062a40068e01a397a30679819e0068bc1a30064a4193c067b81a31062fc1a3277a066841a2a063f8192a77b1bd1e84fe0b40a5331cc842416732371b1068d402a1cd410ab0bd0710724713af2a3062ac18b9a742109054a5431090418e806b063b0fd019c1e0188197e065c8637937a108590c28176fa874309040068c41a32066fc19b9068a01a290648819fa0679c1a2a062e01a2b0648c6d8784edc566d2311ab1874ad2094018e93f16a323367f062a41988fda3a127743e10f4a90e028b0ab0620a907b06322d0fea868041ec0068bc1a30066f419b7068981a27067e0193306795dc018b6068a419781b41bf0c6a4e0639cfbc197913f0630629c243c16927523c37f5a423d1ac231001a2e068bc19bc066d81a250689818ff067dc19e4062d41a28064806cc6f8ed314c8424166922d1a7edb9759040372e5814a70dc976806a10842412018a1160062acdbd9ec8ad9dde4874a10b8165dc5fe3b06df150a810a1ea3210905707e070a86e32b061f28ca81220066b41bccd400688c1a24066c419ab067e818aa067f69508424113906290da0696dc85a044b0ce48fba950c24106b00ea54504aea42109040067f419fe066ac19f4067d419f60629019f7066b18c07aca2402150cc1a85430904cb3b7210e414c196df210a810631f50019f80669819ef067c019f1061fc7cc7c86bc19a196db74a04ca07cc1880067d819f70669019ed067b819ef061f419f0066958a4f06e78197f3271e4ea85439065f2152810019f3067d019a1065ec19ea067ac18f7067b0187a17807a1335cbf772bf8ec155800a430307f8c8424125706833662a1f8cac160197864c807ada0019ee067bc197c0679419e6062fc18f2067c019e772f061d419e806780e7ba2a2 0x41b3206ccc1ae006ae81b2a068d81b2b060b819c186e4681237f44a2fea431904390193bdb8ea4b054f4006af41ab706c9819b6067d4ad03ddafd5f019f90714ee068065067993bc24f04f152e001b2e06cbc1abc06ad81b2506c981a32061bc19b5069dc19f46be57b067e08a018e74ed064066c41a34553e94eca0d10a74328047a479d399cddc84183834fe5484fe0006cb01b2d061dc1aba06ad01b2306c9019fd06c94186d066cc1b26061b81a750ba9768041afd061b9aec89569c19e2066b93de5d294ec1061900261d181066f5fa402a10c41060ccfd0fcd4a476ef6f9962a51b045065f06e13fcba75904b001b2506c981ab306ab41afc06bf41aee06bf81866066b01aff069b81af7067acaa9ad55c819ef1ff4e46d68419bc066a13c4197d069a0182e060c0fc6636e92813ef7e45254bf060b86060f819b80dbadbd436e10a01065e0f4f14f7001aaa06be81a6becba51907fb2946413b7001aff06c801aad06a9c1af7067c01860069a13ad4b021d0ca017311ba97dba4a053c4ef419767f2e2814fbcbafe5b04006be81afb061941aa806a881af106bc819eb06b8c1af3060ec19a106bd0183c0698c1aec06780183d27f567067907d12e5057606188197d7e7068814d54941cd2c8196f6e16eb066b81832060d01af872d7f63c1972068f40188408106089b84261842010608c182422637292811e997dca4a05ed8f84ed9ee2e1314ec14f600fdb9405f9d190fef6ebf96c186ba31a053c5f001a7f276eca421905db91a003fb1541fec5109053b4ca94428169fdc006bb01aed069e81ae306ad419f0065cc1870060a01967060ac929868006bac1aec069e41a7306b881ae306ad01aed06b901ae5068d01abd2700098646041a7a7aa06ab82067c01ab006abc1ab706ad93d1ead39928c1a624f54f71b71b84fa001ae906ba81a7106b801ae106b881ae306aed4bd2a819e04e84a94ab001ae806ba41833069d81a7006afc1ae006ac419ec06ba81ae1065bc182a068c4182b6784a7060b9c8d9f86c15e41ab506b981a2b7e7727063b52853cdf9036e2069e01a336fb06ab41822067b8183b065f12a52a1b97f94c42414a9001ae606b9c1a74069b81abd06af81aaf067a81abf065b59f06b91fdf065f4193b4a674a532a0419797ff060844067adcbc196006093950c4241431a50b04f440069c01ab9065a419b04a400a431307f950c64138c001abf06b801a6d0699c1ab606adc1aa80678c1ab8065981ab9068a01ab1069b819a50a766f52c066a41d1147e11be99d469c4d81abd1377be063911e1806a06b721a50b041ac1b01b41936065c81ba1ae9ca817277f742d0678c18300f617947d06e4ea47f07006f071001abc06af41a6a069901ab306ad01aa5067801abe06ad5ff4196306ad81a2506ab819a226166c529066983f01aa91b6ca3210905e94ee53210904f47b067801a7f069a81971064f4536dcbae53b04dc3b2bd4ec14b93a33a47e36e27e1471064c32e9d4241064001ab606adc1a64068f81aad06ab81a7f066e81aaf06ac01aa84f1dbae54b076eb94ec13419290ba432805e421a50b041f9f0dca428041965064a729394ec11f7068a10812f45b0006abc1ab0068f41a3706a981aa7069e01ab106aa01aa906a8419752340774fc065e43bc1a7c06451de7d4c84241f5421090795084241069e846a6)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x100cb53304036e95012ff3f652306c801ae2069801afb0edd314ec13b43f62f43b83f85e91e64224a75b0001bbb06ef01b6906d8c1bb206ecc1ba406afc1bb4069881bb506da8bf418f73e22ff1a806db4edcfe04f97a10854acfc41a36063e81822873ba1b04fb3f6e84241001bb806ee4192306d981b6006ebc1bb006e841abc06ee81bb1068fc1af506ec818fa06c841a7906ea81b67067c01a7e063ec6818946b81aa20fa0aa06c886063f9fcc4fddb8a805819a41bb646b1610dc9628041afa4bc5e21305fd7f673a062cc1aae577579118ce5b29d2810f2069a818f0063c83dc48aa1f952c11230a4001bb406ed41b6206cf01bac06df41bb606eb41afd06bf81ba17ae06d901aff7e74b106de418ee524069a0fd1ec57843b9d61e001bb306ed01b6106cec1baa06eac1b7c06ed41bac229068e81af006eb41afc069d01ba506d8819eb069e58801a7d2ad54197f269ba6ca5b043b294e0198ca54a041a332a9061c01b6006a9e13294e8112664ba53a053d55b81af4065f2db294e817b3201b7206de81b792cc1bfa9d464100feca5052f03fb2120106ccfb21d4641001ba806ea41b7f06ea81ae54bbcbea76a041ae6210f81b3c001ba606e9c1b3406cb81b7d06df81b3c06ea01b7f06e80cad5983064801b721dca4d812f43f18a87fe5b0585a424006e901ba506dec1b7c06e981b7d06b841b7ea87510907aa1d46414b9cbea86a041ae00db6328050dc1b35001b7f06e801b2d06c9c1b7606ddc1b6806e841b7806af01b7906ba01a6006dc41b2e066dc1a653245ec069a41ae959de42d81b2f7b2060fc1b63062e41a33556e929135e5edca519044a01a755a84e553e06da95801b6b7210699c1ae957d47b06d8e99394ec106b813b445aa00db8640419a606ba01b7a64ba73a05da4006de81b7b06dc41b7206df01b7306dd01b6c5a4643751b04ac36e394ec108ce1dd59d01874001b7706bfc1b6f06dc04162720c6942c14ad62b831a041ae106b941ae3001b7406dd41b6b06db01b6d06db8261cc60164b873a05cc6942c106af59329ce814a732afea87590773fa9a81001b6d06db81af506d901b6506cd81b6f06d981b6706cfc1b310d6a01a7306ccc1b3200ca735041b3957b06ce15f15a08e81ae4579001b6b06db01af306d881b6306cd01b6d06d901b6506ad01b3d06cbd3f14901b30060b01b3806cdc006da81b6b06be01af206d841b62068ec1b63062ac19f106d901ab306cf0bbdbe89901ab45e60688419ed150b94d8ff4ff83941af3437436067435060a95ac1a5cc41a0261082012d4f54dc38d7066f836e9ce01742a50b05cd419fb06d9418a177a06b42706c42606d3d598006d981b67062c41af406bb81b3d06cf81a3706cfc18a7067b41b60062a01aaf06ce01a2c062a4badbd96cc1a302605e200a96430419fc062b419e8ba6c54b05490183157f56f0bd066e5cadcd419f8061f0187e06d89ddc18601cfe01a6a0ed87dca3a041aec07800a4322043f61da0106a908c5ca41ac8cc1b1c9c182142c42100fdb8406e1328ec153306d354f8ff87001b3e06cfc1aec06b981b36068bc1b3706a9c1a242e35ab068a01aa8060a15a42ddc95dc419f852053dfe5421906a1f94ec10a80aa2c1a7f96b432a041865723db4e53b041b83b9588ee559c1ae337ac87e53b0456f742497dcb4a065b6d0a81b42c51b04006cd41b3606af41b2d068981876069fb65f952c15283f4fecba5904fc80 (cond (Nat.blt j 14) 0x1621730b0400718c1c64066b81bf106fac1c3a070ec1b34070b01b67070f0ae419a4070f41bac070d41b293e8066bd84ed3c1b3d06cad6e41ab54ad4ae06cbb727aa2c1239341b3d5b606a85e84c068840329d4c1068b5a9c1b6b5b8062cd8a819f606d9c372a52014ec5b866106ee14814ad9b402e1d4c15b95ae5aa5af101ab44f096dcb4a0418fc5b74ab5bb06bc81ae14ba4ae06ee81b344ec4b006e841b6306d9f2950424106ae01ab9001c3c070f41bea06f901c33070d01c2506d801c3e070d41c3606e9419fb06fb019fccb76439057d06f96d16e3f6e8c24106ed650a8c6c10709402590981070941b7b56606d801b3d5640718c0070dc1c38070b81c2f070c01c31070a4c0c1b315bc06cc91f94a00070d81c3706ef81c2d070b81b3a070e01c2f070c01b7f070a01ab40087535041b655ab06dfe5d728ec1875ca3b056b425d5060106ca01bbb06ef032e1da0106acc1b715f133e57706dc95881bbeb75ca3b055881b7206db01b73061563edb6439061d7a8ec106fac1b350b64208041ba106de80070b01c2d06ee81bb40708c1c2406fd41b3006acc1c2606dd41af23b11f47bc67906bd85b81d4788acc1b270691e30e12fc06dd81a018f6065f5b3b3401aab06b8c1aaf06da90a17b018f93643b64ab63906ed51c8dd15f0b00dcba604ffcdf4df8dfc5301abf0658ce070a4183e0720e18ae86c1065981aa51f7065a40070a41c2a06edc1bb106fc95e41aa106db21ad0ca810c00709c1c2806ebc19681c8c518d3c97ec0070981c2706ed01bae06ff41af73ab76911f913c4dec3bcd92d0b286c13620efdb4ea3b0400708c1c2406bd019645f736d1538d3880070881c2306ec01baa06fe41bfa06bcc196306aa41bfc06dadec8da8180bd13b57d90f8aa8372dd201374742ba1b04dd01ab4ecbfa5b061d314ec14bd060c52f8dcc006ff41bfe06eac1ba506fd01bf506f981bff06fd81bf706d981bac06b8ce899a81ae706be1a06d9c19b830e91fdc1bad060c0cc558c18802dd50013707c64b064dca3a041be106e901bb836306fa03f590a014f706eed5a8c46006d9803f6d9016263efdb8fa5b04006fdc1bf806e941b7f06fb81bef06f801bf9064e01bf106d801abd37c66406b841af2501b6137e32b53d1402e1d4414333f243262343c5665ea864b53b058d81a3806f881be1b75ca1b04fa0df9fe81a2a3bd3a2001bf306fd01ba106dec1bea06fac1bbc06fd41bec06fb41ba2378066b81964fa5321904de403aa15413e7201bae06ef81b3d06ecb6fa1da81dbec86a07a1fe96c133606ddc1b781b15ae64c853a053f8e9ccab73fa1a81864ea3b04006fa81beb06de01b7206f841be206fb01be306f901bbc06de4dbc19a5062d4dc5094caa5ae14e8106cbc1ae04fc53006cd4dd81bb57ef067373005310304184ef0258c4201b63ca1b04006f941be6064c01b7306db41bbc06ef41ab606eb81ae906dec1be70649c1b2e06aac1ab737563242d06abd0b81ae000ca533045ec1b2e064a9ffcf8c18203e4378060901bb106f89db0bfc03729501dceca5a0568853243fb52806c941ae706084de837bc06dc81b2d7f54bf06e8c73ba5324225ef3a03b437e3a67be7bf08eb584f33b206dacecc006f841be206ee01bb906ee81bbb06dc0ef4ff8ed8f98ee0ea0ed4006f801be106da01bb706ee01ae4064841bba06ca41aa662d06aa81b2a06080bec0372d581 0x1072c01cb106ea81ca206ef41cbb072c819fa06d801cb3070890f9fd01bea7f6733072941ca606a9818f5a86c54b041b63063f818f706cc01b31a86c32b05d84dd0187a2035a266ad97ec5b041aac57620056d4f756e258d40072d01cb5067fc1c62070f01cab072b01ba5071f41bb8071a81cad067d41cae067d81bfd072981b7a06e9819f743979fb5bb1fbc1be572e00ecba5041a2d068c9c4fb06df53f12303f6ea20167e6630dba5380459daf9ed81c6133b06a99c8c1a29065ec1924064f1cedbeee1fb16c1181aa6662d9feb8a059f19a15bc196d062e41b63060bc18e297db54a046cb6ffb1681ba4ec3b058b00072ac1cac070e41ca3067b10c03faea20163d00fecb4055d18a4c9c0072a01ca9070d81c7f072801b79071c41bac072a81ca106cbc1be5072881b69071e81c3706b801b7a42d49f85b81f8c1bb9071d01c75441b721ce896b5b8c182b1818a21bf070e01bf306dc418bb065a04c0182706fac18280639c1b3c144064cc1ca4060b5af84db6fb29a81467ca73109041bf212c001ca5072981c7c071f41c7e071fd8b58f56f03e01bf1001ca4072941c7b071f01c7d071f81bb5062fcdb01ca263c07281cecdb418a1001ca30729019ee070c41c7a071ec1b7406e9c1c7c06ca81c7d067941c7506dd419e67bc09af81af806c98196163b06cdc18237284b2360066fdfdc1be6001ca20728c1c30071e41c7a071ac1ba6071ec1b29071f01c31427071f5f801c7822f23027606be81b3606089c9ea1f292c1062d3150842412ef97b854a05fd0314d9cbd98dcbdfb150c2412b7001c7d071f81c2b070941c74071d419be06c901be662e98dba5a041af506c9c0071ec1c7c070a41c72071cc1c7406c881c757b8071c4c897d13a0bb4accad0bccad5ca1aa3b0c842414a200ec535040071e01c79070981c20071bc1c70071e81c71071c81b3e081c7306ea5bb9b8c1872226062ac1b2c7f8001c77071e01bff071b81c6f06da01c7006fb41c71071a41b3d06da41b01b713d7f0306ac41b6106b99bb41b63db97539041c206bc06db01915bc1c79001c75071d81c2306ff41c6c071b41b66071dc1c6e06bf01c6f06ef81c6706cec1b6706a06dbc1b31341ae74bf4cad41c7806dad5ec656f08e5ee40b9caed480f06fb5795a897900071d01c7506ff01c6b071b01b6506de01c76071b4ba81bb1071b81bbd071981c2306bc81b30317a92f9326b0042103041c7656606da41baa0605be3290ca5428053e1598ad95f12fcae15f8c2b95e25b81f55e12bb67f2bc1870b85418047001c70071c41bf80719c1c6806d841c72071a4b981bad071a81bb906cd819485e63c99ce071cd58c1b660d7542805c18253332452337806fe00071b81c6f06fd81c65071981b3f06dc81c700719c1bab071a01c6006ff41b3406d8018c1aec06da01b2a197cd2e0c071c55841b6406e955d16e454bb24a84ad0ac882b55be5b41f15bd2b767b2b8fdb85390485d5028106ffa1528c2c1001c6a071ac1bf806fc81c61071881b3b0718c1af1071901bb3070f01b3c06d901b26a875309041abb4b3071b01b3f56f09788406bb0abd3d0306f856e59d96e00071a01c69070fc1b6c06cf8ca98841af1001c67071a01c3006dad2d3b6e8c2412b600a7303041abd)) (cond (Nat.blt j 16) 0x106ec818dda1dfca2fc075b01be70640963218041ba107c7ae7af76f77042ceca7529041ae6064eca520907b1484241863a52b06e1b14ac10db863805de9dadd9b21b94ac1061001d660759c1d3d074f81d3f075801d38cb8750907b29d4241771072f000758c1d64073c41ceb074e81d3b074b01c67074f01d3d072b01d35070a42881849e81cf30759c26108601072b1ea01bfcedca52904bac1c382ec6a87212ee72306ee4d1c1d3e2bf2b42a8074fc1d3686ca32a0592e8ca8122407296db28ca810db6218059c05bfa9fd4ec122466d073940074ec1d3c073a41d33074f41d34768401836060de1ce94ac1401d65417320a07f94c8241832a50b047802e0c8601001d35074d81ce3072f41d2c074b41d2e074bc1c7e0749c1bfb071fc029d48c12bf195d1be41d32074c490ba3218041b6600a732705ce94828127428ea6e1f14ac1001d2f074c01cbd072dc1cf8074c41a7006fd5cfd9fc182284ba32a044e89c4ab01b71098641804e94250c860106a9591cc8681647521a0402e1c8c1edc520907f9484241cb7e52b06dcf14ac1db7e52b05be13b5d9400748c1d24072c41cab073e81cfb073b01d25073f01a64073f41c6c073d41be906206cf19959981a67072d81b3e071b599c1cb406bfd0dd9a52e84a11dc1801a69065d8700ca530041ce66e5073a01bf962b0f86696e206cd5ff41af03b872d06ef1b91cb20ca946c1063bdc81ffc1cff06bcf2df94ec11a9db7e53b05cb01b2966f6f312b76006d899c41b63069eadcb146c1726001cfd073f81cab072941cf4073d41ce6072cc1cff073d81c3a073dc1c6606ef81cef072b01b35701b3663f072c01b380719c1cae06be50c4fcd98da0698c1ab8112904b06c9044253a4aa66473c0729c1bf473e065f5194d3c0073f01cfd072a81ca4073cc1cf4073941cfe073d41a3d06e8c1c39073d81c6506ef41cee072adb06cd58f98fc1caf06cdc1c66660072b41af84303f26624b3121470641a6206adc196f008543504029d4dc100a85370508d2804a11fc6b8032a0d4115c9436e152010b953d00b8651053c94c99993a5ba8488d73706ce59a01b3ab72ca1b040073d01cf5073ac1caa068d41cee5a894dca3a041cb900dca74041c7b733a76321904371d520143809bf42c94d94b1b900073bc1cf0073981ce7072e01cf1073a01c2c073a41bb0071f81b2700ea655076e7a9ac152a47a12572d72b6f0d9ec76a07b1fe96c1001cea073ac1c72073841cb3073b01a2b073901bb0edca219052f51cc30f45264e56f652f6396bd0f572a06cb12c81affb73ca2b0400739c1ce8071bc1ce94744bd62e0db6408041bbd764a10b040073901ce5071b01cbb072f01cbd072f81c2d070b82c18e82c82d6a1cc8641071b01c6d071918a9a8c1ae106ad57d01c36420001ce20738c1c70072e41cba06ecc1be6073901cbb072f01bb446706c7fb7fd06fcdffc1cae06b06eb0184f27806bdc1ce07790818bc070b41bab063d41c2506188192106dd818bd062fc0073841ce2068b01c6f072e01cb906ec81be5072e81a22060d01b68072ec1a23072cc1c7006ecc1adfe9be5ff41bf27fe7ff0076521041a54a01baa5297c1b343476fb639781b35066b0032950c106490197d060d01b733e3060fddb81d0c4201070841b6a064b01b6853c98fdb5a05bfffb150e41576d98ec5b04ef9698ef40072e81cbb071a01cb1072c81cb3067ec1b61072d01c6943f06fadfddfe01aa725a999acdf5b9c25767c19a6060bc0072e41cba0719c1c61 (cond (Nat.blt j 17) 0x1078841a41a357b7edb5329041a42d018600f50fdb868043c48a40077f01dfd076a81df3077d01de5074801dfe077d41d72077d81dee13b0fa073d8ccc1dac078801abc06d881837072079064d018fd060d01df7064e0ea43c4f381df8328009873404aa43f6e1201098321804183b060f4a07f7b106b064801dba18183c060e8183894db83a05ef01c2bb83c52b05ce948681dc52109040077d01df5077ac1dec073e01df6077b41dee064b41def064c0e84365906014280ea061e42a729c84241a87c52b051a40077c01df1075f81db9077c81d66076801c6800db985041bbd78182e7c18300e6071071ed9fd0901823060c81db0001dee077bc1d7c077941de6072fc1cf2077c01de7071d41de8077801d7d073804b43b01ce8067a01d7e077c81a21076c81b3406ca02801829060a0182a064381ac1de9064a8dec38c350c86015244c9825ee94e8106ee825cc8601ca87329049065e818e26353b14e81dbec54a05dbd7c03fb5020100db64004036e500100d640204182506cf43e72a1482413f866a001de20778c1d70076e41dba072cc1dab073981de4076ec1dbc076d01cb40e0075c80329d4417f9076f018fd36e00edb8504a10193f0b40b7062076fc52109041c6b766767060c8fd36e7b1ec17b97fe7ff76d76b76c001dbd076f81db4076d41dbf076d81db7075b02edfddfe418b37fd31ff1ffcd7fe202d1d95796a14842417686633f1001dbb076f01db2076cc1dbd076d01d31076d42e5fd5fddfcc18f74f200ba85604181dcbb6e14a411fb14c824100c532507fb14ca4106c7f80985218042b3b6e61641076fdfd01f018b007b001db3076d01d61074ec1daa076ac1cb7076d41dac076b41d63062d1fac1dae063bcd801daf062bdbe85062e818a9075d036e506017f17f2009641205fc9fcc2a1fd419dfd2e5b14ac13e5001daf076c01da60769c1d78072cc1d65076a01da9076a818eb33c0709c18b4a86c52b042618c601063637521a040076ac1dac074e41d33076881da3075d01d61076b41da4076941cf4075f41d6f06ddd1841ca21fe6f276b073c41b791ff0a050bf8bc81b2a22c86ca53a05af450db87aa1d424126e076981da7001d6da86e53b05e81ae00076981da7075f41d7e075fc1da0075e01affa9d4241075e81da2001da4076941d32074b01d7b075f01d6d076981d7d073841d7e071941d76074cc1bbc071a838c2881c7e065f8aec1d34076a019b7063075a01aea06af966a97bf06f99ba9511fa9d97b728ca412bb071e80329cd0176206591d901e01ac1dad06a001da1076881d2f074a41d78075e41d6a072941da3075e81cf7075ec1d73069841d657bc0759c1c6d06cd81ca7075981be40752deb9ed4907711ec5ccb8752904cb41dc1bf8ca5210905762f55cdc0075f81d7f075d41d76076801d77075e01d707b97ad46beca7329069cf14ac1edba52905ccdbcc1a3fb14824106bcc0075e41d7a074841d62074bdd8c842412be36c2bf06bdcb941afa06b7a8001d77075e01cff075b81d6f075e41d70075c41d6906dfc1cef4ae48b641750b041aef098410804a0c1d722bc075ab29f94ec1001d73075d01d21075a81d6b075d41d6c075b41d651c1a81a2128c8681068ca3e52b05806b061b5dbdec5e8c0075c01d71073f81cf80759c1d68074e41c74075c81d69073981ab1075a81cb9075882bc1b81c6a065a8a9c1d20075d019a3068c01d3406ad81aaa0987418041cb92f53588c1d35070ec1c75224074d01d647ac77e 0x5d92882c107acfb6e88241eca2109061cee8ac10629c18a10639c007a941ea6078cc1e2d079f01e7d079b81ea7079f81be6079fc1a7f078d41ab8060a90f5017a5b97eb2e2eca53290501267fc062941dfc0ef0639418b194d753a04995abf6dfb16c113466b00db76204182b19fc5df85d591d4c681177a53c21b075d7b0ac1fec2109040079f01e7d078a81e73079f81e760043204043f05c81ea616377bcb87329072dcc4241327001e78079e41e26079bc1e70079e81e71079c81e6a1b71764c5fc19b1079cc19b4076a419b5141a72078a01e7c06aad90dd42c106ef419f700a532507294c82411270f716c07a804f5dd42b07c0c8c0079d01e75078881dfc079ac1e6c079b41bb5073ec1e6e076f41e231723c19ac066c81e26150b32e14ca41cba5329041be34c1db006ee7b6e8ca411f6001e70079c41bbb077f81df80799c1e68078e41d74079a41cf7079a81bb2076e41dff074d86bc5b8b178066a41e6b0768419ad066b85e4ff4ab41ce8063981e226b86b90753218041aaa06aaced41e6d18183b06081c88187c1b91f6fc32109047d9c9ee1fb0ec1086e1d8dce01cf8725001e6c079b41e64074f41bad068a9cb1ffc6fbaebf0ec1001e6a079ac1df8079841e62079b01e63073c41da7079901e3c0654218053c0a9818a47e26b6072f81cec5d8a54c32b041dc7bd3807c1f9a1ee8ca8166f061d00079981e6706ec41df4078f41e3e074dc1e3f079801ba833c078e002a5d5c106ea069058c02a54cc16018e006eb050c1e3a4384bb212f048cb33c749532a040079881e6306eb41df0078e41e3a074cc1e3b073a41e3c06e901e34077c41d3406e946845814f01d3c00a8533055062f41ce406ea41df206cb8190c860100642120490085322052d61294ca810ba8328052d03ec321086014b00074212041af900c874105d314ca81001e37078e01de5076fc1e2e078bc1e20074ec1e30072f81e31076801e29073f45d84d41caf0053203050a8ea4df72e9482410679403950d41073ac6061bceb4e84e801ca93bf3b23a20ba421804029d09c1078bc1b3c5793b1375078c119de89de01c3c060fc1b2a076aa1d294ac13a20b7421805488ec9fc51e8ec00078bc1e30076f41db70789c1b70075e1395bcdf801b3806ce9bedbe8183008ee0eb4eacea5b980076d81e26075dcdd0dddb85b94dd80078b41e2e06de01dbb076d41e24078941df6078bc1e26072d01e27075d81dff16c12b5270749cd901dbd078c41aed0ec077c41b7331bc437f906199ef9f994e59d81df2377121061842e02e47090841e2a070c81c33001e2c078b41b77076e81db40788c1e24077d41d30078b81e2506db41e26075d41dfea9dba8a0418646747f937518ee04881ca31200ba1212040e10e3ba3c52b05ffa536e8e81061a80078a01e29077fc1e20078841b69078881dfa061c93986060a41869001e27078a01db5076bc1dfe077fc1e29078801b68078841d70077e72e9d4a410fd064aaa1314ac13f90bb0fa0fb061bdedf2e9cca417b794da73a041864001e220788c1db0077e41dfa078901dfb077f01df4161120073f01db2078981b68060f41e01fc2077e0fd80078841e22076bc1df8077e41dea074941e23077e81d77077ec1df31600ff073ecce01db1078941ae106d9c183c07707e060e41dfc064f4eb81c790f6513060b860d3b81bef201c018600618c1c4186206c0f81720a3072b5ac50db67ae1a81001dff078801de8))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x1072e818fc0c1b4ec8285de5ce1ba4291c949d42dbfb2882410a50a60bc0a707d98007ce81f3b07ba01f3107cc81f2307cf01f3307cd01ee906cd01eea06db418bf22f37f6e6072e08c08b81f6507bec23b007f7777366e70a2078222001f3907ce81ee107cc41f32063e5fc1ca5dd4607e2211eb07907a061a81ee2001f3807ce41ee607b801f2f07cc01e2907c841e3c07bb81f3a07cc41f32078a81b3207ba018818bd4f06e8078cc60076321048b45b47a88ac1f621650700096534041ef7d96ea5b0418f5065e3a94c82410791fc1e6074075061941ebd001f3307cd01ee107aec1f2a07cac1bfa07cd41f2c071d01e7007cb41f2507b8818b84eb228073fd9a850661610fd96480403659101077a42c9c061e1af41a2d067fc1d2a1c842416f2070801d5595db5eddaf45d41e889c2a8190007cbc1f3007af41eb707c981f2707cc41f2807ca41ebf062d139c2e88901a27074dc5c099367a1da812fb61cca41fe873290419f9181873063b1ae1d00cb75304726100fec87040321cc41a5fc83a04007c9c1eb1072940321ccc106c0659bfb1cca41064a0007c901f2507ac81eac07bec1efc077d41eba07c981efd07bf81df61f963b3b2068811007531204186a1b607ab41dfaea76329041ba200ea875076e7a9ec1065805bc18af1706eb07ca99a01e81923875ca2b048d47dbe9484241001efd07bf81eab07a941ef407bd41eb307bfc1ef6079cc1ef707bbc1eac064888f02e0298010c858107ab018a14b4071b5ab07c42b18c01e01862073a05981a41929079d0517a07c8ae37296810779c1ee107507c945ac1f2612916a004310205e81a9c2594c6016fc001ef807be41ea607a801eef07bc01de907ab81efa07bc41ef2063f41dea2370b30a106bc81ea8097421804187c4af1ec066f4187d161481a292e7064901e6f5ed4c19f14419380d9421804b206b05857b463a4067c80321cc8196b873a07b1cc4241064cccb418f6168ec8752904007bc42079ece5c1931063d0007bc01ef1079e01ee707ba01ee907ba818754c18377a767c72c515581821079e4007bbc1ef0079dc1ee607b9c1ef107ba01e2c07ba41e7e061d9bdc890365952010fc076981bc183567a060dd9ec4cd81e5068b75ca2b04007bb01eed079e81ee307b901dbd07ad41eee07b941ee6079f018711e20b73218044846fc1ef60f900b753404025d4d01b97ca3b059f9f8c7233001ee707ba01e75079bc1ebe07afc1eb007ba41ee007b841e76063b01ae1079dc1afa061b06f0186dedc53290419f82b6063cd9f56f03f71da01064907cd9c419e1b94ca3b0461ba1b807bbd9e836ec06367132a14c82411ab001ee207b8c1eba07aec4ac4b46a9de5ac85d1bfbaa1d0a41ec87429045079a5fc4007afc1ee007ad81eb707ae01eb9061919afaa1cca41144a5dd5be803b2e141fea532907b21cca417ec07990007ae81ebb079881eb107ac81ebc07acc1eb4079a418bf6666e26599c36dd06016a21f2fdca219047853a21b0614e882c15d05d4c28107b80007ad01eb5079881e3c07aac1e7d07ad81e2a06fd41eae062e46a41917a1fe8183a06c989d9be9da818247b1073dc6a191d4c281506a4a1d8f120629c18f41e167c1ecedca2090403728941531a20b07b7084241060c2dcf086c1001ead07ab81eaf163fec53090468dd8fb2dd4a41001eaa07aac1e3207a841ea207ab01ea306fac1ea4079f018af071d84a01eb0074c81e70 (cond (Nat.blt j 20) 0x107ee41f2807a801fb107db81df7067901e3d064d41dab67542e525077f81fe4781fa507ad89c418e9065fe1d68c2c156b078d86064b419eb064a842b5223066161b294a8107c8edb294a812a0063bcfb818ee061c418ed07d94007eec1fbc07ec81fb307e901fb407ed41f6a077e8abc1fe6077edc063c9b063bd92e14a81001f61067a41929060063bc1844001fb807ee41be007d801faf07ec01fa107ee81fb107cb81ef507ec81f21079e41faa07d9c1df0073f81e2a66e427062101837067941f61064c819273a6061b81928063b8316806b070065065c41a41b0186f065881fe206e07f8c197407f8435d50601001fb607edc1fad07eb81f7f07ee01faf07ec01df5077d8ab4aa8007ed41fb607cf41fac07eb41fb707eb81f2b07bc81faf07e9c19ba0096540041cfa078c8e80192a07cac36e55201065321804254c86016c1f296e8063f41e330b852180418f600875270428080ca321804df0dfee5728ec107cd81f2e0b7541804196c062f418be0c1fb507edca881f2c07bc81ef307bacef418bf873ea2b041fb507cc4007ea81fa207e8dfa6a1cc824107bf02fc007ea01fa907cc01f7f07e801e7907e841fa207bc41f7a075d18f920ba521804029d49c1086d0406284007e941fa607e9c9ec029cc84107ea88883f81f6a07eb8007e8c1fa407de81f7b07db01f7c07df41f3227707eb85221062b41de2874a32b0614a8c2c1233417520a04007dd81ea506ddc1dbf36e101fa8001f7e07dfc1f2c07c981f7507dd81fa007ddc1e2507de01f700668c1ce4077b9aa04066ac196a07bd818f7063d4182907d902e95060107e881fa3eca3209043d81fa507e981fa7001f7b07df01f2307dc81f7307d901f7d07dd01f7507b901f6d066801ce1077b41deb6a507a8418f5063a819ab113841dba07e801dbb064d09bc18f433627284ba52a054868c2c1001f7807de41f2007dbc1f7007d841f7a07dc41f7207b841f6a072f81dea0053212042127076d81db726e26b001f7607ddc1efe07db41f6e070f41f7807afc192f76a321a072e8c82411c807df81f7f07df4d8dda950681635001f7207dcc1b7a07c801efa07da41f6a07dd01f6b07db01ebb07d904b43ec1f22063dd4a83f44841ce326700ba75504d060d4193d060b5db6e9681064a4036e9d01060e01835065f018f907bc0a1b9103ad8c402e8c94133dcba210904cc41f7707de0007db01f6d07bd01f6307d901f6607ad41830064e019797b2141f720c19ad0ea164064a04feca329058b0007da81f6b07bc81f6207ccc1f6c072ac1eb3062e8196b064f8393b2e8ca4107dcc186623d001f6807da41ef007d801f3107da81ebe072a41eb17fe062e01eb227667c0619419a9062b81dab23c064f02db2dfb16c10bb001f6607d9c1eee07cf41f3e07cbc1f680729c1f6007abc1e613a3064a81eb07ac0669d9e818b6064e818ac0618de882f08e8623d001f6507d981ef307bb41f3c07cf41f2e07d9c1f3e072981f3f065a84803b81ef5063a93f43c01cb623a0f56790e1062ac1a41e602419723277ab062d41862076a08e43988ec73f30c20669819397a10bb148f0027272d14007d8c1f6407d95cffb6dd4a41ea52109048e002790b30b00b2001f3f07d801f3707d841f380ba062b42e21ce886c10af062fc007cf41f3e07bac1ee507cd01f3507cfc1f3607cdc1eec27c0f80e606cdc1b70067063893d48c8e881d6507ad59d06065f803b6e541065edba01a38 0x1ba4c32b05da90868186a421a041a2557507af985d4c28100286a0a1ac1ff807fc828610a1881c73074c42863076ac1ef10a1901fb30a0f01a6f2251f30a4289069dc8ac7f03d01bf907ea01ebc066e4707bd419e3064d01a23064841a3e76a521a043d43dc1934ba5c32b043d419340708370fb0ac10a1c07adda904281ba4c21b0400a1902865076bc1ff207fb0283b0a0f0286607e841da607eb41da73a31ed1fc07e07be94808941fa2cba6439041eb807b985001ff00a0e4283a07ba41a2e07ee819bb063b41ee50028610a1881fef07fa428380a0e4282a0a18c283a07df8283b07ea81f220a0cc1ff0079e4e807a87e41ec1ef76f74b0201ee407ad872220853218041f7e0818a6069b41a2c066b07c01ff206d00283f0a1801fe70a0dc282807498283807ea01fa9066bc197510fe87bc197874a321a061a8c86812ef5660bc4800a0f0283d07fa81d231fd067d419300e80649c28620f300283b0a0f01da607f8c28320a0cc28240a0f42834075f01f780a0d41d7d07e90282d07fa81d7e37a1e41f307507bc41eba6f1ba7ca5b041ef207af41eaf067e8800a5423048a1757f079e019a5928cac107fa87e81eb05418b7069941fe1061f819a877f151f0192c0648c1a39068b003b28d41ecba30904ef42f851836d486016ad2cd6660028340a0d41fbc0a0ac282c07ff41cfb0a0b4282e00a5425055e41e72061e419a3066c4fb8ee82edc868c2c1065ac25d486016a93291d98b6df8cac17c842a76b521a061ad48681065d14dedd30cac1617420a0400a0ac282c07ecc282307bf01d6c07dd32ebf8ec163952f0708818ea0028290a0a81fb10a0841efa075a81f72636d78cac1c87e32b042067eddc418e40639c18e60028260a09c1fae07bdc1be4063c418a6061a2d530cac100186112a4d8cd8d400a08c282407ec41fab07fe81ffb07fb0282507ff01eaa07d801ffd07db01fb2068a0d886f86edd07ae41ea2069e57e5ae41ebb07a9819e367007db41f6107ed07941e7b1dce9f84e07a941cfb0dc531804196873d5bd465060ed1b18dd8ad68c19661e967a66c87c532a0568dff41faa1eefea542904f064c58c58b003f94d4196c854a056f8007ff41ffe07eac1fa507fd01ff507bb81ff607a901ff707d981fef3245b607fec1f67061f01a2a07e981977060f41c39065b418337645f83d0c87ea3b04183d081bba0639c187c060f9ff8007fec1ffc07e8c1ff307bb01d3c07d9019ef765062ec18baecbfa3b07fb2e82410dcb32804c86e82c1001ff607fdc1f7e07fb41fee07fe01fef07ccc1ff007cfc1fa52fe07ab1ab01eae079e419b64425f1193061f0a62b001ff507fd81f7d07fb01fed07fb81fef07cf81fa407cfe1528cac154ca32a041cfd07e958a0183006ede9538cac15eb623001ff107fc81f7907fa01fe907fcc1fea07cb81feb07e8019f62f907a9c1e7031ca01e73064dd7b0c86882c1fa321090403a94d412dca84f4182b060aa5ae0ca8107dfc18a46220e962180615328ac106ebe5bb2168154c832a07b23e8ec1001fe707fa01f6f07ef81fbf07ec01fe907f801f2407f841f3007ee41f76067b0c986885c0bbc1be14fe07fac3c4a981d81d2d37f064f41a90a83210904807cc0ed0196007dbc1f70067cc19a6063dc18f819787723a8ec1db8ea3b04edd92e0ca813f407ca41f22b6c832a041f292a60c007f841fe207da41fb807ee41fe307bf81f2a07cac1fe62a3063d01f2707c80a901f282a5216530a04007efc1fe007d9c1fb607edc1fa807b8c1fe107ee01efc)) (cond (Nat.blt j 22) 0x107d9c28ed32106bf0bccfe419c19ba06a88306a8019a24394762a22a32a50feb8680400a3b428ee0a39028e50a39828e706c941ffe0a38db841b2f09d9dd941b7a2a7474069ac00a3b028ed078b72e14c2412600719d0c400a3a828eb078d428720a3842860078ac28e406bbc1c419c1a3a078d89181f3a065f81fb60a1cc1881a819b506baffb294e41ca5ec3b05cf11bc206bd41a370747627600028e80a2f828e106be41aeaca5fe3b04197b6f77600e073e0028e50a3981e300a1b428bc0a2f41fb60a2f8283b0a2fc1e270a2dc287406ba818c1fbf2a57ad73c074801c6173d0a38ccc9cfc1ac36e58a0106dd54698f41b2a07df989c9773b9ca72a05424a0028e20a38c286a0a2e428ba0a2ac28780a2ec28380a2f01ae77c1801a3236b07985ad98d58a4c00ba871041aee06ab4283906bec1afd2446bc63f66b63d07f9c18c372a0e0107eb0ce828690fb0600dc8328041a6e06b88ce8b0e46780a2f400a2f828bf0a19828b50a2d81faf0a2dc28340a2e028b006b8ee728ca816666676680a2e828bb5a2873a50b0428330620db921804c219730a0400a2e428ba0a288286f0a0bcd89c981e38079cc1a7a0678188b72394ec107ef81fa40a184cc980c00a2e028ae0a2c41ee13730a2d428b40028b7069941ab9331c8ea73a055f41a345630028b40a2d41dff0a188283c0a2ac28ac07e94287d0a2b4282a077d428ae077d8286306ae52074d49d59261ce813c6273077ec28780a53218041df90dba96804bf97251065f0fdc307edc1f6b3711ec378b97c53b04b9800a2bc28b00a29828a70a2a028a906b9c28ab06bc4be800a2b828af0a0f028360a29428a60a1dc28a70a0901def0a2a0283d06acc1d2f26f281efe4eb0c1ae607efc1c2d260068ff2a14ca41077d0be8534197806bbcfccbe000a2b028ad077dc28340a28c2822077b428a62419fc077e0196007de0372a5a010a0d036e5860100db96204996a321a04197300a5327041aa8224feca529048e019f5064ec1ab306aa400a29428a60a0cc282d0a1f0287d07dd8287e07fec287f0a0d01aaa00b986704372e5a01067cc990032a1541063a01aaf069b81ffa06af01abe148d03c84b019f807fe480fdb968041c290097542041c03b81ebf0f42fe13600dca86041aa20a0a0193400287e0a1fc28750a1d81f6f0a1dc1ff40a1e0282db98ca5b041de40688baa14ca41101ff30709036e5da0100287a0a1ec28280a08828710a1c828730a1d01fe30a1b08d488c2d03067fd8c88a41deb23b12a07bf5707ee1925d4e8122906995cec1aa6062fc00a1e028790778c28200a1bc28700a1e81db907ed42872076e81fe1069f4edc8cc8848c02c81aee0638018e1601ee87a207df9706a94f0032105056f47067981cb3109739065881efa068a9ad6e97b0ec16f03fd6eeb87c32b0400a1d028750a088286b0a1b0286d07bec286e4c1aa107acc19ed07bdc18818ff22d2f6067b3fb0c824100752120419f06ea22c0028710a1c81dbc07fe428680a1a4283a0a1cc1fae076cc1a76076d0ec08b07e88a42ac1ae7062e418ba07b85dec1f775b7688cc1ee906785ee02064f03067a819ef07bd0fe08a800a1c0287107ff81ff80a19c2868076c41ef707ee41a710699018fb064e81ef300286f0a1c01ffd07fdc28660a19c2838074d828710a1a01ef607eb0286907ee0286107c94193b0658c1efa6ad0649c19283f6 (cond (Nat.blt j 23) 0x15fb7eea2815c287b0029b60a6dc29640a4f829ad0a6b81e7d0a6bc29b00a3fc29a806eedc24ddc8063803b8292e06f8c53680a0a01b2506cc3fb6e8e4106db89841ffdfcba32907fb70ca413428e70a3a400a6c829b30a4e829a90a6a829ac0a3ecd87f294ca414c28e987dba5a0428e60029af0a6c029370a69829a70a5e028b30a6c429a80a6a428f80a6841bb45403fb7141060affb7296410a2cc29710a5c8297307fc12841f6c06ebc292506ee81be156ffedb75904d06d95a9dbd8e9dce528c2824cb521090402a188c120fb2e9b14ac146106de036e99201edfcb8a05929c86810a1ab2dc8424186db72a040079c7b6ff16c10a2ea1b6d4a810a19400a68029a10a5dc29780a5a428a40a68829790a5e829721bb6ff2ac1fedba59042971fca752905ca81ef607fd7f2948241068b000a5ec297c07b9829290a48c29720a5cc287f0a5f429740a3c5fc4297507af4296d06e8048818170db96480402e591010b96428042e5906010fb96480428ed0a20b94328049d589cfb7aa1d4a4106baaa1fa96c106bedc811a81eb92334290b9621804bf41cbadbeca9a041ba95e70a0f41bb7542d0c86014664372c606ef803726141071381b3196ca72a051a3a9c84241c87e52b05f90007ad828f30a58c1ead1e5321ce81b4c873a043fb25201201b2a4622f25b94ac12060029660a59c1eb10a3b8293d0a4f8293f7bc0a5801ea80ba9648065b294a81b4ca53a04372592010fdcb480773faa681dc9fa8b06a5b94ac15ba4380076a400293c0a4f428e40a4cc29340a0b429350a2c829360e30ba0a90611dbd1a8cc85442c1b9ca53a056e040a2c438036e4ca0107384ca5d46810029370a4e0292e0a4bc29300a4c4ebd7f029340a4d400a4d829370a39028be0a4b4292e0a09c292f0a2b1eb01fbd0a4c028e506cec2d002e5d801069ec2e5af01cb143d17038a649832a048075c01cbc0ba0a2add8003aa0cc100ea8350510729dcb5eb029357aa0b9721805172e76397ca32a0428b97617275003fa0d41dc9fe8b0513c00a4b4292e0a2d429240a49429260a28c292706ccae6328ec14e406a893f53e828a30a18c28b5549832a045e45fc8654c28107006eb9c832a05c9059400a4a029290a2c028ff0a4801ff90a484287e0a48828b706cb42942981a780a7065b81b350a2819b81f67141a7e0a1fc2b82a01cb00f8081a3273e066f01b2b0a2c419bd0029270a4a028fe0a3fc1ff80a48029210ad072bc5a86bc865d4281b9ca52a041ac00a49029250a2c828ac0a3ec28fc07fd429260a3f4287a07eac28fe0a2cc1b290a30a8072801e6a075801cac0aa0fb9768041fef0a1e9cbfaa14c241071dddf0292577a0b6421805ccdcc9cc03f72da01b9fdc8a06db215281edc85390400a3f028fd0a3cc28f40a3d428720a3d828ab0a34c1b340a0b428f20dbc1988e06ba022bc7e4773071e01ab477436977607c27106cf800a3ec28fc0a28c28f20a3cc28f40a1c428f50a2078069adda1206ccc28f100ca53705980c06b981cf52c207207a067941b3c1400a3e428fa0a3c028f10a3c8286f0a3cc28a80a3d0282a0a3d828f70a1c0d9aa1fb0ec10985318051f8506e91dc5dbc00a3d828f70a3b428ee07f9c28ef0a1b028f00a2941bf70a09c28ec6ea06ceb6e7b22c107b97ba32a04376eca85309048063e000a3c828f30a3a428ea0a3ac28ec0a08c28e86e6074b9da8365c860106df90f11e11e400a3c028f10a39c28e80a3a428ea0a0841a6e4ab47773506df5da9da000a3bc28f00a1f428770a39828e70a2e01ff30a3a02865078c01f760a3a4287e07606c068fc28ea070b59f028ec 0x42a6507ebc29ec0a8ec2a3c0a4d42a2d0a8f41fa50a8f829ad0a8d81c690ea0b7076062c41882e01fb00a5a86e92065b85f1ea81c650a28c1e2206bdc1b36964a31b041bb32428b55fa06ff1f00642100428ba081af206ce13908c800a9842a620a7a42a380a8e41f280a8ec29aa0719839c1cdf67e0a4f4b0bb0a5de1d76cec10a5d3fb6cc2410a2a0296c00ba303047dc8b47d818b6521c30b061f714a81002a3b0a8f029e30a8cc2a2407c8829a40e106d6418b828967806594032d4dc17a04c1aed00ba53107fb6d4e41079d01b2e061dbf2e94e411ed062c42c5d8018af0a5b5187db52a07b6ff0ec10ab3e886a521a047b400a8cc2a340a6ec2a2a0a8ac29fc0a4dc2a2c0a8b4297c0a8942e42063ec1e7d077a42d828ab06fb1f81df400a8c82a330a78029ba0a8a42a2a0a8ac28b90a8b0297b0a8901c370b806440299fa81826b53210905e903dc192b0a89c29ffedbf53b042885bc1a829e0070f428b317a0b307cd467aefcba5090402e940c10a8fedb50904296387db53a042a2a0a8a41dfa7766e5002a2b0a8b029b30a8882a230a8902a250a5d029fd061e1ed01abe00cba37072ebd4ec106bef2cc842410a20a4fa1f6cca81061fc26b50a8941ba60a891b81dc400a89829ae0a7f829ff0a5bc1f2507fe4282b07fb436e9ca01ba3c50b047cc00a88c2a240a6ac29fa0a7ec29ec0a6e429fd0a5b02a554ac07e8818b909eeddd81d380a7c41b73741a69070c000a8882a230a6a829f90a7e829fb0a7f029b10709c2a01d541a17a9341b8309606df1c070bc00a8842a220a6a42a230a5dc1c260a7502a01f67060f42a25002a200a88429ae0a6a029f70a7e029f90a29c29fa0a5a429af070942981cd2062d8bedbfeab05706b0ea0a288186a0d96bea150e410a6c000a7f429fe0a69429f40a7d428ee0a79829210a7d829f70a7bc1c1e91491ed829fb069f01c2a0a6981a63873ba0b041b76071801b6c5b9078e02874068c8196322eedcfa3b048841db9077cc1a7bfedca09048b53ca0b04c87282c1072061c8292e061c21f70ca810029f60a7dc297e0a7b429ee0a39c29bf0a3e829ef07cdc29f00a4fc29e80a69468018ac1bd77d4fe06f881baf06763a0708c182a0a4b036d4ca01068ec286d06f10a8889c1b6f00fa835072d7e8ec1078bd7069cc1db10029f20a7cc297a0a7a429ea0a38c29eb07ccc29ec0a4ec36e94a0106d842830064e01aaefcba309041be4278076b87801ae60029ef0a7c0297d0a5dc29e60a79c1eb60a7a029650a7a429e106fd01d7fb6e62413af4e3541fba1053a0278fa87539043294860118297306fe56e81b660a3a580a6c8d278001c859c00a7a829eb0a5c829e10a78829ec0a78c29e40a4cc29bc0a5e41c01fb61b146037507cecbfedba09055fedba2904506fd7b6fea2c1fedb859049fa853290419721c1b2c0a2f000a79029e50a5b029bb0a6b428e80a79829be06a063e01b2a5a6068aa1d6e82c1875ba2b041a3006cc9dbc1abf0a0e92d92e582e5edbfa5b0470616c28a50029e00a78429680a6dc29b80a2c429e20a6e41f210a6e829290a6c818761a706a901bac06de5127206fb7e9d90e410a3d429600689403ea1d4163b67ea2c1281d7b063c41db506c8ff2dd4a41cb7fa5b046acaf800a6e829bb0a5a029620a6c429b20a68c28be0a6f029b30a6d029230a6b0180193f37b0743218041836101cf2071d429b4073d41d3907de5b766079e01bf206da81b720a0c51e0ed41d384ad4b03cfeee9ff16c1))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x17ee065881ff40688c1d6d0e1134002ab40aad42a620a8f02aab0aab02aad0a4ec2aae0a7f42aa6072e419c28ed128502869072818901ce1404a4f0a9902a6507e842a671c1e640819a20a2f819700aac81f7307edc1f7407ee5f801e7b7b2002ab30aad02a610a8ec2aaa0aaac29a40aab01ff40aab429fc1261276237a10729cb241e7176c07280182e36006e81edc1ee607fb4296707a900329454107edc912c0a7a21f6e8e810aabc1fb4732a10b041eb200ca1030428bf002aae0aabc2a3c0a8d82aa50aa981fef0a4d42aa80a7dc1cb30610a39c192b12238286307c8419ef0a28c28e207df04b428be0a79910a7901f6e0a3d87fc5b041eaf442aab0fd8428041faf079cc1fb1002aab0aab02a390a8cc2aa30a5f029af0aa902a2107fb029f40fe5fb77906d841c7f229079a43764071901c78079b41eb50aaa41fb67af06ddc1ebe07efc1fe5079dc293f0a7841e7c125fcba5190400aaa42aaa0a8dc2a310aa802aa10aa8829300aa8c29f20a9ec1e3900cba7505e8c1f690a2b4196212207e9c1e340aa981f6707eac1a3607da01fad84db73a041e6e3c00aa982aa70a8d02a2e0a9f42a7e0a9bc2a3c0aaa02a7f0aa8029ef0a9e01cab6428bf0648c3e860a6b0283b071c97d802e9d4410fa07be02a690a9a9cedd92d4ec1070f41cb807fa01bea77f07d941ffe0a08c30a1e428a90a09828aa0fe068c8296886db73a040081f701210a6e840a59800aa842aa20a8bc2a290a9e02a790a5c82a6a0a8dc2aa30a9e81fe20a4a02a7b0a7a82a735028ba063f81d3d076f01dbd12307fec1de0070c8282007698a0a1b8287607bd17c41d621200678b2e9486410e486db53a06636d5281078f01f3e5f184db53a041eb0077f42931102a30864a52b05d9294ac10a4fc1c340e50e4002a7a0a9ec2a710a9c82a730a9d02a6c076cc1cb3073dc1f380ed8428041c660e30e2002a780a9e41fe30a8982a200a9bc2a700a984297c0a8b82a7a0a9c429ee0a3fc2a7207ee829e10a89c1c7d2c28b1063d42ac1ae0076c01d34076cc1db40a6a41db60fa07fc8036ea0810718c1c281e707fd81ca4075f18e43b001d4c80107ef02a740a98c2a29074a81b795bf1840749c1ee0064801d260a6e428f100eda94041df507ad01fb407ea429290678c187f74b532a0400a9cc2a740a9a82a6b0a9b02a6d1c1d2f0f50709002e94cc10db002a710a9c81fb206cb57d81f3d0779800a9c02a710a7f829f80a99c2a680a5842a390a5d02a6907ec428f70a9a829b90a68428fb062b81eb6feba5390418fd078a81c220a3a82923078b428e8077bc1cf907a8978800a9b82a6f0a7d82a650a9982a370a5c82a670a9a029b70f400fedb5041fc1ac18ea704074a42a680a5f82a630ef7fa07aa45d14070e41bfe0a395ecc1981c7a6d6dc1b20feb875904ffd842106d8818aaba5fc3b0418e50b50638c29a1065002a6a0a9ac29f20a9842a620a4ec2a6c0a98c1fab0a99029b30a8f01c6f0f00bd07c0680be0a5c18065d0689ec01c6b0a7881e28071dc21444188828bc0708d88c2a6f0a9b42a6e002a6a0a9802a630ef07b067065cdebc3ac2d7f294c24106f8908818e20638000a99c2a680a7bc29bd081afd1079400a9982a670a7b82a3d0a8f8293707e9c2a600a6bc1c6b0ec0b90780640638c2e950a5b146a3065c05f8d0719c29be7c1e24071cc1bb507a881b3c0629018e0062f87c8fe403f28d4144297d7c297b002a64 (cond (Nat.blt j 26) 0x46cc00ac882b230a1b42ab00aaa82af90abe82afb0a9e029a90abf028640b50a4ed880a801d3a078f41d3c074f81eb20abfae63152c17af0abfc1fe10073211041e24077ac18b026e96da84a059261ca8107fac1be90aac428211c3fb2a601074fc9f55aae76a1281429851a0469c2ea50a01a94c53b0400abe02af90aa982aef0abc02af10a9b82af20ab0a4c41df9074f0182b224a87c51b042922842c51b050a61c681d9ec84a042a730d9432806e531cec1002af10abc82a7f0aba02ae90abcc2aea0a99c29780abac2ae30aa8029029eb4b1074a419b90a0dc1f2c079b41ca90aa902aef53e0abb49c41d3306b818d81eac075d829a5002af00abc42a7e0a9e02ae70aba02af20aba42a660a0c429770aba82a7f073d428c29292d7b89b41c600a2f5cb42960281d2a071a41d2c2720a9e47074a02a21078b828360aa8c3522073f53d09a01d3206eec207aac29a40658c19ac07ef18d41e65636002aef0abc02ae60ab9c2ae80a0c02ae90a9f8306af81e6b635002aee0abbc2ae50ab982af00ab9c2a640aba02a7d0a10749829ff0a0d01aee0aa8430a6881ea9ca85319041e6906bc94e81af526d06af01d2f002aec0abb42a7a0ab8c2ae40a6f42ae50a98829730ab982a7b074901e2a079b01d7107bfc2074b81d306311f806bd09c99b800abac2aec0a6f02a611b726b061b94e11a81e60066a000aba82aeb0a0d42a780a9c82ae10a6ec2a600a0ac29710ab902923267070e819f40a0d829b626027026a17126206ed41ceb22206dd41be907294f2b307bf42a7d08297e07a941c3906dfc1cf7073b400aba4193cec87439041cf5073ac00ab9c2ae80a0c82a750aaf82abf0aba42ae10a48028b47244bd072cc1b30073d01c360a0b42a7a62e065ec00ab982ae70a0c42a740a9b82abd0aaf829b70aabc2abf0a8f028270a5b42ae00a8bc1ceb0790a3fc19631390f913a0660a0c829ec23c2028b3723067c07f81ce70a8f81ea4073cc71850a5c41d41f2c065f82c02bc1c620a494abc1e250a9e42070d41bbb07a84293e0a5e8293f06dd41d7007be58e400ab942ae60a9b42aae0a8ec1b7b13f2630a7ec306ee81ea00a4f429790a4fa1f6d5281075b800ab8c2ae40a9ac2aba0aaec2abc0aaf42a2c0aad42935071f01cb00a5a400ab882ae30a9c02ab90a5a42abc06df84cc29660a7e029fa002ae10ab882a6f0a9a42ab80aae42ae30aae82abb0a8a82ab30740a3e82a71168066902933070d41c7a0ab9828a10a9d01bb2002ae00ab842a6e0a9a02ab70ab8829670aae81ce50730a3e44cc18020a2b47e02a38073b45884b058c296407be41c3a064cc28260a5d02a73079ec00aafc2ae00a9b42a670aad82ab70aaa02a750ab842ab80aae42ab1073901c828f81321337c29e52c58458820a9bc2aa30aa902aa5073842aa60a8dc2839073cc283e077d000aaf82abf0a0a42a6c0a9982ab50aad829af0aadc2a340a5942ab80aac01ce30710a3dc4c43c44c8991e0a0a82873234066e0a160fedba190458019a597ba54a04282a07bbff294864107fd4296f0a08e59294ac107e9c2a6d0c3d02a320fd072f3e9d08641079e800aae02ab90a9982aaf0a8b8293f0aac819b2066901f78066941ce57b6875ba1b041ce0079f82ab5fca5109041fb9002ab50aad828200a8f42aac0aab42a7e0a6e42aae0a8ac2aaf0a7f82aa7072e81a03a04a550a08429bb22b0a6bc207bc01d6607bfc1e6b060f42ab31f20a7e02930071b8183e07ed01ef4 0x12ee076bc286a0768050a4c81c310ac99fd430adec28a0066ec85109041f6d07d8c283e5950a1bc1d7a5018b6002b7b0adf02b720adcc2b740add42b6d0a198186306db01d7a0973108041d787b307cec18c1f6b002b790ade82b700adc42b720adcc2b6b0aca01dbf7fc07607da93002b780ade42b260adc02b710aca499428e02e62ee0658dfed9e000addc2b780ac942aff0adbc2b700abb44a829b00b26752f50a80617c1d2f076882822b98c53b0420aca42b272632e46760658400add42b760ac8c2afd0adb02b6d0a9982a790adb82aeb0a7f02b6f0ad9c2b24075e84a029ae0b06732f22f3073942994d5f741d2d063b81da00a0801c81f250750a0d5a0abb4a0abb17882a610609c28bc07b076ec2d90ca01142b72060e41d73074d89d6db2a1281381f3a0a0d41f640a89c28ad07e9828af282d884201270b6c842a049cc19780028bb0abf82af80ada028b20770a2a01f3e07d84b3c9c47f01d3294ca73a041d6e0dc942806a5394ec122e002b6c0adb42afa0abd02b630ad902a3d0adb82b650ab8829f30ad982b3e0abecba81ff7075d81a41efc06c0a0b02b382f22ec00db96404af2e5f152c1061e02ab607df41d690a29029fe07cec8075b721394ec10c1da0076bc1db70a3f837210a0107cbc00ad9c2b680aaf6db29d281143fb2da010ab93b2e6164106a002b630ad902af10ace82b3b0a8d02b3c0acf42b35075b4ba41d65b9ca74a042ae106e429731a061c6942c10a0f02b3e2ae07cb8282db9ca73a042862227061c8ca5c4281b97c51b0400acf02b3d0aba82b330acd02b350aac829e30acd82b2e075981eec701ffc061a15b81d69060e829660ace8aa82aed0a0a42aef0a0fc1f230a3c6e72a12810a7d42aba0758c19ee1f146c1002b390ace82ae70ab842b300acc42aaf0a1e829e00accc29722b62b7072a41a33101d25075c81cea2b1075981d6d1429b207e8c2afe070901a270aba82826074e82aec067dc1fe4067d82963642b3707fe4283c06197b2944241060d81eff002b370ace02ae50acb82b2f0ac802aed0acc02aad0a1e029be0acc43a829706352b4068c41e720a2c428b612e76ea281074881ce706fc8ab81d630db8628041e3a07dfc1c200a4a81fe0073a1a98292b268002b340acd42ae20acac2b2c0aba82b2d0aaa828750a6ec2b2e0ab8c39c296d632068b81d6c079bc28ae40190f201a2007fd01a2138d0ab9c407efc6566075865b6e1281074f1a901bfe0acc4a8767ae128167807ffc18028350a48090aac58002b310acc82abf0aca02b290ab9c2b2a0aa9c28720a6e02b2b0ab80390296a62f068ac1d69079b028ab341d6b075b4184c1419fd07fc4b282ae407b842b2d078d42b2f27f4c1ffe06ff02834210072e767b152816760aa9de5828fe0aabc00acbc2b300aaf42b260ac9c2a200ab942b280aa9429b60aca42b210aaf8388296862d4ef854a53b041e67075981e690a2a0a98ba53a047182ae00a4881fb8072d41b350aa9002e614c12b22ac2a40a1cdab95841cbb06fdc1ff907cfc1cba07ab029e007fab67a9d2816428f90aaa910aaa32a1442416750a0b4365cca01002b280aca42ab60ac802b210aae47d49d81e25063cc00ac9c2b280a1c82ab50abf82aff0ac802a7d0ac8428690ba0a58078c6b82a7e1b7072bc507ec800ac982b270a1c42ab40abf42afe0aaf02aff0ac8028680aad42e4293f624074f81e610a2802e58ca01072f41d3007ec002a144c10c7806aea5b14ec1)) (cond (Nat.blt j 28) 0x10afa02b750aef82bb00abac2a6e17a2db941ffa73a06cf06c099bf150c24106ff0282d0a98400af942be60adcc2bbc0aef42bbe0a9b02bbf0add05e1b8c7fc1afd2201e8073f400af902be50adc82b6c0aeec2bbc0aad42bad0aba02be60aef41a3a0ac842bbe0acb42bb60adcc1de91775429b0363069e8eac1aac21b8bfb726241066e860a8d82bb00add82a370ac905b81fbd0adcc1cbd0acb82aac07fd81cbe0ac984072f049c8bdeb9d8ae86c1072fc1be207ff82821074a01d3223707ee81b79070a01bb7fedca19041d20077b81bb807ef81b7f002be00af842b680aedc2bb80ab902bba0aca41aa8076b01d7923106a8c1ded0ab9c2af6074bc1d3afcba319048e400aef82bbf0adb02b660aed42bb60af802bb70aee02bb00778c5c429f73c29aa09af029241f20ad95eb02abb074c82ba40af8c00aef42bbe0aed02bb50aefc2bb60accc2bb7089909982b340a48c1d33002bbc0aef42b6a0ad902bb30aed02aad0aef82bb50acc82bb60adac5bc29f534cecce4ce81d2c360070881f38077a4021d4dc10accdbe430adb82921649732a041d300acc4d801f624f3101d750a7e400aee42bba0ad842bb00aec42aaa0aec82b2f0aecc2b68076f8a3383363372a5074a4cf41cff06ffc1f35077982b31202b30cb9ea8b04cf8ce01b81f603397a70aab81ff44260abe02b6c0aba02af9649752a042b231430acd90a54c6810accd0a82b310acc000aed42bb60acf42bac0aeb42aa60aeb82b2b0aebc2b64076e863340acb0cec1f3d0aaac2b690accee721528106fb8ae02b290acf5e8800aecc2bb40aea82bad076d81bc1c682b60acf0adc00aec82bb30ad802ba90aea82bab0a8e42bac0ad841d28260066fbaa14c64107db01f260a9941beb06eac1ceb064c800aec02bb10a3ec2b3e0ace02ba70aea02aa10aec82ba90ac982a370aea82ba20acfc1db51630a7a43adab8cb83842aaa57007a0a3f01e03069e028f607cb01d68064a41dbb0ad8c8e57f4cd8bb41981e610abf0c983b2a5a010a9a41e2706607f8828e90a98c1f6a063ad7078801b4c8000aeb82baf0a3e42b3c0acd82ba50ae982a7f0ad902bb00ae9c2b240aea028f0062902ba056a076cc58429e700ca951043a1aac2f81dcb2342382360b96408042b230a9e029f0060f8182b077c8182fea872190429250addc29c28f000b432404307de02ba8061bc1da9075b09a8ab2d321ca81077dc00a3cc2b300ae8028ea26496ca73a06d329ce81265266267dc9fe5b06a5b94ec10768c00ae8c2ba40acc42b2b0ade82af90a3902a2a0adf41da81360a6f02f9a84c80c841cf30b4069f41b4d069bc2863069c02076c01c41a71076b01c6e0ae84bc41da40a1c01a610a298282e06c068002ba20ae8c28ed0acc02b2a0ade42b7a0a9cc2aa60adec2af80a8a42b7c0add02b310769c4d429bb0bd6a03200b3069f15881b028ee0a1b0c076069b828622c2b350abe81a60068fc40abe57bc2a6e060d028e9077a018253c1fc2a130ae801867076841d642a341dea8421907aa10c64107dc42a340a2e81fb30a2f173c9f902a20669c00adfc2ba00a3a82b2d0ac9c2b760addc2a700ade02af50a898bf41a790a3ac2869073069ac283f201a3d0a0a81a3c3252ff54bc160abac1fb27f20a2e42a330818fb062801f707400adf82b7f0acb02b750add82a6f0addc2b780adc02b2d00ca851042868068ec2828323 (cond (Nat.blt j 29) 0x42c360afcd8801e691f70a9f42d41ac29ff50181d88f88cc0fa01daa009853405206cf437294e01b7ca53a04ca02bbf2ed94ca53a043b4292d075ecd84e0aedea1fa16c1181a2a06ff019240b73108041e3dea831090403fa1541429831a04cb83b800b0e82c3b0a6942be80b0c42c320b0cc1ab00b0d0297c0afa4292700ea8730418eb062e018e70b0dc293cea85109044f90e61468113e0ea0a4a8be0caaa539cec100fe87507f9cc4241002c330b0d02c2a0b0ac2b240b0b02c2d3b910bec1fbb4860afb050709c00b0c82c330a5f42be00aee82c290b0a82b230b0ac2ba80aae42c2c0a5d019280b0902be15ee078dc7942a6b0a30a7f8ec59076dc29eda95321905cdcd72f3ae3af076841c77078f82ba90a6881bb8061801dec061841c6e0aea0edcec436e54e012b73a807ee1ec8ecc1cfb0a18c28fd06ee8807092e57286c108bdc5067c82bb806ddc1c2a078c82ae3108002c2e0b0bc2c250b0982c270b0a0ca5442812f6062ac00b0b02c2d0aee82c230b09ae7214e81b9c753a0419ed7600aecc5104e02ba75670aea400b0a42c2a0aedc2c200b08c1cbd7380aec9ce81b71070901e2c0aaf42be473f742ca1b061d7286c1d9ec74a042ba31340ae9558c00b0942c260aecc2bad0aff02bfd0b09c2bfe0affc2b6e0afdc2bb41b80a8f81d81abb3030aed420a5d818340768461c506ce4823f169075ac2ba6078c89d89ac1c6b0acec9fc00b0902c250aec82bac0afec2bfc0afb42c260aff42b7a0ad842bfe0adb42ae50afd82bb30a8f01d429f006ae818732c8dc2064ec2bb42ab0a3901874061dc197b0afa01af10ada82afb078d01878075ac1c6a0a7c81e310a0a88f8187f0afb000b08c2c240aec42bab0afe82bfb0abd02bec0aff02b790aff42b6c0aec86d82a3c07406ae4a0a3b429be2363a90a290816726f0c1832641d310aa981d733a1071a41fab3a62ea078c028f02eb23d329750a042bf1002c210b0882baf0aea42bf80afe42af20afe829620afec2bf30aec06d02a3a0722028eb06dd01af400fa7550403ea154123fedbfa7b049888e06842b7f07ef01e2b0a2f9dc41c641a20a0c41e2e070aa10ae86c10aac4695ff89ddff498c00aff02bfd0aea82ba40afcc2bf40abb42bf50a4f42bf60ad942bee0aeacdec1ab23e30a3981ce0077a01cb876c4ae7a126d072c01e2910f9120a5b42b7d0a58c2b320ae941c6207ee81ce90a3a42b34276064801ba60b08c988282ffcba109041bf67fb0aabdff000afe82bfb0ae882bf10afc82aeb0afd02b631ad06b06ac1e6f8742bad5c2a7d101cbe077989ac1e270acc01c60274081fb807fc82af00a0d82b76075d1c002bf90afe82ba70afc0293a0aa802bf306cccd2fee150e41002bf70afe02ba50adfc2bee0afbc2ae80afe42bf0069b42a7e0acd02bf10ad801dfc1aa06806ab41abf6dbd5a0a9a82baa0a9ac2b381a20afd540a9e84ec98c2b354c1e2406cc41c3d075c4183e07090372e0a010a0c8807ed01c761c283698c532a041838edcfa5b041de7fa54319060ad4c6810a397e94c4241002bf00afc42b7e0ade02be70afa02ae10a9dc2bea0ace41df51a306106a9946ee4c2ba3342a730acb8c077f41b2a070d81d6a06ff41d600a0b0207eb81fe8071c02aed1f706fc82aec1ca002bef0afc02be60a4c02be9fed985907b67ee2c107d8ae1fe96c1fa542190400afac2be10af901d6406fd801d0c4c10a9f428bc07e914c7282c1002be7 0x113a499998a0021cc9415b80628ee7faa2815b400d876204e8589c29b2079b0dc45873ca2b042c6a06a925b214a8106972562a7b70b19b5d7a8ac1002cbe0b2fc2cb60b3802cb706ff98e18b56858bc1e3f002cbd0b2f82c6b0b1942cb40b2d42cbf0b2d82c330b2dc2c6c07343c0a9e02a2b0aff900ae8c2ba70fedb48043fb6da010aca82ba700dcb42040372d88143d2c2c6c0a7f82c6a130b4ca52a06d31d4a810a7f8dd41801e24070f81a7a7efdc7ea5b042c3f764ca2b041faf36012ab9fed8a042af8d87ea5b06d361ca81b4d873a061cb286c17ee072902ae6070e800b2bc2cb00b0f42c370b2982ca70b1942ca80b0941b250acd82ca90afe02ca10b0f82a7b06d942a6a4337380699cdcc1ba9061b82c2d077a8cec4f019c29f61ab36e069002cae0b2bc2c3c0b0d82ca50b2982c770b1902ca70b0902b350b2a02bf70b0f41b640a9a50737069981a21d532109042a2c06e9c1b1dae94e810b1e81fe1077c81dfc077981cf2068b429e60c29a442a4300a7cc4e41de70edcb6804ac82c360b0d03102ca90b2a000b2a82cab0b0e02c320b2842ca20b2b02ca30b2902c7c0a9d81a42c780b0e82c6e102c310ae861f294e810b0d42ca72b00b29a1d7282c1002ca70b2a02c7f0aeac2c3d0b2802bfd0a7a1cc02c752eb0a8f868cc96da53a045068cc2ca33350b292a1f54ec10a8d7b6bd4ec1165b68ca810688400b2882ca30b1e42c7a0b1ec2bf80b1f02c74068b76a1d4241feda509042a30002c7f0b2802c2d0b09c2c760b1dc2c350b1e02bf506bd42c790afa02c710b0b82a6b06cd42a3a0778829e30b0c82aba0a7901de307e842c300a9ec3d82782a6d33d5c1de60a7b908c2f42fc29e633e645ec29f90b1a41e42c2a0b0a000b1f82c7f0b0982c750b1d82c340b2802c770afd029bf0b1e02be70b0b543fd0a8e429ef062b45077e8280b88b3fc0edb968050842b690a7902a340eb9648043c42ae0082a42c270bc0b0941c240760aab829f6178002c7b0b1f02c290b08c2c720b1cc2c7d0b1d02bf10b1d42c2a0a8d83c818aada5321904036a15410a8a429e82ad3214e8118037214c132f0ef29ed42bad0aab61cb686c107083fb684241002c740b1d42bfc0b1ac2c6c0b1d82c6d0afa82c6e0b08ca07606ea01dba07ae42bfb06da81c2b0a3d321f696c1061e01efb1ee1f696c107f8440aab81f6c0a8c371fe96c1b9edc8a0429fa0a7f800b1bc2c700afdc2c660b19c2c680b1a42bfe0a8a81bfc5ac07dac28e55750afefb63e96c10ae07b0ae901bf60a98400b1b42c6e0afd42c640b0d82c230b1bc2c670c1ba10adac2b6f07d841f6600db87604192e075a42af40a6f02b300ac07906fd019828f10a79829eb002c6b0b1b02bf90afcc2c620b18c2c340b0842c6d0b1902c650aed02c3d0afe81e701fe0aa902f02a3706c841c870aff82aa60aff02a6711da430a6f0187a0779c1b01b4aac1b7fedcfa7b041b4a901db077b0afac1e770a2f0ac01cb00a2f4b901dba0ae801d672bb0acb86b87b06d029e90a79000b1a42c6a0afc42c6b0b0b42a370ad801db0002c680b1a429b30afd82bf00b0fc2c600aff82c610aef81abe0b18829aa1fb0aa842e41bc40afec29ad0afe42fcf98facc90bbc2bbf4018fa0639cbd829e206fbc590c9a5b294e8132732632833a0e4e87fe5b041e65002c650b1982bed0b0f02c3d0b19c2c3e0aeec2c3f1f80b606c0617633e308fa0bb0bb82bbc0b0c418e4002c640b19429af0afc82bec0b0ec2c3c0acd42c3d0aee81aba0abac2c3e0a698193a))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x167e3bf1a80acc818000b5e82d7b0b4a02d220b5c42d720b1ac2d7306fc02d740b38c1eff0be0aecdcecf88186f42b0a729c942aeb7421b80a40b1dc1b713c2ac2cb86a40b5f8c002d790b5e82d210b5c02d710b1a82d2f0b5ec2d720b5cc2d6b0ad941d29242c6b0aba02ae90b49429c1dbf0b1c02d230b0c429210a3a1991a85ac41e751c5071bc19830849c1a01a55a400b5e02d790b3b84a42b220ac980127fdc7529059e559800b5d42d760b4ac2c6d0b5ec19af11d8e886c1002d730b5ac2d6c6b00a1bc2c6b0b5e47eb72884241635002d710b5c82d680b5a42d6a0b39c2d6b0b48049d3c02c3d00dca52042bf80aeb02ca6073f02c720afd43fc2c6e0afc800b5bc2d700b3f42cf70b5982d670b4e02c730b4942d710b5a02d690b2e04941ef4073fc2ba8730061901f1be82ae048dd81e7b73f6ac10b1ac032e88c10b9ba3ca2b07f694ca41764ba2b041eb0b74ca2b04196e072f4b0aee01eb00abfc1cf594b653a042affb75ca0b059ec032d944106bcffb7196410aef433828610f40b19c283e0798818390b0a4183c668245ca1b714a81002d630b5902cf10b4e82d3b0b19c2d650b4f02d3d07ba1c90eacdabb73faac10b0fda9d8b1de018387f567a0dc6418042d6c06a065d41b240b3a81d3c7f3060a42cff532ca0b045b42b72002d3f0b5802d360b4e43d42ce967c0a6fc2b7b076002d3e0b4fc2cec0b3982d350b4d82c620b5802d370b2d02a7f0b4e02ced0f44bd0addcfbc1adba52f03893882c2a64fa06cc38c183424d941a043a20b3a42af50b39d9802dc183506bad985487282c13ec16a96dc52a0400b4ec2d3c0b4c82d330b4f42d340b4d7ea1d4a41a87fa5b04183063c002d380b4c02d31fa87329041dc2ce20b38000b4d82d370b2f82d2d0b4b82d2f0b2b02d3007aedb842aa50e7064100321d8813ed0edc7680450a19800b4cc2d340b4a82d350b4b4387721d4a41da52109041828002d300b4c42d270b4a02d320b4a42ca60b4a81eb56bb6b17b6a1cca410aafc60b800dc8510430b1921cf68ac14d45f067e07ab800bffed8529058b9ddc00b4a82d2b0b4842d220b4b02d230b4902cb907abdaac0214c94167376eeda210905fff1d768ac1002d260b49c2cb40b2b82cfd0b3f82bf70b4a02cff0b1f02a670b4802cb507aadb9cdb8edd30a9dd2a82a6d4ae664da8532904d8428ad3690eb97680428e20aad3b694ca41feda3290403728cc1974da3b04f4890a9bc1d83b725a010b1b725f696c1b4c973a045973da2b07fb688641feda209059919959ed9990002cf90b3e82cfb7ef7e13c00b3e02cf90b3bc2cf00afa42cf10a8e42cf20b29ccd0cf028b6fedca29042ca2853ca2b065f721681002cf40b3d42ca20b1f02ceb0b3b02be50b3d82ced0b1a81b6a0b3b82ca30aa473079e42b2d6b533c3a50aee82bbe65a0ad8c2be06dc4783b2b4c753a059f82a6477106fa42c6128c964ca3b042a3947a6304770a1e818b13f006ba4037258813e5d328ec1076ed8d42e5d0601070e6d365ce810e5cf28ac17e37b50c00b3b02ced0b38c2ce40b3b82ce50b3982c7b070b19998ed8d98dd9b58e02d904201002cea0b3ac2c720aeec2b390aef01fe40a1cbb71d4a41512e56a400b3a02ce90b1d82cbf0b3a82c3e0b3881f82b21379359ccdccdc957be0d8ed875290557be5a7002ce60b39c2c6e0b2f42cbe0a6b42ce80b2fc2c3c06cf02ce00b1d41f01e6b0aeb0b36d35d4e8137036f (cond (Nat.blt j 32) 0x46b403b721811af0b4d03ec3fae5a01b97ca4b042ba60a4c82a2f1ac075fda32190490edc748042cae1f3002df90b7e82cfd0b6883b21da01b6c874a0468723b696811a9feda309046842d2bc84da3b061d368ec100d87450610f686c1842da1b042b2c2a027f002def0b7c02d7d0b5dc2de60b79c2df10b7a02d650acc02d2c0b7a42d7e075d02baa0aae819fe1761f11774330acf85941b02ba64782641744770b6ec2b7f1a047b069b45f41a2824192d4a7b6c873a052941b02d8c42010edc948041d76c96da5b045de597686c1963da1b042da10c963280400b79c2de80b6f82ceb0b7a42de16b10aff4b8c1d7196d853a045c85e61d7686c10b3ec00b7902de50b5c82d6c0b6ec2dad0b7982dbe0b5c02d6e0b2eee5b292c11710b6802d730edc868042daf075e000b7842de20b5bc2db80b6e42daa0b78c2dba0ac882dbb0b6cc2d701770aeb41901d660adf018501e21e34251ee0b5b02d6a142da12828261029bb06be02d710a7d02aa116e0a79c3221075a46ec287f0b6b42d7d0b683b7e9da81002dbf0b7802da80b7842da5067942d7c0b6b02d7e075d42da1002dbe0b6fc2d6c0b6d42db60b6dc2aff0b6e02d6d1740aaa01841d630b5c82b7978d1e04221eb0b5a42d670dc85380460a0882d6f087f42c656e30b3cc2cbf002dbc0b6f42d6a0b5902db30b6d02cad0b6d42afd0b6d82d250b5ac5c82aa6075842d701be4200a5e82d6e00cba13041def0758c1d2e074c2637152810a18829ed0a9e82a30076d613714e8116c0aac4d845a06f428ad002db80b6e42d660b5802daf0b6c02ca90b6e82db10b4b82db20b59c5b94dc2aa26c1d3d0adcc70a5d94d84f14f02ca41f83bf077b01d601b2b9dc54a065f714e810b6891890fc1f7a0abf43b650a010aa88aec2d32851ca0b04293c0aadc2e5cca01002db20b6cc2d600b4e82da90b6a82ca30b2d82dab0b4a02dac0b5845a14c42a7c541d370b5982b6d482c780b1f03dc3e0193c0b0842c7e0f90fa5360098544042a71342b22074e02bfc0678490abe08f82a7eb6c754a052cc1d3a0fb06dcc1da4b6dc74a042d38b6dc84a041de21a7842ca1b0610f286c10b1801da70a6fc2ae826323b4aab6d842a043e03a7613a8ec10739c00b6a42daa0b4dc2d310b6802da10b6ac2da20b3fc1bff0b68c2d3813f074b82b640b1bc3b83c01d30066e419684324341fe4680b5d43d81a2707ef8306db02d324ab1a3fdca109041d32182bbe0f80639800b69c2da80b4d42d7e0b6a42ce4104c25b214e8110a881d300b4f81d7a1400b6942da60b4cc2d7c0b5f42d3b0b69c2d7e06fec2c2c0b3882d7f0b96548041c7e46207afc2d0c82012300aba90b02d6f068841a22065891884f49fc2d3a0b4ec2d3c965ca1b041d76002da10b6882d2f0b4a42d780b5e42d6a0b68c2d7a0b5ec2cea0b4c04dc1c370a9ac4074982b3c06e801be106ce41af40f50c2d6e07b9c1eaf07aec1ef106c881de70aaec2c3506cbc20b19c2c6b0e70afc03a43cc00b6802da10b4b82d280b5dc2d780b6882d790b3d82d7a0b3a41c36072b1dae952810b5b41ee507ae41b200aae43d82a774fd5230ab988b01eba0f53a60b4a83e02d28002d7e0b5fc2d2c0b4982d750b5d82ca20b5dc2cf406fd02d780b39c2d700b4b42b6a070d01f230e20aeddcfc187342f0ab38573e43c067c42b6c1360dcb418042aec07b9002d904811ba3a30a65200ab8d0ec20b4942d270b5ac1881b2943942b002d7b0b5f02d720b1fc2d7d06fc42abc0b5d46e50e83d19f41b28061c90a9f438061 0x42e6d0b7a82bb50b6c42e6e0b2b42be30b88029f02ba066c83c42e270aee42bbab4ca72a042d3b4a74b7142c2a2e81f80b2dc2c2322400a7213042aa9178220965da2b044f4ba42ce513e0b0d02db21c6ef1d768ec1002e6f0b9c02bba0b7f42e660b99c2d600b9a02bb00b9a42dfe0b2a02d374a300da985052c82a2c2b5649852a0440b2e05b42cac6360a6b03b6a5a0107ed3fb68c641002e6a0b9ac2e610b9882d3b0b98c2de00b9902d32b4ca32a05e885982e5d52010afe25d768ec1eda32190400b9942e660b7b42e3c0b8f42d360b99c2e3e0b6ec2e3f0b7d07ed79192578d4c47a57a42d630b4c429e10b588a9420b7e02bab479068cc2df00b7b800b9902e650b7c82e3b0b8f02d350b8f41cba0b3ac2e3e0b7cca881c3b182ded0b7bc03b72141411dd19bea14c6410b3c01c6f0a9f829fdb97d85b042e5d0a01002e600b7b42e360b3982e39075a01a2d075a81e272429fab7d854a042cf206efc1e39002e3d0b8f82deb0b7942e340b8d42d2e0b5842e3f0b3902e370b6987cc1cf3441d250b4bc28a20b69cb0ae8c2a790b7c029e50b2b02bf30a7ec2a3507af41d7d00edca5049f118cb0a9cc2cbf0b5e88075941d670c2b34078dc2a6f082d38076c41e70079b01db30ade02d7f002e3b0b8f02de90b8c82d3f0b3882a7b069f89a01e742690b5f82b77002e3a0b8ec2de80b8c42e3c072c02ce10b8d07c0287f202ba00a9d42ded0b8e01e3c1e90edb8280420a9e41a7c2652660a0b099c9a02b2c269002e380b8e42de60b7802e2f0b8c02cbf0b8c82da11ee0a1f42da2101d61201d630b4e82d6e26f0b4d01b3b0b3ac1e6c076bc1e610b5ec00b8dc2e380b7942e2e072b42cbe0758a61728ec1077f82ce406ff029ab0a7c42d6c0b4c81e6a0b3a82ce9002e350b8d82de30b8b02e2d0b8b82cbc0b8bc2de40b6f82dbcfedc859043f10dc1bf226a002e330b8d02e2a0b8ac2e2c0b8b519c1a210b6e800b8c82e330b7802e290b8a82d360b8d02e2b0b5bc2e2c1e80a1dc2a2c0a9949c90e4b0b7f82ca50b5f42cfb0b2982d750b5ccef42e300c2db9078b61cf286c1067fc2ce50a8b82a7026a2610a9c48f800b8c02e310b89c2e280b4d02e290b8a91903e3ea1d0e41fa87319042a6d23e0b3882a2b002e2d0b8b82dbb0b6d42e240b8942df60b78c2e2f0b8981ca30b2d02e270b5d82dbc0738c2c01db20afa01f0c0749c7b06881a7e07dcc2aed07d9c1cfa06eb8283d0ad9c1e731c9b43b01abf182df90b7e830ac942dbd06e902df20779f73aa1a81002e2b0b8b02db90b6cc2e220b88c2cfc0b8b42e240b6841ca10b2c82e250b6e81d251ea149a49ad0c81c2297ca53a0430b7d96a12cd6b82da80adc52d82af71eb2bd3300b69c29b20780acb41dfea14424106d0b6d000b8a02e290b7fc2e200b8842e220b7c88882db30b6c400b89c2e280b6d42daf0b7f82dff0b6f42e290b8802d7d0ada02cae0b5902e210b5c02df90afcc1cbd074842b7617d0b6cd3941f625ab0b6943ad0ca010a42b34b200eb944042b6c0b7a46f47992b8289a0b7c4282f06a8f6a1d46410b7b82bb44680ae802afd0aeef2769da8117e702dba0b6ec2dbc686bc00b8882e230b6c02daa0b7e42dfa0b3cc2dfb0b5e02dfc0b5ac2df40b6c42bee5a10abb02941da70b6d82bbd0a20717ad0adcc1da9068c46a40295084107df46a41845dc2b710b6b42cf40799d6942c6cdca421904296f0700985308042abf07191c442b662ac0abb01c14881da91c1d67)) (cond (Nat.blt j 34) 0x41fbb079882eeba8653090400bb982ee70b9b82db727c0ba0a20b9c820b6e0292b0b40a9b82b22002ee50bb982e730b9b42ebc0baf42db60baf82e3b0b5b02ebf0b8b82eb70b9d02cb1664075ec2e41dad0a123b0b9c42db8669072141dee081ab3077c02b210a8e82a6d1e20b1d09d95273372342820002ee40bb942e6c0baec2ebc0b6d42ead0baf42e3a0baf82e2d0bad82e730b2c198c1d7a0b8076b02802e700b6dd9a01c41bc2b651020ac8170a9b09d478400bb8c2ee40b9ac2eba0baec2db40baf02e390baf42e726620b0cc2e6f0b6d81f290a8cb721d4e412731211bf0e607fbc2db60b1b02db80b7f42e3e002ee10bb882e6f0b9a42eb80bae42eba0b8dc2d680baec2e2a0bacc2e700b2b59801d770b5076a41f48dc2e6d0b6d19942a3d06e0b9a83a83f21da0100eca8404f006543104dac0194c90107fe02d312c21bd417002ebc0baf42e6a0b9902eb30bad02eb50b8c82d630bad82e6b0b0078232502e686600a8e002150c410e41a71a807fd84b039429ed0ade0407d941aac079c82df20b74208042e6eda5421904bbc1ef007fc96f038400bae02eb90b9982e600babc2eb00b6a42dbc0bac42e2e0b4fc2eb20b99c2b02cf107422e402e6463c0a8d0c9c2af40abdc2a603671b55b6065ec7d82d25077d7217a8ec15bada85439042e6a0b19adb150a8106bc54da3b0400bacc2eb40b9842eaa0baac2eac0b4e82ead0b988d83f214c64107ad56d42ba507ae400bac42eb20b8fc2e390baa02ea90b6882db50b99c2eb30baa82e270afc82eab0b7e82ea30b9802c7d6300759c2941d790b3a81b489c2e3d0b6918d42a2d2f7067bde00764310470afd82aec0a8e06b43f830b7f81aa444cfc2aef0a1181eb3153d02c600a9b86c41c42aad0aab25cf686c1079d88ec00bab82eaf0aad82e3c0b8d82ea50ba982d7f0b6c82eb00ba9c2e240b4d42ea80b7dc2e3d62d075902881d7606a2240b8e82da16320a8a82bf40aba995d4ca810a8d42d211aa1ad082aec0a7d0cf02da5381ff507fa090b8a480a88800bab02ead0ba8c2ea40ba942e220ba982e3b07ea36a14c6410610b0ec00baa82eab0b8e02e320ba842ea20b5ec2ea30b8802beb0ba902df30b9f02e390b1d98a41d6007e075c82ce30662200edcb78042e350b5f18b42a252ef5940b6e42d714bd4ed0a99c80b3d06a42ce80a7a130c1a3807f901a7d24a0b7d8b3380b6842c390b8902ae00b5075a01f610aef4f629741a041fe607be01fe80b4f000ba9c2ea80b8d42e7e0b9fc2dab0ba802dfd0b4b82ea10b8d82d6f102c37741fef0b88c29fc07ecb72150e410b6aedb214a81334002ea40ba942e2c0b9ec2d7523a00edcb00468029c2d77067ec2d790b7f42dff002ea20ba8c2e790b9e82e7b0b7e02be30b9f02db20b5a92d93982df0069cdbdc2db90b7882de3301a760eb64280402d909010b7b403ae590132e0b7b82c2f0aad830aecc1f37964da3b042dfa5000b9f42e7e0b9d02e750b5b82e760b7cc2bbe0b9dc2e2c4b14e10a8ed5c98a5cc681629851a058a60c6817b300a85150402a0c44144e4800b9dc2e780af882e6e0b9bc2d680b9e42e700aee02e710b4fd2aca4bb0a8d42e630acfcb842df23113400b9d82e770b9b42e6e0b9e02e6f0b7b02bb70b6cc2e700f34ff1fb0aef02e620b6982d3e4aa0b7c42dbb0b0992e8c0b0b659768ec1002e740b9d42e220b7f02e6b0b9b02e76 (cond (Nat.blt j 35) 0x15a9fda5309042b220788c00bd8c2f640bbc42eeb0b8d02eb92f907ba056e162f2e70b9844082e2f5b70b980e8db9c4802abf002f620bd8c2ef00bce42f3a0bcec2eb80b7a42f3c0bbc4be01ee710b982f3d0aa802f38073c02e3e0b7dae63716c10a7982ab606b8800bd802f610bad87801d345b40bcd82e2c002f3f0bd802eed0bb9c2f360bcdc2e300bca02e630bd842f380b2802f390baa02f3107b901d7f0bcb080b0a46fc1cf7074cc1cb262506b801d3e065fc2f350bcb568c2afd1c2eeb5b3edcf53b042e64502de10b18c50b7c82c780adc41c6907acc2d254cc87142c1073a82db50b19b293d4ec1a43c50b042e73075d02e71076cd59400bce82f3b0bb882f310bcc82f330bcd02ea30bcb02b2b073a02daf0729000bb9c2df00b2b02ee90bbf800bce02f390bb982ee00bcbc2f300bc842f3a0bcc42dbf0bcc81d780bc9419090bb9040b2ac2e2b0aba4206bc02ae50ab982efd0bba000bcdc2f380bcb82f200bce42e740bce8282a0b6c32e594e410b6b9ddc00bcd42f360bb8c2f2c0bcb42eeb0bcb82dbc0bcbc2ee42eb0b5bc2f300b9982a730738c2b710b7a42ab50a6e82982ee50aa8403715141dc543090771084241075aea1f10ac1076a400bcc02f310b1ec2f270bca02f290bca82c720bc882c737019705a4081e3a1c00bcbc2f300baf42f260bc9c2ef80bca02c700b6d82f290baf81eb4075f02ced063bc29e80769829e00aaac1da73620b18c50b1dc2c65c742109042de20b1a01d670829a60afa4da42ab2073d42d250b6982ab00ade000bcb42f2e0baec2f240bc942dfe0bbd82e310bc982c6e0bc9c2ebc063b42aa93600abac2c670ad801ea20a6c82cf40b8cc031d40c10add81cb90b69000bcac2f2c0bae42f220bc8c2ef40bcb42f240bc941d6b0bbe02b250baec2b3e0bbc02c650b8c42dbf0bc981cb9002f2a0bcac2eb80bac82f210bc882dfb0bbcc2f230b1ac2db10bc902e7307abc1ab8075dc2dfc57d57e076c41b6766200ca431042e257c506b842e3a0bcb02e2f0a4a801d508810b7f82d7e0ab982dbc0a0b81fb6a874109041ff90b8d120b6842d7f0b6802daba54c30b042e3e06aec2e3c075f9d002f250bc982eb30bbf02efd0bbb82e290bc9c2efe0b6b02eff07aa81d72579076b02b2006d882e210aaa42b640ab802d7d0b6e422c2aff0ace02aa50b8ac2d7e0bca01aa64be0b6e02e3d0b8ec00bc902f250bac82efb0bbf02efd0b6ac1ea9075c82da80afc01d3c075ccb0a9e436150a010c2e390b8ec29a20aa8c03f14d41074ec18b5075e829af002f22081d79074e81d7b0ad94b0b8b800bc802f210bab82ef70adc02da787da42a056feda43904998eda5a042e2aa54dc3b0400ba8c2ef30b990ac42d350b5f82cea074e42b320bbf82a7d0b5d000bbe82efb0baa02ef10bbc82ef30b6842ef40baa42a380b8c82e3000d87550615370ec10b8940314c0c1421c30b041d70341d6e002ef50bbd82e7d0bbb02de62ab382d640ba842cab0aacc20b7c81e210abb41cf40b7ac00bbd02ef50ba882e7c0bbac2eec0b7942df80b5ec2eee0b8f4aa81e790b7981daa071ecd0b58c0372e5010b9fc2ca9073a82ab10e10acbc2aeb07dcd3e81ef5975ca0b05087282c1071fc2da5242b24071c90d81cf00bd072ac1dfa0b7bc1dfc0b41003e94d41fa5430905c841d28073b01d67002eee0bbbc2e7c0bb942d750ac84beca842b2e0798c2e2400c54310550f282c1fedc439041d2487dc42a041d62002ee90bb842ee20bb07b902e70002ee80bba42ebf0bb802eb10bba82ee10b8942ee20b6a42e776670b0ec2da0 0x10640b69c00bfd82ff70bfb42ff80bdb02d370bfc003721cc12e40b3cc1aec00ed985042dab202da4a83d52b07f5484241ed5210907b2bf56c1c87ed5b06e7fb2281002fed0bfb82fe40bf942fe60bf9c2fbf0b5a4db803b6954196da72a041d2e0abe41e63c87d52b0400bfa819f13c19ef001d3b33c362002fe70bfa02f750bdbc2fbe0befc2fe00bcf42e6e0bf84180cf42d370bdcc2b215c2ea1442da00b684b9c3076ec1d3a33b731060882b77472364dcaf53b042b354e66b30b299b991d01902d760661ea0b4802d701f07190bf902fe3002fe50bf982d300bdcc2f6d0bef02fbd0beb82fbe078ec2fbf0bdd0cec2f71066942d310b19819a662d0b4b1ccc2d2d0bea82cff4370fca96804032a588100ca862041a7407a802cb02211ed9314ec100dc533041a2bfed5329043fb25a01c98ed5b0400bef02fbd0bcc8406790021cc8c14662e3fc532090400bee42fb10becb720c824114b802b3a2aa002fb70bee02f650bcfc2fae0bebc2fa00bec02f2d0bec42d2632d0bd8c2af11c2c386ac1819785ff668066fc2f257250bdf02cf1b4ca83a041a680c2b38da8320904a9caf400bed02fac0beb4cd7fb694a41069f41a7a2bb002fb20becc2f600bce82fa90bea82f7b0beac2f280b8e42fac0bd84da0b3280b4882f3e336065c82aec00dca53042c3206ac1a982b614b10b1c41a700086427041d233246fa0abfc7136e6142410b3d90f10f4d3c2ce91b917721d42410beb02fab002fad0beb82fa40be942fa60be9c644c86142c10bea59e42faa6ac328c87d53b050e46d4b0b39400bea82fab0bc807a4cec1a6b1ae074a02d34fdca5090400bea02fa90bcd82fa00bea82fa107cb41de806a066288a01d60075f0414300b76410449c1d281290b384c982e3b074d400be982fa70bcd02f2e0bdf42f7e0bdfc2efc0be802f7833c07cac1a1c90ca8190bf080b1c08981d3e075e81cf92fa66c06c9c2f7c0edc538052942e7100dca51042c640b4910caa1354ec10c2cbd0b8dc2b74074c50fb729d4241002fa10be882f2f0b9c82ef70b3882f6f4a15e50b1842b3f0aed10e09f82d313222fe073fc1d3297da32a041db9670002f7f0be802f2d0bc9c2f760bddc2f680ba8c2f780bbd42e260bde42f2e3350616fd32374c14193f0a8e01df60abec1df7cb9850905e0087503041d2c074a81d2b074b42df50b8c42be70b2dc1db606b47d0b0f41d2eda8430904bf42afe002f7b0bdf02f290bdc82f730bdd02ef10b8882f750bca81f20077a050add81bb80acd82e2f0c2e6e0aae42afb0a8801afc0abc1b0a1881a770c84241076cc2a27077c800bde42f7a0bc9c2f700bdc42f720b8802b2a0ac982f7c077ce1e950a81077c000bddc2f780bc942f6e0bdbc2f700bbb42dfe0bdc42f260b7d41b2f0baa36e614e410bde42e620abac2b2700a85430400bdd02f750bc882efc0bdac2f6c0b9942f6d0bba82cb50b7ec2f6e0bc8d66f2073edbe01dfb081b2c0b8f16a02f775b80b9a82ae90acc82e6812e2710b4901dc6801dba06ca8a06ca599000bdcc2f740bc842efb0bda82f6b0b9902f6c0bba42cb40b7e82f6d0bc881ef80778156f163f073e9bdc1dfa0abbc2e41f7607dcc2baf0acb82afb0b89c9c04d002a1d141075a89075c42ae70bd575075e02d225b6eb9fa8b041d02b2f0b5a8617d272854da3b041da9b7ed85a058fffb610e4197d842a040076c41db20779a5f690a8163b002f6a0bdac2f610bd882e3b0bd8c1de00b2ac2f640bbe41af997ca54a042f6c0fc976807ea14c241da853090727f6a281)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x438640e0841a2a0bff82f6c068c81ee975a532a042db70afb41ee90e1d42bee060802f28069f490038700e1c42ffe0bfe038670e1a02f610e0e42f740e09838720e1a42ce00beb4386a0bffd0982eaa0e9065d41a280b7802ffc401f7a072b4f341db60babc187d142f630aec0386b0be841dfd0a0802cac0b6d82ee807fa838740e0882f272040afd02bbd96edc5a042bbd0afc42bbe062902cac06ee42e780b5e41a220af836ebf0ec100386d0e1b838650e1982934069e43d1ff02afa07b9400e1b0386d0bfe82ff40e18c38640e0d4386e0e1942ef30bea438660bed43941a2407dd82ba60aff42f260aad02dbf0f3201a2e0e1c02ee40bc8c2eefb86c32b071534cac100c5425041822701a75636ba5fd3b043ee1860100fba840400e19438660e19c2dab0babc00e19038650bfc82fec0e0ec383c0bcd438660e0f4383e0e0d82ff00bcd82fee0689419f6063b82bf30bdd42f380e1a02f370b6dc1c33060d018af0bce41966dca3209042f3a2f20e1b0386d0e1b800e18838630bfc02fea0e0e4383a0e190383b0e0f038340bfb81b69077e819ee067b440688daa81ae40bcd470afc42b7e0af881b3906bd0386d065a41b2a06ef41a79073c000e18438620bfbc2fe90e0e038390e0a838630e0e82fb70bdf8383b0bea82f220e0cc2ff00b9e4fdd394f95d00a6537041c7d241df80b6c419ef066f77294ca41068800298c9c1063b803b729810bcc02ba20adf83b729e01ca62109042b777af0b7edba82e250b8b01880369d5410b68403694cc10f907b79f0aec88f400e0e038390bf80382f0e0c038310beb838320bf9cfb86d92f02da8501f62071d4f0a8102c6f0c19ea7f90bc8029a70b7a02ba723c381bb0177fec85390498000e0d838370b6842fbe0e0b4382e0e0bc2fac0e0c02bceb02da6481f600adc02982be30a9fbf7294e410b1b01ea2075ec2f02f2d0c1ead07abc01d084010bbf029a30a29079c2de40ae8c7a4ee46d8a7fd1b417323e0038330e0d02fbb0e0ac382c0bea4fa46c42da33defc2ba2244a87d32b0721f4cac10b7848e88d45cc1ba97690038300e0c42fa67bafed320907f4c84241ca5ed3b07297f4ec10b6ec2db923000382b0e0b02fa13bc0b6d48bc00e0a8382b0e08438220bbec2ff30bcb838230be8038243e03ae0bbf42b6a0e0942f3b076dc2c66066f02ea2075c03b68ca0100da5310423b932522c0a9d028ef0af06dc82ab51c1ea00ae841ea22000e09c38280bff82fff0bfc02f2b0e0802f7d0e0842fb60aca038220ad8c2f38076d16c819b90b9fc38250acc321f70ec10ad06dc02ab3141e7e0adfc1ea022a7341c2ba23000e09438260b5c02fad0bff02ffd0bbd82fee0e09c2ffe0bdec2fff0b59c1cfb0bfdc2fb43bb07e37b3a90bbfc19e51c1e7c97a532a042ba07730b5a81e7c0e4724067981e7e067ac2e7c0097425042c6d073ec3aea1a0106b8419e64b00acf02ff8063fdc530907fb54c2410ade46224002fff0e0802fad0bfd82ff70bc8c2ff80bfe42fae4a31c2ef20ad902ffa0acec1dac6ae182067801df30bfd400bff82fff0b5a42ff50bfd82ff70bdd02ff80b5802fad3b43a2066f82d660b595db03aea5a010bd0bfe5efdc532905e0add6e63b56c11ff002ffa0bfec2d650bfc82ffc0bdc02d3c6b66a437f0ad881af13ab068981fe8002ff90bfe82fa70be842ff00bfc42ce00bbf42ffb0bfc82f6f0bfcc2d680accc1a536a36a437e00b96420401d904410b698ea0dd81da46a641aa01aed0623c26af2e9 (cond (Nat.blt j 38) 0x41f6b0bbe01aba078d82f6800a74250404a70e0a42ff3ed8f53b046d4036e0cc107f8419230b88c00e3b838ef0e2dc2ff20e3c038e41b10bfd038b20e2cc38b40c2eb51e31b2079ec38eb0bd982dfd86dc32a0438e10bec438250038ec0e3b438e30e39038b50e28838e50e39838be4a20bc981b750b9ac38e20bbf42d710e2f42fb00e09000e3ac38ec0b8d838790e1cc38e20e38c38b40e3b438e40e1842e2c0e3942e2d0e0d038bd4a10bc95cf82ba00baa42e2e0a9c01aac73307206f802e330e2bc2e25984a53b0438b006df02ea90abb01cb00bfa160b8d82ff00b9fc2fb60abac1cab0e2bc2f260bcb41bbe0bae01a6b06f802eb9282efb302efd00a73250470bace9cf70ac1fedc20907f7084241531c20b069cf086c10a99404c4c4029d48410038e10e3882fe50baa071b60dc6218041e6d0038bf0e38038b60e2dc38b80e2e438b14750bbe42ef00aa8c2ef20ed9418041b63a7dc53a042ea70bad04ac1aff94a521a0400e2ec38bc0e18c38b20e2cc38a40e2f438b50e0902e7906ebc2ea2246c1887142c106cfe1cf14ac106d902f310bbb02bb506d942aa80b6ba129c86810b6d9c87142c10bdee1b71ca810038b50e2d838630e2b038ad0e2dc38ae0e2bd1ac1a76701baa0afb440e2c42bad077841abb0aebc2ba906af42ef10aec02bb1a83c52b042ebdfedc5290400e2c838b30b7f438600e2a438aa0e2d038ab0e0a038ac0b7d038a44680bbb02df50a8dc1a736fa06e9c2dfa0e1d82dec06d902bee067b41afc0b0d82ee3082e620c00e2c438b20e2a038a90e2cc38aa0e2ac38a34670bbac1afb0b8b42fa00bbb42e7f0bb902ea00baa03fc3e01af306ea01abc0e2f01d3f06de41b780038b00e2c4383e0e29c38a80e1e438b20e2a438aa0e2891982eea069c5706e9438740afac2bec0b0d02ee10b9e82c320e1d42ef306e9019fe0b8ac1ba706e980314c14100c5101041af006b942ebe0aefc1d3ca73dc1b042abc0bb802ba10b8ec2eb60af8c2bfc0038ac0e2b4383a0e0d038a30e29038750bec038ae0e29438220e298387e0e0ed1882ee6125066c54c0383806c742fa66d9069b5bd1306e842c3b0e1c02de606cf920bdfc2bf10afb038a70afa02e76078e42da00bc902daa14bad0f4306bd820b0c02ebd0b0b82e7d0e1c42be006e801f790b9e81ba30ae802e3a06bb82eb50aef42bfb0af8800e2ac38ac0e28838a30e2b438a40e2942be706bd42bed06adc1ba20e2d819b206dcc2c3e06b8819a9074e400e2a838ab0e0c838a10e28838730e2b038a30e29038360bdf42be61263c386b0bbb42bb10b88c1afdfdc52090400e2a038a90b7cc38360e1fc38a00e2a838a10e2882dea0e1e83832069a4f06df42c370af9028760aec403721d41dc764390490b88d6b8b06ce42ea506010aec2e7a9da81b9ec76a041af300ea7530403b1d5c106de01af30ba8638042baa863d52b042bab0af00387e0e1fc38750e1d838a00e1dc38780aee82b6406ba02be006aa81b750e2a419a506d9b71cc424106ad01d2b0038740b7e82ba00b8a82ba20afd400e1ec387c0e0a438230e1c838730e1902f7f0e1f438740bfc438750e1b43d02dea0b7ac38276cc288068f0210c860106dbdcac383ecb98439042f7006ce02bb30bccf729d4a410f70b7b42def0b7ac1e250b7d0383d0bbc02ebb06db02df106dbf7294824106a8c1b2f06b842dfa0b7d02df506ca8c802e2206cb82dfdb4c863a0429721b54ac10038740e1d438220bff0386b0e1b038760e1b42efb0e1b838660b7903820079a0fa02c240e1a9ef82f2b0bd9ded038240e0e02f6b0f3ca7d53b0438700e1a000e1c838730bfe838690e1a838740e1ac2ce20bebc386c 0x439630bab439390e4e839640e4ec393c0ba9039341bb0ba9418030e0f02bf307ee42ea807ee81b240e5984bc2bbe749621a041b25078e41c200039600e58439370e4e039290e19039620e4e4393a0e4c838ef1b95e40b57b332d7b40e3a5e0a1a81d7d061e0383c601ea60c39640ba9839650e1c439260e198386a066ac2fa00e1e038760e09038740e1b61d70c2c172307bb0ff02fb700393e0e4fc2ea90e3b039350e4d8382f0e49c39600e4dc2dae0bf94387b0e4e02ea00e4c038ed4f40bde06dc1af60b37b10e0c02ea1701fe50a1a01d7b061d8383a0b3882f6f5818e807a90196b0becc19270e3c01b200bed8b0b1dc386f0b5e860b3801ca87ac00c3203041af00b6a42db70770bf801b2ba54dc2b041b2b3ae3b6968106da82d780e97218042ca90619c2f630ed0b2ac00e4e4393a0e39c39300e4c4393b0e4c82fe00e1d839330e4ac38e84ef0bdcc6c81af10ae7ac07f802863075d818710e0d42f6a441e7f065982fae0e3ac60b1c88f02d700da4218042f2706c9c2fbb06d9c192606bc41fb006ee81aeb23718036e8cc11a16e8ca810e1b0361486010aed000e4d039350e388392b0e4b039360e4b42fbb0e1c4392e4ea0bdb86b41aec0a97a70a0f81d71061b03830301e7a0bdcc40b5ac2f230bedc2fb8064881aed0e1b01bb606b9c386a0638fb6bf0ec107eae1f68ca810039310e4c838b90e4a039290e3e82df80e4cc392a0e1b8392b0e1e939c2f6b1aa06ba4299e94f0a0ec1d6e0e0b42cb50e0dc50b5b42ced0e19c20bed02d7d07dbc40e0f81fab0639c1fa9078e9bd9bf9bd400e4c039310e2f839270e0842da00bedc2fb406ba42da777e0b5b48d65fb696810038b60e49838774e40bda02d7a0639ddf000e4b4392e0e2d439240e494392f0e498386a0e49c38760e3fd38c2f671a606b94289e842f3e0be882faa0e18c38610e0e9dec0328c0c106b942faf06394306ef82fe074a521a05a6ef063e9bc01fa300392a0e4ac39220e3cc2df10e48c1afa0bef438866ee063fdbdc1e330039290e4a838b10e48039210bfe838f20b7c0392b0e4882e6a0e19839230e1c838fb4bf0bd8c6881ae107e77d1dc802f3a06aec19b30e0e8382f0aca82ce7182f7e0be98383f0e0f4383677700cb323041ae10bdc25acc86810bea818eb063a83b658601062fc1e2f06ee02cea06bd950b0c2c1063e800e49039250e3ec38fc0e49838fd0e18438fe0e3d85f41abc072f038350e0a83928065bc2f6c7720a6c83838073cc383a0e0f0382e0e48c38ea0039230e49038b10e2ac38fa0e3ec39250e3f038fd0e1b12e41e02aa8341d6007aec1aaf0b9d01aae06ac9dce94f0cac1068f41ae376a06fdc1ba47700838380afbc383a0e0902f3e0b0f82ca20bcac1bf906ed02bfe0b7e8392d06ce41bea0039210e48838af0e3e039230e3ec5e81a260760b594261d020106ec801d50081184875dc2b041bf50e4a41a2506f982cf9873dc2b0419fb076ac00e3f038fd0e3f81c42bb1597a53c20b041a7d0699c1a7c0e49800e3c92c02f340bdf43838a54c20b06e8f70ac14800e3dc38f80e294387f0e3b838ef0e38038f90e3c02f7e0e0d038f10e1802fb80e3a438a60bcbd2b42f3117006cdd5ec0329944106b3b22e376a0e1fc1ff0301eea079a5ef06dc38ec1b90bab02ffc060dc19312438a60e29c2f7906ae02dfb0bdb82dff18382c0c2ebd0bc9c2ee90bdac38f400a7437042ce30038f40e3d4387c0e3ac38ec0e3b438ee0e0f438e606cd07a46e0032940c10e3c1bf42e22)) (cond (Nat.blt j 40) 0x10e4ec2a39075f418a40a5991ec187c06e811f018af4203b9360068bb68c842410039ad0e6b839a40e69439af0e69839230bbb838ea0e69c397f0e4f0898184e841f34072d01cb5250a839b1060dd4c82ef30759438757e10bcf5fc42f642019e810183c96d832a0440728c2feb4ab066f86ed8fa3b0438e10039aa0e6ac39a10e68838ae0e6b039a30e39c39a41909c1f37067ac19ed3363b60039a90e6a839310e68039a10e68838ff0e68c393874df41f30183935064b42d250b7801bee96d852a041843836068c038be3b4875da3b0400e69839a70e6a019f5071f0cc82d684a50039a50e698392d0e5f0397d0e1d839a70e5f838e20e5fc39341fe6419243790839310e1e038770e0f42d2d0e0ec2de10e6a4dcc2fef1620039a40e694397b0e5f038750e698397d0bb9438e10e5f839760e4cc7f41b3c602f700648cde0c0839a80bba81d3c7b83727e80e2842d620b5f0382c0e5a81d730e2e839a30e2f005cddcb081b350c00e68839a30e5e4397c5383700e1fc382a0bffc38b80039a10e688392f0e4a439780e5e438720e5a839a30e5e838280e2f8397b0e3a839730e4c14dc7e81b3954283737507ca01ca8072a42828242e220afdc38240e0802f370b4fc1f3a066f031d4ca010b6f02f3e0a8802d780dc732804387c3647a643e0e3a4a88032e80c17a7065fde8ae1b692c10be90387d0b9d4387b2b50b6c02ae106d901ff51038790a3c819b5066ac2dee066bc77a3c54fa3b0428a77a697d854a0438b10afe800e5e8397b0e4a039710e5c8397307fc038210e5d039295b8076f4197a0a6cc39230e4841de436777d065f400e5e4397a0e48439700e5c4386a0e5c838ef0e5cc392852f3418f836d07c8018f7061953f418fd0e1dc38650b3d4387633e7a00b6c040a5e42db506cac5b97da5b05e843874141f3e061a2df72168107fc439222310039760e5dc396d0e5b8396f0e5c1ea81d640e48438ff0039750e5d8396c0e5b4396e0e3ac396f0e4909063d0da438610e1c9df1df820a5d02db10af8418651019240039740e5d4396b0e5b038650e5b41fea0bad4396e0e48c836807bec1c7c5b207dac186506699de9e865f70ca817b70b4c400e5c839730e5a4396a0e18c396b07fa0396c0e4856c01f6906edd0d830e3ec29600e3f65f214a8122b061841feb0039700e5c439670e5a038610e5a42eb10e5a838ff10d901ef7071e02879853ca0b041fe907f9c183f07db25f714a81066802d2c77b7b200396d0e5b839640e594383e0e59838e30bab839670e3f148c389f84c4f10e0e42ca90e1f85102877076a838690b3c48b436f80b6a41aff0b3a4396b0aee41eb3061ed1a81fe70bbf41fe5060f42bfa06c82a1ff0ec169ec07b42d2a00396b0e5b038f90e58839630e59039650e3e88b018bf06cb02eb200396a0e5ac38f80e58439620e58c38e00e59038f95204ee0e0d81b2a208ac5b41b2b0039690e5a839600e584386d0e5ac39620e2fc2eaa0e58c393b4ff06ea42f82f277bd213b438350b09439640b2941ef67f87f34ee071801beb102ced0bbe4306eac2c2a0bd81eb65b694a810bbfc00bac8393f0baa418230b2bd0b030bbf800e59839670bac4393d0e4f8393f0e5802ea80b08818220bcb42d01b760b2b81fbeedfca9a042bc2efc96dc72a0400e58c39640e4e8393b0e4f038b90e4f4387406bd42cbf0e4e488c383f003962 (cond (Nat.blt j 41) 0x438f45b93a1520427075ec193b0eca86804d90387b42b0e2ef721d0e416b80b8d000e8803a210e6a039f70e7e039f90e5d839fa0e7c839af5b637e08ceda902f700e1f838fa0e4c438e80adbc38f30b5bc7b09c07d82e3733f0bec10a50907a81d780039ff0e8802f6a0e69c39f60e7dc39f80e5d439f90e6b96d4df49e02cc197e3f307c0bdbc38f20a9942d6e07b073301bb10e39cec874ff102faf3b40eb9618050881977075dbf728ca4106acc7cccfccf109800e7f039fd0e69039f30e7d038ed0e7f839f50e5c82f3d0e4e439f60e6ac1bb43f05720e6a019a006eb81aa6060c018600b6e93ed0a0198383b068a41a01cf30985418047b5528c86810e88c2b355300039f90e7e839a70e68439f00e7c438ea0e7ec39f20e5bc2f3a0e4d839f30e6a02b419783ed07656f3710e69438ec065f42d7563f07506d181bba06eac1a6806a8c38e1060b41c65060f41a6b0b6dc1aea077a839600e59c1a6c069b83ad9520137a0bea13dcec8ec41b31070b81a700e8854b9925c8681649731a06e5f28ac106ae129000e7d039f50e5f039eb0e7b038e50e7d839ed0e5a839310e7b839a326d06eb02a0fa01f7b073f01c55a839a0065e01a2f602e300bce82d7c063d13c42b2f067893063a418eab6c954a0450be8c80ed954804037254c100edc940400e7bc39f00e5f439e60e79c39e80e1d839e90e5faa1f696c133900da835052f418f0060070e480039ec0e7b42df40e5e839740e78c39e40e2f439ee0e79439620e1cc39290e798397b26506e90280f801f73073d01a5588d903978b76ca5b04196f0b59ccc45cc1caa06898f0a7ac2e270bcc42d73063ad3a15f0a0b8895e4fd4021d09c106aec18ba181c36113a419fc20bedfdc18eded9fa5b049e49e82da70bf889ee5f60ca817800e79c39e80e6f839bf0e78039e10e5d819f485ca32a0418e90039e50e798396d0e6f039bd0e79c39be0e4ec39220e6fc397423e06df41e4ee41894ec3971065a42d610ac8019b3070a81a6d008542504fc018e7c85da3b0400e78839e30e5a839b90e6e838b30e79039bb0e4e038ff0e6f0397123b06de81d819613b67d4e0396e0e2d419660b4f860b7f82f280b5a818e24bf0abf55cc19b04e207ca019ef063977214c2410a0ec2839086c0e0bdc41c2d3ed069a400e78039e10e5a039b70e6e038b10e78839b90e4d838fd0e6e8396f23906de01d0193f3b4754d8396c065902d3c065a840b7f02f260b5a018e04bd062f82f6f07c9819ed0638c6c86cf217b4ec1ecafd3b047c400e6f439be0e5ac39650e6d039b50e2b839a60e6fc39b60e4cc38640e3e839b70e5b08d81b75071064f0ec41f6407395a5330bcb439690e2c02a23065842d2c0b4e4c8c5941c7c6510b8f88b819f80e294f07c8c2ffc067a860b4fc2f6da862109042ffc4b933e3e0062f02d640eb6218042cf10abd818be066ac1a20fda543904f941a623e3fdca30904be06bc00e6e039b90e58039af0e6c038a90e6e839b10e4b82ef90e3d439b20e59c8c41b7006c064dceb01f3f07381552e0e59038ab064f0c067cdfb1ff02d76292e01efe0bfdc19e53e400eda3507fb4c8641081bfb068f8da819a4062d82af10039b50e6d8393d0e6b039ad0e29839b70e6b8392b0e6bc396452b32d0e5841cac0708419a5068d438a94b2566c85d32b0419b7b7c854a0418b64b506e913a7725d4e41974d32b041a320c974180400e6bc39b00e4dc39a60e69c39a80e49439a9525327 0x1dc875190489060eaa02faddc732190438290b9a42e700bdac80ec8428042f7b0e0d721354ec1fd5310904382c003aa50e2bcbec2df40e0b02dbb00fda550400ea8c3aa40e9e83a7b0e9f03a7d0e9d5cc4424607a0e0a83ae10a0173d0e0bc3828003aa10ea883a2f0e9e03a790e5c839a50e9e839f70e9ec3a730e8c028c38ba3bc0e1b8383c7a10bd8438300e0c4036a1d4118382700d532304b84ac03a838302a50bf99cb1cb5ceb6a108641da84319041d039310bedc2eb00bee5cd1cb0197b72d2b0c84ed3b0400e9ec3a7c0e8a43a730e9d17dcbe419e9729728003a7a0e9ec2fe50e8a03a220e9c43a720e98c3a300e9cc39f00e4843a740bef03a2907c0e2cced43a264c2f640e19ddb42d7b0b6cc2db40b6d49f42dbf0b6e82ff40bd9c3b694e010bfe0036a14412c2dba0e4c43a740b5f5de03a762770b7e82f380bdec036a1cc1da85109042d7a0bdd028261c2def47a6270c192277e77d77c7a227cc87d51b042f28003a740e9d43a6b0e9b03a6d0e9b82824b9ea84a06e7b612810b5fa10b546c10bc9000e9c43a670e9a82d790b1843b72120177a003a6e0e9bc39fc0e9943a660e4fc3a670e7903a680e98189019eb0b59c2df22eac87dc5b043876d8edc5a042ffc0b2f8acc2dbb0e6895a51c3ae3f16c10bfd42da1077b7f70c82410b5ec2e7d0bab83b69d2010e3f42f27003a680e9a43a3f0e98039390e98439be0e9897f97b01a42ea4282da20b6a020b7b02cb40bfe159400e99c3a680e7d43a3e0e8fc3a690e98038ee0e98439f60693a20680a9982ea20beb43a650e7e82d680b6943a6318b90aa003694d410860b7882dbb3bb0e3fc2e210b3ac38fa003a650e99839f30e7b43a3c0e8f43a2e0e8f82eb50e3b03a3f0e6b839f40b5fc2da3691a5b0838f90b3a838fe0b6b82dba0b6f89902dbc0e2f838f00039ec0e8f039ad0abc42dff0bcc02eaa0b3e83ae952010b6f000e9883a630beb439f00e8e43a3a0e9903a3b0bac838e90e8f02fa40e7c419018c2e7d0bea03a600e7d42d630b5f03a3e070882dbe0b6fca8c25d1982cf32660b6ec2dab0b3e02ce70b7f438f6003a610e98839ef0e8e039b70e3a17c899d24f21f552c10b7ec38f4003a3f0e9802faa0e7b439e70e8d83a370e8a03a610e8e039b50be8038e60e8e43a310e7b97d4184de96d42faf0e7ad78c1802ee00a8f82e7a0be942d7e0e8f439f20a0a82fab0e4c8abc38f9601bff0a2d82dbb0e08d9c8f0beec2f385e02740bed82f3b402d6db98d54b04037148c10bbf40314c8010edc328048b98d53b0403714c41b6c532a05b9c30e3b040b8a4aba1b29d281476003a360e8dc3a2e0e4e83a2f2e50bdc02ef80bdc800e8d838e943f0b8981e290a39c2e320bda41ee03bc003a340e8d43938588d4672a530a042e72b6ca72a05b8400e8c43a320e6fc3a280e8a43a330e8a839a70e2e03a2b0e781336c0b9b02f770e8bc39e406fc42dad142fe12375adfed543907fb54c641a87d54b042de90e38800e8b43a2e0e6ec39b50e8903a250e3f839f60e4c43a260e2d03a270e7fd78ceac2de30bfdd4a83ae58a013ae4300098622042cbc3ab0768c2e7567d0b6b428e90b0b41d706e66e2da74219042e3d0e2fb6a1d0e41003a280e8a439b60e7fc39f10e4b038af5be28d8d6b09e02db90e3882db50b6c47d02e3f0a2d82e670b5bc2de30e28dadc38bcb6ca82a04242b142dbc0bec42da90b5d838a00a38c38e0003a260e89c39b40e5f080e0fcd842fb50bed87e81c42d71b98d32b06a0b4c6c10afdc00e88c3a240e6c439ab))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x43ae50eb983ab70ea903af00eb9c3a640eba03a370eb81a903c039274290c19620b4cc3a380a7e05e43aa10e4a42db20e9fc38ea0e6e839f40eac82a220e4a83ab30ead039ec07e8c2fed0e4842dea0bebc2fe30e1a02fec0e1b439b286dca3a0400ebb03aed0e9e83a740eb8c3ae40ead43aa20ebb83ae50e5cc3ae60eaf9a883b839254270e0ec383c0e9e090e9d82d3107ae83b728e01b96ca3b0429f4067c42dea0b9e8383d3b20e684392d076f83ab70986438041c6a0e0bc29bf0eab4014c84415b50e6fc3a290b9c8383e0e0f403729c410e180382b0e488382c0e18438620e18c38e30e1980258c9010e1981c23b86ca3b043a280e1a0386956e0e1c0386a0e1ac386e0e1b000eb903ae50e0bc3a720eaec3abc0eb983abd0e8e83abe0e0983ab60e9cc39838fd3ff7680e52419a0065b4196e065bdce59a4382a071959d42ab23610e0f020c38290eac02cee4e10bef43874003ae30eb903aba0eaec3a790eaf03abd0b7f42dfe0b8a0383d7e17bf003ae20eb8c3a700e9a83ab90eae83ae40eaec3a380eaf03ab40e9c439038fb3fd7660e0c439266730aac0cfdce439b5b4ca82a0438700c38710e0f42fba2f60e0e21ca946c10b273b7383360bab83abe003abf0eb803a6d0ead83ab70eb843ab80e8d43ab90eac438438f83fa0e48dcd92f36a1c86410e0e42cb07360e0f82cb1a82d51b042f702ef0e1b8bc1ce0bb82eab0e1903abb639003abc0eaf43a6a0e9903ab30ead03aa50ead43a320bcb03ab60e9ad9c82f838f53f70e9a19802f3d0750e2a43877103a6f0e9b41a2a0e08c3aa10a29c2e39b98da5b043833766066a01dbbda83219042fb30b8f000eae43aba0e99c3a610eac03ab10eac83a2f0eacc3aab0e9a02ec38f23f462f0e9941c82fa30e2982fa40e1d018039ac3290e5cc39720e0c5ee5d902f791038350bec98e8bb838300ab0d9a9308da02902ea0768769003ab80eae43a660eabc3ab00eae83ab10bfe43ab20eaa82e82ce20ea90396c0baa5dcdd950e41a260bffdd9c28a30bed0cb9bac29000eadc3ab80e9943aae0eabc39a80eae43ab00eac43aa90b3843aa35b443976e4370bba9dc82ff10baa0396b003ab60eadc3a640e8f83aad0eab839a70e9fc3ab80eabc3a2c0eac02e038ef3f162c0e0983a620bcdc1bc2fa00e28dd0e6a439700e5bc382e7b60bdd81fe2596cc2ad0e12e9db42ee90bfc0396a283092cd40ea890d800ead838200e98c3a3d0eab03aaf66b4330e3b838a23250e5bc382d07f841e2d4680c2e3746a0e5dc3a7a4350be892fc2cf93110eacc2fb80e0d41faf0b9f1d914381d780b7ad3892ec00ead03ab50e9883a3c0eaac3aac0eab43aae0ea998a838240e69c1fe00b9a53cc1983b6a1201c864219043a734320bdfc40eac030b9e42ea0461329ce810e0ec3826003ab00eac43a380ea9c3aaa0e08030e0c0a982fb30b7fc297e003aaf0ea9c3aa80beb838b907d902dfe76a0e0e42ea0fdca5190400eab43aae0e8ec3a350ea903aa50ea983a230ea9c3a7f6230bff43a390bddc39a00e59c39660e095eb5ce02f6d07ee439610e19838f80e2a838af065e90b5cecbb52dcb0c20eaac38b70b7f038370e7a038220e4fdda000eab03aad0ea8c3aa40ea943aa60e9f82e6e074ac38220e0842faf2a20e0b0b0b9cc00eaac3aac0e8cc3aa20ea8c3aa40ea943a7d6614290bdd8bec39650e08c1fb70788c2cef (cond (Nat.blt j 44) 0x43b340ecd43ae20eaf03b2b0ecb03b2d0eaa83b2e0eb8dba8a0e7e839fe0e5b438a2402060dd3a01d643f40b3fc00eccc3b340e1f83ae10eaec3b2a0ecac3ae90ecd43b2c0eaa43b2d0e1d43ae26e92439f96780e5b1ea838eeb4d853a042e6d0e2b0182e067b819bd7a767f0e5d838ad00ed855042dfced53219042d2267fa96d53b042d220b6882b780bee82d6bb4dc53a06d36a0a810b4d6a0b146c1003b2b0ecb03ab90ec883b230eb843b2d0ec903aa10e1b03b250ebf5b844b43964466075ac18038e9065fd76af0e7dc2e660e8f038a50609c60eaf83abc0e1c438f832e6b00c38bb0b50babc38290e89c393a3380ec9c38e20eca65b71ce810e4d400eca43b2a0e1d03ab70ec803b210eafc3b2b0ec883a7f0ec8c386b0ebedafc4ac396246478197d55ab439f50b9882de50b9903a3a0e28c1825103abc0eae8386f0e3d8cb019e50e29430e3f83b250609c3b271e50e4f838e096da73a0400ec9c3b280ead43afe0ebfc3abd0eca43b200e9f438680ec85af44a4396046270197b4daac39f30b9883a380e2841823083aba0eae0386d0e3d0ca82de80e3f8196b6a20e2f800ec983b270ead03afd0ebf839f70ebfc3a7c0e6b43b200ead5af04a1185b065e92067c9aa83a240e7c82e620e8dc2e640b9972a148641102f600bd840214c8010ec881ce90ec803a200baa0f902d700ba802e796210a6c018380bfc038b40bafc2f3b0e6e2df6952810ba8c28a4003b220ec8c3ab00ebe43afa0ebac3ab80ebec3a780e18c39a90ebf03af46b81240e4ed0f41d625c38e0065d8e6a60e7b82e3d0e1f038a12040bac83afe0b89c2da70ec802ea40e6d82b02ea60e080393132f0e4b42fa8060b2e771d281060b419ad56d94dc73a0400ebfc3b200eab43af60ebdc39f00ec843af80e9d43af90ebc5ad4484393843a5019732c1a7c6a30b7e039eb0b8e83aeb066a02fe90e3b0c882fec1429c38773660e4cc2ea30e4a0392f0e2bc2e6e0bebd7f148ee5f552c10b5a82e340bcc425d442010b8b83837fda5109042d039b00bbb400ebec3afc0eaa43af20ebcc39ec0ebf43af40e9c4383c0ebd43aed0eaa9ac43f4393443640196f1d9fc39e70b8d83ae7066902fe50e3a0bf82fe70bfa02d370e1dc50e1ccd88eec2dbc0e3c8193fb9da54a042eb80669a5f694e8194da53a05591ee1ff82daf7ef0ebd82ffb003af70ebe038620ea943a7f0ebb83aef0ebc03a6d0e5f83af10e0e43aa66ad0f90e4c10c8c065ac3069d59ec39e30b8c02db30b8c82ea70ebcdfdc3af50bedc392c0bfe82dfb7ee7fc0668c1cf509ff5ff958dffc6cc00ebd83af70ebb83aef0e9b038376ac0f84312c196a099e839e27293b65620e49418220608000ebd43af60ea8c3aec0ebb439e60ebb83aef0ea91aac3dd0c1de4a4e2065a43a7e0b4e829ff1a0067f0287e07ed0287d0a79480b58839310e2ac2eb30a0802f2807be070bfb430e7dc2ff300db8730400ebcc3af40e0f83aa10eba83aeb0ebb038340e5e83aed0e0d43ae56a90e4b43d50b880659c38360b4e029fd17e067ea95328ec10a1ec1fb10a1e829e207ff02fb284dca3a0440b4f8392d0e29c30e0e42d6d0e5d029e30bef83b658e010e898187807eb82eb70ebb8183f0bea02ee00e48038ff061883921061842d2d003aef0ebc03a7d0eb983ae70ebc43ae80eba43a7e0f10e4a10a9dcc44bc0658c3a780e9fc3ab30ead42eee0b8a82da30eaec00ebb83aef0e9f03a76 0x10ec983b750edd83ba00eddc3af40a7d03b780edc03b2d7340740e9903a686e40e7b5b983a78074f829260e3902fb90bbe81d610edf029f70758c387a069cc1e61060b45a43a320a2e81fe9060e41fe807dc94942f7b0a0a400edf43b7e0ec943b740edd43a6e0ea843b7f0edd83af30a7cc3b770ecb1ccc1cc3a630e99db8d30e7b1b954743a690a4901b2107a942ef97ec07cf029744910e38c2b7d0abd82fb91fe0bc941a7b6bb0c20a58c59889c182c282fbc6e80ada000edf03b7d0eca83b240ea81cc81c83a626e26e40e6d42ded0aae02fbb0aae4182b078fc00edec3b7c0eca43b230edc83a6c0ebc429f10e8883b757310710e9843a654439ea49b06bfdfa81f3a0a5c81a796e86b900dc7570470ec8c8902aa50bbbc40e8b82b750acfc28fb0a7954f6df7152810ab844d85ec3b043a293ab0bafc2c32003b770ede03aff0edb83b6f0edc03b710ec99cb41b43a3d6bd0bccbb614c6410acfadb6152810ada41f690acf02f71003b740edd43b220ebf03b6b0edb03b6d0edb83b2372a06a0e8e9ae9af039ad51ee81eb25e2069e02de200dc87705ac82cfd00ed7550435330e0bc2f2d57c0add41f660bdb82f6f0ace65cf286c10ad9400edc03b710ebf83af80ed9c3b680e9d03b690e7dc3b6a0ebfdc98199ad9ae039a940297d6a10addc3b240e2b1ffedb550a81078cb553a8ec10aaac00edb43b6e0ebec3af50ed903b650ed983b670ebf1c8c18c3a336b30dad440e698d7b307aac3a7d07cf81f3b3c3aa40ebd9ed03b21069c41b70069c01fb707d84a2c3aba7fc0eaf13c800edb03b6d0ebe83af40ed8c3b640e8f43b350e9c03b650eb8829e20e7cc3b660ecf83afb7220620e8c83a366b20fedb780439ba00dcb7204a0e8d82db00bfac1aee7b907ca43a2f077a02c7400a83130439a8642831b042ea70b2c07069b03af11039fc0acb43ae40e8f82ebd0bbc02c73069983a6d6b57f7ed8543906db614a81003b650ed983aed0ecf03b3d0ecf83b3f0ebd1bedb6ab6ad143ae00e7dc1fb0060801faf07ce402d9088100b6426042ca37f20b2853a400ed883b630eba83b390ece83a330e9983b3b0ecf03af16f861aa1aa829390eaf52f9fc43a670b1b41b6506994296f07eb01f364bb4e80aec82ca00e7d82ca2003b610ed883aef0eba43b380ece43b630ece83ab70ecec3af06f75c3a270e8ac39b00e5e83af40e298a0e29c39bf07cb43a72cb98539041e7e0e8b034f47a7083a25076f82ca80e5fc2e7f003b3f0ed803ae70ecd83b370e8c03b380a6d43b396f5543a250e8a439ae0b2d41efe0a4d81f2c071e13e000ecf83b3f0ebb03ae60ecd43b360ed803b370ead029b40e9ec3b380ecc1bd140e8903a286a36a50e5dc3a6f0b2d03a2a07bf42da44ec196ec19e97b3067f5aad9f039a2ed87539053b19f1ab01e750b39c3920965ca2b043a2a0e6c13d03a7d0a9e6d35d4a81d75ea3b0400ece43b3a0eb843b300eccdbbcf0e88c39a80eb8c2d7e07c9c00ece03b390eb983ae00ecbc3b300ece83b310ecc83b2a6ee3839fe0e8899f439a70e5c43aeb0e1f43ae97af5bb0e4943afc0c2d7d0e8bed3728e810b5f400ecd83b370e2843ae40eaf83b2d0ecb83b380ecbc3aac0ecc03b286ec3039fc0e8819ec39a567d0e5bdeb439230e08430e2883a220e7c02d7c07ee42da77b17e10bc91efc3b3406785eada8c397a0777ae6a50b69361f94ec1068dc2d340b3dc0)) (cond (Nat.blt j 46) 0x124614296c06da42a6c0bd842a29060d01fa40a6f0207df43be80eaec2f3a0bdb41fb2102cef003be40ef943b720edb03bbb0eef03ab50eef43b3a0a8e83a6b0eef83b7377a0ba0eaa83aae07a0e8cc1ec80ada42a311440a5ac1b680a9ac2f600a8a14a82be7060cc1fa30a6ec2be40e0802f7f0bdb03a785a547347c0a6f029e30bce429ea0c2cee0abbdbd49b829fd0a7ac1ab497c842a0400ef883be30eee43bba0eeec3bbc0edc460a8a01f78141f7706ac800ef843be20edbc3b690eee03bb90eee83b370e9a03bbb0eecc3b707770b70ea9c3aab0e8c05083a310e9ec296b0a8e02e390a5b0296d0a8e418e10a5bc29700e2843a750a5c438fb0a5c829fa003be00ef843b6e0eda03bb70eee03ab10eee43b360a8d83bba0eec83b6f7760b60ea983aaa0e8bc40ad9438aa62f0a5e029b406a901f610a4d43bb607dfc18e00eab029b70e280296adcae54b04296a0a5ac292e0a5b4296e97ca42a043a720a5b838f80a5bc2ff10a7dc187506ab800eef43bbe0ed943bb40eed43bbf0eed83b330eedc3baf7730b30ea8c3aa707d07bf1262c081a660eea42de70bbe028600eaa400eef03bbd0eda83b640eecc3bb40eab43bb50ecc83a637720b20ea883aa67220e8ac39f507c458ac39a9183aa80e9d8283f0b8d018bc0e1f030e9c11ac38f61a7142fa30bfbc186b0a78c187363206ae9ca41abed84e53b042d7d0b6e800eee83bbb0e4943b680ed883bb10eec83bbc0eecc3b300eed038fc0eeb1dc02c03aa00ea91c803a297220e7cc1e8f6290e69c40ea982e200e9d0283d0a5901cf50b79018650ee982fab061d4186707eb94ec1b280e48818690a69438b60ba9628042fb65600a19000eee03b660ed803bb00eec5db82b9bf9c8039f10783589c39a54671a30bdfc1867061a000eedc3bb80ed943b3f0eeb83baf0eec03b2d0e8f83bb176d0ad0e9f43aa16fd0e8981dc2eb80bbc82e250c2f670eecc18b70eed41b250e1dc18640e2902ebbb6dc54a058a438b90a5982dbe0638400eed43bb60ed8c3b3d0eeb03bad0ea983ab90eeb83b2b0eebc3ba70ed91dac2ac3a7b0e9fdbec39ee07528387f0e5c03b690bad82eee073c01dff0e18038610bce51d403150841c87ec5b043a7e6230e3ebb71086410b7f03872060fedb6a1281b6da74a042e2dca8431904386d0e2883a630bcbc2fe20e3aee5f712c1060f41aac6246fb3e1d84ec3b042c67003bac0eeb43b3a0ee8c3ba40e9f43ab00eeb83ba50ec883a330ee983b3b7620a20e9d9bc81b060bb9c2ee80eaf42ee90bba83b780bbac19370bfa02a03baa0eea050bcc11b02df80bca02f2106aa818e00e1e1be6e7f6a2810bd982fea0bbc83a3f060e82e3052c0660e8f02a68b6da54a053dafec5a042c63003ba80eea43b360ecc03b7f0ee803ba10e8bc3ba207e0e9b83ab90b8802df90b8b42f630e8f000ee9c3ba80ecbc3b7e0edfc3ba90ee803afd0a7f43ae40ee85cf41f43a6d0e9c419c1ee66240e9cc3068c03b730e3b428260ec883ab707d983a750ebb01a66965ca3b0400ee943ba60eccc3b2d0edf03b7d0eaa43b7e0ebec3a2c0edfc3b770ecd1cec1ec3a6b0e9bdbac39f46ed0650e9c42deb2439f50e8fc28280a4bc3a7f075942dfd0bc841d68062941d6a0e194287e0a7a480e9a82d667440b7d90a94c6810bf8edb290a81060c800ee883ba30eca83aa60ebe1ce01e03a6c6e80e7c5ba81881ee1060b45ac260c4201060c02fe05280a2ec3ee58a01b98fe5b0400edf83b7f (cond (Nat.blt j 47) 0x17bb0fb0ebac1a41802d7b07f901ae40f0a43a710a5ac2d2f06abc3a64071a01efc0a6c81cad06ad01ae2003c240f0943bac0efec3bfc0ebd43bfd0ede82a7a0eff9ee83e83aea0ebb9da83a7376c0687c2cae0b5e81fe30a7ecc0c1af907fc9cd41af1074b81b2467562e00c7533041ca20acfc29fe003c220f08c3bb00eea83bf90efe83af30f0903bfb0ede02a780eaa43b3f0eff03bb17b80f80eba03aec0e9c4199d076e81ba607b842d7807f8429f90b9e829680b9a82d2cdcaea3b043a60070b83a6a3489c1b250eea8700c8745041c7f0af9613294a81074a42d2b0729c18b607aac1afd84c521a05cf37178cac100fea35042a2d003bfb0eff03ba30efc83aec0eff43b710ece03bf57b10f10eb95d843a6a7637d6076cc1b7f07ab4506bec2d36b6d874a041be80be07289d9c1bea06be02fa2003bf90efe83ba10efc03bf10efec3bf20edbc3bf37af0ef0eafc3ae30e9a1d501b7d18293f0b9842d230e8e03a62091cc1af9077a83071e01eab003bf80efe43ba00efbc3bf00eba43bfa0efc43b6e0ecd43bf27ae0ee0eaf83ae273e0e99dd81c4c1db006df0293e0b4883a370b4cc18c1be607280806fa01af60be8000efdc3bf80edfc3bee0efbc3bf90efc03bf10ee99eb43b5cf5cfdbb64c32b056a81e3b071d81eed071ddcb000efd43bf60edf43bec0efb43bf70efb83b320efbc3ba47ab0eb73b73d650076b43a34070881af80a8881af5073fd6a41c74078e81c7507a9c1eec071d9cac00efd03bf50edf03beb0efd83b6a0ecc43bee7aa0ea0eae83abe73a0e98d83c1dac06ba41fe206b843b7d06bd1f070b01c22070c029ef003bf30efd03ba10edec3bea0efac3ae40efd43bec0eda43a7a0ecc03bed0ee89ea43a43ab90eaf5ce42a43a6273b5ce076acb0eafca07bec3a6306ddc2f6f070b82bf30e0bc39390bdec1af306bc42d2e76006f84715e070ac30708429ee070bf617a8ec127c07e0abf400efc43bf20ede43be80efa43bf30efa83b670ecb83beb0ee81e9c39c3ab773754c076a5cf829370b3ec1bfe071e40321508107c078f01af40c1af20a88429ff003bef0efc03b770ef983be70efc43be80ed943b2c0efa43b7e7a50e50ead5cd5cdd3281da773c0a9f82b2b0a9a429ea0a99c1bfc06bc81ec1af30ede01af10a7b029e80b3e42a20071df6178cac1078e800efb43bee0edec3b750ef903be50eaf83be60ed8c2a630e9d03be70edf1e8c38c3ab30eaddccc3a3c735448143ab9102a740e8f42a3106dc6e63292c10bda01eab0a6c82af506bbd7d829f822307eac1cbd0a78c1abc97c532a0400efa83beb0edc83be10ef883bec0ef8c3b600ef903bbc7a00e00eac03ab47307321420ead82e300eb902a610e4c02a6206ba81db1062942926003be90efa83b710ef803be10ef883be30bf0eabcd0bc943afa075ec3bbf082a7837d0a98c1df90a98400efa03be90edd83bbf0ef803ab90efa83be10ecf83a6f0ef883b7777e0be0eac9cb8c0c3af90bc981d7a0e090392e06ba01d02f6c4a80b8d180bd918e01ae607a9dcd6a130cac107007db800ef983be70edd03bbd0eef83bbf0ecf03a6d0ef803b7577c0bc0eac0a0adac20eac83be10bc903bbc0a5d1f0e9e92982e6b0bcec1f67003be50ef983b730edb43bbc0eef43ab60eef83b3b0a8ec3a6c0eefddec2ec3aab0eabc1ec3a3407c 0x400f0f03c3d0e69c3bea0ef903c330f0d03b2d0ed803c350eec82ab20eb8c3c360f0b9fc84c83b220ec99e883aab7a40a007749aac60a7d02a300a68c1b200f0c818e7078a41ffb0e6a03b2807e0a8cc2ea20a7982dfd0ca42180429e60a6e429e80f0e01efe06cb03c390fb62180430bac018e306ba403ee590106ce547a6063d1da44941e280b490180297c072e01b690758c2926003c380f0e43be60ef803c2f0f0c03b3c0f0e83c310eeb82aae0f0c83c2a7ee12e0ebf83b220ea9c1f0e6a70829f00a8b0297f06bf03c2e07fdc3b240b9f829e20b7e429e30a6d829e50efa01af70eff130ecbc1ae7003c370f0e03be50eefc3c2e0f0bc3c390f0c03bad0f0c43c297ed12d0ebf43b2177c0ea99df81ecd6a6077e01ae82c30ec8c2e7d3f907bdc29e13018b20efec28e50f0d41aef7a736f0ecb81e620ba94297a06b882aaf7a406ce761f94ac10b7e01f30003c350f0d839a00ef8c3bbd0f0b03c2d0f0dc3c2e0eeac3c2f0e5ddfac4ac3afb0ebfdde83aa4079070074e8b0b6e81df6069f41ae6241af10bcd82f710bed42ea307b9c400edc5304ea818bf07a981e3c0bcec3bf50bcf2a7721a8106af42c7c07ca82e6f0b7f833a0003c320f0cc3be00f0a43c2a0ecd83c340f0ac3ba80f0b03c240ef85fa04a03afc777076201df306b8c2f6b0bdb81ba60e7c81f730bed93c84943afdb4da83a05fbc1e7b078e72a0c82410c3aff0ba9c2e7a0965218041ee5003c2e0f0bc3bbc0f0943c260f0c03c270ee903c287e4124773072069d81abf082f6a0beb81ee006ae50dc1ab877b73607c941e6507b91df82ea1003c2d0f0b83bbb0eed43c240f0943c260ee8c3c270eef1f8c48c3af30ebdc3077b81b7b083af90f0a41ba1075a039744ed003c2c0f0b43bba0eed03c240f0943ba27e21220ebc83af67720e9eddd0267b077b41a740a7dcfb83ae607bb029b60e5981d6707bcc1ebe062dd1b1cd01e3407bd800f0ac3c2c0eecc3c220f08c3afc0f0b43c240ee842aa10eda03c250eff43bba7e11210ebc43af57710e9e9dcc1bc1981de30630ebdc2b6b0b9c41883a7b06ebc2fa7101dbd072d42da1069801e7707fa81ca60a8883081ea90b4d41ca70e9a81c385c1cab23106cbc8c83bb40b5982bf076107af41cac003c2a0f0ac3bb80eec83c210f0883afb0f08c3ba00aa803c247e01200ebc03af47700e00e9e5dc83841b81883af60610e9e81bae0be9818700c1deb076f01cb40b6801e7607fa41c7c0a8841cfb081ffb07fdc3b03b78071fd78c1e60072883c33760235234073b48d81f62003c290f0a83bb10f0803c210f0ac3c220edfc2a7f0ed983c237bf0ff0ebbc3af30e9e01b41901843af50ada41803a7906eb42076ec1c78072cc2d7f079d41fe80e08c1ae80f0b41d33072881ff70a40eecda9800f0a03c290eed83bb00effc3c200f0a83c210edf82a7e0eabc3b650f0883bb77be0fe0ebb83af20e9dc1b01803af47c1f300aabc3a780a9b01bac742fa40718d607f802d7e07f9c506b9c407fd83bb10eec9a9428c1c6906ade5b20ca8196ca32a041c620a88400f0943c260eeb43bfc0eff43b290f09c3bfe0a9ec3bff))))))

set_option maxHeartbeats 2000000 in
theorem ok : empty (outer blk 48 620 49 0 start).last = true := by decide +kernel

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

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1.H1 := by
  intro g
  dsimp only
  intro hp hm5 _hm5f hm6 x0 x1 x2
  have hout : W93Bridge.Outcome g := Classical.byContradiction fun hc => by
    refine CC8.refute (g := g) ?_ CC8.blk 48 620 49 CC8.ok
    apply CC8.premise_sat (g := g) hp
    · intro r hr
      have v564 : CC8.value g 564 = g 2 3 4 := CC8.value_turn g 2 3 4
      have v1111 : CC8.value g 1111 = g 4 5 7 := CC8.value_turn g 4 5 7
      have v1383 : CC8.value g 1383 = g 5 6 7 := CC8.value_turn g 5 6 7
      have v1656 : CC8.value g 1656 = g 6 7 8 := CC8.value_turn g 6 7 8
      have v1929 : CC8.value g 1929 = g 7 8 9 := CC8.value_turn g 7 8 9
      have v2202 : CC8.value g 2202 = g 8 9 10 := CC8.value_turn g 8 9 10
      have v2219 : CC8.value g 2219 = g 8 10 11 := CC8.value_turn g 8 10 11
      have v3021 : CC8.value g 3021 = g 11 12 13 := CC8.value_turn g 11 12 13
      simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · have hx := x0.1
        revert hx
        simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1656]
        cases g 6 7 8 <;> decide
      · have hx := x0.2
        revert hx
        simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1929]
        cases g 7 8 9 <;> decide
      · have hx := x1.1
        revert hx
        simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1383]
        cases g 5 6 7 <;> decide
      · have hx := x1.2.1
        revert hx
        simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v2202]
        cases g 8 9 10 <;> decide
      · have hx := x1.2.2.1
        revert hx
        simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v564]
        cases g 2 3 4 <;> decide
      · have hx := x1.2.2.2
        revert hx
        simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v3021]
        cases g 11 12 13 <;> decide
      · have hx := x2.1
        revert hx
        simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v1111]
        cases g 4 5 7 <;> decide
      · have hx := x2.2
        revert hx
        simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, v2219]
        cases g 8 10 11 <;> decide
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
