import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H3_R2_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H3.R2.H1.R1.H3: CC8 linear-resolution certificate + geometric bridge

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
  [[(1656,true)],[(1929,false)],[(1657,false)],[(1673,false)],[(1110,false)],[(1963,false)],[(1401,false)],[(564,true)],[(2748,false)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x106d0e2087432804019084411ef1f9c976219040325d8c100c97650421d8820100cb7670725908641cb642190436e592015c5f32e588241009632005200b9735045b41caa36e5e81d8eb97a0725d08641974c63b041cc21d082011b5fc6320906dd3b0ec1eb9fc6b0403ae9d41dafeb7a047dc3f6a1601cba854906ea3196c1167c6542090725d50e412400e30097535044f43953c6532090402232680e0278503b2e5e0197ba95a065d6d92c14821d50a013b19508641007f09847f49882e898c9c89908b07b6e9f252c1227b74c93b04f12700c9735065d7252c100c973704021d950112f0875438059531cec100b975306e5f196c1ba7c65b0402e9d40100cba950402a5d44100ba9540401ec0f6231000003f047b08c48c89846b48cc032a5c4100cb97104032e5d81b98c97b043f002a5cd8100a9746043f43f836e5d2010fecbdb97a0402e5d18100dcb91044944900372dc410db742805976dd2810db87680402e1d0c12d961d928198654290661950e41865a94b06196e52c10f81ba00db864046e86eee1f24ec11bd0a87328044f46887ba6c94b0448c4b47f05904ac01b21f71b31f81f92281740087656043ecb00b76450436dd96010bd0be0e20e30b80eb0ec0ef0f000cba650763b2da810fecb6804032e1941ba5c94b044cc6b04f84fc5b45c19690ca8165a732a044f85cc5d87b03e001a71a81ed1ee1fd1ef0b80876438042a1d92010d876480436dd92010dc76480421d94e0100a8733046944bc032dd941b76c93b0436ea12010f008763080421d8ca010063201072dd8824106743a5d0864106d0b40fecb5804d07b0b6b54c93b04800cb961043725960100db964065950864100db6560436d50a01006d4d1e51b72c03258d41532610b05d5258ec135240016b1b11e1101c461c016a1b01e04c024c84c119806906acba7619041b9cca586c1087610807b2584241006a800001bc11b91ab653210905506aec921090421d4ca0100964350562803258941b75c93b0616a592810db75480421508601754962b04017e17f1ae2821cc8601211647772ea5824184a962a07b2588241005e921c210842010d8421806136e4e8108432180658c842415855401731741a3742961b07fb2586410dc9638050f963209058ca442c184a763a07b1fe5ac117d0d843280763b1d281742c91b04016817884a762a06129cca8119cca582c118016416517485a764a06152a4ec1ba7c96b05cfec960904c86582c100000007c113c0f813d13e16d13fa97654906e5d95241c97654907a5d95241f976549072dd952410076545065d9506419765429065d950e4100ba9740402e61d4100cb97404036e5d010db973806eb6e5e8100c9875072eba5ec1cbaf97b040150c8010854328042950ca010543218072ea4ca4100db984072e4c824100db76204036dd9010db7638042194ca0197632190436e1960100b943505976e4e810aea5db94a043694ca0128015084010542108043614860107f07d765c93b0436ea160100cba8506ea31dac10710a863280400aa0ef0ab0f00f11200f20f30db642805571d783d019df0b6864b93b041842990ca010f4a6db94a043698ca01372e995241ba6c93b043b6996010fda658041a41a82cb6bf25e810e10da87680436a1960100da74404369d0a010fed768042803690ca010e46c00dba658041e802ea19c100a8650048001d42f00361d90186db94a0763b25e810864328043a6d9324ec1002d02d42d83942dc3618ca010d865080436194a010b7765910b065d9482410770b60d85208072e9d0e4174db93a042d21690ca8185a742a042bc3183fb5d2012829493000fec978043fb2e2010b91800a60b600cba7307b2be5ec116e9724ec1b86c93b04283b7f2e2811800a0fc9320907fb24ca41edfc97a0429c3fb596010feba88042902a4007a0aa97321090724c8424185a732a06e9f24ec1001d036e4ca01765932b0402194881008652404219486010ed852806176e528179f215430a04150c42010862108072e4c4241762931b040000000f04000013c106707600ba8600436ea1a010dcb86806ea325ec1cb875490436a1d60165a874a042a1d4a01cb8743906e1f252c10a743280595d0ca81fec94390403250cc100c9435076bb2628100cb437043fb69a010eda768069f6e5281cb94309072e50c641527431a0419484201217430a072cc842410a8721806e1f0cac1fc321090403f24d41edbfc3b07b7f2628187db32a043b61da010000000bc1000005f0400001fc140032e9d419764219072dd086410d8642806192a4ec10d64328075bb29281d6eb74a047baec97a075bb252810feba5807f2508641ebfc97a040000008f07fb244241ec932090690b246c1ba4c93b0436e90a01 0x49d4ff90b4ffc3b8e9862e81741752332341e22371771783bc28d982f4dc0b07906a22930dcb7621904f0da762804f0e4cba763904ae8bcc8e89a7258c824100ec8fdceccfe0fe50a04b04b4fef2e9d524113206e3f4875dc4b0421671683b50c910606300ebcfd0ec0fd4fd9094fdcb8cbb8bbce07f1f83b4a8dc97a043b6ea20106f0600fed858043fb6a20185db74a0617725281daec97a04fca1769d2810da7528041bccfc369cca013b2cba731904dec219482010703bb07100fa0fa4fe0fa8e942a190a013a63a80ea875804ea403b6a141eafc98a04e00a8652042a194a010ed865804be83fa996013a7864dc3b0532f30a87428069ba1d2813e1e8fc97a069b6dd2810fe865805650cf8886ed74a05d0b706c100dc8ee0f9c6ee197712c10fed86807b6ff26c1fedc109043b6e9a010edba58043b6e1a012e71e1b8dc97a0696e1d281874dc3b04dd001d0c88137f446ccdfa1cf706c14d200d90ea4d94ea8eacee8eb0bcce9403b6618100d876204bbc3c4ba03fb6ea01d94ec3b04eacbcc9d36fb25e81dbec98a049f86883a8361d4a0130d80ac4d88d90db83b8dc2976dd281a5dc94a069761d281a65d94b04e8cd8c01d0c8013650d8732804dc029948201cb8731904db549cc4281c9431090403323333783793a837a00a8764045e8df72ea18e4100da87104b900361948137b2f533b3782e72b300dd0e8c372996012b500cba67045e4af0a94032a36f32b3703713a012f2f200c932304e840310c8017830a00a10a20a30a50a60a723d13a0ac26ccb97649049c82c42d02e4ad82d88e88ec9dc9a0bd8032636b32736c1e436d37c2370e31a21a31311a60e62b50ea3c1f361fb0ec12c4e002a5d4c197ca95a048e01d429c99c3fc2dc3bc7b48ec5803c03c4bc83cc03b6a1012721f100ec63505521cca812cc0da8548042b021d502011e4342a151884281da7ec6b041882f830ee0f000d84dc4912b1bc0f900dc02c87e85f8b0f30f00f8b75ec3b046e802f933e1b636e44a761f6e4e810f30ab0e31e11340e42e60e72671e6c9654290725d50a410a207f6dfb9fec6a041803c86d72e9d4e410da7548042b36bee5e811f20fda8480403351ad365337233121343fb2e60134e3fb2dd424192a750a0402eb3302ec3311a9332361333004321204025084c12b874aa03fb252010fec968042a87d02b43c859c1f940a40a50a60a70a80ae0af2a00a90b000876240421c84201cba72190482280f697cb95a0438a4eea4a8100b975107b2e9d641ecb7519064a9d468100af85ecc92532e4e810660b8009632204025cc9c10a600a9723043d82982a02a43e9d0a010a923dec63209048a7fec6a043fb19601202bc2b02e06e42c07d002f92fa2fb32a3819c02a5d84148029d948106a22c97ca96a04036a5d0100cba97076bfb26815c8b88a402ad1b72f22ae2f316b2f4323fecba7907fb0c8241fec421904198025d90c10097645072e9d9241007654104bbe5dbb12c1009643704025d0dc100a9763065d50864100643200403a61d411b41bd12500ed981042c0036ea5411bfcba9429072ebf26c1cb9763904036e61811bdcb94219042f002e58d4165db94a061d6e52c10db96580461af22300fc97204ad0880361d960100d8754046946c46f86fc3fb696012a11f22751e32730b91ba222009bcad09c04b4ad8b95317cc976439041a725cc824100876520421d94a010a8765804369d96011f91a8c965219055a7db93a049806e07a88df2ea192411b900994aa8998aac48cab0aecab45d8021d910108764180421d90a010be0bf) (cond (Nat.blt j 3) 0x7b67f1ac11f5a8ed97a065cb706c102ddb70ec106270181f014f56c803fb29010e10fea848043844d0a1300f41fa00fedc506a3b71e81142b95242bc0370c8c128cc062c3d49011814dcfd16b03882aaeb7262810aa00dc755042a890ff2e840f44ff80364c8c144aa45dd28c1f82b82d03842abfb4c824112e32bba4c53b043bf714c8241a8fec7a0429d4ca01c75ed3b0403ea329087530804fb37194c241134339dc7f65b043ae5ce010a428056e0ec1340ea4f6014990c15ad49cf915b55f02c8bc83c4ae80365cd4100dc735043c0fbb64c84241fdc3209043c11c83948b82c01e439c894bec8983803aa152012e3a8eb97a07aff726810fba8feb7a043e03d3718c8241b76ec3b04e8803b900ed875041f76ebb26c100edb840403b6e18106126d0b71f30b8141ac1b003b65c4100edc71065d7b0ec112b3b50fe013d14e4ec54e803aea101073ba7ec3b04f0032104051802d0842013be932c61b041ec7e802d0c9017cd0fc1f068e28a852f421484201c97521904646d35d4a81d75ec3b04ea8b9cdf75fb19681fec61090404e7202f891e50bf2bf195024100e88b8493a51872e21e32004e43a152a0ef4b24243b50b4321804eb0af5953b0ec12750f02be0f10ba8548043c8d0f517b6bf26c1fedc609046f6a371968100de83fb6d201bafed9a06d365ce81d97e65b0404fd4fe00fecb406ebfb2681203eea12014a000fba840540f7ba7dc3b0443a10fb842805282e1370ec13a2013d81ccec02fc98c04af36c4f5524ba8d97b06ea371ec155600dc7650493fb06e1e7dc65429041bcae461f100c9721040365c8c1edc721905d0fedc980403632a20bb3660a1e6532090451803614ea0af4720b036d2370b12a0ba4d73b042d01fb994c4241baedc9a0771f996c1011fccf13953d1d0fec9880403fb2581dbfec9a043f6e92010fdba88072ea1ce41cba87290424663b80a436122b0a50ad0a80aa00e812ed1dccd12f53b00261d5c13e5606c40150c90117f1a0c9854290580fe9658045d41b003a5d84117500ed767048cbb5950e410650a2a4b972a04290812eed8f97b07b7fb2681fed7219065ffa4e8193ed92a040365c8410020b51b106d06f01198bb08c7b6dd8e4156a3f6de815c3ea152010118929d18cc812a46e003b10d4113dd87ec4b048835d3b0ec106a3af32e0a42108045a45a80210c90100a4324041ac4fc035d500116a13f00d6543047f01b45d48a0400dba8204af44e01a769fb0ec11ec339010dc1800325cc411ea00ec73504021cc801ba8ec7b04a2b91fed76ec3b072e58864193d762a06935d8a81a8b965a044c01a01a438403b6dd01066b76d93b0692dd8a81012801e050bded8fc7b0418803f1d941ba4c63b047e4047c0e629e0feba480418003fae5417bfa4c82410da83280403a58c01a8b963a06ea318ec100ec633046011cee9318ac1a4b963a07fb188641db9ec6b0402b646e1f538ae50447dbd94c82410aa1f03920f94403f72b443d46c003210104f90cd8b9c290c86012be1ef1a8ed7320904021d50011ef84a973a059535cec10875318049cee5f596c1f65310907194c4241a4b973a07b1fd96c11e300dba42043b6e92010ea07bda8ec7b043fb6920100f94bbd0ad0ece9cc807f0032a5d813a398ec97a043b725e01badc97a0403725d012f5ca93209044d7713b0ec1edc3209045887085b0336c01084ef508cbbcbc0cb0bf4eac03bb4212794224314231e623b1720dc765804380efcd1a0381b4f4131720e91c4d0b809805df2d8c82411c5e69d2d8ec126d48bdc03b73b83fd 0x10e7464dc642190406e86ea0ea76580569849d0d57f062230eba658059b6e9b712c1fdc4219044d8684c9a9bae528101b8db90b85a1ecba7dc4b041e9aa01d8067b6e067c6e15396e26f10087546056e50e91d58cc029d50010e947c0eda5480401508441cb54219041ad1ebd95086411ab06b613ecb8ce0b70a40a60650eba5280402e95181baed97a041ffb67d96c11c5902e94ca01c975319042c297658e81085310807f18c424112c01ac3254c82414fea4d953a041b81f41ec05261ab16c1e94380a96340eb9748054a05a53ec1f406666ab6676ac5246ad0b00700fedb5804aa7b7108641b87dc4b046c908e1e9cca81b74dc3b0471ad1af718c45d83ee14a01176b85dc4b04029d488157d0fba528050e118124614c1b13882abb718c2414f007d12f01a853e4ec403fb7181681f0d1611fc145ed6269008752005216f4280b5210806d75d0a81013d19f440095432055d0025d51c148e018cd9e18d13c59e90bad5370ec14351d0d8876169d8e81202e14ca016001d4c8c14e306f51654067362f6752a3188f50c402dd500116e542631b050c01d725d8c64159252500b8546052019bd39d9c0025d51414233f7c9743190559850fba858042ea14a0107085d742a0479806685f35271383b6526431a0404bfdc6ec3b0560614b44e1017fd9912f5998ff0025d0c014bf07e54a753a041f8fed2c50b325d842410f5428761a042ea10a01682e10ca0100b85440440620fedb8804192e3719681018f04dc50ba43280402e95101badc65a044d481730f45be018dd2bc64e5f71968142a761a069365ce810eda42804063212ffdc610904382ebb71e810ec5b6013cd29d8c03bc38c19dc0f114f9818818c021d4c014a90ba853804f945911ec25b64b91261f72c4d05a04b04a44a81d84ac062d0f70f84b50f90fa138284cc59c4ad312812a075017958a979928d8b0cb0de530f85b45354b40742108045c4bbcbc06a21d2a4ac11f22e61242e73a52fe2ff084c04bcce4c1251805e26284a063884a753a053865d718ec122dba7dc6b0519438c05bf0eba8480402ea108106bebafc9b044f03fae120106c0fd26e0fe07c06eb8ed97a041e405fe4760fedca805e1fb1261295a71240620ecbafed7a043b2135d4a810ed4763b34690f9edc61090405b35f85b44715fa4f447d3ae00876340421d50601976320905518c8681011b17d48884d85d90c9726113422400a984007b64c824132210d80357b4ed0a7321804e985d0ae804684fa4792b60fc2b9173012ccc9c0261ccc100a9732040365cc010098741043dc3fb5ce011af473011857a97e44b32ea1d24112c36206d10dfd18c01d50c01548753a04df8ebc6d86a449c498057f5e45a043d5e65f52e636b16a3330f746916c56e4ef46e1622bb12c2aa2ab2a0cba842904a843a9d52012a100ea97404cf8184bcbfb1c8641169248ec3fb6120100edb930403b6e54184d762a04036a1081171d96ec3b0478c73fb133164a8fed7a0405744315e90b52260eda848046ac5b292dcca81167372ea14a41369163a8d965a042937195024136cfc65439076e7f1ac130288389fa4b752a0431af06a53abf72681440427975dc3b06dd770ec123abf6de81340565123065066a8edb7a0473ea1b206833616ab7d963a06e7b71a81)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x15b100a7422054a8183bb9ec65a076bb196811403695101764019e818230ac5f9db9e65b04d84fc83762a4b953a04183512b1ec12c4bf2f4019df6ba5d281daec74a065fb196810a82f001ed5fe9ed9fed9cdff0182b00dba7506eb6a5e810611fd715404e9bc95cd6b9db088d6d97bc4f44f86a16dc4ff59508641e654219042a50ca012e61a65bf0fb77bc97e65b04cc58d76ebf26c1ed6321904ad43f6d5201ba7d63b046d4466c63f1b01b11b21eb1b31b4b8dc74a046d403718cc11f657907b07901fb99987a401d4c9c1edc63190403718c411e717001e91ab9fa9989fadfe8cc03f81e03fca6e25732ac27746d1ae1e507908fc47998a45a407a37e86617ea6a707a536524629179102c01f821d48601526430a041edc13f56101f9d1e449006a963d7e632b2e01b917b0ba8508043e02a02e21650ca8185c210a07b25d5241578975c62b0429c2a0031885c12a152d13401de1ef5de5ef98d9efdfb98dc826b57bec97539046e05c03cd6809fc928b1a15fd536314a8d727070382941f1086a942a043eee1b712c17a10b8621804f4407737b87747b96317bafedba79041ed36316542109049915d06cbf25d4e411690ec579c63210904ac719084241c942109057cdbb14b325d8c2414ff521630b05b94191d650ca810770787a8dc3210907710842412210ed0e97740fba6580725d0c241bafd97a048590c281d94fc3b042e988601a6d942a0400711005fddc97539042a17fc29c073d7a273e7a35fb7a47b3403919f13f54e1bd83946b558039c4c95843a49cc4cd5b02a048178c9fc3b694a010096323049edcf65b04217c16b16912a0e71680e91670ea0f022d0eb0ec17b0ed0ee0ef1fa017dde808f49f3fb718641179542c61b042a57e2eb7152810a7532c60b045885a693714e81017c4ad03b7196016fe2365221730b97428043ad7c88cd7948a459c3b71d201742c61b04072e6387745ec7757a42ba0a89854219042a02a59ad3f0880fda5d710ec148ab42b024a616e4eb0a901caddc17a5dc98bf25d90a414bd4ab6a45b00ab00ba645043fc30a75218048f5559b8c29864b1017948f449821d48201dc4310905498c428101785de72e90c241cba4319054590c2810ff0875108048d1d650c68185a942a072ea50e4101d81d85d8bfb710e41fedc649041f84edc95ad57f43cc8b92b03e006f873d73e5b673f3c8e44c900f40720087532050443c3725d5241072fc97549065d70cac1975c42b053889d08d44e4cdc2c0e3c6b01e130b113b0a7420805a88021d08814a40f84b04d2e140f9546c406f07355ae7370094320040250c8810093205058c51d924340097307053d018418a5f0842810626b33e30eba858048ac02ea14810e506222b12f26a0630edb85804021d48810eda858043fae16013290a2fedc219042f418028ae1f70ac1975dc2b044aaa1b712c14b00087420059c12c439d1cea1370ec147e0e74a6fc6420906e365928117d01c855e9c8d2e4025d4dc157c00954300552a54e814b7d65320904b895b139f25f596c1c97f65b042ec6bc0372a5411f725b943b724e014bebadc94a07fb71da410bfa4dc73a043950a9d4681975c61b04031841410b00051e00b901ab1bc95a9c88fcd1e11812d00325c941dc93209059c8e8a4cb182c11bc00c9421047a8e00875420616a5d281975c64b0433ff 0x10edb98805aac025d0d416ab2b57fb062d9ab03a9d0a0133f283b726201159b19e126a02361fc07642fb7edc6a04db4e8564c3aa14a0136e372985c32b04ed49d80063f0192b06194ad19c06b81d01f41d41d8df8edbf71d4e41c75d32b04ed4e88edadd3b4ec10018b1063d9dbc18f80649c6e25d7712c115cd8025d8c41099b9988183f2ae66a1a806e0771bc07036c4f326f019d41881ac6b96dc3b040063c418f362d4f467e632c31b046899c83b6d8e01edc31090696dd928106500db96104cf0d9cda03faa160100feba404d83adff1ac12640eb7428040760087f09ec2986b99c54d4182766f5f31bd3e40018a273f0a8542805689a908b1abc7ad9b54cc0061fc18e406281cf418e62e953f3c7e5a8802a151015a02736a20ee0a84328049cdab03bdc8d9a93ac38c873e23473184b953a04a84a882a610a010db84280419d4f403b1d541984c53b07b14c824101cd25d4c82412b60a85328056f8947c06185b963a0436e152010018b672f062e018e726a0f707566c1ed66026b7b1061b1988685fd8c0ad11890182127062c16a41fd1117e63e4ab4b5fec754904fd83f6e960142c408bc0061b98b58d42946c590b0c6c100ec7650529836a10a01662a8b964a06a2dd9281dafec7a058f36dfb1ac107b63d6a963a001866062ac6857dd8cc036e94810d7e18918b01f296e5928146c01c8418aa062e5fcc9897f84f0294842010fa8658045ba96dd0a81a5d742a04bb3b6dd0e414203fb5b43e400183d06288183e6fb0629018b36fc0ed330660325d71cec12356371b86650f70ef0f0060d97ec4d57bc5a5fb03e7b0c84241061e43cd7d909e5d7f0ec12f30ea8658042a1886013392f9b94ec3b053e21ae50a8186d942a05dfd2ef6e3b1ec13e84f4001833061e01834061e5bc4187a062a529ceecfede9916f20e3326636cb97539049cc38c8ac6b9763b0e40e5cb4210904395add7c11f83997917a439deac4a83a04f84fc186ffc4210907b1084241ba6ec4b05fe864a4781ab69bb12c1060e7fae50e410e7a6b942a043a0369886010018294bc5836e50a01060fae53f0ec10e42021d886010ed765805db6d0a81001823061a018246e1061a91479522186a9d8978d7f9899e1f86271af1f963216e6a94b646b6600605f25f35f52ee7f1968174db63a07b7ee5e810ed74280407fe7280618c18646bc0619418743aa1780f2179cb97549045e65d72d2c112873a5eb4af2ef7340f163e00ba7470445bb5ec7b41f57b73307f31fa5ae5ba5e313e85db64a07b6ff1ac101fe0183d6b6060fd6d4d0ef5ab5a15790f667e7b31ee32d32e1f70f30f5cb4310907f10c42410db432807b6ff12c101fcdbf41838060e5ac4183a061a4dfcb16d0e716e0795ee16f5fc7315e22e60e8256cdffd6c21f6e928156c0e95a55aa573da7ec4b059dcec479c37ac3263271f00ecec43109043b40061943bc3b5fa95e250b0c6c1fec3109061f6e528137201fac1830060c418617a41e57707a73201ea57e5aa6efec64219053bc07e9060b9fa8182f6a7060c0183f1707285a95e47a200a7542057ad3dc36e95201c954219046ed7a85c961bc5f5619b36bae5e8143314ae05dc8996dd4bc72036e552010da5318049e296e58e81001826060a05e19d479865b0) (cond (Nat.blt j 7) 0x12ee062edf899adc988c46b9fa42a1faedd7b0ac10019f3068e41a69061dd6ec18ed669cba76290441ed001a370699f2e9d4a41060809bc1c80062b5bb1bf97fdbd01b41f00068d018ac6c26eb0648d3d845340019ee068cc1a6300a765405ff10b83fc05053c0062a3725d4a41333268d652109040067a018a506600edc630509d7e10994cd4c803fb1941fe65409042f818bb718824100dc625054c5882c1edc21090421cc4201973c21b0400688ed3718e813fe3eb520062d8eb03ee95201466b4d853a054991841cb63b196810019b9067f818760eb65a3fa2b1062c8ea1494214c82015234227c1aad35d4e81d75ec2b040066d41a2a7ad0e60e70018bd061c419fa068a54fc02a1d5c100a9851065f2a16814f156e6b26ad6aedcba879050f1fa9c843fb72e010a9320807b72a1e4106d04321080419847780d9ad4814b7b71d4a41067229002ac41e3001866cb9752905ed889890019a6067ac19a7067f3b6e5da417d6ed5fe92dd8e81973c62b07b718ca411bb1950e41654c21b07194842411341395a72785b947106194f5ba491a4d763a05217900183bb9dc65a0478c0254c9c1c952109049ccfc97532904294c820113fb1d4e41196c6975d8e812ff0019754fb6e1532ec6210907b6dd8a4116e001972284b15e818381b175b962a0658f086c1c96210907fb084241169d76ec2b040a4b753a07b6dd4a415274f023fb18ca415a34a25a4a4d753a0404ee57f4ed5a215684006093b25d4a411b71e4e65210904057afec752907d94842411e001ff946be73d3790608402a14d01c65321907994c8641f653219042a0c820176a1ad328751a05ddd5c17001939065f8193a065fdfdc19a0066bd9c18004320204150c8201074320804210c82010a43208042d0c820172e063b0ab58d8e8dcd8989518c82812bc16d7362be1a11a2721c9763290519dd849f09ec68ce809ac8b16b1d918b821cc8201005320205a818b42ea55201c973219040214c94100dca97059f54edce82a1082012e4767560330428751a04031d84c110309c84562a01ead1d10bd1b005b946853f3b547b36036a46a4a71ef00ff529d09d299484036eedc7519051e12a94ed2a54f94e94f40060b019687e0065a419784ae6281e47355ff00a76500402a615415fe060d59c89b1440737f4743ec475edba87905afd1d43369edc753905281efd1ec00609deed2a46309df26150e41201b771d0c2411b4063d48a47d000ba865804594006088193e7b6064fc196e4a43773e446d6b846efedc7590418b047826473316800c9431045270626171d2c10f9fdc7549041966dc7421904fd5a3f437806e3aa0018f2064dc18f3064e418310750733f2141d8b9cba1de1580fd912decc1e1e98be0bdc0063c819380659c02a1950113cba8dc6b05b9dba0182edc65439040063b819337ab064d01963061d82ecdb1ab418a672913e0b109b95b98182c6f16e86f00018ec064c418ed7aa064cc196206e06b00edba2043b6e8a015a0bac432a04b06c06a3e906d2be6ed2752bf23476f53721ea9df4bb8bbc1bc5984c63b050064a46bc584dc63a0613714e814291b201e8dadcfa52f8bd92f4e983b610a013a484d963a0407a006e32306f6b43e64bb2f34ba3a30ed854804e8617658e810018bf7e906491df4192646b239cb9854904adc389ae48e801d50dc1 (cond (Nat.blt j 8) 0x5fa0295086012a30096427045dcb8021260b75ae57c260001b291d685694295023da8d932a061b64ca813b90fa821804aa821908601a86fc4b0400ea8218048e2a2dcca81a8b932a048df6e7f0ec1eb7fc3b055d03add9601079007dd6de1764ca81577ed9fc3b04006ad4197206bec1b2a147e5ca018ad066062b003194d41062c44d4214c8601067c419793ab3646d9530cac141a90da4894006ac01af506ac41af6065b81af706c9883a93670a43bd2dd8d900965250402594d41965cb3b0419e5067b019ee13f6fb063fc1ae806bacaa0193306bb42f11b76fc3b041864066c0aa3b6bedec13a22ac068a8299086012a406894006aa41aee0659c1af0521640b045a0cfb25d902413f233c06191ce8192d0619c18a306390183b061dd3d4ce4006a98196406bf325d482410793b2005320105cdd5e818a0060c53965d72cec1060dd3c4cd41abe06b85d658ca8106b8b2ea58e41b96fc3b05d76cca812a027b0ed754805db6cca817a9061889e019640619c019084810658402590941001a7a06afc1a7b06b80193806b841af016416516609432080459859f25950e41061cc1a313f277b4e84201671684e70876318045a32e9cca4107a0740ad0a6062a5dcde953e9dd019ab7e74fb7e80ef74b0c186f06e063e9ba8bf41a819704b65b80a50fe3ff2710e000da85104348527d100069d01ab9069d41aba064c81aea1a70f55280f65ea06466d36d5b666c1b41418f86e8065b92d09f028c3f09bc2fb2d88424185db63a0402d8c94100192e06b981ef2ea14e416624fe0b9060f14843ddc894914bdaa049420b006153852653600192c3adb75dc2b054b94a14d00069b01ab1069b4192a62a76e56c060e7fb6a1e4156c3f400edba004417d0eb4fe0ec5e06998cd8c2a1486015326fc6613a66a25261a93a80e652a294a499217658a810fa001a6706ab4192506af4b2ee6dbe9a81490390a478336354a03f43bc3c03262181d802a5d981003dff188424100963250548cfd80069888f42a588601b76dc2b07fb658a410a03f20f00142149c0068f418fb007652104aecad88dc3f0e9dbbd9d53e59c83c82eadf719681400068ec1ab0256bd49d6c05905b56ec18335f853a53b10ae43e83df71484241135973c52b059b80068dc18f506ab4afbf71d4a412d4e08c58c94e58c02cf18f486c1b76ed2b07fb484241001a77068cc1a78063c15cc51650b34e60b4474c97fc6b04ca8192b57357e4754764e0bafdc9a051d938bf70842414764ef36e477001a2e069d018ec06a9062b5fc97529055bc4dc6210907fb718a412265ac691bc1925001a7046c56e064912e40068a418e72a82a30e946937446d56b5aa4b82f056d56c00c760305487182c1218760a06a3714a810ba82180400688c1a69063841a6a069e41e418f20f7201820369250f018e42839b594c86410e60e7538060c8db0db4a060d5c8036a54e0100a9534049772562074060bd2bd8d93e419390fc0fb0f9533328761a06a3724e810e4001a63062ec1a64069cc1ac4b87073063b03c401cc85417f936200753120418bc0053211042f42f94c0182a7f326c84a752a04182c0f30ba9538040067e018b5069b42c8e57229adc7060a9c99bd5da41c05cba843905fbea2dd96815e80750764a90771aa1af5fd 0x1062e418ba772773cba74290549c18b0535062f18c418b1063f98c8196f063a01972063a576ee76b062bdab402a151810cfe5c859e5c88ad8afdcb419bb6ad081a6d7297b667d2a867c001bab07084be076ad068c5e9de84b18006ea81a683e41c2ec890499b805f92dea3ee5e81065d9aa84997368060f19fd8a5b762a0599419a55e9064f03068b9fd98cb042c1063c4f998d418b4063f4066966a063f19c19e19d59e807f32e4001ba4069881bfa47f1819b3065c5a9430076531041a64068a5eb53b818367bc66077d6396a7169001ba2069801bf85e3433060d5eed8fdde2e930cac163763b167359ada95a8d9c01a276a4b76ed3b04006f901ba0068f4197d5fb1948241652c10b043b42a54ca0166f06016c33136b66e065a59f7fb0c8641060bae57b0ec16287b3a4b952a04025d49c1001bbc06de01a3506fb4aa08111c8fd85fc19fb065c1da81975dc6521904e0e66696ec1663656b86250658d8a0182962b6367af62c62e7bafdc3219058f98b18f0006dd01bba068c81bea0f06aa1680f1005320304cc9aa1ad59a40294c901623193ed6cdf99efc19f87ba06592976d8e81379001bb6068b818f45af1bd5b400ba84405bc18dd2f856a53f66a4fec620906169d8a81ba7ec6b04006ec01bb1068a5198e7380dc7328050141968fc652090594b0c2c163b138fedc30905aa58817d93d97e589c006d981bab1419ec00c763107f25d8e41fedc63905a95a9d7c8006d881ba7068808c96c425a33f36666a41390019ff57a06889dad2b10a1a8c8f17c14cb186c1a8dc53a04006cf81ba3067f018f200753200616a5ce81067c0193a7665614a713e67e2370ba8328057a9ccb186c1a8dc73a04006ce01a6206df41b7e06dfc1bae7641b1069b8180e94e9930cedc6e8fb819313ed5a7066f82068a81a2212b0019f5067d8fa58a95e0006cd81b3706df019f406df41bac0680b212a4630b367862c06ad419332fb57706c063a9690fa01b253ee06dd019bc0b500dc435058c97baea770ec100fc63505e817ddaa01f0a068dc1a72067e82f152a4ca814bb16eb6596815f1d96fc3b052ffaff65e8106bec006dd02e9482010eba548069764ca814ba077001b6f06dc325d906414200064210041fd2a52a0f9d2de9b64ca81073001b6c067901b6d1999d0f54895814842ea1460147f6a643f42f0f685c421a0418ff430fedc429054430064819622069919949d16062dd9c81af206d850f92c93881bc021c84810600ff0019bf06dddaa96819d8b5ee677181f50bb1d770ac107d00c3203070b54c2815f400dc5370418fa3b5062c419e7001afc06d841b6306dc83850d8fdcdec8266dc65209046ec6e0ec495fc1f73b00a506684adc63109048e5bd019bb727066e4006be41b3e06cfc1b6006dbc1981a6c6a2578cba87190418b80874218041ab0064cc2a508601182ed0c0dd401d508010da8528048f85d8ea9521d8a8106380ea01f41979c963109048c419b3066c5bfc19bc0b6001af106cdc19af06ce01b67009752505d710ca8106b0e33fcc972109041ac2a14820100872100578818e92b152d975c93b04187f53937d06ae8e8c1b2900c321304ac019700695e75a300fc4350403f1cd416b47356e06b60628119ddbbb6bf1ec156c422062d1de88eddf51)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1063e84dc5a04883b72da011a70f06a06a100dc94305eb87d94b07197652c1b65c94b041d6db8edc6a06ebb71a8107d0b86428042e990a010664650ba86280457630a266c0e50a446a13d0a700dc933069971d2c1a64c93b042a028c1cef0a613c0a9001c6206fd81d7f063936a10864106e1fd101d7000b6524042d948201741941e04d84e01ac2cc1b41bc1b80075e41d7b074a19fd93209041a40074c81d77074cc1d7806fc01d79076a18842d01b4a16f6e1d976549065d750ac1fd97549045945a85ac1ae40ec765807fb5086416f67fc435ba7ed4b042f01d3816b17306edbb2bf66c10be1220bfd976439041cba001d6e075bc1be7075c01d7fed97639042cc3a05a6e9f652c10dcb858040372d901167074c52159802b03dbfb5d0e410fcf975219040371d0c16eb169001b37075a08005210205ba431944201b5c762a041f44426865931b059610ca810fd480075801d62101c01cab073dc1881cf90fc001c24074fc1b3006ee01d610629a14a4c6c106c0fa4213ea1b652c1720528431a041ca7b8c764a065d90c641001bfe074e41cf506ec81d3b075a818a056db194a81541ce80086520041c210b62108054852930b041b390e1cba9109043cbfb64c2410eda8680610aa46c1a84d93b040210c801628431a046be5d0c4241066528310a04006fc01d2b0739c1d2c06e901d2d074f0187206e6ed65ba84a057d4026108c106d1200bc074dc4959cc18780b50e61260a40e55ff0feb65804037248c11daac3fad4a014c01d948810c65208041bf3852910b041e8386d7b6128134006bc81d23074c9c6ed72a1281638c64d93b072a365ec10086420041c320b64328043b729a01a86c92b041b23b6ed84a04032994c13bb0ba65080610b646c1865910b042cc0073d01ae5986521904ed802a19141a86d92b06a1b64ec10086422040218c801528631a041cf116e9763109042842d508201842910b050a0c42810a7a83d91b0400739c02d50901b5c642a041e81ce9001c7f073940321d801c76d93b041e4032194c1fed763904e8c03b69d415b51002a1d1416a05a9842931b042d01e589c0071dc1cbd1989bfb650e41077fed9639071db652c1a8d964a041a32071001c72072dc1cb806cc01cb9073a01c3407c0ad761c94ed3b071dbb4ec100eca75043b2a160162a1b252c107906ff41a2cdc76439040071ac1cb006a841cb1072c81ce1067b00190c88106ece618c8241007643505521d8e810ba8638041a230b5432805fc81a2506ed41d0032a58c106da8307d06d0a10ecb858040072a01ca9072e01c240a35f1fed921906e1f64ac167fb724241fedc91907fb729e41632c90b0590b246c10dca85806a1b246c138371d8e01158fc1b32a8c964a058fd4b8dc64a07b73e5ac1001c3457563a008421304b32c761c90b06a0b246c1edaf97b053e4ca1842810eda82806a3718e810f3015efb73e5ec1a8c764a07e5d08641630539001c28071b41c6e071bd8fc1aad71d9281b5c964a040371d8c1f9642190419a1642931b0403e5d941ed7f96b041afafed931907aebe5ec1fed9109071d364ec1539c76d91b058894a1d86816225e406bd418988dd0b646c1b8ed74a040070f41c3f00d9765053d9632090765908641525b8c964a057ed7f212a58e81001c3806ac01c68fedc96904037258c162760597ea85a041b2b0d6e0224a2d96be681a79356380070d01c643d5f504524c1ae3515001c3306aac3115f11001aaa116d765d48641752961b05aace001c2e06a9c1c3f27fb65da41975d64b065d74cac1d974219072ebb66c139accf069b83fb1d6012b1d3b4ec1001c27070df2eb65ec16a10edcb580403b65941fed961907b58c824106ac71d358ec1b5c742a04006ffcc9f1d7592c16a7fd6421905aafb27f5ac1bafec7a04006ed01bf906ed41bfa069c81bfb070a81bfc065dc197806b840325d4c100c97550419780659c19bd0876518041967068c419680b8765804193f00c875004032dd5c1276135062d11c019e1062acab818ac06b8c192007722406bf81a7d7715eb73b 0x107ca01af2074fc1e3b06c983d01e30079e81df6079f01b656ae76db93a04007ac01eb107bd81d6e07c981ef83c3725d20106bb81aef065dc1e3806c8cb074d5d258ca8184a632a041afa075801b402e98d41076b01e3b06dbb2e8c8241073f61528cac106bd57a80194844106eb419be06eb00214c901754932b041e6f077ac1b3a85db93a0400758c1efb06bcc1d3a2b3060b41bb46bf06fdae9718ec100da963041c750658c007ba01d6007be0acc0372594122d2e5420074ec19a50768ae9f18ec1001ee407a801ee5074f41ef50748c02a151410638819eb0638c2ea102010e406af5bac1eed0085402041ba038192b22300eda9507fb69da41edafe9b04ecc9a81eff1d886412772b932c0bb066b45d852a8062bc1fc2840371d4c1fed753907b5fd96c1074d81a7f001eba07ba81e360790dca848041cbfb729a4122407907b0a2c7e965a07fa588641001e6f07ad01e7007ad41d2d07b941e31da8621906a35d96810087626041ba806ea402a5c9810a92108041f5ba4d073c02a07c02ab2ebb5ec10e27f8062809cced97631907f65d8e41066f4d546310a0419bd140325958106a0641f713b1f60631ad3254a81952d31b0400b4fec963907fb4c42417a5cb4c6c154007a8c1ea4073f01eb47c2dc9edfb418750ecb8480499c0365d541267d965219055165d758ec1fd63209040358c8c12a30649ca916064b01840078dc1e7d073d41ead077e41cf8073ac1a617a0d9532090771d84241550dcbecd00ca7570474f2a3596c1a8c953a043b729201c9ed65a069325ca81106004932bb596812ffb584241b4c972a065cb586c1012a8c753a0461c3f8007394792d3258e812ee325968185a963a043fb2d2010eca84805fcc3e01a2cd97f65b040078841e66072f81e760778bfb65d6411bf26013e0600658c1923148bc78c7ac0372a081f96521906a3259681001e61060c83b72d201b4c973a06d31d4a81188a48f08ec1cb223db4c732a071d758ec1072dc1a20532961b05e971f654e810003258d81b4c962a06d324ca813b20619418a2c75d93b044072c00077bc1e34072b0b1ddf46baa1764ac1064883ac8908847bc1ca3061fc18347bd965320904f654910b05ef07ac7bae3b5d681752d91b040078b41e2e072987fa5d758ac11818fcfed6219049eae9fb5ac1001e29078a81ca2078e8025d8cc1068c037721f9d9762190418f7276001de20789c6845b44801873654c92b059524cac1f965429041922060cc6a8589fd40076f41ce706fcc1dbe0788c1c7b078901e33065a402a1d541063f41d2f6f36f47b87f67b763f736009854504036e9cc1067ebfb6ea641078a5bc9bcd8f5b8eebf25e81859210a05ec01aa96bc16d070f61658ca811c6074981bfdd975429061524cac1548632a07e5d50a414ba7611a30609dbb44a00072ec1c6f064f5a945065001df6071b878725bb4ec113bfed321905cf47a40076b41dae077cc1df40788c1d6fedcba7907fb724e4116d16efedc949045bbfb721e4100edc950428c1bf406eb81db316f133076d0ba84c93b05ebc512a00c763306197252c12634ad17013916b074d41b64764c93b0400768c1de8076901dea17a09af85d01cb2141b38074cd2ac4dc0077a431785f929d0f246c14a90ab0a6076e80076801de5076841de7072bfe5d90e4106cd01d2f4a70a8001de3075fc1de57a50ba6ae16c842c91b050a1cc6810edb658045cc1c7916bb6dc84a04192e17016b16d0e42019e106fe6a371da81072b41de20a52c1d7486dc74a05cc7242c100ed864059371ce810ed6428040075cc3d9d8f246c100c8645050a18c6810ba864806a1b24ec1001d6d075b81db37a47003195141143c371d9524106384031d91c106bff1b6a16814774710f30f1770679001dad075a41dae076bc1dbe00c765205971d9281581c75071e81daf1a76f5622) (cond (Nat.blt j 12) 0x10a0e01fa40a0a818bd061853b83b1d4a01062f83b1d0a012003729d41ebfdc7a04384da8c432a072dd50e41b75dc4b0418b707be819ba07a8372590e41001fff0a080282f0a0871d7712c1dc75439041ef607aecdb01837066d9af7f50c4241062c82dd0ca01b75c43b07adff52c10eb752804007ec41ff607ec81ff7079bc1ff80a09c036a5c010f00e62a000d9753045d018fe06c941dba3ff075941e2f00da757041cb46ae447b01bfbdc76319065db50ec152c078fc19a1076bc3c1bf41eeb07ac01e7136100c9645041f252f5dc9421904407feb25bb52c11fafed43190418270669c0079941fee07ff419270eba8280772e9924100ba647043b018a207cfc1ab90668cee8187f0628418a0dc9310906e310ca81ba9c43b060aa4c6810b8210804007df81fe3076d01fe4078f01fe507fd01fe60788d4a01e24dc96309041cfe33406a8619258ec1764963b04021d9181074eadd318ec1281f6506aa04075f019720bd3b33b507ae0f8dbdc1e7deb7fd6b0402e9d8c1001f77078d01fecda5421904015084c17e3191a4eab2eb596c157b0bb0eb842804a44eb886f013a07f9b27f59681001f7107ed81e2e07edc1fe00c1e7407abc2d01d73063f1eff6550864116f10007ed01e2c07ed41fe4dcba769046a42d5f8431341419ad065d4007ec41fb307f881cba079981974265d358ec1a8c974a06e325d281bac974a041ac1f28065d48f81e3eca4d63b043b290a0142a961a040fed6319044ac4d0ebae325528107c88007d841fa607d881fa7077fc1fa807edc19680779439019a50669819671a806e841ea0008542204025d84c1077e12079cd5cc1dee064d32ea5864118dbf7258c641dc9610904e804e41df0063ad0a14c681068bb65d4c641001f7e07dfc1faf07bec4f839c032a10812fc0edc84804637b067a72365968106794c9fe5d8c641f976109041924077a03214ca01001f7707de01fa836f063843db65d842410ea12d07794192106488007cc01f75075981f3107dd81f7707e981ef207a801a62077fc1af3065b41abd0065425041e62075d81a6306bcce8c01950d41074e4df81cbd636070d18b9f00c9761040329d8c1bac765a06a31d968106dc4031d950107384a00a854704196c065b42d849c2e9502012eb070ac3364062d83accc459b65950a4110480490cc47f01dac0e0001f6a07dac1de307dec49cd98372e120112b22d31d8a81b4c753a041f2025ab8c8cbcc18f3a85d93b0419b0001f6507c841f66076f81f7606cc018c1dfa0788048819713610743403b72d010edca88044941981b72b8c765a043070841c200b85408041d81e2106cf8007d801f6107be7e5d886412fb2ebba7d93b0729b64ec1079dc1df9b4ca62a05cca442c1a62d91b04be0007ce81f6a07adbfb71ce412e900ca73307e5cc8241077c8007bc01f3507bc41f36076b81f6607ac81f3800ca767041cb5071064bc1aff4f767b84a532a054451dc3b65960100d976104806cb003725c8106cfc03b65d01065cf6fb65e81074ec2075bc1b36641de9078b41b3406306fb41bec001f2e076981f3e07cc01b3006cd81d7d46b076b9d76d8e81b75c63b05bb81cb8001f2b0768c1f3b065101874091901d7a067a4186d0623ba001ee5076881f3a464075dc1db0060ef72588641741be706f98007b881ee307ca01da007ce003725c011765cc824106f8c1de106f9018771d886410678c1dbf075941b2c001f2307afc1f24075f01f34077901db8076f8192f48d1370f65d50e410fc06f801be1001f2207cc8bf4186b107001f2007c841d7907cc42f4bf0c077841db5076ec192c00c763504e2470edcb88044063c08f71db4cac100ed9350419a6001de007adc1d7407cb01a62060d819e5078d0182d1230f80eb8548042c4007be81f2a12a27607a95ccb242c1076d0007acc1ef8 (cond (Nat.blt j 13) 0x10a2cc1c320bd001fa400975330430029290a4e93f44d148400a4a4292a0a4e54908ac03b72c81101fbc06ba85e82069c41b2a13d0a2b81c2d0b800c52500dc953042fc5fc00a2fc292507df4293507de09981f7a1a4753961b042f460ed9748045d6a365d281202e10820100b8424052b4313c412001fae07aa9094c4281084cc28a406f9c1c230ae0028fd2f306bb81a66064affb654e41fed9609053eea36552812ae31d0a814a61352c00a2c828f707ba028f807dc028f90a4a01ff0396f81eb506e555d85c82a5d0a010a9732804907cd41f36134078c519c1bb407dc84d44d81f65dc64209048c04d81fee07fbc1e6f07ecc1f7406d16323607de85c81a3c1f7743960b042c0ba82f828a80a2a7fb590e4100b852405cc6582c1a85d64b044b11f60a9cc6810028ed0a3b828fe2e642e12c434260064f81b310f8073f01a37063d448c28740ba06fcc00a3b428fd0a3bd2dc1b6f067d87e41ce70dc75280428a9073e81f2a4f9100150848107aa01cf5069a036e94a017800a3a028a40a3a428ea0a3e428eb070c05d41fb6076b9521d4a81175068a41da8079881cfd6aa0cb809881d6407bd01cf2dd8c241069d8193707dc000a28028e762a07c98707dbc207d841ae007cfc1f72001f3d060ac8005321207b6fe5ec1f632109065d7d8ec100287b0689bb6fd96c1201f730c1f3a081d3b07dbc50781000a2f828ee0a38191b11b30a1881e6a1400a2f428ed0a2fc907caca141d81e41f6c0dc9548041e41878ec9f65b04283f074dc03f2594107ad81a290fc007201d260788000a1c828b80a3a03f01f2b00da76307fb6dda4107cad1201f31cb5320905d36d4e81141f63fc96109072e584241073fe9f6e5a810028b00a38028b207ab0186c0f20c1e3c0028af0a2fc28b11a21a4ed7fc6b041e3a0028670a2b028ad07c9428ae0a2f41fa500a5420041e690054202041f260a3801cb500cba45041cbf101eea077941cb20a2b41e2c07be41fa307e901f68ba5c64b047a819a6064a0186ba5db64a0400a29828620a29c28a80a2dc28a927f072b97848841ff00748c36dd4a010a5b75c94b042b01f7e07c907fc9654907f2590e41fc963190403f251410a96528041a39064dc1865002823073b03b5d4a011400a0dc28380a1f428ad0798802a1d4410076543041ca50028340a0d4287a0a1ec28aa0a1f0192f078dc1ef5072901e4285d76e4e8186a752a041f71064e41f760ed8628041f35073881f79101f61cb76319072dd90e41077941a2e064b0183a060e4183c060ec00a1cc1ea00db762805d9650ec107ff800a0ac1e610a0b0287107ba428720a2842873071a84b45cf7259524143b1aa071f8025d9441061d81e34076fc1ea9074bdb07ab96cc1eaf0ad076a8f801b2d07bac2b819a60b0ba7c64b041de80b05c1f6717407af6e1718ec1069dc1e2a066c419b3398bc2dae1318ec1b8c754a041c3c183383a81a01eb940f06be019b9cb75319040542961b041ef70e17a0dc9f65b041900101ee107ad0395d0e586c107bd0210c42017ddf11913c031000a18c28730a1944e0b22806c066c7f58c42414ee00fd9650400a1801eb80a1c02862431cb7521907f72586410bd07bb83add520107aac018c40c100ec97405806ba019a90ec75480771d4c64100286807adee17192c10b40eb8528041ee507eb000a0d01ff00a0d41ead0a0d8286522d070f001d94d81fec7639055b7f7258e410b0c96d43b041e7e067801dee2818a2063c0307ac12061062dc943190418ee067a41aff001fea07a9c2830008654104021509010854208041f7606becd752931b05d6590a81062426310a0400a0a02829 0x429e80a69028610a7e41d2f077881fe317a5b432317b2b807eb81f390a08c1f3a5f407aa429a807ed8906f9c2ea106011c507e3250097523040215048100985270435aa441bf10028a80a0f01d2a06de99e81ab8067082831401af53400a5f429e20a0eceedbf01bec0750029e37f23e007d23c00297b0a78029e10a0e429e20a7c477f13bf07c0b80775bc27d2e30ba077bcf8819e8181efc060077a41c7fdc964290429e306bdc184bec1f3707ce8206dcc282f0638028b90c00a0dc29ef06fa41f7c06c8c2c56c0286523c0028360a7b8283d1a80a18c1c4287a0b852080429670029760a0d01ffc6f5207c429621a80738400a5d4287f0a6e829760a6ec28330a6f029eb074841841f72641ffb3b3077893edbd46a82828c96dc3b047e0cb01aeb068a81a6d068ac1a793d9fc40643218041be5859321a046e41be266e0a0dcbb028390029b70a0bc29e70a6e41a29b75c32b04206a9c293c1428372ea17a0c00a6d429bf3e0001cb90a7886c468b25bf4ec117a1418bb00296c0a6c429b20a78829b40a1c02831764932b04785bc32534cac1065941c39fd3210906ddb0cac14f8c94fd3b05ac029b70a6ec29330029660a6b029bc0a6b90858c2c10a964280725b712c11b91aa067f37250c241067fc193d722b76c42b0725b50ac16a9434fd42109046df25bf52c10a6b829b20a4a800a4f428670a688293e0a68c1ffb0a69029b3073a53d01bae0063203041daa07181921d8e8106eab725882413403190d412ba1e00be06c0a49c2fcc801db552a57a2a11019e907cf01fee0a1e05a43069c01b35069d01ae80098525042913482860735676001ff54c29271c801980300297c07fd81b7507fd0282700297a07fc829aa0a5f01f3126f1c2e419c29220ba2fb0a0d41db05255750084212049edcc050075427041ffa9752109041ff81610b852180429200699c1a6b06afc1f0b0a0e19b801391000a5d429a40a0801ff853c0a0c01ff9002974074fc1b6d73407ffc00a5c82c5f0a3e8282d744a0cdc19fd06d8c28f816f063dc9f63b04283374c932a0400a5bc1fe707eb41b6d3700a5e5306ae01d5d4a582c1821960b05a91c901bfd07c90282907fc42b0282fed9f63b042b19913dc1bb50029250a5a829260a5ac1fe30a5b0297b077a41a3f0688019a407f075901f650fc5362a50fd23a07aec1fa55b0078aeea7196c106b9c1d7f0730a30075425041aaa07b8d306d9d6d478c297306ce82e9086010c19b8dc76309041b7007e9c30029677761f10028ff0a590296507ef5efc906ab81ac1aaf00976030547dbe693254a816fa2eda8d952a041bab4a32a34ed2a832a760a0420629c2841f8280007eef2b5d4e8107ee0328c860100293c07ed4296d53053408a07ed8af81fb800293d0a5b01c3507f808dcbfaeb25ce812fc2f30ba32180772ea5a4107fe8caa582810028f10a4d8293707ebc29380a59dbe4907f817ec2e108601073f019a617432e67a07dd97dc22381a453107fa81fe20c1faf2b707ec400a4d429360a59429370eb0ea07f8758c8424107eb41faf5732292f9c95d63b044f019be06c91d3254a810a2e1486582c112efdc96090400a3a428ea0a4bc29300a4fc1e20062065e41a7507dbc1bed26a194a88c480c1af106ca612a54e81073e0600292d17f060b4207ea01f7b1ac0e61a6201a77069d81b2f162))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x4025d88c10a0a8018c80012e80a3e41cb406fb99ed9e0c9c1ca867200296d0aaa42921077bc29b606de81da407a8e15258ec10f4002a610a5ac2aa60a9882aa70a3fc2aa80aadc2fd9c41d293b307a843725c2016029b30a6d02a650a7883aa1da0107cbc2c82a42d028bb07fd82d42b02b51f41fba2370a5b829720a5cc031d95410a5941b6306d9428f107ab888403e61d410a6b4297d602a270a9f81ee00aa9990aa813a81eae0a9990067849edbf98b041eef0a28050ed6528042a7465db84a041fe5276cb843190429a40a8d02a36002a7d0a8e42a7f0a8b02a650a5f21d2e4ec15029280a8fc29b107afa9bb61281002a7a0a8d82aab065e81eea0a6c850a9b9d9650ac10a8a1d970cac107ef24cb042c1079b800a9da5d948641101efb147b94dc3b041eae002a2f0a9d02a750aa901e429e70a8ec2a67752c31b042a65fedc319042a63a8db94a041e7d07af9d4b042c107afc1ef50a69c00a8a42a6e0a8a82a6f0a39c2a700a9fc2a711f300a87540402ea1c410a8b02a2a079ecbe048d8060e01abe3c1b2c0a2b5e982870079d028ba3e7064c81ee906cb851ff0a4dc29380a4e8293b765dc4b047a42a6f0a59029650a7c02a6707ae4296e00ed764041eab1f84b206cdc296907eb9936e4e810a6c829b4002a230a8902a690a9a82a790a9ac1fb907ec828750a6c87d01ea906fe02074e08f41b270a49c1fac1f57829b30a9d829b107ad800a9a028e00a9a42a780a9a88f8019484c107eeb2ea4c641079adad0606bf43a1482011029230a49217b252811f00a7e7f250c6410a6b42a3407ac029ab0029fc0a7f42a620a98c2a720a9908d48dc29ac23a1ee07eec00a7e3f24c424107e901ead07e9c00a7e42a3e0a0bc29fa0a8fc28b70a9802a6f0a9841f7a5b0071a81e670063215041fbf98642190401950dc1007653505da09f01fb50a6b832b80a3ac68cfc828ba07adc28b00a2a488029340a19ffadd86410739c1ba80a2a47c47f800a2c58a828e8074a029af0029f20a8dc29f30a8e028b00a8e42a68077f8185a00ba8760429f407994296400fedb5046e83b0182106a9c3801af50e40a0e4197c0a4e029e71c29310a4901f7f081c61078f81c3f0e30029ef0a7c02a350a2b42a650a8dc287576e0718428a23af070fc1eb12340a18436dd460100b763505d64c8681cb7320904292f0a6cc28b507bd41e7e0029ea0a8bc2a300a2a02a310a98029ac0a8c829b86a100ca73704032dcdc1ca32109042a2218286d766078d0287a3a70a6d81ea90a6ec28393859c19e267b0a4e050a307e986e6ddb252c10065431041aa20a493f250c2410a7e829bd079dc06ee1000a7882a280a2802a290a8e02a2a07d8c1e30069d059e1928cac13622fc1672680a6c45941fa10a4c828a72690a1d81e380a48000a7802a250a898287e0a8d82a280a199cfdd8028733a00a6bc1ea20a6d036dcca010a0c402dd8c41feb763907fb6d8e410c19b7061b9da9be1d76d8a810a28028a23351e573e06c061ac19bc0a7e5cf000a8802a300a8881cc29f80a7e429fa0a691cf819b60029b90a7f829ba0a7fc28770a8802a2f0a6f9f92ea32d2c10a4e8a07aa02a1d8a010a0cc1f6e00a87460428a8feda84905da50ca8176c432a041f2e1ab0a5b1da81aba1760a78029f40a7d81e240a6f028cc0a4c0d381e683c1e664029b20029b20a7dc29b30a7e028700a7e42a28064d82836009843106610c42410a6d402a1d881079fc2a1d82010a87618042a1d8e010a0a01f63009760105db10c6813e807c9468828be765cb4b0428b006ac0283c16c0a3a829f90a5e029ea0a5f429ec077e829b20790a65218042925a65dc4b043fae9a01078efaff26281078e03ae1da010a68c00a68c28ad 0x43a5dec1eee72b2830a8841a7a4a94b41c1cb14a20acadcc1bf01db085dc73a0529c00adf429f60aeb82a3d0a8f32ea4c2410a9e5d0a4c2c116b1ec070e1459082810029f20a7ec2e1506014adb85c93b041ca9002a3b0addc29ef07af41c68060b41c6c0738078199c1d800acc02a3a0add42b760a7b81ebc075d06bc3079c4182c072a9ba86fd1d02fc1da1072fdc84218c8601074076f9a9400adcc2b2f4b11af076802a26739075fdcb41cfe6ff061f41dbd5630778000a8dc2b730a7ac2ba30abbc1eb9062803b1ceeeb258e81527079b48e54c4ca9d42814b952a6ef5320b076c621fd975090400aca42b6f0adfc0325d98100ca96704032e59c100c87620429051a357a735077b41c740dc9738041f640e50dc98380437261201131002b210ad982b220ad9c29bf0ada02b77067ac28419ec067b419ef003210504fcc2a34062a42ab90a4addc028b60a2dc19300ac94293306e060c5407580b53e0aa0a6d5cb829fa075c01ca80a0bc1da4cba9629048b429ea064b92981ca806a721960b041af90669d054c8281062ac18ad7ad09cb41f3d07dc41ab906c951e818ba1400ad882b72a7edc6a0518c18f0ba7c62b040318c94184a721a04bcc2e104201002b3c0a6d02b6c061d820a9a41c2d078dc1f36071c1c9d0e9a881ca5002af50acec2b6b0acf4407cd01f35076f41f694b507edc29672e70a2cc32b2e58ca4107e9c28a1002af30abd02b390ada42979141d6507d8060a7dc00abccce77258ca410a964180429b5416320a041d6108541080400abb82b330a6ac2971074c41e3a07cb41b3b0acf54d9bf9bf41d240ff258ca41678066ec1c7b07fbd0c000abac29f50acc02b310a6a42b61079dd4a41d42a81d3a078b019bc061d8025cc84145cd81bd3c8a07bf0fa54c75ed2b0418b7653d21b071db486c100d62130418429a106b87fb5882414ba00976210419240629829cc4201071ca5cf586c1002b270a5fc5071c12a365d4ca41fed6329041929ba9ed6b052ec00a5effb64ca41061f87064992e4ef3fb6a5a41075a800aae82aff0ac8029780acc3fb258a417240aa881d41ab4fd62109053cb1d758ac16f84be3b6753962b0419204b3a85c93b07fb2a5a414b3002ab30abe02af90a5c42b2906eb81b32071d819a542b065cc18ec00a53250401d4c94100a75360402a54d81073bc29cc8201064882932073c81dfb07bb82afe6bf6be108e829b51b11e4062a41934062aed3254e81a8c952a052cd2adbb56892b000abc5bdd04b3b4c983a04ea6d3294e810098327071fb71681c7ed65a04037294414e0edaf65b065cf58ac1074c81c321ef070cc5f46e418a01a8002aa20ab9c28b80aa8c2ae80aba42af8063e0188196b065b0190c8201065b0196d065bc010840010a6d028e8ca65439042a380a2a828360a0b81bae0aa90806ee41b7a7ab065c4c065d0b0087536042922073881ce3065bc1ebe0abb9abdab840d2982938d97321905b841c2c002ae10ab882af24a347a6bd6b96b5002a7b0ab802ae10abc41ff00a5c50fccf42935061f6e325ce810b832080400a9e02abd0aaf82aee58d0a7a054b60963208041ce600632130419670828fa072e81eb64af07095a9da99addae91f4293047e001ea52400a9d42aba0a4c8292730218c8201065881f76f97543904fb01e26cb9321907f24c8641dc93219041ef586db93a041eae07c841ee2002a6d0aac82ae34ab67b072f0cc0193e0a49c00a9b02ab20ab882ab418ef81eac0a58599029f507b8028f032fcba6439047bd9e4299042010a2f3258c86410a0a81eb4006320204282d002a670aab029250aaf59e0ab8a90019084c13a4) (cond (Nat.blt j 17) 0x129b981cb82c35240a60632bf6bd7ab076bc2bec081bfb072f4fc9ed41969463002c650b1d42c672b8065a018f14626d5a0adc00b1d0bbc1d370748a16a4ca810e73c186169c86810eb8518042e14420107988399e94395ae01924002c3e0afe82c3f0aadc2c600b1bc2bbb432076802b380aea429b90657c2bb200c97360403724d416bd581caf0aaf81938ba7c32b058e15c019662ac0b30ec9658057e81e65075f41ce4068ed3e018ea437353b5ba05078e83060b81830060c81ee45b9ba7ed3b053e02be42e5002c390b1a41834076894eddfd3dc1ea52e407a882be3feda7390400afc82c370b19c4060c81da05397246fc009630305c864c2c1143e03e400b0cc2bef0aab02c640609f65d8c241060a365c84241060a55058c2c12a30f4ec7fd3b043d02baa3e6002c2f0aa9c0371d84176e065ac30608c1eb72a0779ec9fd3b041833002be60b0b01ca2075d403f64d417716f827d75d962a058864c2c152c06ef800af882be30b0a02aa00b0e02c2a46f0a7942e150a01525060894a53956f40259514144297f3b2775064a48077dc2bac423fdc930907f7250e41421930b05d7250a81002bbb0b0842a790b0c42bac75c932a042baa0edc75804aa820a6f02aa04fd7fa5214bd76e2b90a5e09d400aff42bb90aff82a760b0b97e81c41d56d01ed4801d1fe43b2952017f0fd9752905fcdab02b76002bb60afec2c2b0aff42ba407acc1c02ba20a8e01a81eb12a6063f81ca47f64fd4b9739630077b371be4ec10ae80fdc00aecc2bf80aed02bf90a9c42bfa0b0a42b750afed8a01e7b7770a4a0f07fcc1ff40a980372592010aed42826061a47ac2bed241c692a2072dc29fb0aea443eb0abc42b620ab9be5950e4115ec029703359642109042a220a9dc2a335f20adfc00aebc2bf40afd82c250aacc50dc9328042ba22640a4f428fd0acdc20aca030a7f019330aef01ba90a1c07d42a20002bf20afcc2c230afd58bcdfccc429ff002bac0afcc2c220ac9829fa0aee81c600acec286e072c02ba40a7f87cc1ba7071a42be21e90ae94283f002b7a0ade02bbb0abf02823002baa0afbc2bab0afc02bf10b0802bf20a1b81ce4070a4c96594842417fc47b0a4ff2d4842410ab9802d508010aad82ab70aaec3b2d0a0107ce8ca82ae50ae802b7e37a36736e07ff87cc78c00ae942bea0ae982beb0a98c2bec0afec2bed5fb7675fc0add82a28321c90b0429aa0c9432804032e50c107ff82b720aeb829a91c9c837780aac7e5d8c2410a4dc1c37002ba00af942ba12fb082ab40a4d81fe7070d97002be60754328042b7800c754504f002b7d0a8e82be326d0abb4f075a02abb075a6e17252c10a9fc1ff20adfc29e50adc829f40a1c0759b71db1dc4bfc2afa85dc74a041feea6dc32a04b117d9986eb71da8185ba64a0400aef42bec0abc01c330a7901c35002bba0aef02beb0ada69b24ca810c1fbb76a5f6f974309042aed070c029e1070c800adc97bc031d914176c932a05d0f242c106da81c2c002b6e0aecc2b6f0a8b001950cc10aa8595324ec1854a73b0429bd0c296e0a8c83e9d841fb2763c90b0579c8982929002b6a0aefd529cca810dca548045f932109056a29724ca81bac965a0470003e58d4100f973507b73e4ec172c7312e4073a41fb4a5dc32a041d6e0ba52180400acf42ba20a5cc2b3e0ae8c29fb0ae902bb30a1d02a7e0743218042a2e079ed0bc2a700a6902af50a59deb028f30a3ac28ab065c428f40a74218042b600698cf301d7b0a8d41ae7076b018aa076b4298c8601076a81d3347e (cond (Nat.blt j 18) 0x10b4d02d350b5901fec1a90af07fa803658d41b87d93b0418701ac064b429ed062f418ee064b81e27078a018627f50b86328042c7b1418a70b542180402150cc1984210905ff81eef002d2c06384299d9364ec1b8ed76a07b5fe4ec100dc73306a35cca81a5c732a041abe0edca58041972a365ac17f50609400b2f82be80b4902b7c0b4d02ca00a1a9ccc1fa60628818a500cba870470a9c82b3d0a9d01af20a9d42b7c0b3881fb0065882c3006f942aba00985370428fc983210905cc4187d06685db84e2a3258e810aeb42b600c8618c28106ad9f17417917a062a81801df4002cfd16f1380a3fc18ae002cb70af842cfc0b2e02cfd0add42cfe0b4b42be64a30730afac9ec18ad0a49c1d42bf7edcf98b041fa90dc8768042ab207b0b28d2ba8c96b042cb90b0d8bf82b21edaf98b065d88424110e882cac0b2ee1d7252c1875c43b04bb41db70b3c429210b3cc00b2bc2cf40b2c02cf50b49470a3bc60b1f81bba0b28c1db648ca19772528165dcb4a042c2a0b2d4c9c29622720abc42cb70b2b3fb6e4e410a4fe1ee4ca812e80b39c2ce5002d200c2af60b2e840ac849bc2960002cee0b2a82cef0b3c02cff6ff061adc821d724ec10abd04942aae0abfc90db8758042cb326c874c93b04293c65b874a042cad12e0730b0901d640b1e44b458059800b2902bae0b2942cea0ad882ceb0b3e828300ba8768042bf6079fdba828e398521090418736f806191be41dbda87c93b043f82aa7765c94b05ca02cac06ea1961cca810d65218041b19771d2817b912f6f7218430a041a79a8c932a06a370ca8113513b002cbe0b1e82cbf0acdc2cef4632722730b1f8b191c51955765954b0428e85b2ea5524107da818fc0a9d001d94dc10096537042c630e3002c740acc82cbb0abd01aa90accc1f670a9c42c6214767175c963a04182a3f8079902b353f985b964a0418680aec4371d52010ac9800b1c02b630be0abd800b1c02cb50acb42cb60b39428ae102a58ca0166b0a7bc18253a10065427049e01a7d0acb019e007d801e3e634669062b96d400b1b02cb10b1b42cb20b2cc2ce20097637042b3e0b0e42af15c1cea182a2106a802a230e30748419e4078b84a01f001d8c14107e0ea077dc4d001d90041062a8183a077e32e9d02415b07f40b1d19901efa07bdc1a70082a01e71073e0de400b2b02b6b077882b6c7a00b1841e661800b2ac2c670b2b02cad0b2f1cd82b754320adde5d9502410ade401d948c10629428b4321540b042ba20ae8c2c3d5655ab6ff07cd81e260a2fa5d90c2410a2d818330afc8832131c8ae1b252c100d9435055a02d94ca010b8652806a17652c1865a73b05dc000b0ec2ca00abe42ca20b2c41cac2a8430cba9409041c35216530a05d4e502c1002c7d0b2b40250c0c12f57690aab41de50778c00b1e82c360b1ec2af30b1f02cab065981cec3250075326041d3915c902b68061d42b7357c6f0102c280b0ac2d9486010a9f1bcc3aea1a016ef07785ef400b0802bfe0b184c882dc00b0c02c760b29818a00a5fc29e8602b34076ac20affc1f2e0aff42c6007cb0c8418710b6578002c740b1d42aed0b1d82ca50afc4b94e061a1c9a5d750ec1061a41ee7061ac2ba807bf4b981ce600ed435065d7f4ec1215154fb29bb52c10ea17252c10a9e04076a81902c7a002c290b1bc2c7f0b1c4ba1ee4b8c1ce60b1e41c240afd4b882c7d065c800b1b82c7e0afa9bed3fd0d1f7b80afa03fb2a2010adca7ed3b04bdc2bf6002c6b0b1b02c7b0af9c2c350afd82a2b0afd42c312f6d974309042a82bc2be40b10af9c3b299601002c680b1e02be40618d4915a830b0ca9f24ca810a71000b0802c660b1d82c68 0x11698f64ac1ca6d92b06d3298e81002df90b6d4197406b763921b05cc6482c176d002db2cad965a0729764ac1654921b04196e002df30b88c2d6f5ef07f91ac01ff10b5e418275f0fdc93290400b7c42e210b5b4196f1000b6a82def0b6ac2df00b8802df20a7a82c370a7f82c2e1fa1fe0b29019a90ada14b8ae02bfccb763290400b6a02ded0b6a5ff8c23d1430a7bc197ef9763290418290ad94ad400b699d9324ac1282b632b3002de90b6942c7e0b0a1cc9ea47d019a3065c0197506dec007bf89b000b6882cac0b79c2de80b1802df80a4b82cf507ae428e307f07ae81f7d0789429e207bf1fa0d84193c859320a05b94cc02ce3067881f30078f419720668c2ded064b4b981ebc27107af418676a9063ddc950801ff732f008640204021904810076327043b44fedc929041973763c92b0429e302e3b71e817a1066f018fe0b094e26d32a0e81111418320a06106482c110e002c34548321a047a83d92b07f6484241002c300b40b3a5c764a042e95060125d52486c1062ef72484241002db2764920b065d904241fed9209042d504201062f952188681002d670b1c42dac0b5a02dad0b0942dae0b6f42daf0a3cc9a000c840c10ee06ed82a429a506253e060d82c750b1d94c84882c7a765984b0403661d410669429b41220a85408042ca3063fd99419a56ab7ff0a0d819e80edb768042b3f0ed1280a70ee00dba71042d2f07ec829c1932079f1b0b598eac2bae0b0342d350d0c42d3b0b5a9080021d51410ad9900b5b000b4fc2c690b5802db5078e04b4ee21d64cac1b6c875a05ff42cba0b594680ff1feb25370ec10639c1df4baed98a04ed850b5d42d770b5e0ee13ebfd98a0721f4cac1d94fd3b04fc000b4df721d0e410b580e3b3002d350b0fc2d360b5ec2d7c0b6ac2d240a0cc7c02d260b5942ba10acec2bac7f50b63b20b5843b71da0122d721d281bac876a0661d0c241874d93b041def0b4a82d730feed8f93b042ba8a6d832a042cad000321ccc1c87d93b0771fe4ec1ebfdc8a06ebb722810b5e800b0c42d6c0b4a02d6d0af9428b3337078f84078fc1f2300dba80041f3d07ad429418b11e97e37e60f40b3e82cf5642b72070b82a000b4942c2f0b5ac2be30b5b02d7b0b39c28b10aae82b300ae942abc065d81b3a0aaf42be40b4a81ff8066a82c78078f0286600ba854041e3c07c801eff070b02b2106976c0b5d01f3b079f9da81e3d078f8fb41da80a30b3c81a81efd068d479c19ea102dc1ac2aa12e3e632109052a018b6062fe5d798ec14a80b39418fd0b0f82bac002d210b0ac2d660b59c2bbf0b5a02d770b38c28ad0afd02ba751db84064e84d43d0193c13607ee8193e07fc0ee41db9062fc3d418b112e0f60b4f9fd8b068802d2d06bf83f837f8082ce413b062d029c00b598196c0aea818b11800b5982caf076f02fc1dac002d640b5942d74064fc1ead0658199818a9062a9fe1eef1d7652c10b4a4031d940115f88182f66612d76f1020c2cac201825181e3712b002cfb0aae818f53b74800b4fcec1df018eb078d41823241a3b002cf9061ec18a6662402ab8073d018f4069fc4dc00b3e02d3e0b4fc2d6e0b3a46d21a9cca816191c18b3063c8183d0c20aad818f1069f4187b1a8060a81cf2135002d3b3ac0c00b4f02ca50b57fe076881e30076c818e61a3002d39864a73b05dd42c81a34063901e2e081826068c4182906bc01e000c4d81aef1000aebca802b7c2418e2201e2c281ef80609c1824821930b044d01aeda8d942a040))))) (cond (Nat.blt j 29) (cond (Nat.blt j 24) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x419ed743910b041fb00679618ea46c1002ef60bc9c9e32ea506412dd8e506c106a881fac627731940b0400bbc82ef30b5ac2ef40bc8cadc1973067801aae7f70097313040258c4c131b9c1a41fa6b8c752a04293c07e9cc72c061acd00dc31304507ca428a827400c4313041ef9ba7c43b07fb6a52415fe069e400bba82eeb0bbec01d90c41064982e3d069d48069dc00bba02ee90bbe401d50c413380b69f6a150e410b8e8ac0dad2881a74764931b0470b8f14a97d549904281721741930b060a9d0681002ee10b2c82e7d0bb882d3a0bb8c2ef2075941d660759d0a81d6b0b3902e350086536042b7e07ea828747bf06af1f8c40b6802d7f47c0b6f5d0a4c6c153006421080400b4d9acddf5fc8d9d0a800b9dc2e780baf42d350baf82eed0b8e42cfd0760a19c2bf8068b802990d4122a4a1068bc0299514100a9646052802d7800a7656041ee40b6c9529d8e8106a2c1d3e075801cbc0b5b25d4c864138029d4c8132d061d402e94d01061b83f2a12010ba32080419ff00fca7504ca9d8681fec761904fbdda41865c7f965a050002e690bab82d260babc2ebe5694ed0b58828700084322042870008532604297b30186806a9c1aa87ae768061882aba654963b04ad6594c8641652931b065950c6410b3c41f280b48c1a636650b195c3f4754d93b065d4c42412aeb5d96810b88c2cea2a7068fca36ebb5d6816b90b8aa0a94c68139afcfb8c542a0400ba802e3c0ba842eb1069e0f07c87e58c8641d96321904fac1a63c7ed96a05db01a7907f9c2ce7069e82e240b0ec2ce3754c93b043ad50a0127e00ec75407aff1d681dc7f96b043b150a01c7fd96a07aff71681c54d93b07f64c8641002e720b8b82e730b3ac2e740ba8c1ba00aea82ce22ea060a6eb2592810b0bc1b210b7b0283907ee01fbba4c963a04182b064849d5b9a97258e810a0f01fbb6fa0b2f800b9b82e2a0b9bc2ce70b9c02e7f7207216ffbac764a042e950a010a0d2931d8e810d49d2ac2ba607ec82d200a0b9889db81a67068fc18260698c2de6063f09c1b86971d8e810a0dc1fb66f50b2e400b9a82ce20b9ac2e7a073c01cf2071b82cfe381ce90608c182b3a90699418fa0609000b88c2e680b0e42e240b9a42ce10b9a82e790b7942f42b3a0b5912c4ba02cf50a588b9dbd82d370b1ac2dbc0b0b81a730aee42bba069d02b72070e02bbb2e90b8a01d2b0a207a0a163c0b3a81b64079602ca806eb42ca900a7632041ff20b3f002a58d8106dc028650a1992802a4c86010a0dd2848068f41faf7e4068a9bec18257fc7ff066c8229ff818f6060809ac1ce0079fc00b2f437fa7fdfec76290418f406ac9ff93bc1cbe002dfd06eee58f486c1d962109041be9077db1dbb4ac1002df90b8f82dfa0b8fc2cb70b9bc03fb64c17fa33d068e418be7ff2ad7f3b4c763a0418c1ee6fd96309041bb4067c8037298411c2bba077c01aa9009620307e58842410aa067c819f3edaf96b0419f40a28428390a2909a81eeb4e3c75d92b0418286f0753d92b0400b7c31db64ac1fed76290419ad065d0180287c0a1fc00b8c42ded0b2a8182a0097635041a690dd8e4cac1764072e42aed002e2e0b7a82e2f0b29c2e3f0b8c460ad932dd90a41061a818bf0076427052d81b30066e01a281364b76c2d667ee72f065f1af9badba9bb0ad5ccc1ff04b8072d951cc8281754960b0470a0b41b705312ef20c0a1d000b7902e290b8a82ca20b8e82e2c0ae88bc801d8c8c17401d8c9416b65d8ca4106db01e3b066c84c01b2a068892c42d607e87295771d8ca416b76b66e4063adb8ca8db94ab9cb12c42828065b103380c286f1cbaa5d5042410c1f6707da000b6fc28707f244197e002e220b6f87ccb85d8e482c1a53d92b041c8084a731a0612988681 0x4407f98380282c432065e81ff40a4e018780a5d029227b7ba9ed4b071db50ec17ec002fe80a1dc4002fb70bee02fe70bccc2d773680bdf418747b3079ff71d0c6410bcb0296f0aa9407e67a60a1cc296e0aa9000bed02fe40bcc02fb6009643105cfc1b22072d9ebc29a4061c02f393647b03b0002fb10bdb42fb20becc2fe20bcb82fb4068f02e7c0b9f42e7f0ba80bb41a2206eb42fb50baa9f8deb829a31f3062d0287e061bccedf9c2f38065ca8654904bc4021949810bac82f6673f7a13ad0bd95eb5fa03add8a010bd9c00beb42f690beb82faf0bef82f2a0bec08d403729c410b6a01901a370b9d42e760b9e02e7a0b9ec1ba80ba8c1b386eb0bec02ea50ba981ba9062bc1a230aeec2e28685c003b7258144286b06bc41a2332a06898cf4fb01a7a06ce418690a1fc2dafdcaf97b04b069c42f6006afc900b6522042f3932700b852605dd1f96e3b69a810a80b0a82e994a0182a651a06e9b64ec1765931b041b3f002fa20becd4b82f310a4982e7f4ef068ac1abe0bea42eee06a901a2067aff71a81067f42878002fa00be882eeb06a942a150b8650804bf7ae3e5ec10bbbdd964c2c1529069d81b3b069ad8a42921b6eda4a05b0bbc9a6400bdec2d6c0bcdc2f7c0b7d02f7d0beb01fa73b45a329cacbf429c03b25141b8c762a0419f90b9f1d4e506c17b5da8654904194c420106c9029002a608816a8829431a042a41f60002f730b5902f2f0bdd02f750a2f429762fd0bbe82a791dcfced1e945869432a05c883ae18a010b9d32e195241002f6f0be80282f0bce9d842f3807ed42f257360bc99ea03b1d8a010bc9c00b8c82f6d0bca42de60bdbc2f7e0aad01fac0690a0b42d710a0b03ae196010bbf1df8b9c2efb0b5d42eb74b900eba64042eb70eb64280400bc902f690bda82de20bdac2f7a0b2e42cba0b1cc1d397377fb066f9ff019f7078d40194c841060981ff272f00dcba104196a4c28340a0d52d1de42ef30b4a02f2e081b634a6642ef20a3b82e610a8dc28ef0b899e067e42921002f660bda01b63061a418250a0e828f22c2e250a1f0edc2f6a711981aac0608490b9ec75f20a3a82ef10baf3e5cc8641060af29364ec106bc01b22b5ca42a042e7da42d91b0403699141002f710645a50bbae14aa46c1060941a2c002f3e0bdbc1a60065ec1a25b8c642a041ae90bbcdde82e7706bac1a727de066f02e76002f3c0bbe02f3d0bcf82e363370a48002150d810a3ac1a70198f02df77f7842a71b041a2a0608246d0828100ba7150402ea4441002f360bbc82f67158e861c1a23002f350bbc42f360bcdc2f6600973230470b8b8606cc018377f30a380cbc28f80a3901a690076313042b6b0b7bd8d15098c2c1636763910b0614ea46c1067f400bcbc2eeb0b6a018a3060b828bf0b3b400bcb82f2f0bcc02f3f0b7b428640bcc8b11fb41831dcba7390772e9d24106ca02eb70bbcc19be0a7f030a39800bcac2da40bcb45066f41b222b9101afc0a394282073fd97431905bdae1fb52c10b29000bca42da10bca82f3907ef16d01f7a06bf82e7f064d82ce9069cc00b7b02f280b6802f290bce02ea40a9b82871caed97a0429290a184aedbc81f6585a642a042eee0b4b800bc942d7d0bc982f35063841a6b06c8018277e307fe1d081fb85b007dd8b8c1a6a4e0066e41982e7b002f230bc902f34482eaf00ca93306e324ca810bab1cf959860699ca805064f819e806ab42eb70b8ec1aaf068d9cf60a98c68106af1f9299364ec10ca64280400bbfc2e6807ce028b71000bbf81f28659432a0460a5a000bbec2efc0bcac19afb86d94b042ee01ea) (cond (Nat.blt j 22) 0x1079e96f81eff0b2d83615020185dc93a057856fc2ce10038720e0b838730e1d038a30e1d42ebc0bdac2eee3c80bcf02f3d0bcf82f613ae7b10e1d82f6c060859e829320e0f4383b0b9d8406ce438280838215bd5be702ce006ae98a800e1c438210bf843822d8ec96a0438270e08c38290e0a18c82f760b2f8382400386f0e1c42fba102fbf0e08038260e0a0306431080438266300bdd02cbc0bedc00e0fd8b02fb60b2ec00e1b02ffb5f45b80b6c038680b2e82cad0bed400e098386c0e1b4387c0e1b82dbb0b6f02db50b5d42dbe1710bebc292b111e82fb60be816982e740e0d02c7f0bed42ce80be942cac86db74a04386f082a240ace829290bf842dae0e1e0383a0b1ac00e0ed8a02f7f0b1a800e08c38680e09038690e1a838790e1ac2de20bc9c1c20070842f62060f81c22965430904010c80010aed5e942e730ba91fcbfb24c641060f82ffd6270bfa82c6607ff01970002fff0e19038660e1d42ea50076530042d7f0096321047932d8c86410e197b6fe5ac100b6535042efe00db65204036d95010bcdc2ea91a754db63a0402e950810ed542804032e954100ed654042e7eedfc96a0568c00bfc42ff20e0dc38380e19c3839069a81a67edcfe9b041bb206ecffb725641069982fe000ca91306e9f256c10b7cd1ac032a50c10bfe01b770b7cd30b9c8369d8e0100764370401d90c01632c91b042ef90bbb17cc1d360bc9c9945dc2bac07ad12882eb700cba5706d5318ec12c2935102e754360b7a47802e770bb846c2eb71d681dbec75a042c3800382a0e0e528029f10a7c0706ed0296c186a81bafdaf965a0697718e81a4dc63a043f690a010a5c029f10b9cc1bae006d46d0296f102e720a7c01bad00382206ef06906d06cc296e0c2e710a7bc18aa0038210e08c38321b806e946d418b206ec829e90a5b46dc2e700dca4280418a80a7b400bffc2fbb0e08038210e0c038221f00bc8c2e3d5d30bba42eeb0bbb42eee0bbdc1bb00bca82ef907a90371d8a01061e41aee0e088ec0372a1a010b88437219601142f670bcc42e250d6a02aec0bdcc2eb5069802f6a0b0f42f7d0adac2f7c00db873042f20002fb60bda82fab07586da74a041a3d0bec02c7c06e946068d080bebc7068f800becc2ff8864c93b041abe0bff4021909810beb02f3e0beb42b650bebc1bb2fe931090450bea02c2a0b09d0dc1ba173400c7435042c23068e50e18a9cc681069c83b698a010f4002ff20ed0bdf2993a4ec1241a37068e3b7f2da8100eda66042f3a06de82f212690bbbc00bea02fed0bea42e660bff82d3e0afbc187e06df818b6061d02a431cc82010bdddaa02abc0a5f01aa50b6a8684296a0a68037294a01f974319048d429a40689c00be902fa50a3cc19ff063acc941a3307189ccb246c10b4e42d3b0b7d53d82f736a40aae02978652c91b042da5090c819ff0688829a1002fa10b8fc2fe80b5802ea50bb81ef05ad4c1efdbf01b72725068adef42bf552a731a041ba10a6bc286517aa54d93b0400bdf82fe30bdfc2fe40bf942ff40bf982bbd00dca910449c19bb1b30bb984899f988960b58d20b4cc1db225ed82ebc0bcb42d01bbe0639470b4f020b8b037b70aac800bdf42fe20bfc82f3e066841978061fcef1ef829717f0002f7c0bf842ff10bf8c2e2a1390b5f9ed8406df0292a0bd9c37ef7b97f9fd93109042dfd071b01ce3002fbf0bfbc2fe13e11637f711eddef1da81ce2001a3e06bf0588f8000bde02fbd0b8d42fed0befc2cf2067d1da41b2c0b3dc1ce00a6b8eddec42f63065cc2aac7ba135fdc93190400beec2e330bef02feb0bcdc2e79425205 (cond (Nat.blt j 23) 0x1082ec39260e3d818ec1600b20a9002d700e2982d710e3bc00e4ec393c0e5b0393e6e70e3a9b8c2c2b1838be6e50b7b82e7f00c94230438b10e2d02db70b4c4393f0b5b02e690b5a800e4e438f50e5a95cc2f6b965c94b041fc2d6b061c02d680aad840e39c024c80c1ec932190438b96e00b7a42de80b4b400beb839290e294192c0e60b30039340e3c039350beb4396560aedc930904a4e50bd946c49d438e213706bc540e1cc39270bcde1a9d0a810b58c192908651080438e8071cc2aaf751930b0438e9ed7654904186782a751a041c0196b0abcee35d8a8100392c0e3a0392d0be94392e0e4f438770e1841c310e4d01bccedc931907b724ca41dc9e43b040254c4c10e2dc38fc063fc2aa60c29e8312e82f3a0bcc44b018601a30bcb01aa997252c14a50abb0e0039260bbdc38e20e49c392853f1b5062d81d41ba60e0a46c41a05dc2aeb2c7db8654907727f92c11b000b862407f90c42411af064fc00e4842ef20e2f439220bde839230e4c838ad22010292d1b0062c429ef0704a322d06e8438240631aa1720ab986b0372a0a0100dcb82048b47fc1832064f000e2e838ff0bddc39200e4bc39210a6fbb7250e410baf92bc2f2f0bc9838e41210fdca88041aba0a9a02ebe0bc802d2d0bffcc0e1b038ad0b4d45dd1e838b3a65c93b06e3729a810dca628042abe6c1831582a77cba421904392d752910b040290c80162a431a0490dba328041be8ba3c91b054a8c42810038f10e3cc392267d0e2819e42a750af87b64c864100b53240438650688c38660e1e9d9764ec10e48c19b40e0bfb72442411260be98bdcfe97a07fa4c8641da4e93b0440a986d7729281b5da42a0438fc0038a30e3a08242fec65dba4a06176e928186dba4a050fc2cf40e0c8383f0e18000e39159ad771ce8165dc73a041b250b3c42a380e0bf6e3a5ec1dbae97b042fe40e0ec38380038be0e1e838bf0e38038ef0e3842cb90b2e82cec0b4c4387c0b0842cef34297e0bb882fe10bf8e5d94c241206f038a875dc93a053a997724e810b9f018437250a010b4ec2d694350fed7580438a00e09c2d260e0a038290da5308042eeb65a742a0438320b9e438280e0cc00e1c838b70e2e038e734fcbb1d952410c387d5038290e0b41bf700da7420400e29c60038b20e1b838b40e38dae8186200a7622042994ca010dba628042fe70038690e2b8386a0e2bc38bf0a5b82eb20bec4383e0bff8383f0b39c70bfd838650880b4dc2ce20bfe029fd0b39038610b4d890b39800e2b438630c2ce10e1d8bdbfec7a043865060ec00bc902ce10b2c818a21c00e2a838660e2ac38ac0e2ec193900dc762042b02fea6b10a5a42ead0beb25d94c6411c38380bfe038390b384e0e0fc386113b250c6410b4c02cbb6029f60b2f4383a0b4be1769ce810b2f800e29838b6627431a04383a0bfe3b24c42410ab0b2dc00e288383e0e28c38a40e2cc38a562e0e1a838310adc82ff60e2d42ff90bff02cb60e29d9769d2810e08c00bd9438a00e0f038a10e28838b10bff438a3072a02f760b9c82c780b9cc2e74a98c97b042e740e0fc2f6f53206fdc2f600bd0ac881bfe06ac81a82c7a0b1ec2ee70dc9628042f304a80b3c4383c0b2b42ebd28900cb763042eb70b1fc28038a10bd9c2f6c6a50bdd5ef02f7707c88293d0bdf82ea10bec02fa2102fe80838683c086dc94a04fd82cbc0bff000e1e81b610e0c030bf9993724e810ab06b8400e1e020e09c382920382f503831017882ffa0610b3941abf62f0038770e29c38790b7dc50038300e1d42e660e0c438777310be801efa5b007bf02f630b9dc1a72069cc19230bca82dbf4a45e0070bc7b42f790af902f34 0x418ee063bc2db80afa01a2a063ac1920063c418fe0039ec0e19439fd0bbd46066aae1324ec1070802db60af9838a0076d03c0cd838390ff71d8e4106aa42b765e5060bcad418eb072e81fad072dc3d000e6942deb2038330ade41ba0070cc2b750fd2b406abc18ea0e29400e68c39e80e6902baa06cc42ba9069901a650e0c8c06ea000e68839a30e7a560e09c382800631010480093215041d43e41d660c1b2e0ea30387a068882ba8063d41cab075ad00afb440a7dc382f0acb02a7206df019a00bdc41c01a3f542960b0400e5f839e30e5fc1a753820e0b41ba306e0c80a4902ba4002fa05bd3674800e5f4383a0e0bc50e0c610a586c10bdf82ba20a7ac197a0c600397a0e6fc397b0e0e0afc2a60067f01eed0e0bc2f7d0a7ab727996c1141b7e069edc961905d86582c1065d82b7da8c954a042b7d0039bc06c8c1b780bb0e1bc2deb82a761a042b7c073efb5d84241b8d764a0400e5c439720e0bc39b8edc76190771fa5ac10add7a58c86410add43823075f02f710add829be065a82cf00039b20e5b81ce70ad882f705ad337069c6e371d681edc76390400e6bc396b0e6c038280e7802ee50718418c1be70bba81dab0f15aa0add01a6e0b10039690e1cc39ae0e6bc38270e6c039bf0b3d42ae300985430402a150c10ab882a3b5fd0b6dd3c438a50748c28310a19c1dec0aab4c0e5dc03250dc100974310429b62b00a7f02a780bc954b0adaea7192c1dcba949042a3e0a7882b265b60bc8003190cc107ed42eba073e42b61edca94907b72592410bf997f41b652b20ac9018bd0a60a8f6ea7f52c1edba9490419a92b10ada2e350ca81062d419bf0039a20e68c39b20e3f82f625ba1715330becc39680c2d7ccadc97a042d7c0b6cc18b80b8bc2da20b6c02afe072941bb80e3a9da4383f0bfc400e5fc39a10e6c02f7a1c2be300edc91043238062d838e20b8b42afc0be9c38b70728dd9c2fef0e0f439a2170071949e839340b1b81cb352a631a0400e5f0397d0beedba769042fbfe9743190438390e3c4e0b1a82b3400397a0e6a838f60b6a02b3e0abc003fb6d010e3fc39a31038370679c38390bfa41fa607a0e0a01935edca76907b72582415b70e3b4392c0770629818a7066cc18a90039750e5d839770e69838f20e5e459c2eb1102af90b19438eb5c2a340e3b14d039200e2b81d6c0bee41a3b0a7a81d713eebfa5e8107e8bb65086410a93829d3c82ac39a70b6902b02a800e0dc39720bfac39a30b2e43070e450e4a01c352340093103041c3e0039710e6842b2a267075b0a072ed94319056c08c000e5b8396f0e5fc38eb070801c35e976439041ba5075a4392307dec1bc1ca2201a2c0b7f41b8187d06fc019aa06fb09b838a60039270e0c4396c0e4a0396d0bf94396e0e5f438e90e5bc18ff0e0c838330e0d01bf70e0d43836ba76549043836063c838370e0e4383a4af765974b0402a61d410e0e4032a5d010e0e83928075903fb65e010e0f8383f0b9c02d720e5ac38600e1843862072f81fec4ac07dd42ea30769c2fe3dcae97b042fa74b40a99db72c1b527e070b42a260e2e838fc071eca0e3c839314f80bde05a819d0bc396c06f9070b0d9bc820acac1a01b569c1b018761e10668c387f2670039660e5d838e20a60a70db852804187c5a552a431a04029948810e2f439770680e3801fb63b29a810b5c400e58439620e5c438b685a632a048ec39740e1e01be20660ac902841ec036e99010b5b838710bdb438aa0038f80e4f438f90e4f82823282d380b4e42d6b0b6e038fb0b2802d6e0bd8450c38ad0e3b438ee0e29438f4))) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x510bf90382e0bbbcb0e1e436150a0100954200657550a8143d0b70e506ae0392800dc9560439ae706069d4298c420184dc93a04396a0b3dfb1d8c641d8ec75a0406438f70e3e038fe4d45982be003a6d0e4a83ab30eb8838fb0bfb02c610afe02abc0e3e42bf45fc0e3fc2aa6079e83a300a4e04069dc3928069ac3961067dc80e2b819f8226dbfc97a049c9fe65a041d40069b0294c4201069a839240e4f838fa0e3f08883929ec753190400e9983a670eab039240eaf01af00bacc396c0e3b038f90e3ec38690bdd42bf20bafc38fc06994393b0e48019f10dc74280438a77b8067c47ff6dff9ac1c74e63b07f98c8241003aa60e9883aa70e3fc3aa80eadc3a2300edc930440a4a4292c0a4b81a7b0bf802bec0aac02f630a4bc39a908396612f0e3cc2f9fb000ea9438fd0ead43a210b0bc39390a2a42f4fbc4fc1b4fc01bdedc1c43f72d201003aa30e3ec3ab30ea941cc2c675380a7b02eb3543860069e01afe0b0d909c2842bc1aa20e3c82c640e5e479038f00b79439e60e58c03f72d010e6e8f2039fc0e3981b60070e038e73fa0718038ed42a00db754076ffb168100dc754076ffa5e810dc542804aa3153a4ec1003a7a0eaac2076bc40fe072c819b206cac00e8d03aaa07ef8f8fe58c424142d101b2914392e003a770eaa01dac42a631a043e83aac066b90a838a80699436950a01daec75a0400e9cc3aa40a43108041a300ea9c39270eaa039760a9b90a8c428100a632205d0a442c117c1a317d003a290e8a83a6f0e39c3a7f0e2e02fa90aff82bb50a9e42bb10b15829c80e388392f0e2fc3d038e406ea43e41a280a98c2c763039edba5c61b043aa30ade50a94c681751960b04196932a510a0438e6177532960b06eb254e81003a670e9a038e00e9a43a780bdc0e5665841a91c1d82c300afc838fc0b0bc3068942bb643a761a041b01dc38e20e2d40068ac4003a750a8e5af02a019fe06aeeeb2552810e9e400e9883a630e2ec3a641a4dbae65b0403a5d9412c1c42c29e9631090403fb25410b0ac2c265f323f3efca4e63b07727f9ac1fe631090400e8f01bf10e2a01f81e23067d02bfd06ad000e8e838b20e9a839b62f30f4dcae65b07a5d48641e97f65b042bb4dbafe9b0772bfa6c10fdb828043f72e201b8ca52a0400e7ac3a300e7b03a310e2a43a3200db87504036ea1014a90a00bea050b4bc036e11c116f0b30e391a0bfac2bbd0a8e1cdb8e65b042bb70e3842bb80afb8387b0afb5d002cfb069cc1a20003a2a0e79838a348283812c3818c80bd942a350adb41b59fc032a1441dc8e65b0430bcc486543109041d818438bc073b000e7843a270e8a03a370e1e838770b08c387c0af9c1de7067802c2e0dc8428057069fe10f186c10af9c00e1f02fe1067e25d50c6415000e6f4387a0e88c386b0bcf02a2c1020e2d82be4066fc2be5069d01bb8066f819400e8801bf93f10e490386e0065323041bb65c2be30038770e8803a2f0b4ec19b50af8438b30afe42de906f36906af42baa2e9063fc1cee0e2e81ceb06b9000e6e039fd0e7f838760e7fc3a2e0e5e819fa0b8180150c4c10a3e975319041a6e0e1dc2bbe0e1a90e1d86812c00e6d439fa0e1c83a2a077d41dea06be02b770bedc2a240a88c2cfd069882cfb0ade000e6cc39f80e6d039f90e1c439fa0e8a43975070a02cc28bb72a5a410f900dcb420403a5d541e975439042fb20ae9029ffe95421907a5d8c641541a6c0e0cc2bb57438a73b70aed02d0c42010aec819b7e9761090400e6a839ab0e7c038680e7c43a2000dcba5042bf30f01c02a610810838610e2b8383e0aeb8383b07834383d0f20ee0beac2b340669c19a80699c2bb0 0x1754930b05da4c765218540a042bba0678029210aff438e3a8c942a04283407499cd42f792c03b69dc13182a9b8d765a042d2b01fe01d766b5003b650e6f43b660edd5e883a3e0a7a42cf80bdbc29ff083a2565fdc00ebf83b630ed903b650edd0386c0e88839e30ed9c387f0e691ac4c5b90aed9ca4b0b08c27f6075d1acc00ed883b630ed903b730c297007cfbb65d9241077cc2e630e9d82bb606de000ed8439b90edc41d7022e26472c73fbac942a042bb00aff82bf3067ac282b7a072c12e26100a721207727f8ec10b48836e88601fe32109049f65d78cac1003b390e6c83b3b0eda82b650aeadaec2b73702baa003b390ece83b692b92c30ebb8222e0a5990b41f340ebfd0bc00e6c03b39468602bef0aea42bed003b360ecdc39af0ece03b6706dbd1e11c83078a970ebf50f02ba842b7ae0b2d029640b2d48bae9ff92c12340039ad0ed9460a58888824ad06cac37ac0b2c81a6c003b340e6b03b350ed902be70b88c2ba50eaa88dc38f4003b320eccc39ab0ed8c3aaf071952ac1b290b3b03aeb7aa073c82be80b2c001d90cc11e546e0b2c03aa52731ec46f0b4dc2cf6232470ed76439041b6d224003b2f0ecc03b6042307cac3aba077842dff0b3a400ecc03b3fedc9639041b2f06cf8293b3771a60ace400eb9c3b2d0ecf43aa90bcd0386106dec39ed0e5b438a60a4e81c67dc9e63b046d42c63fe6321906a17192c10ee22e003ae30eca43b2a0ece43aa5070d42f230bc902f360bdec39670dba828042e6a0bca42f3806fd107650e8843a220bcc829e20e9ac20e0f039e80e1fc38a10e28838a90e9ec39a706e9439b7063c03a670b2942fe7068fc2af906a8000eb843b260eca03b370e0bc38790e79439a60bce83b2a0e188396738a9060c396e659431a051f82be50b7d50842be40e4b84003b2606cd7b2590e41ec94219043a370b2f02bb50b7c82bbb0e9e000ec843b230ecc81de8077d40250c4c10e8d43ae70acb109bb2e992410aba9a8439670abadd8e502c1fec964906e9b10ec182a630a043a760db8208041b34003af90e5c83afb0eca83aaf077803a2e0e4889cc2b250adad0942baf4260aec400eacc3af80ead03af90e5c43afa0eca43afb767060d43a3c061a402a190c106ce438720e9acb0e58438320b29c2c3e0e2d82b220e4fc2c3a662cba63190438e10abac02a18cc10befc021d8d810bca06ffb258c64100ec96504efc1ceb0a5f839330bfdc1b35070a802a14cc11039a6089bcab41aaf0b1801aae0e5a039600e5b41be70660e5c89980432542931b0419838ec068d41801a36061264069068003aef06ccc393f06aa0397e068d019438eb068d419898c1a019c00eaa03aee0e5983afe0ebc038ab0ec06bb4393d082ef50e6b8392e0618000ea9c3aec0ebf4383f0bc806dc2b6d0e4b441610e6b039abcba54390418a70ebbd09c1a233e752a641a042dba0039620bf06afc326706b8118819ff069943931ec75439041c6323d003aa20e580010c40817b4086410805d524c6c12a00c1abd06290383e0e3c7b1d90641238003ae30ebcc3ae5069b8f0e3bc8dc00eb883af20e9b44003ae00eb8439390ebc43ae30e0f8383f07ba41eea0e1840321d5c107bb429620039a30eaf83a7a0eafc39370eb803aef0e8ec3ae10e2c02eb60e2c89803a7e0e6b838b413106ac82c200e6e03a290e0e5952a4ec172d0e8c4387f0e2a038b40aba43aa80b30e50a3ad877506fa82eb80bae42eeb0dc93180488d53724e810e3e82dfe0e7fc2ebd0bbb039f4) (cond (Nat.blt j 27) 0x43baa0ead03bef0e7803bf00e9a03bf10f0803b6c0bcd8193c7b4079c01d829fa00a9755043abe2a70e6ec19500690edf439f907fe43a290e5801ffa0c8765804393712e0eeb43afb0bba42da40b68c2c2b0a2902de20aac09841dee0b1f02d220b0b18a0021d44810b2c42d743c2eee0b7c81a41fe80a7e8388b89c2f007abd4b81f307b20e6b42d700b6b83bb32bb07c9c3ba30ee94029d88012060e5941fa4102fc1df10e21b032ebf71e8107fb3b71d0e41003be90e9843bf90ed941f7e07db4907da86d4a8ffa5d5241003be60ef9c9e82dcca2d75d8a810b4f000ef943a3d0ef983bf50ed843b2f0ebe41f3307d989ffb7299241fe9751906d7298a811ae0fdcb580400ede83aa40eefc3b7b0ef803a380ef843bf0071b1cb839300eecc3ab80e4e43aa7079a83aa806d983aae63707eec2fea0eae82a640b9b4e077c01ce2078d86083b7f0ee8c1bb606fe03b7507a9830ebd000ede43bbf0efbc3b3b6f7066a41981dbd003b780eef43b790eefc3bee0edf419eb06789da4c4281067901f7806eb98f41e370e7943ad94a01471003b750e9fc3bbb0efac1dba638875943b043b7a00ba8740419bd00a7524042d35067bc8081bf007dcc3b6d63806ea42cff0e7a400e9ec3bb60edbc80a62108041ea02e9ae1ca816bfdc8754905ec599d99819e9003b6d0e9dc3bb20eecc3a2b0eed03be30bbe429e02a8edc3219041e7406ea1ddc2d680a72108043b70872931b0419b40edcc19b70eda21d64c6c12b2079e4029d44810e6fdae036e94601b6c872a04bb4f4000ed943a6f0eea83b660eeac3a230eeb03bbb0bbc418660afd42bfd0ea8c2ae677007fa82aa8dc98549042caa08396f0e9c41b300ece02fb40b8dc9003b630e9b43ba80e5e43ba90e8843baa0eee42eef00a87500439650e88c2b660b1b47865932b043b350e3e03b660b1e42d3d0b4f02a69068a82be50b1982060e41db707bf83a6763d003b600ee943ba60e7f83bb60ec882ea7ed97539041fa0078e829b207a2722a863d009730305e89ca59bc39e40076303042be80a4e819f963f6c38fc07c908d88f400ecf03a660ee843b3d0ee8839fa0eec83afe0bba038f206cd01e2c0e9a88dc3a7072206ccc02a59541cb96549041f7b0e2f14e029ad26d23a2a377e72507c841843b34602c330a9521805c9c286a066ec1df976b66a00dcb620418029350fedb68041876eba62c1003a3f0ede83b360edec39f30edf03bab0ebdc3b7d06bfc192e064bc032a1c410c1b2c0e8fc3a600e9841e240e9888bc3a670e9a03b2806cac3a692320e9a83a6b0e9bc3b3907dd43a720e9cc29fe2039f5097bd56fa0a69c2c3927d26723472b6ff37d0ecb8397d0ecac02f922d003b320e8f03b330ede03ba80ebd03b7a0e39c1fa20e3a039b20e3842e03a6d0e5a42f6f0e5a8396b0e5b03b3700c9734043a664634df94a2f70c29a446adcba759045f5f985ac00ecbc3b740ecc03b750e7b43ba50ebc41da406a26a4a40818280681b8075b439e406fc42d7e0a2e439b50e4c82d350a5c44e82b7f0a60b4d84e46dc6e858c9e41b7117e1bf003b2e0ecbc3b740e7b03ba40ebc03a3400c963404296200965310528bb7254e410b48032550a010e4b42cf717c0ac4b122a753a01b667e70b0942ced5bb0b09ce9697259281641f270e3a000eca03b290edb839e60edf83aea060a578c29380e79c2bb80af80393b0e7a41fad0e4adccd29c02550c410b4805e439bc071ac3ae00b0b25d0842410afb01f670a9b439ac0bdcc70a5e48e49bcc226737 (cond (Nat.blt j 28) 0x43b6f0086545043a01aa433a0e2a9bec3ca30ede03b7a07fd82b2406a9c2be70bcb43c6a008753705ec83a3f0eac037280f1942bbd30a0f0d03c724f920de12e8e981bb64ac3e007da448c1f2412207be400f0e03b620f1f43c390f1f83af60f1fc3cae0efe83ca006c070c03b660ed9c3b680eda43b6b0edb0cd01c2f3380f2843b760ede01ff40ac881fff0e6e428bd77c0b5f8185e943c3d0eeb838b806a883c610eff41aa50f1a03a3e0eabeea3252c10f18c2bbb203c707fa07acc306ed0ced2e03c3f0087435049143c31003c350f0d83c7b0ebcc3cab3bc0b7c43fc2ac3f81ef57f707c841f203a407d94eb850f0c024f5724741d800ecf8dfd96a1ce813a098731090529400ecec19040736ff072003b3a0f1d43c760f1dc3ca60f0901a21006532404ac0e942df83a73a60eed4b0ced82deb0a507ec130eea43a7d07df83be53a8303c2a0629874319041c1bf01bc00f0b43c740f28c2bbf0afa43bb60e48439be6fc0e9ec1f770ee941b836990a0147b0edcb6bb21a8100dc864047cfb23e5ec10dc642804e8f6ffb1a81c64e93b0400ecbc3c260f0b4ed08003c250f1a83c6b0f1e8eac2de007a07e9480edf83a7214195dfc1983c2c07aa02cbeb5d842a06ebfb62812f4d84e93b04df000eca83c66b5c873a05bb459874219043a770b7a02cb806a2f046f003bfd0ec9c3c7346c119321ce816eb9873209041ebf0e9d01ee30e3c000efedb775badc86a043c2107af438ee07b8400efe03b220f0f43bf90f0f83ab60f0fc3c6e0eee82fa47760edac2df40b7cc3943a7937f0b4c82c7c2ea642db40e20f0a1a0e10e7f81eb80f091ee8ed8607cc450efb019e927937307be42de12ed0b6510805d370079ec2dfe079c59610c6810ee842afe0e3ac1faa0ee981ebe741ebabafed6a0400eac83c2d07b801efe363079b8db42dfb079e000f0e03bf40eac43c3a0f1a43bee0b5310804ba41efeb5dc83a043ba10edac1fa50e8fc2af90d2c41ebd0e2e4d801f2b0f090da882a0cb246c10bfbc00f0d9dc41ef4073ea10f246c1367003bed0ebdc3c320f0cc3aab0f0d03c630eebc2f790e68839a40a0f81983bf20e9b83b600bcb9ba82d250b7a42de80a3a42e270abd42e262a6078cc2ce10b59d79c1ee80b49c2c710b8e019c39ea0b6e83bfd0e7cc3bf80efe5d1dc941fa723fa54c93b043b353732ec00dca52042da707ec8397c061079f81e65da8e97b043a750086322042df00bfa01f64079e81f6507d8cd881f66a83c91b0400ef9c3c2c0f0b43c2e0f0f43ba907e8c2ab11c3be22b336e2b92e70b68ffa50c64107eb5c079e41f7a07f84218c42010edd4396200e9645041ef0b5d764a041fbded76319049d03a683c3abb07988cec00ebac3c270e9fc3c370ee8c2f6d07be840b6a87c01ee907baf723a5ec13672e02b50b5f01fa7339b5dc84a041e390798c2de6003c231c3c270cadc3a67e97310905f2f14300eee400f0883c230f0c83b7e3632ae2bc0b5e01fa3b5d642a05107dbc60edaccd83c7593a4ec100d7652043ba4003bb80eff839760e5dc397918cfcaa82d743ad7258a8107ec81fb1b5c932a041d6707ed0cc49a0aaf5d3a4ec1b5dc74a04cb42d7e0eac800efe06e43a3ce964219042ce2402db9003abb0efdc3a6f0efe02f3d0e9908eb727b5ac1065bc1dfb0ea9614a586c10a9e42c230b5e0407fd81ff52c6e45bb5d398ec116c0b5e36ebb1ec10b5a400efc83a6a00dcb520510b59c6d4cc85a9aa80 0x10f4943ce10f4983b7e0f49c3d360accc03fb71015f91b00a30a48372ea16410e6ec1fae0efcc3afa0e9cc292e0e9d03b3e0b4bc2bef2640f3b898c2d6e0eb842eb7301e221b90a3ec38250eff43c7a0f1f8382c065902e7f003be70f48c3d330f1fc3d250a4a928c3bf80ebd038fa0ebd43af60ebdc3bf2066d4287a243be3777003be60f2f43d220ede83d230f4c83c7e0e1a02b2c1340efc4ee83aee7c2d6c0efe82c3d0a9542804296007c842bfe1780baa02e2100c953505fcc6d43ae2b97c93b043ca74ed00a73240429d50a0100a74200450c19ae0a1cc032e58c10eeeddbc00f2d03cf90f2d43cfa0edc83d2a0ac9c28f507e93b65d52410e9a82ffa0f2e02eae003cb20eef03cf70f2cc3cf80f3e43d280f1d01f275080f2dc1afc0e9a4393b06bfc18210ef803be60f388ec83bf20eae01f03b290f2f82c36060b5e89ff9e843cacedc8439042d70065d29b210a81a5c842a06eb210a810e68c2a8187cb6dca5a045dd0d03d281b70f49c8690c281003cab0eed43cf00f2b03cf10eda43cf20f484383706aec3bfe0b78c2ea70bac81fa606dd02d2f060a83cbb0eac43cb60f2dc20e98418790eee41f6b432174175003cf00f3c43d200f1b1961d0a814380aec5ecc30f0e5eac283de97430904286f3a8003ca70f3b03ced0ed943cfd0f1a443a73a0975e64b043a65e6421090400f3ac286b0e5e41efe07db02eac0c18f50a2c4dd01b7e421960b042aa01a1003ca20f39c3a6107d981eff06184192b0609c3fc2a7fa8c742a0400f3983b3e0f3d83c627b82f207be8e802867003ce50f3d419770ee95f8800f1f83ba80f3903b3c0f3943cf40f1803ce60e0a818428eb0eee43ab60eae019761c1ef30bd98286107bd43aa4063f03caa09ff01aae0efc42fbf0b6d82e7a12616b07b941ee63370ada039700b6dc2e6b0a0e01ef2003c7d0ee9c3ce20f1f83ce40f3cdfa83ca20effc3af90e8d03ce60eeb03bb10e3f41a610a1cc3bbd7eb7e80ebd1fa5fe01d43ca50e49802e994010efec3b7a0dcb658069b71d2810efd01f3e4e90f0ac2883bf20e4c36fb21a81003c780ee883cbd0f1e43cbe0f2fc3cee0f381900cba8305f903c7c0efe41ae106bb03af30e8b81ae40ebe83ce007d9c3ba60eea83bab0f29c38f77340a2e01a3b0eed43bb70ad843a7d0617f8075e428b907ccdf943aee0f28c2bfb76407cdc392d060e4612207d881fa70f1d450efd03ae5bad876a04de83bf00e0a82e2373cbaed86a042876864d93b0400edf43c7456e5337390f1ec1841ffe0660e4ec3c6e4e70624e6003cb70f2e43ce80f1981a6306e2f30b8ec3bf107fced710ca81383c6c366181fbc083beb283abf76a0b7c400f1c03ce64bf0f0841f380edc868055ac1f331dcfb723e5ec1083ce073407cc0f901fb5014c8293f07ed01f3b00037299c100dca850430efec1fb15663e063d00eb76405cbc293b0f2ec00edc83caf0f2f83be207ec83ab60b7a1cb860a1acef81fa60a1b321364ec10a2bad7210a8106907eda9b61d28107ec82ff9003ca90f2ac3cba07dc03bbe07eb83ab20b7901fb372aebaf98b043bf90a1981fa1c43d91b06dbb71281003b6a0f2983afe0f29c3cb60bfb01a700be861eea16810e70b4cc2db90aca02b2907ee81da30eba828a00a28400f0f83ca30f0fc3ca40ebf03cb40c2ab1cbad87b04287e07cb439f20e9a028ad0e7cc3abd0e7d028ae0b61e30f1883abe0b8e02e770b9d82fa40ff003c3c0ed983ca10f0f43ca20ebe83ca30f2c83bfe0f2901eb1edc9759041eb4103a660eaac1ea00eda43b6a0edac1c270edb03b6e)))) (cond (Nat.blt j 34) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x1fe421090400f5a83daf0f6c03de00f6c83d230097433043cee0e78803b24d41ec9410907b250c241c94e63b043d730b4ac18630efac1fa31840b8882d6006ff83bb72fb4ffc94fe3b071db8cac126e003da80f6e03daa074d3b1d90e410eecd3ec00f5803afe0ebfc025904c106fec19ae1400f4f83da40eff03da50f6d03b644ea0eeb03cfa0f38c19a207d0f2e118039b7fec9309072eba52c10f3f019e20f1ec3bf10c3afb06fe019adec963090419aa003da00f6c03da2074b31dba52c10eead3cc00f4e03c620f4e43d7e0efd83d7f0f6b83cfa0f68038e4066ac2e6a0b9ac3d680ecf83d640ecfca7f30b7a03c60e932109041d80255088100e9545042f22009854704e965d324ec122e0a1b0032611414320e5c839730b5cc3b742ee283dadc74e93b04187d0f6ac18ac0e6e83d360f4d038b90e6941a93ac39f30680f0e138019a00e89419a20a1ec3ca90ebc01faedbec76a0400f4bc3c390f4c03d750f6943cf10f5dc50a5f02ff70a3cc3c6a0ed98396c0ed9c3b680eda4396f1c3c64061ec1a27062a83bbc0096543043bbd00c9545055841dc187d0818ab06cf43ca04f3003d2c0f5c43d2d0f5cc3da20f4c418790eea03ae30f4d03d750f0ec3c600e88039ac1240f1b028760f2903ba357b0e7882d000f4ac3c350f5c03d2c0f5c43be90f5c83da10f3b43d730e2dca0adec68d0a42e77244077f418bf0eb842cac0f0e03c390f0e83c3b0f0fc18ac985c94b043d2f0e5a83c6a0f1fc037261010ee8039a9061d43f418a40f4c400f5b43d290f5b83d6f0f5f83d700c20f0d43c360f0dc3c380f0e43c3c062a43d2d0f5c43c680f1f44903b7f0e6a03f000f49c3d7d0eaf03b320a5dc3ba70eaf829781a00ead8ab43d2c003d260f0c03d6b0ecf03d270f5b03be40f5f03d6e0e2c839660bfc83ae90eba83c330a5d02975c98654904032614c10eba83b2f0a5d03ba40eaec29750eacc29770afb000f5a43be106ccc3943c760bcf439630b8b42a39003d220f5a03d780f3901cec06bec1afc1ef1f00eadc29720eae03ba20eac42c332a82a7003d210f59c3bbf0f5dc3ce31780f3c81981ceb06be81afb1ee06506207dd839cb883b380e4f83d260f0d83b3c087bc3ab60eadc3ba10eac02c322a9003d200f4843d660eef83d670f5d9eec2db00042103043c3d0ec89d843be00bbe0396f0ebf07e83ced00a73220419c3cee069183d2edc9e64b07b72502410b6cc18e20780097403042d7a0eac43aba0a9d001d900c1003cf90f4f83cfa0f4fc3bb70f5803d6f0f5843aff0f4943b200a0c83b3b457e03cfc0e38438a146b0f5d120e5bf2e8c42410f5c8029cc5810f1f8e4a60f28039eb0ed94286100da6440520f0c8afc60f0aa5d50c2410eea9afc02950cc10690ef9de94369506011fd0ede41de92e5131dba4ec146d003d370eebc3d380f59c3c300f0c4c0eda03cb1071b82eb40a88840efd43bf40efdeeb24ca813e01fa067cc029c8401003d330f5901f6b062b76bb1da81062fec7439047daeb1d0a81003cea0f4bc3ceb0f4c43d600ea803ce10eff8fb43c2a0719c3b61003ce90f4b83cea0f4bc3d300f4fc3cab0c187d0e9fc3aa80efdc3bfd3e94700f0a02ef3063810c14c8196f865a74b041bb9062ac3ce2062a018a70f1e000f39c3d2c0f3a03d2d0ee942e51d840d1b82ef142e083bfb0edf0197d0eee8dec3b6d003d2c0f4b43d3c0f094196c06edc18a00f3803bec070e4ed800f3943d2a0ee8cef81803aa4061003d2a0ee883d2b06c802ee30f08c1bb5065a8be10ac2eee46b1637403a5d1412f5065bba50842410e6de9b250a81003ce0 0x43e350f9941be90f7d018caf43d62003dee0f8cc3e340f9909f03d700eaf81c380f58880f7dc30f7881bbf06eed3f81b7f0eb981bbd0f4c82dad0eddc3dff0a9f43a2a0edfe976e4e81003dec0f8c83caa0f8cc3e620f8d03e250e9c41e28077d050eab83aaf0f7f61b6dd6810f0bc3dfe0edf03a7da6db75a043aaf0f5e43ab50f8d0361d0a010eac83df30f0d83e210ead43ab70ead805a75ab0f78c00f79c3e2c06aec87549043c2a0f4a43aa9edb943904ca56903df30f7801b56a01ac3de30b6ec9d800f7903cee0f8a43de50f8a83e2b0f8e83da60f8b02a310e2b03cff0efec3a210eff03bfd0eff81f3698dc97a043a230bb0f3e0192f06aec3ce90f1c02d83c720f485900c97460570f3c41dae0f3cc197e0f3d95d81ba60e8c83e2b0f4882cac0b3b42ee70f7c038b50bba550f4d83de70f5901c2c064c03df6503dfb1c19661d486410e8c83c250a75208043e230f48c3aa33c03b661010f8803a740a5abf250824106f88036e50c10b6cc3db826e06f903dbb003dbc0f6f43e220f1e83e230f8c83de5077e1d4a506c100c931304032504c106eb85283de50f7c72e9d06410f7bc1bbc0f7b43df90e9ac3dfb0e9b43a2a0f4d4031040c10ea8949d04281003db60f7ec3e2b0f7f43a3e0f6f43dff0097423052e03a7f00b9741043e260b9e0015080010f7cc3cff0e9e5d0b042c10e88c00f6c03cba1a30e9a83dab0f7cc1bb70f7c400f7d03df50f7d83e250f68c1b7c0f6f01b600ea9c1b7e0f3cc3b380f5a16f83d300e7ac6ac283c0f4bc1bac0f4a83d29003dae0f7d0192c06ef83d2100a8753043c400f6b03bb70ed8c29fd583c03cff003dab0f6b03df10f7c83e21068a54dc18fe00c9436041faea7252c1068a03594ca015bc0f2063e020ecfc29f9483b03cfb003da70f7b03da80f7b43dee0f7f43def0f2d83cb70f2e03cbb0f3903df00f39c2c710eff83a3d074ac3ced083d7b4b706ce03a7f06dd83ceb5760e78c3de80f4dc3d210f7a96843bf50eac43bf00f4c05d43daa0f6b000f69c1b6c0db6528057f02865003cae0f6943dea0f7ac3dfa0f5983dec06a942e340a60f5cc3ce20829f10f2fc3bbb0e7843bbc0eef43bbe0f2e41a7c0a5843c03caa060f800f68c3cad0f7a03da40f7a43c610f7e4e0f3dcd0f2c11f81d6f0f2dd1fc3d770f2f839e30f6a039f327e07b0e98d4dc3d250e8b03876063bc3063da1f725281063c819250e9981c72003da10f6883df70c1bfa0f3f861c50f6d03dabec87439043db10ef903dae2000f5fc3c3d071bc3d790f6a1acb87539043a610ef8800f5f4036e98810fdba68043dae0f6b14583da90b5843db50f6dc3db80eeff6ff26281dbfec8a056c87e32b04a8c00f5dc3b2d071003d760f6ec3d770f6f03c340f7b03d380f6f818f406e9898c20f3a44e01fbd0e6d83a680ece43b3a0f28c29e40a7943b3c0ecac29e60ecb03bf62fd0a7a42c75003d750f1fc3dba0f5d83dbb0f0cc3deb0f6f43921074fc3b780f0d82f6e0e7949c03ba80e9c82c760f2a8207ef039b50e99c3b380ece43ca20a78c29e40ecec3b2a0a7943b2b0efd4bf029e80b1d000f5d03db90f5d43dba0f0c83dbb0f7a83d360f5dc393c3ac0e3f0036a60010e7a43fb662010e000dc97604cb40329d1c1ca42109043dea083b250f1f03ca3064d43caf0b9d03bb80f5981c3f0f5a42f320e7a81cec0e7a03be62800f5b83db30ee903db40f6d43de40f6d83d6222e1600a6f83afd0e6d42c6e2f40f3dd1143b2e076e83b2b0eba03db72a30ec983aef0e79c3bf41c9ec2d34243d7c0b8ac2d690709c3be0528db7fe4b071db90ac1) (cond (Nat.blt j 32) 0x43c260ab803bfe0650b28c3b6c0f6915b4e0f0c83c330aaf42abe0edec3c350bfa43b720afd83b730bcc41c03c310e7a839770eea838ae0e6d43bab0839e40b5c839f10f4c039ec003e6f0fad03d2c0e6bc38b20e6ec38b90e6d42c3f0e6e8433014600feda40461c3934242b22a8ec65a042b200aef039a10abc839a20e69039a3003d290f4b02cb60b4bc2d2e0f3fc39b40e69030e6944003e6b0fac03d2832c0b3d2d365ca810ea8e5cb186c1972c31b0438f20c38ee0abf02afb0e5f2d3614a810e5f02cae0e5f42bb60e5f82aec003e660f48c3a6c0e5fed3718a810f3e038640f4942e780e2941ffffdc63190400f9883d6c0fa9c3e630faa03d200fae039ee0ea88cc83e6706fd01fbc0a29028af7740ed942fea0e68c3b662839a8242a7307f881fa007ddc1bfe0edf43c27102d330073202041bfe3b3638720a0400fa943cfd0fad440b2c9de02aa00f8bc3d600e5d039ac0a9d438aa0e69828003b5d94143b5948241003e3c0fa843ea20f3e83eb23775772ad3757b10a1e838ab0f3842be60b1f8382146707ef43e2c0f4f439710e6a41e78ba9fe6b050003e3a0f9fc3ea00fac03dfc0f580cb81af70a0fc2f200b2803ce00e68429330a9ec2cad4aa5750f8e03d3a07ce01fe84f0079f000f8e43e7e0f8e83e7f0f3dd783b6e9ce41dbaed7b076ebb66c1edba96907b6ea4e4100e9763043e230f4d01ba60e79039680e6803878ed654290518440b2941f2f56d1c282e3260a0dc1da70bbe01fe007ad03cb807acffa5d8e41b4ca82a05188fcc00f9d43ced0fa943e770a9c32df596c12f00e5dc2dd4ca010e6a800f9c83ea20a284d9cd9419bf0ba80da10d8aa0fbc28350a0dc39ae0f3b439a9003d350f8b03e710f3a43ea10f7b5ca83aeb0e1d440f1883a685f20f8c0f0f5803caf06ef41a354a407e94286d48b803b2e0becd300c6323042e64849632a042cf806b981f66003e280f9b43e290f9b83ce60f9f83e70483beb0efb02a760a9dc3b340efb83b330be883b2b0aebc3b2c0ecb83bea0f0ec3b370dba958043c392061420f2ac39ef0e19c3d270e9f438680e9d03b2c0f2b50003e270f9f038a90b0c838b70e7e43bff0e4efb1950a410add7f19486410b6e42dbe0e8b03cea0efc43a7a0ecd43b290b9802dbd0efe02aaa0ecac00ec9439e10efc038b00c50b6e038f5003ce00f0c42df10f0803ce3003e210f8883cbf0f9dc2ca10f0c03bee0c39a70e6a039be0e7dc39fb0e6f4a0f29c00f2f82eaa0b9c83ce10e5f40083a3a0e8e42ca90e8d83ce00e8a400f7f83e740e8d839f00e8882a7e06ed82aa40f29039ed003dfd0f98c3e730f6fc3c340f8883a700f4c83ca10e9cc30e9d83dac0eed438a40b0b21369ca810ecdc3b390ece000f7ec3e600f7f03e610f2e43e7152b84a932a041f740a0f01bfbba9c63b043afc0f2983afd36d0f7dfb18c86410f3e03c7e0e99400f8f43e3e0ecb83dc20e8d83a370e0074504003df60f8ec3df70f8f03cb40f9b03e3e97c876a043bb80eee43d220a98c2a640eeec3baa0f0802a650eeac3c750eeb02a660ee90df02a680b2f400f7d03e3a0f9a83db60ead020eea43bff0a9903baa0f1d03bab0a9949b43ba307e37a0f59c3df70f0ac1af13320f4a400f7cc3cfd0f8e03df40f8e43cb10f8e83e690f8ec3cff0f4813b81dbf0f4983d270f4a43d2a0f4b83a630f4c43d330b2f43ac38e65a7064fc2cfe143d750eb8c60efe419630eae43c6a0f7f03ba4075c03e245230f79c3e2c0e9e13dc1e2f52a741a04286e0f7e97cfb21d06410fec868040 (cond (Nat.blt j 33) 0x59841b290f3f82fae06ef82ff10b0a5d4a4c2c106ca41afc0c3dbe0f7ec3872076b41be206f8c1afe06df54ad8f9080392142267e974e32b0400f7fc3ef60fcec3db30fdac3eb70ea84286f0a4dc29620e59428fa06cac30e3fd8f028f1075fc38fe0fb941bffedca739041bfd0a28800fce43db167a0bc3ff0fb8cff81de43fc0a3bd49c00fbc83f370fbcc3f380f6c03f680fc7f10e4f10b772794ec1067bf94c842410f5d83db10a4b83b3d0eff90a430fbd43e630fbcc20f2982df03fd0f9e58e43d3e0b19c1da60f7d03db70a1a829320bca41bad0bca800fcd03ef00fd943e43e210fb8da8c3e3e0fb982ff40f4e000fbb83df80fccc3eef0fcd03dac0fd903e01d620f2943ef7769421a043ee1076f7b7250a41075943cf20fbd01bb2874932b0400fba83df40fcbc3eeb0fcc03da80fcc43f600fab03d0010c85810e99140f8903d200eca4ee43b2a1e10f7f83ba97fb068d443770f9ac1d3d0f2802a1d4e010fbc43e3c769431a043dfb0faec1db7069a81d60068e83eef167003f2b0fb9c3f2c0f6903f2d0fcf03c03eeb0ece43e390f5a83ee90e9b83b3c083bec103dec0f5cc29280f6b41e620f7a82fbf075f02f7d0b0f42feb0afc43d2f0faf43eba0b79900f9bc3b3f0f4d05fce0bab000fb943ee60fcac3f2c0fcec1fb80f5940150c8815bf6780f8b02fe90f4b400fca03ee40fce43b43be9076bc20f7d43eb707ae03e320fae82fe80f4b000fb883f270fca03da00fce03f2a0f1e0c0ecec5ed0d82ea81c283c069c840a48028a21a80bde02fbb075cc3da847867cc96fe3b071d78cac13eb003ebf0fc943f350fc9c2c690f5946066f41e6407feb1d798ec1ec9f63b043da3677003f220f5e83f230fcc83983da3078e02bf70bed42f730bf842be7101f320ecd03d330f6843e2d3760b0f03eac375759631a04283cec631090400fae43efe0fbfc3f2f0fc8438f2538cac11743e3066d85d43d3e46e0ec943d2a0f6f01d71075b82eb30b0f400fadc3efd0fcb43c6f0eccc3b240a0e03d3d0bda400fad83efb0fadc3efc0f5d03f2c0fbf83803c790f1e83de30f1f03c6b0f1b03d360f1b42b270b3982d710ae803d750f3a43bb30b6d83d3c0f5dc3bb40f7ac28f4063b03b233e3976c43b065db1cec156a0bda43c260bee43c680f1b02f6a0b4b42bbf0f0942fad0af942c300bf842be70ebe03ef20b9e8396d0ae802bec0e9d03aa00e7856cc3960783b740f8f58e83dfe442bbd0e8f439330afa42bbe302c6c243bb50afbc50bbc03aee0da8218043caa0afe02bf9db7ec3b07ae7f0ec10f48c3ca70e6d800fbd43ef70ec983c610f1f42e6ca5d964a0460afac2bf586b932a05d2e4ca810b4fc2bed0edc82e760afbc39710f8f42e260f18000eeb82e3b0f1e616e4ca81db9ec3b0400faa83ef00fbfc2cb50f28402dd8cc10f79f6dbb0ec10b0c32d950e41a8db65a043a780ebec40bb8400fa943d620fbac2b83df70e9b03a2c0ebe82ee00e9b76a7b0ec10bacc2e6db96ec3b043e7206da03df31c3de10f5a43c7d0b0ac2b710f0bc2ebc0afa5d6e4ca81a5b932a043d660da5218051a36ba59681e96fc3b0400fb842983da00bfdc3e75074cb25d082410af882bf20064202069ae4ca810b9b436988201003ebc0faf4284397f0e7b02b640e79838a10e0cd5942d7f86a932a043cf7142fb2074803e660e6dc38710eddc38e1568066b43a65e94fc3b06d76592812b20aec01d2a0b4982bb50bc86e1ba52c1003e7307c0e0d2e36596810f4e028b3003e700fad43ca60f9c43eb60f4b83eb70fb983e320fae01e82ce60f4fc38ad7f80e8cc3de00e6883a340ab900190c9010688c3a340e7f03da20f2d839a3071e83c7a 0x10a3ae98b246c16f1b4da62a0769ba4ec1003f740fee43fe9203f64073982e620b6f7a5cc86410a1ddbe6e1764ec10e5ec00fdc03fb50fed83e2e0ff983f32143ab10e3a82b2a5e22bd0fae4bc59c029be0a3f82a23003f6f0f9e43fb40fed43e2d0ff943afb103f600aef0acc3f743f70eac03ee20e2982e770c93208041ce1854973b042b270a6d01cf1061b83eb60e3f02b3e073edb8c38a80ab8c00fdb03e760fec43f6d0fec83e2a0fecc3fe20fcb83fb40ebe05d820aee43ea70f68c3ba90f6903da50f6983ea1071902b292b80f9c8196a0b7883ebc0f9fc3d770f48c2bbd3e50b6843f712b01bf0eab43bac0a6e41cfe003f6b0fec03da10fdb03fb10f8a43fb20ff843f2d1750fc683eac077e41c300f8f4250c86010c4321804283c0f9f43db10fc883d740aee43cff0f4802bba0f3e01c2f0b5e43c660b9a43e7e6670f6943d7b0b78940e2d43c3e0f0fc80f4b03d2d0aedc2bb80f5902e240b3c03c7800eca950403b2e5410e6d43cb80b3c83cfb0073203043da10f9fc02e5cd01cba72090419650a3e80324c9410f0ec3f2b0e2ec1d320e5ec00fd883fa80fee03faa16c4320fd9c3ba20a2d03ba30eed43eb50f7983aea0eea43bb8078b880f0e83ea40f99c3e290c3e680f3e83e3c0eeec3fba0fcac8843d20071c019baec76329043db36fb003f600fe983dfe0fed840f8e82d6f0bcec2df20f8a01cab0bde43c6f0a53218042f790f19028bc0b7b00318c9c1003fa20fe8c3fb30a5ec3baa0b2f43cf50eed83fb50fc99283b258ca411fb071b41c6a003f3b0fcf03fa10f7e43fb1064f01d70061b5d24c86810f5d41c243f30f89029d04201cba7309041c233f20e69cff12cc1b6e0a542080439a70a2c400fcd83f7b0fcdc3f7c0f7d03fac1600b5b50983f3b102061a03e200e6943ba3065b419b40e6a03dfd0e69828b0003f7a0fcd83f7b0f7cc3fab6710e2b02da8061b81fe90add81ca80a1e7b65cca410f0dc3a7b0b88c3aa1065d03e2e003e3d0f7c43abf0e9d02c2f0e2b41de22a066f003f320f8f03f770fccc3f780fea04f01c33067b43f21083d3d067d41efe0f9903ba20fa84382b003f310fdd83f320fddc3fa706806cec1faf0bfa41b3c083e3e0b5a03ce7003f750fcc43f760fe983ef213a0f59c3b6d4200f995ed018627c2977082a200f8f81aec0f9883f240adc5adc1aee0f9fc1afe0b68cfe83df13f906bd829f0679003f2f0f8e43f740fdd43ded0fdd83fa50eaec4e43ce40adfc3ce50f6bc3ce60b4fc3dee0fcd03df00b8dcf423582ff50e4a8392b0e9c01a2c0e19c2c2b0f6d4397a0e9d83869077e02fb30a5f038a9854931b0419bf859421a04fbc1a6427a0620adb99802a2806cf81a3e06be02d2a0838e96b40f6439068dd0e01a2f4366263a93b3068cd78c00fcb03f711363a20ac9c2c6806da82f272050f48c03f69d410c2c6c07784da4ad76fe3b050d400fdbc3f7f0fbac2abd06ba42af00bed96068cc00fdb43f6e0fdbfb6a1924133eda8e32b043eb65ff431068b10bd6f0e8800fda83f6b12f0edec03b729410f2d429270aae02c65076e81a2aa5d764a056e75db8cac137e42d42b003f210fd98243c43a067fc293f0f69c00fd983dbe0fdd82d732620ad841e2e0fafcf8828e70acf428a60e99c1e330fb803b760e9b83eea0a0106acb6a0842410fb821804296fcb8d32b07b4c84241003efa0fcfc3efb0fd803db80fdc04903e203ee0bf803da04270c2d6d23c060cc2b3b0fba8ef01b2e0acdc2fb00fae81debdcb85490428f50f780293b003f3d0fcf83db60fdb8488296d62b))) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x10c3efc854a72b041ead07dcc2d7c0b5b838f007ba02ff20e2b81ca81209c28fb0f9958adcf838b60e8841ca477e0f3b0d62900483b0ffdc483c121b03fb82200faf42a380b3941cb30a7ec20a7c839ff07b9c39e707c9c38ac0e7987f430a691bd800ffd4483a120ec3eb30aa62973c0e7fddf0b06bd189c1af3072bc3e7b072c7a5d8c241072dc38aa003ff3120e03ff4120e43eb1121a42a02e663350b0d02ae30f9cc3eb20fad12d42c300a5e43b3a0fecc3c690ed843d419380f60f7003ff20fbf048370f8a03ff3120e03eb0120e448680fed03b7e1fc0a70ff8c3ee1065e83bb50fd883b240eed86901ba60eedc3b7f0fc943e390ec981dfd0729d9529cec10f7f03da80b1891a83da00f8843cee0fc99bbc3e2c0f88c032e4cc1654b93b04284c282e4c82010a8c07d42a3b0a7fc38b00ffcc3b3b0f9c83b2f0ecd430b9842c2f1e0d97ed6b046f00120c83eaa121882a615af63c0ecc9dcc6e030a7c4297a5fe5fcfe97539043bf50fab000ffa8482f0ffac3ea807f0f9f5ae97d01b7d07bb7f9950e41525328760a059c01ae70b2b83ea90bab40254c8c15f70a6d97e4297500483c0f9fb2ea48641180120a4482a120e81e43fb500dcb95055d2d3724e813680e9a43b28083fe70f0881cbf0fdc43e660fdac3ee30fd803e7c0a4d83e780fcac3ebc0048260f9fc7ac3da40f6942c2f0b0c02d681ba1e20eba40120943e7e1ea0c3da30f6902c2e0b0be5f2d96810b59838a10048231209048340730febc3fe30bb981be152a4ac10818bc0f9843f660e89c3bed0faf83f3b57e0f9dc29310f9cc3f260fadc00fef04821120883e7a120c81c43fad2c1cb50f9bc03258dc10a8d83d210759828f9075dc3cf60f3dc70b8b82a346647310a1f42dbd0b28450f4883e750feac3ebc0ebc03b280afc83a26103e7c0d7953df5d798ec106ae43af17610ec8000fffd0d55f029eb0a78800fff8482e0fde82e7c0a79198029a7074b0296657b6b85ea5800fff43e75120b43f790f6d029bf0ef9ea325ce810f9dd5e429640b9ed7a1ad979800ffec3e73120ac28690afd83eaf0b1a4297a0ec883aea0ebf3b65486410ebf40254c8010b9dc00ffdc3fb30ffe03e70120a03eb80c2e250afcc2bbc0a3db65950e410bfa81c6e0b7dc3af84730ebe83e720b9d400fec03ff60f9b848260fdc82a250a8a7b7248641725ba7c92b0519002a1c8c1343e330fa9c397d0ebe839f8082df7064f42e720b9c4196a064f829b20a4edab56ed6f41d255bf570003ff10feb43ff20f9a84083af27335b26cf0f6a429b40a6c43e6d56f0a4e82e715be5bc017ec29b30a69819b50a2d98f98f5c92d371ce81060a000ffbc3fff0fdade0fde83b760fde4025cc8010b1b83abd15cbdaa19e839b20ebb829367230a1fc1aef0a6b403a58d416390fa8029bc7200f9a03978d75e93b058ec3abd752c91b0400ffa43fa55aafe97219046e9632090429a70a5f429305655b4003fe60fe883fe70f8fc3ff7583f720a6fc19b707ed03eea06ad419313c90fdc43ea20ead83aee09ca169c5c56c040e59029a60a4bd6cc19f25641400ff943fa10f8f83ff60e6a83ae65f0b4c632a0455a55aee965439043961070ec29a3b4ca52a04392e0a4afb7294e41003fe10ffc43f3d419ed9b429296f60739f71ba4ec10e5ac39a5003f7a0fefc3fef0fcec80a291c819e5bc839a30eafc3c6e7f76e00a380287d0a1c0287e0fb854804297b0a4983c7cb8fe97a043bed 0x448250f8b4382e100121ec3fa512380487c1238448e2123c4a944c01b2e0ee541b06203fee0ffbc48a046507bc03e320bffc1ab10ff903fae06cdc1bfc00984350448680b6d41be00fb9c3ef10fb9838360e0b03ebe0f8ac21208c48a206fd5606f99761689a5a4004879123bc4b81b680ffdc1b6ec87e93b043ff43203acec7f93b040121dc48bc0fcd048ec0bba4f8c2cb70fa883bbf654e93b040121d03f7e122e448ba0fcc848bb123a848360f0809f84a448650aba5d9050f8a43ef40f8ac3f330fbd448790fcd438210eed43a6f0bdf03e71975e93b0402614d410eaf448607f977206ee03d7306df03a2e0b0e42d3806ea41bb90b0983f65120883ef8d76e93b052bc1aab0abb81be00f2e03202e6e140121c048b5121c448b612398483227a125121843f7e0fe843fa20fe8ddb01b2c06fc5fdddc01aaa0fefc1ba70f7b8b0e9e83a2c53a0b0dc1bbf120f81bb64e6441c3e0fba43d65201b6106cf8506fb83ef106fc82f7806de838fd008621206e371da810b9ac5a8c732a0401238848710fae761fa4ec106d811ab71fa4ec10e4901cf30048690fe3f4b5d874a04392706f8c706ed060048670fdc448ac121a048ad122f448292710fc120e03e720aab03f740fdd428330fde5d8c1b2307ac41b283b406edc3fb60f79402610dc106ed4021d094176506ec41b34120cc1bab987210907723a4ec10e4895ae9b20ca81bac832a055ac3d367e80fae94ac1c2fb65d94b040120fc3f691229048601229448b5120849a43d01cb200c9324041c3e36f083e6906c84282a0fdc03cae0feb439370048a3122cc3fff0f2120b8e0f9d03c7a0fdc83e7806384d081e363d4a80122c830babc1a8ea42eae0a87548040120e83f64121fc483b122803ef81228448b00fff03be62640ef120ac2aaf16d0ae120fc3b7b0e9d03a360e5c82d366f30e6d02aa700985330439630e5cc1f220e2f42b3412d0e8981b700e5fc2d6a121a4197e065ac3e3f121941cff07cc0808980607c9c1b630b8d82f6106efc3dee062883f6773900487e2620ed0b3a81f37a4c932a0430aff9ed01bbd0e7cc2e347be0b4dba5c8424100487b0fbcc48ab0ffddcd42eaa06b0aded99d2ec0120d04879121e848aa0ffd88f83a48ed2c81f2207d942d700b8c436e086010e2a8183706ee43eb90afe9ba5ccc2b3e3ac72c06cd400fcf048780fbc048a80ffd03bbe0e70fb95c882a7d07cb01b300b8bc1b3106ee1cc82bf90048771229c3ff3064c03a7b1644fe120d830fe900120c04875120c43f3d0b99c3de6004874121d43eed122943ff12390e4120803e660f1b048340fd903e6a0a79418b3070cdd0aa910064b83eb3120c94e45ac02a4848153600a4212043eec0f4cc1ef900942120401d08481ba4c92b043e3d94c932a04036e91010db42180470bc9c3cfb00b6422041ebc15bd9d4e582c1074a08694c2810b4d42cad0ffa02d3054a952a04383d004823121a0487822c0fca03f260fba42a640b3c41cbf0e0f001208848676fc13300486512084486622a0b5083f2e06ef03f320fccde9c1bbe0fdbc3ee70e8a83ee107bc5d9c1be6072984830003fff1219048650faf44866121d43fe12290b40ffc03db50f9fc2e2f65a932a043ebd0fafc3dfb064c03a9cca01183eb06be6ed0a8ec3d75759643a041eff0fa883db90b7dc1afa0f6f02df900e6435041afa06e84bfde890f1bec3a2500dca800429a87610f1c03efb4f907cac18428b2b8d754a04cd03eae003ff8120f4483e0fad8483f121b88882b43efe) (cond (Nat.blt j 37) 0x41e2e06db612a4868139b0049221259c49230ff8049691b70690bde048630ffd03c61120d83eb80b5cc19c1a204402a10d41120843ffb0adec1c70061ac2b240f5dc2ca8ed76329058802a25077b86a41ff11aa008532104ba63c92b0614f24ac1b83c92b06d3698e810b85318041abb753921b042e0c4201420e988681da6e92b040124e848f6124ec496b1aa123987fdc9219041b2106d89505882c10aab81dfd06d881b3b004937123cc4938124e59120cc48260f0fc2a760aa81f902a770a7a42af7fe9632905952482c17a2edc920906a1724ac1753c92b041fbe7a20048ec124c448ed124c849331258868530bd88482d0f0ac29bf120801da10fbdc3ea20fbf110f3f81fb80054317043c380a9e43b360abc3a5950a41075881b3d6f00e78c18717bc0f0c3fa4842410bcd35d7a4ac10048e7124b048e8124b43fa5124b8493d122a45f0e120a03fb90f0983ffb075f03ef20fbdc3de47e50a4a7b72a16417e66ec7381690ecd83b38e976329043ab50fefc2e340ecaba5d4ca410a7842ae000b8534042e0c86010dbd1a9429e106da82f3983a752a0401238049251238449260fdf84927124d85d470bcd848210ffd01d750f9d83ef06f0fe97529042f7f0e6e00122f84923122fc49240fdf04925124d05cc50bcd03fff0fec03ff2075cc3ee90f9d03eee0f6ec3ff30c29720b3fc2a220ecb83b3006bf83fb80f0ac3c25ed97529043c260e6d82f7a003fe6122f449220fde84923124c8487e0f1a05c430bcc83ffd075c43eec0f6e43ff17ba0fbb83eebb98c65b042d280ffd81db30b1e109c3fe106ae400ff904920124c0487c124883a41dbb06dd5c0ffd43ef10f3dc3ef20fbcc3ef40ffbc2076c82c774260ff801b740048ba123fc3f7712480492f2e316e07b0e7b03bb70fdc4e8c1d740ff8448e9071e83fb64e01ca921090403a50d410fe843ebc123881d7c283cf606da5c0a28050bca42cf7d97e95b043bfe00e954704039950c10048f7122cc48f8124a0af02b277a2083fe00ff903fe57ae060e448210fde43e300eaf01ca27f90048b1123dc3f6f1249c48732bb0fcc43f700fdc83eae7c487f060e1ec43abb7f8083f780a0b41ca10048b0122c42af10f4082aac0c2e230fcd83fa30048f512494ae459048a00eae03aa007f801dfb0fec02a3d003ab90a6c84d42b290048ad122b848f30fdac48f41248c48f52b7162121f819ac0f5b43af738287707a9848b2122c03c756e50f0d47a4f983d230fdb03db30fdb83eaa6c487b121e83fe90f4a4ec1ebc3d267ff0fdb4777d0fecc1da20fe803f330fcc050beb43eff120d83da1ba6c92b042bf6083fb00ffac3f73075841d650e39829a2121c0eec2b270ffe818662838ef0048f0124845801ae50aca01bfa0f3c8029884810615b40c0123b848aa123bc48ff2b313e121e83fbb0fef01c2a0ffe03f70122803ffa074bc182a0fc8848690a00f5f41f438b05b337abac732a0520048ec122a0ac429f90f3a020fee43fba0ffd83f6e073f401229848a7123b048ed123f048ee2b013b121dc3ced0be983d7a0afc02b23143fac00dc964043f7c0fea43f780ff903f6c0fcac3718ca01074e41d3d0fc9cecc38be0fbd84868060f83ff2ec6f93b0438e6003f60123a4ab04dc3f350a3e03fa90a7d43f670fcfc3fe1060f03f37c75e93b041c310048f6183ff30c3ff400487f1239048a00fcf44d03fac0b6d43eaa0fbfc3f600fcf80121f83fa81238c487f123d0aa04cc3fb9075ec48a3376121b01ee80f8d41bea0fbac01d8c8410fec01bfe06fe21f724e810fba02db7122903d630fb803d35 (cond (Nat.blt j 38) 0x4ac48b83802fef122e848ad0ff843fa40fcc02f8a1c616a125f838a10bc0f2e82fec0aefc3af30b4cdfad3e81920061e42b2707fe03b350b0b17bc1e6b120903bea141c316f90708c1c220b3cc2ac0218c481a83c92b042ea0c601004975126e83fab125d849bb120cc49bc127ac493722a125982f02feb122d83beb122a43fbd0fe803f2c0ba182166125e8387d0b80f2d82fe80ebbc2d2f7e74f606fe018750ac8c1ce4070b81c270b3841c28004974126e44975126ec8a42ec48b50f2cc48a80fcac2e45091c86cc38760f2e80125cc49b80fea44974126e44831126e849e937d2280ba0bfa448b40f6802a661229c3fbb078a049ed0fdf83f290fca82de40fc883fa30f9c048a80fe946903fa21a50b8100372e8c1123953e049770fcd43f360b7802de10baa03f7a0bbe4dcc3a7c122ac36a14e010e0ac0126d44971126d8482e126dc49e6126e0de8aa089449610b70bf9848b1078d448620f5f43be6122901e251a0124a449ea0fe803fa30f9b448a50feac3fa21a11a20b5121d43f69120dc2cc2fe34f6483d380ffd03cf8123e436e906010f7943baf123b4029d04810ba901e353c4821121d03f26121a03de70ffc41bf10eefc3fe0072f5c90b1c2a55060107a803b3a6ed41a320a04c0b3981f80298c481ba3c92b0436e8c6010049ad125a449af126f82bc2fbe0c606ed81bbb54a631a041e240e6840126ac4967126b449bc0ad1229c487a06fac2ec2a3c54a621a04397f0049a91259449ab0ab0bee848a5121e02ab60f6943ff10f6ac8901be9063fbf2484241fec9209041bb5741920b041e74004961126983ffe1269c49b61f50a7122844832077d43f700f8f448750ffd42d6e0e5e41e620e5e81eab124908880124fc49a40fdd44960126943ffd1269849b53691f40a6122803c7e0a8c848730fe9c1df40fda83ef50fbd82db00fbb83f6f0f8f048740a40ae9820f5fc5f83f220fc8c2dad0b6b82ee63600f2943c6700493e1268c493f126903ffc1269449b412480da07cc2942fb4121fc48300f5ac3c7d121c81df3126e03f690fbd03f6e0a0f43e3b060f1bfd50ffc56bfb7258a41060b403b258c10aaf02b7a0963218043ff007bdc283e0f8f83bab0fc8039360bcd82f79ed62109042f37079840358c94118297b060a3b7290a41060e03b28120c8032a10010780ba99da41ea26fa0fdc84806d3214e810a8d1dcc1e7f0bfc83a2e004934125e44935125e83ff2125ec49aa1e907b0bea848750f1cc2a27121a01de90fcfc3f640792428200f2842ae20edfc57a50c3a2d975e62b04673d5af6f60bea82a32004932125dc4933125e41e42fa8121cc48660fba02fefe95210905ee41ea6004931125d84977126987941dc2fa6121c43c6f077943f60075062dc18220f1d803fa59410bde82f6cfe6210905edb5d798ac107a883a260a18c0125c83fea125cc49a21e1123f41cc2fa20fff860ee881c43f29079dc3e73120b82e7b078bc1e300ebf01e787f70aae83b36078d6e1358ec1078d40124a8496f124ac49700ffa04971126806fc48fb0710be80486b0ee80483e13a0fcd448300640f7fdf0fc9c39a407fe8377c067e973209043e2c0b9e02ff80ebe41940124a0496d124a4496e0ff98496f125f8cc86f448f906f0bdf848690ffe83c670c93218043b7d120ec1dbc0b5e16803f370f890483c06c062b95a03b310f1b437215201061b5dd9e842b210a0dc0258c9c1102e740ebd41e71077d01ba80aacc186f0aca02a2a077cc6b81c74443d7b0eddc6beea724ac11c3b75281e28 0x10049791228c49be0febc497a126fc48371278049ef124ec3d253a3))))))

theorem ok : empty (outer blk 39 620 40 0 start).last = true := by decide +kernel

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

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H3_R2_H1_R1.H3 := by
  intro g
  dsimp only
  intro hp hm5 _hm5f hm6 x0 x1 x2 x3
  have hout : W93Bridge.Outcome g := Classical.byContradiction fun hc => by
    refine CC8.refute (g := g) ?_ CC8.blk 39 620 40 CC8.ok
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
