import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1: CC8 linear-resolution certificate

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,true)],[(294,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x69fae8e810eba31804029cc48131a620a0661cc4241ba6c92b06d721ce8165868027227327426a277063bac875a04037259412c02994d8107106b07d1c29d90e01431620b077190ca410a5431806e97192c1009a49a81861db252c1078dc9420904026626726826b00a543406e9718ec1ba5c94b07718c4241dc94329041be1da50ec1008fc9808dc98c026194c14c60ec865804f2f721d8a41fdc920907aff72281008e48e88ec8f48f803b2610133fb24c241bac863a06e9b24ec1986310905606240023323522b23800c9625061db24ac1bac965a043b21d6010feba5807fb218a4100fecb404022b22c1ea00876450661d90a41876984b0661d0ca4100c7430047987632905407753a721a054d9086810eda53804b3297610a813402221bf2232250a63218042d8c8601ba6c43b06db1d0e810ba6218071d364ac10a742180661084241f942109069b610a81ed8f94b0401f50a7631806d71d8e81316420a047fc89d4e9d0a810091bf754a62b05d6a59281d964329076590824175a643a04608753180401eb0875438043cdd5258ac10fe0fa315420a06a17592c10b83108042820e988681007847882d878c6e07905dc7985e019f2ea58641067069070009621005d4e58ac1729640a054e590a8116d0c87218045b436a4860100b9750042942987a85b41904f839c7db7261da411740f30b30b20af0b41630f60085321043c214e58ac113817100c9852043d43b7216010f5fed64090721f592c10f40b1538742a06d4f18ac10b00b53108042c42c82ec2cc39c2d4c61082810b7a84d62b0401320b541080615298ac112ca84d93b042a02c9060c8281006a46b05ee169d0e81dc6430906e9f192c1005e869bfaea5a410e20e30e40e5b8c621a06e3b69e810feb81804017e17f13c1a013d1751761a11341a31bc0edba88043b402ea5941cba9609072ea58a41cba9639072ea59241ba9dc6b07fb6a5a41cba650904025d8041821960b061c6582c1872960b04258c86010097643042ea086010ff4838c388019484c10053210054dd94681008753405d739652a043ae5ce0126e325ce810b83218060e994a810eda838043aea0e01a8d652a0428bfb594241005884dc3f25f194a81129fdc6509044a84ac013d13e13f1341600f31620f400975210401d484c1cb7520905d4a582c100a95250402a5d4010a97538042a5d52010eb9758045c42e02e42a54c6011d4c9d82c1dc632090439ae1f18ec1732960b0421cc8601004b800000fc112e12312f1310bb0073202044e84f019b2e9c82416c01d500c1874960b041c960e4bac975a06e325d6810640ac0b85218042c1520c8281008520305c0a50be063064a83d62b042ea0c6010087310060e58868106854a983a04a0098747065d358ac152125886810ed973804021080810ba841807fb648241a84d92b0400f50f60f70ec0f80ab0fa0ac0a9743804e12b129003d43a83b7256010bc953c62b042f42f02f800f20e7005420704015080010854218042d508601dc64209052b85c64b054075742960b0614e9cac1b5c974a0428828c2c400e60e70e80bd0e907c0eb07d0ba72180402e9d5811200ba5418042e94c601ba9ed6b07fb58824100dc623069cf58ac1c64d62b0694f18ac10ba731806e1f192c10edca5805ce588681087421807729c824154a973a069d358ac10ba743806d729d2810e90e7002c42c82cc2a02a42d02d802a594810a96518042a58860100652110421d48601732e1c8241872930b061ca502c1872a90b076a1c8241ca87209042e1d4e010b875480402e1d501cba9309072ea50241feda909043b6a16010edca88054dd88681547621a042e150601876a93b061daa52c10eda6580616a592810b8531806152a4ec1527640a0614ea4ac106100532020400710730b87218043a1c8601b87c96b061fb71a8144006c06d06e0630098763041c32ea5da410853218041de16a5ce81b5c973a043aea1601dc9720904f0019400000bc1000007f05a0765438061e59528154321090421d0ca0101f51506200cba95072e588241dc9620904032588c10eb965806ebb72681fdc6209043faea201ebfdc9a040076321804180150c8601da6320906590c8241b5ca63a0616990e81dca640904034000023c1000009f04e00cba93072ebb66c10ed9658043fb2d601fd9620907b2bf66c100000003c1000001f04000017c100000af040261d941000004f072ea1da41cba86090402a1d4810a862180552a18e814eebb72281dc8620906d7218e810b53218054dd90a81986420904019084c1b5c864a06df2192810b74218042d50c6019874209050dd886810a8743804075a943a061ea50e810eba758043b69d6010ba8758069f650e81baed98a07fb650241 0x146d1ae831920b04800cba830458d1c529b2ea0ca4100dca810458c2e02f02e42f69f65968116d0eda74805b74a831a0404604614624384644652231b40ba87480436ea1e010fba878044901f4195600cb75104c0fedc78042bc3fb66201c7d965a07b658ca410f864194900753240431d0c601571f6952815fb694ca413bfcbfedaa0450fcb87804043342842943611e854963b043ecf39212f3bb1372e14a410a41d0a404304254264331aa16113812d071cbd965a0618ea4ac10a10b863180509772e18a410ecb8780400b754180402dd5101541620b042dd0420101090fec3d87f43dcc13c482ea152010b7531805212b445e41e84d01d952a58e8185a963a06df2952813a9dca532906e3b65681ebfdcaa043fae1e0100fecfc4ff84d0ce37254ca411e9dcba529041c6ebf25681fc96329043d01a41a9d2a58e81baed95a042f82dd0c601d95432906df25528100fbcfc4f98fd089c01d50c4120616e16c44f0ed13b768432a042e10c20116fcb743290402e1d18100fc4500ba75404c9c03e73e93ec36e3ef4251039109db75fa76d93b0508c03e73ea3ed4230da8758041d836e9d6010e04235d96de420060a74d93b0490ba74180403e03e23b73e5da87629044ff72ea4a4112b48587fb6a4a4133a33b33f0eda84804da212a58e813611371c03ba3bb3bc3be3bf0b60b700dba8304fe4d3913f6a76d92b04b8821a51343e269900edcee0eec2a18c601547631a0618e482c122a417630a0403b23b33703b43aa3b63b71751220e70631260da865806ebb71e810ad3bb3f000edcb4043b72d2010fedcb8045cbfb658a41fed93290403b6e881edaf98b04037258c1bad965a0403724cc1ba7d93b04b92d5324ec10a732180470b43218041d550d8cac117d506bc3b695201a5d963a0694f64ac10fa2a800df4dfad321ce81b4c963a0661cc8241085d81a41a87c001a7b4c763a043d31db64ac12a100dd8ddcde0db8de8dec4e403b2e8c10eba658041b401950cc1987643904d0bc0e200a87630429d906010e40a87548043c03c83d0416240591529d8e8116a17013a0e7fec9329044d04d84c84fc036e32b36437113d266cba5439044e9d5258ec107107d00c963505d52486c158295042015c036732436833e36b009875505f987543905f0e5061062063064181e81ec29d5060100a7542061d658ec1403ae9520107313100d80d84bf8cdcd9018c3841903fae9e010eba7480418c19002a1d0810eb7548061d2486c10640eb7418042c772590e410a96418049074321806dd324ec1874963b07724c8241066546321a05058c828107541080400054323066150ca41cb85329043ae15201b7c854a043c77214ca4100ca4ca8b9cc80cb4be01b61ea596810eba878072ea18a41cbad98b072ea14a410edcb78042a14c6010a8543804021d4dc10087547042a83e1200ba761041feddb24ac100eba740772484241875921b043add4601b7c965a04700764240772590a41875964b042a590e0107543180429802f12f20e9b76c94b042a82c04802c42a58c6012bedc963290402ed2ee2ab2ef2e52f12f20b00ba765804029d95010a753180429d50e019875329061d650ec10a532180429828a1d7252c1ba7c94b042883b721e0100a74340429d0c6010b406b431930b041d3650c42410b40680a70a864380428b21b652c100af0af49ed90092105061da482c1876921b0430680ac0eba51805e0ad1c02b72b92bc64029d88c12f2dcba62904af43b72e2012ba5c03aea1016002b22b32b42aa2b62b707500a876104c69d828151a760a0429d842010ba86580560eb510806186482c132d7218681341f8f07c06f071fdc962907f724ca41bac963a061db24ec1631920b042cc02a42a52622a627b2a9cba920904024c81c1876a92b04aa4afcaf4032ea141cba7629072e1d8a410ea7658043ae1d6012c1bc03ae9501743ad4c601) (cond (Nat.blt j 3) 0x11fa33856053b3361fcca7d96b055814e616a50e811b85600703325eb061525da643290590e482c1b5ca64a077298ca4175a631a061698c6815ed0b851080769d0ca41517430a0405ac5ad56a5ae5b05b15b45ea1e92a85b72243715e900c8752043b71d60124cf8010c40c1007643004bae619042415bf0caf08e0b90dff1db652c13b30169569969d6a56a8c9c7b894af7e192482c15e3317640a053a405a25a35605a45a65a70a94318056dad721d281b5c964a04de402590dc12be1ad2bb2b31e7a76d94b0529c82f91c7a16c06015f15f54e95f95d16816848e09d89fe1f2596812b52b423b3752b95a90693aa00dc76107fb5d8a4148ae4ad8ab8b90627514d9b7218ca4112f5aa2a99864329041d90c60100781688bc449d1fc057457553356c5783372e82d684ae0498fed92109051f49ec3b5d46010bc00db75006146482c10ba851806a36596810acfeda629046c6d7699281643a92b04013fda86329046b429c056856956c2fc431920b05d6190e814702aab76d92b055c83f0cc8056456556653b53c5691b812b1a713826112d2e45a20ba8718061e58c681089bc9c09c4bd8007eed9642907b650824136f014f94fd5814d54d958d48c01d8c901086321804cf8cfc318c86010064321040190c8c12fa4e000b65310498c02590901768642a0402990d0100b643404bd002d50d0132a32c00c964506e5b252c1ba6c94b04ca80325948100b9652043ee996010edc65804032d958100dcb6104317e0f106bed943290405284e652a52dfedb63904316156523c567149905f499e1db64ec13805255264e35274e44fd52952a2e8489e45d4889597aebe62c1ba8c94b06ebf6628117a2211771780feb658048ae1f659681b6eda4a04723f0a84318048ee610c824123206513806753a22575a431a07f6484241a43d92b0404b7984310904a76a843a06db610e8132222bbaed87a0404f64eca86c94b0402a19141071487c47f0d168a86d93b04f472135505610c6a42c1f943109071b690e812005c02dd4481503b6d4601432a90b07e50c8241b5da43a07b6be52c1012f938403b6a54100d9645043b6a1e01225236a10ca412893004e34b84b94e64ba1240b5cb5d94b072db50ec1843a92b044cff650ca411ffd94320907fb50ca41758431a052d12e1458c8281ca6ed4b0530b7510806df299681012d52d91cd2dd2b12b52e11ad2e52e92b89e058d50d886c1543620b0458801d909811212341fd00a65260438c5b46ac5b802614dc100ba870042e9d52015801d94d81009763304aa05ec29831d5060117c00c765404e343fc03658d414a34e90a11fd864a93b04900cba77046983fb2de010edca78041f372a18a410b86418043b2a1e011724a0fd932090404781aab75c93b045a05b45a45bc04a04760f70721a817d011fd1d418c1931db64ec1064ed9643907b64c824116416a011e91ed1c11c51f91a00218c841447d82783b1f06c1750a206168edc4e01e45941a418818c1dc1901e819508c1981a819c047747847946e46f47b47c23a081ac5d03b07ad1c41b01bc1b81a41b50884079068076011d91dd1e11b91e88e43a03a45d43b4a1ea61a06b14e811c421631611b607407e011b46a3658c424117e748631a041b004741ee9764ac1875c92b04ebc6b81bb21b64ac10eeb4c863a04046d46e46f4714721694ad0b53770e500dc923042d45c6dd324ac1282dd8c60107974a863a048d8046a427460 0x101c85bd9bddc89c91be03811b0389a8861c4a99c99b49b1bf329f592c15386fc0ed53201bf5bfdbd1bd5c81c89bd82a0f0be46a00cb856042fd9fc38772ea5641dcba9690772e9da4100ca85205a8002a5940166912142566566b0065431048cd9ad0e1cc45857a5ab8552c0e46f40b4dca6429042e990e014605260e30e1dca7429058e41d406b17210e70ba7538042f1d6a50a8101bbdbc1791bc5b99a95bd1a98195684ff432590e01879643a055c95cd5d1780025cc8410f3410e9a9d6a9ae002a6148100a9830052fe16590e81831960b05a81d6c55dbdd6896cf25f552c1dc9754907550c42414ff01b91b95b99aedaf1b9d9e9ba59ed7ebfb190a4100ec9650446d5e9c5760ec9758058d96a54910c5482c14f84fa4fc4fb01b898a01855e7725d0a4101af9afdad1b81b894f17f4566e718ed8e61e590a81660332e990a41666a87d64b05ab98f006b96ba6bb6b06bc66f6be670197e97ed4e43b6e060153a325cf58ac15bc404d54965f590a81b87d64b05b997fc06b46b56b66ab66a6b966b0ab318620a04c739642a07fb590a4100dc643065f590e81b8c643a06e3b65e810eb83180406ab6ac6ad6a26a36ae6616b06625341e85fd0b55fe3ed0096321042c48671c96d42b04ed4ef05e02801a4eec2a5cc60157b07e4b8dc9732904aa5184d6627b25bb52c173a942a06ebb25e815ea01a8d9ed8d83a41f42e1d0e014275fe3f0148bc18ad7258e812a30796af623073da8742905abcc5d082814b501a819d5a8cec11963d42b041d5ae02954009642107fb5082415145908281319420a06a1f50ec10ea85a931a057e4067667767863566d66e67b0087620040261884100a86230402a1c8c14f95e307c3a01af00dc94704ecd03a4fd96329047f6a1f25ac10076312049917c4ab86c42b072e1882415ff0b20603f10b40643ba517620a05a982f41ceea7b52c1859421a07fb50c2410ed98580661f50ec10199d8f19a98f8ec883b16630ba6318043b2996010b2019899918858e599d8ed89e1ea58e8153444032ea1c13ad00cb854043fb2e2015e1dcba90904a8372ea5241dcb96290772e9ca41862a90b057861aa50a8185b963a04e063d942109057b95f11b8b753a92b07729cca41fd96429043b29d601630018c57c072335b3da86209076a1d9241187b87c42b0578771084241339076421804062b5e3157c8cdcc5d88281582e1cc601461cb87649058dc06275ff62a06d5ba5b25a35ab0189989d7918a17f57f96f18a98acfa401d94981008762304025d88c1987620907661d8a41f987629061da4cac1876942b061da54ac1dc9762904021949814a2cba9329072ea50a41cba9529055a55a82a594e010a96548054c5882c14e32a01615e50a95438042dcfc02c535ee5ef13063436836430ea0c884c4cda1aa50e8111c2352ed37357657542b236dca762905d62c33f57db8ca75a0405f15ae5e862e12e28ca87a07c002dd95011822f92ff2fb2fa017c17957cd79c5a0bb45a45a87945ac2e190e0116cda86429057a8ff3f6508241017b1788bf0780bf4784bd0ba405ea069085431804bdcea0662607f00ba87204bd06fcff02190c601006431206e1b252c11ba0178c8955ad5941b95b4fe005e25e45b95ba5e7fed9549048dbfb650a4100dc953048e06cc588037250c100c965004eb88bcaf0ca86f43b6dd6010b14fb33fb8c965a055982e150e017c2e1d4601389a72a1d8a41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x6dd718ec175a963a04c15ff82cc182f7ed4654a927c7fb0b70ea0abb8c754a054a371d4ca41ebfdc7a0400618867a547f3b20e97e46b562d5318ec17ad85ba74a04182d22ad974329051886c03fae160102e9fb5ac11340b5065001838060e4183a060bc183b7ee060f5fbc1b81bc2b5dc83882fdab91f9ef43eea12017233aaba7fd6b041cff58c4241001834060d5ca41836060ac18377ea060e4182d7eb6b900ca96305ae5ae9aedaf04eb2e98ca410e1096431804259086014a307a06e1a9595f9fac281ff038c598285894189cd83ae146010a228025d0c41cba943904700a9740041882841c93c06992a9bfee9f18ec16e26fbdc975390505cc82816f5085410805eb40060a910c04f10745bb76d0018260609dff1ff41828060a93c81d10dc974390421d04201006532705fc81d9bf5ad8f4b97775e1fec632905bc421d506016e50065313044f952588681415320a04899bac3b25520142501fc9ff9ced9e81dc5ac03718cc1c64d63b0725f58ec10ae27835d258868119cf8195d0e58ac1974d63b041a45a6e1318ec10feb8480407f37f523a1ea0777702e1ce58ac1874a63b046a92ee16588681432960b0498145cc828101fb1fb5fb9f8dfbde89fc5e8c2a5d06010ed974805f6f67240edb8480437661e176776e987d63b05db8688ee407e77e87e97be7ea77d7ec77eb87d63b05ae5d0e097d653a041bc7c58ed7f5daa5d758ec16b001f8df91e85f95ee9f99de5fa1de8289cb001d0c4811b96e900974350467216a172297d652a0725f58ac1673b4c973a05ba9ccd0f46975d62b05aa407bc7bd77a7be7b37bf7727e17737773216a5d28184a973a047cce061543762b04f39a959b7725d4a4172d01eddee1dd5ab1ee5eb9ebdee9db5ef1db819d1dd3901d4c86014e507c381c01c41cc1d37194ca4107c879653a05dd5a9c21d0c601749653a0496f20b10eba8480402a610816b6849653a043ae10601084321806e325d281437652a044941cc4901ac07aa7ab7687ac7a17a27607af7611d9a99881a448c07aa7a07a17ac73a7002e1c481879652a053d58edb9d8982dd48601fed632907fb594a410feb71806dfb65681ba9d65b06a1f596c1987d65b0655358ec13e30ed98480546a30b874180402e1d1010b84318042e10420184a953a0505d88281953d62b05adc077577677776c76d77872b77a72c004321404010c41417aa6a0751b57e17e57e97f01e81a61e588681875962b051f92f83b650e01120dc431090487200ee0eb8718042ce1d258ac14bb77e6ad4d20bdba9c65b06ea7592c187a954a05e9550a582c11610eb01da1da5c99da9c9dcfddadbf9db5bfee1f256c1b87c65b06e1f10ec100dc955040371944163621dd02c82f0c5d94281317520a04c5d502815ec620237195024167f0765428057f3550842415f90775f85f701cf5be9cd01d508601dc6542905be9bec1eda9371948241749652a04073773873972e73b73c15b863942b061b590e8113d00d9647045891d8073473572a72b7367384e79643109077190c641006432507590c4241ba9c64b05cff25f592c13cd5b25b35b4cba6209050c6582c17665fe1c0261cdc15e2731960b041896f44859f834776e407e17400b85340588d8fd7c18f01a558d58806fe6675a566866d071baed97a0407285bf62c6bf7330c291a8da841b1aa5a9dac214e98ac101c8dbe9c999a99b58a1992e1fb5ac16620775e056101c85c919d21ea592816e407f6b3 0x154196a3a43e10ac38ed4fa7e590ca413b500a86420403e61941c7da64a056cc300193a064f01931064fccd5057d6376ba065e00064e4193a064ec193c064f4193e0a76218042dd88601ba7c96b04187c201974064f98ceea325ac1573065c819712c193e00dba77069f658e81064f823fb3bd06595394ef0183d57e6af001932064cc19363bd36eb76d94b055f3fb650e413711fb6f1063fc0064bc19300609019310649819342300752e12efcbeda8a0418b0062c43b2dd601263cb7d96b043b72d6010ced818b3062acccc3fcb8c2e5bb0df418fa13f632940b0403f1063ecdd4ddcde0437b13d2bf873a62b077298824100192937785a621a05a8729b64ac1060b8006491fe01925063e81926064a1ea5ea9eb08a867ae0f30f4670243f9ae0183a27336b2fb1f626a064f84cc18a51361372393751350019220649018f9064941927063ecdec0190c9c106600ba96304032a59417a57a622600da96305ea6a7b71a81fedb96904aa55bd9a403b6594177f17726b122ba9d63b046c02a4c860156f5744818e916d578576b84c93b044eed3260e81060b04bc8c1fdc9061f1cc9db5fc9fc4187d060d418a3a54c63b041878060f9dbaa1f58ec1dca87690432a106010eca84805f9506188281eca620905f8818317650018ef063c1f9018f10639818e7063c818a5063d018a67bb0f0008754204186b4edb87d93b05f81e94591efde845b42a54860130cbad3254e81539621a05c89cb418a20eea85d63b045c54b9fbc4e80063a018e90629818ea062fc18eb061f818ed061fc3cc4f84f6eb25d2817f377b16416e0ba4318044b96e550e18ac1060e859610e58ac143a952a05ebdc99389eac02a61001fed952905be54994c6582c1a8d953a05efc8b4c61482817ffa85d62b040062f018be062cc18b4062fc18e1060b4182f2335312612e35325354b0a87d96b04b8c1ad4d9ab09b54b54b98a0cec183e061b8c84c941837060e058018607f9061844123063c0cf4182a33e0626394ff63706191d298c681a64d93b04ca0c9c0062e018ba062a14dc18645354b9854c93b06d329ce81060e03b6d520172b722060d93e721f65ac1731a90b04321cc601873a92b042dcc86010a800b7531058caa42c1f96320906d7698e81edaf96b040062a818ab062b018a10628818ad062b818af0628c18a406294f9803b6e54100d986104037259c172b13300432100522675f31ab2690ecb8480418282694e8dcba939049a46a86ac6b06b402ea1081060ac6b5fd4ab5fd95f5efccb9fddfe0029d48414ac3527ec2018720f6060b93a212e9ce8184ba53a048c50b55531a90b04187d23b6b70c1824754a93b041dc9b49ac6b01d92f80062801f8fc062691c285d298868107a00187d061c818a0061d1ac1d0ea4ac1060910e4acc3895b4fb769d4ca41dca752905ac03b29d2012a3061d4187401584391aac5dc0061d41876061dc186c061b41878061e81889fdfa15bc7b09f045600e30b41766aa3202b1d98764905ff09b56988b89f0af1fc89b0922c873942b04b9429c0061d4bae1d2a4ec13002ea1d817ed0f500b875205fb5eb1fd1eb5fd422672222663fc060cd1c09060fc0061b818700619418730619c8b96847fc03658cc1d963209047f83a06060f1fe1fb83b2a1601174da873290418680620fec85805aff21fb5ac12e9002bd9f0187c2e90018660619c1868060f5ff0186b7fd7f900cb875054b95e0182c5bd22557747223c2717386241be67d1bf) (cond (Nat.blt j 7) 0x41a64068b9cbb661d8e41067976a1d8e41cb8763904fd918c19be7e1066ea164c86817a9067852b6ea7b4ec10679168a5934cac1fed3209040068dc1a38060cc6b80068d81a38068b41a3b068bc19fb7c4b0a068c8032e1541065f46c8fec02e15081161066ed52e58e81066fc1a223e41e9068c40068c81a34068a41a2a068d41a37068ac19f700cb98704fc9df86b523f40e0066d19d06b8cdcce0ce46bd3139066e0784cec19a343b43c1b1677066f41a20066976d950e415bd3e11e57631a7066943b2d96012313eb068b43b2596010ecb5480772d8ca4106191b8152d8c6811af2241ae3faa74c93b04fdd9a88880068a819e7068b09fc01d0c8c10074325041821062ec01d8c801007632704197a47e060e83001a24068941a260a44240b30eb001a23068901a25067e819fb0689819b9068a019ba0ec0076212041c81d0025d08414294a1590ac1974301a270ae0629443e276e0ecb85804f8c19a366332800ba8520469400688019f50688c19f7185d5c0edc9780419e7579c9743290729d0ca412326bf62e9f71ac10019f9067ec19f0067f8032e95c10ee067d0196063b320dcb87690449059c5f46b4fbc19ed3ee0019f6067dc19f8067e419fa067ec1a3439aa1ddd3e48f81a2b7ac143b1bcf72ea1a41d9873290419fd0b5d98620904fa80067c819f3067d019f7474473066e84060edec819b976a35ec0fa41ec2cc1a32cb8732907721cca417e37757b70019ef067c019f10679819f4066d01ac1f819b9c987329041cc2bc727220f9661f71ac17e0066e019ba0019ec067b418e1067b819e30668819f1066c419a3068060061ccbcc7dc7f0389ce43aa5d2012220ef202a1c860100a8744059ec2a93b08c4f8049819fe77f0eb98480696e61281b5c984a04182f987c62b0419af066c1ee019b20019e40679419e6066ec197a067a419bd066a4197b067a84ec0372a5410edc9480419ac0659650f18ac1065f019ad231227ca8432904fe499c8a1acc18ac17fd975329072e5d4a417f60eb97480419aa066a3f71d4a41fdc652904f9c3b71d20174c653a040066e019b9062b419ba066bc19b0066ec196e066f4197d065bd406395a8c89801d0c5015e65a21f66f7062ec021d518100875440401d0840100985410402dd50410a97218072ea55241009872704ae4a00a97660402a61981060d01835060d8ad3b2ea5a41009762104365886010e74ff060ec5e97f0281bdd2b4900dba910418340819af060b4183373e0a7344d580019aa066b419e62aea3192c135cf000669819a7066a0197d065f819a9066ac196bcb987690436a59601063dd5065f8197f00edcb6043b6e62010f261d8a413a1401a000668019a10668819a3066901a4c066f83aa1d6010669c942a4297b400a964404ff8673e3661f192c1c98432905cc51fea3b71a8100a8644040065ec197e6b6477066d51f019b9d984329040065dc1978065e4197c124cba76490419b6066c80065d41976065dc196c065e8197b00a8765043fcfff261d9241063ec3b726201166337733068065843a40065c41973065a019766f26be066bccd83f018f93fc001970065c419720659c1968065cc197500edc9407b661da415e37b75e773f5576193402a1d14126e1c18d6c0ccb2eb65ac14af0a942180418f31f23ac3f6cb8d94b0508032e1d60187ba64a0400659c1969064fd4ed3a9ad018fa3ad0db875804eb8cf84feda949056a418ed4a83f01ec20feee36992810ba0018ec2c00658819630659019660659c19a04b457f065a82a1d46010a8731805b858f4c00ba857043c4197b5b1 0x10629c1abc060a54bc1aed5a04705a206b804801ae43a05ac642930b05d24c8681517420a04ef21d24cac1001b3506cd81b3706bd01b2c06cb41b3806ce81afa064c48d0032e554100cba55044f08a402e59401069e93d9dd4abd0e40372e8c14397262392e106a93fb6ea6417a6dcb932905e903b6d96011e322357838c06acc329d52010cb754806df6596810edb74804b74ba63a05d2e94e81631a90b049e8aa4193f4f332b32574b631a05d2a48681b63d92b058a803240cb5418047001b2106bc54e83e8aa09c4b9402e9d0813c032dd1013032d0c6011b64f6213d50ee18a814e5001afc54b863a05d52e4ec154ba63a0552e9ce81cb8d96b054f09a89946bedd364ec10cb731806e1f65ac10cb7418043b6e1601854b93b04ba8decba4025880c1b73d92b0419f9001aee06bbc19e306bc01ae506bc41af306cb1cade801af61aecbae98b05fa81a7216b1e37ec3418e9201a60164759621a040258c941065c47c419e57b83670edba58041a28067ba8d63b04bcc2a0c86010688819f4064f81cc19eb2f8832960b04afc006b981ae706ba01abe06badced0f5cfdcf018b71b11b2761068901b2206bc48cc206ad81afb0638159c006b941ae606ba5d881aef070064efe618ca41062c6618c8241061bdcec1a2906c81c89c8dcb4aec19eda73d92b04006b841ae206b8c1ae406b941ae60bc06ac169819720baf98763905dbb70e8176ddb24ec1cba863907fb658e412dcd003724c4106b91cd1da81af8731fed93090618a4c2c14ae864932b042a190601649321a069f6592815376f5064accfc006ad01ab5066a41ab606aac1aac06adc1a6a06ae41a79069ac4c01aae06abc4c84cc4b0036e59c15ef0b017c17d0b21231250ab06a8cc9c190c86017614a706306bc04d1d901aba00a875404183200ea984041a3500a9756042a1506010a95418072e150e4100b8750045fc47701c032e55c11a0066e4ec772dd8e41281a78001aa906aa81aad775c98743907661d0e4113506b981ae217111ee41a75001aa506a981aa7069f01aaa76a0a8741804b064ac3069cc19f2e9d8e4106b8dd9c006a881aa306a901a7906a9c1a670fe061f83066c44c41a6c4b26150e41250ec2d41860065c5f434069b858818740b473727973b001aa006a841aa206a9418e91fa10243a06b819c41abc7b316b001aa006a841aa4d985439042ac82419bc001a7d069f81aa16fb065c037616b606af419bbd98632904ad41aa62f8200069f41aa01662717ae060e9eb40069e81a7b069f01a71069f41a30069fc1a3f0f6427067b4a901aa3064885f97bc192b66b0eb9858050cc8063883b261601bac985a0419b554a873a04abcbcaea3b5ac1c97ed6b05fe819ae0eb5418040069cc1a74069a41a77066841a3c954c63b04183006584f424068f84c818642a172726972b001a70069c41965069c81a67069a01a73068981a75069a41a350689c1a760fd063d1f2018f7063e0ddc18fa5e506485cf459879c19ba0ae074068e819f3068acb801a3c24b84a2b72e2060bc1960389bc9c81a3d0649018a8067943cb97329042cc193c279726062c89b49c09cc0069b81a6f069c01a65069c41a24069cc1a330689401d4c84108193926e0b02710b126b277001a6c069b41a6e0698c1a6f068881a71068c41a23067c725d50e41264064e098f2e5d0a412a0001a69069ac1a28069801a61069b01a6e069881a2e066ed1d019bc50b4c29c1a33067b01a242b9068d72a150e41a84c63b05ab658f70ac1cb96329041a2e068cbf7084241fdc6329054e019f7654c21b0403a1d5010e85418040068fc1a60069841a36))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x4df4025d01410097203041aba37a001c3983a642a060e9d0a8183a752a041c6406bec1a6c574001c32070cc1c34070a41c2a070d41be8070dc1be95ab0087312041ae95a006cc41ae5071896855dc1ba64e7ba7d64b04b981a3867106da19cea3650e81b5c943a041bb0070f01aa80c2a5d460106bd41a7056e069941a67069a41a68001c2f0075311045801bb606c98006de17001c29070a81c2b070801c21070b8025cc90106becde53fc021d4d8100874360402614c41cba9539054b83061e4187d7a77f800cb754041875065c19a01bb6399ac1bac1000708c1c2406fe41c250709c1b7507d06aac1c3d5364f5c643109040070801af5070881bbf06fdc1bf8070941aa7061d578148418793667f44ef5b206e88196d87a643a041ba25356651e98f50ac1a63d92b041bee00ed925041b26430fed210905ad59b4035084c16655b262202df298e812f3ca6d94b059a41c3842b2ee001b772b2727070c6df690e8172772f001bf406fd81beb06fb01bf706fe592f7061b49acce9fa01b655a6065841b7706e9d7b98f81ba52af63c06dc15cd3d585ec5a7317610a057a802588141123009610104196ffed9109061d2a4ac15713cc06dc0aad6dccf610aa42c187a942a042e1886012e1729ce8162cb86d94b041bf8068dd4e190a8106fe990aa42c1f9642090432108601c8da64a04cec006d981c2106dcb69cc424106fc6d729ce81001be475a621a04029d4d415ab2b932d06fb41b6006ec81b68a63d91b04006ef81bbf06ed01be232d36b064ed7959dc1bf8001bbc06ef41bbe06ecc1bbf06dc81be1060c767b71a8154b841b2e3eb069b50c93881a6600dc65304192746f2c1aa40098757043b8fad8845067cdc9ae3195281a7d654a043ae10e01068dc006ed41bb606edc1bac06ee01b6b06ee81b6c067c0252e52406f994941ae9526141aec068d8e9c006ed01bb506ed81bab06edc1b6a06ee41b6b06bf58c802a5cc81068843b69ce01a75d64b04006ec01bb106ec81ba706ecc1b6606ed41b674e00ba7518041beb06fb01b330e406aa81b3a096981af862d06bc01b6906da019fd06bf01bbd06cc419ff4f6001bae06ebc1bb006e941b6406ecc1b6552706bd16993f41a2c4fe0658a9f590e81001bad06eb81ba306e901baf06ec478c2a1d4a0106fa41be37e8060f41bb30a87538041a6f0be0629dd50c42412e922727f062a17ad7b59f877fefed960907fb6592412ad06be90ed0e5886814eb4f6068c41bb74f706f8c19ae4792200688c8f02a1086015e6842960b041be352606ba8006e8c1ba406e941b7a06dec1ba606ce41ba706ea01b3a7fc1fa726065d09b89bd7a02e950e0106bc01bbe06eac1bad58700986330434fa2623be61cca4106ef5fe0006dfc1ba006e8d5d82c10862940b07e618824106a9c1bbe7f526d06ee81b7c3d3fc006df01b7d06e80025d8c0120036a1c0106edc3b61d6017f1fed86290661fe5ac10b40d8631807e58c4241001b741c021d8dc123456a731940b05cc6482c10086205041bb1069e89829d364ac106db93c4006dbc18fa2fc06ad16bc2b41bad069e18a0006db41b6e06d941b71064c1facafadf658e812beb7d843a057dc2a10d9f8d6b01ba806ea98959f41a75065de18f64ac10ed865804006da01b6906da81b3f06db419290076436059c4cef250c424166406bb81ba4001b6506d981a3a06d9c1b3c06cf41b6806bec1b6a06cf81b2a06bf0b806b82c87dc03b725811f7fed97690403fb64c100fed950419aa00dca91040372e44100eca910489403725cc1fe987690489489839d8860113a1ab1ad06e06d847a0713606ca819ec1340ff06b8819e30a00aa06ae9588ae3fb6a4e415657b37e9 0x14c1c3e070fc1a26841920b040074cc1d34074d41cf2074ac1d36074dc1d3800dcb81056069ac19f2f987539041a6b4a3edbf98b0725364ec1450941a2e062c81a607747ba0cfec1d387bb06bf09b5ee020658819ec23a062881929063b54cc18ee064b019f4067d91d81835133001d2e074bc1d32073f81d637b8075800074b41d2e074bc1d25074c01d3106bc01aa17bf064b07ca8d96b0418a8a7c965a042e9d420117c875920b05d6188681070c8b001d28b5ca83a0440648019e3068cc1cf6074ec1cf8b5ca84a041b7d061b0186f7b6518320a041c2e14007389520c8681854921b06a0f64ac1060980073fc1d20074841cf7074881d23074901ae2067f08a41a731347b6a86d92b0418f4070a01a7a001cfd073f81cff073d41d21074881ae062d00b753404031d4d01062e4187e0689418e324fc4d888067e0894032dd081879421a041a6d063e1ce9ec2a1b652c174b863a05d6e19281067841a25067a80073d81cf7073b01cf8073e81c6836c5a422b06decfe4fedecc02a1c481066d15c03b69c60153e4fac65d63b041b3d4e85a7ba8c65b0428509819f1431432b7d953a040073bc1cf006f901cf1073981ce7073c81ca5073d01cf5065fcdf1b067a402a1d4c13ef06dcc1b7406cbc1b7506dd81b775f506de4fc803aa58c13f2009760304025d84c157a57b066ac19f8068e003b659c106db801d884015345654f03f03f1064fc1964492e419f8fed6439055f8d065981bbbba7c93b054d2a1f64ec1a87c93b041bb6c65d93b07fb594e41064a01c66578534ca7d65b061ea54e8106f9d4ca582c10d2d53a95955dc19ad543962b0419aa0018feb8ca74a052d55940072f01cbd072f81cb3071c81ce1071cd3b14cc48d4f55dc19216b4a6b871a0401d0c4015b2874a61b054814fd5800072e01cb9072e81caf072ec1c6e072f41c6f5ae0b7431760b0403250c0106ea41be352d56f5360719d8d5ab97ed5b55a81ce763857c56e001cb5072d81cb7071d01cac072b41cb8071ac1cba071b05c4df158dcb4dfcad001d88501073acc901be132606ee1ef42ea10e010681a13a9ba9cb5b059d818f56775b91a25ba5bc7e3070e81c246bd0709468c1c2007099ffc1927741a90b041c2606bacfdce98d9832dc86011be06ad907643ca6a772e3fe1e100a62050402e9cc8106ee0029900410edb73806dd364ac1feda40906df69928162bb7da42a04384367d001ca9071981cac06fb46cd88dba1149086a42c1feda429059e82c5ba802e9d48121d6e99281301abb0bc06afc0072901ca706dd4fcc4072f42b4dcdb9cc1800728c1ca60eda438041c29201b730075326041e81cba5a03707b156e242861ee90e8175ba43a0769be52c13340fcb758072ff6a281001c79071ec1c38071c41c7e0bd1c1aad060ddd52a4ac15a95670e76b95a53e6cbad94b059bc68dcee90a811a3da42109046919aa16e90e810ad070b01ab066006ab00071cc1cb000ba75005688036e9c011bd36556036457e32917e1a00c1bb717d1b05ed06dedac9caedf650e81019982b468216e9ce8106de01c26a64d92b041c7c001c6c071b41c2a071b81c63071bc1c22071c41c230640b006300cba7504bd802e9d94157233500ba8710418bb066d819fa063881aed062f838838cdbc036e9cc106eec38d2fffb69da41ba7d65b0539950073103054918f01bae6e353a06e981aff06ffc1ab3cba6409041ba6ba9d62b043b6e0e0106bf41c704ee1f18ac15ad1401d4844117506cac02e5d50106ce81be306cb41bea069fc1ab91c1be106cfea365ce81001c3d070f81c3f070d01bf3071881bf444021d4481007531005bb4606cec1af8318740a04c61c8281) (cond (Nat.blt j 11) 0x41aa12a56e063c6e406091eb80078ac1e2c078b41e220788c1e2e078bc1e3006fb9fbdcc8bec1b28075f8bf01b7f06a801e1fcee365928123f74cd00078a41e2a078ac1e20078841e2c076fc1e2e0778001d8c8410973218041aa5073e95e031cc86010073212053b93bdbf19c91d58901cb906d6b2061f41e3c074c8021d0d0100b7434041d2707790192c065c09e21e550e8106af91cdcb0b065804b81dab069dc1a7b062d418a806d8046f1a8d964a06df25928116e06bfc1afd001dff078801e21077dc1e220788c1e2406f88467a124875942b041b38062e4183f2b906d8849c1841b7233206bec18fc47c4f475a843a0418622b1001dfc077f41dfe077cc1df4078801e2106efc197f4f27e0068fdf84bb01af94b1064b4036ea1c106dbc5a42ea14e017277818b166559b0b4060ec8c48c86b81d24066d018b4076b8d943a040077e01df9077e81db7077bc1df0077ec1dfc077f41bbb06100feda5046c41d78072892ccaf81a3b0610621b0064a01d6a4ff2e8063065a41a6c069b41901b350a90650699c36a10e01073c818ad841a90b04c065e13af2eb64ec14a96002e90c0106fe58f818a72433c2c41b4c501cc183417d345b85bdae4e0085421041b94066b01cfc001df40629c1ba54aecbda64a05ee3fa9882410cb8438043b2d0e01222cb8ea6b040077b01af80dae80077ac182f0ef1f606c901924063f00077ac1dec077b92fda47e06fbdbd8187d38d6340ef1429e614c4241241a0182917253ba42a0458ee3690e810621419a0073c00077a0bbc7e819bb7f97ae7ad864a92b0418257f006fd11ec1907dd4ee10a81001de20778c1dba077941de606e941f0281d72e1281742a214e50ac1b84d92b04321886017ff070c41b221f71f6001dbe076fc1de206bdc5852b859c0060841fedf698e81758631a04ad00076e41dba076ec1db0076c41dbc076f41dbe06df14d09d41a7506e00edca4045c81d390718d1d09fc19fc00dcba10403729cc116f7e1074a51b12f8a9c032a1c010649c1a2a7f6068ac3b6e1e0106bc81a2d7f7b8d965a07236596810629018a70640688819fa0da87480418680734929f2df64ec146513a06ed93ac1864feda4390403729841181a6b075f8e9c19790c186447475ca64a04182401f9dfa321b692c10c86318040076841ab827e27f2a020acc19c1a01b41a7db84d93b041a730cb8418041b09fe0c6a42c12a04f90cb8318055218c681069d41bfd071b83d92b041cad001da51b7065e0aa1da89f13b9eb93dc32d4c601001da2075e01da3065d019230edcb38041a7e5fa00b753604032d4c41b7c963a041aadb7c863a04cbc182620192d074748621a0418af062c06065d01975548621a04197600c8542055f03b7152014ea4ebc5da63a053b00075d81a3206a881d65076a8182b438060a93ac0075d41d76074cc1822071f81a7c068eca9418be065b41825068c41aa100c8512041d630c54318043b7146010609d0d3176992814e6001d6f075c01d710759c1d73075d01b32feda8690419e606b8be61d4a41069a97a118c18f0001d6c075b41d6e0758c1d64075c01d7106cbc18aa07806fcc19e16e3072f4036e58c106791ff819e1073d21ee5968106ced0d5fc02a14860100ba850041aa6581ae906ad432e196010cb874804032e1d010cb87180432e14e010cb854804036ea0013f6fedb869040261d1410677a017677a4a71432dd46012340bc235069b460085431041a315a806ed41a2806e9c1c6674ba83a05a741a2d071989001d3c073e81d3e501a63b86d92b0418600001d50d8122d008743305d6e98e8175ba83a041bad139 0x186a932a06db68ca8124184007ca01f2907b981f2a07b9c1eff07c801f2b07cb01f2d073ac1b7a5fe0709c1c7506362b06e843801a2907606aac1e79070881cf9067e819ae079f01dc1e10fc19fd07199e8c2e9486010790780087525046e8385d618ca81759432a0661c84241064a81b79dc9321907e4c84241c86d93b047cb21364ec12419aa0a6431806ddb212c1067b979c1baa0748c4079f81b75541c81b6d76da32a0520ed7658052001efa07bec1eb807bf01ef207bf81eff072f41ea3068e29b60ca81068a4d071b41a25101c2e76a832a04007bdc1ef807be41eef07be81efb07bf01cba06e98c071ac1b67ba8c93b041b6e75a832a041f321c1bb207ca81f27b5c764a0619364ec1065e8eac776d832a069f60ca815ba078b6e9f65ac1001a6206eb81b7006ec29760ca81067ebb63e4ec1001eed07aac19fca86f93b041a64068a7b7ea1e8107bf01e6bedaf93b041efe781ba675da32a043b5d5201001ee607b9c1ea407ba01ea507af41ebe07ba41e7c07ba81eeb079f41b3b32c42b3605ec06390026188c1078e0ca58868139ad138c02188481075b87f13e81e74060d01ee977e7b6078a81d7632a7312210768c1d94ca01731f53210905ad9bddcdbb67d4ec1ed6f53b041a7e417650a041929f58ca8176506c8a129c8681001ebb07af01ebd07ac81ebe079c41ee0064cc19c018c84410063213040190c4c1141b2d3fd5be062d81e2b879632a052d81eee7be079a41e68079d01c2487edc5a05dc7fb595241773001eb407ad41eb6079cc1eab07ab01eb707ae01eb9071dd6dc5a81b01b83658c601078901bad16a0789c0194c44106100986370419ba9832109042068cd698e801bad3a1070903f44001eb0079b9ca81aaf758432a041be864007abc1e6c07a901eb007ac81871061c9588c86a42c1066f41cb2061a402a189c1821a90b04c0b4208d002e90d014c02e8c8814cd062db2f650e810afea6f43b0450ecb3280432e0ca010b9001e6206f941ee41818b11c80b863280493acb8d932a0432e08601001e3e066f41e281c1be107b802a50ca01321940b07d0c84241a8d932a07b67d0ec1001e7b078e01e7e223a6d943a042e90ca019432109040079d41e76078cc1e77079b01e6d079e01e79079e81c3872206630183906ae0183a77b77c36500dcba5072eb65ec106dc019a477d07794187d077981b6d06e84d901ba8067941be70620779c1ae80098647042fc0261cd4106ff41aea06994598197a0bf0ca843804506de82d0df001d94c416ba078f819260ab12d0a8077f431d4c601068d83b71ce01076066ac1df6072001e6d6e706f062b59066ab2f6a1e810a2377001e6a079ac1e6c078a41e61079881e6d078801e6e079bc1c2d078841abc560061954cd4d11a41ea1075dc1d6e065cd856d06b8c365946010d965380419eb0d96438041b61070e14c818ed076eddc818ac37e06e95b89a0fb875932b041a661d50a4106aec18a6b76d93b041e3370606ee01ab406e9eea3652c106aec30698ddcc1c7f75a842a041e72071ac1c6000021d4d410642f3079f400798018f6ba8d96b04d06fa81da42c197c076fc70da6438042068f41b76063e01e6b06e841e6a014c5902c1071de192a42c1273758642a040feda649056b5ce990a8100a8643049bc18f0071c41a35001e2c0639c4f5b063bc1b41a34001e33078d01e35078ac1e36077a41e3806aa09e4ab0de0ab54e5b8c19a807391d9c594b0ba8738053cd1a5aa5bc9ab09e614a582c1073945843a40078c01e31078c81e27078a01e33077981e350779c18f872106f908c1c89bfc1c2c162201e61060bc3b71920106cf01e666f5074f01e67074cdbd01df0064e1b90197c060f02dd50e0106d9b257592c1ba7c95b04197e0948819af)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x1072d41a3b6e34ac07cbc1c306ac070c49b49c41c34070ac1c230da8738048a89c41a60075989f089c1cf822822928706cf41ce46b066f36407781bd41a6e22c1802a18d41069c02e829c1ca82730a8670079d01860832a90b04206cc41ae752706bec02e20c86418041ca707298007ed81a7a22a22d071c8ccc1fa5069ac007ed41fb607edc19f91716a407e8c1a3f1ac069ac9841c3b4e64e016a0709daa8306ebc1bae06f8c1dae070cc1b67b4c853a041b651ec23a06ecc1bb0073b1edc007ecc1fb5071bc8f8a941ae806d901ae72ab001f6f07ecc1fb40cb7658059e859819ab6a6001faf07ec01fb107db81fa707ec81fb307ed01d72298f002a61841074881fb700a8652042a19460107bfd3801ca907cd41f20070858a9a881c2506cbc19a7068c819f10609d9d59d81cea16767767b070885a41f7b0c02194d81075e13a41a341e427e06eac1c68073901ba606e941afe7af06da41ba806da81c706f2071c8ebc1ab1001fab07da402190d410c1c6675a864a049ecfe81b3a072c01a36001f7f06e881afa06ed81b6506cfc1b66001fa607d901fa807df41fab073d8c066e0500dc937041bfb6ad722ba9c63b059e803718c4106c993a1aa41e347ff001fa207e901f7907e9c2281a670cad05e819bd4f106b8072ab67806b98196706888007e841fa207e8c1f7807de41fa507e990841ab1078a41abf071ec007e801fa107e881f7707de01fa307e94806994ac85e01abe00da86505b9c446d67500cb7550402e9d5c1062901c7a07bbc19a707bc05b01b3f07bc41bf2074a48fc1a3063207b8d2a46901b7c2fb2321b626513113006d94007df41f7e07dd01f7f07e841aff065dc1bf13e23f56a257b060ac182c7ac7f35b3068e98f4f8dfd8ab0183c078c08d05b0007dec1f7c07df41f7307df81fa000b87530480087633041a3e2ab17106adc4099bc19745785b07f3078b5fd0182917c06fb819ba06fc81a2c2a26656641a0066d09b46c81fa706de41cb2001f7807de41f7a07dbc1f7007dec1f7c07df41d3b061fd1a01c7507bac5f81bed068ac1b6c17f00cb750046c04a81c3727923123323d23a001bec00d973404025cc8c1001f7307dd01f7507da81f6b07ddc1f78074d802194d013f2074fddd01dfa0789c1c6c7ed06ac04b41aa206fa0007dc41f7207dcc1f3007da01f6907dd01f7507dd81f36074d02e02e4010c8541069064d1bb41935061d818774600fd0fe071b439419f0061e81ee207b8c1c6a072891841ae2073902ea1ca0166007b8c1be4064d42fc6f01b4be41b63624069883806f40372e1c16a90cb5218041d73064a91801e690e30e4341ef606aae9b650a81067fc9d41b6b0669c27e712706806f881a7c001f2a081a7b48650007db4198b0c75218044ca6d93b05ac02e9906011bb5c182d001f254ad00ed935050864c2c1ed3210904e060a69934cac12e0001f201f31b30f72b2501aba1070e046b2200e2548632a06e368ca81241dcae9f2818252caf4007cfc1efd0668c32dd4a01b7da32a043dc1d1c001efa07cf88d93210905185a932a04db81b38463854932b042e6e3690a812b2086421805ff192a4ca812b3001f3407cd41ef307cb01f3707ce01cf7b86d93b047b4da01ab123ecb8d93b04900642110517f706954b832a06d768ca8167b001eed07cc419690b64318041c71cb6da4b045bc32d88601 0x4e8818b5062d018e20a0d019250619418ba0a0d803719541062d418ba07653180418b7062eb714c4241062ec18bd6ad064bc28340649daac19e0b97c53b0400a19428660a19c283c0a0f428680a1a81ba345bd1efca077e81d39074e01938075f81ae5078950e594a8107be04077959c1cc01d606be072dc1d63075dc1b670647403f724410639c181e8019b1fc962090400a18828630a0e028390a1902866069ec1aff0708c1d3c230071801c39063c01b82822078ec18ae07007ba01a6a06a071c03075ac032dd141075cc2824060069b01f2e070f9c07dfc1c6e0028610a0d828640a0e01bb9074f81bba06eef2e3596c1ca8d65b041fe806ef01a690a0ec283a00283d0a0f828330a0d0283f0a18428350749c18b0072ec6069d81afa06ff81c01c34063ac1c81d293b907b8c1be97f1067b41d6f0086312041a7262e07594cc41f3b06ed81bb70a0e41cef06eeaa1324ec1a8c965a0772a0ca4107d841c3707ac4b801d290028370a0e028390a0bc283a0a0f01db8663723074cc1caa72d074d81d6a068d1d84b073dc1d2463600d98350418a1073ed9b4c062c01eea0028350a0d828370a0b42838c9876190661f196c1c98752907261d4e41369061f19a018ab11adc3aa1d20107fc56ab1950ca41073e800a0bc2826061e818f6061ec18ee6ef00282d0a0b8282f0a09428300a0c81e767a7068a01d6062c073b41bfe664061e018a707b845073e018a1073e81bef073c83d9875290418ae0c18a95b8073c0b063d01878063b018796ed00282c0a0b428230a0c018af0a1ac187d073bc18772829d486010758418ba068d81ff10028290a0a8282b0a08028210a0b0282e076f818fc06aa41de927f661da410660ed98380418ab0098313043069801ae406fa01d211f5062d53061cc1ead07fb41a2f068c81ef407093f654ca4107d901c3300282607fec1ffc0a0a41b220a1901b27008432304187576006efc186f07aa81d7b07fa8ccc1a2e068bd5d81d3a0748c1bffba7c65b041ce6073941be2073d01bff0028210a088282307fe01fb70a098d06bfc1b24cb843290418381c1ea773d2e207c9018a40ec984806eb261281061b01835062817dc187562b07cf96adafc03ae9101d973109043ad0c601060f8007fec1ffc07fc81ffd07ffc02a595010688c1a2407db01865d654329041fbf328061e81a24073e0283807b981d2fdb85329041c201ec073b41cbaebfd98a04007fd81ff707fb01fed07fe01ffa068bc1ab306edc1cf01e406fd018a4879521a041ce1ebafd9b041860da85329041fb9067ec1c2106fe419fe07b801f7d06fec1bf70708c1c22001ff2072b81cfe07f841e26001ff007fc41ff207f9c1fe807fd41a7b068ac1a2c7e053f67ecba8649041be5079e19f81ce9068a41aad06f9c4068b01daf001fee07fbc1fac07fc01fe507f981ff107fc81ff307f9d1b94c81b81e7607d8019f9073a01b2c06a941a2806ab002ea1d01073a01fbc072f01be5879431a061e4c868136807ed41b3fc9876390419f11419e54b0101a75068954e4d0076546041da9b75c94b041af606d8c1b6707f98007fa01fe907ef81fec07f80906abc1fb7072901cb806da01b61073981b6206d8c3101b6506d981cb707f941b67001fa407fa01fbd07fac1fbf5ef6bc07f881f2edcb86390772a18e4106d8c1fe2fd93109041b6375a931a041b2a0e7510804039d95010f6a190e412ea06cf41cb0072bc0069a54b5dbb6528106c84007ef01fbd07ef81fb307ed01fbf07dc81fe007f841fb507e841d7f66e47966f47a47b47c078951f51f91fc036e5cc147f4a012106b736348901f3c079999dd2881bff22507cb419e5067981f2e) (cond (Nat.blt j 15) 0x1241e6506ebc1cb32e00650a2c8193e0a194196c9875209045073c11c8ad818f2da86409041c7c738642a041dbb081dfb2aa07c901f2a001ce82e0073f01a2e0028ed078941dac078981c790c18a106e8c1ce2071e820fc0739c1ce6073a418f0018e81ba607aac1b280028eb076e41ce40769c1df70fa0a2e81ba5070941bf90028ea0a3ac28e00a38428ec0a3b849753109041da83c1f7d07dc01c750a4a01de50658c283a0a0ec1d757be2a306b8dec426bb07ae5ecc1ebb0a4901dee07af41df1075f01b3807ad000a3a028a607ad81d7f077e81dee076d41def070bc1c310028e70a3a028bd0a2f828e90a3ac1ce60eb75380402dd4c810ecb538041abe7ac6e26fa064f41f77064f819730b807da8292306bb41de906bbdeb828aa0028e20a38c28ba0a3942bc2c4fe8193d6f907dd8193c0028e10a388287f0a38c28b90a39028e50a3981ea406bcd476e134078d402a195010a86528042a194e010a86548042830078f8376c0ab0adc653109041927076f018c00a2ec28bc0a2f428b20a2cc28be0a3801f24060d46064981d7b077d7661d4e41062b828fa076ddec01db906ad41de4070f1e8c1deddc931090428a8076a00250c4c1636060cdb76e3e50ee081b63627077a000e7070e01da80028b70a2e028ae0a2ec0194c841077b819210c1dbf06bec1db4076c8193717594c42410a0fc00a2cc28b40a2d428720a2dc28b807a881e2b0a1e81de6076e81abf533077a801d4c481076c82c5dcf6614ca412f20a3c41dae0094213041db6075cc1d74076bc3adcc6010719cab41d7a076841dbf06a901dbb076f019e3076f81e630028ae0a2bc28b00a29428a60a2c428b3077f8195c5018283c1ae806db01c700e2076a49f41ca6879651a04193c36f42a063e828210096526041bb506ad4fe8b067801be9077b81e6d07798287b063dc1b63102873068901b7b076e01dbf06ae01b6b07de81ebc072d41a32079981a630689d4ea50a81baec95a041fe90028ab0a28028a10a2b828a2076cc1aef37f070901fa5070941ef3081c36068e81bc28a707ea41c280720028a90a2a8287f0a2b428a106d9c30709c28a6069dbf659024107adc9b41abd0a0c8ba000a1f81baa3258e81dca86490772a10a412aa07e8d2ec1ef607ae400a29028790a1e828a70a1ec1e36065c428690a1fc1daca8c964a041bfc07080287f0028a00a28428a20a1e028a30a295db17901d7c0b206d941a7d076cd9fc28b707581adc28b8063ac18fa0a1841f3406fb440b0078d12801972076e028672261f592c1064b81f828bf3ac0eba7180400a1f8287f0a1d028a00a288207fc0192d07c8c1f26070066c4eb5cf8cd4193d26d00287e0a1cc28740a2841f230a18c1aa6076a81aa8063a01da83ac4b4075f000a1ec287c0a0e4287d0a1c828730a1f9ca8286506806906a06b067075d8ecc18e60a0edacb2614ca4100c65450418f347906c6ff0ea8538043aa1ce01a8b965a0661f10ec1066a41927b96dc4b0400a1cc28740a0c41f680a1d428320a1a8286b0a1d828290a1dc28780a0e0282a0a1e41d6d07bdc1ef907ad01efa07bec1efc065e81efd3a83a90098613041a7047106f9c1f23075fdda0ef0ea80218840107d901f7e6e10a9821805f9dbfc283a783aea06010a0ec193400a9812044f8287f98c641a0419bc00dc6450419e506980192bb97c42b041f2e07c90283800286a0a1ac282807cfc286c0a18428620a1b428200a1bc282f0a085f941f41b2f07b07a075e460a1c01d6407bb81eab07bc41ef207bcc197107bd0e801a68063e418fa074a81db7 0x1547632a043b82d1cfc03f60d412e40a4a440a7c2ebfb22810a89721bb4ec100287b2bf62c1a7c932a041bbe0029ef0a6b429f10ab07adc39c2b41b3306a0b00a7fc1c03f26160106c07f80ada96e592810a542180400a7a829eb0a7b029a90a78829ed061f03b724e017ed061e029e400c96310725c842410619dff818b02c394c0e43d0a7edc6a07abf662810fea7580400a78c29e40a79429a20a6e829bb0a79829790a7a029a8060fc0261d4c1079f889c29bc0a6f4186006184183a073f83b8ca4ca82a8f0097637042869074e65cc842410a4c8a9c2a1cca010a4ccde8f1b67f62c186e0a6a7261d5241987c32b045a41eb80bbfc321090710c84241b96dc3b0661f70ec1d96fc3b042f029a12858dce2e7b70e81079e91be16e4ca811e107ab000a6d429b60a6dc29ba07ff8192f681f361000a6d029b50a6dc296a2fe769631a05fa93ac00a6c829b30a6d029710a6a429aa0a6d429b60a6dc29ab0a5dc283a074a829240a4949e48b8292636d0b00075212046a01a2cb96c32b05f9c2979a7b965a044e919ee170cac121e841f7f07ae0187a2a807ab41d29077e41eab986d43b0469a61f4cac1d987549042b829a90a40af6dcba9724ca8100a8542043b2952010029a70a6a029a90a598297f0a6a829ab0a6b01f6a96c932a0418c1903b81fc1942a725bf4ec1067879432a06ebf26281baec98a043ac3ee9c601079912bbae7f4ec1ebfc98a043ae19601079d21ae4ca812660a6986bc1bb8079981eaa0630698c9b400a5f0297d0a5f8293b0a5cc29740a5fc29a00a6841f3f07bc01c3a074f81d60079dcdac1bb60f0068ac1c3b0a4f4cb01d740a3c02823073d0bb498c2ea0ca01336172067d8d07aa06619079901d1a07e6dc742190ca0196c432a0469c9c1dec4fd3b041d7f5adb86ec4b0400a5d829780a4d4296d0a5b829790a5ec296f76907a811b01e75073c41cf2063cc9b56acad372e192410a0a0021d90c1157302972073cea324ca81ca8d32b07b27f4ec106a0029720a4bc29670a5d429690732f5105073bc296e0029710a4b829660a59c29720a5d029680076541049761079e01bb4464079b41ce90a1a81cea063ac8d89941d6d2ac2370a0841a3423e078e01cab06ce44441c4bcf2a350ec1d96f43b041ceb0a5a800a5b429620a5c02964009643107f6590e41fec9439042966a8c942a041ce60029670a494293d0a5a65b18ca81c96d32b0725b50ec173fb4c864106500fd93506ea7f4ec1c96ed3b041d90ca0106216c0fec988041e2606207593b1bf4ec1879641a06e3b1968122a0a0d81a20222223074e400a4e4293a0a3dc293b0a3e029300a4c4293c0a3bc293e0a4c828fe0a3c0293f078cc1fbd060e8192707efc1f7a07f841fe2069801fe346e321960b051b8a881e6507a94c85d82c10ed9328051b828e80a9732805e9428e62a0067c15f101b14d4243b89d03bf54c84241789d2ea714ec1c97d53b0419f40a3bc19a1065a019690669c01d0844197d632a042e10860127184a932a04286e065f800a4b828eb0a3b029240a494d391ad00a1b510a3e5207c8819f00a3bbfb194e414c1a6b0a1d920ec974805dbf25f4cac1eb9fc6b07f4c84241c65fd3b0400a49c28e40a4a028e50a3f428fe0a4ac28eb72a0a3c25f18ca810a3c403718d41dc3210906e5f0cac1289877194c241c65d43b07f7194e41d4321090428eb075432805d8771950e41749632a0419be0a2f02865421530b0400a2e028f1c65321904c85502c1237066e771bd4ec10a2cc28e306595ce800a3d428f60a3dc28ec0a3b428f80a2ac28fa5402e1d44117b00b975105bd002ea54c1067f020a3e01da277f077b02801f7607ccc1f7907de81f7b42806bc019a1066881fa3076c81dff42a064f4b94196a0028f10a3c828f30a3a428f40a3d41eb4070bd07a0)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x47066cc5fed921906e9f64ac1a54d92b0428e20a39000ab902ae50a0b1353a761a0480a38800ab882ae30aa802aa10ab981ff7141f2b075c029ec0a0a910c761080460a0dc28e02000a9fed5324ac1075841fe63800aaf82abf0a9f42ae10ab881dac0b5430804292f0a9841f67075ac29e70a094c060a6976592810a8a828bb437610a054ea186810a0c000aae42aba0aaec2a780aaf02abd0aaf829ee074ec1f360096435042aa807588197b0b500dc861041e1cfc40668019a20abcc2ae206890ee01e69074e01f220759429e1874d93b0450a0c81d0c4201002ab40a9cc18b10a10543108041d61643921b04007e810d8c8681075e1db02aa00043102041f2c0a49400aab82aaf0aac02a6d0aa942aa60aac42a640aac82ab30a9ccfd4fd800c840c1374321910b04c86482c1321950b045cc024c84c13a9329651a07a4c84241329631a050ab24c842410e3077f72ea44241cba950904292900f96350429f63f100e96350402594d810e03f00a8802e003254d4107cdc036619410a9e41ba8063ec19630a7cc28b60fe9658042f8fb9cfc1ce10a1b829a70aafbfa484241075c4dd8036e50c17cf9040aae41eb807cb42aa307ff0e98196707de01ef30a8b81c42aa4065c42ab80a080021d89c106d37800c8765041d81a81cef073c000a9e02a7a0a8dc2a6f0a9ec2a7d07ca01925070a829ff066fa1daa46c1065881df00a7e835d8c601078b56b9383b5fe5ac17662dd698ca81ba6d93b0430a7d0eacfa0036e8cc13ab18eb01cb707e3800a9c42a730a8c02a740a9d829fa066e403698d4175a642a0768c842410a9fc30a885dec1fbb77d0658d1ec775ba32a041ca6762067c000a7a419fe0781000a9ac2a6d0a9b82a70076f97e81dc1cb01c29f4066cc333b0a9f0c961e990a81063fc29fb07edc29fd002a690a9ac2a6e0a5f8297d0c1fb60648418fe77685ba64a05ddc00a99c2a690a7e8193a0a7e0193b87a632a04193b2ff064f01cb4002a650a99c2a240a9a029e637d3ba00dca3304ca56d41939064e81fb1b5ca32a0429f60edb5280429f387da32a05ba7b63e5ac10d8641806d761928132e0a5cc00a8f42a3e0a8fc29fc0a8d02a350a9842a620a080507ec42a7b07eb41bef0a79029e5064a029e006fc01df41202129cfa1cb82a7775b943a042a770a9ec1ca10b87328042a785ec0a7b819b176707ea32df69ac1002a390a8e82a3b0a7e02a3e0a8fc192507cd81e760a9841ec1ea407aac1eb17700a9d830a19c507fe81ee63e4ba6d94b0480029f6368072ec2e9cca010a9bc3e4f8400a8d42a360a7d02a38063f82863070e21db64ac133b07fd403a509410a0e4efae9ba52c10a643280400a8c02a310a8c82a280a8cc2a340a8d41ff307afccf9ba0d90d80296cba7c86b0418f807b801eb92ff33c0a59000a8c21b18ca81076ff71be4ec10a8dc1ff307ffc00a8ad754a832a041d2507aadac8cf4cf800a8a42a2a0a8ac29e80a8802a2c0a8b42a2e070ac18f2063cc29ae33a0a59c29650a9942a3430eb829818fa063e43b0a122c86d32b0440a8e850a1f801d508c154a932a05bc429a57a376e06ac000a8942a260a8a440c1e7d76c0a988a002a2776e0a8d8bd02939002a230a89029e20a89ddb3e6190e4106fdc1e7a2bf0a8fe9f650a81002a210e0987fd3b044079dc2a3c0029ff3a5987f43b069f64ca81079d02a390029fb0a7f029fd0a6e829f20a7f82a200a781d801d7396d832a0429f42e127606ff03e018e37f90a5fc1ac18a4060c5db6e1f0cac107df820bc0fc06ed02dc2a39063902a350029f80a7e429fa0a6dc29f00a7ec29fc0a7f4b7eb0639018e30798c29340a8d03ee9d6010a8ddee81b366190e41 0x1002bac0a1a41cba0a1ac1ffb002ba90aea82bac0aeb42a82f81c0282e0ed87380402a14c810b3060c029a607bd2976192810609400ae942ba60adf42ba80aea429680a3e56b01ac1b1aa02fc00ae902ba50ae982b630adec2b7c0aea02ba90a59c1d029f60601d9e81f20181a7a0cb5108041fe60a2801a380a3dc1eb3079a0218c42010c1e300a2a98ea4868107ad99b000ae8da8de919e59ac1eb5002ba00ae881f2207ba59e028a77e00b907cc5a881a7c182b7211e8c286e002b7e0adfc2ba00add82ba10ae882ba30a58429d442016760a2942dc1f2f6a00a3c4287a07fc01a731001d5050107bbc283b0a2d0286b0699c283d00b5431042977069901fec0a0902825002b7a0adec2b7e0a0dd4d82b6a1770789000ade42b7a0acdc2b7b0adc42b7d0adf8293c533063a01ca406431080549c1dbf0a1ec29724528c1a640a1d418ac062c428bb07fa81a6e062bc1efb06fcd5ec1db9076ec28bc0a4f0b281a029ea501bad71d0e8107b84287f0b10710828ac0aacd2002b780adec28b30c299086010a5f44f8297c0a0881fe6002b330a5f4297e008432706d7210e8100dc84307b23e52c10a5f02965079f029630141400acb02b700adcc28a400a7525072e9d4a411c00adac2b6c0adb42b2a0adc01c7b00a7532041a350a5a43ae94e010a3f01e750a58429670a5c829730a5a42975002b6956f301a390610a28a14e506c13000ad9c2b680acf81ee907ce81be153907ee15a4187d0769c1da92949095829b8005310205b07abc1cb60a1b4036991c107e079aed7290e81082ba007df81de70acc8b002b640ac869d7252c152007af4296aca4d92b05d6908681002b3e0acfc2afc0abf41eb20c1c6e0acb53f460a59c29360a4f000acf42b3e0acd42b600ad8429200a2c55919981df80753108054e188681853921b058f41d000ace82b3b0abe02b3c0acf81a254f70a1f0287d21ea02b7600a8732053dc2961074b4563d0b73108041b1ce988681070ba6d92b05ba41c62014e0296b843921b05b9c1b400acc82b330abc42b2a0acd828f507bc18a41c6262a9875319042a3b0a68c70acf8b7e807499fa4293a0a4ecc0a4f400acc02b310acc82aef0accc2b340acd42b6e07f882b387a743b067f0282d0adb42b3907e881fa3068983b72da010b6061990b5a4e9061f828724be0087647042928602064ac1e37067dc19f807da5e8c2afd002b2d0acb82b2f0abb02b250acc02b310acc828f00a8310804c067d42ab0067dc1f670a5f82a680ada02afb66d7190e810acd81a780a3f428b900873170460acdda863941b041bf4063fed94190719364ac17be076adefc1cfc0a4c02931a7d842a042932002b260ab902869c86d42b0721bb52c107593b508424162a002b210ac882b230ac942b26074901d620759070a1a49ca192486c11019eb07cec1da40acf0d537641a04282a0aca8f0a5c772190a410acac00abf42afe0abfc2b210a2c028700a3d428b600631020428fa0a0e8c0a5b828600aca400abec2ab90abf42aba0ac80024840c150282172b0e707d8c28ea7a20a0bc28ad075c18d02837541d710a73108041fa3c73d91b0428ee01ecc18c00abd82af70abe02ab50abe42afa0660a3c819f60ac9de31ec81a02d0c42010630763108041f7d754c93b041f70075a829690a9e01f7dfdc7629041da0863921b042afb0ba5408043ee95201547310a06ebf72281873921b041a3907dc400abb42ae30abb82af0078e1da8c076e43ad50e010a1c02af553900c8750041d600818e606ee019b20ac801835066d02a37002aea0abac2aed0a4e82a6c) (cond (Nat.blt j 19) 0x10a3f2e1710ac12ba0eb85380400b0dc2c380b0b42c3b078ac29620a58c1d6a0a5901cfc6250aaf41cfd15d982937002c350b0d82c370b0b02c2d0b0e02beb0b0e81ae7063cc28aa061ec18af06cec18f9078cc2ba8073902962068d01d3c07bcc2a1c4201069ac28a70073102041cad075e02b7c072c02c64071d8187a073e44fdd8e15258ac10b1a429330b1a81f7f0afcc00b0c42c320afbc2c330afc02c280b0a42c340af9c2c350b0d82c2a0afd829f41b40b0b0036595015e85e90d96548041aa606b8418ef0a2941e710ae8c025d89c10aad418ef063c028a7063cc28a9079c82b7f6e40a7fc1f2352807f6770aebc1aeafeda919042871677063f995e7065f0025d91c15bb582d550a3a1b8c1eb26be6790a5a8287c719f036a1ca014726799874319054a0806c812f97801abf47b77b0a8c01d3707af802a191c107db040ee071d019c1df2079a82078f41a9bc1b9c1eb70f0002c280b0a42be70b0802c2c0a7ad994183f0a899b882a310a8c9e8c1abf66607d88192d7690a81002c260b09c2be50aff82c2a0a7a4296007b841af7009432705988183c6bf06af1d6e10e81079a41af4077e42a2e77f07cf9df400b0901fa6071f81e6862607990207af8607cc81f66002be10e7074c81b58fc2a200a8b1df6a1be52c107ced4e1d7690a810ed75380400affc2bbc0aef42c210ee07ae42a700ba0a5883d02b42a02c2b07da0ecc1ac292600dc741044a84dd6eb21364ac106b99d61086810a895ddbb5fe52c107cd1481db690a81002bf80afe42bfa0afec2bfc0aff42c360a0d4186f06b9028f50a1c050b0841aee077e41939062842b7c0af9c5882a6a064d42c25002bfa235062cc19f407c825d0c424106afc1ae0067d418af061ac2be5002bf50afd82bf70afe02bf90afe830b0cc28320a29c186c06b8428f20a1b403b6a1410aff41aea077d418781f3061f45902b790ade04f819310acc82c260b0842bfe0b0a42a660a6a000afcc2bf40afd42bb20afac2bf60afdc29b62320a2bd0e1aa81e796a50032101058fc29300a18aeb6a1e8100da87405980283843763e63f07da433e777f0da7518041f625b7078d1ba028f70a2b16ac2c20075f44a42bbf0ac901ea307e8429e907a942c2176706b9575a5002bee0afbc2bac0afc02bad0af982bf10afcd906b916901aa35fb43f0a7d02e8c860107a8558ffb68ca415635429e806bb01ea30f90aff510638818e3063b50072c8b0b1285079e82cd7cdd2e14e81854a92b044d832150e0107cd800afa02be90af802beb0afb029ab6af6a26f2cb8d92b0428b213353b821a041e7c07ccc3b6d4e010cb5438041e79002be67f80a911a8400af95d6e18e816ac6aacb8da6b04181d0ea42c167e0f9004310005a9428af666002bbe0a1e9cec2bad079cc00aef41e21062c4287900a7545042bab129743a91b041e700cb743805cc400ae9c1e7d0a29d5d6e1b68ec14b8421077f000aedc2bb80aeb82bb907ce41faa070c4282957e0af9c50a60a8a01c81f206af0a2f9d61906810ef07d9c2be20af9e18ea46c1079ac2ae9416310a0428a273c0a29000aecc2b700aed41f266b70ae841f01e69738621a043983ac1f630af8c1f640ab982f5ce81efe5a4002bb10adb82bb20adbc2ba80aecc2bb50ace41eee0798d9a19a42847bc286c3f50087527041e3507ac12b428ed5cc07c8c1d02b7e0bc006431704a069e828ab0aedc282106a901f316b3078183a1ec81f60556841efb0fa0bab4ca63a06d31d4e8107dd019f30da881f2874ca73a041aa8076 0x428fec96ed2b050063f82873953d21b06df254e81002cf70b3b02cfa0b3b9ffd9542907f590ca41c8ed95a0428f70a4801d828f9065c4afeba9290428f7ca5d64b0403b2a54153a921a043b294e01002cee0b3c41bb87fc0a7b42ef66150a41cb85429042a620b4a82d029ad0aafc2ab1fec96290772150a410aac43b214e01002ce70b3a02ca50b3a42ceb00543170428322312370a43108047c140a9941bb006bc029e07f4075fc1f429371aa76c77c0a8540805d2a14e810a6bc1bec53000a8534043ae1d2011b50af882a381eeb21d2810ec874807fb214a41c85ed2b042ab106388a983d21b042cfb002cbc0b2fc3092e4297e069982ce56261800b2e82cbc4b0192b87842cf94e41291c8002cb80b2e42cba0b2ec2cbd4b100fd965042cf7fd6540904297ac87d65b052d02a7c00a7534043fae92011bba4b873a0448800b2c82cb30b1c02ca90b2d0287307bad394297e0a2a428240798829e4201ef77a707cdc18b70a0b421777380e70a2b800b2c82ca70b2d42ca90a0b4282f0b2b940fecb4804d0a18800b2c5ee039028a5174002cad0b2b82caf0b1b02ca40b2942cb00b2c82ca60b1c85c82aff1690a5b4f0acd40150c4c113207adc7f8297d0a5ec2aa807d8c1e3d069a029bf1b9cbafd9b05d881a7e07cc41b7606dde58f486c10a1e41ffd062c1e8258fb4ac1c93ed2b04282422c1420a0a83a028230a1fc2ca67300a09c28a7470002ca80b2a42c660b1f82caa0b2b02ca007fc402dd508177f0a6b81a7a0a08c8ac2cb30a09721ba4ac10b28c9002ca60b1ec2c7c0b29c2ca90b1f428f70a68c28370a6b81fee77d0a08721bb4ac10a08870b28400b28c2c600b2902c610b1e42c7a0b29c2c7b067c44ac80076532045c429bb07cf11c5d6590e81076ac2af213c07c07ebdea41b2f0075434041e6a07ef81fe3943d21b042a3e0a6e818a407db41fac07ff42c7c0b1e81ff90fec878044b029a7c84ed2b041fe60a2002c7b0b1f02c390b1f42c3a0b1c82c730b1f82c7f0b2801fef160073986a01ef40b2cc2c3c07fa050098643052b1e8c1eaf0ac8c283e0a5d41eb46690afb01ea40afb42c640a1c82bee0a9e02ae306fd01e65659f5aec1c28073d5a841beb0c29790a692df190e81077c5969b7c1df44a706033d0a2802b7578d8000b1e82c6f0b1ec2c7d078f4c901e61062b400b1dc2c780b1e42c360b1b82c6f0b1e82c7c32407aac40ab801bf10959c2ca849363f7af06ab81cf1076f02b2b0ac801fb446e07a841e62591d81fe90a1bcd3c1ebd0a5d81b630adcc1e3c67e7800b1e02c6d0b1b82c790b1ec2c6f0b0ec1e6b06100cb963041efb076a01b6172c0a6cc1e630a1b460a5d01ff00a1b02c7313b07fd19f10f400b1d02c750b1d82c6b0b1b02c770b1e42c3906c8c2c3e4612b706be1188fec296f7ac06aac9101e69074eb26150a41074e8297406be4ff8ff72e590a410769800b1c82c730b0c02c690b1d02ca2079941db64263fe06bdcff0fe800b1c02c710b1c82c2f0b1cc037219c1141afe00dc986050ecac50f261f712c17a5074d01aa4074ce61f10ac10798000b1ac2c6c0b1b42c2a0b18c2c6e0b1c02ab40c1b370a5d58e9dc04d42ec682e1b24ac10a5c400b1a42c6a0b1ac2c280b1802c610b1b02c6edc963190402590c01073e01df7494dc2c78078c81e3b538641a05da19068162d77d069f01cbf076a81e380abe42aee00d964304032590c143a079b42bb6dc65319041dba461fd4210907fb50864100fd94507b5bf52c1c96fd4b041db8321ec6fd4b0440a0802937663ba9fd4b051a616a50a810a1842b36321002c3b0b0f9da419e56f1)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x1feb9629050ec2ba00aeb42babdc8763907721d92410adf02da60b7b829600b7bc2973dc8742904aac26a617607917a001faa0aef42ae1a7b964a0400b6d42d720b6e296e10e81ba5c93b042b6fba5c43b06e3b71281c93d21b077250c64100c4327041fa0066ca96e50e8107d8ee53b4ac1002da90b6ac2dae06dbbfae1ca4107a9c2d770adec1e240ad941daf002da70b6a02d660b5fc2daa0b6ac2b6a42a0acb01f3b0aca81fa006db02d2c0b5d81afa0aae829780b5dcbd42dbe0b6fc2cee53c0acf01f7b0aad41f7c0aacc00b6982da70b6a02d7d0b5f82da90b6a82dab0b5ac2b6907088f942a623e41720b6801c24070941bfe0a38828e40705f90abe832a196010ea8658042dad5f84e55f94e74e80b3dc2b2507ea8cac2cf800d962504626823f0aaf42a635734ea070c82de30aa802aa2142ab64bd00c9633042a714ec00c6434041af000c9647042b60002d7f0b6802da10b4f82d770b68c2da40ad882b700aaa42b720a3a42aa70a2942aa65aa136422002d7e0b5fc2da00b4f42d760b6882da326e005321405bb14d8c86810af982938271582be5073d81de8078dcd3fb0b6f003aea1415703f106c813ac1dfd987d42b041df51f4fd653290403595141653d21b0661ff5ac10798c197c07fb85ed2b042b660a9fd9bc2a740ecb7480428ef0e7ecaf98b042a3e0a757c0a9d02a41e3913307cfbb27f52c1a5c942a0400b5c82d2f0b5a02d730b5d429fd102b6122853a621a0402a14c010abec8d42a75002d6d0b5b82d6f0b4b02d700b5c42d72242ae50acf02aa007b942a74067b48d050a9e81eb20b5f81e33115b15902aa50ba5620a2e89d42a6a0aa2792a20a7802f029f20eb8738042eb721d4a410acc800b5b42a2e0a8b429220acfcad82b3e0a2dc2902a6b0a30a10acc44d000b5a42d6a0b5ac2d280b5842d6d0b5b82b2c0a9d725b712c10a0dc2b6607cf0912807bf1dac4b0fad4fcfa959c2a2b002d670b5a02d690b4982d3e0b4fc2d6a0b5ac1ba60edc968041bf50b4c00326184106f954d0ea14ce61b10ac13f2618c641070b14e848994f086c100dc86504df01b7553b2028f90a8b14cc2a620ef0789d8c41f35c94210907f1084241839641a0765bf12c14ea0b498ebee7b712810a7fe16e50a81566125002cf90b4c829fe0fea74804eafabf72281381af5002d370b4e02d390b4b82d2f0b4e82d3c0b3f01bb30aa9c2d959ce06f982d2152406edd5b949d4942a32061bc2d261fc06db81c37c985319041db00b59c1dfc2450aef41de52848c1bbc381dfdc987309042cf63c2d6d22a0b5b02c370720eb98380692e60e810b48028400b4d02d2a0ea9658041f3beafdc9a043bc3faa1e0106ed400b4bc2d300b3b42d260b4c41b7406ed03aa1c6014b6076f261f086c14b7b96dc2b041ae8002d2a0b4ac2ce80b4b02d210b4882d2d0b3802d2f0adcc1ca407e1fa0a1f82cf923707f841c2a0b4ec1df0141f350b3ac2bb00aec41e310b5881f28076e4297d0b5843dc8d801cc4001070ce1ce582c10b0a802a1cd011fc002d260b49c2d280b3942cfd0b3f82d290b4a82d2b0b3fc2ae90065427041dec0aee41dba070e8026149c17c2cf40a8f1bdc01d50c8107cc02b385220b1c772550a410a1d028fa141f2807abc29fe0609429fd6f10c1f68a7c964a042a2b07da0287d0a1f050a1f9ca028a01e80b3fc2827002d210b4882cbf0b3dc2a780abbc2a271e72357271ea101f671380a3c870a7fc29272d4b82926fd9531904b105002cff0b2f42cf50b3d82d211e44c1fbc0a7e5bb5c941dad16eda854290479c1f6413507d8c2a750abb02a2410292452b0a48ca240372a1c1c87d95b0400b2e6e3b25681 0x42e6e0b8ac2e630b9bc2e7100d6424041fb00a1801f3800dc647042cf30a0f82dbd0a0f41fe20afbc8a99d48b000b9a82e280f000dc980058cc036610c100dc84704593d642a04283a0a0e4894283800fd645042be9eb8fd6b0400b9942e730adb8207e801fa106fac1be507de82e320afdc00b9882e630b9902e66072ec2cbe0b1a41b42e790b9e0eccebc2a1042010a8c42d660a0002e3f0b9802e610b8d82e370b9882e630b9902e240b0881cbb0b2a07d01cf10b8a4198283438db01f4bec1f897c1be707fe402e19401082c310af902e2b06fb01bfc060078841ce23ac0b9d82e75002e3e0b8fc2dfc0b9882bfa06fec90b8a81a630a4f41e232c2d4aa5b873a04abf661cc6412290c1cbf0afc81bb80abd401d040c1002e3b0b8f82beedc64109042e280abc82aee002e390b7d82e2e0b8bc2e3a0b8f02dfc3e61718ec106ed81e686318f486c10b8942cbc068ec2bea0ad8c7902dfe0a4a02e220b0a02935a5b643a06d93b4ac1002e3306bb8197c0b9a81cb6c987429057982d6707b8c1fb35bd073c800b8c02e310b8c82def0b89c2e330b8d02e350b7d41cac6a30b8e42da33b706ae42aa50ae72ecbaed8b041cad072b98072f82df9072bd9981cbdc986209043ac2abb0b9a81cf70b6c82db307f902dfd077f41ba106dc9863290402a18d810a9dc306ba028230a6e42be0073b42b3a5b8070fc1ebe0aaa96e69ee58e81002e2c0b7a41a0bfc9985c64b041ba9985c21b042df8186ec4463070bd1941b3f4640f1fd96319041be4a5b963a043f000b8942e260b8a4c0aee81ffa0ada326190a41002e230b8902e27070dca0aee01ff80ad994002e220b88c2e240b7e42e270b79c1c7e00b9852041ba907eec1c35201ff6082bbe101bbf0779c2dee002e210b88c2bf30b4f82ded0b8abf7190a4136d0728c2e360b8dc00b7f82dff0b8802dbd0b7d42e230b78c1c7aa5b983a0696e18e81162b86ed2b041a21002db90b7f5ba81fee42c641a056b800b7e02df90b7e82db70b7bc2df00b7ec2dae0b7f02dfd0b6bc2c61075c8e4770b88c2e3807fe01bbb0769403661d4107e070941ce00b5ec2d7c0b79829a006df029b30a988a0afa01ce2066982d350b4cd0841ceb0b8842de7242c693650b8b82d240b8bc0365d141d9874290451b5067f01fe0987fd4b0419fa0c28828c1fe3a7c942a0400b7b90802dff170002df10b7c82df507f982e25d98642905fc42b330b09400b7c01fe60a5f01cb0061d01bfc0758000b7b82def0b6b42df20aa0f7126067d02dea067d41fe32f10acc4206aa82ba2002c3f2e2b5c983a044c800b7ac2dec0b7b42daa0b78c2dee0b6842df00a9e02e27101bc2d6f0b0d41feb07fc02b6e0a69c1fa50adc030aef02ce50aee9d4e486c10abc400b6a0a842bbc07c5f42b00a3bc00b7a02de90b7a82de00b7ac2ded0b2d8206eec2bb90b5ec1cb30aeec2b6e0adb41cb10aef42b6f07fa02a7c0ab957cc2bb4072f82bea07da01f79002de70b7a02de90b6982dea0b7ac2dec0a30acfc2bb60b6b81f3f00c9321042aed18206a881be307ef42b7a072bc1ca70abd01b64071c029230abc82db507eec1b6c07ec42a64075d000a9310804294c420127f102a144201002de30b7981b6a06dac3e42bb40aed800b7802de10b7882db70b78c2d760b7942da5070f029316803ae61011550dc86c107ba4cc02a6d07641080420aec02a730a9c82a7707f882d62002dbc0b6fc2bb10ae8c2bb00aeb850ae842dab0b5842aef06cbc29ad002dbb0b6f42d7a0b6f82de032907fa02b77009854704aa080aeb42baf) (cond (Nat.blt j 23) 0x41f203400bbd4ee2e1718ec13ad0a58c00bbc02ef10bbc82eaf0bb9c2ef30ba982ef50ba9d706ba82e740640b6ec2e6c0b8e42d2b0a1902d2a10ff01f33c97d52b041f3107ce019c2e6406bd4035484c1002eed0bbb82eef0bb902ee50bbc02ea30bbc82ea40a8e82f240b7e81fb697d654a041f69002eeb0bbb02eed0baa82ee20bb8c2eee0ba842ef0009652404af42d710acfdd0b2e42eb20b18828620b5f828f40a3d42be40a2a82a260afc42e3f78025c84c12c2efa0afd4a0b7f42ae80abad0082e6d1200b1a42b2b0a3b82b2c0acb82c360acbc2de40c29300a8d800bba02ee90bba82ebf0bbac2e7e0bbb42e7f0b6cc2e6407cc450c2d220a8d4fd0210c42010acb41e650798c1ef5073c5e0ace81f2a002cfad975429041ff507f8000bb982ebb0bba42ebd0b2e7fae9da410aba47cc7ec1ff3079b1cea486811f40eca738040077cc8002ebf0bb842e7e0bad82ee40ba902a590a0107400c64240429fa0a6b05d830a2c45f89f49f81a89fca8028380a1d1bac1ea55a10b9941af12a207fb02e6eb87ec6b042e7407a8828a6002ebb0a2c02cb90a2b4214c42010b8f02abc002ebc0bba82be50c00bae82eaf0baec2ebd074b42eb20b8ac2b2d002eb70bae02eb90bab82eba0b9b42ebb0baf02e6e074d42d3b2428b57f30b8a82e3c07ef82d620b7dc2d36076b42c2407ccc18230a09c1f370a0a02dee00ba856041e7c0b7d020b4a040eb63807bbc2db80b880a0b3d02dff0b8882d7042407fe42eed0b78c00bad42eb60badc2eac0bae02e6b0bae82e6c0b8e4dec2da00b8c41fae062f01bea0b4d82cf30b3c81b250b5ca0e9d4681002eb30bad02eb50bad82e690b494dbc3a029250b6d41ee50c831080402a614010b3f4286b0b8cc2cfe06dbc2b27067b32365ce81102df9002eaf0bac02eb10ba982eb20b9942eb40baa02e660b4d82b2400d9623042c2607ebc286e0b8e029ea0b7e021cc4201062d002ea1501072b82e2e0087532041cac0abb42e2f0b8c02cfd0b7a42aac3f90bb882db80a0a81fee072d41da10b9942079c42ca00aac478c1db81bd0798400baa82e6907ea41ffe00ed625065cf486c106ab800ba9c2ea80b9942d7c0baa42e660b9f82eaa0b8f42eab0bab02e3e277078804881afd0bb9432a1d6010ab8c1d280ace02eae06fd81d6606bf401d948810b098036a610106fd8029d94012230b4dc193b0740afcc1d6f072bc2b7f00ba86305ad01be60baa41d28ecba8690419340abcc1d770a1f94b9ca429660087603041c7f0b8902e25073c01cb70ae801bf3062074bc2bb32003b6e8014fe070ac1efb06edc507fbc20b3c4dd02d02da10abd06a02ebf06a942cc00b9f82e7f0b5cc2ea00b9d42ea10b8d02ea30b8d41b3a067a10e1886810b6a82eb50a98438057f82ebc06cf0a981b61002e7c0b9f42e720b9f82ea007f801d9082010b48c1ff50b7b4282007fc800b9e82e7b0b9c02e7e0bad4506cd419e307c982eb10c1fbe0b48b7259024106ff828f60abd81d395ab002e780b9e42e6e0b9e82e7c0baa02ba3082cf40b1fc1f2b0b3f82e3e0ae942c2b002e780b9ec2c2b281fae0b1ac1c200b1a400b9dc2e6c0b9e02e7a0b8e82cc2ce73310aa0b40c1bff07007a9c2a66b96c42b042e640b0c01ec2c2b0a1a42c290ae801fac002e750b9d82e7806ea82c660afe42c68070842be8072bad71886810b6d0a1c2ea30adf860b3bc2c7a0c282c0b20aba02d74ba8d93b04d9800b9cc1ea298eba5a042a600af9c69c03b261813bc0b1802ea50ba982e42db50b0d42bf3001fab07eb01bf60a8f81fa50b8f42c22002e6d 0x51b41ba40f60019f406be42f740a8dd0851dd2ed1ec00be802fa20be8c2fa5078d419ad079d42da63e80a8d021c1caf073d81cad0a7941e3806be01caa0a8d829b4002f770be883981b790bc8c3cce06bf41c750a8d41af400ba73005ced886810bc4b7232db64ac10cb643804000854340616e98e815313f80a8b92ca16d90e81b64d92b0400bdd42f770bdb02f6d0bde02f7a0b8482f7007aec1c35085f01b42cf5078fc1d740c00bdd02969602efc078c000bdcc2f750bcc82f6a0bdd82f784c80b3801e2b0a4dc2938078a01e68072801aee0bbec2d7906b901ca2301d75102efc0c29b406bf41b201c2f2b0cb7538042fa100db418260a6f028a00bca400bdcc1b2a0cdb028a10a6ec369d4e010b60bbcc00bdc02f2d0bdcc29af0b5e01af80aaa1d6e90a8106b9829b2002f6c0bdb82f2b0bd902f6f0bbfc29b207bf82ee80bbf429b10bbc148c2dbe4280a6f8706e8029ad6bd0b5dbfa50864106dd529450bbb369ba52c10aa901ae500dca43040290c94106b850981ab9078f94bc00bda42ef0078e81b6b078ec2f3a078f01e3d002f680bcf42f690bdac292b0788828fd078f02eef0bba028ec079881b69ca6d42b042f38002f640bd982f230bcec2f670bda4036a59c10ac0aee25b590a810a9fc2a7e3ff180108414106bb4292c876a42b04cf01d3f0c29250a3dc2cad0a3982ef30a4e828e40bbc42b62a87d42b042ee1002f3e0bb981b720bde4286d0bbbc2e310bbd82ef10a2e81d3f06bc400bcf42f3f0bcd02f620a4c828c2ee5639421a042964002f3b0bcf42efa0bcc82f3e0bd801bf7074e02f720aaa01d3a0baa42d75242902bb007ac81e310bcdd9e428ff0a48002e94c810bb881ebc0b5c840a9dc20a4bc70a4941d3c06db81d3b0bbac1d640028be13fb250a4100286a2370b5ac2ceb0a4982f2d002f380bcb42f3b0bcbc2a730a4902d6c0b1e02f340bdc02925a7c943a0428630b9ec28b7001dc2f630a9c42eec0b1d8297f002f330bcd02f2b0bba42f3700d9765052d42f2d0699000bcc42f320bccc2f280bcd02ee70bcd42f360bba07b42baa0b1911ec1e81daf0d5bc1bed074b81fbf07ef82f68074c01a7e0b8f81da10b8d41da30a8e81a7f082ea40a3c42ba60bbe02e2407aa02ce50a4a01e270b0fc28f60a0e42c3d0a8802eb90b9dc2e02ceb0a2b400bcc02f310bcc82f270bb982f350a0dc2dbb078981ffa06fb9dd81bf406b9400bcbc2f300bcc42f260bcc82ee50bccc2f340bb990f0194292d061ac2ea207ef802588481074b4186c0b6dc28350b6e42e6e0b6b41d7e0b7842de02b50ae841e240b1ec1faa07cd550b9dcc1001d084c110025d09010029205000bca82f2b0bcb02ee90bc842f2d0bb802f2f0bb85fe82f3b13137dba9c42b0440b7d02ead0700b5ec28610bb8d4f725f50ac1c97fd4b04b9c00bb902ee50bca48759642a042dbf0b9e82d630b6e60ea486810b78440b78c5061c0307f9c00bc8c2f240bb842f250bb882efa0bbec2f260bae42f280bae958850b6f41f660b5850bc2e250bce8283a0b8c02de007e901fa0061bc1fec07f982ee40b9b42f34f54210906a3590a81ed6f54b0400baf51c97d65b041f7b00ed655041d948201fed520904006e2e80b7ac2e1c42010030086540041e2a7c00bbd82ef70b7ac2ef80bbb42eee0bbe42eac0bbec2ead0a98548041d600b8a41f270b8fc4701aef0b9e41a42de00b8f82d300b4bc306ecc1bb90b6bc1f380b4cd0842df70a9882f2c0790a0b02e220698c2db207efaa359528107dc40102dfa07c847))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x42ef70a1d403b25d0100edc76043b1d4e0142b142d9d7590a8122f3e8b75c42b04791d8fadff5ac10038280e0d82d310b4cc2faf0a3d42f39b75c64b0771d50a4173f07f9000e08838240bfe42ffa0e09c2ffb07fc02fb52f20b69ca0b5c000e08438230bfe02ff90e09038260a79772ea46410a49829270a4a16a8292a2f00bdc82cfa06ce080bdd02f3c0b2b4383c0bdd41f7f0b5b372e99241752a90b042c28070fd6c12d821d442012af4b9072e42e2f0a4f800bff02ffe0bfd038210bfdc2c7507bfc03b6a4410bdb02cf50c2d690b2a02da007ac02fae0b5a000bff02ff20b6ac2aef0abb000bfe42ffa0bfec2fb80bfc02ff10bff02faf0bff42ffe0bfc82fbe0e900c9765041fe63a4077ac2de9b97c96b042ae90c965180432594e010c96548043258860107af829a50bd902ced0ab982f673e60098627042f750bd9c1a3c0738c1ce50b84214ff554f95913f84b15801fa207fc0e0bfb42a3c07ce02c6800db933042c6c142d710b0d02c350620b1902d3e0bde82f7306fdc1f3c0be902a370bdf41b02f6e0b8540805d5298ec15220e0b29cf486c1002fed0bfbc2fe40bf942ff00bfc81eb71c2d3a07a942c3007a881ee2073e82825073f0f073f51b41fe65270bdc81cea06fc4321d52010738721f69ac1073843b72120107386132d8e8174b621a041b400bf9c2fe90bfa82f7a07bc02f640a1bc2f6c0085412042e3c0bdc82c630bda01ebc3ba073c10cc1cec002fe50be902fe812e0b0e82b2110313b0bda42e37081db00bde029650bd88cf02f6a06fac2e3b33e0b18800bf982fbb0bf9c2fe90bef42fa90b4c41f600779429a70b09c1cb6141cf40a5d41fbd0bf882f690a6881f680a8cc2d3018006ef429bd1370c00bf882fa10bee42d620b09130b09c1be80b0a0ce400bf8c2fb80bf902fe60bee82d2e07cf429a484b963a041f600a5c52ac2fbe0b4b0297e84ba63a042a2e002fbe0befc2fe00bed42fb60bf842fe30bedc286b0acac2df806a0b6d82fef0a58c29e66c2f67302fb80bee4a0bfd470b08431250a6e01bb80bd881dbf0a6844c828ee06d9c2df2dca7549042ef10a6ac2fbb0a5ec3f428e94a85760b4a400bef02fbf1320640bd802e2e0c28bd85b964a04293a076f02f6e002fbc0bde42fb10befc2fb30abdc29a80b7bc207dc02fb8142fb60a4e92c0cc4406f8000beec2f780bec02fbe0bec82a240beb4cf028e506efc29770bedc40bed434af002fb80bee82f770bebc2fbb0bef42fb107ab82d250bdac29b20bcd029370bcf028b90b8a829a60b7b429384ae32f06efb193b4ac10fec658042fb40a5d01f6c0a3882faa002fb50bedc2f740beb02fad0bee82d350afdc2bf8182f370b4881bbb0bda029fb32c0bcc429fc0aedc2f3f0fc964d21b052d800becc2fb40baa02fb50bdc82faa0beac2f690bee02f6a0b0a02c2907be42f3500eda840428e8070e8b0b4c82d30cba9219042bf4ba9ed2b041ea60b3f41bb60bd8c29f6ba9d21b04a0bcac29f607fd42f39743921b053ec292d874a91b0450f40b85308052b94dd04281641920b0404700bdf42dfb0a2d42f7c002fa80bea82f7f0beac2fad079c82fbf082beb078f419b5079f4a3c1cb7073f81cb5079f01e60079ec00be9c2fa90bd982f7f0bea81e7d0b3d02b2a0bce829ed0a6842f230a4982f2b0a2a02df94630a7e41ea30c2a3506eb13d81bad0bdee98f486c10a2c82f79001ea27c00be902fa60be9c2ae00afa01b3e0afe42bfa0b49019e1067bc1e6e0beec5079e82cf10ac9c2f370a7a42f200a48c2f2806ed828a50b7d82fb806f8c4eda6429041ef90a8dfe590c641 0x418a207cd418ec07d8c1bed0e2901f2530386907ba723b71a810e1981e740fe8758043a1d4e010e87528042a6b00fec840438340bdd55b02ab90e851080429b9079d428e12a80b4f02ab60bcdbfb08424122837ea87ec2b0438b300fea840438670bcc0df41fa8079a6e9b70ac10038aa0e2ac38ac0e28438ad0e2bc386f07c9865f65fc1e40943108057dc1e230a29c287d0a941080430e0b4025504810a2802d61078dc1e270b4f41e65078bc2e7a0e1d000e29838a70bdec38a80e1f4387e0e2a4383c0e2ac386b0e0f42f720b4e038ac0a3d838720a3dc1e600a3e01e640a29438730bce8386f0bfec1e6207ba42cec07ba82f2d0a2c000e29438a60bde838a70e1f038a80e0ec38aa0e0f029320e2f02fb20bea72610c641082d360e2a818360e1c018376800e28c38a40e1842f780e294387a0e1ec38a60e0e438a80e0e801d9508100754330438262838a70e0f018330e1b429b7a8c621a0441e70e0902f6b2c2e350c2a7534a9c2f29975c42b042ff10bfd02ff30038a00e1d438760e28c386320a802f250e1ac2dac0e19d0b400e1fc38740e1d438a20e1881b2a1718ec1a85c43b06a17192c1078e00310c9410b8b838662a00a6c438620a9b90a000e1ec1de8073bc1eaf0b5e42ffc23a1bf0038770e1e038790e1b8387a0e0b4387c0e0f0382e0bd882f2e975c64b072e5d52411e92770bef838620bcb800e1d038750e1d8386b0e0a838790e0e4382b07dd02a690a6b029a827b0e0b02f67060aa5cf10ac1a73c42b0438a10bcac3ae9ce010bcf0383ecba7549045b0a0e0ec29d4820100c6526054b19428100652010400e1b4382a0e18838630e1b838700e0c01b340ba9421d50a010bc842bb71be0a9d65f1952810bbc018210bec86147064e45a02f227fd1038360038680e1a438260e1a838270e0fc38600e1ac2ffe0e1b4382d0bffda982d6221aac18360bbbc2ef252d4270608028b50a2e86f06882fb10e1fc2f7510193826f7fc7fe0bc843835fdc65490771bd52c10a4a459400e19838230e19c383c0e0f4386a0e0a8292b0a4b038250e09b7150c6410bebae5f152c10a4b02efc07aa438300038620e18c2f370e19038390e0e838650bfe038670e0ec38270bfe42eab0748c1d240690671ab06207ce02d610b6bc36a00b4f21d6a4ec107d88282f0ba882ee80bba94984c41b770a8fc28f00bbcc2d6e0a2c42daf0e0b42eff06de428b20a3d0707ac428fc0bd8d0802e7f2c28ae0a2ccc1b517b0bb842faa0e1e120bbec2f6e0e1c829a40a49c2fab0a4a038220038600e1842f350e18838370e18c2ff60e1942ff77c2d7313000a9630042ffa0eba8280428ae0b6b0382a0bbf03ae98e010b69c297300a98220428ad0b7842e3100a9832042d3f078e81ba80a8d32e1d824107aa83073d828e80ad8c1fb106e901cf7073e02f67fec976904187f06fb800e0e038390e0e8382f0e0ec2fee0e0f42fef565341f390b9e42ebf0bb842e7a0bcf82f3a0a2ac2e760083102043ae042010bad870e19c40bf881ea10be802070c06a82f7f0bbc0287d0a5e45c02f630e1b400e0d438360e0dc382c0e0e02feb0e0e82fec06be53f32e10c6414f05a660282d075a42fb90bc8000e0d4382a0e0d838380e08d6842e6d060d01cae0c2a7e0085436046f429250038310e0c838330e0a038340bf9c38360bfa05e01c2b0bed46942efc0bde8296c0bbac00e0c438320bfbc38270e0d42ff507cc02a251740a5908dc2f237e60a5fc2ee90bba9ca3ae7f5ac112800fc6430403f591c13ed00382c0e0b4382e0bfac38230e090382f0bf8838310bf8c2f7e0a8d82a370bdfc2c720b0b82fa00b69029a43641661730be842b790bec02e66) (cond (Nat.blt j 27) 0x4286700397d0e5f8397f0e4f039740e68039330e68839760e5896b1bc43982fe6078f81e3f1a420018c85810e5ac382d6a107cfc38240a9610804025d85c1082e439210e6e0bd02e770b7b800e5e4397a0e5ec39700e5fb2ea4c6410adfc28f5719310a0419ad0bb909fc1f3c0039760e5dc39780e4d4396d0e5b839790e4b0397b0e4ec392d0bdc9a8cd0a0fc1f753c1fe60e1882e280bec038f31ab076f8397c0a08c70af403fb71201442de90a3882db80a9f01f7f0a9f438e70ae8038e80ace02ce80e3a42ce23f30acec396f0e3a8310c42012ae0b0882d3d0acd06d4ba03f2e12012b20b5871369ce81eda75290400aa94024c8501759321a0438610093102045c41d67853910b04014c400100396a0e5ac396c0e584396f0ada82b6c0adc420b6f828039700b7e81ff70a30039690e5ac39600e5b82dac0b9982ee90e69c00e5a039690e5a8393f0e580396b0e3f8396d0e4b438ff0a0c4283207d9c38ed07ee01ec03fb71010fedc58043fb722010fedca8042db806eb82b281650b69c28e10aca42a6b0a9b0e8438b60e2dc38a0dcb93190438b70e2e028e20b5b438a10740e5a41ff00e3ad6c018c2b2607fec393d6439744c036594810a2a01ff7079bc28af06ec43fb596010feda88043f21d6010c87538043215060100fcb840438e006b7f17658e81fe963290466a66ac6a80a3a831504201079a71761d28100db8520761fa5ac10640038f40e4e029e20e5b0321d0e0107fb42bea1b2c5d643a041bbed64e92b056c9adc00e4cc38f00e4d039363af0b3e828370afc82bbf0abc42d320bd942e3f0a8c8a94392167f0a987b590ca410e1e89bc396743a921a0438b3cbad64b04387c275441cbbc5da73a048eda7429042cfa00392d0e3a839220e4c02b202b20afd41ca61c2cf4d96e42b042c67d96e94b042ae9fe42109042bea0a8dc2ffb00fe945042aa30e2fd6072e83f2e16010039250e3901e320a1c83fb6e2010bda81d3887ba42a049dbae94b0400e48438e00e3e0392407cac28b30fb875804387e0e1f038b100fba840438a3074cd15bb0c53108042b70c5d863a0480e4d02a7c0a7f850064216042af10ab9fa50842410b0e01ff0078941ca10b1e45d86e94b0400e3ec38b80e3c038fc0e3f81b360aee8507fb81e2385a921a041c7e074b47cbfed8a059f07019a19902f6c077f02cf7078802cbf0038f50e3dc38b40e3b038f80e3e8392c0a9d029f60aed8283b07fa81dff00da852041c7a074a42b280fed858072ebfa6c1661d86e92b059d800e3c038f10e3c838e70e3d4392e0e3e02ded6fa07e8eebfb66810038ee0e3bc38f00e39438a40e3cc38a52451002a5cd010abd1ce4c8681064892e92e402899400e3a838ec0e38438ed0e3bc38f007ddc41803fb6d410bdb420a9801ff10e0f01ff00e0a429650038ea0e2fc38ed0abbc29c01c38b30038e60e39c38e80e2f438be0e3a838eb0baa42e670b8cc2e3a0e49028630a51400e39438e70e2f038ea00eba9307faea4e410a93208048f038e807dbc3a800e1fc38e30e39038e60b5b41f3f0bad860e3fc38e9078c41d3807be08fc38fd078d038650b5b81fac0a7a41f6c2280a2c02d3a0b7d01fb70c383400a9636042a3723a0038e00bed038e10e2d838e20e3901f330bd988f8296e26b4ac009732605ce4c82813b50038bc0e2f42fb10e2f838b30e2fc38e10e2841f380e38838770a4b02e2a0bde829f20a4b42e610a20e1bc2ab50a1e02def0b10a507ef42efd0bd8c2f6500ba9330419380bbf42fe100b9836040318c9410a4b02a42a829c2caa0a50038b80e2e438ba0e1dc38af0e2c038bb0e1b838bc0e2f438b10e1f4386f07bd80372e54107da42fe637207aec1f660fedc980438a00b0c838390b4a01fac0b88cdcb261d8241 0x4193f003a620e7fc3a370e8e03a630e9943a25064f4193e064fc30e3a039b20e6cc39b4062c439b50e8a65d70cac10e8b05197f41be41c19220039fc0e9803a350e9843a630a963280438e30e39830a20e6c839b198c651a0419371bb4800e8ec3a3c0e8f439fa0e8c83a3e0e7c43a600e7c839270e4a018670e8a371bd0ec106efc1a7f7190e4198c642a050c03a690e5b000e8dc3a380e7d43a390e7d83a2e0e8e839ed0e8f03a300e7f039ee23e07e0a4e038bc0a89438bd0e1e038bf0e38038e20648038e50e1e42dac06e8438e90e3a839e806200a9324041a921b506188c078a81df7143a670e5ac3c97dc3b046064cc3975064d080e48800e8ac032e5c410e4b8396d0e480392f064e4606bec397d0e5cc39b50ade82ba3003a340e7c43a290e8dc39f70b09d0e419e80e3fc50e5c830e4b4392e06be839b470ccbb5bd0ec1075a81bb60600019270a8e418ef00ed6350400e7b439e90bdf039fa06c1370a880882eb58ca810e4a003f58d410648c19250039ea0e8b81c0025d5141754960b04397e069064cc397d743960b0580065417056a00190c5410e2882a740e5b400e8943a260e89c39e40e7f039fd0e8a039bb0e8a839bc0e3c428710e0fc6f01a839e70e5e839e80e2e4506bd509d90681064acbe5d4e582c10a9c9365321090400e88439bf0e88c39e00e7e03a260e798396b0649ca0ac803b58c6010e5803b594a010eb82180403718dc10a9b439e9b8c652a0418fa84a921a0418fa0a9b8283f063bc2a701ed066d018ea00fd65507f54c42410039b60e6dcbe82a6d063a818eb0b8f438b7a8d632a041d3506ce41b3606cdc00e7d839f70e6d039f80e6d439ed0e7b839f90e6b039fb0e6ec39ad13c0e5d41d418e4ba9dc3b0428fc009730304183ac5321090418f10964328041b3108753280418f0732e990e4100975310401d4c0c100a9212041dea1038b90a0e469029e44818f40e58839370e58438a1529651a0418f20a98418be84a952a042a3b0b8c0392b0e2a81d290039e10e7b4396f7f634700eba9504392967fb58c2410748418bf006430304b9c70e5a549d886812e16990a810e38038e10039e60e7a4397f0bcc83ae886010ecbac642a0429b40e0f821c38af0e2f52062e400e680025d49010e4d42e77215430a0400e78439ef00542100438f20e4c9d658ca810e2a4c062cf1934cac10e3d439220638439250039ba0e6ec39bc0e5e439b10e6c839bd0e6fc397f4aa0e4ac392c0e4b42eec0e4b8392f2c48002ea4d410e4e18a9edc3a041e7fba3210905ff418b50e5801828ba9c32b04397f1818730ada039690aff028a10e4e42bfe0e4cc39670e3c8393b060cea1f4cac1ca7d32b04393a0a6a03936854a32b041de70e4ec393d069c02ba80e3a01e7b069c839220b08729b4cac10a4dc28ae0a8dc2c24077901e7c0039700e6a018aa061c0183207de0397d0039b00e6c439b20e5bc39a70e6cc39660e6d439750e59c393772387a932a05d6a4ca810e4fc2ba70e58725b64ec1061ab25b70ec1061ab25b58ec10629018a9062b8186b0609fb5bf4ec17fbb75c32b04186c0aaa02e722ec0e6e830e2f5ed438750b3f02e6f0a7c82971ebfc97a04397400397e0e4c47b439620a5b419b50039a60e69c387b0e6a039650e5f4397e0e6a4393c0e6a839ab0e790c842de30a0a02e380e6b81ef60bc9cc8c90c1aed06bb9fcdf981af60e0b9f9c1af70e3e5fa15e5ef42fef7ac7290e6843f6596010b7f82ea20bdd828710b7dc287b07af01d340e6b82bea72c06a8ddf42bac6f80039a40e69438790e698397b0e69c393a0e6a4393b079801fa10e6ec38b10e2a02cad1802a60d81ba9c43b0402a10d010a8cea3b7128100be428a700397e0e5fc39a00e68439a30b7c82bc2e7b0aa982b7e)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x10eb903ab90e9e03ae70e9e439ae0e3f039aa0b08c00eb843ae20eb8c3ab80eae43ae40e9dc3ae60ea983a782c1c2a0b1d2a318c6810bfc95802c390e59839670e5a4396a07afc1a750a1f839b30adc83aad0e5e028720b0bc39ad0e5d039f6975c43b043a340e3dc39a70e3ec2c200e3e838f9003abe0eb803ab50ead83ae30ea8c39660b9ac18f70a1e83a2f0ea9c2f6b0eaac2aad0a1f02d2f0e9c828e50a1f83a1d46010ebe48bf29d44241003abd0eac83ae01429e3439321a042a3713900a9434042f2b0adac393dba9dc4b0400eadc3ab80eae43a760eab83aba0e9b43abc0e9f03a6e06ff81bff060ac00c8414108880296522122206a8c2936063d019a0077b8297f1310668829260eaf01d02928003ab50ead83ab70eab03ab80e9ac3aba0e9b038fe445063cc4c03abb0bd9430b2dc28b4327621a0429240668029260c00ead43aaa0eae02cba0609800eac83ab30ead03aa90ead43ab70b2d028b10700a8bc28bc1240e98c00eac43ab20eacc3a700eaa03aa90ead03a670ead85ac5b02e770bc9419750b1d4ac82ef40a8b82c760aee028bb070983a230e8902fe30e8941c20063c418f2061dca0bdb42fab0c2e2906de01c6c064842b2c0e98820beb82964064983aab06dbc2e2c065cc2fbb003ab00eac43a6f0ea9c3aa80eacc3ab40e1cc38240b9d01ba71e207b95d3c193c781b6e064dc196d0b8d82cf60bef4fcc39ac0eb841b780add82eaf06de400eabc3ab00e9b43ab10e9b83aa70eac83ab30ead03872060c83aaa0b9dc1fb90b6c02fac06d9c1c620fec758042ea4443822071a42fe80b8d41828070e41cbb0b6f803a50d414818610718c1fa206bf82f6a76ba32a043150ca010c76218045c76e94b042e22065b000eaa03aaa0e99c3a7f0eaac3aad1230a8e86a43a250eab82935060c838280e8bc3a300eb8c6a818b4077802972070cc6e83a39065ac3e82e210b8bc18220b880297d07ec81e2e0b8982e7e1b206de0d0c542180717619281003aa50ea983aa70e9903a7c0e9f43aa80e8ec3aa90eaa83a6a0e1a038260b1982ff2074fc2ff90e8a02c690a8882c6a0aeb01f7500b8761042ff406fe439f60e7dc2fb60aeb039f80b1a818e406394186f584f82e6a1600b19c3a7e0a4dc60ff0a4f039f913c403a2b0a28c2ba53e70e78130ead429f10e7b82dfced963090765bb4ec1281b6906d817e03d5d2a4ca810ee17c0b7d0329d06010a9903a250bbb82a79003aa00ea843a760e9dc3aa20ea901d360b9b97d46b870b6802e670fed878041b36070e41b7a0b7fbfa4c8241d86e93b041ca90d86218061ae8ca81003a38d96e32b0765bf8ec1fe321090400e9d43a340e9e03c0292d12d0e7f428741029e20b7ef65b90ec1064df90c84241003a740e8c43a771340e2e04dc3921ee8ca8106dc72ebe4ec1003a6f0e9c03a660e9c818ad7e207d803a829270e7902c710e10e7d839f70e20a1b83e1c8601077ac2de10e6a82cb3061e840e9fc0190c98106ce439a108ed8286e2b31c1925003a6c0e9b83a7107de4292107dec1825003a2a0b1802d35142064b81bf00648080a5804076f000e8a43a620648419220e994293f0a4ec1dbbb7d942a06df64ca8106c941faf003a670e9a43a260e8f83a3f0e9b03a6087fd96a04ebc2c290e9902c350b3061e329f50ec1064f81968063d419280a0e02f2e003a3c06fac18f90e8fc00e98c3a640e4e03a650e8883a3a0e8ec3a680e8a028bf00edcb2042eb40a4e02f610bebc28e10e39828ba313f428660a3c43a2c064f81a790a3c039fd067d02fb00e8b82b78067d42fe70c39f60e3b039f40e6cdff4186a0bbbee9b70ec1 0x418c7e07e42f242a91fb0bec81fff0be842abb0b48c2c650eac03ab21e21b90a4ec3ab30ed902fee0a7ac3ae50eb982a6b0a8a0293d0b1983b2d0feca88042f322429670eae42aef0eae88f83ae223f26f202d340b4d42aad0ede02cfd074e02f26c7d863a04031d4c410bcbc28650a8c02aa10ecdc283a07b84286126a2650ecac03150d01fe9432904983176a1281cb8e94b042d6b0b9e838eb0aef800ece03b2d0ece43b3b6c2faa0b3e82c3d0eaa430b3f8286007dac00ecdc3b2c0ecb43b380ece83afa07f687bc7c07c47c82fa9075fc2cf90b3e82c3c0b4fc3aa80b3ec2cf80a7b43b2f22b0b2e8b0e19c2cf50e8a07ed96209042df40b5802d2b0b9643804396b0e9e438e70abc7b29cca410a7882ea50bcfc3ab70b30aef02b2b1fa378c5da74a048b3b69cca410bbf800ecbc3b310ec983b320ecd01e541bb1eb0be8c2cf30bdcb13658e810a9ec29e30a9d0310c86013620e5cc2a7c0e4cc7b82b750ea982d24eda620904b281f650aacc2cae1f907cf800ecac3b2d0ec883b230ecb83b300754079c7a02f7f075d42cef0bdb82ef40a9e01d7a0bbfc29e00a0e02a711ee1ed3600e5c439312281f00eac03aa400a6421048e47b82829dcba429047c36dfa5ac1242822077ce1ee98e810a0bc3f6dd6010a9d43af600fdba5042cfcfda620904300a7647041f3c0aaa82ca51f007cd400ec9071bd0a6ec1db31ef076c50c5c82c1003b220ebdc3b25142f740b3902f630b2cc2cbd0a9bc2a730a9c01ea30b8c42dab0828f90b6d81cfd0a6e400ebfc3b210ebd83b240eb901a441ba0bdcc2a7c0a89c1ff10ebbc2fea0eaae1d2e4ec122b0c87418048ac2af51e81e51e6003afc0ebf43afe0ebcc3af40ec803b210eb8438bf0660828ec0e1f438690a6ac38700a9e4386c17e0a8903aa30ebacaec00ebec3afc0ebf43aba0ebc83af30ebf83ab10ec801949064e5ca86322086803aea0e6b018200e68c6842ff51a217d1a3003afa0ebec3afc0ebc43aff0640e3d820b4851d03b200bea829a7233003af90ebe83afb0ebc03af10eabc3afe0eac018c2a2106cbc6ac0258c8c122c739310a042fb722c5ef0ad891acffc2b640aec82b63003af60ebdc3af80ebb43aee0ebe43aac0ebe83afb0eaec3aad0602600a6a029a50eb802f680ebc41ae30a5d81ae606b902a6f078b82b610a598306cb02c2b23923a0e7a57b82b630e87108042b610eaa400ebd039e90ebd83aeb0ebe5e0b3ed5bc3afa06a982b640eb80397806a9c2b652ad003af30ebd039e80ebd43aea0ebac3af60eaa43af80ebb03ab80eaa8296f745dc5b81faf0ebe42fa30a6802ba0642cfa0e9e83ae222c0a4c48f429a5064ad6b828f70a6883abd0b9bc3a760bd943aee23f06b8029730a6843aae06a9438610eafc39b10a5c83977078f41e2b0b0a49d32a0c42410e7fc29620b19d54870b3f03a650bbd03aaa182c651038b10ead82cfe0b3a4392a0b1ae5d718ec10ec82e5f18ec10e6f53c83abd003aef0ebc42de40ea8c1a340a2bc3a14c601003aef0e2841eed0eac41cbf003aed0ebb83ae30eb903aef0ebc560e5c839730e5d4397607bac38ab0e6fc30e2802bbd0aef81eec0eadc3afdb97d64b04296f0eae03a350e6e02bb42760e5fca0e98000eb883aed0b0f403190c01103923202c25f543109043a3db97d54b04a88397b0ead0397f0e68000eb983ae70ea903ae80eaf43a7c0ebac3aab0e9f502652730e7f13a03ab30c39b3b97c43b04287c0b0f82c67006c9754290438fb0e3fc00eb883ae3) (cond (Nat.blt j 31) 0x42dc38260b5dc2cb90ec902dbc0ec943b260750e1bb72e152410eab4262f0b9c82e3f0e6bc187806c881db8778003bb10eec83b6f0ee9c3ba80eecc3bb50b50bdd838240b5d02ff30b2dc3b220b6e83b240730e2a8f0bde02f6e0a2e81c6807ad81c41fe5076cc31cc4201eda86290418e3075902e3c43d00d9425041eb807cdc1dea4610e6ac1f28003bad0eeb83b6b0ee8c3ba40eebc3bb10edc42c499c2f720e0802fef0b2cc3aff0b5c81bc38a60798cb0e1b0187c0e3982f75061a0abc2ea40bdd02ead0732b0384bc38b407a942e3a2bc07abc1931075881d4aec2eef0bdec1f327a90a98c00eeac3bac0eda43bad0eda83ba20ee8c3bae0eec03b700f50b02660bdc42fff0b5bc2fee0b2c82db50ebf82d710b9f81b838a5288c03b7a0e6b82e710b9cc18b00bbfc396c0a19403194c410b9942e770ba8a1db652c10b8901eb20bae32db652c107cc84ac3fc18e8074f82eeb0fcb6580438ef06fe317610e812b5064addae90a81d84e92b041eff768421a0400ee883ba30ed803ba40ede43b7a0ee983ba70edec39650ec0a70bda0bb42ff60e7ac28630b5982fe50b2a43af40b6b4194387c1c3b710e1c42ef60a59439630bda4387f0e3d850e0fc3b720b9a82e7a0b8f71d7652c107cac1eaa0bac01bf10bb91dae90e810bac42eb70bb9c2ee80c751080400ecf03ba00edd43ba30e80a30bfc82afb0b2942aa606ed82ef40e1bc01d90d010bbd02f21003b7c0edf43b7e0edcc3b740edfc3ba00ee843b610e4fc3982848d88a02f620bfc02d600befc2ca30ebb83aef0ebc02d627c3838078cce0e3f42d3f078e01e370bdac38f00edd8aac2f6a0bdc4b0bd902a310b9f41c340ff1c98f63a596817440a1c080bbc470e5d41bf13614e81076cc1d2d0e2cc1e650a1d02aed0bca02b7e0c741080400ede43b7a0edbc3b7d0e207d2330bfb02fbb6c38a5074d038350eda020e2c838b10605c9f1f27f0610b8cc2ebb0b19def02ebf078ec00ede43b6e0edbc3b7c07c0bfac2d3b0b1f82da1690981d2a07bd41d3c003b770ede03b6d0edb83b7b07b0bfa82d3a0b1f42da06438360e18d0941d29081d3207bd01d3b003b770edb03b6d0ede03b7a07a0bfa42c7c0b680031d51010c75438042f3e0bb8000edcc3b740eda43b6a0edd43b770ecdc2f01dc2f380bf982fb50b4dc2c790b5f03ae50b4e150bcec2a787c38a40e0c8383f382d7e0aef4383d00d65350450eac01ae70bcf82e317c387e0e49438a00bcf150ea4ac10bcf000edc03b710ed983b670edc83b740ecd02e41d02fe30b4d02c760b5e43ae20b4d520e0ac38692860e284382f0aee840bccca842a7573b594ca410b5eb2eb596c106cc03aac0ebe01ae30bdbc2e2d0bdb1b0e1e82f3e0e484387c003b6c0edb43b6e0ed8c3b640edbc3b710ed943b310b60712b70bf8039b50a0b42c730a96528042d750b5d83abe0b4c4e0e09c386506bd829770e1a02d6b0a7f82a350ed941aa606ac400eda83b6b0edb03b610ed883b6d0edbc1bc890ad42fbe0e6cc2c71068b83abc0eaf8d0e09bb258ca410bcc82daf0ed8c2f300e9942ee406cfb661482410e1c82dd48201003b660ed9c3b680ec943b3d0ecf83b690ebf03b6a0edac39290b006b2210bcb02fba0b4a82fa90b1b42d70243860435063a48942f2e0a1c02e67073d0386322607dec3a438ba0b4b82f3b0b5c82f3c073e7b58c42410e094387e7a500d963107a58c42410c532180418e62662720639c386a07ed01e25a75d93b041cf70feda78076a3a5ac1003b3e0ed803b350ecd83b610ed8c3b370a8 0x400efac3bec0efb43baa0ef883be30efb83bef0efc039ae1350f02a60bec4383f0e0b82cf20b7d82b838e506a5040e2ac18bb06cc9db418a72ee435310a042fb10e39c182d0e4f81bfe0e2ec2f3d0e2e42fb30befc2fb20bbac2fa82ee0fc7548041ac5b02a838f107b88be4196e70be01d7f4400efa03be90ee983bea0ee9c3bbf0ef803beb0efb03bed0eeb439ab1320ed2a23330e0f03a310b3bc1aac0ece82df30ecec3b3c0b6b82ac38a4067442f3c0b0cc18ad0eedcd66614396906dcc29f40e3941ea00efc42a7b06ef42c6a986d42b04296c0a00bef83be12f93790a1a7b865a042f610fba7480438ef0bdf438b006fb838e66fb0b2ac1cb50639038af0b58000ef943be60ee8c3bbb0eef03be70efa43ba912e0e90bea838380e09c2da90b3ac3b360b7b82def0ecdc3b380b6a829c38a00e2f81e7b063341db30be982fa82f60beb42aea00ed963042e710e2c01d818f8062a9bd838ae064bc1dd5077a82f30c7da53a04286154a921a0420bec01ba40eaf43b677a87f806cc82ca7003be20eedc3be30ef943ba50e50e0d02ce70eccc2da67362ef0beb8d00fe96507697992c10acfe643290400eef03bbd0eef83b7b0eecc3bb40eefc3b720ef803be10e5fc3849a02fa20e0c02fff0b38c2de707f0e2d9b152ac193f0be902ebd075a838b906a07b883f1d4e0113e0bcb8392f076a82f28342f790bec09a018f0060ac1f313618e8134ba81d70064fc03f2dd012e8003bb80eee43bba0eddc3baf0eec03bbb0eef03bbd0edf4397b1220bd0bdf89d0382c0b5f02ffb0b2fc3b2a0b7883b2b0ecb02d7e07b0e2c81e6f5c38e5008754504021d50c10e1cc1a2c0ee982f7d0e2cc39b00e4a81da506fa8c0beacb061ec2ce6141e720be95195cb030bdf82a6b071b81ebc7fa076e48063ac18260b990a0bda01f600c86438051a41df207cc039b3003bb60edcc3bab0eeb03bb70eee42e438280b2ec2dbe0ec9caac2e75d96fe4b0439b12ac003bb30eed03b710eea43baa0eed43bb7)))))

theorem ok : empty (outer blk 32 620 33 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 620 33 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert x0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert x1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert x2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · have hx := x9.1
      revert hx
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · have hx := x9.2
      revert hx
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v294]
      cases h 1 2 6 <;> decide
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
