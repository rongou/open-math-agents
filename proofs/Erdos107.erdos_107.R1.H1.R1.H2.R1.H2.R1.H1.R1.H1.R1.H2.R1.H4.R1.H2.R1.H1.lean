import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1: CC8 linear-resolution certificate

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,true)],[(292,true)],[(1930,true)]]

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
  (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x11a71730ec0098755044d46c41d06c8a17812b1a11a20ef1a30f2073b7ca64a06d72992810750b7431804f74da62a04c0ed743804aedfa87a066150c641a8f965a045d401ac22b22c22d1eb1fb1ad1ba1ae1af1b016dda8f96b042f42ea14e011720ba8518044d66150ca411380b754380661d50a41875964b042d508601642fad7219281dc8f96b0520642c582df2a1281514e10868106f0b75318042dd44201758643a041b6590c82410b5321805460c8281b5ca83a0458c01f81b71e712eebfdcaa044ac3fadd6010ba751806dfb61281063843d92b0460ba84380401f10087421069d324ac1a84d92b04492d72a128112b006ac6ec38cd00dcb75043fb2d601331d364ac1303b1d0e01ecfda7a0401661e51e61e71e81a51b51e91671ea1741221680b71790b8c7d965a042a72eb65ec10b80a913207413512100a6425041e438c2e9d0e010fed878046cb7d94b042d82dd086010b8a74d92b043fb69e01006ec6f06ac78032dd0e0174ba62a0431d0860100c754404031d518175ba64a043f2dd6010cb75180432dd4e01170758421a0661d4ca410aad84e92b04314c8601c5da84a0717610e81843a92b0401aa1ab1ac1ad16a1ae1af139443b72de0106e00dcba3041f41b83dc3e90ee98a8106f0740750c43218042a1d2e98e810cb754806df65968175ba63a043b6dd201075321807fb6ea641dbe965a054ee98a810fedc4807136d4e81003ec5e85ec5f04e85a83f05fc4a43fadf2596810630eb421805c1c1b43b1b0da862806d3218e81402bc037218410620630a20740af16c0ed0eba548042bc39661d506410a70740a50a3003cc5c85cc4c85d83d05dc2bc02ea1d010ba8748043882b81c4d0b40eda658042c4036a18c1a63d92b042d81e81f8500cb74504f00b74320418d1987432904c5d3005a45a84a72d364ec1b43c92b043b72d6014ed5318ec10670690770af07907a141f029001651661241680f30b1782c82cdb00dca61046b4ca62a0401621211650a5cbeda7a042ac3b2d520107f5c3b72d201002f84f44f84fc5803f45842fc5883b01e884372ea42414524d4cbad96b042a81e50edd8a81500298c941183dd52e98e814c00b81371381390f712713b0b913c0e6074876210906d0fa4ac10543218041d0c86010a4321806e9324ec100eba4404c0fedc58043fb72e01c54d93b072eb662c1cb7d96b072f6a1e81cbd965a042bc19d52dd8a81da8e96b043f2d52010e4004983d44a44a85077cbae98b041e003b72d815952a18e81283e4d0733c01211220e112687d965a041f661d50e4187f965a041f02dd506010db75480723659681edbf87b0403b6d0810edba5806d35d8e81b4d863a07b5fe5ac1ed8f96b043b5d5201b4ed83a06ebb61e81cbed87a042e9d520100ecb42069f659681a7c965a06d3214e810edca7804b18036ea0c177b6be62c174a863a043b69d2010019839429419c026194c10ba865804bca8d96b06d32a0e81003882803901bea3659681853a92b043b6a1e010053212049282dd4860129d7698a81002ec1e41a02ea15201548321a06a0f64ac10eda85807fb6a4241edaf96b05886a42c183da62a040442c02c42c81c02d120b57d40aa0ba8758043b61d601ba8c96b06ebb7228154a862a0721f65ac10ba541806d321ce81547321a061cf64ac1002981961f259681383b721e01c86d93b040000000f042802881801c00261d9413801908481986210904021909410c542180401508481c5d864a0431d48601758632a061d64cac1d86e93b07fa4c8641001d01d53078000009f07fb658e4100ed96307b658c24100fedc4043fb71e0100fe9650530fecb78071f695281fe6210907f9950a41342e948601cb8e65b0769798ac10fcb878072ffb6a810018c19019400002bc106506600cba9306a3259681b8c965a043b2a1e010b8521807b2bf66c1521630b07f658c241018baed98a06ebb26281987d32b0725bb4ec1fed321904049300000bf055583fae9e010feba5806e9f196c1bac975a06e97192c10a753180429508601875963b05d524cac10a8754804020a00b872204e00cb875072dc8424100000007c1000005f0400001fc1000008f04000033c1000004f042a58ca01879632a072ea582410a8721805c86582c1 0x13b83e83fc0f937a3fd3a72e307bcbadc9b040372e941dcba84904bab72ea1641dcb8769041ec2a590e0143a962a077261da4100dc9670459c1fff661da41dc64329043941a45a45a8f9c5ac02e1d50116b0b8543804194f887a4f8083b60ec984804684ef03ae90e01636610824117eebfc98a04b0a742080725ff5ac14c616c0c03653e43e53e63e73a43b43e80e53e93a5373405add0e58ac1207ecea7fb25da410eca43806eb25d2811a8a4c962a0729358ac10adfd6210904033d3bc3be37c3ac0bd36b178006210304019041c1cb5d64b06d725d281fed64090725fb5ac100ed4ed8edcdd4e94ee8d901be61f592c1d9874290661358ac1070fd64329045947d04d0035884c10a8431804596df259281fed210907590c42410fba758041e82d4c42011e2bafec8a0458f213b4ac100ea0eb1e068bac985a0449803a537517269b0760eb75c00c94e90e94e98e9cd90dd0ea0c98ea4032ea54133232600cba75047e802ea1c01266dcba9390772ea5641dcba969047dcbb42a4c860100a9650042a5942010a96528042a5952011fb1b8dcb9329043b6e1e0100b9630043b6d8e0100dcb67042c40319494132ea3196c1267fed98690661f65ac106807b0bd0ecb7480402e1d48100b8742044ea61f596c1d9875490460b1239854962b05b0a8543804036836a32833836c2f72eb1331f92ba0098745061d258ec113333e2341e77c1c402590941853962b0610e58ac116013b1730a9854a62b0612a58a8154a962a042e10860100b854406e36952810cf37b6bd96c12a000cf0becd802a550e010ba954c62b0402e99501068cbad65b06ebb25681fed650907f5950a41cbaed6b07b27f5ac12e800cc8cd0cdb5950ca41f6543290550e58ac1cb8d65b06a36552810ecb87807b67d96c1cbaed9b04032932a2e82f832c32d2b72201ee0ba6438046846ac02590d410690edb53806d7659281cbd964a041ac1b43f41bad3658a8126b3c9909c099802a23213223233242e12f1325009876304a88c94abca8f2ea58e410096315058e4c8681639421a040258c9410da96580402a5948100962110725884241d96210907a5884241f96210906ea4842410dc965806eb25968100c9652040365d94100d9865043b65960100e9865043fa5960100f986507724842410edc65807b6484241fe92109040324c941dc621090403650941c63d92b0719364ac100d9325044dc2d0c86010fb4c4dc6904e06d06dc6948b85842ac5c08c43f83b6d0e019872109045d02a832dc8601123124125204a01d50860154ba62a0432d50e0100cb544042c832d08601220b4da62a047e08907e802362b52b62b72b82752a52b92372ba2642391230ecb75804032dd4813448ffb2ea641b7d862a06df698a810fec758046f07f71fb612811f20bd0e20be008b8ab4ab8abc9b49f4ac48bcac88f01a48c05e08c41a88c84d41dc032ea1411a9ba8c64b046807fee1f25ac11a80a84218045904cd0ea18a810edb758047803b690e014c02a1d4810a87538049f83ae1d601543762b042e950e011f707f0a006112d1ae1f41e1d364ac100d8745053537421a042b540ba531805453a862a047c428ca5801fc27c27f0a8743806d721d281743c62b047bc3b71d2011ecdc7f96b049a3aff72281007d49d09d49d88d09907d888c7e05d47c47cb21364ac10c2d8e484a86b8021d51411a61a45801f22712722732312611f32762201f41f51f6b74c92b0402dd5101b7d864a0429d0860175a864a045e6e9f192c10eba758042e9d4e01ebaf98b042e41d01bc1dad7210e810760079c99899c9a08988d87a09ac7d4019084011e81e99876419047a429c3add0e0174a862a042888d4678180186d71d92810ed06116e17123300fecb407aff71e81ec7f96b041dc1e001be23d23f1fd22d1bf1ec1e100b754204029d508100ba5460439c2e908601169a4d862a0459401b82372382391f722723b1b91e61741ba0eba878043982ea1ca010e6) (cond (Nat.blt j 3) 0x54e0a8802a151011385352bcdc9f65b04c904fbb23d96c116a12f2ee17c138c9fd65a0469405600785643f717e0075432041f1d0e98ac10f9543a62b04d014f53f1584827016c0a71743aeb259281014ed3e92bda6d18040c854380404b953853953d42d1611e9014dd4e13dd49c03b72d013f958298036a58c10d9654806eb6592811632252fb060a4d962a051acab405324f15360eba74804ef498051ee0d0943f0fcc1ecb00dc9630404af52e52f5304ee5334bd1281e326b186f029d48601520014b14b54b94c402a10c8117d163785b319484241d6521090661f196c1c97d65b043ec04a75265275284e64f622752b4b50710ef0e60b4ed9fc6b07b67f9ac100ec965043843c52ef19798ac1163106c4ba890128948595225235244e14f15252225264b04a40be47607113300dca81048f42dad0f18ac1275277513a42fc2b02b43803d432a613d72eb65d2811ac2e61ad1404fd4fe4bd4ed5221b75c1ec6ed33600ad1ac0edb738046d07bc7badf6552811f2013e924fc4fe00743230560ab0ad210ea14a810a8521807d9484241521960b0661fd96c11eb42da4d952a049b804f4852960b0661484241317520a050dd486810b431080404ec4ed4f11a10c5a371950a4117a011ad3a800000bc14a94ed46b4260a86548061e595281ba8ed6b049b7fb594a41437652a0404644e34e54e64a34b34e747200a987104eb48f802a1d50123e4bb0ea87580402a5d58123e1771a6701e89988dc1e43f4021509c100975450460b71fa108f490762bb17e54a872a041d261f58ac107c010ed2e92ed2a92fc1f12c45c46884d43b7256010ea010e52e12e52a12f47101e92bc5bc3b66160113200edc940439c023500eba54041b43ad50e01010cd2c82a92cd2d12d51c92886cd2dd1841bc03b6e88147b0e30717c7b81beeb65d681009760306ea318ac10f722e2ac00b5434042d50c601a5d974a045b152a60a81431760b07fb6a5a41821960b043f83b694e0153a821a0404254a44644744a843326026113e874962b045848dc01d0848122500a7644052a96148e03b6e9e0146a30d1f8fed641906ea3592c100ff91f51f91fd0f51b4ffd2890b10810850888ce9ee59281a7b864a0511b8069b8edc6a069fb71a81db9fc6b047d83fa9d601066eafdb8a0404754764774354794243ea43f00ed96507fb6582415210a582c1068b7c843a048ac2dcc86010e7873962b04c5d082810a873180403ed46c46d46e46f42c43c4713fb2283ef0b20b30660b91a90b600c64250661f18ac11e02201e2221ba9ed6b050d01e02d403e946846946a46b42843846c1693f7007643004bf829402a1d1011ee0af1be00843210472aebb7268107500dc97306d726128142dfed9769042b10afb58842410af00f810fd1805811910d296e5d281072b97dc6b0403bd43c43d43e3fc13d3eb00ba857050b43b6e16011fbfec8769041e003b725810ed974804e0ed9838043b6612010f30ec8438046171fc6210906e1f71ac1d97fc6b046bfaff6628100ec10bd0c10c4fbc4c0ef8a983c62b0560edc9880419ff725da410681b8070c84d62b0403ab42a000003f050a90ad0b0fa50b829cee32e61da41987dc6b04592e1318ac1283ae616010ec9858055984c62b07aff726810a9843807f721da41843c62b043b72120100df8ff43fa61718ac1985d64b040261514106a0b8583ae10e014c03793f83f93fa3fb 0x146467f4632e7439461c96fd3b048abf4c84241433c87d32b04062a6ab6adcb8763906e1f0cac1217630a05abc06266a56a66a76656276aa6346290680063212055c41af2e950e415a25acdcba869044c14f4efd4f80318c94101885a81a85a89a8d981a90e85a958bc18d8cd8d01a95ccac4c8c1b4c9c1bcca162ac575d98760907661d8e4107900d9875041e4dd58ccb3f96772f3dcba7690429d8ca0121a760a043ee88601bac962a072eb58ac12380fed63804b841d8a0fc97580558b65d50e41019cd9d58cd98d60f14703281663b916b654d32b0403594d410fba748056d802a1d0014f7d987439054f358c84241ed32109059c98e4066b66c66d66e63b66f670381e01e53f16f419c7a50e11a12b92d0ec4ff71f65928132132b5fb1f75b3621ed654290616a58a81332cb7d65b04462433b62c62e5f932285a963a054d02e14ca011406646656666676246695f31f2ebfa6c16215f15f86692fe5fb53100e63250594c84241da5e63b042e94ca01016fd8f98fd9819857f98b998978198d7b57854a57880190c84100432130401d8c941008632504018c85c1339757b03fb71a015ec0fedc98054a8dd09a372ea4a41dcba94904ae07ac3fb262010a94218042a594e012ba00c65450532ed2612602de7c18538968cd1e32eb1af62942e0c7321804bb91e52c4ddb1f658e81c7da43a050f8bbc6ecbb8ded6532904bbcb2f7cb8d64b04fd0eb17a4bfc1972ebf66c15e9c7d954a0767f99681da4e62b0578005a862762862a5f762b32862c2b64fced9876904a8aebfb66813a127b0fba43804ee83ab2eb592c13b7ed643290468327fb5a8126c3a80fc9748048f805a05ff6215bf3205a15ae32a32b1ccc4cc8ccccd4ce8ce7653a4ac143a015f97f57f97fd8816f57b55fd8896b16800188414127922ea588241325326327328629421a04025884c1621920b04bfcc9cca0ca4caccb0cb4cbccc0cc7fb650a41fed920904ccccd8da805f55f65f75f85b55e55f95fa5a45782b106b3e00fba8780402ea1c810ba8718042ea1ce014a25631ae879421a061e4c86811a12a912916d3bc5e73eccba9329045fcab10c51bccd002a58c0100b753406df258e81b7ca63a04fe8a9ca841db298842413e132650af02b4aeb9950ca412ba543c62b0428edf295281cb7e65b043b71520100dc95304284037294412b92a75261160c68ea1358ac12a32a41805e35b017818a80a8ca8805e33a03eaecaf65b072a3596c15a1016f95f15aee3b59681b8ed94a045ee50f58ac1c94d62b06df250e81016d96e16e55d95961e550e81b7c543a047a89f05c54d62b045d07dc8905ac89c9d3153b4ac1332bafec5a049f0a8005b15b3b8edc5a06ebb716810feb87804cb7faea5a4126d014b16ad6b16b56b95ad5ed6bd6c08a54e86911d8032ea0c12ff07300edcb2041d11b11903b6e620100dba910430e75a10e53260732bb23f0f21b8079221b5c964a04e9005265a55a65a75655755a95275aa5344e2361528362009875304dc61d658ac13a02e923a06a00edba60539819c036a59c1da6210904efc184c9c8e82e83f88f802995141006542704cc8f843f8029d5101b7c854a047bd623400a8654048aaa2e5968100ba8550489c2bff1950a41cba542904031884c100dc96506a3b71a81ba8dc6b043ec3f03a950e011660fea878043aa1ce010f100ea65407261cc241eafdb5a07abf71a810ea730807f7084241a7b543a06d5370ac10159d5a15a549d4dd5b13d88e88e08e71950ca41b7c954a049f87d1e)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x10e816c10f8148f7194c24137c217530a05fb407e47e57e67a37e83af2d3951a91acae8be59530cac1007521204da43a3f0c842410ea72180439365bf0ec10eb9658049929ee58a81b9edc3a04b95eb216e4ca813ab06401ee5ea5ef43bdf814c51edf89ed0dd002e1d04133700b74250407377b63ae7b77b87b97a67ba1795322f60a8752805ebcbd803aa61010a5754962b0401d508410054324043b65d60132e36b528343b725e013a336c00c9871042b82a9f30ae12d0267d0b00f00af0ef01cb9eb5eb9ebddb52b9cf064ea37b3a737137d2f70eb97580518ee7b71a8185b962a0692e58e814d437a01ca5ea0e81ea5eadeb5098e84e98eb44a02cc2a6152012215318ac1443b7216013a43a601c95e91e95e99d91ea5ccc59ced4ed938419d51d8ca814a912306dba8c63b059c53902a0c8601ba4c63b04811da8300ba54004f66101df9e81e85cf9e89cb50fcb8ccd8b90cfc077d77e7a17a253462aba7c63b0552a1ce810a7321804cb006fa77977a77b73947a77e728bac875a04fcddb10bcdb419892a20a90eb85480450feba48054dcec1488cf8ec83b2152013b9c85d62b0406f477377573347472273d73e985d62b04ef4ccc06f277177373172069ba57f9badcedcf0c8c3cce91485d82c172a1ced1000fd8650697258a81b4c963a043b29520137b2bf62c101daddb5dbdcae60f58ac1a4c983a06d3260e81b5c983a043b729201628195b329758ac13e772a53a962a043b294e0101b89d8dc85bc0c88e950c03fb2d2013b86b9c87ed6b0406bf73e73f7606fe43f6e07636ed6e2008763304383725d8e41fd97639072ea18e4172ebafd98a05abc3ee9520101ae1cddce1ce5ced0e1cf09d90f43ac77212a1854963b0402a150015e2729c97d63b07725d82410a97328041d006b27317337350b3141cc1c806b17307317327337207346b27356f13ae72752e6b723a0ac24032e55c15ea5672773b20ae6243600b10b23620716f50700eca7580661f58ec10e17330a86328042cb6618c2410b00a64e20ba721805cce9f258a816f201aa5ca1ca5ca9ba1be10a5cb5add391aad39468c7007643604025d8cc1c987639042a01f8be5bbd28ccdc1e12f118b2e9d0e412ba4b86f92a26f64ac4b0dc876390406a37227237247256f27267273a02fb44bd8aff261d82414b8063062987c63b0718c842410a52a300a8746051d881a96e5928126e5b70ec1984c32b0770c84241019e9be5be9bedbf1ae5bf5bf8dddaa0bc9889baee9f71ac14352f62af0dc84bdc1cc6019e1bddbe1be5be9bedbf0dd4bc0d6fd6fe0eb98480696e61281a9edc6a05bf5b981bcbcff718c241019cdbc9bcdbd1bd5ac9b89bd9bdda859d42d4010c85813223232b042e2a7b85c62b06ea7192c14656e42b60a9432805198d8002610dc1983210905d849632a041ffd8c84241984d63b05acd2808d9aed1fc3ad486014a947cb5c832a07b23d8ec12640ec874804a204471463cb8760906e1f58ec11440198db91b98cdc87609042a1cca01321760b04063f6be6e03bf2b326d725ca816e701af5af9b81b9401cc84c187c732a06e1f18ac10087326050db21f58ec1463fdc96090771fd8ec1dc9f63b04c86582c10edc75805d724ca8101ac1ac5ac9a81ad1ad4edb7258c241fdc9639040318c80114842b6b6676 0x1c7d953a040060e418b8062e418ba062ec1878062a018bc060e818bd5360619d2c53f89ed6c17b1ed80366184133033100eda9505fe81c1a84b8cb91d982ea1c2016a12e57660609d1c8032e1d01dc98709057dc3a03b95b4fb50c5a81ac13946a999dbd97e41d50ca015255693e8dc9610905feaea7196c100da8550420af77d0b056a0018ae062bc18b006b26e879532a04a0f52611e423da85d63b0695358ec1c95d63b0403d94d412652e4365954d63b06ebb65681409a4bef29758ec12e87bd1f11f31f4a7c932a0400629418a60629c1864062a018a90619418335a61f600c9633047d959216a5868123b061a402148401061982a5486010ba82180452f36606daabfb258e410a000eca95053841861ca8d62b040061f4183b061ac182ab8e965a06e3b19681b8ed95a04853853a190e4af889ce061987b82a5506017efe96fd3b06553b4ec1bafe95a040187b8c954a040061c81873060c418206720ba8418040215048114ad4acd0c1e9b25758ac1954d62b069f25528100186d654d31b047e7fb4c42411bf060dbb1bf4ec123501fa01867061a01869061a81827060dc186b7e9061b1fd9e90af96f02c98d0b959916b53f91424060c51e11e47a51e93f3661d4e41060c568faebf66c11000c840c11341a61f81a507f4b594c424137e3fb66637c061a5bac7c81830060c407e30618818630619018220619818677f12251bf7305a46e35681e24fd4ff0e1b74c63b041b83843fadd201247c474ee37c00d652504cdd3ba61fb5ac14a27a4368bafe98a05b96dfa596817f152b7f40fd4b4772c85e62b0407bb060e8183b7fa7bc060fdddc2a194a01146e03cdbf00370060e5fe0183d32b0c41bd0f26fb01ee0183736f060e018397f70609c183b060f1f99ee87e859de4684695743ed3aa5ad5af4a91236e4567246e53b045c6d1c955e581b74f20b60640b732832a0a76528060e594a811ba0ef6f801ed41834060d41836060ddfd01824060e14d418391241761e817506ffed6539044169060e4183246abac984a052d51f5c8dbd5aeed325ca81001831060c818337f0060d54c86892dd2e1fdd2f8c8c6fd2fc18211a633a1a516146a0ba001830060c418327ef7ff060d1ef9c90fecfe9bc819612594e814bc4bdb87c65b04c1ed1620a8532804316252e17e17f7f33203367ff13d2fd7fd0b674a962a04ff16dd9b8d2b046f0b800182a060ac182c7fa060bd4c06a86f858418220a9b85c63b0429d4ca010b27fb2f90eba72805fe1d2a0ca8100a8720059a0aab21758ec17a25b016f17117287c932a04006088182306091f89fc818260609dec4794018c840117e6ef6f0563dc96319046812edfe0284d4da857a02acbc4fc5fcc29403f659412f30a6fd6532904ca4ec1ddf21f596c14205a900ca84004ae859e93254a8132701dedfe8cc9fedff1ee9fa9ff9df1ffdea5cdc6f43b724e013ed0f90f52f2c9875390511756e6084321805b9b261d0e41cba84390402a1d0810ea8748055acb9073bf3f1254c0f84ba8b9c029d9501a7b965a069ee196813783793770fea748043ae1d2013793bd01db9fb4c95fb9fbdfc1eb5fc5fc91addf0f98f9cb814aa1e594a81849652a045adfd03d81b085d94281075fdc650904fa007697e87ea7a87ec777c932109044a44a21e594e810e7) (cond (Nat.blt j 7) 0x419240668c19a50658c19a70649418e06a92ddb818e1063b0cf09201933062a6e36596810c852180432e152010659f2e365ac1863a90b042e18ca0100197d065fc193c066859d1ac01932672064ec0065f0197d065f819a046d2ed0f9064ac196267306580193167166ffd6543904ca45f0bc04d84ccfb84880063e81979065e8197b065f0197e3f06ee061b8dd16b003661cc162d67036ed8fcb7a051bc192d0ecb728048b0197222b08193f167001976064d4197a6a5228064bc0063d41974065d41977065e019790639989c18697e15a736a0018f4065cc1974065d41976064cc1963065dd9d018f5065e01922063dc2f12f94f0db803fb65415325a3fe98769054bc2884b8f0096534059c99d819203305f74626a04367f85e373806a7b35b24ee16622c0608432a1d2010da8748040372a1c1062b32b6596810618418e30609dbd1da818e22211019661ea1be61d8e41064c818a4064941b297658a810018ea065a4196b064a4f9dd9be61d4e41062b818a1064bc18a3987630907fa58c241061e8bb329fa5ac10ca7548040063901963065901965065981923064cc1967664063948f802618cc11836ea1e017f172d3717f2062cc0261c9416a40659c5ed2f9cf48dcbd09dde8da981b42e1b5b3250c93b8ab92e81b82f0388dec1877a8d932a04037294c10628988c0062f8193d535064f8193f0658018fd064b4196163e0658818ec6f932026d6b2060c8183a42806081fe1f4ad062c818754d0bcfa53ad3a92bcaad2fc9fd382ea7592c127d6b45ae32a1772fc12a063ba9d65b041e418c4c019030658868c19644fa7391b9548632a0419341b4064c81a85dc0064e4193b064f01929064f4bb49c01989e04d946003724cc184d932a0418706f00610feb52804867c73473357fb5ed84a05af5ac4025d09c100fed85052c43b69d601064f3a13d8ec16e516e9fa12c122700192f064c01931063fc19342f217f7446fc0649c7e9f064945b0ed0192277222674a932a069f64ca81061a00064b41930064c45e06d4a0018ac064ac192c064b4192e063ac18fb064bc1930063b0032a58c163a0c96538043258ca017b03a32e823f0b7532805c94ba7b67d8ec1063f979c5c844b4a5d963a046060fbe61d82410c99899400629019230649419276244752712651b4264062f661fd8ec1a5d932a04183a0eda5480400648019242e20cf946cdfc03ad0ca0100187e063f418fe063fc1920062f418ed064857f8187f0648818ac06280fbcea52ad2a98e91bc026180c126a4b246f23e321860b048f04d83a4aec037194c106b5a90a95328043b94c6582c10639dae44063bdbd8187f063b52dd1945808c48bed724ca81ec9f63b040063d818f7063e018f9063e8ae05944063bc58c5cc18e92a97fe7a2ba9d63b0552a4ca810018f2063d018f66bf063a86f614e582c10e812e063e018fa0018f0063c418f2063cc18b0063d018f5061fcacc9b5ef5ef8250c86017be6315f5fed9439056a4037250c14a80a8741805df4032590016607e00edc64804ed5eb5e9589c5f8692d325ce812693bbba9c63b0459de905a51d91d55b05a03b6e92014a80097327060ca582c10b10a7c65d62b0418eeba8d65b06d3194e81063ac8a8413e060de15318ec11ad76e432754963b0418ba33e0bf0018bf0638018e10638f21f58ac100c874204183666746f2ae417320a042d504201060d418b56a8062cdcf15e1fc45a0f94f9cf980254c9415b1 0x10019ac068ac1a2c068b41a2e067ac19fb066b41a30066e819ae066bd0c0fb8933b07e4317357367383fa73b73e7622dc993c42e90c601a4c963a04b940372e841142063f41960065f018eb0638c19612bc4a376a06098fa0197e3ea129124001a27068a01a29068a819e7067dc1a2b066d819aa42c3ea141e90b5cc5cc8fd87722437062e0197987c963a05b85fcc18230669018f4175064b0f98bc43214ca01065b8f800066941a24068941a260679019f4068a019a6068a419b30669cf9c0190c90107672e7360dbf819b7063d8ee818f80c743280418b36bd0019a2068841a220688c1a240678419f10689419a30689819b0064f90981d01a109dcadcb1cb50a4fc1cc5cd1cd5cddcec1c46f8f8658c842413e22018f2066d018f3060f418e5063e018e6063d4196f321a90b0418b0065c4193d064801860065ff15364ac17657fa061a418f90619c19bc3d0eda86390764c8424107f063cf2eb64ec106788187806691d6e8ca8100197a067e419fa067ec19fc066e419e9067f5be8197b067f819a8064d8ff8ef01b0180ffdc8dc91c998864c2c16ff72772872c00f976507fb64c2410bf60187e0f05099802950c4100754310418e4b74c93b05eec1836321d724ec1063cc18f4065c018f7edbf97b0418fa1c18a2064be1d24cac1748632a0402a18cc15fe4c84241064c6a1be4ec1064e577bf064ec1bc18fa066cc1933064c80065b019eb067b019ed066ac196d067c0197a065bde49bd5bd9be1bedc881923064fc19242e006585ea8196a061e03b01926a4c862a0418fe2a6063f029f29f65ac1063e4dbc50a31819b00668c0065a419e8067a419ea066a019ec065a819ed065dc196c6cf6f26f56f86ff06788193a0da875804994193b06480aac2861db64ec1064f019ad064e439c19a0fed86390697618a810019640678c19e40679419a3066cc19e70659419e8065c819660659c196859bb5bb9bcdbd9f84196a064a4473f064d418b8064dd2b8187e2b8063b1f881962065841938876c93b05de4da2e9f65ac10019610678019e10678819a0066c019e40658819e5065bc18fd0658c19640659536ea6eb6f3064f0196a7bf061ec18b5062dc18fe2400658019bf0678019e106788197f066bc19e30658419e4065b818fc0658926ea6ec6f263e060dd8fc18a4060e018b70629418b406c064b818610ba632805ea818fc7fd668631a90b05c85c7220dc8c1829060adcddd618c68172d14192a064800066f4197b066fc196a38025949016e57210edb5480466dd72a1b64ec1065fc18fc0cb521807fb698e41b5da62a040064d419b4065d01936063c432e1960152e1b64ec1079001932066c419b3065c419330658019355f79876109046c0cb401d8c5413766af0019ae066bc19b0066c4196e065f819b2066cd8b0193d064c4dc59a8cbdc00cb977058b0032e9dc10609003261d411fd62b00ca87004186f37662d0608c1928378631379632060b372e50a4163300b9640043b6d92016346e463551dd1095e91bb43d99a18f823246246ad0019a60669c19a8066a41966066a819ab3661019ac33a2bd336276061eddc818ef067361362159e99f19f82854d0bd1482e364ca810cb8218040)))

set_option maxHeartbeats 2000000 in
theorem ok : empty (outer blk 8 620 9 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 8 620 9 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · have hx := x11.1
      revert hx
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · have hx := x11.2
      revert hx
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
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
