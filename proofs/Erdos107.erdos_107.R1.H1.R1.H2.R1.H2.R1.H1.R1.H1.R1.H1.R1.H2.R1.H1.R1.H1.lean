import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1: CC8 linear-resolution certificate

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,true)],[(1400,true)],[(617,true)]]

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
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4022e22f23e1bb2312617857c62c725028d0f54524d454022d22e23d23e1ba23f2302600a96218049876ea592416c321d46016c1cd587cb94a061fb6d281db64329076e50ca41db43209061f2d928185a943a040250c481ba9d64b07fb590a4133b2ff5ac10e6ca9ed6b0432a546010ca931805464c8281dba93290401fa2291a622b22cb96eb4b07ae7f5ac1096431807f590ca41fd6210906e97592c12280cba5180421d442010e875180402a54481519620a061fb592811e7007d47d87b07b47f07f45e47f87bc7ffa7fad28100fedb00403fae50100feb960403fad08100feb440403ae50c1b96e94b043a50c601b9fdb6a0403b6e481eb987690403aea44100eb9630403eea44100fb9650403ed91410fe43180402ea50c109642180403fa594143edb2a040190c841280261d1c1743962b0459421d0c6011680fe06fc8feb4a043ea1d6010fc875806a1ed92c187cba4a043b83c801b51b6000002f045d86b06ec6f04e06f46b45dc6f86fc5e00261d0c1439742a0425d0c60100a97400402e5d0010074321050dd94a810cba748043b6dd201873962b042f863800c84081076210804e1340b313c13107516216f00cb965041df72d8864107b0069469859c6b04a46b85f86bc5a43fb7160116f0fc00fed66075bfb5281169ed9876906ea3592c106d12d1341290c543180717661281005f45f85d04fc5d46906985d85dc58069c584198e17b1641320a8731804f130129054310804584490c5d8828113406216a07e0ecba58043fae960143b972a05c86582c10f5bae984a042a1c86011650b3872960b06e9f58ac10b631a720a042fc398017017113216817717916913317a06013a5c3e40210c4810fc00a874406a3fad2810700fa831804036e5c4113b0ebfed97690403b2e481a8cb94a0403b59141fed6329042c003fb2d4100db653043fb2a201a8b653a04400ed62505c1320f40e4009751204016616900db6210650f58ac14b2bb652810ca431804013a13b0fc1321611631330fd1640fe0f4a5b984a044a43fc3bc3b401380fa13013f1600bc1610fb162009754504021d50810875428042a1d52010b87548041d03e83ef72e1da4113f0edba48043f432e152010e133f9884241db621090403994941a43b62b06e5f996c100ea4320550ac3403aa11013500b60f8490e1d4a81843b62b07b58842410734950049449839c3f44b04b42a44b80261d9410e712e009862304019484c1539621a041f8025d48c1db9752904286a2e5d281dcb96090772e54a410fea848042a1086010a7067a4b953a043a00210c84184b953a04290c42010600edb8480440e6318620a042906b8d653a040b83d62b06e1758ac10cb831804c6148281003b43b83903943d03d41c43d839839c3dc2c432ea12010cba868043b2ea2010e60feba88042fc02a6108100a876104198397ae9d824100eba4504215086010a906d432760b0432e90a010cba438040150c841543962b041cc1ac3210c60100a4321050ea58a8100a9540041c000c84001dba96090432e952010e50693bfb594a41ba7d65b050e9d4a81752960b0450a5ba3d62b06e9758ac11cc6948281002a02e5d65882817cc69d4281bad653a0432e8c601001b4f0fedc880403fb650100fed96072365d281ed975290765fd96c1087521807d94842410028828c1eee5fb5ac1cb9ed6b0432e5d201001f81fc1801d8294298000027c10a60760600a70a80610a97518042e5d4601a9feb7a041a940cb95180610e58ac1b95d64b06e5758ec10843108042a10c601095431804254c8601531620b0450875318050eb7532904006e06f065401981d41dc19c1a11078481e8f543762b042a5d52010b975480401d50581068a9edb7a06a5fb5ac16019136432e61201fed21090505d88281849621a06dd7486c10a8410806a2dd528100180184000013c15c1981a180edcba804025d88c10854318042950c601476ea1da41eba876906a16d92c10edba58043fb6ea0100feba4043faa1601a5b974a06a1fb5ac1dcb976907fb5882410cb98580545d88281859621a042a14420100b3000000fc1000005f05000987630432ea62010cba858043b6ea20185a974a076ea5da4100000003c1000001f04724a0096320041d8c82010094323061da50ec10000001fc1000008f0400002bc1000006f04010c84c1759621a05d4e58ac1dc621090414c84201 0x13ac3763bd3be37700edba20403b6e9010edba3804a803b6e9e013ab37a06a00ba4310432d0c601a8b431a042d0c42010ea4318043b6a06012217c7b47b8cc87bc3c84bc2e10c60133512f33c005431204ce0ed058ea16d0ec1302ec1ec2f88ace2f816d41d64c8681376413cb4d62b049a135aa3b65281cb8d94b04a9bfb64ca410cb875805d46582c1b87d93b04dcc3b6e160185b421a04037b76a1f6dac100dc4e80e84bf4e88e8c2b42b82c6a3b5928113f759421a04e8c02e50cc1dc943290402590801009642704032e5101a8ec94a0403590941a7b964a06a32592812ef1720fecba807b27f5ac100dacdb06e0cb4d8cdc8bbcd90cb8dd4025d91c11ba234cbd964a046f48d8036e59c10e9a87b96b04f26a33623f00d98d9c6ccca0cf8db4ba8dbccfcca4dc372d0ca4143b962a04036e59411c41b322d1b72312320cccc032e51412e326538bbcd2eb00da0da4da8dacdb0becb8cba8388bb46e403613672e436936a1a41a52e91a62ed081d01d41e02ac49cb844c87e4033f366369ba87649046a03cc4bc03642e13663671468901a306312f00db4330448ffb50ca410731f51a500db6430403391a62fb3313603612bd3622fc3631a92231ad2242252262272a327a2280bb36622a23c2bb00b97440421d4c2012e823e2e423b0b02602302e02a400b9840049883b2e12010ac09a26422a26000cd0cf4c97fb588641539620a048b88e8bf803fb29011f7feb8769072bae128100cbccd4ac8cdcce05c85ccadc5d0aeea1ee52c10620a8750806a3b6d28127d0b92fc00bce172dd2810eca858043fb21601ecfdbaa04032532632c2a932e2fe32f2e900edb66046f86fcbd47fffad94a41437620a04bdaa2d95281006543704ac0ac6dd758ec12bf2b32e4095430804b9caa0bcca984a002bf32432700db623042a87c4036e514100db9470403690c811bf1b21be0edca88046d8037291c1ecfdb4a0710f58ac10ec43180402f32f42ea2b52eb2fa2fb2772fc2ec2ed2b62fd2fe2b700dcba004036ea4c100dba9504adc0372a5c1db987690432a1d6010ea87580402a1d48100a8754042a1d46011b6dc98769041e49f0036e9d4116d2ad13f2821d0860112c17913912b27313d26f16b2a00eb984806972612811ac16b2b41e816c16e16f731960b04989a1702b40feca58045c05c661f58ac1171caed98a048d45deeb65ce8100afcb94b98b9cba00261d141874962b0661d0ca4126400b74220429d08601007431204994036dd14106913ca8ecb4a042a45c04b48dd45cc82812a716e2aa0a7859431a0402b32b41202aa2752ab2ba2bb2372bc2ac2ad2762bd2be27700ba98704032ea0811e62ac1e71e82ad0edb988047a47a8ab8036e994123823b1f21274c3fc02a5d10100a974204a8c4844887a89c87b87bc9847cc9887d8ae88f8e0eb9748048bbfae5824122afecb969054c6582c11f3167cb9d65b047cd0ee54a810ca7548047dd486582c1276222975d62b047cc7c72bb65e811f3fed9529047deeb654e810089068ae5f596c11fcd6521090402742752a42a52212a62772a70e20e300743140429d0c601008754404021d5181007541304029d50410097541040150c401dba9549048951b43d62b04e00a97520432a5d6010cba75806e9f592c1dba7649044a01d90860107643180402590941701ba16a59281ca9fd6b0418c3f29d601126a7cb64a04180026d26e26f27027127318214c8601008f09ac7a0036e9141c8edb4a042b4b009a09a47949ac9b018003b2e4c12c018c84010064212044c44e418b6e58c64100b64250616a58e8115d650c6813323ae5281203b21d601) (cond (Nat.blt j 3) 0x4de02a5442014ac372472b95d21b052aae1f58ec100b9850044e004b34b43204754ab4ba4bb4ac4764bd009764504c80c88ed499899cd94c98036e5cc100db97505283f6e5da412f22a72a03f93664a136a36c1af1b00c8f46cc1bc3b50c601012b52b92d10c52d92992dd1c4ea0db51f91a0c658828143cb97d21b0432e4c60143b00db935046ac036d0c4146816e43c1a44364694320097510050bc04a64a747d46847e4ad4ae4af47f4a04b046a4a446d43b23543a23732c46c3281c3c8c9c9f48e0aad0cc3807b8cb83f2e960142e2f843f2fc32a32c1032d086010f816108c841b8c9cc9004aa4ad4741b12310630128928d1911e92a51952b32f66128132106b07c4723650128128529d2a12a51e52a92ad1900190c4812342612320a7621804047d47e4744754a44a64764774a74613b34793b747b43222c43122e4622304732322e20e922322f011f11f51cd0f91d128d2910812951d51d90fd29929c3a86ad1e83887b0032ea1013b04763b20fcba88043ececc02e1d8c142242532b3bc2f100832100432e0860107906600ba9670522bb2bc1fb1fc1fd2331ff2202224274a32320a5321804c2230e900b43140429c2a03c402e904c10a9ba4d62b0658ed0ac100a4310040358c9412353e4ba5d63b04ed88ecef09d0ab83fc9948802a07fd0ca582c175a421a05468c8281272011851891c4fb91cd1911d0d948d91d88dc9c48e09b0ad42d8284986e1f592c126e0a30fedb88049b90e54690c281439620a0402b242743d46c46d3e946e42846f2b543b1b91b82b93a22ba07f1253a63691bccb9fe6b051c4c88fd4808eece3be40042543b46a3e742646d3ad1bc3ae1bd3b41bf4343e01f11e000edb420403b6d10198edb4a043b65d2011ad00fed95049a803ff4354644654204674680b100b4312041c0032e91815c02cc840100ca744043b6c8601132ffb66812f93a1428ca7d65b04e9c03b954ec3f9948241087520804043243327f4293f442a43943a3b643b42b42c3f543c43d00ba963043b9e85a962a0402a588810a3006321204019084011f032800b85240432e98a01063dba64190478216e58e8100a96460541e406226e4352ec26d27c0f2cbfd94a072fb65281cbd974a04019485c100531010765ff9ac1d97e65b07f9944241009b10990a10a72dfb5ac11098c9c82f85fcdfc02e5d0810ba00cb744041c002683f23f342242337f4243f54254262611a01a11a21a31b81a41a5009754304015084011a51a6076521804ea40259494142400a9650046c9f168121ee592810b96218046a86dc03ea3eb3fa3fc3ed3fd37410798684fc8b1b938cac03fb6d01feb4329046b003f03e73e83f73f83743f93ea3fa3fb0640eb4318061dad0ec100cba44041f32fb592810763218076e90ca411bc0096325061690c6811af0a94318046b47b86d46d2ea7b5ac1c87ed6b0479cbf43b21460100b64330479b590c8241ebfb64a0403fad9c185cb64a07f990ca411b727cca9e64b06172a4e811b71ba1b900eecef08a0eccf88f8ccfcf90f94f98e883c43cc2a1d4e012a716b00a76500418cf98a8c32e996010663e71fc1fd00dba63044a46e4d804f4037299c13631680683bced64329041dad0f18ac17003b33b43753ab3ba3bb3373bc 0x1543aa616012e43a616d8ec157f37656ed654329055e6a31d52810ef0ecb748058787567568069dc75329043a9d5201eafdc7a0405b35b45755ab5ba5bc5ac5765bd5770735683265671ed578943b62b04557bfdcb629042f55fbabf726812e9016996d96e46c86985b64b055dc32a6160157acaedb9a04a949f01fea32d9281319016a96ad6856c56c96cd68d6d15b939d5bd3ad4f94fc1f832dd520156207f0fea988043aa602010ea981805914c42d4d25001d4c58177edd4ca41581efb2bedec12fe016a56b0a9ccc003594941476743b62b043b5952011f63f5f65432907abf6d281db7f65b04053d57353e0d1dcb620904dcc537e0003f6d941fdb620904dee62d88681015d55d95b13e55ba62d88281fecb62904b241abf6d94a41feca769050c0329d4601520ba7532905480056e56506623e00ca98007b2a1da41015ad5b158959261f2dac1a97cb6b04184180990056856956f4ec5715615723ac3ad4f13ae2b14f5987b64b0402a1910133787edb6a06a3b6da81a97db6b043a1cc6012770ea9758061ea58e81a9edb6a04053e53f53552053656556753753852156852200dcb97049c09d83881b661fb5ac114ab14dd1c91cd4e11d94e93c4bacbb13c0bb5486e9f6dac10bc53832c643962b04dfcbc4b80cd0bb03b29d6013f733c2f3332014e14e54bd3e94c14fd5854c53ed5893f191f41f500b4325050edd8a8100db963047cc03b659410ed975804036e5dc1441813b14901904d52ec2901992c92fd1d4b9c3fae620132216016100edb46048f8937e3a000c8744041945aea32dd2812252374f34e24e30c975480772a5da41c97ed6b043b2a62010fec9880489004ff52052f4ac53152253236da97b64b0402e5d141b97db4b04dac9b92a8bdcbe0ab42a5cc6012714eddb97329053e09bc05225234e44fa52952b4fb4e552c4e64f24a3292e0ea8b4b600cb7450539cb4ef366014814853e149d4a14a53e54a93905d0500b9765044b1b4b52e24ac4b32b54a84e5a5b964a072fa612813a5013f13f52f93d148d2814953d52fd49938002e5d8411b9213ad1f1b00cb9630402e5d4814af47f506b4e843b2dd6012fa4ac3bf4be4a14e64a533d33e0b74318049806e72df592c122b37b2f913536d1ab2620ec9858046953a868498804f44f54fb4784fd4ed4fe0ecb9880539451a20f61281cb943e0aa098002dd0cc12e313133823b27a1b44bb22a3774e723e369013c53c8cf92cd3a53e13e53e93a92d13ed3f12d403b6d90107406b1603e04ba4bb3b747947c16947d368585905945a0c2938832e5d60117e060db97609076e5d92412bf2a12e323a2e5064b97d64b04cf0d836dd0ca414294350f0cb7d65b052a91f92bd1e2a17592c14734be4712e62f3b93d62b052e404e74e84a94bf4ee4f04e04aa4f14b73ea46da8b975a04caccb08bc6a0daccf44013b53baa2e592810f127a2a7012952ed3a93ad19d2993b53bb72e58e41dcb964904f94258c860132037b2b8cb8d64b072e7592c113f0b9431804907116122985b431a052c404bc47d4b34e243f4e447e4e517700cb845044ec82ff32022317c00a9871047b87c07c4cf802a5d5011ae32f2ab2662244b73b3)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x10e20a563b63e63f52a1cea1a8d18006b16b26a86736a96b86b96ba6aa6ab6746bb6bc675062216984816f0bad4a52a9edb4a058e5588f983b62b0446a043d32395b431a04acc795066267363c12145c1f8518320a0406ac6ad6b56a56703ab006210504901aa9aada859b1a89ac5acda8d69d9b5ad19b96a0ebc4c54955a8ea548d99485306360943108056d01a550e18ac10b706a0a98548042dc3b85f0214c4201065537621a0419a52dd4e811bb01a8da919e99959edaa989dab19f16819f5999ab599d6856c14a82a60c60198b653a058c58c8e8c558a2402a61101a9b754a058a18cd9918b43caa56dd2c1307a0d019f59f99d18fda999d998432dd06010f4318e151d88681342150420116f0ed0ee019e59e99c1a81a899c95d9a8d8f55dcd95b731a041cd061882810a98418057fe62dd528162963a6230e800a9545042a6146011bd518430a04067167267867a66a67b635103a58dd894067067163266867767966963367a6346250633e30656240e52aa4f6636302fce0f70edca58058ad3da972dd28106994b731a0772dcca41019ad9b18b598d9c97bd9d19918b99d58bc02e5d4c1975d64b065d758ec1a97d65b045f94d17e1a3ba642f0a86a3b2de8100eca8206a3b6de810b3067079dca8769043a92f81903b7292015f24bb5fd56d087310806932dce81b73d21b04063e63f6356206366655e2667638621668065280372d8c10f90704650e87548041b908d499796ea50ca414a05e857e4a10f600c8644043df23b6da8136e42206e87a964a061f2a5281360ca9db6b0406356364a262c5f762d63c5b963e62f5f863f00dcb67050943ba5d6d92c14794ff5204784a75746226605e416ea5d4a41a97b65b056bb6d948641017c589d8d96cd7c98e432a5d2010ea974804e802a5d06010a126607b086147e81981b81c01f0a3c95bc07d5b8532068018ad8b17b588d8c98cd6bd7b98d58d82d42cbabf6e6810e17d4c064e80660625b6212887c97d65b05698eb006286295ea62f5ac6316216325ec00652030578c7d42a504201182f5b0edc9880594e3dc97529041803b25d2015af6d6cc2c832d94e010188588978d7e58a97e97917941901942bd1f32dbb4ac194b631a0652d94e812ee4bc4775b9c63d21b056b548ea1318ec15a8017ed7f17c97d09c041462350761cdb805fa5fb4675f16216226235f36240b34680974218051a51b11b51c064ac517a09b802e50c4198b431a043faa0601230071fea976904da005f45f55eb5fb5fd5ed5fe5b800a9846056808b6e610ca410610ca9848043aa612010ed9848041916a261f6dac10eca84805688ef96851cd6c96cc18060d1d11c96f2a1f2dac14f207a2bc017ad7b16b578d6b81d41c828a972d92810f6329ecfdb9a0405e85e95aa5e05f15e15ab5ac0ecb64804906e551b96d91b005e65e75bd5a85be5ed5ee56a5ef5bf5a95f05f15aa4ffba84329042811e15c43a10c6014764fe5b343c00e8744043aa0c60107e3b3521fb2da8100ecba40403b2e581dcb63290772d94a410b498b654a051eca5750b1 0x5fa5fa9fadeedfb1fb5e983c07dea32d96810e20a85438050dd886812324216b20ed9858047d0ba828c842010a54308047d10dc842814b50feca3807661c86413f5a3c872a0407b77ae7be7bf7e12261a532d8a816f3203b250e0177e1ec4ae4f422b1ed6bc40185b84181abc07b47b57ab7767ac7bb7bc7777be0e223ba74b62b048882da552d8ac100a9746042a50c2010b26ed0a54218042a508601437610a048b8881dd802e50841dcb6109042a614e014a32002a1d1816b0554843b61b05ad0895cb84a07f6e1da414e50edc958046f52f83b26120101e8de91de9d95dedea9eaddf1d99eb45844d69725d281a5cb84a044d19eff72dda412cc6a7538421a04294c42010ddad1b87bffb25da414b62a901df1cf9dd1e8dcfde99dad1c9db54a8fe6972d0e810179ddc5cf1dc9e85e89bf9e8dcf5e902a029199c321d520172e6bb130356f97b50dd9468116b1ed2461ff1f9975b62b057b59c02a610e011bb984b62b05e1f867c2ac1fa26898cb74a058c85c06b05b05c8077377a77d1a80cb6548065f2d968162f1f416f1a91fb1f61f25e701dc1dc5cc9da1bd1ccc6d07ff6d9442412261a457616b62ddc97519046985b0076d76e76472f76577477577673077777806f00874320421d0c20106e974b52b051bc036d89411f000b6205047c8036d48417381fe1a117c06c3a34700ca843804c148f5891f17e0ec973804663845383a962a044d772a5964120076976a76b76c76d1b743d0ca9738048e54739621a058ccc3a0f258a81fed5219044bf25bb56c1739652a0407327337627636bf73576576606997b654a0550d886c1d6543190550d842c162a00b61010420c842010842108050d484281b97521904c82129d4a81a7cb65a0471a542b0ca95480489c3fb20e01ba952090727b5968183c952a0407212210feca78043b2a0e01a9cb65a044fffb2c424183a952a043b255201952cb1b0407226f96e46fa72972a6a672b6fc6e572c72d415e90c5d82c10a87438042a5d0e01974b62b057c46946a13a832d90e0113297cb64a050c5942c1ba9650905d2594a815f86761439ee5d482410875438050c5482c101bf12943b25d60116912c5b201bcdbd1581ba9ad5badbe9bed9ddbf1bb17c1bb5bf5bf9add7c46d90914a803b6e5010edb938043b6e52010edb958043b6e5a010edb978050f83fb6e60133c5bc33e6e81f2b98760906e61d8e41b987649043b6a62012fe47c47d3200086425051f42a87e003b719013325a14b700db633045fe61ed8ec152a0873218054a14dd884a958b56801e4222b5b05680b64366771382fd5696a86a913256a1360f901b89b8dba5badaedbb1a98f0e830ec1accf8426770b54356761372fc6a71316ab6af3bb3b20f717013012401b85b89ae1ba1ba9ae9bada94a6a6675099b43c03f43c979c3b406e06e16b76a26b86e76646e95bd6a36ea5be5ed2357c1819c19c69d6d8ec112b43a1c7d45819df2bb6de811370ef0ea9318046d199aa72d8e81ca9d63b059a04acf904904a31d758ec101b814bd701ae1ae5abdac44ada843f9a9439006b76b86ae6796af6be6e06b06b167a6e167b3bc4655ac12613857d2f1caedb4a0471ad0fca9cb74a044a07b19e9766901ad1aadaedaf1af5af9afc03aa61010701e90c032d91010e732606e127) (cond (Nat.blt j 7) 0x40062d418621ec3b577c5b717cdca960904bd402a614810620c23b906d1a11e97bb060e4182906e1e71e60018e417c285dc3d80062e818bb060f818e3062cc187e27a23517b2361760ed0f5dc975490421d0820163f0018b7062e0183b0638018b0061ec1b0bb17b93f9cf191b80a87108048c97eee61d02410074100042a14c601317420a076d9042415d4134839641a04ef182e85ef0018af062c018b6062e018a87ac062e418737ad0a76208042a188201072006420304567d00764300402190c011ac749620a0440018a8062bc182c062c4d90da83a1d42013677f90018a60629c187d062b418ae060a818af061fc18b0062c4186a67756dfdb642906d9354ac1879643a041d90c20167a1e058de4032a594128ad96e13a02a1d020172500a8734041ed791c982a0c42010a8530804b537421a0616590e8176e0fe3a7839621a04aca97260e815b8001878061e4183a061fc18a07fc06284187106288183c1a65a1133736571136dca642904abe16990e8108182a557f55d96c42c45f84c89c099c6845908d9da44dc06e2061f5fe42905fc019509c126e462107a90074210806e5d50a410ad17e001871061c8187a061a818350c2905f47b7725cca411eb36d6f701fcc1878189b1d5258ac17ff12a2c4bc8b80061b41874061d5fc41876ca8ed6b04b8729fb5ac11265fb12b7bd759643a065ced4ac10c8750804329d42017f84a3145c6e9d50a41054210804c550828173722412501ac0186a061ac186d061b85c401950cc156200db65504480885ae45b36d48424123a46900183f0618018360619818677e3061a01838061a4182316d0edb64804be15e5ac5ad41d001d880810a96208042a5c8201009742104853f0f21ccc6632a5e8100ca9840432a60e0126722a5e70f798b643a05efd9ec3b48901843c4321d0e010eb0ef13f1f50670f653506a5230f447100183b2a9100060cc1834060a8182b060e8183c060b0182d060f5fdca884daa52d8ac10a3134531001831060c818387b5060e8182a060edfd44fd808ba09995a1bf84c9f941cd4c01c81981d8a909a0cf55c09a40060c0183167d0609dfc81828060dded01839060a5cb5fcdfd1cb84f89cdaaca80032d89416a8071438621a0772c8424112e12f0b81eb00b97410438e5d2c86c11bddcb74290402d484c10874108050c49b09b5505882c10875418047d1ead92e636f7f9537620a04684dbc2a54c20195b641a0656d90e81006410304c0771e117c0a4973b61b06a16d8ec1a5cb73a069725ce81609b9fa9fb06ebfb584241b73d61b0407fa7fb7bc7f20608dfcdef5ef84a03b2a1e0152222d6b70f24f252b0b7ba8431906a2d90e817e0431620b0402150d811b5170099c0a8d70b62370f70b14006617fb7fe1221401d95001076543804285e9c20f466607b0a301fe1fe9fed8d83d83e429ca807888a42fc2b5b902c807f07f17f77747f97e97fa7b4118d43d429950d882c10f91bd0a97538043e85a8301fb5fb9fd1fd9f99fddec43ec3bcf4ecfdb62190482247a00b51ea7a11e401fadfb18e1eb5fc9fcdfd1f91fd5fd9ebc3e43a86ac1c801d9508177e1b800b654504aa4cc95e42a550e0123d549fea72d92811e36914ec2717b8183cc381383725d0a417af0e808543080476b80b12e0ea5ca81dc972190407e27e3 (cond (Nat.blt j 8) 0x49e594e51b70ca9818046dd18432a50e0142d2a747707c6f12a43c47bd405c923674cda1c9c325d4e01772ba97549040067a419ea0678019e1067c419f20678819e3066b528d38d0f1c909fcf859743a04192536336498b753a049092fc54750019e60679c1833067b4196a066fd2f01a1ef818a606bb74d52b0419a02ef0681f75eea9d654a04192e0018300659d2ed1e51cc3b8329d0e010fea74b21b041ec5f025d042011b81bb5e91ba46f6e00019bf0678019a1066dc19b80668919819b04694b54750019be066fc19a0066d819b706684309b465066bd1a12d11d00066f419be065fc19b5066d819a00a06a41397b54734b30019b3066d019b62ea0c9743806ea5d0a414b4a97db4b043a83d84a2a5ed0ec10c97318040066d819b7066b41978066b819bd066f8193a066fc19af062cc19b0065e418b400ca973051b52a81e0fe0d9daf91bcbc9bc09ad346026193b621a042a60420142e062e8196c065acc4019a4b74d62b0418832dd0e0164cc0c61d4281318420a0772dd4241065b9509d82c1063a8255086013ffa95b64b048882a54c601538621a040065fd500831020402a60d0100983130400669019a5065ec19ad0628418a22b21af062c45bcc8c00668c19a47f0065e81965065ec19aa0649c19ac065f018a006598196706284ac50a85d72db54ac1176a43b21b05000ecb94051db27b6de813a0777064e8035484c15a73e23e31b02a8324c75d64b06dd7592c10869c18a91672fb00197b065f0193d065cc19a4065d0193e064fcceccf442f70953108047f656dd0e8117c170001978065e4196f064e81970066841971064ec193c00875300432dd4e01a9c753a047b05b02a4c42013e793b741a04be8192f01efc1969064d0196a063d8197b064d4a80e46a13d0f998b743a04ffc5f03d05a2a7b2de812c02a10d813e80ea9438049e068150ec86c166da9cb54a04ec0b076520807abf2de81dcb5209043a9d0e01a74b52b040065981967065b8196f064fc192a4720ec983804ee0eb03b018a22e00e8dc7542904b82a31d4e8101ebc1924064e819253a6cb6fd5b055abf548424100193f065801921064dc19660659c18e3065a019380648819690648c48772d90a417233f533a0b01f706d00db86504fe4dc325f6dac100e875405d8c3a1d4a010e8753804bf8dac5f018ed063883a150e01854962b046a43cc27230658cfe4fdc0064d81937064f4193e064fc192f0658002d884c1fb6210906e9884241201a4dc5de03a1086014f43253301b1d97fb6b04e9b27b6da8166f84c962a07b3f662810ec8438040064b0192d0648c18ee064cc1934062c01935064d819376716740c742180401d084810af00a764404031d91010e87218043a14c601a7edb6a071fb6da81b985329052bc862c6375aa2ec2eeda9fb6b04fe72bb6da8175ca62a061f298a810fec75805b9fb3f6a2810018fc063cc18be0648c192406280cc72bb6e2816306312693b83e30fea75804ed729f6dac1a7c964a04bbdffcaab727edac1fdb21090697210e81eafdc8a072136cac10018f2063cc18e9062d018ea063e418fa061d818fb062d418fc063f5b8d6e4036d914106ddb64209041b419819c2a590e0106d06e0a76438042a190e016e51ef22b19f81d942a41ecab6e61d0a411a31271ed0e87438042dcc80cad49c6987dc1f87d4182d1b11b91aa2bcdcb521904f847caa5b2d6c10018e8063a5cd418bf062a818e0063bc186c063c418e10638818ac1f6761879621a0515f01a228ca0cf01f59dc69c1f81fc6a018780c8753804329d4e012a57e50a25210a0db431090432a54e010be1edba954190402d50cc11a71ec0edb548076d9482410a04e8 0x41aba06ac01ae106b881ab2069f41a7206aa14c924ff422520067d90d10d6631d4e810ea7538045d1490006ad81ab706ab41aae06af81ab07ef00dc9770439c2f4912152908187a0e6066a03f098c006ad01ab5064841aab06ab01abb06af01a3806af41aad06ab81abe06afc1a785ae5270fa4b2067c419281d6a00325d5010699c32150e012ee06300c875404c81ed819a42e677f37d2f74e96edba9721904e8e0f25ca81001aa506a981a3206aa11f91f47c19f0006ab81aa406a941ab406ad41ab606a9c1ab70f15675a77e806480192409ec83bc006ab01aad063e41aa306a901ab306ad01aa506a981ab606adcee819a100b632504be53e81e418ff3ab52c00b652504192020dd8ddc2d0290842013fb3352782730ea983804cccbe53f41a6106688bf10e0842810eca43804aac19b2b82d61b06932e0a81001aa306a901a7a069941a7b06aa81aab0689c1a7c069f41aad695e4c9ddc5d0f58ac134196d3ac00b754004fec78a616d8ac120cad3950b0a52300db75306dd758ac17a7ed7f65b0419fa572c9ed74a048f42c432508601a94b52b04006a8019fd06a8ce9c1972438521a041ec0069fcc8d2f0197e06456a001a76069dc1a6d069b81a7d069f81a7f069bc1a7006a801a3a068a801d509c1078293a803b2a441064c9ecc4066c43a4b9939c1a3d0ea7b12eb3202f22f695b421a04014c40815bc001a33069a41a78068d0b80c0c9543804cc9edb5a051073a9c543a0432d50e010fa074072001a63069cc1a745632364e0452fc19a9141c10caedb5a040069a81a6b069841a2c069c41a72069cc1a63069d01a75068b8b9d5d84983b2606015612b54ae4bc4b03bb06698182570ae2952d8ac1953b62b043b65520100dc957045733c94d62b0462b70c19f8388280329d50176c4f353853a001a39069a419e6069b0db0fb8f4e53ae4e753973d001a61069881a38069a01a6a068e81a6b0689419fa4ba0f40ea9538049c54d62b052fc2067cd388facc4e43ab73a536001a350688032950e0198b543a06a3150e81caed65a05e763531ca9db5b040068e01a39068fc1a61068c41a62067f0183c4be392885067b29d6d92c10ea54380403a9d5010019f6068b01a3b066e019f7068f8cf8f811f15ac0068cc1a34068a819f5068e81a3b068b01a3d068f8021d0c010710eb2bd2be064e432108601008421204bf42a608601183ad49ce852fc2a0c8601525523737a8c743a071d358ac16fa060c019e5ea7fd6b052900068a81a2b0688419ec068881a31068c819ae0688c1a24067b54802b0ab9be01e42e81eaa6dd0e81a5b743a042c0e9c7c803260c81cb7d62b051ecbe418e4081dc1e01e419e607a0658c1ed1e41f09f41f4aa00061c819fc0679c19fd068b01a2d067a02c8aa24edc86812a6217650a049ebfb594241475539064fc0321510198b752a0723b6d681521760b06d5358ac193b521a06a32d5281cb5d62b040067e419fa067c019f1068841a22063d819f3063dcdbc018841c11b41a62e5094210805e1836e56fc10a8d0e1882812a10019f5067d819ec066dc19ed067b819b8066b93ad1bd288187022a4ab0019fb067f9be6a5358ac14622640019f2067cc183f067a419ea067e41976067ec19eb067b019fc066d9e611981866266b98542904fac8b56fc19a53e04e50019f7067e9f854166580067bc19f00679819e7067d819f7065cc19f8067a018ec067a419f9066cc18ed2fd061a08c50e5886811e1)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1063f4c43fa8b954a041aba72a06dfc1af206bbb6e9d82411c6941b20e652109041aed06b848730bad754a05e801afc0ca421805da7b2ff66c1122068f32bb5d281001b7406c812a81af943a521a0418f806aeeeb65d281001b7906cec1b7106e801ba106bf41b3c4a700cba80072a1d8241ca87619054d2a325d281060bc1b3c4750edca38043fb72a01069e83aa10e010a843080402a10d013c1a747e184b972a06e1358ac184b952a041b3c3e12f00edb83804dc43063a019f706ba60edc86810ee1665e3001b2c06d881b7106dc81b2d06dd01b753ae3b0438b72d61b049952d61b068f2dca81a3b752a072df656c1001b6406d941b3b06c981b3c06dac1ae806cf41b2706db91c85069f4fbc1afe00b9842041a78068f01b33069bdff41af9069d372e58641752961b043a8006d801b6106cdc1b2206ce01b6706da01ae406da41b39068f41b3a06c8c1b6a06dac1a3e00ba9800772e61a41474b987619051d11d41870065d661eddac1987b86b0661ee9ac100b98730402e61d4100ba87705db418eb061a11983b6e4a0146646746846b068940218c94146f063ade941a2506bfd1b87dc02a61d8100da9730402a5d8c15f0a97dc6b041f0186300edc90043b7252013ab0edc978054a80372a40100edca0052f818351705e35e662656f0619d1a419cde95ec1904d0f067dc19f84364a6069b550ed8ac10ac26c2ed4f58ac1141ae306b885e434ab3b537d37b0f9068902c8292532e0a8137d068d4294cb80065d41aff06ba81b2006cc01aac06baced12d073b50b23f51a34a712317bdcb6509045e04946d0490006bf41ae806bf81b2d06ba41b3057f07f53798cb53a0445a61be783e95cbf72d9641dcbf65b055a16980065bc1b2906cb06c82b01976079001b2106c88196e06be01ae306be41b2806ca41afa06b901b2b06cb10bc1af206ae95e81e94c91ccfb4018840c106490dd83d86e41974743b61b0558c2a4006bf81aff065ac1af506b801af606c941b2606c9c1af706b841b2806ca41ae233506ac82a8306bbc1ab706bb55dd5e41dd4bd59119dfb91c01a3b3ea0b74839e632dd6812f4001af306c8c1b2400dc6230719358ac130456d06b8d18d13715604b733316936936c37898b421a064ed08681166171001aee06ae41aef06bfc1aba068d0ce002150c81a54c62b04d90928e80380cb8dd8e84f883e0456e06eeafdc5a0663150e810b5001ab406ba81af906ad6a7b71681a9edb5a042c83d028cc17d0f70f5001ae606ac41ae706bdc1ab23fd3ef0be37a37b067d85501a2c00a854404589d52d8ac1a8cb75a044f8b8d1ac5f0006b881af206bcc02a6150136153036c06a885844e45c8006ba41aea06b801aab06b841af006bc41a6d06bc81ae2067981ae306ab01aad0679cfdccacaf15d04d8dd04dd590dd45881aa206a84f067c05981aba0be13898c743a06571d0e8137446613913813a06a9c4ec1a2413c53a13d33e13e13f001ae606b9c193306af41aa806af81a6a06bbc1abf0678c1aa906aa819e43f47eb065855b54d8ae0594193f2203282b91632ba37c37118fc0be05e94ae632d5281529066885edbb85f7fb5482411a517e00ed6550403f5954117b069ec2e14ec006b841ae206ae01aa306ba01aea06ae81aa50ab4672418b906684037190c1069ec446e5260087510041a77141a7dc75d21b04590006af41abe069fc1ae406b941ae606ad81aa1985c64b0548c19f9437438183069d2a7b71e81160178161001ab15334d49c3177001ab9 0x612dc8681140261d401072d50ee14e58ac1070e01be419192e17592c142913b13c001cac072b5dcd2e1f83fb650a410a852180539080e80d0994984e54944e032e14e0106ecc0072a16bd0c6582c1531760b04bc4fb41bb1853b62b06e3650e810648400728c1ca406e8c1c3b12f741960b044c018ff83b741a0616dd0e8128ff0f9d0d80071e41c6f070e81c70071fc1ca0072841c72070ec1ca20728c4e419e906321080424c842014324245631ee062b9ebd0a419bb2bd073db974290402e58c010688c2e1d0e01cb8d97b043b6d8e0106888b065d92fc4902a018f506ec6152d8ac17ff4b1071b1eac0071bc1c310719c1c76071dc1bf3071e01c32071e44c019e006ce819f657906cf01b3d4f7634066a81bb1543d62b0402a1d8c106cf1fd61f2e9a8187edc6a05c9c1abe06cf05c4036e9841065bc49c036988c106fc950e98ac10cb8438041bb00a94fd060064844c41c2e7334b5070c8369d0e012a5455a418dd114cd4d02ac3d588ea3b65e812b4fed961904ad0490a340070941c6a06f9c49019b4541be03092b32b26205a60f20e122a32e5e81065ac1b2000dca77048d83b1d0e01ecfdb7a076e7d96c1fdb9659041bbb565001bfe070d01bff1019b55646bc001bfd070cc1bfe00cb97405dc772e596416b9561001c6006fe212dd4a8106cf80070d81c3706a8c1c2d06fe01c2e070f41c3e070bc1c3006fe41c60071843dc19a724025d0d01241c257a67630a80b02a40b1a8b743a04a908b129e0e508681060d82a4c86015b43b576b7697a9231009731204c5d94281001c2f070c01c2606fc41c27070d81c37070a01c2906fc83c019a010025d0c810b97438041bfd77e0a81b00a95af4a0001bee070901c33070d01bef53a0ed065f4025d0941009754604025d484107e07d0a706cb41b300b80ba06ad01b760bc5e65340be2783ac2790bf224001c28070a41bff070801c2f070c01c210708832ea06010cba838041b3d7ad070881c2406dd6ea7552c106ee949e5d358ac15d1472064fae9f65ac1689c81b632737b2bad954a072dff9ac1cbed97a060e90868106cc497b8cbfed7a06e35d0e81d74e62b07b5d0824106bb606908281b8d621a0432e04201001b7bfed9659041975ed9f65b053f41af606dcc1b72001beb06fb01b7806ff41bee0cba7280432e9ce0100a752105cea58a8106db4506ce13e0196c67073a952a04b001be506f981bf506fd81bf706fa01bf806fe42bc193f00dba91052e52e85952ed2a8281177c536ea596417a506cb13d3fb6a5a4100a74320402a50c8143a210a059a29d358ac1439610a06ea7596c1c8eda7a05d2a54a812b7db9521906132e8a8156e8b586c106d84f94006efc1be0068b01bb606edc1be606f9c1be806ee01bb906fa41bea0a0064c01a24068cdd0e98ac163f13d13563e068cc1a343d0892ac7a01c612e58a81641c9dd86478a84b62b0612a58a8106edf6ea5864106ee01b2906c941b6f0a52108052a41e4006ee01bb906de81bb006efc1bb106dec1e41929061063576a87c62b04f00ba8370418c21c8420106406506e910a528ceeb6e58424106c06e6eb06f07406da81ba4a3cb92a04eb92d61b050e484281001bb006ec41ba706dc81ba806edc1bb806ea41baa06dcd2f81c4192167435a901b6606d97725d824106dfdc841bad4af0cb98380432e5520106ea41b78b95d62b045101ab376125d4a8132e1ae839521a04006dac1ba106db01b6967c6e0001ba806ea41b7f06da81ba006ebc1bb006e841b6b06ec81a418f966c0638418b146367d06da018a867f12a12b62b0628d0e5d4a8112b67f0cb9438044aee5358ac112b001b6606df01bab06eb01b6706eb819418f5668064995f01b26) (cond (Nat.blt j 12) 0x4036e154107384ea00075941d7b076a81d6626406bd01867337a8b543a04032e5581524c95d62b047dc0076981da8076a4980207d074e44e41d28001d7e075fc1d75075801d76076941da6074881da7075dc1d61076a01da9075b81af7072888f45c81d6c062e42e550e01009761304bed7b9784d8002950d015bcc85d74b041cbb954d62b076e150a415ec5fb462854d62b057b8a067e04c43b2e160100cb85604036e1cc1b87d62b041cf406ba8c9ce538721a055dd52e5ca81caed85a041bfb5b75b42eaa3cb82a04bac0075b81d6f074c01d66074c41c3dcb8d62b043872961b04c5b2001d6b075b01d2d0758c1d72073bc1d2e53b872a0552e1ca8138bf40372d5c1cbd875a04a329fed876907f661da410ec5438072fb61681ecfd95a0419f6001d61075881d23074e41d68074e81d240098725041aa0821960b0568b2f66168153b821a041bf42f10edb53806d765d281001d31074c81d3406ab96a002ea5d41001d3906e941d3f075801cbc075841d621f906aa41b7c06df41ae3073843841c41a7306a810b90bc01d508c106afc01508481064fc1cb3065801941901d20066a0806bb019e7067a019f4068ec19fd341ba0073fc1a6a069ac197d4bb0df4419b75b97696e10e81001cf6074b01d3b074f01cf7074f87d41aa5066e10e829877fc5b72e3ca7d64b041d286e5859421a0419b743e1ae066bcb5b80a606b829fb6d2810689d0e01c3843ec84d62b040074bc1d30073c41d27074d81d37072cc1d38074a01cf21f006a8019bc06b8c1b6f06bc819f20618c193c0699c186f066e41861001cf0074981d35074d81cb2074dc1cf11ef069fc35908601061881cb706b8c02e59401066f83b6d9601068c019f2a75b62b041b74073cc1a3e0698819714304af7f247808698186d066d0183c001ceb074841cec637a7cb94a0616e50e81070ac2a000749c1ce8073f81d2d074b81caa074bc1ce9074c01d311e700dcb8704e066982e1c860100cb9840721f58ac12402e610410b84218069ee10e810b942180429cc8601066ac1b74066bc321cc601070811ae10a582c1001cfa073ec1d2206fdc6b450708402e61841060d40073e01d20062c36e1d9241066a01aab001cb8073b81cfe072e41838dcb86490419a60864218040073cc1cf4073ac1cfb071dc1cfc073b01cb7072e81a2906a901aa52c19a4061d81ab6001cf2073a41cea073e41cfa071d81cfb073b18806cc1a63126061e01c28073b81973070b0a12006a8c489d6a58a81071801abe6c1c39441b31066881ae8062a418aa1270c18a0505072881c9d6a50e81001ce7071cc1b3a101ab8ecfdb8a040073d41c7106289006bd09f00073901cf3073d81c2c5e90f58ac13eec7eda4a040073c41a7c069ec1a7d065e80073a01ce9072fc1caa073801cef073c01cf1073841ce2072ac1cf2073cc1cac1a9068e401d90801068b01b3a27332e0e40bd0097423041c81a7c065dc1d179cff12c81d4589e8828002e59001067a93073801ce130cd0cd4032e9d015320fb85a743a041c23069fc18722032e94a010cba538040294c84153a962a054e908681070b01c26639070cd531a420a040073901ce5bad975a041ae046e52d001cb1071f01cb2073841ce20738c1cb4067d0bc8edb7a0439c3a07b4029d08410e906fd41867fdba96905d72e928185cba4a043b71d601066b8aa41d81d40072cc1c75072ac1cba072ec1cbc071d81cbd072f85d0196dba87609045f01c792b5520071f01c7d36b2f120c84036e1d410edb758059b57cc19341e400b9852041bec071e03aa14e01071ec19a7219b01b4183a660fdcb96906971d0e816f92a1001c6d0728c1cb2072cc1c2f072d01c6e072d41cb62fb0782a42a6072060dc1baf742960b041b35 (cond (Nat.blt j 13) 0x12e87272e7a8cb95a0402550c8100b9545040079a01e69078a81e6f079c01e71079841e72078b1dd8ca41bb9076952f5ae98901e31077c9031aa8da4ad453f7078f44dcb90b8e172e5281241d2b6dfe422ac13872253b06ea05e81ba6001e6e075b50db2a3592c10e006cf81b3f06d800079ac1e6c079b81e6f32506ed4014c8501853961b04ba53b62b0432a14e012bc06e86972e52810eca538040079901e652fe06eb88c11d8ae1ee0ae46001e33078d01e63079901e36079981e6776a2fd06eb5cf08bd1d48a50d0adc3b6a0e0122a2b7065d019b2319420a052b81d774af065c81de45a80cb9538054e508681001df9078bc1e3e078fc1dfa079841e627652f806ea04cc1b9cdc8a8890ac90a8acc1d67225075a40078d81e37078b41df8078b81e3d078f81e3f078bc1d33078c01df9079801d3476400cba96041e25cb9d62b041bad00ba9730489c1a3765b974a0402e588010b506e94ec01ca712707298036e9c417fd336241dfa078b01dfe065ada899c41d710b8854c62b0616e5d2814f80b80edc858041ab1141cfc0e306db43c0f8552e18a813772e1824107f008760305ca80078a41dad078c9cdc1aaa0b50a03bd729281800078a01e20078bc1e30078c41e32078cdcd81b37072dd33c1e418c5a01d71072c0ef0d074f81dfe075881d65008543404dd998ffb69da41dba761904a9295358ac100a54230552a5ca8154a962a0552e58a81674720c8eda5a0419ae563076801b7677a074fd891bc94e9c8681072a5ba88de0f2e8a8123e001dfc077f41df40788c1e24078941e26073fc1de300dba85041d2234ab81d3b1b5076901a41ac1942dc1b3a27e001dfa077ec1df2078881df313f00dba55041bfe072c19acff4284eb4032e1501cbed95a046a01d2e638064c80077d81df7076e01dee077f41dfe076e41e2007884197c073972e3596c1cb8d74b041dbb0b85438043d0021509c1101d320c1bf7066952664065f81b32985d62b041ec1e429c0077a01841c780c0077981de7077d81df8077a41df9074d17236001dee077bc1de5077d41de7077e09d41ca54c2a9427167906cb5c600077b41dee076bc1de5077d01df5077d81de6077dc9ec7076e32b65d281381c6c70c075d4712c065a06984bc8cbfd98a048067a8a072f49001dea077ac1de1076b01de2077c41df2077cc1de3077901dad077d01dae6f82ab06cec1aa806bbc2c41c3f781de8076c6ea3596c1225071e01c6a6eb62a622073c18acda2e175d2c127b6ca9d4401d2826f065dcd80ba4c0fedb580490719d7075c0700cba540449819621290668f2ffb62810cb5318041cb6d84e62b06d7610e81001de9077a81be6bad985a058c92a80076dc1de7066a43fb65601064e81981be3630001dbd076f81db4076d41db66eb7c1c74381c65cbed98a041d3d06cce61358ac15e006be999a10f586c1100076e81de00778db9c843a721a041b40076dc1dbf0659aeb61d281238071200076d41db6076b41dbc076f41d39076f81dbf068d85bc1803f2e1601061062074f610f58ac106ca90ea1ca81073c81961bad984a048cc1c31065ed306c00cba52072bb6128106bb80076d41db7076e09bc2b01d68168074dc0076b41dae075bc1da5076d01db5076981d70076dc9b81afe075dc1d783c02e1d1010b323fb8d974a076e1d8241625072c4de99dc1c61072b4eb41d7a075f07f481802ea14c100cb8520432e14601076223071808881aa0071ac1aa2c8ed94a041aa0001dad120 0x41f290761213644b47ed0a1077ec1b23001f2707ca01d41a41eb50cd8e9ee596817eb071e41df907489ad01b01dbc3a1001f24073079f01aba06fac1ab606b9c5cc1ae9001efc07bf41ebe07bd01f2307c901ea007c941ef507afc1f2607b801c81981dff0788c506db41ee607b9c1eea06fa9db819e1067a4207ac01de9077a81bb607bac1deb075d81e7b3ab075dc1be8077d8007bec1efc07af41ef307c881f23079fc1f2407af81f2507c98182907106095d801de5068d9cf03b9795cf83073fff590c64173e760063762077a57001ef907be8424007be01ef9075941eef07bc01eff07c801e7c07c841ef107bc81f2207af0182606e0620709c1ebf070bc1de572f07ab1ce43acced64319041cfa066f019661ff5ac119da01ee4167075f81a72379079d41c3506b98ce81e3b078d818cde32ba61281cae974a041e7de97fd6b04ab72ffa6281001ef107bc81eb307ba41ef807be81eb43b20718819b5070a96ec19fd0c1ba5079c32fa616810f14a4001ef806e93b3e616813c6ac007bb41eee07b901eaf07b941ef507bd81eb0063064581dbc201bbb077a1aa51956ddd904073c84b5cc8617661d8641760078b32e58424160007b884941a6647e6c007ba81ee172e00a543205cb81e2817da4b872a04007b981ee707aa01ebe07bb41eee07bbc1ea907bc01ef13a7070dc19aa06ffdc216c019f21019ed3a5079941b7a0ecba38041d6d06de81cea073a5ca9ca5cae8ee1ca81179001eba07aec1eea07bac1eec07af41eed641ab30e4078a11dc1e23cbed65a04f06dd90e81ce6ecfd65a041b7617e54c962a04007afc1ee007ad81eb707b981ee707ba01dbc07ae41ee9076f5500d862205cc19e81ce3ca5d64b041ce1075941a3900fd865072e7f5ac1ecbfd8b041aaa06fe41dffcaed64a041df933b18007ae01eaf07ac01ebf07b801e3c07b841eb207b88e00d9622041b381621240e0236068fd1ac806e96e1fb5ac1078d43fae160106a942d8be41dfa727671077d5cd41cb9a4b962a0403f65941eb7fd6b04cd0cd72badd28106fc0007ac01eb107adc1eb807ae41eba07aec60ea0fed648041a79175076a81d2f07af99aed766128122813e078dc3f661601fd9721904cf1bc8007aac1eac073e01ea2079b41ea307ac81eb307ad01ea407a941e6e07ad41e6f7b936c06ff0196f23d6e2078fc5d019fa073e418b3075d41c3f437073b81b3c068f403595141443fb71e010fedb28043883fb6de01069801e72c75d62b041d694f507a92ea758ac12e116c7a700a962005af41cf96e6401d33282079ac2f01d250b66e5076ac1de4337068ccc98ff02e0007a8c1e7b07aa81eab07ab41a2927e076e01a2a00ba876041e78843a62b041a290f8076f88ed294cd10d5db82f0032dd581cbfed5a052881dee27f83a521a041d70076c355398ac1b8d543a040079ec1e7c07a881ea307a901e7433c06fb03066b45e4bb83ec19ae06542f079c51fc1db8001e7a079ec1e71078f01e7207a841ea207a8c1e73079d01e3d07a90cec1beb064f8ab819432e58a01066ac5dc1e33079ac32e60a012eb06cd819e8067a419ea066aee5f58ac1078801b7c06cf81d2e4e600eda95044079d0ac9abf257592c10f5429081e6b076c81d11e41dbe07d01e07a001e35079e81e7b079f0cd01be4078f41e6f74036e60015cb42b53c0da5438050d5ac8573e4740ef47500db95505098606de41d2e00dca5707b3f6d68143012b001e7432e06ef8026108412b1))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x107ad818ac07b92eb59528107bb4e06cf01b6d062bbb65d0a410658ae365ce8106188007ddc1f7807e9c1fa907de818ae461073c473f40cb97380402e5d581081d6a5b106198183f3b33f92c193e0629818a924007dd01f7507e901fa507c841fa607ddc1fa707ea10f81cee0f3101e78071ac1869061a8186b0f7060eb6dd486413bb3b106daa12a54a810628cedc6001f7a07dec1de707dc41f3c07dc81fa107e881efe07e8c1f7307dd01f3d07e901f3e062a10ec1ceb068f81ae9077a019a2074b81ded0076327041d04841efb06a9c1f3307dacfb01a7f06ba41aea06bac1f224e540f07aec1f2d005431304fb01e65129db543290450c1f75061e41f2c077ac1e79073e7b594824106d90007dd41f76077881f7c07df81f6e07ce418a3436073983ac1f7107d801c6307d981d6d7b75a86fc060f5e3f06f8b9d654a04d841ebe4b25b006df41837001f7307dd01f6a07cd41f6b07de81f6c07db41f36434073901a37072b01b7607d8819eb422db75319044061d16e01981f70069a01c7b07db81a6a068a15e3fb2d9641075a82c01c71fd6542904007dbc1f70076f01f6607cc41f6707dd81f7707bcc1f6807da41f7907de90c01ce00778c1aa5069881c780c1f6d07cd9e88da81cf0079c4183b008752405eacee81a0007dd01ef107dd8187b42e072f838c2dc1c2607da42079bc1cef06cec18366af071b4007db01f6d07d8c1f2e07d901f7307d941f2f42d072f41a30072941f21069801a61069881a63069901c67001db807bbdde8187530007da81f6b07dc41f7207dcc1f6307dd01f2e061e10ac1cbb0e00b40708c1ea77bc72607d8096e07ac06a836d90c641078f01e64075b41ee906db2e5ff5ac1068e018fb0b70c1dfb3ad068ec1f2f538070ff23add281001f6e427079b41821caeb98a041ca4074fbb3ee628184cb62a058dc007d881f6307ce41f3a07da41f6b07cec1f3c423072cc2e02b01bfb061915ec186307d801f2d57307cac02a14d012b407cc01c2f07cc81d396e829b90007d801f61076b41f3707ce01f6707b901f6907ce4021d940107ce41f6907c8c186d0b507a818a76dd50a415fb2b84ad0f8543805df9de4032195014ac00f8754041c7200c876104677c6e1060f01f3807cd81f25141f2b074c83062d5af418b6a8b753a04007cfc1f6106198fe41ca976306ab6e7590e8106ab8007be01b39291ac1c3f001f3507cd81f2c07bdc1f2d07cf01f3e07cb81f2f3f6072982ac1fc1bee341eb507c901b3806dc61ffb5a8106890f8d1a58a01c3d2070789c1d380a30c1df2caeb75a053dd3b04cc1efd074b41f31064980074afb1ff5ac154cb62a0403b1d5011ec001f367fb0c007cb41f2e07c901eef07c941f3407c981f2707bc0fb81c7e067c41c66060bd5cc1f2b068881a23068901a25070a0007cb01f2d07c8c1f2407ccc1f3507c941f2607bc0fb41c7d0a207606f941c2b7721a12a5ca8184c972a041f2856c07c98dbc007ca41f2a07c801f2107cc01f3107c881f2307ccc1f343ea071e81fc1bf707893b5950a4107bcdfd05801f26323060a9d95dbb6e5c8641001f2607c9c1d7307bf41ee807bf81f2d07cb81f2f07bfc1f2007ba41f3007cc41eea060d01f01ef60f42fa071ec1b2a071e81d7a67c768075f01d7b06cc00372ddc1dc74319049071d01aaa2ff078e41e3a078ec1aab0a307be81e3d078f81aac079841ead2be181eb8077b8031d514147273f101ea206fc41dfe079e81aed7ef769c8d975a05cffb65c8641001f28 0x419ef007310204189de400a0b828340a0d428370a0e0193b1f590c42417aa06e0c1bb800282b0a0b01faf0a0d0282407ca01fef07ca4c6a30669cdf81c7207fe800a0a8282b07fb028220a0c4283307fb428344eb075ec1aee0758c2c41e6f2dde093a400ea854041b3507fe01cbe064a81eaefd64209041d6d777001fe907ffc1fea064d48a5ed64a043b590e0106da32d7592c1060bca0ecb538041aaa0ea5318054ed886810028200a0841ff707f881ff80a09c282807e90282907fe41efd07fe81fe30a0a8282b07f901efe064b93841d7143417616a072e429c1ee0541fea071c81ffc07facbc81cee07fc41df80798c1c2d73a6337750739ea5f592c106cd01eba064ed03e706d8b2e758ec1a8b943a069ee50e81a5b943a057b8bfc1e72201f28060981ea2065e82e1cc601839620a060e594a8107b9c32e0c201067c6e3590e81064841c7a06480da0bc0207ccdecc1fbf764001ffe7a86bf06cc01836001ff407fd41feb07ed81fec07fec1ffc07de01ffd07fb41ef107edc1ffe07ee01ef2064881ec1e3807df5ddc187777b66c065c002e60c01061a81c3a0b875380418254a707f981ce607b849b01d2d3ac36d063e81f2f07cf1e96e3595281063ec18b9001ff90b90720cb97180418b0719620a0419ae739a87b63b04007fb01fed07f8c1fe407fcc1ff407dc01ff507f941fe6063e92b45881fea061063d8b2ea07ef90fc42b77a807da41ee7076e17fc1fe0773076e49981efe078b0506e947c81fbd077901fe70cba878042d01de287a943a041dbf10007fc01ff24aa074e81c1df0acc1afb375001fe907fbc1ff007db01ff207fcc18f64a9074e41bc1f253630f207a89476676e07691709e9440c1f7918dd01afa001fe707fa01fee07fc01fe007ead2a01d380669c1962062a019630697fa07ba4007fb41f6a063d129c1d377a3735ed43109041f7606b8ae5f50ec1975d43b041af5001fe207f8c1e2f07ee41fa407ee81fe907fa81f6607fac1fbb07ef01fa507fb01fed07e9818f00690789d3078ec1dae06fbd7d41968dba9639041dae078ec1be906c881e216a406fa8507ea01cf7070a018e2075c8193d074981d29075cc3ac1db935cfdfac1e3e07999cc018640c5310805d8e96d90e8176606cef17660e8106ea01e3e001fbd07ef81fb407dfc1fb507f981fb607edc1fa007e844cc1b633b807ee01b6459c881b7a76407ec41eef237201e7807eb81db507de2ea758ec106bfeea7486c12b50c1936064dc1ebb7ee00a95300419722fa2ff001fb107f8818e706cb9f9002a4c401bad643a041f2c001fb607edc1fbd07ef81fbf07ebc1fe007f841f7a06391d06dbc1ba0181ef33310e0ed6420905cce16d90e81063c81d700d3ed97329041b7f06ac1f99c88192f064b8007cd81fbb19207efc187307d8c197276f001fba61d909ec540007ec01fb107dc81fa807edc1fb807ee41f7307ee84997077d41eab071f80108408176b73d06da1d881cf4074f8cf418b07a8075801e7e07ddb6e9d064107ea41b352ec06de0cb4db8d975a04007eb01fad07e8c1f6e07e901fb307ed01f3007ed41fa507e981f6f07ed81fb707dc11b41cfd1224c1df0077c41f3507bb81f600085431041d32079e01e790087536041ce5061801f71079e4b94cd8e941ebf06cc4d936ea50a4100a9832049141ea3071d81874061d4187606d841b7206194fb2e36552813bc0eded952190418ae43afd65219041cfe001f7b07df01fab07eb41f7e062c8b075c16ddcac186c3b93bc) (cond (Nat.blt j 17) 0x428a5073b01ff9079f81fe907bc41ce0dba64290471849c1e6c067b823eb43c42712806f8910028af0a2c028b60a2dc28330a2e028a80a1cd5c01e202251f9075a02c01dea08186c068adf81ddd407ae82a000a2d428320a2dd5bc1dff2241f80759c2bc1801bbc0a0fdea43214c6014428ba85ed64a057f01ea606ef81f6a06ea81ba97fb7bd0a507a801ea50028a20a28c28a5066e4183607a802801ea20028aa0a2ac28a10a28828b10a2cc1fa70a2901fa8066e15ac1dfb2201f40758dc06ee03722060d41e7f63916207a8571b1643d21b041ceb54286406aa800a0b1a0ff0e20028a70a2a0287e0a1fc28ae0a2bc28b00a28428b1568077e07f47c41d6012e07bb02a1922f06ed41c32071ec1e6a07aad6a01f7adb96419076e984241079a81e3c07382ea7f5ac107fb01fbc07a946077a4efd0c0fec1870061cc1bb607380508b341ce63c1e7d079f81f620028aa0a2b028ad564077d04a81ee8541bb13c19fe079d4f848f418f1075f7b3ee9e81079ed18dd32d8a810028a70a2a028240a2a428aa0a2ac19ae421060f41e750a0c41e3c0a2b400a29828a70a08c28a9560077c0281106eb41dba775341e711440a0c03079e41f3d00eca84041e770799c1e720028740a1d42877066ac1e2d6b2060d01e740720028a40a0814f41f4e06ea81821077d1eddee81e70079d81e7507ce800a1ec28720a1cc28a307ffc287553c07c341ba91c1820853a61b04021d4d017b4062b01a39072d41e6d0699c3b214e01079c43e81f36739421a041e710619a172a528100286c0a1b4287d07fe4286f5360761c1ba30a19c19f0624079a81e7c06190d901cff0c85108041e24072d81e6e079b41f32001ff715d72e5281079871fae5281774078ebb3eea28100286f0a1c028660a0c428670a1d828770a1e028680a1a428325300778128c7946e4036a59c10749c1bc283e23c5c1e3107890d07eac182a079c81f61da62109041e320718c30a1a01fa4078901fee00ba9610400a1ac286c0a0b428630a1c8287307fbc28740a0b828750a1d8197952c076f01b2f076903c81eaf07fd01b0283400a8750041dfb201da5076c81eb4073f01d7f072c41feb06dc46c1fbc1cfe07bc9ee01cff06dd8f91fc01bf6336137250c64106f06eb372e50a4174cdd7dc283d0028290a0fc286f0a0aa9fb25281073d9db41f6deafcb8a0772e10a410028630a190286a0a1b0286d0ea07aa01901da8062c419646fc3f70a0c98e428300028620a18c28240a0e8286907f98286b0a094286c0e907a981ea707fac18c50769cfc01963060b81f310a0c4fdd3c43073f01fe307af10a8bb41ebd065a8fcc1aa60ea8548041d6106df1fd0196b07e8c1aa94bf076e800a19c283c136e98864100286607f881d793280779400a0f428350a190286507f8428660a19c3901ea278283807dd002ea1981854a62b041fbc00b8761041de2070f41d756aa74b962a0400a0e0283907fe828300a0fc28600a1841ffb0a1882863065993e42fc1e7d641c650c9621805dc59a81fb806dd81eb13ff06ddc1ceb07afc1f6e06de01a7a079ddbe8707de0600753250401d50c4100754360401d508417c1d783a53e12be07c8800a0c8283307fd0282a0a0e4283a07ed8283b07fd4283c065802e41e7607eed3071e41865079f028217e5075b5384193c064e818fa069d81d320028390a0e81f6e0628c2d50860107fe461018b3a5b973a0418f0 (cond (Nat.blt j 18) 0x41eb30c381d8818ba07ab428ae062d000a2f828f40a48c29240a28029250a2fd6f41e6d06f802b973ee07ac82078dc2fc1ea33e70a1e41bb2062b84d81c2e061ac1bfa06fe400a3ec28fc07da028f20a2f428f30a48829230a1fc29240a3d028f50a49429260a2fc1a295bc079b09c49941db41a207cfc1f600a2903f01be80ad0a3b56079813c50d929c19fc0639c3e1d0e01066c0021d0d0117b070ad2b428e84b80a3815074d47996a01e227ed1c1f7207b95cb028ed066e83b650e015730ea8518041ab7077fb6e508241060cc1d7107ac829230a29c18b307fd84b83b654e01067fc036e55c1066f019ff077d01836073f419fc062d419b267b7290028f30a3d028ea0a2d428eb0a3e828fb0a1dc28fc0a2d828fd5b4079901bb7078b09a4b23d301dac17a0a538507bdc18af067804aea12d4ac15375387e4067f019ac0649c1f6d0a0d019e0566066d54c53a85e213254a81072fc206fa41dec06fa019af067ac19f9060cc01770f1066d019e5067e05b000a3bc28f00a2c428e70a3d828f70a1cc28f80a2c828f90a3e819fd5b0079801bb3078a09948e41da817607cd03c0284fb41d70296e41b7812e5354ac1081be607eb019e106291cb4193c07f8428fd066e818aa0a3ec19b0126060a819f80a0c019bc562066c4852d066c81cbc0679019f6060c019e3077b819b70028e40a3d028f50a1c428f60a3dd6b81e3e263237076985d01f3207f06fec1ee61bd077a12b81be4067981b5607f8019ab062a419f5125067dc282f5558400a38c28f30a3d028700a3d428f617307e1c30779c1be30779419e5a85b94b0540a0a019a9123067cc19f54c282d53f0028ea0a3ac28ac0a38828f10a3c8286e0a3cc28ad0a3d028f55ab078ec1bae0788c9800365880123300db927041da116f07cb43a41e8f981d690d6c81be007e981de2066ec187e2a27270a095e881936120066881fbb067c81e63066d019b60a0a819aa066aee9d4864153b066ac1cb5526067bc1829066f41de7066f01b2f0028e60a39c28bd0a2f828ed0a3b8286a0a3bc28bf0a38028f00a3c428aa5a7078dc5b41f2b0e707826e0a2e01c71078d938428e107ff028e20a08028e45428270fe0a9460079b419f0065b90812f10851c84f4197c0a0a00321d8c1074841e7b13d167539db9532904f06a9019a50a6353e419ec289181fa2066dc1ebe060894836ea54a41739521a041e65066b94ca0f2a4a81dba92190400a2d828e60a3a028e916607c906bc74a006ed9d3298a81ecafd6b0400a2cc28b40a38c28e40a2d828e60a39d5f41e2d23207b8019a8066a93ec4e019b84f80028e20a38c28e50a3995f01e2c2310bc76e6f007ad41f790c1ebf0669c19a94fa137066dea7b596810028e00a38428e20a38c28e457a078a88bc88c1d7216007bf81ac1be707ac86a51e9907eb019a50669d3e01aaa066d419b30028bf0a38028e10a38828e3579078a48b88881d7113f07bf42e41a81be674a962a0419746f60668c186d07aec1faa07dd41eb01a75d1e000a2b428ae0a2f428be0a0e828bf0a2c028e00a38419e45770789c4f42dc1a08f81f2e65431090419e006cdf6e5482414ac0a0c41e37066f36e5942414e8066e5f9400a2a428aa0a2e428ba0a0d828bb0a2b028bc0a2f419e05730788c4e42cc1908e828a4070f41d50860107fb9c98df0186d078f8282e2c1e7d6e4 0x400a4e4293a0a3ec29310a58029610a2f429620a3f01a675fa07aa81bfd079c8abca8c1df213a0eb0719c3f2e62014360a4a81db907342a62207bb9e079cc1ea0063983ec1ee04230a2d4b00d6213041f3b0a0a81efc42e0a4801fa1075f818bc0629418bd141bff07bc72ffb5a8107cbc28f1070b87c9ed64a07253b4ac11294236e30a4a400a4cc29340a4e8293b0a2dc293c0a4b028f75f407a90aa49f41dec1340e52bb431076d09f81b90957f401d90941601e6d079e818e00f5060a8ff428af141f360a0941ef742907df01e661ee063a01f3307baf2bfae2810029370a4e028b40a4e4293a0a4ed7c41ea12a627a077a43890b82922076c41ad0897e96079ac1e78062f83cc1eb83fb0a2b430a08c1ef54270a3e41f7a075dc18b5061f92a81cbc06fe01e6f429a5c943a041f2100292e0a4bc29250a49829350a4d828b20a4dc29270a0ac29280a3c8282c068f17bc1e7f2a42780779c6d44bc1bfb0e00a4801a50814079a43c41eb53f90a2ac2a18860107be43ddd802921581e342803fb588108e0a506a9c292a07099d8ddc01aa876200292b0a4b028ed0a48c29320a4cc28af0a4d029240a3b829350a4d81a395ec079f0a849d41de412c0bd0663fd07b851079983b81868181e3f0ca8518041f740a3c6a1ed0ec1076901efa7ec060e81df0062941a67061e018e63803f591410a2e41bfefd431090418be771164070e400a4b4292e0a4bc29300a4c579c49c2e01c340a3e0184fe01ebc062ec70fc1018740eca518051fc18ab072c41f28066ac1d3a00292b0a4b0292d068c97941e7527a26e076f44942d828f67cfd81eba2839c197606eb47143e8e0a3e402a14481061c7aa3f5ac16b10fea5180418a70fc0f60029200a38828f80a4a028a40a38db3f2181e3b07aa01e370a3a41b357e30028ff0a48029260a49c28a30a4a01ffc07ff41a2d5e0079c09d49a41db80b10a3c5a3f107ad45078e81ea777706295ab86dc28f40a3a000a3f828ff0a3d428e00a3d829250a49828a20a49c28f70a3e028e10a4a029290a3896fc1e6f274268076dc3fc2c028f064fc01eb4101e390e107a94fa4287b078c81f680a3941eef7e1060bc187c062901a3c0c1bf4076cc1fbc07be02138069e5cd41a7a7340028f40a3d429240a28429260a3dc29275be079b94c49cc99c1db61a407d8983ef)))))

set_option maxHeartbeats 2000000 in
theorem ok : empty (outer blk 19 620 20 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 19 620 20 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v617 : CC8.value h 617 = h 2 6 9 := CC8.value_turn h 2 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
    · have hx := x4.1
      revert hx
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · have hx := x4.2
      revert hx
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · have hx := x7.1
      revert hx
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · have hx := x7.2
      revert hx
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v617]
      cases h 2 6 9 <;> decide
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
