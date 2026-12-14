import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H2.R1.H3: CC8 linear-resolution certificate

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,true)],[(292,false),(1930,false)],[(292,false)],[(1129,true)]]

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
  (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x48b0b235183aea0e014e0ea58a8106e0b8321806e31d4e81008d48daebb726812a5d7592c1069baed97a042e9d4e01008b888f6a1d8241cb87609043b6a160100b8754047d05ac022922a22b22c1fe06022d18d1f73c7d6e325d6811f21690089c8a08a47e48a87ede22b1002e9d50106020c2232802252262271f72281f9708a48ab2ea5da410eba428043ae94e0107c0feba8806eb21d2816b2e9d8241fdc8769047ec2a5d0a01b97c64b0725f592c10eb975807aff72681007e07e47a87b3661d8241987d64b047cc5007d47d879c7a7e61d8241987f64b047c02a1d0a01007c47c87cc78c7907985987d45a261884241182daeb259681ba8c96b045f94ea18a81a5d964a047007ac7b07b46f46f86fc0261d8c11ee16117d132753962b04698025d80c10f2bac975a043b694e01521760b0697650a810ba52180401e31e41b41b51b61e6139136009754004025d508108754280429d50a010b75428046d40261d1c100987570661f196c1987d65b0661fd96c1171ba7c65b06610842410edc9880402ea1c01c95d64b043b6e1e014c036ea041134ba8c64b06ea3196c10fd1220a854280428bb6be62c1c85d64b041cb2588424106106d854963b045885cc5943aadf214e810be73a842a043ae9ce010eda73806ebb662810ae0ed0af854960b069f650a81217540a042e9c8601006806846885c868c5cc3d46903dc3e0018840c117e0ad12a0ba8728044e03aea1e010ba8428040261c9411c3d43a43b81bedf219681feda9090772584241dc863090612a58681281981ac01771671690eb421a90b0618ea42c1841a90b0460620677803b729010edc538043e14f290a810e100dca4304016f17016016217100cba93051341a08dc9630907f658c241a8c964a05d0eca878043fb2de01ecafd9b0401661370a963280460ff12dd632109043ee55358ec10f7baed95a043c401611621321640f4875963b043e84a03dc3d03bc36950a010ec0b1edaf65b041953004f84b84bc4c403725841b8d964a04e0cb84180429f2e365ac107475b863a041d43c952e18e810ff0ee004dc49c4e04a04a84e44d018c2a40150c8010054327040194c8416532109040290c94100c632504479c00c96330438819adf25968106707b06806906a06b004b44b83f83fc4844c028c3b6a1e01a8d964a042f43981a839df0f60f406b0f2dc8f65b044472ffb6a8107b0fcb878041d8012812912acbaed9b043b2e1e01073072b7ca53a06df254e81183fae1e01ebaf65b07aff72a810afca5d64b0400ef0f0074b8ed65a06e3b656817e54f58ac1003ac3b4187b67d92c1421960b0418aa3650a810ba82180400f50f60e60f70e70e906b203cc036ea44100eda950450ae27176592810e773c542a043b71ce01003c038038438c3c8194018841410610b73218042a8b00c962307b6588241bac964a06df258e8153ba42a0550edb538072f659681b5d964a0432d50a01003902d02d42dd9853962b041f82b42ac2e150a01b8d965a0403b65941ed621090714f58ac100c5430043b710e012818ccfed96090403729041b8da42a06086582c1b7ca43a0432e086010edcb78072e3596c1002cc2d71f690e8106fedaf64b041803fb72e0179c002b42b82bc1fc2c02802842880261d9410b0004210304000027c10098653042a02c803b6e541dcba9090772ea5a4100dcba307b661da410a96548042a590a010a964380403b6e941fedba99072eb662c165421090759084241e642109050858c2c10fedc58043fb71e010fedc88042ea1960100d65450402a1d841cbad65b0772e9da410ba542807697992c1541a90b0418365884241ed963090552a58e813021d506010075434041d50ca0187a965a0510ba8738041d4c8601873962b054ea58a810c73218071f694e8100184189355669d6a5928169b721ea58e81702e9d0a01da7e64b05d2a58e81c8da75a0421d0ca010c854280590c8424185a964a0421cc86010ba853805cea58a81538742a071769ce810c53218040411000007f0400002bc100000cf04000037c1c7d965a0721f65ac10c75428061d6592c10ba8758061daa42c187a964a05085d82c10c87428040000000f04000007c1000005f04000023c1000004f04032ea541cb98769040372e4c10edb9880403b72d01 (cond (Nat.blt j 2) 0x1ba8c94b06df250e811ec1b41b60c2a0dc87d86f07e0c85502c11e22ad1f81f11f61f300da5806100a8752046c86b86d05c0037537637736737836836936a37937a2ec2e900a9654042a594a010a96538042a5902012f02f10a95428048fc9800190c041c64210904bccbd3d9084241b95c64b04031951410edc64804bd803d95141dc62109048e9900cba8304032ea141cba8769046deea318ec117016d1b70a8321804b9ae17192c12b02b50edb858046c46d4607926a40390333a0a8752804a17000d84cc4cc8ccc68c5f88cc3b720e0122483c942a04a9499c033d33e32e32f3303313602b30f01b80ed9838043b6616012ed983c62b049e4bd86943ae14e0113716a1c5c85c02a1d4e0133017a1761a10ae0eba728043fae9e0100ca87707aff7228106706806923d00cc8ccccd0c90cd4c985a4cd84bf725d824113732e13500cc0cc4cc8c88cccc8cc90c9459ca94cd0794a9caa04b4cbc8f8a903b6ea2012ba2bc06623e22b0e32e22ec0e70eb0ee6ccacba05c4bc03883903b7216010e4853c62b04398be43a8bdc9b802e1950100b87610440eb0ad0ed5419cae4aeb72dd82412642ba0fc3270ecb538048b05844b43bc1a87903c4032832932a2fa32b2fb2fc13f32c1250fb06eb8c965a04c9001d0c9410f40eba828043bc4943c03c6e31d0e81283b7256010edc9780654f18ac1975c64b043ae54e0107f127753c62b0771fd92c10edc7580402fd2ed2ef0f31330eb75380439c2e003729d41ebfdc7a043b72a2012cca8c942a0488002f62f72e72f82e82e92ea2ef1782af17900ba8720402ea1d010681e9009875504bae61c842412ad0e023113017122613f2bd00dca8704aeaa32596810edca78048bc7a7727d92c1fdc9609069f250a811f500bacbb0af0af4af8afc9845b003b725010611795c5d9227ced9610904a9432e274b840372a14112600b98b9cba0ae0ba4ae4ae8aec3f4ba838c8e8b889fcb844a0b8ca9c3a8ad01d8ac8ac089cbcbad64b049cc9d07fc2e94c6010ba7528042d47f9d4e586c10feb8d975a072f65d6810fedb880432d48601230b5da42a0402be788bee329d681feda7690403729cc100ae0aa8aacab0ab48b88b05faeb659281bad965a072a365ac11ef265287c099cac49b8ac07c89acac802dd50410c02b52b62b72b21e122d13b22600ac8ad02e1d0a010cb74280402e1d8c1b87c96b072df65ac13c02ad2ae2a12a600ca87204a903b721e010e900aa8aac9ec9f49f842a312c0ba8748045f8a844b80261d1410e60f223112c1af17e00a98aa09e0aa49e49e89ecaa8a888fc3a099db129f659281ba7d96b0499ca849fc1dc7f8600a8ca9000000fc12a42742a52752762770b92a61f907f23523f0bd302a5d4e010730087532048bc9b03b72e2011f22691a81e700dc943046a1d52582c100943250486150281b8c943a042a6086010651a10640eda83804027727826926b0ae0075325042b81c089859742109049ca9765d281ed976090402722732742750a927606f076260d97e64b041dc8f6a365d6810feda88045e0294026e26f2702602712612620a52721231e506b26d17c17d16a0ed9658043b69d6011ff00dba7704036a1c4122743a962a06dd7592c100dc87704029d4d810eda438043b2dd601c75d64b07690842412c032ea1c100dcb84043fb2e20100cb876040372a1011eb1ecdc87609047b0e23913f0740600eca538043b65d6010f5d97f64b04022a 0x5d5cb3ba1052350e0468187012c52c92892cc6f02f91a08c50a804af4b04a04b14a14a24a34b24222fd1fe781f866d19d524ee21d258ec187a942a048c42f119085d0c281543960b0404aa4ab47b4ac47d47e4ad3ff37f32c32d3a0da8410904cb83c90bf6a18c24133b3b2ea58e41421442e4da21e58ca813f83a5fed6329050fceb2a1358ec146c0032103050e94c6582c1008543104cfc2e14c6013a5011f91fd2811c12851c51c91ccad52880108414127a47c3ab36a0043207044a0036a58c1cba9609072ea58a413f42b23a33e71fb3ec4761fe0fffeda969049f0acc436e4722fb4322fc1a51a72fe0e2879653a050cc99bfaea5a413b612a3662e437646237e3ab0623753b737a0119e1ea50e815e16a50a8118ad428aa1f596c10b873280402e1cd011f9321760b048ed7011b91bd1c11811c518918ca951c89ad19edd7192c15848440edc948045a85ac8ec0325d04116b16c26b16d1eb27316e16f170011a91ad1b10f11b4a851b899c4e4f2c7a82e1d4e011701ed2390f200d987506e3b65e814320b573a942a04ec4b843ae08601a75d64b06e3250a81235177ba7c64b048cc8b098a0e9d0a8116a0781ff22e010c87ac9e09f08e42e148601008d10aaa1f592c142b010b8d946fc9e478c3753a92b047989cc9dc8d49e4043a43b1b943c42c43d27143e2371ba1bb1be4260e322683a942a0478853611bf1e1010e10e50e90a90ed0b49bceb50f01f01f48d460a00a1b8c643a046dd08c91bb38380f22348782a3590a81a85d64b04d846ec043443543642643742842926b3a94384390780792313b90064325041ec1f403190801879643a046c4ad00310c941759642a06ea710ec148025d50414261b1cb97549072ea552410875218042cd486582c10a9321804fcd00651b725d52417c7ce0ea54a811af1f0651488619028120cc6a3594a8101094fd50983b724e011f193c642a048848a47fdc6409064f194a81521640b0403fd3fe3ff3ef4203f22344214221fa23f2601cf4111fd0eb872804bfdc654905d00c65250428c9e4f953739642a05ce994a814c95488003f73f83e93ec22e6ffb595241fed640904037194c1217640a06e1f196c10b872180403f03f13f23e23f33e33e52273f43f53671eda87ed6b06ea7b5ac100eba86046dc7b499c02a60c01236839642a04d0eb8328049a6e325ce810a972180725f58ac1b97c42b07f58842410eb973807ae7f5ac100f88f8c584f90ed0ed8edc7e4cdcf9861c1f87c4536728b302b0d0ea872804d3baa8edc6a048ff7195024123c23123200ef8efc4f4f80ec0f84ec4ec8ecc7d4cccf88cd4025d90c1009864304794c072073ba9c64b0661f192c122c07306022622d1c1b94dd90a81538642a061e590a810a10a98538042a1c86013ae23223400ed4ed8e98ea4ee01b132300ed9828041e86c8bf8bcee9718ac115c1f53ab00ecce8ce94606400edc64043b590a0100ec0e80e84ec8c94c880372594106600dc64307197592c1ba8c62b047eee1f192c11fb1f300a8212047dc7ec88803ae9d010730eba21806e17592c11febac942a041b43adcca010b71fb0711f800e8ce90dd0e94ddce98e84ac02ebb67d96c12aad9edc6a04037254c100da94304487197652c1ba8c95b054ea50a81)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x15b25760bc0c226e0be0bf3b63a83b538df828cebcedc04ef06e016c01f02e04e07802c81b059c2dc05a10660cdcc05ab5ac5ad57d5ae5a03e25af3a84ff17a1fd5565dd3c417906560dc83a25f590e8113c0a973280405aa57a57d00c4320055b83b70ca010b310937c0ba8528045c0a4b126c0b3063984d63b0418c05a35a45a55755a63ba5a73a0974c63b065f190a8100dc631046e5f217630a0400615654bf782ac057e56f5723a8489914374859642a04ee04f8057b57c57d56d57e56f5703b257f3784ef2b3fed9769052f49a4a4a3fed9439048b42a50ca01b5c642a06e3190a811640edb5280473ed7590e810a97528042c0ebc400532160462c05725634e52f40a212f0f0321860b043b6e0a01531760b042ea0ca01194d902ae1f592c1130874960b042e1d4a01360521740b043dc4ac053d759643a06a3590e812a633c0e885a643a04053652b0711d294433a46f470072218630a04387fb58c241014cc02a614010ee3b7122215430a0403371ba06e06d014f54f94fd4bd5814c54c8dd1584ce92c52f12f53f94e47c5390bc8bcc653a36107b2ad1c03fb71010fedca8052b89f50d01893a41d43f2e16010feca88053a481b5193b53b9106807f522014e14e94ed4f14cccad2c8ae805375382b653952953a52a52b36e53b4ae3344ea1cbdcae49852c53994c94d0ced3eb29f592c10eca7580424e947d4fa0774fc07a4fe2bd07b43d34cac05365375383e94302f60ecb85804fb802ea14813e93ef68a078014c54c94cd48d4d1495498da14d4f98cb94c0c914b8cd4a84021d0881b97d64b041a4a88ed01a8500dca95049988b4bf48e08bc8a9932e3354f833646ffdc6309046a8c632a04ffc1c94013f53fc7e8f84fa13b612a58e813fc5924f50700674f785a963a06e1718ec1b5c973a06d729ce814445f6508424142f00d9745048e47013d53d91e90dc8dc62f3973d62b043b25d601fed62090727b59281013f82e32bb65e810feb858043b2a16013fddca87690404eb4ee4e23b74e0a74d63b065d358ec14ba2be2e81c3aea16011538002744e74e94ea3fe43d2783ff192f92f1d0e582c1218430a049ecfecba52f50d02150ca012eb754963b0404e4004321204c274b5c943a0404ed4ef4bf4f04e14e24634ec3fb46137d3fc23b37a4e84ea591b11b52b93a51cc6851d08f53ac69553b143f23400dba5304036e90c137e0da74280402e9d4010edb75804647c430212b49dcb876904a4ae2c3b72d6014afb5ca43a042d4c8601012e0ea6df659281231012cd2d50dd0d51d50a529906a5828174a960a0421d0c6014a500a431504861d02814a542908532180509616e90e8117a012e52ed2ad2b12f50c118518d0b12c11a11b11b51e404ba4bb4bc4b73e643306142b012e12e52a52e92a92ad2b12ed2d8f947992c0bf8026151c12fa00754220401d509013202ff007532004ce052230630a310cda1e594a810fc43816643916a14d8b2a3592c122642c6909004b14b24a24b34a34a44b4469 0x5ab97f83a98d8c82ea7196c14fb33a4fc0a8532804d9cda13e0e3e0dc9876904333562662762d33b62e4b333f9876309053e818006a56a64246a76776a867967a4bc6a900a9866048ac7fc7b41a92f56b83b5a843b92cc7e0867d32f4391d0ea10a8100a84360431bf3601b3b5c983a04add090cd56a806a16726756692322700a873280406a06706a26c49dd704988f47d13f13f8067d67e67f66f6a06724b46a147a07d0075436053898dc54f3665634019f19f59b59b99bd9c19fd7c90bc3b6612014f636162d4e5985c64b0616590e8100a84220538d1d4d996beeb25d2814224a52ee0d9bd2e5380d8402a1c8812bf5fc52b4ec53762d63063e019d19d59d99999dd9a12ad9e11c4bfc3ae1d6010eba758048c4400a9766047e07b11cd5ec49c7943d4869d02813c33242eb6390be2ed106b455623a4198b0720cf89019c19c598598d9919cd7b8c8d7d94954b078d584e00a7434058dc294c86011aa0a7321806e9718ec16270feba5806d721ce81c87d64b04cd8df0df45e55c8066766866963966a63c47e66b4645bb37f0ee5703363ea718a0ff0e1782e4b5c942a053907958bc3b6e8a010f10a843280464684734a9156b17e210e582c11b70a74328046e2e9f592c14e1018cd8d4ef0ead5f588d7c123bd30063f6606616316335b46633eb63c40025d5141b5d974a04021d80c1311d8ecba8609057ac8018e98ed8f18b18f58b58b98bd6bd8f96b9086442c1563cba9109056813f8ed15c11a91aed72592810edba4805798854a763a0552a18e81543a91b04ec0850c42815f598631090509d8c681018842d50ca0100b5434057d85a8062e5fe5ff62063046b46f4703a3baedc8a051d53fcbe0bd93c4d855cd4d4062a62b06962c5fc62d5fd5fe46157f62e5a242762957e2fc5b55b70685ae75421090715084241f542109050854c2c10054213041d950e015a20d96548061e5952810a97548043b715201dc52109046995e85a1d4e582c14370645283a05715fb06742236e4a30f0680314c941b87c53b04733453fed9f54b04df833a41e3093ace3578805ee12c3e637f3a1017e57e97ad7b15b95c6a35952815234d49086194281017d97dd55f85e85f95ea42d5fa3f31ae31952810eb842806e1fb5ac11ad97d654a04d20922b2805f15f2417cd78d7d17917950a17d4fb87fb7194ca411f7749653a056d950c842415b9739652a048a83b65ce011485d94281421650b0488e5f590a81017aff7194241fed6509047e4ec0f986b8fb8ec8ad47f801082b7194c2411360178d79000000bc13615e45b45e55b63f95375e63bf5e14f00765428055b48deea7596c1271b95d64b045881d94ca010a953280449cffd6dc21d4ca010f00a01621631641375373f5009860305394025d8cc10098633043d0ced4b16d9086182c13bc0a98428050f02a5d349ad4f830087546045e88b89d4eb01b4590fc85e005b75b83251dd0e58ac1339006432104021d0d014a40d5f43e03bc38c5b42ae16a50e810ac0bc3a02a00af0ab016c16c56c96896ccf9d6d0eb45895e481405b1) (cond (Nat.blt j 6) 0x14200714220a307d01da1da469dda9ce9dadcedcf1cf55fddb1afceb1595af029d0e81b06ac2a8036590816ec0ab6e60b9642804ec15a81f4bb4b85b84abc1f97a55fca853a1ae4ffc280cd41a4699c005432504ccccd8cd4ce04007542605699becac9bfcbd0e373c65d43b0407627637647347657375796b77663a753f7610a106633673b3381a71fc1f057e0a9521804724bccb306e4d568111e5a93b67d0ec134db14e4cf0c899b12a8d932a054d4076076107d394de5f190e8128452c0076400054f0cf5590073b73c73d72d73e72e73057273f6b237f53807a7ca849e1c98390d8c7f08d49994a8db99fcd9cdd4da4dd0073a73b73c72c73d57173e537739079321960b04c85d02c1d43210907d0c842411aeb97d43b054f0552ec97d43b050c948d4d14f0cd771bd0ec11e5718ca8101cc5cc92c1c8dcd1c99a98dd81c150b8532804bc82e616a4ca813f623a36233bed6f43b04ca8c85902c14b598d632a04072b72c72d6fd72e6fe72056272f7306a236f52806a07acba643907fb590e4133b33c33d42523452932e00a98200616990a816720eb852804b886c41dbf7190e4119bf854fe089eccf8d814b14b4d8ccfcd840726727728729cb9743907725d0e4152952a01bcdbd88c4bcc78cbe005626b832fdc654390406fe6ff7206f07216f16f25357224fb7426a20f60f90fd0fe46e12113a01bf5bf84f1bfdbbdc81bc1bc5bc94d1c85c899d13e99c5c3ef49a843db550842410f60f80f967a0fb0fdba9c54b043f4a899dbb2ea5a414802a59001ba9c52b043f14c58891e99acec5bd53f11a2e5f152c10fc2c0359510167bed6f54b07594842413271220065325052f53cc494aec03fb2d016b93291254772e02bc4796bddc6f54b07b27d52c12f80ec973804cb325f552c14f600c33d0e401bb1bb44adbb9af9bbdafdb8148dbc09c198d3a5980b3be12c5b927137800ba9630402ea5941271665233ba9dc6b072e9952415215f246a63b3a16e5ba9c62b053ac02a508012b30eda42804cd403699041ba9d64b042e806e26e31214616e46b46e56b64f96e62665774bf6e15f037c37d37e5448835af26736e0727c032a58c126726826963c22a0a74fa5eb62f63412a6be32046601b81b843fd0fdb89ac9b8dacdad1ad53dd8d5b91b958dcc90c95b9848d200d76400403619001663d74210907610842410a86428058e8c953a849428772ea1a412612352fa06632622e07f1f562d2fb2e82303732e60782a92ed3a52daccdec02a1d5014f50a85218044f43ae616011582a52a80063212041a87ceea310ec15a706bb5c643a04dc81acad4ba92f143806b36b46b56a84ea6b72f70764328041bf7190c24152201ac9a89ad13cd4bd3e8bc806b16a16b26a26b36262ff4b83662f55206323681ea5fd6221806af6b06a06b16a16a26b26320a662c0ad0a87548048d12f21d6582c1421750b0406aa6ab0e96ac67c6ad67d67e67f 0x101dadceddb1cf1cf9db5b81af42a10ec23b90a7)))

set_option maxHeartbeats 2000000 in
theorem ok : empty (outer blk 7 620 8 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 7 620 8 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1129 : CC8.value h 1129 = h 4 6 9 := CC8.value_turn h 4 6 9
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930, v292]
      cases h 1 2 4 <;> cases h 7 8 10 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1129]
      cases h 4 6 9 <;> decide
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
