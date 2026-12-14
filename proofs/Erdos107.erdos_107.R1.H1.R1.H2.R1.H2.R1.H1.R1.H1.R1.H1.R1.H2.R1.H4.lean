import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H4: CC8 linear-resolution certificate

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,false)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x116883b642a072e7592c16802391ab0ecb8380459f2e7b5ac1b87d65b0459801ec1f12292351a61a81f2407807b829cc8201006432504025500c1484d003595141a7b943a06ea3596c10edba780401e41e917f1ad12b1bd087986f87801c86fc7888bc7841c45d48b06a4022c17d28b00a8734044d20e550a81839642a046e891bb28b22e006fc7907f08a05e45e85ec18c68469c01cc80811a21ab1aa873962b04699d4e58ac1739642a046f032e1ce0100a87320478b590842411b2b87d64b046a08946a43b29ce011b1007c07c46e87c87f85bc5c46ec7dc1ec1f81fc280288191085d82c10a20a6dcb62090772d8c2410a50a60a70a8007432506a1ed8ac1a87b63b06a1ed92c10087420041f0290f75421090401d500c12c014c8081538742a042a614e011c3bc4f45c0036e5d410f00b60a832080402a14d01a8b743a06a32dd6810ba006f468869c6fc4f44804f85984c44c84cc4d04d400032101043007a04e46943e44845b43f87006e45f868c6ec4e03f04e801d0818158516b0f7104b039c2e5d0a01009740304012f0b4006d07882fc3843aa10e010ea1210a00f10f3b7d654a043be0edd0a81005d45e86c86f84bc4c04c45ec4c84cc4d04b84d44d84dc0215014113713813b13c13f160162163127a8cb95a045b45d45d05a001ad1771af12e72a1ed96c1065006ac5c06b03b84c0325d0a0138f411480ed6540907f5950241ca9ed6b07b2ff5ac10feca880401a316d1a512448391b0068859c68c3942a5cca010c973280441461c8005fc5906803882ec325d4e01dca97690725fb5ac10eca988043fb26201ecfdbaa04017817916217a1a60f70f900cba82043d402ea1cc1ba8730906ea1d0241dca876906a1f2dac1a8cba7a072a1d4241dba87690772e1da41008743004021d08810edca58043fb72a01dcb64090772d942410edba38043b6e96010cb8428042a610e010a512c0730beb973209041ac3d828ae9d50241b975409041803b6e4e010edb9580439e612d82c1fdcb60904e0760630953218044cee614c241ba853090656dd0e81a5c973a043aa616014e972dce81db7320906a3b6de81243faa16010b8eafdc9a07725d0241004c44c84f84cc3a9d4e0106bba97409047db7540906a7b6de810fea988043aa60e01eafdc7a057381810004a43c84a84ac2a432dd4e01a9b753a0772dd02410a93218064edd0a810048839c0372e401db9876904036e5cc10ac2c2b803725dc1859743a04bdc7540904214c8601494a8c753a04097b654a0662d95281a8b654a0432e60e0100a8434060e5d0a812800f20b70bc0f4120071072541cc2f41d01ec19b72e50241421960b050c6582c100ba9710696e50e81a8b943a068ee50a810e20a83218043a8c8601532760b060ee50a8100ea834042a5d4e010edb83805267fb594241087542806e35952810740038029400000bc10e00a90e10ed79f009876305f0a95432109042c8c85d82c107654380421d50e01a8b643a04021cc88106b0a983280432e0ca010ea83280662d90e81a87ed6b05bfed640906e3590e81b9d643a043b6e160100b98520475f72e5da41754960b06152582c1a8b975a042a150a0102a32e5e810cb9328076e5c8241009732004006806d0a50b1000009f0400002bc10edcba8041ac010c85c100a9871042a1d0a010a9742806e61d0241874960b043b6e6201dcb960907f6e58241db96409076e594241db9740904032e61010cb9858061e5952810cb97380432e5d601654210905950c42415a61d4c24198754090429d50a0115f9732109061e590e810a87328040401d4c860198532090432e14e011f6e550241a7cb95a061f2e56810edca78041b03b721e0100000007c1739542a061e550e810873218040000004f0419400001bc100a8754042a1d46010a875380432e1d6019753109065d4c8241759643a076e1d02410a853180590c842417dd64c86810a53218076e4c8241a5cb93a06172e4e810feca58043b7216016f721d02410ec8758040000000f0400000fc1000005f04d0cba9880432a186010ca87380402a1d841ba87609043b6ea201dba9609076e9d824173a962a0432e9ce010000001fc1dca8509042a150e01db854090772150241caedb8a043b214e010feca7807b3f6e281 0x76e7d92c13a287b942a04ca003f63bb3e04243753763e10700713a1fdb964906e5b6d2c1071db94329043901d41c41c81d81ccebc029d4d0100653270614e50ac1653b42b054c9902c1521640b04eac62a400fedb4043fb6e2010feb98804a0e3653d42b0521b21003ad3e93b2368fed96490531390a85218042a548601421f2d9681a7cb65a04e9853f8572bae62814ae5bb52c1fed430904033e33f1ff5084241b96fd4b07b2ff52c1ecfb98a06172d0a813ee02e1750ac1c85d42b04fb4fac037b3e43353a11050690af18720dd8fac037a3e33343a0a8cb65a0489f2dbb52c1fecb649041942ac19e61f50ec1b95d42b0419f2bb66281879521a04f8c18a9f2e4e81719320a06e4f50ac100ea8dbcbb0eacdd0eb0ee0ca4ca8eb4cacdd401d940810aa0ac1680b20a97218042c802e590c100b96450772e59241b942109045a21da50ec1875943b041d8c860133d06d0098733061ce50ac10a7321804029d0d0154c976e58ca41071b96dc4b041c61e594281879652a061e594e81dc42109076ea59241a96c42b043aa1c2010065207040194c1c10fedba805f0062105041a21e588681fed4329042a1c4201b97d43b05c658c2810cb971804036932e33336b3772e82e91342ea987b53b0576372d4ca41dcb4209057fb42109057987cb5b06a5b2d2c15a9fb6d28100ca865042fd70e3ca8db6b043a9c8601a65cb4b06e594ca410fea87804bfa9f250a810ea6508069f194e81dc9fb4b071976d2c1eafdc6a0403352fa3363632b41200b90a873080403aa61011caee61ed0ac1b986549076d0842410a8650804036d91410b000ab0ab76e5952410a9650805ce594281a96ed4b04aebb5084241b97d42b0402eb2683342a52a62f100541010401508041005430105800652050401950141217650a0509d94281421650b041d9486010792630f9076d54210907d508424123f0edb548076d484241149f42a1c860106f879642a049fee5b552c100bd4afcbdcc8c9d868068c692a1ed4ac11a71abcb6d54b04021c8481a8b642a048e432e086010ea8218048988f438fb5bd52c122bb8d642a0402ec2b12ed2b62ee2fa26b0b72ef26d2b726e00651010401948041006530104019500419876109041b4036ea5411a70edb978049b43fb6e6010e500b987106e61d8241b986409045d03cc3d961701350f40f517917a987b62b043dc3e03e45d02a610a0117b1e9126272543761b043e401d5014117c17d1260074306044e8a90b007532705485d82c11c3d83ddd4ed8ac10f766e61442412300085210043e82a6086011b298b742a0400fa147b72a14c2411b9009f0ad08cc6ac68dd52d82c117500ac402a615812bf0a9542804021500c10ff0aa13600ab09c47b89d8ab8ae88ac8b08b49dc8bc8c08ca61ed92c1987b54b0419c58ad9084241b5421090419819e61f2dac10a30a86428041d950a01065987b65b043b726201b96540906e6150241db65409047e2a3b6da81a8c965a043aa1ce01dc96409048d4027b26026527d1fa1fb1be0661fc00dcb97045ef6e588241224225dc9876904026194c10a81fa1a5d0842410a80097603076e5d82411fd0cb97480402372a01f123d1f61f7222225005432504c0b70e2382b001d90041007530504d38898f103264321740b0489c8a0022906f38023123626e27a1eb1ec1ed2371ee38f1f512417d1e2432960b0501e344500987350488e0ca582c123ed643109045fdd17d008c48841ace1ac17e6913c3f83810008ac8c09a09d079479879c8c400c841410a106c0075401041fc2a5d42010a87508047e40261d5c1853962b04188032e58c100cb9650479c3d85bc6d00250c9410b85428046d002a1950155f0fa8738045c4d12a3fb5a810f00b2ca8d65b0402371fc2212391b61b70098765046dc02e618411f2e3596c11720ae4b2e3b5ac10610fecba8058ec9fd6b043b260e0101b1401f82301ad1af) (cond (Nat.blt j 3) 0x1839652a045d8a46800753220573c41a41a51a61a7071876cb4b061f2d0a810a0268014f94a04ae172d8e815390c9981f95dc87649055c81b00123c87d42b055c01a804fe4b82949c39c80075212053e06c431761a62311a9232739521a053a004b5db653290450a96538048b48b004f84b23ba52e194a845210e10a75218043a05c0492d9750ac122a014c13d51cc1b9d4e50ac12538404ad527a5c963a0468c3fc898052c53a4ab4ac53f16b105b01b48948d43d0052b5394aa4ab17a179224b96d42b04680352152352553d0f2db87649048c81a805284ed46b066332db97649052e404eb5344a54a64f132cdb642090449cccc4a04a44a83e8cd0de12dc32e5ca0147653700ba85704ccd38de1210604f1975210904cb04f53e402950d013443a84fc4faa5cb94a043e04b83e81cb27b59281013a11f51fbb2fd92c1fecb60904de002e580c1421b60b07f588424142a721960b044fc32e50a012204f3120c87d62b054b06011d11d6972d928187cb64a04329486014ed0ec87380549c3e91ee96e50a81421013bd2d12e53c53f51b90c8ae91c12e819c1a11dc8b01a45b08bae61d8641b9876490498c6f4bf4ac499429d90a0118bdcbc87d82a590a010ed9838047cea7b6da81987d64b0490e83a04372de2624b62b918e36d4bf4e33b10139d2b12c53a519919d1a01c1b0a754380402a1d5816c2a1d4a014b222b537642a043f8fa52e8a1b61b41b2983b42b047ac01d88401217640a076d884241377fdb64090402d8c941237a5cb63a04ab52dfb3f6e681012e91fd2912f13a10e50ec0372d8c1a7edb6a0661f6dac1239ca7db6b048c03fa9ce010ed9858041c0da88cbabf6e681985b42b06616d0ec1a5c863a0697250e81fdb4309045a81ac5dc1b004ad4724774af4bb42c42d42e00a7535041bd1a08a6e61d52413640ab2251b422917a17c17e548b41841885bc04aa46f4ab4744ac4b842942a2754ad42b47512b4710691e500edb94043b6e5201430caedb9a0403b6e901123b987639047ec5d661ed8ec1987b43b06e61cc641b987329043b6a1e012640ed9428043fc7df72d8ca4106400732100448003661041863942b049dc7d45b04dc3fd0d07e45bb63b6d281987db4b044e2e5904241c96db4b043b618e0113800da867069976d2c1361d650ac10f200a7524050b874344a713300dca8504d20e1350ec8638043b659601ecfd98a0765bed2c1011e8fb07a7c965a044d04bc4cc2a194e010ea6538044cc7ac4d04b804762cc7818c7aa9f218e81a7c943a042a19060112ec86db4b07abf722810118909d0b11911c0f84f88f8d0b47a4d8c036e58c100db965044d47a4fbc3b2e62013ed0e8710b90b002a1d4810ea87580512393f687b643a042dc1a42e41a84b42f82e802d0c9410073212042f42e858c2cc2fc306f070071b87d42b041e44c803b70721ce269f2d0e811403b261012bd4340a507b87cb63a041e2d8f50ac100ec83150a44b0f944b403f73b20a40710a2072073002969f258e810a6c96ed4b07fb50824100fc90eceb0eb4f23b46e5f592c123b2353be43f0af4220eca758042bc1fff6e4ca41b93d62b07abf6e281ed62109043fa9d601a7ed64a0403e93ee4323a33a43ef3cef61d6592c11ff0a754080485d50281007543604019084c122df6421090449ceeae5884241b95d64b046f49bcef4ef0ee90b0efee17592c1c85d64b043b6e1e0142c42d42e42f 0x14f12cafcefc3bd9a042bd1cac59b5ce594a8100b6525054bd4840541760b069d6d92c11c00ed97480578d4ac036e5dc15eb5f21c036d94c1114a13e806e067d4ae4b85fa5e9018c0accad0390a6634f02a6b75d64b054e5d0a815bd5251345e62a92b44f1a8b753a043255060100db74105d4f58ac1ed7f64b0727b5d681012ca5d7592c10ca7538072bb65e8101a919b9ac988d9bc19d980014c84815a967a00854340428468b6d90c24147d2a34af2a4dc62109042d80318c941583b72a2010791ad3cc5396a632e5266a54b60ab4b02b900ca852057a5b742a04321d0a010fec858049bf23b6de81c87ed6b058a8036dd141fed6329065d758ec1c8ed97a0429c2a02a56945f806736746756a15f267663e525ba9d64b0432ea160118543567a5a2019c59f97bd8ed3d83b2a1601ca9d64b0616a58e8185a943a0772a5824142f57c019a97a6a1718ec1ca8760905788a8d1e88f6165d0a81019998ad9a19d17957996a50c58c57a17a432ea1e010b3009764304026190c100864260402190d81008762304021d8cc1062005432305b2be5fa5646352e3875963b0616550e816c4f02d18ad8a47fc8810e002ea1dc123d46923e23f17d071459b87007421104d8cacc01d0c5410a87418042a5d060122b5f14640a30097321044c405fa1fc07343e00a8736043c95ad4c4362f384d76e50c241018c97dd7f16c95d402e5d841fecb7690599858070edc838060f2d8a8183cb72a044c9c86d82c1018ad6a819d0e90f56bc062a5a9c87d64b07721d82415ac43a017c52b9889883297592c11781fe4bd128fed62190405e96325a35ef5f99432109056f216590e810cb9438056ec2a14ca0127d0075320057ac6b4056062c5e9195882b660c84241653210905588bdcdf432a0ca01a8b653a0405be6275785795e46517c180c8c1843d47ed09c7f0bf07b87f56956acee96a508d6b0fdd79cea41887f81f8032e55015b90cb543804e0ca8428041beea3592c1a85b64b04a9032150a01251ec1eb23b59681c8edb5a047ac036d5141953d62b041dfb67d92c1fed960904036e50414fd0f6015a95ac7d15d43d53f005eb0752e53c05e95eb5f75680602f200a87220432e1ca012e25fa2c6b879c5ac32e9ca01236e1d8241db873190449a9ced8ac13f53e70a15675684fa4e00097541042f405e15a65235e256056152446754af0015081410054305041d9502010cb9c01d884811bd1e11bb5ab0fb3e73eb56f36a1b23ef562016857a94ed69c021d0981008742104b921e5d0a81879542a0661d0ca413e51bc12e0cb952804f8cf88021cc9810b000953210405b35784f55b45b55e15325334f65b657e0097647048b08b76e590a41b96d94b046f54ec6f0aeccec8b46f8a84ad4f954d21da50ac122d33f32b2a400654030585b30eca87804032a1c810ca87180432a1ca010ca8758048c88c48a06f47f1222956522e1ba1bb0ca853806a16d0ac10c8521804021484810ca821804727d1e71e400fd945046ebadbf52c1c8eb65a048429ecafd9b048ac32a58e01016b07beea350ac10cb9538048b109254f50ac11b50fec8780723b65681014f56993e158c520934057800ca9840420ed48e881ac053a4b753f5a34f5560d4321090400c840c1321540b04c85902c1b96d43b041d94ca010076320042a58ca01879632a054c5902c13ebdca9649049cc7fd4b13f019dd658ca81729531a04296e5750ec11e65270a753280405655664e44e51e50bc1ea52d0a8731804dc4da0ba0dc002a5cd8137347a231460)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x407bb7a06fd7bc7bd7e96fe7be26d1bcc65d43b0500d9a05c18f98dc299598ba9bfd8e91bddb1eb01a1decfdd8bc9d18d9f8819f597d0ec106c01ee1df5e89ce1bec6a04ed9bdccaa1f196c15f6065b75d43b057e72dfb5ac1724689948659028120701ecdde1df5ed5ccdbd9cd10b5cf898c99899c9a84d99ab2a1d924166172c2f3cb6d43b0508119a5ed8ca816376310097212058d032e486014ee758ca8101eb1bb9eb5dd9eb9ee9cb1ebc1c01c46c9b23eb65d43b0497363b723b23423e23feca9649050d5ec90eaea1d92415fe2ea4b8226a8b652a06a2d8ca813bb00db633041f8b23e6250ca975806a5ed0ec101e8dda1db5e95ec5b99c90580ae5cf0b7ab4337aa6eb5f86e8db64109050829641a04ca5906817721fd6fb732a8b732a076e7d0ec15bd433cb7d43b057f1bb3b5bd0ec12bd22c0cb721806df58ca8101de5cf9de9dedaf1df02c5e8aea750ec152455af4c0c87328057dd7c90b359790ec1728ca9d65b05d9c2a54ca010875328048b5cd007737747a07751772219532109048f93c87daa6d94e810cb6538045d9cb9ddd389de2ea7596c12d79832a4ca0101db1db5db9de9dbdcdc035d90c100d964304036990c100db6430401d90d8129cf148c5ac2a590e016b700a643405b80c86582c176d00a960305591dac0298c181a7b643a05da1aa4029cc0816a5166007320105ae0073e7286be3be3e30bb1003b72881eca876905c01ced9f5cf1c95cf5da5ae9af178455ed5730aa3eb57843e102f90d97a9ad56bc5fb72d9524157932f5a16680ab67157b57c57dcb7d64b0407386fd6b867b1285e65bc5b51294807376fc7387217397656b66b767a73a12700cba8004399cf82e56cc03b2a10106d0e41266ba32a6e608cdc333901be5d89bfd4c14fdbb5bf006b26b33354362750dafc07326f76b16754bd5644e04bf01ccdac1ad8c99b8db894ed8ac26620e76dc75be5b91cf19c1cf42881b4073273e6fb4f423a87a942a041a03b21ca016f607406807573a53e06a07f007542604400a875104da729f596c15a706c23301aa59a421d486016bcd652109041a807276a66a772e06c53f076539008743604ca0ca50a5aadbb8ca89a04f1ac8bec591ae1add4d94c01b003729d415ff06c57a56cc75d64b041d43b1d4e01ecfdb7a04072f6a06ec093948ad349832a72932407001c81b95c85c89cb99fda813adc8dbac02590881db9420904025084c162e2ff421610b04ffc3f36e4842412ff23ddb9610905a990e594a81009861305f19c81c861ea5968187a963a042a5952016bd6a86f472063452772111114199a9c032e5d015ee4fe01bcdc859c9be985a55685253a30097420044994e402e5c9416da8c1a806fe66f6bb4b41fa009642604036e514100db94304ef8acc02d9098100b64360426f35733d5c806ea6af6eb6ec66966a62d6eddba9769041e21ea50e816b073a942a05bcdbc6e9f592c100dba75053dc329d0a01669ca7ed6b0725f592c12b700cb976059cd9c93ad3b16ecb8cf9122bb66d1c03594941b9d654a06e9f596c167167501af5bad8f18f5aa1b9002ea1d4156e4f34ee36c6a4 0x72e7f9ac16ee00fe645043984909060d8e3cd4365f996c1d97e54b049ed9754907f994c24100fe65507f950ca414e1c8d653a04182673900182106384183e12c42000a9212042e5c86010cba218047097bc3a57898e00062943fb72201cbfed9a072365ce81d97e42b0401f9bad652a04e913a40062d018e2766a8b973a05db558c032a0d010aa060843fcc6190281a3b921a04328c42010018ae062c018bc7b40629616a5ce81a5b973a048f1d9dcf80062ac1870062b01875062b418b9060a8182b062b8187600ba9670432e61201060e032e60a017b446a0fcb988041835984210905d880210c94126000a8763045cdae44e4036591c16b100db64704037191c1d942109059f15c54a9990bc8ea91980310c9414fddb94109043813f948e98ed0ac13de8c18741fa060e47edd893dc18284a9a95b43b052e071ff1850f472e068a85b43b04ef14adc8c32a146011fe0684b4859721a048808888982a88908955c8182b573001879061e818a6061ec8a018a022c5230018786fd22932e22b00187606181fd4395c91c94ca85c43b05cad38c183d061b95b8c9d902814ea4e5859321a0432e546010a8510805464c828100186f060d1ec41870060e41871061f5fb9fbdec818727f0060e8d801a8af93a5fe91ed5e95d17fd7ad590b8946f50eca638040329d8412dbdc2f1bedbf3f2a1da417e6a87c43b04eb1c892e84c92e403fb29816a9060c9afd58dd81e5640097530041813882ecbbaa5fb5ac10bb4b907506247c160527640a041c06e9d882a0c4201763319520a052ec32e4c601001863060a0182d7e27e37a62331e66e02fa2344b216d25cf51dc4ec44a633a06c0a9621804584e90581d72d8a810003f591414a4ec7fd6b05d72d0a8113b00183c06084183d060f8186a7bb7bc77f060fc4847061905d139dde0af859859cca42a594a017a208753180418222f046e06e0873108044c4599ccc906195cea506810618f2a7b52c132e53000183606191ed42b85edba2a1ed0ac1a87b43b04dd5391af1ff0321c86016ba18581f91cb45e519c312b87c965a05a9d090c894ac0060fdec29d6d0ac11ab16ecaedb7a04181852800182f060c0183166ddb9732904341da5c0611370875408040060adfc1ea9dba0e5c8681601f032a0c6016aec97ed4b041ec5ed5521176b9d652a05067c43b0ff0018267eb7680609dfc01828060d1e95da4182962c0c9642804cedef83c94e590a81008321204320c86017397ea7b32a700c873405983f6e5da4100db9550591a227c44e137a97b42b0418264ae6a61716a5141d950601579db541090548aa5ed52c152e6710018287797e5543642b043760359eca768193c859edd750ac10710f042c01fddef1ce80261d4c13f466ba97d65b055dbfb5952413f46790c9721804073477177772e0ca973804414666c4f600ed645055b13a59a53a8fc11a407ef7b47317f076e73267566c67377472bb97d54b076e5d5241b97d65b053c5cad5a024653ec56d66442901da93950b90c3597f52c197cb42a056e43b25ce0101f9deb1ca5ec5fa5fd5d99ca9da1ec99c59daa325ce811354e1139435434cb6fe4b048a19b12fbf90842410ab669b73d42b040390c9411e906da8cb73a072df596c101e91c85f81f85fb5cf9cfdea9c8c9b390c84241f43210904785c8c9b9dc12c926632cbcddd86f0326c0999d2e001e206b) (cond (Nat.blt j 7) 0x10098725040067e419be067ec1a27065e0193c2dfe9fe19f018220ad060954a42b875f75360679dd814dc18235fc0ffb65da4134b5ab7e70019e1067e41978372f65d6814290cb521806d7650a810019b8066f419f5065c819740b75408057c88cdbec9e03b2dce016fbb7d942a0435f34230019b4067c4196e7ef302b019ff6200b35f55f6066b41a231340e00b45f2422cbed98a05ef43b2e9e015a0330d97f64b0419a30ed9758057a52f419b90019af066d019ec067e0196900fedc4043fb6d6010fedb78059dc3fb662017b57e63f2067d8fc57b1b85253a942a04286eb6616810a15f50a8066884a6eb660a810a8821960b042b8039951410aad95e64b042c2eb654a814b1521960b0419ac875962b042dd486014abcb7e65b04bf819e70fcba7805cea086812c32dcc601d85e64b06df614e8100197a066dc19e3064d019a0066b019710b532180418e837875a943a06d7590e81b5d983a0490668032e9d6017ac768cbfed8a05eb81edeab61f992c17b7b5d873a040066b01971065d819ae066e8192b064b019777ba7a86b60659508dad419667b06a74ed5ac063c5edc18e35aa7b2065e93a819a30c53218044803b2e96010fcba5805e8418f80fedc58043c317660e81ed987690400669418e7065bc19a7066cc1924064941926065c14060bc18336a0060c01837060f0f98f9cfa01838060fc186026c7fa063b0c7b37a1109c83e03cd38c18bc06385eac2e802e60c8127c06385deddf06c418f30ab5b86b5b8d652a04006688196c0669019b00648c196d42f1e60639c8fd0c42981822230a5b932a0725f50ec1065c82e5d4a0121b996e83a94860185b932a0403aa1501063b818ea063ac8850b028ee358ca816ac001964065f019a8063ec19652332b976f7b2062bc18b0062b85065bd0a01fd0a418e5228063a8196c531760b0418eba8c975a0616e50e81065ac00669018f5062b418ae065b5da418b17b3062cc193457c063b886150281063b1a98bbdaa6e3650a81a8ed97a055d8e980065c8193c065d019a0063cc193d00cba8604bd01a8c91d9802a50d0143a942a04aa032e90e01063064d8aa1cee50a81065e43b6dce01a7b942a0437fd0628018250ba06284328c86010018ab065ac1977063a018e907f2f90630a0065c60ea50a812fdfecb96905cfc280a88598186d7e42a453a742a0432e94e01ba5d64b04e2824c18a26656674490a900197106388192e063d9d85bcc32950a012a547d142e5d4e01451fc0365d0c156256353a2b72b6caed75a0400658018bd2b7062cc869502810a23aeb590a8136f53f0019250a20a3c8d643a0428ff990c241d97e64b040064841939062d8890025cc94127c538e642109054e10f94bc029c8481275973d62b041e2eb5952812752aebad975a06eb650a810638c18e74223632a1077060ab235d4e81cbfed7a075d7992c100192e064e818f70648511e933200a93220418600cba328041932bad643a040063b418f2064a819360629c18a8062a418f373672463243e36215c81e8c3b2ea2010eca828043b2a0e01073061b47c8690ec869892c00619818ee0649819320628c18a5063bc03b590c1ed64109044cd7ec0350c941cb9d42b072a750ac1ca9d43b072e750ec1381861160161321860b04186117d06188186777c1019245aca8b932a04186a378218640a040063e418fb7ab2a94216a4ca810cb8528043061985f0e9c592eb58ca8165b0018370648d4addd97e43b06e365d6810639423a51a117e6ec00bdce86e3594e8176a001832063c418ba063c818fe061bc1870062ec6f42e5cc20100a97320418fa06142c0075302041829759642a0590cba838043f2ea201063c802a60c81 (cond (Nat.blt j 8) 0x1001a3f3f0dc975490418ccc18f4006bd81abb068e01af706be01a75068e41af92f92fc065e8186f065f01e41e818720602e6081a6532346432206406172a001af506ae81af606bdc1a3806be0ab819eb00feba4042061c4288fb01976060001af306ae01af406bd41a3606bd81874060feb6549041974065eaea5d5241065e1bc725fadac12fe001aef06ad01a3106bc01ab9069b81a32062e94f80261d041069cc19654ac474111c41bc1c03061a9fd01821db6f54b041963001aed06bb81aef501e81ed92f906588006bac1ab0068b41aec06ad41aed069b15d8197a7e600ca877054b4ec4186710006ba81aeb06bb0182a6d90e8106794006b9c1aac06ba01ab106ba41a66068a81a68fdcb64904197e6271ed060c546fa3bea75c42b049fc19b70def9ca0bd8a9c9fba9ff5ac1066e8006b901aad06b941af1069909a9edc7a0419b724baea71d4e812c19bb0a98318072df50ac1318520a064edc86810a9310804006af019b1066c819b3067a71d750ac1067c419e1001ab9069f81aba06a8c19fc43c68193d064fdc7662d90a8198b753a04a9c25d4860108192c06894b8dba90904017e3f6d952416e898b652a040067d01ab306b801a7d067d819f75614b7067e07060cc19fc98b653a040069d41ab106af81a7b07c0edb648041825438742a0419634f43a9068c832e10e010c1aa2067c819fa00873200419f6001aac06ae41a76069cc19c18e8063a41a840629e4ed90a81a9d643a0419a6001aa806aa41a7206aa81ab60689c1a296aa6ab7ab5ea0694e6953b62b043b69ce01601a2b063f46064d5e84dac18fa06013227b7f15dfc8db818e97ee3f7065e01973065edee0197ca8c742a0419fb1fd92c13a23a100dc97504197b06084196706998cb42a056a4006a841a6606a881a6b06abc1a2006791090032a60014ab00dca970419230649432a60a010ca98380432a54e017e8983b62b06a57592c14a01c0261d4411419a4063801a2c0c954280437e040f00db7430418ff063b4fb818fe6713ef3ed00fa4600f8cb066cc18eb001a75069d81a77a97b65b0725f596c12019b0063a00069fe9d7592c13e13eb262001a34068e41a71069f419ee067c002e5d041a97d64b04cd49f579c63f0478063a80372a5413ab2a55b2fdb6509076dfd92c1065d5f9c3b6dd601067f019a87b11019a501d8c18bc4aa0a854080419ae062aa5d6d92c17ae066880069941a2a069981a2f0699c1a730679019a8067981a30428068f0196ba5b643a0696dd0e813e2060fccae616d92c146f6646650ca985804192b5a35bb973b62b04fc818ef063b818f6064a4192b20192e00feca407aa7d92c1fea9769043b819e2064e8df03b724e01064ac60648372fd92c15620ecb428040068e41a670669c1926633b73d62b040066d94f14ed4fa4f2d0a81001a63066d1eb4bb83b590a0100edb64040068c819f7068cc19fc068d01a60066c419b2065d5ff41a35066cc19fd7b9064cd7c97cc036ea4417ba00dc96704036a59c100d976104690032ea5817f0066db72e58a41dcb963905a9f72e59641065f9ed8026180c1064e8f98f9c02ea5cc1060e9086182c17eb066b028cf8c19ab066b819b7066e9edc1f0b81ff0182556000ba94304193ba8b942a072e7596c10b954280496fe08193a0d8e5a3f90019e7068c019ed067dc1967066ec19bc0019e6067ac1a23068bc19a00668819387f4064f80372e1c13f63f80c19f7066f019343e406e077062ec19ef0714ccec869d02811640f00e4432622001a20068b1a53b942a042e43b6d4e01100067811e11c9a 0x106dd01b3706efd10076530041f9cc6e5d4ca41fb65329042a1d520106ef2e5908641225065543762b041bfe0a853080765fedac1c9edb6a054dc8428185c964a06e61c864106f901bfcc87db6b05dea8f21ca810feca3804006f901ba906c981be506eb81be606fc81b6306d9019af06f9c1b6506ebc1b66004210304010841410043107046c018fc00dcb9305ce01aa173906a8818fc06da018fdbaedb9a05ce83b6e9201069e419bf06f98183b063f018fd73a6f20eda98806e908424106681cf81a6f067b819f112d067a819b86f10c7642804d06cf81b3f73c06d800261d141064c41b60064c261ee12c173e064c81969064d418a928183973f2018aa062b0036e114173f7607210ed865805c91d8dd903062007543405bd18b9de5de81ba2067c41bad06af14d19841be97ac06291fc56d5cb5cfc19e36fd001b7a06f8c1ba306dc41aa772b0d8a41bba72f07306db81fc1e194e50ac107a001b7806ed01be163e062b8182a06f99ca9ecc19e0064dc18bc0678dc9c18bd001b7706ecc1be006df5de018a17306290ea8728041b6b066f819b563c062b01828061fc1ae86e3001b7506ef81b7b06a06bd5cb81b6a001b7406bc41bbd06cb81b7a06466158cb818a0775061f9cb4206dad0f58f0192c425001bae06dcc1baf06de01bb006ef01af106ec41b79665d6d0ec1258e8fc41af212206bdc1afa1c1927068f0192b53010242a068c41a2c13006bf10c98f50a08001bba428068b1c988b41a290ec975805bc40db6f43b05bb032d8ca01638001ba806dc41ba906ca0fdc1a3f6376e898b632a0418b5063c4006e941b6a06e981b6f06e9c1bb306c901ba806c981b7c0bd06aac1a6a06db5bd4cacca81f82a614601164069b8021d44816fd535068c81a310be068ec1a396e4517640a041a6b0a951080656dc868114ec41879cb6d42b0438656d88681069a4598ef01a6cc9edb7a041a6c0c1926001b7c06d841abf06ba81a21069a83b261601069a81924001b7a06cfc1b6406df01ba806be41afb6e2431fb6da816e3a87db6b041a276e50eda858053e9b88bb987539043a1d4a0100e87540418bb0e85328043a1486015715276e10618c182e7d54a1f2a5a8100c8752041b6e0fec75807b3f6a281001b3206dec1b3806ca58b4721bac006db01b3106ab81b3606db81b7a06bac1aaf064dc1aed06cddaa9f6b487edb6a05ad6a5f6dac1067e43a1d0a010e87538059fd3ac18bf6b30638418f806390183812d0c8424106ab1b943a1cca01001b6606cbc1b7306b901ae57e55c1836060852067ac32a50a01374caedb6a072bb6d281da9fb4b041b2542e63ca42a06a576d2c1a96db4b043b718e0187ca95a0432a5960106095ffe5976d2c10ec65380432194e010ca65380723b65a816e35bdecfda6a04006d89abb2a76d2c10eca72805092e9c842410e8721804006bd01b3d06be9bd59b9ab524c006cb81af3069c01b2f06be01b3006cf01aad06ab818f906abc1af9063e80372d9c100db86104aacab0036191c17fc7b5d84210905bc1fe4186c6a8008753004196767807806bc65ced0ac10606875b3066dc182300ca8750418819bf56a6683ee060d818a4061c81d5cecffc18c72e1067e41a6300a9743043065067eea5fb52c17fe06c32e06506f067fc19819c1a01a41a8006c941aa3067e819fb067f3a9ff52c1662766068e81a81a2a001a6406c8c1aec06cc01aa14a50a30a434cc81a3e67c975b42b047f07f4197e00a982206a0ed0ac10e832180403a1cd010c1879060881823c97d54b050335662001afb06b801ae506bf41b29069e81a7c06b98c8c4061e19c4187c0683e26fb66187ecb6a05dccccf25f50ac133173c73e)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1070f80075b81d33075bc1d38075c01d7c073b41cef074e41cf0fdc876907f72d96410edc848041ae8843c62b041cb10709c1bb8543b62b041c73a8cb54a07d950c641dcbf65b040075941d66074bc1d67075cc1ce4073981d30072cc1c327dd841bf406fcc1884de90ed8ac10b02eaa3cb82a0501550d842c106e0e1201c01aad0720b45a30edb84804a842b61b041aa2001d6000a4304042b00210c00100a8403041f80074941d3d072e81cbc0670ba942b61b041a00261098106998b754a055e40074dc1cfc074e01d21074e41d65072d81c7a072e01d2207a16a2f293b542a04a06eeaa5f2dac112707f2bb6c2a60c201070ac1c294ed2f83dd6a50610630c600a9854041aa6541ab1300074cc1cfc074d01d60072cc5bc8a81c2c00b7532041b6f5f93362f0481c2f08542080419829419c2bc0074f45b03f0bb900085302041d3e064601a42b41940074b41cf7074bc1cae071a43aa5d60100a9754041879069f8d06aa4451183a972a041d3725c864106ee05fc1ba6061bc0074a01d29073c81d2a072a45941c7600eca8207fb59064172206ed41bb4c95d64b04036d88c10f6a3c952a049f4280b34f952b61b0660ad86c15d4985b62b041b3e001cff073901d20073a41d21074b41c7e071fc1c6207281bbc4f0a801aa8ec98769041a7806eb0b8c19c1a03c01a6572e1281a53b62b049d8a8aa0ed8ac10698c294c42010a95308043faa0e012b0537610a054dd902810719372d84241071901d32d7592c1b72d61b068f2d4a81a3cb72a04bb42d61b0486e100fec94041fc306cb54e084281069060071800073ec4a8183c98edb5a0421484201b52d61b040073a98a8ecb5a044071801b262a7001ce8073d5be04c2a3b6d681070e01c3e853b61b04a901b23001ce4072a41ce5072b81ce6073c81c63071901c2706abc1c65072bdad04841c67073a41af106ba01a6806aac19b176f47f066c8183e06bd02b429419b4064db64219041a3900b6545041c660aa00a8744041a3e00742130402a611810f0062881cab0f8542761b0402a5d581070d402a1c90153a872a041a2e27a0a82108043b294e0106bdc182644c069881a3327e0edc9580772d8864193cb82a0650ed8ac141d0ed8ac10a94308041c250ecb85806572dd281437610a06e0b586c14fb380070b4032614811337f32509d842810a54208042aa97261281076001ca9072dff6e1da41fdb6219041bf9853b62b040072943858b28f260a810bf982d61b058b3fb584241001ca1071981c6b0728c1c220be076420805ef87dc019508c1071b41bbb3b3065c819fc7f5b987529076d94c2410615ebdb654190558c7a41d484201060c92a01d504201067d1f987ed6b053e019f72002d5080134036d48c1069f419a1fed5219041a67065ff25fb56c17bb729641a042c28f25ca81001c72070dc19617b10fe98380403260c810698403fae5817b517e0ab0fec838042a721fadac1001c36071b81beb06fb772d0864100b421504036d08c10649c183c42fb65ed4b0772595241a8feb6a06a3b25a81feb410905ea8282a3fb1a81a3c652a07197ad2c1001c2506e881c6e06efc1c2b00765400518c1ba507000542110419bb00db655076d948641db54329050dd94a81066c42a1d0e01001c3806ff41b7a070881c3a071981bb706ee01b7b0688c1bb97a01aa0edb65805e8419b976f066c43b6612017a376d066d2e6108641b9853290660ed06c1c97db6b05f07081ea0c767066b5da1deddf6e6190641986b54b05df01b220edca38041d90420177ca3c862a07f6d042417e97b67ea7e2063c1f8c18fc430b95410907ed50424186c954a07727ed6c1001c2706fb01b69070d41ba606e9c19f206fc8021908c163ed90864100a8644043b6592010a8420804806da029d952010a86548054b1da6e619424176b06487abf6628106e8b65bed6c1065d3ed50ca41001bfb06f801b3d070a41b7a0679ad9508641063a80259514106ec0029d9501a7c865a05eb5d8323b6da81dc9fb6b05d85c95eccf001bf406ee41bbe070881b73 0x16a5427001e77079841e79077e0ad029952eb125327641a044075446b02948420106a0758c1827074901d233b0074ac1fe9725ca81001e73078e01e3d079d41ea1076d81df4073dc4fdfd8eb9b8c442bb72d41b04243606e6f406f6f6001e722ae075074ec1905c8c1a7001e71078e81e72079f81df12addcb753905ae83b6dca010758dcad8c6810758c1d37fed6319050b85b41abb1a200ecb740460ec7528041c41cc1d62001e2e076ac1e6a079dc1e342a60678cfb0fb50a4fbc5a83dc5ffd50c8641932b41b0549d90681076b1be99673a9d653a05ecd4c9906c106f85bca9d6d0ec16ae418d40079881e270798c1e2c079901e70077881e650778c1e2d5b927f00ba643041bb700a6436041ec1bc0210c8c1076a41dab0ed73a076b02f81d40190c8c10a40a5068fe62dd0e817e80af3f87a7725068432b61b043b6d0e017b07b23dc8019b53bc0ca980804ef4fe9ada62d8428113a1b816f1380ca952806a56d8ec10c95328046074b0d8fadfd92c10d86d89c329d4a01001e613ebc9eb75a04fa41cb9072e80078fc1d26a9ed75a05e85d4b586c198b752a040078b41df2078b81df7078ec1d7026a072cc37b07bf072a8ebc1cb1a85b62b042b0b16276b48a88f9019723e3001e2c077d41e2d078e41dac077d89a2a3250e8166aa8cb43a05ccad86c13ee0a10a01a7432d61b072d3586c1181cfc0fea828041cf3a8cb72a06a1718ac1071984c44e41cf8242a5d4a01001e22078bc8f8f8fb27d92c1064909d83b2dd601b75d63b048073cc3aa60a010739e60ad06c10fd163132752b61b043a9d4a01a8c752a041cf1c75d63b0400ec071dc1ce6478001df6076ec1df7077801df8078901d39075dc1de106b17506e06f085320804edaa16d8ec1985b63b041ce13b3072f4196d3b77a5073072898b9cc81e01ce2001df2076dc1df3076f01df4078801d72074d41d737e222f008632004ddc3dcd9818cdd41ce81a10fa074b25d6d8ec1065a8193e1a24ec3b2169071fc1c7e074b41ca62450532108041b371670ea8538041c31477fdcb769041d81fc1bbe06dd80077b01db1076d81dee075b54c9d86c1140294c88106fa5c983a041ec1b720089442a0cad86c12ca001de7077d01db12235428c84201064008743204021d0d0107280800a8323041d2b068328741a043a81cfc061974b61b04bb43a8c8201feb610904c9d84281001dbc076841dbd076981dbe077a81cff074f41da7074981d28074a4c9b590c8641f643219041a5072806cdc1ce466806b98b543a041d2037472372a073d43b69d601072a81cad363072b83aa50e01070f7abf6de81070eaa72d9281db5f64b05cdcee41cbb532b61b05ac18072ac0075dc1db3077801d31075f47bc0298c881a3b642a06d8f58ac1ed6421904192b2019283320ca9438041cfa33341b45c00db61307fb59464112a6f9a9d654a050c9842c106c99a0873208041cef7e6333323001da7075b01da8076d41cea075c87901c2d00eca860418b6201c350cb6438043b2d92010704a0070841ce00aa00fecb504cf91432761b0510a9743807fad94641072a41afd441ce7001d7f075901da0075a41da1076b41ce2074806f0633a6e9072ec1c710708dc885073a402a0c88130ba01ca5a32b61b05bb99ebf72d8641071c41c74071c80075ec1d60075f01cbe3210a1071c8290cfc0075e81d3f075ec1d64072f463200a0071c51d828c1c28341c6933c16c06c8c1b6b00ecb9407fb25da41fecb619044965cad86c1001d3a075d81d3f075dc1da3073d81d601b20084321041cbe0832108041ab5073810c9946c1dcb6519041aee071ec1cb86543219040075c0bd41d41c66078) (cond (Nat.blt j 12) 0x41ea007ca01f6c07a841f29076062bc1cb8077b48a8b072f01dbb1be07a901e6906a90187d29ddc91c6dc007cf41e7f07cf81f2707cfc1f6b07d801f2806084182206add2f86c41db3a9ed64a06a5ed92c1078c43aa5ce0122f0ea97280519ae5cc86414f31e31b11b017b141e7e0eb6548050c9442c1db6510904007d881eff074c87961fb59681079e8007bdc1e7406791f8002d94d41072b8007cc01ef507cc41efa07cf81eaf07becdb53f803b6d98100edc6404192a22b00dc623047a89e41c6e0872108042941bfa00eda82041df8a8eda7a0477ef06a912b52b93a85f92c08aea7b6d2811b7064bc8fc32a14a010a31a7a8d743a05ab43470079d05e86d85b85f4187e07b17ea8ed75a046dc1e6d4b1061dc4f03e44c83e05f8a94007ccc1ea407bc098def8284881cd81c386252f80bd0a20a3001f2407c941eee07c981ea307a94d841daa1fe076cc1db22f6076e9b204d12a9e479062bc5d87c53b449c798226207a069882bc4d8007ba01f2407bb41f2507cc41ea207a901eee360071e4213506713f068069847841a45d81b07b0998cd87b47b89ec8c01d612321f5001f2307bb01f2407cc01ea307bb46844e05880214c88112e071cdeba56d90e81077a372dd0641141dea27e0a53208045d8007b881efe07b9c1eff07cac1e7e07ba0ce81e671ab17c1330e10629c1e01a7b181c73079a818335458df941d60063f84acf102a54a1d0681b74d61b049e85cc5d01d3b4e473b001f2807b940294c901181de42274e2278172171001ee207be81f26079dc1e7907b8ccd48d9ec41db006e0747292eb0a3537641a057dc1d1d8829850b209521080428a56dcca81a5cb72a05de0007bd01ebd07bd41ef6079d0cc0021d48010cb752806a6dd4a810a9852805dcc2a484201068fa4adcc681085310804c5d90281001e2c07bac1eb407bb01ef8079ac1eb53270c1e34178434081801bf8072078c1bddec5e43a7780a7001ef707ad01e3617512f060e8007ab41e2a07ba41eb207ba81ef60799c1e6907accc951b8021cc9c143c00a9834046cc19fd3be066992bc6a01d2400b7530047993a87eda070ed2908164070328541a04c9d946811201be139076817285d01e2a226060d0182c1b4076f5eac46849cca1042811ee984b61b04007aa81ee2079864cad86c1076f47ac8d0007aa01ee0078f41e3f2fb0932108043e400c8408143317a0064215044b881263595281347f4690697f6d486411e61e8001eb907b981e3707a8c2a610601075d002108441075aa10ed8ac1226175234227001df6079f81eb6078cc1e3512a00ed655041d944201427651a07fb544241076badcb546c17771bf01aec5aaa1f596c1077d00077b81e7607ab81eba078b41e772e97650759372d9064106ee5af18e09f960664c2a4c82011c3981df093b752a0586b66ea1b9001ea8079b41dea07aa41e7207aa81eb60789c1e29079ccb9403aa600106606de8795d82d0f58ac100d642004681ad81bb80688d6949e3fb50424100db413065cad06c1a72b41b0590749cdc0b379072fc6886ddc101d3006ebc90779dda01bfe72f0c3aa0c6011a9077b09b91884981d7707f1c02bc1a5062984b5c001de0079a01eac079a4aec182157a1a412c5e8cad06c10778c3b28ca016a9cad653a05dc58064d80076f01e64079f01ea8077ec1e6506ea0ed41ae9543d62b041d68121076fc3b25ca01 0x419a106690eb87201aba3e0075e01f2507ce89d65421904a24c2c007fe41fbe07fe81ffb07de01ffc38325d52012c32a5d201b97421904197c065fcea60f258a81c96ed5b041ab33b9075c41efe07ccc1df2b9542190727b596810ca9548060f254a81ba9521904007cc01fef07fc01ffc07fc41fb957c0b43b30c9743804ed0007fb41fee07dac1fef3ae32f5a7077a819fa061a019fbba9721904dfa0f25ca81001ff707da01fb4b9432190499ee60c864122d27622e0720ca7438054ba74219055f42a4707bbc2c8192f065806c87ec7ac7c42848f4007f901fa907f941fae07f981ff207c9c1f6507ebd0841e6a7ccc01d250b95898ceb08843b5d0e0106e22107cc41ea0078c4a20f1a627222a06c9c707cb41f2f4469c0372dcc167706f0b10c226e074f0ab81b01d60001fe207fbd5f0192b07bf41eb307ad88b01eb7001fe007e941fe107ea81fe207fb81f2307d87f6d9464107ba42b15e8192900b7543041efa07ac08ac1e6207accaa978c196107ad08b01ee5263062ec1eb6001fbd07e881fa707efc1f3e2e35631fd2636b92e623d079b15fc7f898899c9bc9941d66076b8007ef01fbd07fa81f3b07e9c8881f2907c90187707c981eb32e5ea9fd6b041b2940cd01daf07be0007ee81f7f07eec1fe807ce81efd07e9419aa00b7657055c41ee30c7fc1f2607c841f2307ac0b887e48fc1b27239fdb7419055ac007ee01fe507e883b5906010ed643804019505c11fb0c22ba53a2bd07aac1b22001fb407df41fb507cd01efd07bfc5dc1c0187b001fb207f801f3132b00fdb75055a01eeefd74219041df2078801efc001faf07dd01fb007de41fb107ef41f2e07cbc1ef207cc0197f3ec1e1308f43cc7ac3d01b2f067b4ad54d5498bb01dbf6ab27c07a981efd00ca87106a1f25ac1078f0ad95bc1afb32606032507babf59086411bf83b620a04223222d566073cd8d01dee078c06fc1d7c23d074d0007ea81f6ffdc620907fb18864123a00ec965041d30075e0007e981f6b07e9c1f7007ea01fb407c941ee907c9c1f7107ca0f8d8ad906812ef2ff073fc8849c41d233c6dc1cc842012320e81e00e906c90b841e330649c1936078843b2a120167f066c01ae9ba8421905ae8021509810ec96480419e62b6dc96219041d20ea58a81268dca9659041a3c362073eaa72d968107b8e0ea54a81b95431907725486410ec954804007ddc1eb907e941f621f61bd22633f1b40e87438046d07d81e250ca84380418b4077c81abb3eb7ae530781887b81ebb07a80180184007dd01f3907cf81f7607adc1ef51aa06dd46969d6d8ec108af4bb41ced078888fc1cf1077c07cc1ab9062c8fa4007dc81f7307cf01f7407e801ef307cf4d078845a41a743e8087dc9f87a85f85fc6801e3c3f7001f7107cd81f3b07dcc1f7f07bc01eb407bc81f3c3ae136742b61b045a5d52d86c11351675352003f6d94100fdb4507f58c8641fd4321904272416a175171078e4a84580007dac1e60078d05a94a4cfc21504201001f6907da81f7607dace942078f4e078f81e32064886cc9f85bc5b803a416623c16d06ad49f41e3513c001f6607cac1f3007dd01ea907cc4e8c18e9063e01de34e8077a85cc4ec7985945c89f018a516c1be3bcfdb6109041aab001f6507cb81f7207b8c1f2fdb742190418ed4fadb43219046077a0500b97530458f2fb5928113898cb43a0418e2076f01cbd076d41aa5061f8ed4007cf81f23)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x10798c1fbd5600ec9828041c29070a0af87b8fbd0809d0b84ae0b831d750ec1061c5a07eb8187a5f50028b70a1f028b80a28428b907fe828384f4068e98e01a6907cd18e41f2d07cec183d06ff40214c9813ec25898606590b894a89d0eacad54b01c24271dc97419041cb022b00b6413041933729fb2da81fecb419041f324c026e06fbf594c8641064bc1f3263fb9754190418e8105e0ca000a2b91cd0cc01d948015392ac0795215b7467064ec18e6236061cc19f306d90c990e8c9504281064ac04e8065fca4310028aa0a1bc1fec0a1d028ac0a2e01fed0a0ac287507fc01fb5d54321906d50c8641076d81dff078881f37374560078981f250a0b56bc1bee5ad074063848c725b552c1170972b51b041bbc2fffecb51906a5b2d6c116f729651a045bc00a28828670a1b028a40a2c0282107f9428230a1b4282442407f841dff467427065a50a4b077f01f3136e064854f41f22078801a2507bfd6a41be806e43c061a01b39739641a050b8186922a97cb43a05c841ce5fd431090400a18c282207a882838141ebe2291818fd00287d0a188287e0a19c287f0a2ac1ffe2ad1c2df6d8c8641ba83219041e325ff07f901bf52267771f1063e81881df507ca81e6c43c07ffc1be1b987419042875327410a041bbe17c06edc2867077d81bef3fe327541a0400a1dc283c0a1e028610a1e41ff607988287a07fe12d0aa43d06ecacc6f01bb506fdced01fe568f84fc41dc1df107c981901df5067e81e7d06ed81ef942d0606c184196b3fd481efd07bfc1efe071a4032a598120507598fe0a07ed53077cc03fb210100fea84041b6006f88953d2b23aa5a81001fb407fc41ff2077ba5ad95281db54219050d000a1bc28340a1c028710a1c81de6a96b54b0419f44fe00286d0a0c8286e0a1bc1e380a1c01d3d3ef07eb01dea06ce432594e01536535ba9654906997b52c14fa87ea96a043f21ce0106edb23fa9a810028660a0ac1fa80a1d01e3106f832bf6e68141d843fa1ce010e87548053ec1de0076e909c1b2f428db54209060e994a81076f41d31074903a194e01e8fca6a0400a0f828230a0fc28280a180286c07efd790d91788d9c1bb873a62007bb55e41cad2f02e60779c1e2f00283d0a088283e0a09c283f0a1ac1fbe47aba8754904321d4e014f40679033b5fdb6419041d7b5e036042d12f5be42f06ed06e5cd81ee807ba50b15d4fa0bb159000a0e41ffe0a0e828230a0ec1fb80a0f01fba181e3f5bf06de0e8d93ef00db421041db207b9ffb508641076d4207af539c1ebf4c1ebe3ea070a418c00a0d8286406ec01cf473207acc2e41b7c0b887ec96a0400a0d5db01f2b33d06e8800a0cc1ff80a0d0286107ec81dfe07ff91c18841a2f12407498dc418ec33007ed8fd06b8cb81d740748c1bb112f3784a30fa8728041cff07fb01eb83791bd060c09905d89b8ec800a0c41ff607fec28330a0fc1fb007ec41f7407ec81ffc07ecc1a2146e072ad68c1da752500db76104412107ed0fe001d0c8412ae431760b041bae2602bc17226a36b00282d07fc8282e0a0bc283b07eb01f700a0c01ff846a00ed765041a41ba600ca982041ab65af0ca9848057a832a592010ca8748041f753f4b9843290579802a5d841ba96219041f73069ac3aa10a01063fc02150d810a3065843e0ce5b2b15a9983b52b04df0036d894107aa4036d484107a9ceac1ea523f590ca411557b849607bd60e5d4a811cec54eee9d48641360c8ea75a041a2a001ffb07f801ffc07ff41f7a07ff81877156d86 0x10a5841cf0ca9db6b0772bee6c13ef0eca748047d81a7d0728c6bc7d5b5ad62b87c964a041b6407ba5692e590ca4183c652a053c45563101974079803a194a011ba3f71a810ac078e00065c958c72000a5b029310a2b828eb0a3b01f3753c073d43a190e014f2e8fdb6a06e5950641fdb5419041ee4ca9db5b045d61ea5528100292a0a5cc28e50a4c0f905fc1988b8bc07c019c8b03b03b41c7d073b81a200029640a4a428a60a5c828e30a3901f2f0a4bd6841a3f073914073881ebb1e1223582f45f6e90c864117d06406dd028a9071f8292a5828fc078ce9fb6d681624615d01cec625699241cbc0610738c1bb6073b81cef1b27b6d281078a83b25960100ec964047143a994a012c1ee0078a01e23078a400a49c296b0a2f4cd21f250e81073dc28a80a3fc297107af82a194a0107ad83073e01ced601cef073b800a4e8287c0a4ec29680a2e81fe06206bf0e53ae5ea5f9b96521906e54c86415f80c865280432994a0106fa15841ce365ca43a041bbc0ec65280588000a4cc28f80a4d029610a2c828b307bf828fe5705615beb986539056fd2072cae61cc241072bc6b802d0c8c11effb43219045a100ed94380429d90e010c764380428e500dc947041c745b353d5eedc43219043a9cc201081bb437d5b906e857a429275ba5b25bb5bc0029280a3b429290a4d81ef3072887073b01ceb077d81eaa073f81d2307a8e9f210e81073881c754f7c8edb4a041deffdb3219041cbe0ec8658041ce2c86db3b0400a3b018b8068ec1aa55f00028e60a4bc28a10a3b18956f06071ec43a013bb64321904cd8aac6ac3a0c82015ad0a60a706bf81ca80028fe0a3a14eccc0eb0988ce898ee9d4ca4143a073cc187a07eb01c6806a800539064b019781e552b32e0028fb0a38028fc0a3f429290a1e8283e0a3f828e6538077b90e419b4db643290401d9080147a070b802190801076430804187307b0a184e946d81c7506d8c7b01e8286507d942863500372a48107df03b1ad81a34071981850b1007db01f7e07df41f7b10cb15a8c8819720c9752806ea5d0641065c4abc1f75065cc1f000a0d429210a2f81a6e07dd4a065cad93546c100431010418b910283707ff01a41aaa5f552c10a20648018ec1b93691bb1bc261739651a043f000a3bc28f00a3c51c020a0b435fe367063f86dc00a2c81e6a0718d1c91d000a0ac197aba754190418000a3a828eb0a3b028ed4bd275065d0d8c1f6957a0659c32a5ca01268476267ba96409041ec9941dc1cba07e062dc1f41976073ec00a2b028290a3d428b2070a82b97ed2e89c8a88a812f0329cca012b30a0b29ced06c12a3632062b41e6263506dec18ac0028e40a2a428260a2b828f20a09c28af521070f8943e0abfdb4209045dd7dd2d85e49f12e028292626300ed9728041e3f264065c14d8a807b02069941a7407d981b3c2e13f827d0028e10a29828ab0a38c28240a1881f70061d97f0336907d981d30a8c972a0418772bc0028bf0a29028e00a2a428224fc268181e3d0cfd49e8af8b98187807ed4b8c1fb798c752a0470028be3be2b207e9d58800a2f028a10a29828be0a0ec1fff0a0f53e534828462b407dad1c90988c819a323e065a94c09e87982061d41c2a2bb07ea89dc1b363f20028bc0a3a4283a0a298283d4f807ec41fa526b070ac1c2a1f03f12762e23265f806498187d7400a2e8287f0a2ec28e80a0e41ffd0a294283c4f7) (cond (Nat.blt j 16) 0x41f81c31153d800aabc2aa90a4a41cae070a0032a1401002aad0a7fc2a6a0e20a89c1901ea8432961b041c7e002a7e0a9fc2aab0a7f42aa00e00a8960ca586c10098323041dc182ea4c86410a48a172a4e810708000a9e02a3d0a9e42a7a0aa9829f70a7e029bb0a9edad42ec2a20078e52a8bd54992d0ef428390a1f81d3706980eb41cf15b65b720015084c15fd5ad0a1f018bb0075424040215090107707289fe82a7d06eb41af10600a1fc194296f23b0875308041b14e4842810aa9dd85ca92a0400a9c42a360a9c82a3b0a9cc2a7f0a7c029f10a9d029f20b40a7e41ff8078c81ffa06a2c036e54c10b10737f50720a1d41b49dfd95086410afdb9f65b042a7607bf828f6ba8761907b67d96c10a3cd6bea2dd52810c875480425fd449ed5c09e559c1c66002a690a9a82a6b0a9dc2a6c06fc81bf106fd81c65db7521904193626b069e1fd800a99c2a2c0a9a02a690a9d429e60a79c29aa0a9a82a326a40aa0a7bc1e27078a01e81cec067d81ec1f002548441543962b0429ac07e381de00a3fc29200a1982a6d07bd6e950864106eb8b8c287c071c40329d401072a41c7100c875604cdc5201beb681c3ea3b752a054f81c73567073a42cbfb658641061a4fa8d975a0400a8f82a230a9b029be0a68428429e60a39bfb29da41068fbf6e5864106edc29ee2000a8ec2a200a8942a3d0a9a429bb0a5f829bc07e0a78c1fe2077f01fe40a3897b8032a0c81560537070d81b780a2fc1bb52710a1936e5c86410a7ac00a8e029fd0a8e42a220a8e8297b0a8ec1b700a9853536ea4864106acc032a5d01753961b060f2a4a8173ca92a05d4a586c10a69c032e9d810a4ac7dc3b71ce010875208040150800100c87630455e013f59082410a2a019ef75cb64a041b29001b2706dec1b2806ca400a8a42a370a6a01bb206ec51f01b7a0029ed0a8a42a2a0a8d829a70a8ac1ac29b0068cc287d875b64b05ed4193d0a8bc1a37fdba969076ea5864158015085415ab739541a0431d5060183a542a04019040c1a95b64b04a95b936e5486410a7074b840a50a8d3b3eea28107fdaea7f5ac11800a7f029fd0a5ec29fec7eb95a046631fb596810feba8807f5948641eb9fd6b0400a7d829f70a88c29740a7e180a5f5f95446807fb818b2078ac32e94a01feda969055cb1fb69681a52d61b0400a7c429f20a7f8296f0a7cc29bb0a5ca152586c13c02ea54c106fdc32e552010a6b8032a5501543961b041cfb0c87308041bf40c854380432950e01739610a041bf7dba541906d53586c1c8eba5a06ea7b5ac1562ed65219041df807eec00a78829e30a7bc29600a79040a5a76e54ca41db9541905d901fe4069c879800a6f829a30a48029bf0a6a029e00a7b0293d0a4f8292107ea429e10a4fc29a9064d57ec02ea6001dcb9869041efb073bee61d8a41074dc1cef0a2f3ee61da4100b98730402e61d410762108041ef2074bc3b6e4a010a1dc1d2f0a1e01ef35f80a1a41b7cb986219041d300a1bd7e028705f91a51a353d00ed986043b618a010b9073ed5f59a41cfd66a07cb55f81d20073a81f311ad0a166c074a54d94e41c05c1adc03a1cc810e87318059b01bb306d43f2f53ed2f66a34ee064b828ff63a0a1803b6a0e0106ccc1cfb6c2836067806e99b86ed9a01f272d6808069f46a2e99086415abda9fb6b061f299281581cbd660518d4031d95010c765480431d50a015b10029a90a6a829ab0a6dc29280a4a429ac5bbba964190432190a016375b2072dc00a69828e80a6d15e439d906010c76418044918b05066a002595101066a15e55eaa5b6d6c11b2632da9fb5b04a072c58d080029a00a59428ff07dac1e700096541049fdb4219055e7fdb6a04282513e65fe73a0403fb21810fec7380721fd96c100c87320400a69428f763963a63c06a841ca77d68818400a5d8293b0a2e029600a69028f50a3d81f61 (cond (Nat.blt j 17) 0x15be074d93a42972cb7f54b044142ae10a6c4296e5a562a46d5be0cb732806df590e81002b3a0aab02af716f0aad01eed2f336e0a9d16ec00acac2af00abd42b2d0ace42aaa0aaac2aac0abd85b82ab30a2c81eec0a2d029b30a6c8266906f901baa23a23306c9d8988ed30a6841af30670aaf029365a43f63f747c23d338002b2a0abbc2b380aaa82a6d0abd45b42ab207bac2a725b9db9651904fd55fcfd029ae5a233c071bc1b39002b280abb42af20aca82b360aaa02aa916b0aac028af0a2c41de7fdb96590429af0a6b9ae83b8ccea0ed4ac13336b0fed52090400ac902ae90ac942b260acc82aa30aa902a670ac9c2aef0aa981a7b761070f36ea596410ffdba9519041bb532c23a0aaca10a586c1742951b05d0e546c1075941f021d082013f30097213049ec39f6e9946410ca654804507fdd0a544281087410805ed8025d04c12400abdc2af80abe42b250a9dc2afa0ab89cd04e82a7f07ae0f8fb5944241fd6510906a6d95281071f7b2bf5ac15676a60760e05a1002af20aadc2af30abd02b200a8d42af50aaf5cbdbe81ed68c1a8a070a82afb0ee07106c881b6e2fc22a075077538732961b042ae3565074f41b7b56adba941904f9430a8dc1b7e074bd4ca582c10c1874002aef0aae02af00abf02a6e0abc42a6f1310a9d81eaf7b3dba9549041ba0729541a059c75950424107ca0ca50428146006df81823002ae90aab82ab30abac2af70a9a02a690a8b02a6a0aad04b02a710a1c01eaa0a1c81e640a68c28ea0abc41f7907d3685683c800b9640058981ba11ef06d9cabd41f066a5e31f20739c7e0297007098293e06ac0296f0a5b43082a2766f0a4f59b402ac1400ab982aab0aac02ae80abd02a671290a9b8286d0a1bc2a780a5a36e5d0641db97319041db50a5953c09b000ab902ae50ab99fcc19f80aad41af34b00a3b87e14f000ab882aa70ab8c2aac0ab902af00a9882ae50a98c2aad6ff1250a9a8286907a8c286b6210a3e82937074a02a293b7070b14ac7073a029240a8a92954a14a499c186d06ea81913e0296a0a5a41c69071993bd3b94eaea584241064073841bf4070d81c380818ba0a9cc2b02c12b800ab802aa50ab842aaa0ab882aee0a8fc2ae30a98448c2a680a19c28690a3fc1eb5070c4df829360cb751804fbd8f92c4f941c370075411054a5d0681070c52982fc00aba82a3c0ff0a990184180284ef029640a2002abb0aaf02aa50aaf42ae90a8e82a3b0aaf83f82a63079ec1e7c062ac03b7208121f0a88c28e0075e49801be107b5f867f068a432a0c2014fd0a3c4292e0ca32080550a7fc1c610b0071957ed6cc1cb40785b65cc86410a2f02a69009743004183d07aac1cb6060ec29e40a6eb6e50864162a5a8539420a0400ab842a330f60a8ec1e74072e428f511006cf41ab30a3aeea1d06410c83208041b30239002ab00a9e82ab20aaf82a300a8c42a7b0f30a8e01e71070e41c38c8eda7a041abc5aa060e721f596c106d9c1b760a7d429f606ffc18394f53be4e40709440a9801ea30a6c83214ca014b9c8ed75a054911f98ac00aae42a2b0ee0a8cc1e6bd975219041e41c3706b002aa90aaa82aab0aadc2a280a8a42aac0a9d1b983b02a31079a41e6a4d8bd6fced10d4014c84c10095424053859642a04eb80214c9015e30729029d3ad3b02e871029600aab41f351590a2f5490321d0e010a6a01862070b41c2c079e41ca0070b82a36975d62b041c30064072d86072e01ca3002aa30aa902ab00aa942a6d 0x44e41df40799594b506c11bfae592410a08c3fae9e01ed43219041e72ba7d43b041e750a1c0853d002bed0aea88882b6707fdb23ae5681078f41e78474002beb0acf48802b652ed141d8c4201079c0f002ba00afa42b3b1fe0ad8c1954a18c68106cf4d326410a041e6e002b7d0af982b370ace02ba37f51fb0ad81b07c07e182a33071cd99d7f82c0d073919a429b60779c7c216a592810618430ea8748041e2e0aeec7067e9cf000aed42be30ae805a6a1f592c1633131002b787f050eac1cae11ce44ac19f7078ac00addc2be00acc42b320adf42b341f50ace81f730950adac65f90a7a84d01e270a8e81e39002b760aefc2b300acc42b7c0accc7d02b3907dc81b0ff02b6a06cc01fbd4700a8e41b7e078e01e26002b750aef82b2f0acc02b7b0acc87cc2b3807dc530064311042b68db96319076d90c64163c5f30a794296a3b59281078902b3c075c029aa63d076ec7901db95bf4a59853219048101cb2623002b6f0aee02b2a0add47b42b3207da81db01988a1e5842810753208043e05a42969d9532190403214d01078b800ae982ba70aecc2b250aea02b701e80acb41f660e5724852961b0449d4ca586c15f8952d61b051eea3650e8156606c9c1db40f5078a400ae802b650ae842b6a0ae882bae0abfc2b200ab8c2ba30ac842b6b7bd1e30aca0292707d801f61065c029290a6b02ba506bf5a077bc1ffb7b207eb42b2b07eb2e5b592c1db96419043a81df01e80640ca9628042828eda964904cbc2a360a5f42ba40a0b02a2432b06fd01fb60a88ccc9dbc1aff15c89ac819e00d49cb43b0709a165cca812e606fe01b2106fdc1cff074881d24074a01d770f9002b7a0aea02afa7b71bd0ac881f3b5ac6280a4ec1e6b077ccd815bd9ded8b506c1075d53d81d2207dadcb0e9400ade42b7a0ae982af80adeded46ec2b2007ce41968533852941b0453f46255b3078d8de84ddcf029ec06494021d49810c8752804ab51a84b41e5ca0588e86a4b506c107d993c400adcc2b380add02b3d0add42ba10abcc2b760abd02b3e7b01b60abec28fa07cd028fc4fe832941b050c4021cc9015ea075dd1988141caf0a7c14f81bee52f2a92ef11cdad97506c10c96528053b01f610029e3075d41bfc07e8400adb82b6f0adec2aed0adc02b381b00abd41f2e064f41d6906df81b7a66a0a0813a81cbb06de53ad3bc29e21384ed06fed4e83b69ca01a75d43b0400ada82b2f0adac2b6c0ade02aea0aab42b6d0acd5e9c6b42af207cac18f20abf09d8025d48810a6a029ee06d894c81d6506dd81ffc06bb99981cb74eb06fdd1cc1bb4829531a0496af002b670acb02aa90ada02b310ada42b750ab982ae70aaa82b6a0aba02b320aba5e906a82aef0a3b81f280a3c01d2433f292b40190c54106f9a0e590681009641204296a009642404286d0be6aa06cec32e506015f00962108050d99dc1c744ec06f89bb93f10802abc078f89e42ab20a6801b62071e41bbe0ada41ff10a782a2dd4a81074f0287306dc58f53e41ff30aa981bab06db41cae06dd538825d4ca01002b3e0ac8c2aa00acfc2b600adb02abd0aaf82b610aca46842ae607bf81eff00642110661d88641db962190610e58ac13e6069075f41b3e0a2d82aa0009654005bf00150c84116c36806ce8ba550ad801fe8a87b54b042a6207295bf01d9482016fd537652a0421d0c2010b1142a7d077ccdfed965906ea594641072ec1cbf4a262d074b82a6000d65470419ff06d902ae2002b300abd42a720abe82b320acf82ab10abeddb45cc2ab80a2dc28b9))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x419169876419043944981e201280ca8648042c674c7d41da60abcdb8018a42ff481f710abd42afe4ed4e0382ae70aaf81df306cf42ae53e70aa8db84a6a736b0798002590c81073ec2ba83ab0add772a586414e377d072f96d4eb1099dd46acdbc2a220709c28213ae1c60aafcdc7725cc641205e5bbc2c300df94ece1d72d2c1073ac00b1a82bbc27f0af901ffd754961b05f802ba20aac000b1a09f42be216a3e20afac5d800aff82c670aee49f02be107fe9ac99945a59bc2bea0add45d41c6d071b8585f80ea82be907981ef800b0882c3a0b1982bb80aee42c23061d49ec2be007fe41cf14a407480282d0a9c01e656e767f06e982baf4e34364b813076e0949431fd0a1846ec2b6d002b790b1942bb70b0889e82bbf07fe02b7d0ad89ff148c1d7d5226b0002c640aed82c212790aef81da067f063074cc266c6626ae074f48955997b41da7074d400acbc8b000b0d02bf90b0d82c620aecc2bb40addc2bff0aed818712770aef01ff5701d720a8b01bad0ad801bae0b50aae02aaf6b4073be1ea592810a76e267967a4be12bcaed64a0428271b4074f82be40aae93fc1db9075f01db685ca43a057f81daa558f5d9daa48801d38002bf50b0f82baf0aec02bfb0aec89cc2bb807fc42be966e0a40a9a000afd02c310b0f42baf0afe81e81ea30b0d018765c2be80630a89d9d52ec1f81e3b002c2e0afcc2b700b0bc2c300b0f02bad0aeb82b710a7e42c310afe42bb00a7e8186b2710aed81fee07fbc1a2100d9861043a11e0035d91c1064881baa06eaf5d0c8641d84321905f4e90ab9c28a8241ea2079f82c2f07a841e7f0a2a41942be307a07ac401d4c98100763260429330a2cc036ea1417ad27137fdb86219043b02b6c742a828fbdba8649041ea60a2b54a19068100fd965053f08b42a23002c220b08c2c300ae88183f2650aea81b7f0aab6ea1d8a41071e41d660aacc1bee26b27e5ac0b10ada99e839d3d82b6b0789c3002ba02630aebc2b730a7e1dbc00ad842c200afa42c210b0b42b7f0ae802bea060f09882ba710287b0aea8282b0a4a81b7807f841b793770ad9428f4082aa5076c41eb606e9437355ba2c0060ec1fc2aa607ad41da50768a16a58a817335b83400aff42bfe0adf08fc325906017a80a9641804300ecba4042a740a7c4197c06dcc2cc00afe02bbd0afe42be20afe82c260acec2b790af8c8ec2ba00a9f82a7506bcc2a7ca8b972a059dc2a77dcb97490428ab07ee12b01bb80a0ec29e637757f002bf50aee82b370afd82bbf0afdc2c230add02b750ace02b760af802b77077948e02b7d0a1c42ba00a084292006db81fb706dbcdb41c610aced49428ea142a7b0a9c81eac07b881cff5b20728d3fd6cd4a98f803729dc1096ac1cf306edc1c3f06ed8dd800b0842b720aef82b7533c75cb43a04dd02837002bff0adc48d02b7907ec81d2f0725be0a9b16bc1bb70a47b6002bf00aed42bfe0adbc2b700a6ec2bbb0adc8182d2330ade01fb007ec403b2e101072ec1d780a79c032a1d8106d982b7d06d9c2afa06da2610c8641479582a10e01b6b06db3650c86414ab077b04e01e3e2360b200986230432a18a01ba8ed6b06a1ad0ec1081c6006ed55cc1c72002bac0aca42bf50ad9c2bb2060908a82b6f07ea01e3f0afb01e3e068ac28669873219042b7f76c3210a18028f133e0acb028bb0a1bc286e5a37ab879532a05e2d2f81b6b 0x10b2a49e56e02ce60ac9828f00a3c828f30a5ec029d09010abc4b76e077f49e61ce586c12e42cfa029cc42016a000db947076d0c42415fa87cb43a06972d0e810778c2ceb0b49800b2d02cb90b3c42cfd0b1bc2c700b2e8192c0a60ab9c2ae42720aaf81b6687b943a042c220abb428f65f600a7324041aee6790a72108041ee42bb872961b041dbe06c84287e06c8000b3a82caf0b0b02cb40b3b02cf80b1a82c2d0b1ac2cb532d0b1c8021d8d4107a0b1b02a6d0b28c2af60a6d82aed007632204c9d8c681007321305890296b0063213046f46acf0aa9c2aa807c0a5842c390aaf41d47d41ea200b9732042ab306cedd8c3b65ce0166e06bcc1c38062add8d8e42c733ddd0646b1120a3841ef00b2c5be41ee485b973a042c3406b8c272872907fec1eba06bdc287507fc8052d2000b2a82ce20b1842dd50e01468074807d400b2f82ca30b2a02ce00b3b02c3f3210b1982a650a99c2afe5e1263532741b041ff40aab82cab0aab428bb987d65b07f5950641464002cba0b1fc2ca40b2f02ce80b0ecbf42c620a9842a63fd64109042aa9064fc1cf207ae022028b707b982ca707ae9bbc00b2882cba0b3982c392fb0b1802a3f151841a671ee002cb70b1f02ce50b0d82c370afe82ca22fa0b0fc28780b1982be30a1e42c650ab8c180187f7370b19dda1b6fd0096430041eb6222181988ec79a1d2586c10abd42c6643d07ebd9804e01d3407ad030975438050f41ce91ea002ce12f60b0ec021d5041073981ebf0afb81eb36e8002cb10b1d82cbf0b0c42bf42f40b0e41b49d81db800631030501c4cd8ef661d924107ea4292107eb02c600b2a81e7a441df5541c320b2a1499042810f67b5739520a056c0014c84412af66907cc402594c01002c6f0b2e0bb42c3207aa41d65009641607b2a58641070ac2ab80c2c3a0b0e42c7a739420a042c751428a50b1b4182e07f88ba42c67002ca60b1ac2cb40afa4ba42c2e449b82c336ea0a972080401d080010ab91ac1509842c10aaa1ae42bbf072dc02e5d541060a4b9000b2842c660b2bc2c200b0842be42e40b0a4286272b6fd7bf082c32301f7b6e562c0ab844902aa7002ca00b2b82c202e30b0a02aab732941b0448802e504c16293ed07dd81f3f0b2d01fae002c620b19c2cab0aff42c682e00b094283d074d13a13a4c07ed82aac0a1c82a7b2620769028ef0a1d82c2f07de89f9bd41fe9079a02879a7ed65a076e4c86410a74108041fb50a1e02c68975321905a955f02c730b1c82c750b1d05002c780b0f42ca60aeec2c632bb0b081d0e58ac16f60a8976e5d8641036e1d0641dc87419042ca907e8c00b1c82c370b2802bb50b0f4ad42bfa009761304685bc02c226f10a19800b1c02c350b0e82c720b1f82bef0afc02bb30afc42c3b0afc81e60062b4acc2bf80a0c42afb0abfc8901c02bbe074d42b236ef2ba0710ac91ee82abe0aa9959460e46ff6b60aaa1c813ec2b7b53d0828320afa81cbc0aabc2865077842b740aacda8c00b0e42c710b1f42bef0afc02c3a182a640a99c7c82ba400b94320402e50d810a9902bb900b9830047c400b1ac2c300b0d42c6d0afac2bae0afb018a82ae1772e586410a3982bbe0a9882a610ecb828041ae600b9822047b42bb40aec16f9fd41ce80727af002c670b0b02c310b1a42c750aea82be82aa0afbc29ee0a7c02b730a0a42be122f082aee068a42aec6633a8002be60a2d5bc02bae00b9613042bb11ea002c640b0a42c650b0b82c660b1c82be30af902ba70a8bc2be50b0bc18a12a70afb029eb0a0941af40779c1d403b2a001) (cond (Nat.blt j 21) 0x10cb532805cded7650e8152b831a043b6d4a01002d6c0b5c42da90b6d42d2806790192d7a60a3902b670a6948903a428e2077a09e8ecb8d64b042b730b8543804edc192c841960b04507edc6bad943a05cd82ba472b841a069ee10a810b6002da20b6b819bd06ee82a30b7d943a041ee2ed94109041fb906f95caa5068106fbc2dc8420106f9adf614a81002d640b3941ca4b8d943a04297f07eb02da90b0c02b62002d3d0b6982d63066d4eec2d200b49c2d260b4a82beb0b6a0408bec1f7807ab01fab0a6b8297e0c1ca20b59c7d41bbc063f800b4f02da50b3dc2d623ba0b3fc2937079f8ce1fbc29ad0a5f6e1f58ec10b4d02d650acdc1f3a1ef002d3a0b68c2cf50b58019b23b80b3f41bb00a79c2d700b6a82d350a2c029730a2c82b34402079f1fb41a02b700fb0a7a400b68819b13b70b3f0d8dd65842816ff063c90b92d61b0400b4d82d720b5cc2d7f0b3c42d740b4f0ed02cf90a4c41b6106d8c03b6594100eda65044b01ffa0a60a7c06a958401d0c8c1879743a05eac309ff93942cfd0a9e09942d267fc002d310b2b82d7a0b3b0ebc2cf40b2c82d330a98429f50c00b5e42ceb0b4d8eb82cf313c0748429f1462002d6a0b4bc2d340b5b02d780b3a42cea0b2b42ceb0b4d419a73ad0b3c82af10abcc1b429e40a79429e60a5dc29761ed0a5e0ad82cf90a4b02cf86297270a7a01fbc3b42300620afc403b2a44130025905c1086a029a80a4e9f0a69c28230b58c29e75428a56f43377230b3e82862002d2c0b5d419a43aa0b3bc29fc0a6dc2cf90a1901ba20a6e42d621828220a79828a40ac98cd9d6484281759410a05bc6972e4a8146e4b506c10a4d5b8000b49c197f658077bc5faa7b59681636241ffa729410a0594f506c16bc002d230b4fc2d280b5802d6c0b2f82d610b2fc2d293a10b3981e65b96d41b0402594581213485f01de91780a7c6a572d2c1a95b41b042a1c82010a0db72d04241729530a054d904281002cfa0b58c2cb50b48019723780b2f41ff00a6d028f90a1c82af40b49041750a8b429750a49c29740b4c02d6aa5c962a05b8149d8c6811a60a407f9c29241c00b3dc2d600b2c8dd42cba07f8c29e70a68900096314042ce306db029a30a4a82881fe9759420a042d650a4ac40a4829fb50e81759320a05aac5d800b3c82d3b3700b2d42b28685d61ce506c1072bc00b3c02d390b3d8db82cb3085ac297b07f94297d0b3ac2d60002caa36d0a5a828fc0a5a428e00b4fc00b3b82cf30b4dc2cf406598db02cb10a5e0606db429a8062bc6881fe400432050440a5d429660a5941f290b3a82ceb07efc5b01cab1b2070c8842172d0e81c85d43b04296b5bc002d330b2942cf03680b2b428e6063a81d7b073ad6ec29e30a5a800b4c82ca40b3bcd9c28610b3cc30b4882d3a0a5aae1f50ec10a59d6e400b4c02ca20b3b4d942caa0a38d20a3b829674a75b807ecc29b707ee82cb4002d210b3982ceb0b48c2d2f0b2842ca20b3b0d902ca90aaa02aaa0a3b02d370a59ffb2592410a5902aa35b607c86e1750ec1002ce30b3a02d200b4b02c7e0b1fc2ce9064ecd842ca60b2ddb850c9886c17637640a68878c28360a3c82afb0a488286a0a5bc607b8428fb06d8428380628c2883a9cca01082cc2af40abc49fc1b300abec00b3942d290b1ec2ce633e0b28c2ca927d0adb82cbb0b2f02d2b0b4c02cbe0a488217807889dcc5d05c42cb90b4bc29210b4c40070903b214a010a3fc2d2f002cbd0b3e82d260b1dc2c780b38c2c7a064d4cec2ca00a2f028350a2ec01d4c84106da090a2e42ca5 0x10b8d020a9802dfb0a5d82a390b8a42c650b8b5cf818b3002e680b6e51f42de20b88002550c811b70a0e46cce9400b8e02e660b6dc2e2347b0b780fb02db20b2b4187c0b1dcdd42a2d079b4e8c2d3c0a0e0186407de8186e063a4025d4c810b5f828bc065e81fa80a8f01faa0b0f02c77002e360b8802e640b8858a02df0062bc2ce4062b82ced1a13800b8d42dfa0b8d82dff0b8dc2e630b6d02d780b0802e380b6d82e20069c87941f3e3b8062d10ca186c15270b3c4cd01ff30862108041882cbe0b3882ce1077a02e3a0b3942ce6065f42cea077a82cee0b1a5ca146250b5f018ac2c2da7070b02e5cca017860b09c2d670b598193b062d41ce000a5326065f590e817bc062fcb062a018a60b29019af765cf586c1063814a1cc6810b5d41d3807ea01cb8073b82da506190282f002d6f0b8ec2df8069a81873064a02b60066e9f995b08de96e5ca810b5c83b6a0a017b7078e1dfdf9a5f594e81060a5f9c2dfc07ae000b7cc2e2b0b8dc2daa0b7d01a6646c0b6c42bb00b6e01da20a0a42da30b4ac2c683f10b4b02da60b6913081924078e819fc07aa49a5e9819707b8060981eab07ab400b7c82e2a0b8d82da90b7cc1a6546b0b6c029fd0b5e4025d0d010b4ac18b6061b90c9942c1061f8187c07df42c7a066941f68062dc2d6d07c8c1f771028270b1e42c690a8ac1eee0a9543806a2dd0a817f5065ac91c00b8c41a604660b6ac4b54e5cca810ed75280418290a2986065a02a261000b5882dea0b8882e2e0b6842deb068f518c2da80ae9dcf8cc1eac18b0061d84f9dd818fb0b1d42d230b0e0b0b6bc1d790b4b02db10a080e9429f507d882d24062c55ac2d67064d81efd1c183627e0b49c28a50b18002a0c9010a890186306598197e829541a06e53586c107d99d53586c1333b9d753a042d76002e280b7950f42da207ff01ffb060982c6d060f8ff429ff065e40254c8010c9543805fa82d7307dc02d69b9d743a041f6e060f800b7d82dbb0b7dc2de00b7e02e240b4e42df90b5dc2de1068cd0e42d7e0adf42d6a0afac1bef0b97438041d6a97d654a041f33062942d3b07db82d30071f4182a07fd5bddbf01c7e060e1e801cfe065cdbe65d3586c1002df20b6dc2d340b6f02df40b8802d720b4d42d730b6f41a2f4350b5e82b790b5d42dac066e82bf612b12d73032277d13e4c4a0ba84c019370b6882cf5064e418a3dc73219051e070b5e82d650818ec20292a0aff41c24002db50b7c82dfe0aa801c2b074e003fb65010a4a01c67073bae9758ec15760b0b9bc4dcc4c8197e0b6f3a61d5241132576ed6541904042e0b3dc5e8dc01cea0b0ad5cc00b6bc2db40b7b02df80b5ac1860063941be70a48c2bf90aefc2e550e010a4802a3b0edb828042d3a36d00eca76060ae506811250b098036504c156d541960b05d855b69d7b52c10a78428ff0b6c41fe47f9002da70b78c2dac0b7902df00b5842d620b7942d630b6b42d64067fd0942d6a0a68c2b791fd0b5ec1d48d9e943981871060a3990c8641060a01d5ffc6c9a9c2a66ed6321904a98ae028f90a6d40261d1c10a9a02d6f1f300d653504186f0b69429e30670b59c5d72e7992c13600e93622bd06ee02cf20f00aff418600a7941835072d0506fc01bf80a8bd2c0032e1d0107fd8193b0b7c650b586c10f100cba70041c700ef002d7e0b68c2dbb0b79c2d3a067d81ca24c1bfd0e375a832a042da7070a53cb8d63b069ee10e815838c3ae0c6582c10eb1c1fe806fb82a6515d842d484201a5b842a06d761ca81070a81c250709000b6cce814a9cc68107280ef400b5e42db10b6f42d30067b0d87d943a042c69cbd875a0696e1ca81)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x44b418ed0a3fc18e300ca943041fff065b87f81de20abcc4cc00bba82eb40bbb02e6a0b9ac1b270b5d4aec2d200b9902d7d69efc1da40b2fc2e332a20b7fc3b02e36068c6a3b2de81124dcb7219041f802dcc801cbd943a043b2cca01002ee40baa42ee50bab82ee60bbc82e640b89c2ee70b9942eaf06c8549c2e6c0b1ac2aa4072d02c6d0b2cc2d6b17c1231fc0a1074fd46b61770b9f8dd02e2d064f42e1cca010b5c82d714770b5d5ee02d760b5e82d7e0b8b9290ec41cec0a3dd1981f82de50d9742804365cca010b9242cb60b7d838c2e2d068a02dae083e89e87065c42d36141f6f0c00bbb82eab1680b8c028f30649c00bbb43e02e310fa075a41d428e00b8d819fa4ab13682b531a0400ba9c2ebf0bbac2e3e0baa148018f333b0b7e44061d9ea3b67d52c1784f8590ebc3d49d41820a59468107bf01931002dfc0ba902ebc0bba02e3b0b8802e2127f0a3e4282b62f1c2db4065201fa20f3060002dfb0ba8c2ebb0bb9c2e3a0ba901af6063fc19b407ba82e280afb01a666392f9061c8b8c2b81ea1076f42dff068801865319640a041f7f07b94019504c1061ca0ae4c6810b4ac1cb30b954180418b40eefed9549042ea6b8d953a041e7a539641a0400bac42e760b7cc2eb20b9ec2eb30bafc2e300b8c42df40b1f02eb40b8c82e7c4f40b8e47a87b1fbc183c1ed0f23a937706b0b1d02e3a2680b8941827065849841fba4341e73e1072a81dff064c01f87b81de4064c402a10c010b5b41d650baf01d633b0381d290b59c3fb6ce010acfc2d3d069dc2e3f1fb2c1dae6370b3bd0d003660c81cbd983a06eb660e81074983fb60e017c3f2e8e010c5320806cf61ca810778418be0b9d82aa6d87e65b058c3f9950641002ea70bacc2e7007f80ca9d0681075ed6075f01d6d0e4002ea30b9a02e6d0ba942eb10b7982e240b9b93982e2b0b0a8197e063e41cac0b1e01fe2072832f65ce81382d2d0b4c02d340b2e82cf70b4d42d380b4f01bf60b5ac20b389e9509c18b86c1cff0b6f82e600b6fc2de20aaa019332677bf002e6b0ba8c2eaf0b8882e6c06af818e50688019ad0649402a0c9810700679c182c206fc7062d82dbc14193176b0b3bc2de0751960b0432dd0e010b707afe0add4681002dbe0b9982e7e0baa82dfd0b7882de326107fb57c42d761c1f64062f20add06810b7982d04001f280a1ec70b7c400ba9c2deb0768ee365ce81b84d61b05df02de2741960b05ed400b8e82e3f0b9dc2ea30b7d82e6006ac81a3d0b89478419260ad217f43c82c97f82a730b9842e630097535046e01c7f0a1d43a81cfeb5d973a042de50ec0b2882c7f0ee00ba841054ae1068132a841a05ff01d670bebad973a042d2a002e330b9bc2e380b9c02e7c0b7bd2c42cae0cb320804fc8cae50681073a7fb6506410b6a2e1f652c10b1d82c370e50e632b841a043987c01fa40b4901dbe76c1ad532861b042e360b2982a6647a5f1002e670b8b02e680b9a42e750b79c2daa0b9a92a82def0a89c1c370b5cc2df51f00b1cc3428065881c701f600da9730400b9942e2f0b9cc2de40b3f02a7b0b3cc6068b42c741f2062e01d645ed0b1ac2ca5002e640b6982e650b8b82e660b9c82de30b7902e670b7942e2f0b79929c2dec070d003b6a5413c7e81f6a0096414042df10b5b82df03262b40b1b8ca0ad46cc7ac1e2a007321104c17a77f0a2142cf80a9dc1c7cca8d63b076e1d8641d9832190418a20b1f800b8882e6b0b6f42e284a00b79429fe064e018b307eac60b7801a250aca818bd87b654a042c6b0a8c418ed0b9bc2ded0b7b82e370b9c4025cc8c11e1 0x106de15f82ee30abec2afc074b8cbccc01c31066841eba07db019ae3313320bbd032590e017f937a0b1902df70bcfc182f0b7b02ab50b7d42bea068d418e5141ae70ba902ea5363362082ee907acc1eb40a8dceec2bef0b6f82dba002f390bbf82f230bcec2eb90b9f02eba074b42cfc0bab42dbd12812d0a1002f380bbf42f390bc882f3a0bd982eb70bae02e7b0bcec2eb90bc8c1b7557b0bb802af8074a01d2b0a78c1d41d7014cb4197e068cc19ab32e0bbc4be41ff3427641a0418e2328641a042c600745640bbc019af0ba80182b0b7a42de50b7a02ea10b7c420baa81d2f12512a07e002f365780abdc4b4bc02c23002f340bbf82f360bd882eb40bad42eff06dc55dc2ebc0abd41fed064302dbf0b78c2f3b4e83340b7982d6c0b79c19b357e0b7bc19710a0bdeb6a1f18ac1060a022ef2ea066f42af5002f320bbdc2e740bbf02f340bd802eb20b9d42eb30bbf4292206dbd5d42eba0b2e42cbb4b51401cc8541061bd1844c819a7fec65190419e026e07da42d2106ed99e01f7a0a1f44ec286f0f90abc81aaf0a4841a3e0b3064b41836069de0a5d0681002f2e0bbcc2ef80bcc02f3c0bab82e710babc2ef906dadc802e770669c4082ea2077a02d230b5e03f4b982e630b9e84c01dbc066069d43fc1ff6066982d01aad13c002f2e0bcbc2f3b0bcc02ef85700abbc497fb2d9641065d82da14390b9cc19bd002f2b0bbc02f2c0bce42eab0b9b828fb56e0bacc20bae82aed0ba9448c28fc0b5a82b200afe4287c0b8bc2d6e064f800bca82eef0bcac2ef40bcb02eaa0b9b42f2d0baac2e7e077902cff0748c1a790b8fc1db40b9d81db80a2902e660ba8419600a4ac00bbb82ef30bcac2f370baa42eaa0bbd01b6656c0bac42aea0bab136fb0bb8c01d909810bab02ead0b2fc2ee15720a98418eb066dc196f3ee0a9d42b7a0aeb5ab45a5080197e0bae019b90bbbc2b2d392ad2b48d17ec8d9f9cb074a46cca0bac41de20b3f41d7f074f03b2e1e010b8f02e50c2010b8e82d251700b3cc19a90f623a2331a2062c88ed8d85c82b2d3a372b831a048b43b2dca010aadc03fb214107d901d38fd9410907a1fd92c1263074ddd4a506c10abf81bac002ee406cf15882ead0a6902eee37d0758c28e306a9429ba225002ee30bba02f200bcb02e7f06ced5842ea600dcb83042b2523087b953a042cf10ac94de82abe0b5bc2f320a3f42a200bcb07d88b088c2efa379075801aa2002ee50bbf42f290b9ec2e7c0bb981b3853e0ba8cadcac828220aaf41973066942cf6a7cb63a042ebc0abc0af02abd75a963a05d6a58a811fe069f800baf02e390bb842ef90bc942e760b9dc2e7853a0b9fccc81835062882cfb065b4eecef422b32ae4bc0aae42ea52a0066842d2306afc2a250b4982a270bcb400bbd82ebb0bb802ef80bc902e750b9d82e390b9dc2ee106ccca991e5098a9419752340b2e02e7f0b9a81db00b3ac1abe065d848c8cc1d6d9874219042a2e2610b9f019a6074942e290a9881fbd07cd88e002e1d0c10a1e4cadd02812350abec187f3c9881cf4370cbd643a042af9064e47e81d270aa9400bbc42eb60bbc82ebb0bbcc2eff0b9c02e710b8d02cbc0bbd02ebc06cb94d02e790aac42ab20738403b72581075ad2c7fb658a413bdfed9639041cf70a4889f81ff74713ae0097633042a02def065b02e828e9065b42daa067a8fb4406ad42e7d065f81efa082cf67400bac42eee0bbe82eb752f0b9d02ea60b28c2ea51f8471062bc4b01933) (cond (Nat.blt j 25) 0x10a69c2be507ee01aa81690a3e4b0a8d880bcb823e62e6064d82a3e2e50b6dc2db80b1e02daf0aa94bec2f3c4bb002faa0bdbc2f740beb02fb80bcac1be75ed0bcc82d310b4cc2f640b8a82bfa0b0cc2c3f0aff019670aa9c2f3c2a20b8c42fa526226d26308187f2bf3e62be2a00aee42b390b0a42d69265237002f6e0bedc1be65ec0bcc52b4afc1aee27106bc1ca58428126906c9c1925237265064d02a42ae50b09c2a6327e4610095322042a3d0bc89ca4c4281b93d41b0400be902fb206f8579c2f2c07ff02df90b6e82efe064bc18790b78d5b02c390bc850a82eff06aeae7594e81064f8196000975200428300a7b418ac07fb42a3c46343b06ba400be842f660bdac2faf0bc842ee40a5c41bbe5e40bca42924181ff90a3982e3307db82db7064b01b740bba819fa061d8282b063f829a7434265064fc19ea3ae6ea0829720b8a42933065d81ab7064f018b1064e01fec0a28000be802f650beb82ee306ef578c2f280b7f50842e24ca9d62b042a360b7fc18b20a96108042c3323c06bf42a7b0bcc0188292b0a3e82925065ae172e4a8156c06acc00bd842faa0bbf01bb95bf0bc902b3d0be8429f40a7c029f30a7c42c250afec2b2a0a8c4193906c89c846f4fd4ee0f88f92e5758ec1061d018f80a79819a80b5ee54b506c14ee0b8882a220a88400bde42f3e0bd8c2f7b0be9c2ef80bbe42ebc0b5902f6406ed96f02f210ace829360a4dc1881e290a3f0ce42f7f7c28322c2f7e0a7c5dc829ed00ca8740429ed0ca8708042d2e3b20bcc00261d5410add01bbd0a20a781ac49e81a25066f42b770a1a8ea90f11b81afc060882f260a6881a270abc42d770b0982f3d0abdc2b7ba7b953a0460a7813dc2dfd0a7f0508287c067b4fb8facfbc29ee0a7f429a25ad002f390be882f3f5b70bbf13dcfb13e4fc4297406bccfac186d1783f33be00954130429fb0c854180400bdfc2ef10bcf16d02ef90acc54c829a44f40a2942971002f3a0bdc82f7e0bbc02ef10bcecc9c2d654f30b5bc00bdbc2f340bdc02f390bdc42f7d0bbb82eef0bac82d3a0bbc02f3a06eb16c82ef70acc02dfa52336f0a2d02e210b69c19ee5b90aba82e290b8a82bff066b0286a4ec4350a5ac2e2c7fb0738c1a6c0b69418641c1d630b4c82ef8326075982ee30b5902df34f20b3e45ec2ea30ba91d0a586c1079a81ebd5bf0a5d14d4dd82eb7328651a0419ad0789d1f419e306c8018e1a8d654a0428f4067f42eb30a2f430ec061bd2d419a2a3b742a042e650a0cc00a3905e02ea606ba419a0066b8186d002eab0bddc2ee90bcd16b02ef10aca42b2a0bbe01ee20b9d42b2b07b8c60629c18f40a7f2e9cc8641066f9bb41ce30a2d8dd42dbd0b9cc19f90babc1cf90c19e82f70acf54b4286f5290bbe42efa0a1d419ac12e4b22ee0a3d420b7c0cd028fa065f81975065d000b79028ee0a3802f61065cc00bd982f2b0bd9c2ea900a9765042de90b7ad1d000bd902f290bd942f2e0bd982f720bb8c2ee40ba9c2ee50bcbc1ba15a70bbb02b250bab419bd0a5a82da60bab0282c067cc19ab066f019ba4e60a1ac1ae30a2c939c19b90b6e42e6f0a5929cad86c1067d028773f8a8b543a042ea90a5d550ad86c1073c840b79c2dbe0a3cc2de50a3d019bf064d828f606787ae7d92c1069d8cac2b350eb97580400bcf82f230bdb02ea106ded6842ee63bf0b78819be0accc2a3b0bbc25cb586c10a2e428ea064a80329d5014bc52b4e8069c800bcec2f200bcf02f3d0bda42eba0baec2e7e0b4982f26 (cond (Nat.blt j 26) 0x100383c0e084386a0bdfc1c7967f0bf901be2067a01ea00e0a0382a071c02e66071cc2fee624076067a42c7b0e0dc00e08038250e0f438690bee82fbc0e0981c7867e0bf8c1ab94c019509c106de450b9a81ba2117901be0067981e7e00a54240438270ad9a972dd2810b9881ba20bad01ba50bfa818ad06ae02c2d0042800e0d82ffb0aadc2ca8fd987690400e0d02ff90e1882fb30bed02f770bffd9dc2fbc0e0803822071941c680b8f81c670bf9838643bf0b9cc283506cf8293b4b11018a90bac2e5ff5ac185cb64a042c780e19800e0fc2ffc6740bee42c2633806ac6172dd281db743290400bfcc2ff80e0c0383c0beb42faf0bfe59c42fb60a0e42c2c142e270a18cbbb2fb596810b6ecedc1bf50c1b770baa418a2082b682290bfb42c3200383a0beac2ff70beb99bc2fb45e806b981ae46604d6fc2b3c0e18800e0e42faa0bfd82fad66e0becc2c680b1a42b3b0ad9838615e706b958fd6f800e0e02ff50746340ad942ea60b1a000bdac38370bea02fa966c0bec42bea0a0b43b5952014f006fad8f030ab9c1bed6320cb6548042ea3002feb0bda038340be982ff16690beb802e594c14ff6ed4fdfeb9659043e41beb065cc2c6306fb36e5442410b8cc2b31874951b069f2d92810acc4ea038370b19c18c61400e0802fe50bd88382e0bdfc2fa00bfac1c3d6630bea02be10b1e82c7b070c9ac02c2c0b4ad28d5b02af10076430042a710bfb41be76690aeb53941ba5342e2f242c6e1c01d951010a0882fae7ad06fc7f5504241b96fd5b07b2ff56c10b1861f2d52810aca800e09c2f790bf918f02fa10aee82cee0a0842ab806ef82c360b0dc2b290acd0382fdb875490400bfdc2fbc0bf842ff90e0942f760bddc2f3a0bde01c3463a0bdfc2d7e0b6802e7e241c330b9f02cec7e8f2e4a8106e902ab50afa1f802cf00be9dce4842812b3065c8da029d482013680bed17dc00bdc82f736360b0c82c650b0ce60f50ac17bc002fff0bdc18d02f79641b7f0af8deec196e0b3adce5042810be8400bed02f310bdbd8c82a320bdfffb5502417fbb96ed5b0550b0b01c29002fec0bec42f2e0bfb42fb60bfb82ffa0bdac2f6c0bcbc2db70bdb42fb70bdb81c2962f0bdd02d730aeb02bad0b5d4f801e240b0842c220b1f02e730b08f6ea0ca4107e99627c00ed865043fb59601cbfed6a06e5fb5ac1078883fb65e010b5d02f78d98762907661cca41d9743190765d4ca4162c0b7b82fe70b7bc2da906ea82fb04a8cafed8a0403ea6101b87d54b041e23d987549043f29ce01a9fed6a041b62169ffb5a810a3e43e9d4e0106fd82bf8a3c962a041b7e07dfc2cae7e60b4d49002efa0bf982fa306f841bb80abcf5950ca41002fb60bdec2ef80bf902f350bcd82fa106fcd7e42f3e0d1c82dbc47a068a51ed1f02dbf47d0b5dc2de2074a82f740b7976e1086410aeec1b7d060d41b7c06bad7d02db50b6b82fe506f981be8002f790bbd82fb50bed82fe20bccc2f340bedd7dc2f3c0b0bc1be60b2fc2c3f5200aa942c360be881d4c42010b6fc2daced653190419200a9ffb55086410b2982d2d002fb00bdd42ef20bec42f7a0bec82fbe0bcbc2f300bbcc2d7b0becc2f310bdec1bed5f30bce098003b719815c29fe0098647042c280b0a42c2a63e0aeec2f390aee90c02cb94310aef13e82f3d07c9c2eba0adc01f280bcf0186d07efdc982c2c0a880fb82ef45f80a8fc2ca363047400986330430af8c2c3d0b8fc2c380a9e82a61065a87b87c02dad0a6b8abc1eb70829e70bdf02c2c0aced0981b333f3002fac2370aa902f66064dc00beac2f700beb02fad0bee42f2b0bbb82fae5ee0bccc2b6b0adb01d7b 0x41be80b7b4287d57e0bba01bbd0708030b9c0387346c07ec02065b838e76a90bfb42efa071d41ca763f0ae842a6f5b000383b0b6b830038220e3b8383f7230e1a028f50b2d41b360bfb81a300038a40e08438ed0e0fc38aa073f1c8838670b1fc2e6d0e1c11a43ac1ca70e1bc2eee00d9653056d838f1068b01a2d073e81a2f0e90730038bd0e28838eb0e0f438a8073e9c8038650b1f82db20adf01801ca26fc5a25a35a40b9f81e310e1ec02ea11c1243c438e10bba42da9282ab82c80a39c1f200bad725f996c10a3c038ee0b9a4386c0bbac1cf74650e70e6007430204de0da41c3906de4a844082bf50e1e9bf02cbf0718428eb068dc00e1f838e70e0e5bf038610b2de1d6e52c153b0e80a0ed0ac00e395be8383f42b0e4b95d62b0438760038b50e1e838b60e38c38340bfe038a06f80e0f438a10e28c1ce60b89c1ce90aeb82ebf073a0ac41b280e19c38e50b2e91802cbb0a1901bbf0e3a19c01c34073c4d9038000e2d0387e0e38838330e0d0387f6f70e0f02c756680a4b02f660bca42c2f0b59003fb59410aabff994864106ebc1bb80abc01b6f7230a1b41e2d0eda4380480bcfc382b0728c2ef00a29428e60bc062d01a6cb75d62b041bab081bf30bad42cb50a0fc2b350bc8d9ac286807390cfc1bba070bc00e2c038b10e2f4382e0e2c81cec6f20e0dd994fc6a6dd52810a84308041b6c070b290b586c133b00a94260419be0038aa0e1bc38740e2e038290e0a82fed0e1d4382c6ed0e0c82c6a0a8b419360bc9c2b236715f252beca9769041c3c0084302072a7996c10c2ce107ac158c2fa966906e8829b40bac42fa1078dc2fee06d8598d8f2a36552810038b36e80e0b440bfb030a2e418a8069801ba0a85d64b0450038340e0d41f710bab42a30061a400e2c0386d6e50e0a81cb506d842a5d52016380708028b60a8b89cc38320038ae6e30e0a09f1ae02ca50aca02b250aac800e1fc38640e1a438ad0bffc2fe20e1a82a6f6e20e09c2c3f3300a3ac2f24102d740acf8019484c1563564242e3f0a8842efb0e28c2af74ff0bbe428f60a6a01921665070c42a2700c8754058d14a41cb0068e1ad548139c00e1f038610bef838aa0bfec2ffc0e19c1cb96bf0e0902c3c0b0f42df807500db65704036595c1060af655086416ad67c876952b0610e54ac16e153d0819230bbd0387c0be882f29561070f02d27562070f95c17d02a200038760e1dc38600e1e02ff70ac84032a5cc1082f240a0a82fe306efc282c06dec1b7e002a440038380e2842ff20bfcdad82ffb0b3d42e7c5bf0094215054e02ced52f5360038710e0d838720e0ec38730e1fc2ff00bfc42fb40bfc9ad02ff90b7e02c320b7e82e7d0e1d82df50b9f82d3e0b9d6e1fb5ac10abec2d3e0a0ac1c54b02e7653406eb94d54d82e3100a85300550bbd82ef45120b1b41eb31c5072ac2dc1e81bfd0d8dee5f54ac10a8d41bf90a8dc187b0bff800e0c82faf0e1ec2fed0e0e01caa6b00bfd42dfb0bff8fdc1e41c35b92d51b042ffc564061e419bb066f400bfadab82caa0b2f42ee6983d52b04297606fd41f800e1dc2fe96ac4030e1f02ca80b9899cc2c99d029a7cafeb8a042b000bf982e770728e8f1d4a810c2e641c035908c1060bc0064c99b1acc18216eb00ec73605fbc0321cc0100ec8350400e1b82fbf0e0ada8c2fe80aa0619c2b7b0b9943820c95ed4b059881b3d00383e0e08c386c0be85a842fe60adec382c0075213042e670bfbd8941dc1beb0b1f01c79)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x41db24438200e09c2fea0e08c2a3a0beac28038280b3c0382f0759c1f37069a9f9a8ee5ca810e2aa8ee54a81070c41c7c00da87304383ffed87690403b66001199c0382c11cfc38e70b975480402a15181076841d6d0e5f81e95073b48841c7c224071f82a360039370e5bc38ee73f72d529610a0429ad073ac1c7c071e800e5b039790e4d8382806ad03fa61201438752a042950c201fe9721905cd81d7a0e975480400e594392a0e598392f0e59c39730e39038a80e4c1ea180bdc483a700b9840041aae074bc1c2406abc1f6db83d62b041a82f3c0cb8308041ca8075ce0e58428107ff41d740097545041cbf062072c9de41bfecad975a041d310039230e4a039600e5b038bd0e2fc39290e3818fa10e586c10bfe460e4a81d6e0e4a4392b0075211041d6f0ba911c8396c07bd109034e6074902f6b2690e1e4396f0a8920ee5ca81075dc6d01c6b072e81c6900393a0e3fc39680e1f418c38ac0e3e2e365d2810bbe81f620b29800e3f439220e4e839660e2e43923075d42f310b4d802e1d4c10e1d0396a0a5e03871075cc1ef90719c2ca31a1ee55281a8b954a041cfd0a9437210a041ca1072943b6dd201072c81c610038fc0e4d039600e2c438b30e3f5bb950a586c10b1b01d50820183b542a05fb9b070f01cae070f81c6600392e0e3cc38f80e4c0393c0e2b438710e2bc38f90bf841f61cb8d62b04ea01f3600ba82304d218b28ee10a8100a842004f0bf9032e90a0107f942a6c0a9901ff8201ff94b30bccc1cf10e3dd1d42d274b00a7541807d95042413646bcbad954a0400e3a839270e4cc38a40e3c01d6c367201c6643ba3b872a050ea1ca810bef41fb6bad974a0400e39838eb0e48c392f0e28038a2074f9d91aac1ca7070dc1aad07d95ab41af60e938c0e3bc2e6907ae470bcb4df002ea10c1118801d67a5b984a042e1d0a0107ee81c3f071910d000e3fcdad4ea10a8107ee000e3ec38e50e3f439290e1f038e60beb83071d8386db87d62b042f29071801ce207ed929080038e30e3ec39270e1e0387a074d838b70ab074b42bf73a16e5d281074bc1c22ba5d62b04392a1aa071d82fb1070fc6b41c250a6fc1a240038f60e38038f80e49038750e1dc1d330bea02fa40a6ec2f2c0bcb82fb00bec41ce807ae019eb0e0b0406ffc6a42fe31ac5f90a6f90a584281070941c740708c00e3d039220e1cc38f90adb42fa60bcb02f310bebc69e96e5d2810038f20e2dc38bc0e48038720e0d42ae2074bdcd4387a0b2c8286a0e284286b0bff8286c0e2802efe0aae0b10e8c293e0bddc1d01c2809cf16e01f42eb30a9d42f6f0adad5cc2f6d4f60038f10e2d838f20e3cc38340e3d13c6ea5d8a410a00038fd0e1b8386f074b1cc83877193071d41c25067e81a7b0d6d42be65b3062e50b5906810a3fc00e2c838fb0e1b41d2a7300e1d42cae5ad0bab81f310aba438ab06faae1758ac15c2bea06fc41ae10adc41d200ad959e838ff070d0ea4dec1c6b08387e0e1982ef60e2e800e3ac38b00e3e4382e72e0e1cd1d828bf06fd428a300382c0e1a401d950810a3b4382f0c1cac0038e80e3d82d780fd0bde800e39c38290e2c438f50e19838670e2c81d2472a0e1bc2ca8101cf867b4e77315ad0ab8d6b81be4069bc1bed0b7c828a25a306f8830bc9828bb0b2f080bfd418ea068dda801b3d67d0a8a419736c2ae70bdd50e484281631072e01c370f107194dd400e3cc38657280e1b42ca50b2985065c5ab02ff0071e01caa0630ae916cc00e2a438260e3c838630e19038af07485c9c386c0b2902ca50a3be61d48641007652605cb16a02abe5a906efc1a6a 0x10bff828ea078841a610e0c439fefec8769046f83a210039ec0e6c439ed0e6d839ee0e7e8396c0e4bc396d0e6dc2bbc078a4182f0e5d0396f0aea08f41bfe069a41c7a0b32108041b30179073c72cf58ac10a6c839ef0bdb82ff70badc2c750e7d8c0e6e01dfb0e6d81df80bfd02f320b4a01dfd0bcf02eae07e88f9839fa07ecc60e4f95d438ecb97d62b0439780b6ac397707fca14e5cac153a972a0402a5c901061077e81af90b8e01cf0074b81d654751f14a3078881b720aedc6cc00e79439aa0e6bc39e70e59039650e4a039660788839770bea0396e57c0bee95d42d460a1fd707fd68ed50a81cb7d62b042aab073c11a09e43b2d4e014f827553b872a043a83874074c000e78839ee0608c2faf0660e05c283d0e3f400e6fc39a40e6a439e10e7b4393f0e58018220e59c2f660bda029ea0b6f42115d82da10e5b42feb0c38660ee0039be0e68c39a80e78039210e4fc18210e4c83fc38ea0039a70e6fc39eb0e4f4393e0e6a018200e5942d7d095e55d1e882ae477e37c0b5fc2f6b7be1a80719d59c2fed1bd0aec01da55640aebd5a400e6f039a10e3fd5b030039e90e4e8393b7fe0e58da859e42dbd0039ba0e5fc39a40e6f039e80e4e838fd0e4ec39a5077ddff439620bd842d7a0b5ec1fab0097623059e41ffd0aed41d3f072d81aad3080e1b028c50b5ec2f670e5a958c795fcc1da1074e02fe85254680e7b20f2e4a811e30bfa02baa076a82bb0ca7d64b042ce753e0e7b5ac4b0e59c2aad0b00b3c82c46b3b2fd96c100397f0e6dc39e30e4d439360e683f72e5a4107eac286e0bea48182fab5e607ec429f50e3a82ce40ecb74805c981d200b58c2d71075ec1da50b3fc1f828800e6c839770e5f039b40e4c82f7d0e4cc2f7e7f50bef802e1cc810e4fffb2e1a4107e9c3b2e8e0107efc376f0a7c000e6b839730e5e039b00e6f0392e0e4bdfc439360bcd42f370bdf438350bd0bdc4393707e9540a0ac38eb082fa74f30bee828400e5c838ef0e6ec392c0e5e0392f0a6e81c230e4f50dd94681075d000e6ac39750e6b439b90e4b01de80e0f438200bf843865070ec1aa06019290039aa0e5bc38ec0e6ac39740e6b039b80e4a8392b0e5d41de77ed0e4c82d6b0a98c2f7f283977076ec39760076512041b81dbc06ffd2fc39b9073bc1cee0b6bc2865073c050bed42981f0032e8c010e18803661cc1985d64b041de20a18d60bf91efc41400e694396f0e69c39b30e49839700e0e0036e1cc10becc3962501d6c853d62b054b42c5c7bc073d32bb61681074841dbe073d01c600039a10e5ac39a30e6bc39200e4881dbe0e0b038330e0bc2fb70ac0e0d0383b075cc1a763838b7070fc18ff06fdc1f7e3d57700e3e13073901cf71690ad00a8526041cff0739c1cf200397f0e5a439a10e6b438fe0e480396a076f1f8839270bc9839a40e0c42fb50e0e41a743018fd074b325f58ac106fd01c7906bd01f7b0bdcc1f820e2f419a706e76d06a581a2a0039ab0e5a01db00abb9cf5db038f400ca854042a5ed400e5ec39650e5f439a90e3e838fb0e3f03966076e1ef839230b4f02fa10b0ea60f58ac1072e01bedb65c62b07fb594a410bdb41f75078102afb0e5f5cfdb80382a0bfb42fae0bec01d2b602cf30e0c83833069b41cf77e914623c5f7081a2463f401e9d9ca681dab7b10039a50e3d839620f2a8b974a05cc94808a438bd6f30becddb82bef7367387650039750e4fc39770e68c38f40e3d83960) (cond (Nat.blt j 30) 0x10acd1b8c1b310749c1d28073c5dc41cf20ae8c2ba50ea901d2a0ea9439e00aed76dd50641003a770e8f03a780e9843a790ea9439f60e6e83a7a0e9881eb4062e839ff62777732a141af4074948941afa0a4c01ac38a31ddd418720ea81f8ca0aec81a3d0600b1de1f2e5281073b03aa27630aca4a439610a047801df4062a5490183173cb92a0439bb0619598000e9d03a750e9d847a37710e9f0029cc881442ea1003a360e9c83a730e9d01eae0b9bc28b51c1df70c1cff32a961a05db83a793c00e9c03a710e9f439ee0e9c83a3a062c839f70e6e01af218292806376d061a90a5946810aea42d2d073903a7a0ac84386773a952a046e018a10e8b818290b5f490ea8c00e9b03a310e9b43a360e9b83a7a0e7ac39ec0e6bc3a6f0e7b43a3707aa439f56230a18c29265fc76c3c2e6a0a2c002a1d4c10add41df1281ae8073e47e60e990a810a48c2d290e1d83cc6e428670abf42bad5c32e9d201743a62b0402a5d0012fa0c18231320b2b5f91da81b3cc87e65b045c95077e41de5064063003a670e79118431d50e01134061904d4292117087cba5a04186f063b018ea003a630e9903a700e9943a2d6e01df948072e090adec28fe0abd42ba50a3d428ff0e9b82931282975073cddc90f81cbb47f329610a04ca904281076fee93586c1003a600e9b03a29079ec021d4d81181ceb071cdaecca5946817bf0e5e002a54c01072c402a50c010a3d828ed0a3dc292932a541a041cea5ff0e68000e8e43a220e8e83a660e6dc3a3b0e6e41e75061ec39e00befc28280e6841d2f06aec2fc2cf70bfc02ec18660e10032100042aea0a7fc1abd1c1a60008754405fb41842c7c077e41b2b06094182883a752a043a82b78076d032e9c6010e9829cf586c100a721105e90f077950003a330e8fc39b00e7f01e6e079901d74060c428ee0cba5180428ec00a95320694f58ac11cb860e9d0a810ada03a390a1fa9cf58ac1753a62b0419f17b877d539610a054e884281076f01da8187003a2a079950d03bc1aa8085430804183f074f41d78c8eda5a0402948441076901db8ba2d61b060f2e8a81003a220e79c3a230e7b03a240e8c039a20e89439a3078fc18650e6a82fa92730e2b5ed82b670e2d038380e0e83839070d01a7f072c1806d9c38b50b5f438bc06bdc2c600073217041d27601f7ca3b982a042b428c706d0bf8c39a95b707fdc2ff5076065f81c7607ff418330ae0c28ba0a6120009873704287c53c0e4f028b407f0a10039fe0e7a03a200e8b0397d0e5fc39e9061858983b2e1201075b028f906da439700e2ac1def0c1e300ad9c1d600e184fe5a074a9c0838270bd9428a607ed41fb707f9990039e60e7f8397d0e3b81cec0a8f4cd01bb2074942afa0e3d02af9003a290e5e81a2418393a076f83adfa839c2bc38690e3a000e7903a280e5e4397a0e794183d0e68829720e6a439260b6f029740e6b039740bea02b270e0902b7d0a3d969038f467b00eca95041fa91280e285ef7fb2a5a417bd6f2068cc2b240ac89d2a5868108754180439356fe0f00e67a9060a800e7d439ba0e7d839bf0e7dc3a230e4e039f80e5d81e32060e0397d00ba97704396857f0e0cc29f5b97d63b04b0b7a039a20e3fc2db50b9d025c842010898c1c242c30039f10e6d839f20e7cc39ff0e4d039f40e6f01e2e0a49c39f90aca41c71073a01c70071fc00e7c039b50e6e839f20e7f8396f0e5c41e2d060cc39780bddc2f792610e2881a6d071f81b350b5d02c2e073d930e3f819f306ab858420e1dc3fc00e7bc39b40e7f4396f0e4c839ba0aefc2be00e1dc32dd5201 (cond (Nat.blt j 31) 0x41bbd7fd2eb0e5b400ebc43af20ebf83a6f0e9c03af30eaec1f2d064cc3a780bac418200b0d81d7e0e40a6a42eec060f14aa172e52810afb41b6f75cb94a041e240e8d41eb3062a84064882ba1063c41b74003ab20ebb83aef0ebec3a6d0ebc01f2a064c03a750bab829310bbac1e73109edff41d7b06dc1fac2c3307ac820e5cc396a0aee42dfd0eab82f2a063c0396906dcc18f70ade4076d0e59c00e3a418f52e50e59c00e8b03aeb0ebb03af80e9a83aed0ead41f27064b43a720baac1b67768dba321907728c8641061ac1e42d6d00ba93505f9402ea55c10a6f02ac2b67082c75061942bff0e5842b7007e841d3f0e58c1bb306ed03a2c06ec41bb27f20bc8c3962003aaa0ebcc3ab0074ac3a7e0adbc1fa0074f81bb3081f217660e58000eb943ae60ebc83a640eb9c3aaf0649c3a6c0ba9447fb079adfd418ff064981d3832a540a04206eb81baf7ef0bc80393f003a240ebc03a62064943a6a0ba8c3a284be0e4e81e6706d9c00ebbc3a61064903a690ba898a42b600e4f41d3d003ae00ea943a220eb843aaa0eb883aee0e8fc3a600e88c3ae30e9843aab07bf419230e9a02ea00ba8428b00a2c828b300fed63048b566b4076e81b340abc01aa90bdc9d0f50ac10b6d42d6f77e0b2e96076ed70b1a486755a2061fd1f41c3b07ac5c98b858c02db80becc2aeb0e9bc2c2c081cf0073a8cbc2a67003abe0eafc3aeb0eb8019200e9942db615c0bda032e8c20153a962a042da800a53020569400eae43a7e0eb9c1ef60e5cc38ba0eb868ed94a813290acc18ac1b350ea989982cf60a3f03abd0be948882f2a0e3a000eadc3a7c0e7e43aa10eae43ae50e8dc39fa0e8e03aa207bd018fa0e8fc2e770b9e002590401301ce806ccc1d6406fec99050e5c038b70eaf82dc1d270b3d01dbc0a9c440b4942f320bb882fe10bbc090e7882e780e9901c3e13d0e38839fc0ab8d0802c24083a390eaec2fa30ea9039f20bca028fa0abac38e6078f03a672e22e7070cd5d0b841ef20bc94af800ead43ae307bc818f80e8f4392a0acb438020e30aba42a6d06ae02d3a071c08801be0008c83a2e0a6c0187b0e4f01e67003ab30e9e03a7d0ead439f60e8d01ef0063d9dbc2b330bef439bf077e81ba80e89c1e606bd003ab20e9dc3ab30ead03ae00e8c439f50ead43a7d0e8d02bea074c870a7a002a1cc010e58daac3abd079e440e9fc36b80babdebc4943a610afd150d906c10b7ac00e9e43ab10e8bc3a30063c82f2b2fc0e8f400e9e03ab00eaf03a2e0e8bc18f10e8d82dec0b69c025d90410bca400eab43aae0eabc29e406cbc38b20bcdc00eab03aad0eae43aae2fc703ab30bcd8b0acb0d003aaa0e9bc3aab0e9d03aac0eae03a2a0e7b43aad0e8ac3a750b1e81ee7063b43a320e0c42e6a0b9ac287a0a1f0287d0a1ec2b600ad8c2b610ad883c03c9da82ca600da623041da606df40298c801763b62b042deb0bcb02c320bc0a8902cc28a00a600cba840429bc0cba848042c350a5fc3aad0a6f402a61081843a62b06e8f58ac10b0c6ea758ac1ba9d63b041ff406ecc02a4c801181cb1072d80294c80100ba53504362d381820060881cfc062ac3aa60640b0c82bb6067a01cfd0a4c01ca97f1076cdd077f1f062b5e0784280b6b54a9d0681682bb70aca828ed0a3a800e9f03a7d0eaa439fb0e9f83a66062f83a230ae8818770acd82c2f073cc1ca7003a7b0e9f03aa80e7e83a7d0e9941eb7062f43a22853a62b04e0e8ac38270e8a82ba60e28d88c39730c2ba0438061d4187a0ae901afc 0x10ae9918c2c770a6b000bdfc2afc7690abf41cf1003b390ebf83b670e9f0197c0eb841ce46ba0b8cc3aea003b380ebf43a7a0ece43b3a0ed983ab70e9ec3b3b0ec8c1f7506ccf6ea58e41dba9629042fe1064c8183446a0b3cdb98183641799afc18bb075f3690c864106fd039bf076d43aee3fc0b4d029e806a0b6841aa00e6c82c21070a81e6b0b99447fe0758438b1082be30ec9c1d340eb9c1cf00c1d439b56fc003af90ed883ab4065dc3abc0bbd429780bcc82d360e6d01fef0708820b8c41ee107407aec1eb967a0bdc439b0003b610eac83afe0ead419760eaec1870063ec2fe80abec1ab50bde02af506ad03923072f000ebdc3b60065d43aba7b0075a02db70e9b82b34db532190470bcbc2061841cbc06ae83ae20710ad98186d060e41aa20eb846003a720ecf83aaf0ebec3ab2065cc3ab80e6c01feb076a41bfe1c1aa10e9d8507adc1c01ab007af42af80b8b42fe597b543a041ab1fecb549042af097cb53a0438fd072d800ece83aac065bc3ab40bbb41eb16720aef839a8003b39065b83ab3101da4083a726f10acfc1aa00b8a01ac1eb8003b380eaa83af5065b43ab20bbad950c824106a841bf40a7e02b3c0b8981aa706fd418353230e69400ecd8196b0eac01838072cc3ab90680acf018640f3060c000ec9c3aec0eca03af10eca43b350ea983aa70eca83aa80a9f81f64065a83aaf0e2b82ee80e2c01d390632108041ba3076d01d62071ac38e7dba632904acc392b0b7902aed0798c1b7a064a820e6b08d039af6839a2003b240ec943aee0ec983b320ea8c3aa40ea943aef07d8419670eab038ab0bb94293c0e680ad039b30e6d990a8e819280e6a82ab7077ec2e340ece0032a58c1075bc2ab70b8c4bc838f30a6f02ae60b5a41ba3061bc1bf8078e418eb07ba03ab506ea02f60063c81ba9072e81bab581bac0e9a818bf003b220eb9c3b230ec903b300ea883b250ebb41f3f065943aaa0bb882ee30aeec2bb90fed648042cb006db459c1ce49876329042fa50c18fc7fe282b2b0a5902efe07a982074c81b7d076b81d3c07194ab82dbf2b007b9439b20e6b82a365540e5f43ab1582b35003a610ec843b2d0e9fc3aea065883aa70bb816bc1dae2818a26ae0b2ec2c3807ee81d7806fb41bec0e1ec3a657e806fa81a7006fac182b0aec4397b003afe0ec803b2c0e9f83ae907cec19610ea990ea58a810a6c065ad6a6075901dac0e69c2cad0cba868042cb8075f36ebd92c17f30b2bdbfc3b216e90bbc02c27078c41ba60eab41be875a964a04296bdba7619042c346e406cd039760b0dc00ebe03afa07cd41d2a06dd41da6074d01c3d2a606decaa02a2e0e6a800ebdc3abc0ebe03af90e9d83a3a0ebe81f34063cc18f27f56a77f70c2074a41b74076941d33070f0a94a9c39a5303974003af85a6061d439a00e5c43973003af50ebdc3b230eb801f32064e03a7d075cc35a567e061e0187a6a4074f0397f0a8ac2ca50b2c41d750b3d429a60b2a82c2e069802d6106b9c39750adfc1fb03b60bba81e2b06fa82c7e3b70b7c83b2909ef82ba30e8d029636e00a5980074a83003af30ebd43b210e9c81f30064d83a7b074941b70076841d2f070e038b42a12a30e69439a10a8a48077a829ac0aefc183f0b88c3b2707e0b4e41be8062ec3aa50ea9038a10e3f4e984003af30ebd03b200e9c83af50eaf41f2f064d43a7a0bacdfc07069c0396f0c1b6f075addc018750b5dc2e42ef70a694025d50c10e8e01bbe06ef029e0))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x10ee883bae0ebfc3ae30ee8c3b6b07ef419e30eca02970062066b8197c065ec187e7300cbb83dc0290c8410a9d81dbb2770a9dcfc1ca01924078b8192272e0b4bc2d3b077fc1df50b5fc2d340b2e0182f0b0a41df80bdd02c3206ba81c74076077dc3b3107ad55ec1efe26f0be9168c3b606230eaf82dba76a003bac0ebf819e10ec982f3e62f07d003b7d0ed883b7e0eeac3afd0eb801fba067803b250bcf5f0bbe0397e0ee94fb81daf06fe81e2b076e41ce20e4f8cac2f82b650e6a58b893c1b78083b2032a003b7c0edf43b660eea83afb0ebf01fb9066fc3b240bcf43aea0e6d039ea076bc1bfb0b6a42de206ff01c7107ac820e88840e7c41f614710b8ec3a2b070802cff003b650b0ff2a3b5ac1060d039f5003b790ecf83b7a0ed8c3b7b0ee9c3af80eaf03b7c066f03b210e7fc20eab01c3f0e7f439b80ea9c2cfc070dc6003b620ee983af80ed8c19bb0ec802f396830b3ec2a7406ff1ce81e7e079bc2e37fecb62904193f07cf03b2906ff0196606ff458c197a0b38419ab0eaf81933003ba40ebd419b90ebf83af00c39b50bdac1c340ebec00edd43b3a0ee8c3af40eae019b80ebf5743106fe03ba03220a3c02af20eb8c39ad0e78c5f039b40add82f6a0e7f43afa0a9c41c33a8cb74a0400edcc3b380edd03b750ee843af20ebcc3ab60edd81fb0066d83afb0bccc2f340a58c2965542af100da647042af1303a2c0ede8f8c1da406d06fbc1e20076b81cb70e4cc1ccc802cc397e6230d0b81bf52ff081be70e5e01de30bdf82fe10e7e83a210a9b800edc43b7f0ebc419b40ebe470e7b439f90e8802a6d003b700ecd43b710ece83b7e0ebbc3af00eacc1fad066cc3af80bcc5200a9866041b6a0c29b307bd420e5d41be41439eb0e7dc39f5078ecbf039e40e7f81f340b3c82e2e06fcc00edbc3b380edc03b7c0ebb43aee0edc419b10ebd82f2f0bfa01fa00bde81b210bef439f606bf439f43760b8943b30003b6d0edb83b370edec3aed066c03af53c20b9983973076f83b3b0bde42fbc0e7f039f50b3c039f30b89000edb03b310edb43b360edb83b7a0ebac3aec0eabc3b6f0ebb42ae307ea419af0ebd038f30bcb4e066f81eaa06f876e7f5ac10e79c39f30e7c43b299201068078d8032a18410abf439392f6ec8fd6b042b2b0e6803ab60e7dc3b7c0e6d82ceb0a990cdc1be706fb1ca81e3f06fa02dae0b89c1e7e070f41f2d064c01bed0ebe81bee0e5c81bf00b1981bf1064f88e03aa7003b670ecb03aa90eda03b690edd43ae60eb9c3aaa0eda83b3207e9019aa0ebbc0372e8010b1f873b7076b1dec1c250b3d81ac2d220b5983b6c1829c2b770e1e41e61076e42a3d0bfe41cff0b7dc3aac0e0ec2b730afe6eb594e81074882bf20b7fc2db00c2ff0063814a590681079e800ed8c3b710eb8c1fa0066983aeb15d9e1ea58a810aff42c6d0b1b01e780b5f02f6e282bf0182bec201936003b6f0eb8419a40eba42f215f2284003b600ec943b6e0eb801f7d0668c3ae80bc8026c1d7c0610a15f1241a400ecfc3b240edb43abe0eafc1f7c066883ae70609469419a90bee82db1062ac00ecf83b230ea803b600edb03abd0eaf83b2907dec19a10eb997b81da477306ff42cee0630b3e82bf90b4f83b640e1a5f8418aa06ad82db00ea9019a80e0cc18240b8ac2c68762073ec2bec079d027ea101932003b3f073e119b6e9d92410a6b400ecf43b690eaec3b26065f83ae3071ac206fc42dec 0x400ef903ba90ef943be60ed903b270e6bc3be70acec39b00a08429818a407f0b3f36e988641102d7f4347bd74018c8401db86319042da3003be00ec883be20efb83b600eeac1ffd0688c3b680be802882b3d0e9c83a6e0abd82d700e8f4b099c42cfe0a9061901c637e4079b81ef67f5078982c7b0e3ac186306ce02903b26076b438b50b3a82ead075f42c6e4e80a8b82e710aea81820003bbf0ee903b210ef843bed0ecf83b3f0ec883baa07ff01a220ed9c28489c1e320afc3b590ca4106b984cc029908010ed881e6b2b57fd0b9b820b1e1f842e710e3a0186007bcd7f81b350a10ec8c1ced0e2c82ce70baa81d7a0b1ad3941de00a8b82cf9003bbc0ee843afe0eef43bbe0efa83aff0eefc1ff9067fc3b64066e018ba0e19c2d790e39819370edd42dbb072c42df607bc818760c2e6e077a020b1a83bae076ec3b6e075dc18f80e1c42abb0e8f01b64003ba00efa419fe0ed8c1f429ff0b6f43a3b0b19438700edf02eb80b9d42e740b1a10a82c67003b7f0ebf03be80ee9419fd0ed881f02eb30ebd830bee020afb4386f0afbc1b320e8e83b2006d8d7bc00ebec3ba30eda82eb60e7901f6606cdc2c63078c81eb40aae1006cb82b200ebfc192c5ee0020eda42eb50e78c1f6506cd81e310aadcf06cb43aff77e003be50ee8819fa0ecfc2bea0afac1b2f0ebf800eed83b7b0ebe03ba00eee03be40ecd43b360ebe43b370ee842da607fcc19f90ecf8393d0781fedcb7649042ce20b0842cf5cb7fd6b072dff9ac1078982ab106aec4a02aed0ece01e61fe43219041afe0af9725f90ec106ca43a310ac943af7074f01eac6f90bf981b390bfa01dbd0baa83aedb97e65b042be452b06ce400eebc3b740eec03b790eec43bbd0ecb83b2f0ebc8397a0eec819f20ecdc2f6f7a30b198c0b5bc2d71243a390ab942d3f0b40b5ac3bb70b4c83bb50b39c2d3e2019ab062b5cfc18af082cbc0be903b341bf07bc01977003baf0eec03bbc0ecb83bb1067c43b360bdb8297e0a680263f6600ad003bae0eebc3bbb0eec03b7807fa819f00ecd41bc2076fc1c2a078ec1de90e5b8cec1ea40b9b03b83b6b0e6e429e70bf8c2fb30e6f01c2d0b7cc1ee30728819ec065d42c600e6983b3f070cc197c066c01cbd067842cfe065a43af4003aee0eeb43bae0eee83baf0eddc1fe9067bc3b3406e735064c4192f73b078b02dac0b5842ce5060f02c36078942fa100ba947041af6072803b3d0baa01ee1065e81b29072ec20ebc439a90b0f969c2fb00b8c03b6c060a43003bb80edd42881c750a9e418b5003bab0eedc3b74061c82c370eba029f70b3e829fa0b39400edc83baa0eed83b280eca43b7307f9419eb0ecc0392f06a0b18c1c2b7ac075ac1e3607af8382d731078dc1e28062802ce70bdf42cb20b2d02ce80ece81e390ebbc2bc29f90b3902c02cf90ea881cb8076f8197712e001fe43f8076e41c24078d41de3073b0cd42b6f2b6003ba60edac3ba70edc03ba80eed03b260eba439710eea43b710b5d8397207f8c19e90ecb82f660bd9c29760a5e1de81a029be0a98003fb2cc10b5d87d82afd0ecd02afe0eac4186c4c2c3e0b0f0036190c10b5902d6621f0b2f02d33142a02c3f0a8dc1d6700dba43043828082d3f3f4076fc3918d18d428800ee883ba40eec03b220edb41fbf067943b2a0640abfc3a340aae02d32070942d367a6078c01eb872b077a41e310788bb6bd92c10a7061e42f760b2ac2cad0eccc1e320eba02a029f20a976c003ba00ed943ba1) (cond (Nat.blt j 35) 0x10e7ec20eea08fc1e6d0e9903bb1003c230f0ec3bb80eee83c250f09c3c690e684d881e3b4ec0b4853bc00f0e03bfd0f0e43c3a0eee02875783cc523a0adc029790adac2b6e0f1912a43aea079a81e7426e083a300e89caa81b000f0dc3bfc0f0e03c210f0e43c650eed83b7a0eee03c220a1d03e49fc1eaa17806cfd4e190a810bdd16a03bba0e9d03c240ef9819b10e0d02cfd0b0f81f6c0bdc42d79069d59ac5fc1fbd5ad0acd42b7e1a40aac6cf660a81003c340efe43b760f0d43c360f1883bb30eed03b770f0dc3bff0a1c43d89f170e8b01ea70acc82c6507706cf03a3a0780e4f83bed0eee41ee232c074a529418741af0cba828042de30ada82cbc0e8fc3b7e0a4d002a614810adad9066b42e310adb01f680a130a0ede03b790c3a3d076f41f2d0acc438680ade96ec2b6fed97419043b6d06ee41e67078f400f0c83c83ab007aa421a3103b6c7f606e942b2f07ef42cb1142b260ec0ac9c00efe42cbd0668c3c21078b81dea07ca82b760addf2365d6810acec00ef1a0077a83b690acb1fcc1ba2003b6e0efd828690b2dc2c396610baf82b730add01ba10ace42b2bc8d972a042cab0c821080400f0dc3bf40a1981de2e54321904393b0e0f82b700ad916c43a3307a841fc1ba656e1c6003bec0eda43c350ee983bf20a19038250b3f0700ed653042b650c39a20edb3f9508641076f839380e0ec2b6d0ad856b83a30079f81f01ba356b103003c320a18460b0c58e43aa40e0e82b6c07eac2b310ac8c2ca407ec42e084201b8d972a0400f08c3c2f0b59039fa0b8f0383700a9722041efb07eb400f0843a2a06ea02b327650f0ac2d62003bfe0ef8c3be80f0803c2c0edf43b7e0edfc283b069843ba60e6942fbe0e69c29ef0e00e7b418262700a9d42a320abe02a3646f0eac0036ea0c1078bc1c7a07aac1e39075880372a1c107c84ea82e3a07c883a220baec4f4aa41f230e6803a2c481c714430e7b02d529c2a600bfe941c2f2c07e8818fc0ee80196f061e442f20eeb0524b0bda06003bfb0ef803be50eff43c290ede83b7b0edf03be60a0e01a3e0ee8c39a20beec39a40a7b02f43ab50ead839fc0f08c38ab46c078b41c7807aa41e37075801f203a90b8e41f2113c2a807c8839f30e7a818230e8acf0e8842eba411071c12982a3f0bfe49c72e7f5ac10e7a81fa00e5f92061df71948641063e68ee14a812ee1c3a24eafcb8a042f63083b7b0ee9c477c0a7d02f322e2066cc00ef803bf80f0903b750eddc1a390edf8397d07cdd2a41eee0ec97480400eef83bf60f0883b730edd43bbf068dc3b7c0e5ed0f81bfb0bcbc39f9a7ec95a046071eca8400efc83bb70eef03bf40f0803b710edcc1a350ede839790ea9439bfb8c654a043ae1ce012ed06fdee3b256810b8e01c77b95c64b049f000efb43bb20eedc3bef0efec3b6c0edb81a300edd439740e5d82a6a0e6f839e40e6f43aa007188ba838f7003bec0eec43bb60efb83bfa0edac3b6c0edb43bb7068bc3b740e5cc2fac0e5d429bd0ae0e7c82eabdc64219041c60dcb65290439ba0ec984804286f062c039aa0c2b660ecdc3a37077f01ef20ebd03b600a49819b50eaee9d7192c10ec9cae01bef2b40a79400eec43be90efd43b680a0901a2a0edbc396e0a90eecc3bb507fec1ffe0e7c41ebf0a0f400ef983bab0ef9c3be80efd03b660efa43bb10a08c1a290edb82fa60be9c29b60a6e02a018a60acf83b750acfc3af20ad803b74062b580ad901d42b650c3bee4370601661d8c641 (cond (Nat.blt j 36) 0x48bc2e630afa83cbb0680ecc02beb2302310a20afb019b30a89c20eac42b82cb70e8bc3bf90f18c2bf20a1d82dae0af06bc8287a0b6ec2f7207ccc19a006d06e07d843bfe0ad981bc7d02ba90e3a42bfb2780afbc4a98f01f2c0678c00f2cc3c7c0f2d03ce00f0c43cb50f0cc3c7d0a3bc5d02aaf0b594e1f30abb038e80afe83ae10efc82ef80769c50e9cc3c700e2e01d3207fa0407d801d38ed9521906e3655281069b0e803bf7142e21003cbd0f1e81f6029b9c00f2f03c790a3ac1ee00b4f08c41f2d068c41a330abf01f2e0b98c3bf906fe4029d48810f1ac3bfd07f8c1a7c6ed0aeec2b76003cae0a3a45b83a6d0f1a838b2074b01fe2005321704607ce41fa206aafb65c86410ad9c2bb80ad981a76069e54e9d4a810ee8c02e9d4c100cba740400f2d03c71068ac19240efc57d03bf60ab9db9800f29c3cb30f0903c700a38859c49c2b7c07b84188df42b7d07c901a280add01e686e507bb01f25bad743a042e3972207cd7f98c86410f1841bee0efa9aec1fb907f98306484d07ae4e06ac03bbf0ab902b600b7f0029d50c1003c6b0f28c3caf0f1b028be0b4bc3e41ead0abbc1ef90abc83aa00b6f01cbc182be80e2dc2be90ada82baf633069b41a70076d81db1731960b042b7382a731a075d798ec1075c8d752a0400f1f82eaf0b7cc1ffb0b7e1aa82df6221079ec1aa9079b82b390acf82b3b003c600eef43c650f1f43ca90eff03c660a2e04f54982abf0b8fc38790a08418f810196407ab40214c8010b9f018f30bcd439f64eb067f43a780b8d83ca23c2db30a9dc90b6f43a730bb982d240a4d42a780adc42eb50e2c01d6f2386f80adc9bf82b3707bc98c0707fe61fb656811c00f1883c7a0f2983bf90f18c28b53c2a751c3e82b6f07ad00294c84136f4e8067e818f506a901942e270b8cc3c7f302db0bad953a042b334c2d6b0adb82b650e9bc2ee20b6e41f270e2b01d6b0bac5ab8029cc84172a541a06553586c107bb01ff207bac00f0dc3c3c0f1d03ca00efc43bf30f0f428af1b35e40e2a039220e9ac74e30e9c81cef2a873a852a050ea14a813fe0f1f02b230e9f02dab0b6cf6e9086410acf83a3c00a7426043c25e654219041d9e89791e8c2abf5e65e7003c6e0f1e83c370a2a479c2e280e9e21ce98ac10b6901ce8067b800f1a83c2f0eeb03c6b0f0d03c6c0f1e03be90efa83c6d0efac3c350a29c1aa90e9a0197b594ca410a0c02d710e7943baf0efe438f207ba419360b874380402a50c81a9b943a04282e0ebe42af9082b3c1a72bc0e1f038f60adf02b7d0adf82b7f0aeb82f250ae941ef40eec41888ac2ba20bd5ef07afc1976003c670f1cc3be50f0c028a20acf01ea14b64c2b7c0f1b402a0c8410adf42b3c07bcc2ec1eba07af419b40b6a82b2a003c2d0f19428a00e8c82b3d0a9ed2d06901e7f003c620f09c3c2c0f1903c700ef843be20ef8c3c2d0a1fc4903a3a0e8c4ad02a760acf12cc1e74072fc1ef0079f8fc02ea007da03b782ef0b5987d772e4864107bc46a870ebd09941873076b42f71102aa50e0fcadccac1fe70e79420e8fc1a6b0efc43a310ef941b000f0a83c620f1b83be10f0ac4882a3d066cc2ca10bff8ab82fac743b92b05f9028270bde8ca819fb003c3e0f0a03c600eef43bbf08286f0edf43bac32e0eab03b6932a0e8f02a3b003c3d0f0883b7f0f09c3c3f0f1ac3bbc0ee803bbe0f0a03fca94dd4287007e829d6e52c10e8e89e4307da49ec00f0803c250f0f43bba0eef0aacce02a6b7710b48c1f7c4f1003c3a0fc060ec1fa9 0x400f3903ca90f2b83ce60f3c83c6506c9c3c6c0e9ac3a6d0838a613f0edac3fc00f38c3ca80f3903cad0f3943cf10f1883c630f0983aae0f3983c640f2b82c3a0a4801b260f1ac3a6a0e9b0694cac19a33300ea943aa60f1b0187a0aae4393f0aae83c3700c986604282c061c82e7f0ba802abb00ba623042a83ab60aaf02801fc4f019cf53207bcc1efd2f70c32108048843fb70e016310abe038f50e5bf0f590a810edc02eea0bfec28ef0f2a828f10a0843cee0e390a0edc5ce440ace42ff73390b099bc0f858d43fa6160107ff8eeba61c8641003c3a0a3e040799dca0efc02d50901066ead7661281003c7d0f2e83c370f0e11f1fb8ed41ffe62f0add02bf10aca82af5fe64219042b21064d2cf614a81003cb50f1e83cb70f0d05dc3ca40fcb858043c720eb8c2bfc0e9d43af10acbc1ff50abc5fa82b7007fe800f1e03bf50f2d03cb50f3843c320f0cc3cb60f1f828f00ecf48b82842be9))))))

theorem ok : empty (outer blk 37 620 38 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 620 38 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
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
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v292]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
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
