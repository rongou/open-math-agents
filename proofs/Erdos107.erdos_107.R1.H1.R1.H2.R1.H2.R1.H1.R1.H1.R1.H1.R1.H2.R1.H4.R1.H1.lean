import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1: CC8 linear-resolution certificate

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,false)],[(291,true)],[(18,true)]]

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
  (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x48c47887e654ed8ac1983b62b06a0ed8ac1a93b62b0661ed8ac10ea9838042942a4c420108721080772a1da41178a3cb82a05806906a00fed6307fb588641b73d62b0442419018c8a01bbf6dc8641a3cb72a0401ad26b00875300402dd4c011e0060985b62b0421484201006a07e47e898c9909949987ec99c9c14dc6421907f59086410601802a615011ba0a95308054e0842811ea537610a047ac79478c023a23b1a21a31a698cb75a06617192c1742a150a01a8ecb5a0402352361ed1ee23717d23923a17e1ef23b1a10fea8380458bfaa5da411e51e31e10ea8538049975b64b042a5d4e01a8c975a05d4ed8ac1fec976906a32dd6811ff72dda411aa10022a22b1e21e31e4fdcb649050eafdc9a0403b2e5011a60ec98380402252261bd1be22716d16e1bf171a8edb7a06a1fb5ac1264ed90681fed6419072d7592c1b75d64b043b2d4e010cb753807fb2dda41006cc6d07fc8806d5efecb6490772d90641a8ecb7a043b2e0e01527641a0772dd524183b752a0401f31f41ab1ac1f61f71f81ad1f9584f802d95141dcb65490459bf6d952411fd1706c1bb2bf6e6810f000eca8205e0feca88043b2a0e01dca9329046a802a60c01839642a0772a5924183a962a077258864187ec96a047bc03faa101e8fca6a043c77299524100ea964043a994e01006fc7806b84985dc5e078449c78c7904a04a45e42ac79420c842010bb0bc1e9a8edb6a046e2a5f6dac11e600e87320403a1cd010ea8738043b660e010b80e8310806a1f2dac1a87db6b0660ed0ac1983b41b042d80214c4810edca88042e81a03fe0e550a810ff541d403b2a1810eca758072a76dac1dcafb9b045e2e9d4ca411a74c3b720e01b987529043961ea59681075210806e594ca41b96521906e59506410e86538060f194a81075410807a3f6da81e8fdc6a07f6d04241c65db4b04017d16b17e17f0e41a01a11a20770ca975806e5d4ca410e87538042d431d50a0100c765405100ec736049ecfdbaa07f6d08641a95db4b061f2a568113e13b5032194e010aa0ab0ca9658076a7edac101100fec860723fb0e8100c873004016b13916c16d06fba54219041bc31d95201c7edb6a04b0620ca97480432a55201b97421904c13c07913ada9fb5b072bb6d68187ca54a044b40321cc81ecfda8a043fb1ce01004f82905803b2a62010eca74806e9d086410e87428044c61ea5528112eca9db5b04013613712507d0ee0ef13813913a13b07f0a00f00032102044ec1cc842010ef00a87650402a618410ca8628043aa18a0153a862a05cea18a8100a86220402a189010a8620804032a610100ea98404294c42010a82108072bb6e6810eca738041ac0372d8c10edb658043f828c3b660a010ed9858043b726201982b51b06e614ca41c97db6b054b95421906d95086410a76548042a1952010e1ca7db6b06e61946410e20edca38041d944201427651a07abf6e681a3c862a07f6d442410ea7428043b6d5201c86db5b069f255281fb54219042e7727ed6c1003a83ac2e42883b03b520ee0ef4d40ba0f00a55d865b71e0a8530806e594c641fb65329042ac29d50e01b987549043d6e5d4c6410f3537210a043b65d6010ec975806e59086417b65fedac1c9edb6a06172592810edc858042e02d81f81f400bb0bc0aa000003f041c81cc2f02f400002bc10bd0be0098763040261d9410710a70bd09321080402e5d8410a30054325041d950a01b9865490402a1948100a8654042a194e0100a9656042a150e01db65329042a550a010b90bb0ba00a6425042dc02a59181987b64b06616d92c10a87418041fc2a614e01007421106e61c86413b7261da41987cb6b043b724e010edc9580772d8864193cb82a04a2dd0ed8ac12c3b2e16012e572dd2812ee0b586c1cb7ed6b07fb584241001d8e3c1e01e81ed006607c443b2616013250ed8ac1853b62b042a50c2010edb858050dd84281fdb876904e428f260a81a3cb62a0660ad86c1dcb610904006a000004f04000017c106c06d0edcba80428c84201dcb620907f6d8864100db62307b3f6e681fed6209043fb28e017e8f21ca81c87ed6b04074c7c029d9501a7c865a069f259681a7edb6a0723b6da81dc9fb6b043fa9ce010ec873807abf722814005000000bc1515000006f04015084c1542761b042a1d520170036d9541db65219076d508641437652a0661ed52c10a874380401c8987db6b0721f6dac1ecfd98a043b21ca0100000003c1000001f0400001fc1000009f0400002fc100000cf0414c842010fec8580403fb210185cb64a043fa1ce0187edb6a076d94c641db642190661ed96c1537642a042a1d4e01 (cond (Nat.blt j 2) 0x4025c8441742921b061e59528117600874240403b03293e53e622406683cb62a04ed6d8b546c1065db9651904198ba84a403bd3be3ac3243753763bf3e03e13e23263271683773ad2aa22000ba98006e61d8641b98762906e61d9241db9876907ee61da4100b98730402e61d41b987329041d88420100dba950403b6e5010edb938043b6e52010edb958043fb6e60100ba8770772e1da41b9862190403b6e9010edba58049cc3b6a620100a8761047a00372d9c10a83250fec98804298d84036d8941361b62d41b044e725fb5ac13ca98dc8dccdbc7b06d49f02988f660ed4ac1ba9521904036d4841fed52190460cb654804dc0dc4dc8dce0e594a813730c874380725bb56c106c33c06306606500de0de4decdf0df46ef5950864127dc9ed65a04e920f254a810c8754804184cdc03733743622ba3753763773782bd36337932e2e02e12e22c0261d5c10ca98580403261481589acddcdfccc43fb296011a333237c3311ba2e8a5cb64a06e61c82410a874080429508201007420104036936a2b032236b36c36d36e2b20f423536f1ac26c08531080402150c010abb98421905d1b117a26106b1b31b700db42107fb50864124a84dcc7a8dc6a5fb5ac12bc2bda95b64b04021d09810c85428043cf23aa5681ba9721904b83c972a04033d33f36036117f0c97538043c96ed4b045c8d9c5a44a8da02b4033933a2a02f22a133d33e0e433f17c00ca9660462712ad1e9366ba9621904321d4e0183c962a04be03fb20e0100ccc9e8bb02f878c32994e010c9653806997b52c1ba96549061f2a5a812fa0fc87380723aa5a81c8fea6a048e4032b32e32f2e50ca8738043ea1ce01ca8ed6b06a3fb1a812e714cd85f8988cd06836d9506412fa1a5a3c652a0428f197b52c100c94c98c9cca0021d4d4133000a875404cb49d09e802663213233241622ba0ac2b310b807e802fe2ff2652b62b73203212663223232672b82ee3241612692b926a2a12ab0aa0ab0ac0ae0a983080432a60e010af1f700feca404af04bc3a02c0af4e32a0ee32830f1838422750e50f02a407d2a50fc281c002fa2612fe2ff3200a98528049d402e148412a618032e14812a12fe2ba008f40214c0010b9859530a042dc023a2f52f72f82f9082d89bc2dc2e0a849eca8c02f42f70b026c0b10bc06da8edb5a0402f02372a92f22f307b2e02e22be0075436047203b494c9f8a30a80d27927700bb8af48d4a98a9cbc0bc4bc8bcc1e4aa0af88e42a89a82b02b5e93b542a04afcaec3a83ac291906f332df592c10751f9fed6519072df596c198b754a06a6dd52810a9841804b276008421104021d0c01843b62b049d43b6e120126d26b00b8c8a4b90b98b9cac89f41f039adcb586c1b72d51b076dd486412691cbb52438752a042a610e0100843020662d95281543610b0402a8271272273dcb6519072dbb56c11e3fed510904026d26e2b92ba26f2204403590801cb6d54b04035508c100ac4ac8a809a49a8accad0ad4ad89aca845f87f09b150ed8ac10765438042fcaf4afc21d50e010ab0ac2a006506606b0edb538046a3cb52a042b72d7b52c10ab242d8a93b752a06dcb506c10b506300980984ab0ab49887ced4b506c1b52d61b048c0693b642a042b72dbb52c1076410807fb504241008e48e8a90a94a988ec7b0188019085412aded6421906a1f192c10064103047dc1fc21d042010854208041ff72dd0641427610a064edd0a81009dc9e06f88bc8c09e46fc9ec9f078032ea620123016227c1630b91e1 0x480158158558d2a15915952a50b61ce50ac1873962b042983a002e591410064213046a9da590a81014e94f52894f94fd0993d432e1ce0108731080402a1cc810efb87ed6b0484f71321039c18d82260e0b96d42b041907c9ce5906811fb014cd4d14d91ed4dd4e11f14e76e5d8a4100b9747045fc1e42ee14e50ac10c052f5304782291274a10a770052f4e64e75315325334e83fb3714e94ef06d12a0f3125436e5cca410f4b97d42b040325cc810a721080479cfb4029d09011f0361536a7cb64a052ac50ce88b9dda85b62b054dd0fd19400640075213040524525527528529063210804d992fa61d8ca4100765300441479c6ac9db9752904dc4de81b429c18c05204664b85225235242aa5253624ba0b0079302e130ed65380402594c810a9653806e4b506c152b1a500d65250432e54e0138da8dcc281c739520a041946d49dc03590841526410a04cbaea590641013d13d53dd0f13e42941b82b4707e0096217040190844116096b641a061da50ac100b9647057013bd3c13c50d93c93cd3d0cc5d4e58ac14fd875962b04d9913ad3af2b2bb6e2810e80e3b87d65b076e1d5241983d52b045cbf594864106016beb9fd6b0729fb56c1cafeb8a0570139939d3a13a4c991f92903fb29e01a3c752a071fb5968116a30cc45f4dc75ed4b068f254a815c1969f2e5681012f12fd381385388bfd1fe1f2e528187cb95a0538869f6e5086410604e3165739420a061fb59681d6542090594f50ac1326172c95ed4b0404b34b44b54b64b74b83fc37f4b9066cafed8a042f83fb6e2010fed9780428c3fb596010fca738043fae16010feb988076e14ca41135a7cb65a06e5fb5ac11620a754280432e5d601d97531907661d52414b5012912951cd29929cfb12a12a51d01ccdc0b9c01d95081076541804fc07d03b5952010c97548040150844100db65704036595c1473d9542190432e55201db95219061da54ac1843952b0439b6e58864107a00eca9104032a5cc1510e05884e45860f2e4a81382dc3f0e80e841982a5d0a01b97d54b0725b552c10cb973804aa11f440602aa0610a83108042801a061ba372ffb5a810a1010951c81b372a596412a00fedca806a32e5e811b50a873080418dce4842810119d1a11a51a91ad1b10dcaa83b419c2977194864106527aa8c654a043aa10e012620a87428050f0906b28b0118cea4fed19119519919c7b50c8cb8a94ff50b84d8c8c0321cd0100fc98404c8c320c420100fca9105c13631d063a9fed6a04ff89d68f25ca81141e9e0e300742130418f6e5c86410cb974804042743b3a043c43d3f307ba96ed5b04d8cd9068a8f1d0a81642d51b071fb59281010d10890d50d8ded0e108c010c85c14802a589010740a9210804cf0cf5224517bed54319043fb66201987d54b0403744304313e70b4b96ed5b068f258a81caeb98a04fa8042c42d3e3b92d51b0660f546c1a3cb92a072bb662813e50108cfc8ef1098dad09d0a09988849d72a7b5ac10a96548048ec19032ea0e0132d28321d0a0100ff8ffcd94edd08108508908c6a4fb8984bd432a58e010f5a96b54b048d10a4c3bf14025949413f066a5ed96c10a12b5743962b0403e733f3b13fa3fc3fd1a33e823b3ef07e07f4ea1ed52c13c03f63f800fedb4043fb6ea010feba88076ea1da4100fc4f80ea4ea8fccfd4fd8eacf848d0ef42f8032a0c810b40bc83ca92a04537207487cb64a04e3e387fed6a04f903e1d0e0100fb0cc8e90fb4fb8fbcfc05d88b85e6a5ed8ac10edba880432a5c6012a3dba9219076ea59641)) (cond (Nat.blt j 4) 0x10cb84380432e14e012fc0ed853804036a15c15403b2618162c70447800b964304289198266f1741d2e58d0063e63f6626635a76641720a01b807f018fd9816959859898b598d5f99a91b0463033e66d543762b045c16c06da172dd2816640e40680ec3fd1e96c063b63d5a2401806861f2d968106500db95507fb2d8241fecb61904b836950864162b00b96030610ad86c1732fb5968117c2402a1518187cb54a042a1082014f71f7742960b04062d62e62f6305765fd2ad2c3a47ad8983a88d47d7f6e5da410b6185009875104582e5f596c1007542004acc062a62b5f81f75fb3290bd57c0189d8a18a95c21725d2810ec8538049648b85d64b04f98062362462662762856c62906020c918cd4ec4dc5f41936e5d0641b97d64b0418d8c14dd042813e2db6410904cb97fd6b048c7b3ee62815e9017f57f97fd5918857b04c51d97c4b53d875964b047985421904a93d9508641a8ed65a04a8c4bd5b01e85fa1f255281db9f65b05788a017e17e57e90e11985b85b04e7b2ff5ac1b95d64b04ed4053a5f65f74350065423050a7f6e59241fec9649061f2596815b55ba167ecfdb8a0449405ec5ed5352690a726c017ad7b17b54cd7bd7c14d17c47fc7dc4ec5836e1d8a411622381641740fe0f87538043f918d6f822e11370b3014bd684dcc7cd18510179d7a14b96817a94bd7b0dc81f832a18e012be3fa2613e4ca7ed6b05f009874104416e2320670f5876a94b06ea508641017857894a15e97914a57957994a8db12b579c1b49e870f513bdb97649054dd906815eedb96419057ae1ea59281a97b64b046ed18805225745bd5be5235bf5e036600ba96704ff511bb1f23f4060dba964906ea7b5ac11b73f01e6ba642190451771e91f1087310a098405bb4652021d4c201539210a0405b35b44fa56c5b64fb5b75b833e5b93f64692a047657627e0e8875a64b050b0623c0ec42343b0eddba9549071fae56810ca9538076e54ca41013d15996c0ce03baea7596c1435468542961b0405aa5ab5ad5ae5af3eda87b64b056d8f84227656c274702f95f908c05ab5ac5ad3eb2741351b926f1472652640169d6a56a93bd6ad6b15dd6b4fa818cf0cb9718045b848091301ae0ba22d0ca7538055a09c89c44c86d8036e4941243b6e9e011bba83b42b048f88fc9a4ee96bcec69d6d92c15021d50a012f357122a543962b048a84948ac49805a15a30631ec007642404057c4e353557e57f5a05a132756c3bf1a43b622317bdba9619054fa10a586c126723a1ac32d1b41b6015e55e93814c95ed3855f55f9388c915a55fd198ef0036e5d41db97619041981ac79448610e58ac1853962b044c8d9041761ad3afdba9769045cc32a5ce01015c95d15d55d95dd588584ed6ea10864123132413823523e5341733b6dd0864157da85b74b04dfaa1ed96c11fb00c87540550dd86c10c8543804056a52252356e56f5243ad00cba80044ba8762904d98ecf2a3b5ec11b54ea26d2f53340159959d5a15a52b95a95ad2bd4d9484400876450448d4f801d9088112a243b85b04b02f04ac4f04a5494056456698742190402e1d0c1 (cond (Nat.blt j 5) 0x101d85aa1be5be9d95d993b16901b45b8f996b1cd96c4f9cbd8df18997b407616a76f97626a87654ebdb9654904019509c156d109cc7c56dd6e0032ea10133e0ac3752250ec0e7089dc5a83d04943cdca406a36f57607614e757f1b12730e41702e37282a301cedcf1a89bcdbd1cf5cf9a8dcfdd81a91bd5cad89dd855f9a9c290032e9c8100ca87107fb29da4100ba87107fb21da415fb3ac5c29c32e6160153a1e13ee131309a4abc6fb6dd4c6410cb7548043e044f5133839742a04be078cbe43e1a9949d68959f72a5da411c073073173373473567957313dca7fd6b055e88a2a5f2dac10fca838060e9d0a8183a972a04bc4bc806e272d72e72f5f756d52e1d5e94ff729cca4156300a7530042b83b294e010ab83a542a04ee7297592c11324e701c91c9dca1ca559d5bcaec4c46b402e5d5c14e500d6545044c03e55ce0e5d4a816f246301c81c85ae1ae5c89c8d9a1c91c959a5ae9bc1c9958daeff72e5a410ae00cb963041b372e58641dcb9769043b2e8e0106a5250ecb84805a819f60ee5ca81171a87b62b050d5a992992ac3d3725c864164ef4b5681780097547045d8f75100fdb650403f6e541712db2e7592c142883b942a053ec03b2dd01fd94219052f41bf1d7652c1eafdc7a0406a56a66f06f16f26a76a86be377163752961b072e7596c1a8b954a068edd4a812a64204f201a81a85badbb1bb5a89a8c5a0025d51410ea753804d3821d0820100642050433f94ed252c539babf6de8101b89b97fb5902414a34bfea7fd6b052b406776786e16e26e36e46796af6e567a1f34b2a8b975a042e5d52015fd0ecb75804287b27f5ac162f47d0b63f0742961b068edd0a81019c19c5881af1af59c93ec032e9d810edca7804032a1d4106014032ea58106300cb9650480ecba88058d539d18006b16b25f866a6b56b65fa43c6b70ecb9880590c7908a802ea5dc1525522114ed4d44f006ae5f56676b14394b237912a00c87630522bc1332ae2bfb2a5a4108cd84884855a005f26636646ae6af6b04365784ee4fc12c36a0f62e573ca92a043b71ce010d1ac2dbb1ff5ac1207031d7592c14a817b3f6de81017ada9daa1aa539d5a403b29d010ec753804612375cb64a05d72e52810ad1e846283a942a072a7592c101a81a85a893819b8c9c3cc42231489005e367e67f6a06a14bf0fa5280fc5614b10fddca9619059b0c943c72a7596c122083a952a0488006786795bf63167a67b5e067c67d5e142367e201b7f6ea5a411f10f51ab0f30f70f807f0ed0a21fd019d99dd8bd9e56f99e99ed6fd9f158d2e52c1cea58a812764aa0cba73804a8c03b2e9014fffecb96907f6e586410661eb1a50ed0f10f20790e707c1f7019c16dd8a16e19d19d52cd2a120a10b3feb9649051d920d9fd2e92fc24fb5344a44a84a9019b96d589d9c99ccfe52c42d89f52a09bc066e5b46266723f81a24e7662558e403b261010a007b1a31a6103fd397b3eea281ba9fd6b040361133261565019a19a59ad9b4ad83ac5e61dae52c11af0199999d9a16b99a99ad6bd8d94c99b12a4025d88c10f00f1 0x100c986105ed99ad2e68ee5ca813cbe83ae1ce01a3b872a0402e1cc8100dcb85061ca586c10ecb73805ea4fc8c8de9e9edd0a814695605edeb8fd6b07b23f5ac116f00feba405fd1ed1fcf21ff5ac12b30fc853804d0624b067738aa3b952a0400609018257bc7bd060981827060a018297be7f4060a999defd1e803b2e10162d7a97ef7b11ff38a3382293d9f4553a1397d125fc1ea0c7ee7fc22d2a527973ea3b542a069fb59681a7ecb5a0568988407b77b806089d9c182306091ee59892a4ce59c32e7f5ac1164dcb954907abf2e28183b952a05f98301ffc182a4fb13c73212473801fe9ff8cb87fd9ccdcb72548641a7ec95a0407f77e57ae7af7f87f97b07e63743754347e93783b47ef00b875304eec4f1de83fc3b25d2010ecb748044e54a8cb407f27f37e17aa7ab7f47f573a7f67f773b73c7ac7e26be7f863573e0a300fecb5057d868028c2902f4ae49f09f7fae1da414a91ae00edb860403ae600135dc57d42ac6e47ec6c002e594c100b76130402e584c16234715ad24336936a4290a9754804db0ea0c904c4784ec807eb7ed7ee7b97ef0e868bfc7f5b95ed479469037f91e22fd1af36376e1e90a974380407e877f7eb7ec62a00987530721f596c11bc63c37637237e32e4b586c176e01f8df91f95f99f9dfa1cb1ecdfa5dd46e0be4cf4eadafcbdcfadfcdef07a50847bc7ac8e47b8da407e27e37e47e572a7e67e772b7b27e8625542911a05cdc8dfbc32d90e01a8cb64a057bc01950dc10a8430806a32d96813d5fff594c64125dbbf6e5824116b1b02f136c3353a36b7739610a04bb8f88cc4acff6d842417e97b2874b61b046f829d042011e30a7541805506582c11bd33b1e001ed1ed449876109076e1d86414f91e67261ae7bb0021e577d1ad1797ba1aa006b4b9c6a406f75652ea16a16701df5ec1ec5bd9ec9ecddf97c4cb5bf10cccc1e89e8de91e950d1e9c1a45fd5421906e5bf56c1ecbfd5b046bc5f1ddc07ad6f27ae7af5edb96d54b06e1f552c15e01bc7b57743bb01e9dbb9cfdd81bbdeadeb1d857a802a1d8c1103168dcb9649046d84e03d98c56b19a97c17d56e96f96fc07a77a87a95e75bc1dec407a36ea73b73c6eb73d00a98320432e60e0100b983204e844bd6a802ea1cc13f501df9dfddb5cd9cdde81e85b99e89e8db9dce1db9785f2fc2fd00b654004025950012fe303b2e9e010ea0ecb648043ac3b2d52010636fc07ddcb9659041f772d486413ed3fd0bb00b6523056801f42acb2295a34b33330fa84380421d4820157da87fd6b07f59482414a901dc5dc9ca9dcddd1ae5dd5dd9ae9aedd856d1cb1af402e618415750fffecb86905d0cb984804bd07e4bd44ac836f37d0edba38046284e05eaa2d95281a3b652a044e5d4ad86c10ca842804a8c1a4c8058007686b076c76d5ab3ed5b373d57d3ee5f40c06af76b76c5aa5a10ef1c33ec19cf3f6e596413ec01ab1bf5bf9d9dda5da93c1bfd6a1ba3fb2d96414f200b965104decfa46e09f407626a96fa6fb7667674ed5a53e75ad7375b23e82f737d6275ee))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x418e57ad52d3a10680018bf0638018ae060981877061e018e10638818e466a061e5b52e06652f53053206306753717353833d4f700b9871054914954994a14e14d14b1c814e8a43c43d6307c3a1d52010087542050f82a615201b98521904021d498166c094f819818ad0018b8062e5ffc1870061c418ba0608018bc062f41821061c818a86fb06090183b66566666906666c7e329acc183709af45d4a8c6997f85bd7f17ec0062dc18a67fe061bc1870062e418ba062ec18bc061c418a7061c86f97d17ed7f5880185f91ac07fda91ad5b819b818d50f58ac10018b5062d9ff0186d061b818b7062e1ff418ba061bc18a5541983a491345ba6660637b06697207e0060e19959a076b0060d06336628062994fcaf589831bc13d5f2dcbf65b057e1ab57b1a857adaf40062cc18b47fa062d5fedff018a37ff6b827eecbf65b04682632d52811685f55f40018b3062d018b57fb062898e97900062bc18b0062cc18b47f8061a9aa5a8c9e91d25cad86c10018ad062b9fd018650619818af062c018b1062c9fd81867061f5bc1be98eb72d08641061a4182f061adce0182c6f7060e03b2612010ec965805dbdeadafd5945f6a72d96816e417f2316e3a96cb4b05b8018b506088c800215098156766663a0b01b10ec954805f98ca19d97e400629418a6060f4183e7ed062a9fbc183f136102188420123ddcb862904dac00628818a31470018a106289fa0183a0628c18a662c4f04f14f41494f94fa2ff4e84eb062bd3ed3bdb8d20018a006284186f7e7060e418a20628d8ac01d951013fe7ed5f132242198762190434ed4ee4f10edb9780450d3d53d8bed39dafd3dc07e4790980061ec187c061a9f881833060d0187d061f8187f062818981835061ad1a9af818364ea00dcb93043b6e620112d4b10629c186d061b8186f061c018710e874380457fb135fdcb659057818918959c5e918a19c86fdfd99c1991a82a1fb56c1cb7d54b0519c0061d01875060b01878061e5addfd1afddd424f50c46af060cdac007ba061d43c95e1aa1db80061d818776b54f3fdb521905bf44c1a99aac0061c018717b77ba7bf6a16fc73567e00186f061c0183e0609c18717b7061cc18747b8060fdac9ee9eed4567060f5adffb2a1a417bb7bc5a2399cffb2d52411661f2d6c13a1061e9db5b999f41861060ac3b258a01666dc96549053c00061a4186a7b0060841822061ac186c061b4186e0608c1839735061bcd9cda0187956a262369061e15a002a61581061d5f91ef9f85098186100a8742050b402a5d1817e400a8724054ea1ca810a8720805cf5cf001d880017ed7e17e27e47e57e97e70018627a87f97fa0619418667fb0619df9ea3b2da817e36707ee061b9ef0187053f00183f06181fddfe018627a70618c18647f97fa00dcb970529c036e59417bc0b700a9871042ea1ce015330da873805a88c90fc879c600987370402e60d010b80b963300b9730047984e84ec2cd9845f4c13d4ad20b879642a04ff0cb57e0c56b001835060d9fb5fb8183877d060e4183a77e77f7ef060ed9e1fc039819003b2e88113a1a51361371a21380b00bd139 (cond (Nat.blt j 8) 0x100edb84053843b61ce0106298196b5a65c24345245724be5b2066e844bf2418240019aa0658819ab066b819790e50e35ed13148f9a61d0ca41007430204606085d9825484201875b62b06a1758ac1b95d62b0419b3062ed2adda4fc0192d1e00019a3064ec19a40669819a7066a02f82f17984a8a5334fc53b4b64a81bf066c8192c4b76e90c97a27214ad0a75208052a93954a00064e419a20668c19a40669419a67e30bc0ba5e4128875d64b0418ba4e33f23ad009543005fbc32e50e01542610b05391394000ed64505de9be5be00065e4197a064c8197b065f4197e06389ef02d42cd6f4484ee8dc0de49e5de5e900064c4197a065f419680b40b25bc120065c402a1d10157f1ba53f064a2e5f58ac10648002a5c9011b2566001963064b41976065902c02b96e03f13ca1f5952811aa065b0da95ed4ec0065cc1961064a8192b065d018ba065dc192c065882b82b16d83e829ffb594a416a7fed6549041dc1d94860106598187b07654080418bc1a70659dae7fb55024106d4fc5ab0edb838047d41f47b53f55954940065ac196c064e8192306490196d062cc196f065c01925062d82cc842015200fedb38043fb6d6010fedb78052dd5d0036e1c411b506c06406326a1e21efdcb932905300b9830043f2e0e0174599fb3d982a0403660c8100d873704800d765004035d4d41065b91cd1d9ee1f7a1e594a81062ac3e48f3b5950641060d9ef20a590681fd64109040063c8193c064f4193e064fd1c01981969064b0032e15012f60659c192a0cb542804f8dae6d7661281472a3592c13bc194ea10a81001933064d018ec064d41936064dc19380648c193977676b5b96b5b87d64b053c13e04983bd0ea1ca810cba5380432e90e01ba5d64b076e90864100a54260429484201305f032e14a010fcb8580614a586c1cbfed9a06eb661681ed98769040064901925063cc18bd06498186c064a01929064a9089d9d08c181e5680ac1f01a43b02e244c424064d10e5df85116a818721e60018bc061adf7559f2e7b5ac14b51c0063c019230649018f123b5948641ed542190418f6178063e00063f818ff063b418b70648019210619819220648c1868063b93b419243fc7611af3fd7da61588298388032e194126b3e51e90fcb988045f06bcea0ae8a46c16bdb876490452003b59541ed6532904fe432d94e01064a10b5dc818ed063bd5f818f11ba17166a4ea0018f7063e018af062c018f9060fc18fb063f018600618418b13f573a613454ec1fc2e8c0bb34187638036618415731403b619413e05754721b757b32b0018f7063e018f9063e90ac59419246760648c0063cc18f4062b018f5063d8183b063dc18f8060f1cd818ae3cd53707b202dc700ed96507fb658641fed965907fb6592416a60097613055d1c9818ac3f5670062884fc18af4240018ed063b818a50629818ef060d418f1063c81836060dc18a73eb7303891d4c41d42c0036e58c10b0db9632904186a00dc9670559c36a156a4671ac0098653055bcbf800628418ea060c018ec063b5cac18a3103fb2ea0152b06f0ab0629660f58ac1061e938c18a70018e506398182c061f4187e0639c182d063a8182f670061fc600fedc4041814cd4d14d54d94dc1a01b14f14f4d887b987609054a54a94ad4b54f54e54c54e9eb94f8572572b07500b962304187f0619418a10618aa3b25a817e26fc0018e10638818e4 0x46e86e1b8863621fcdcb962905ab0021d88c11f9080069ec1a7c068cc1a34069f41a7e0678c1a7f06a8019e5068d4196706a841a3613232c1bc1b71b56bf26026177326256500a8734058c909d8b05f419fd07b56200cb9840772e18641dcb8649072e3b5ac137a2f22ff008761304021d90c1503fb70e0112b6a0181aa346c06a89fd41941b899c9908c0e16416d3d0a5b872a045bbf990864116716cd85e64b045a6cf614a81001a6e069bc1a3d0689c1a70066d81a72069cc19b8068f81a2918bfd05a3474063a059c516f069944c9723fa8b872a05aac80659cdb04c859f2e3f5ac1063b05a04cf0f660a81131001a6a069ac1a220688c19b2069b81a6f066d01a240689430c842012fa370f594a813a9ee14a810fcba38054f72e3f9ac1cbfed8a048e01cf61f996c1c3d872a0400698819f9067e81a63069941a66067ec1a310699c19fc0f87f8cb3d62b05000987550661d4ca41573464337062e04bc4dc6cb8d65b0402ea1441a3b852a050ea14a812ee12c100068e81a28068ec1a290e90ea068c19dc2e1d0e01001a38067c01a3a173171987d65b06eb595281ba7d65b04c5ad4aa43cbad954a07b67d96c1001a31068c81978067a419ea068cc1a34068d41a36065e819eb0688418fd068dc19ec16d16b0b87548041a604293f5564068fdecb2e3592c12888c8807b0e00cba300432e8c2012e10fe0649bfb65da4100d98710419ec00a5302043f72fb662814dfbdc985d64b0419b25419a4853d61b0400689c1a29068ac19a34fd0b87418069ee10a810098745052a80066ec1a24068981a27068a019bd1f31bf2b60f3bad975a040068801a21066e019b9068881968068901a25065a4196a066e93f8186316113c13a6641a81e31351e4136065fc4dc0365d84167c6750b50c4b803b5d9410fd67e2ea12327e2b157b2e01364b56a40019fd067f819b5066d819ff068801965068841a220659819b7067b41a23065a019b81391376611a513200fed6505ecee4f58ac10aa00d9653041b8bf89d8bfccc04b4025d90c11c2d82b8036e1cc106a52f125fed8769046cc1a27067a8ed418f106898ef214f58ac17780e5067067bc2950c2012019a6caed85a04197e066d4197c7a90019ab066b019f5067d819f7067e019ad0678c1836066b99e44b8182b7753217bf99486411c192e0f58ac15282620621ad0cb83080419e30e7063aa0e5842813b40e8065e432950e01065db2b6616817a2063e000669019a5067b819ef067c019f10669819bc060bc19a71281266300a172a065f14887c8bec02e6108172800b985205bc019ab4710e3066d68f210a81290982e5d0a01a8b974a042e5d0e0100b974005400c8744056a889c19750edb74804ef321f996c1065b07b9abdc89be60f2dca810019e1065e019790678819e30679019e5065e819b00608c197b5e8327066e5087b954a05bd11850d5de60ed50a817bf73314f9018f90754208069fb6d681429610a05cd819650019bc066f819bf0678019ea6bb0a8752805eb02a1482014b4194a5842816f7065840065b8196f066e019b9066e819bb065c019bc7f9065c43c819a7060c1dd42b12008542405200a54240419e47a70edb7580440680658d3a4196185b974a041973063a8be5de018f083b742a04193b6e66f176b001969066cc19b4066d419b6b87d62b041f85b15b4280bda96e5d2810019ad0659819af066c419b2065f419b37f00e90e75f127922d260439633438087f02cc2a80066b019ad0659419ae066c019b1063d4197c066c819670ed0e80e65f0134)) (cond (Nat.blt j 10) 0x106cf01b3d06bc81b3e06894197b06bcc2a1d9deb418e64615b07b03ec7b1a73b62b0418018ea326a3b942a043b69ce0100da87305ca59468113d061a51a4cbc606c969d7592c1102e5d4e0147400b97520418fa17e101ae006af85fc1a6806a477063d818e447806ae81a3b061941870063a8006cc41b3306cd01b3506ba89ad98d1916ad19c1931064b01c818fc060d4006cb81ae606b9c1b3006cc41b3206ccc1ae806bf81ae907e5af4725a44634653bb061c51985e186eb061941ab806388192b061b81a39063a0006cbc1b3006cc41b3206bf41b3306ba09a41f53c81aff064bd1951891c018f752a0cb8518053a802148441136538742a051c45f44f5f804dc5c01aeb06ad018bf06ac8006ca41b2a069c01ae206cac1b2c06cb41b2e065b01ae4079062ac192906584bd0ea018bc72a729641a05cdcbdcef0006c9c1b2806bd81abf06b801b2906ca81a6f06cac1b2c069c01ae106bdc1b2d065a898c985dacabcba88f01aa67a40773f33a73ba5b32205b25ae26f062e85062a41927064fd3a8025d91c123837e4b97f127173e061e2ea1d92411b61ab1ad6bc1d5fa5cb506c17f148006bc81abc06c941b26069ac1b2706ca0196623f23d7672ab2382e707300db6430471e422922300d654704183700d754305e981a2c068b5eb48c4186b3ef5200cb972804025c84c1972d51b05bdcb6aa7ea001a6306ad41afe06bfc1a6406c801b210629c193f2382367602a42e000db65305057c7a85716a100db95305a842062a1289cc95bc006be41ab206bec1afc06bf41afe06798193c23523373d2a10696fa7287710eda8380480ca84380432a0c2017273aba8d754a0449df893f41a7f0e4752d61b0723b65e813f3973d62b053a5a8c006bc41a3806aa41aaa06bcc1af506bd8193406ab08b48adcd49e418418a56a8067f15e93a13c5bb4fc4f82dd758ac1a8b754a0402a109014e000a98260418756be069dcca8006bb01aed06a941aee06bbc1af006bc41a3506af01af2064bc8a0899cc09d1c4b106af8193d4fa5f40cb95280654f58ac1009521304d569257f418bc66313700db973045cd3a02f4edd5e47720061d840ca853805be15e5ed15f723b65681001ae5069f41a7e06b9c1ae906ba81aa02211ff72926d541879a8cb95a0419ef067f1b814e584281320069b4006b881ae3068a41a7b06b981ae7068ac186d064955bdbc4ee1b8c0069e81ae306b941ae6064907f47edc949a4025d4c8153c4b73f56776418032dd4a01063d018e1caedb7a040068901a7606afc1ae006b841ae2061a01ae3066a819201f91f772126500dba9104c00ba875050b432e9ca014670cba758054ddae98cdcaa58681a73d62b05d4e98ac1ba9d64b04fabfb6a5a4177f436c8eda7a057ede810d20f1d4a81001ab106ac819f8069a81ab306ad019f906ad41ab6067e8183c06a853e01ab7063d07c87b47adbd48e5af45ad885af98994f9457946a4e863bdba62190564636bb6bf6b10cba8480432ea16010fcba8804cb0e8c18e700a98420610e98ac1853a62b0418e24f36e5530531467468060b1cc129c5e4891da81869060f46ad9c53fd7850cbae5486410c032e5d0162262e5bc52a062b1fec18aa001a6006aa419ef06aac1aac069dc1aad063a86872e7f9ac1ed9721907b65486410b3b8d975a06e36552815b63b752483a752a05fd2e9f996c106288032e9d010628c0069f81a7f068d81a37067981aa3067a01a3832f (cond (Nat.blt j 11) 0x41bb006bd81bb206ecc1af706da1ab0bbcba8ba1fc8cd8dc4b8cdc8b901b2d2e5060acaf4ab4182e2b342e72b001b7c06d981baf06ec01af506ec41bb2067c01b682e92e77f13352e20fd0638cad01ab906ae818f8090b4183347c2be5ad37c7640b17be0bb061e8006eb01bad06d901b6506bd01bb006ec41af506d981b674354b107a37b001bab06eb01af206d901bad06eb81af306ebc1bb006bd01af5064d81b7b5f2067b8bb0b9cb95fbcccc3c03ed1bdeb03f43fdf8d9cd0a819e512063853e0fc7e60f86320678d6c4b8c1831286c01962064b48ec6e83dd8805e14b419832e9d20100a974205d0e98ac14ef0928d7f81a71061a0182f4e4064ec79c7b8194187506cc81bc1c0006d801ba906eac1bac06ddc1bad2e82e3543a62b049e431d50e0127687cba5a041981a65c7eda5a041a66001ba206e8c1b3a06cec1ba406ba81ba606e9c1aeb06cf1a80b8c92be2bc7e632a3652b73662b806c84ae4691ffc3c8ac4694a8418226ff5bc001ba10087657044001b7f06e801b3806e841ba206b9c1ba42bb2b97e33277296ad7ed009421305abc006df41b7e06cd81ba206b98af94e42588420112209990ff9180006dec1b7c06ccc1b3406df41ae306dfc1ba006b901b35679066f8af0021d8dc12b62b47be32233d2af33e2b006be4ac45f1fdc3a9fc022a917d2797fa46627f3fa42d6f743c5b406080006de41b7a06b801b3106cc81b7b06df01ae106df41b7e06b88192406ccc1b7f06b90ad4acdef4c84ab8cf42f8036a59c10e8064bc036988c106cd6a4f58ac1341b67064d47c49b07887d078c247b22146267e0b56227ae6700b006ab82c978c006af01b2d06cb81b7706af41b7906de8192006cbc1b7b2b12af7b938206d3f152846172c7ad62166f0af001b2d06dd81b7706af01b7806de41b7a066dcac0ab9ee0bf0ce03901cc406bf827750e77ac1c84bb2654695570b20bc5e00bf001b7306cac1b2c06dd41b7606ddc1b7806cb41b797a25eb11fb07992e81a92bd4c42b46e5caa16e50a814a0001b7106ca41b2a06dcc1b7406dd41b7606cac1b7706cb037a047a5e9a85b64b05091fa419231e34b70674b80aa064fc18a506490196d069ec18b0064a8006ad81b2806dc41b7206dcc1b74063e81b75068f019b22ab2a97b32f70b40bf7700e27a7066a616a5d281ba5d62b042e92d08f918904fa0b50b70b8060e16e42ed4e88428106dcd485cba2a04006da81b6b06ac41b2206c8c1b6c06ac81b6e06dbc1ab3063d41b2406dc019ad2a62a47ae2f232e0af0ba00532100418cf94fc91b802ea5cc106006747645da42ede80f9c19a200a9852042f9fb42d09814947dcabd6f018fa4ef15fd12ad1f0fd039c6c44d01af10cba718042b69cb586c100a7211042c8c060c4b001afc06d941b6606d9c1b6806ccc1b69068c019a627f0b352806cd50f88d832e9460123300a52110402a54c01a53d62b0434a6434ba7d64b053ac2982a02a418295aa0ac07c060ac1ae8146001af606d841b62066809e42b4dd86b17cc2150c201c8eda5a041aec060a01ae583cba2a06e8b586c1001b3806bc01af106ce81b3b 0x1001bed06fb81bbc06cd01ba506e981bef06fc01b3506fc41bf2065e01ba706ef41a3032e329327060c4dd4c88ec44c84f594f12fd285d51b528003b6a5416b45a536f7761726775c19a306ea9500d96430534419790f4197ad2e81af80648578874eb76aa8d654a051bee7595281527610a05da90addb89b1dbd0e548281001be606f9c1b7e06dfc1be806cb81ba006ed8c9cc88c80182a36e3aa493a85b9ab95fcda5dc05b0f0e5398f9eb8d7ee061b4006f941be606df41b7e06f9c1be806cb41be906fa81b7f06ed41a283263212ff060a4db44d514e9db96109045b11911ddab15f4d9ddb85a99bcf065ecd30a66d5bb5e44e44b30f5065b09065e03b7296010c1bb50975438043d01929425001b7906de81be306f901b2906f941be606dec1be706890c88bf4bec18253693a42f62f8353952b45a5185aa55e9dad9b4a00dc643041a31061d819665eea5cb94a06a17192c16e672606bd94e508281001bbc06ef41b7406dd41bbe06efc1b2406f801be106dd81bac06f88bf4be0bd818203643a0213812a05911bda915d4cfdd985899a199c50bb12ea1d86410e50f50ed06c06eb41961001bba06eec1b7206dcc1bbc06c881bbe06efc1b7406a9c19fd2fb2f62f47fe3622ef37e12a192f8ba8589a895cccf5d905805065c41b7808196877176b7eb0e90629c3a0006c801b7106dc81bbb06c841bbd06ef8196406dcc19fc2fa2f52f37fd361152f4585a855c9d8dee9fc419f363f001bb806ee41b7006dc41bba06eec1b2006ef01bbd06dc819fb2f92f42f27fc360128112f2e5b506c113f43767f57033a76113d08193923d067bc2cd5a9fbc006ed81bb706db81b6f06ee01afe06ee81bbb06c801b70067e4bdcbc8bc1fe8cf824ba4a22bb13e43646967e251e0bb8183c54006ed41bb606e901afc06db81bb706ee01afd06ee41bba06bf81ba5067e0bd8bc4bbdfe4cf4de4ba17571684ed51776ea00a8753041a2e29f8c2c199d1a02e81ba906eac18f0063e18ec608acc7434476060e8006e881b6b06db01bb506ed81afb06edc1bb806db419f606db8bbcbb5fdccec48c1935264239009642005cc4035504c107c429cb9d54b0419e8430001b6806ec41af706ecc1bb4067c8bacba5fcccdcdcc3fc2b92b989c186f060d819620819660c1b6d064f4006eb81baf06d981b67))))

set_option maxHeartbeats 2000000 in
theorem ok : empty (outer blk 12 620 13 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 12 620 13 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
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
    · have hx := x10.1
      revert hx
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · have hx := x10.2
      revert hx
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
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
