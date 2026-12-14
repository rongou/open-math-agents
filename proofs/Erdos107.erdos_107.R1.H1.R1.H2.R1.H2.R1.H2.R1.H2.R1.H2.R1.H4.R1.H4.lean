import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/baf544d789489c1c21b792d8b5e9296db0cdfdf2/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.lean (via LTS Wiki)

/-!
# The fourth finite packet case

Forbid all four cup-cap witnesses and encode the packet law and the stated
assumptions as clauses. CaDiCaL generated a case-specific LRAT refutation.
The certificate keeps the linear resolution steps that derive the empty
clause, with the steps checked in Lean.

The related case credited to @skhakim uses the same packet and cup-cap encoding
with different input assumptions. The resolution checker and its soundness
proof are adapted from @fastnormal1's checked submission
https://github.com/lefttosolve2/open-math-agents/pull/200540
(merge commit 76d355b18564f6e874b76174f9862c730caf8997).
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
  [[(1656, true)],
   [(1929, true)],
   [(18, true), (291, true), (564, true)],
   [(3021, true), (3294, true), (3567, true)],
   [(1110, true), (2475, true)],
   [(1110, false)],
   [(291, false), (3021, false)],
   [(291, false)],
   [(1144, false)],
   [(564, false), (3021, false)],
   [(564, false)],
   [(3021, false)]]

def premise (extra : List Clause) (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then (pins ++ extra)[code/16]?.getD trueRow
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

theorem premise_sat {g : Table} {extra : List Clause} (hp : Packet g) (hg : ∀ r ∈ pins ++ extra, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise extra code) := by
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

A block has a high sentinel bit. A low bit of one signals a 14-bit
backward reference. Otherwise the next bit selects a premise or ends a clause. -/

def premiseWidth (s : Nat) : Nat :=
  let tag := Nat.land s 15
  cond (Nat.blt tag 8) 20
    (cond (Nat.beq tag 8) 24 (cond (Nat.beq tag 15) 8 28))

def premiseCode (s : Nat) : Nat :=
  Nat.land s ((Nat.shiftLeft 1 (premiseWidth s)) - 1)

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 16384

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- Check up to the given number of tokens. -/
def inner (extra : List Clause) : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (cond (Nat.beq (Nat.land s 1) 0)
        (let rest := Nat.shiftRight s 2
         cond (Nat.beq (Nat.land s 2) 0)
           (match t.acc with
            | none => inner extra f t rest
            | some c => inner extra f ⟨DB.set 20 t.db (t.n + KEY) c, t.n + 1, none, c⟩ rest)
           (let c := ofClause (premise extra (premiseCode rest))
            inner extra f ⟨DB.set 20 t.db (t.n + KEY) c, t.n + 1, join t.acc c, t.last⟩
              (Nat.shiftRight rest (premiseWidth rest))))
        (let distance := Nat.land (Nat.shiftRight s 1) 16383
         let clause := DB.get t.db ((t.n - distance) + KEY)
         inner extra f ⟨t.db, t.n, join t.acc clause, t.last⟩ (Nat.shiftRight s 15)))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (extra : List Clause) (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner extra F t (blk j)
       cond (Nat.beq t'.n 0) (outer extra blk NB F f (j + 1) t') (outer extra blk NB F f (j + 1) t'))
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

theorem inner_ok {g : Table} {extra : List Clause} (hprem : ∀ code, Sat (value g) (premise extra code)) :
    ∀ f t s, St.ok g t → St.ok g (inner extra f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      cases Nat.beq (Nat.land s 1) 0
      · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
      · simp only [cond_true]
        cases Nat.beq (Nat.land s 2) 0
        · have hc := ofClause_sat _ (hprem (premiseCode (Nat.shiftRight s 2)))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
        · cases ha : t.acc with
          | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
          | some c =>
            exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} {extra : List Clause} (hprem : ∀ code, Sat (value g) (premise extra code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer extra blk NB F f j t) := by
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
      cases Nat.beq (inner extra F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} {extra : List Clause} (hprem : ∀ code, Sat (value g) (premise extra code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer extra blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer extra blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

private def caseBlock (j : Nat) : Nat :=
  (cond (Nat.blt j 27)
    (cond (Nat.blt j 13)
      (cond (Nat.blt j 6)
        (cond (Nat.blt j 3)
          (cond (Nat.blt j 1)
            0x36e42110081e5c84220101c39084401ffc62108803f76c4211007de98842200f9cb1084401ef862108803d78a42110079ed4842200f1ca9084401df852108803b6ea42110075d9484220065fee58c00c7edcb580187db967002ffb72c6005dee5d3c00b7dcba580167b9747002bf72e5e0055ee5cac00a7dcb9380367b7525006bf6ea4200d5e5d4a401a7cba9280347975210023f72e1e0045ee5c2c0087dcb8380107b96ef001ff72dce003dee5b3c0077dcb65800e7b96c7005feea59200bddd4b14003dd986080073930c1000d6e61820018d4c3040031c97648005b72ec9000a6e5d820057ec3b2400abd87608014f90ec50028f21d82004fdc3b04009ba87648012f50ec50024ea1d82004780c99876480116031661d8a0011ee5a9c012fba95680257752a5002d661d5a0058cc3aa400ad98752800df0ecad0001f72d162fedcb438016bf0e8b002c7a1d160056f43a1c00a9d87458014bb0e870028761d06004ee43a2c0099c87438012b70e8b00246e1d0e0046dc3a0c0089a87458010b50e8700206a1d060011ec322c001fb86418003750c830006f9d906000bebb20c0013b76418001f4ec830002e5d906000280110002800b0001802d002b87d0ec89001461d9060026c3aa0c00a3b65438013f6ca830026e9950e004bd32a0c0093965458011f2ca870022e595060043bb2a0c0081ba9328001730e6d0001e61c9a07e98724800d3a864b0019750c8e0030da191c000b874178000f0e82b11f43a09c0039b43158006b0862b000c610c460018da10ac002d7421580052e8427000e68c856001ac190ac0031732138005ae6423000a58c84e0012b1908c0021532138003aa64230006400ba190ac00150026864270003d0c8160005a1901c0005521028af9fe2f85f93e
            (cond (Nat.blt j 2)
              0x7f90c86601f783edfd43219807d60fa7b50c86601f383e5dc43219807c60f87ed0c86601ef83ddeb43219807b60f676d0c86601eb83d5cb43219807a60f47e90c86601e783cdea43219807960f27690c86601e383c5ca43219807860f06e90c86601df83bdd943219807760ee6a50c86601db83b5f843219807660ec7a10c86601d783add843219807560ea6e10c86601d383a5a843219807460e841a7c3a190cc039f073a0bd5d90c86601cd83990742ca8643300a2fb72e8260143f6e5c04c0283dcba809801c3db73013009efb72d026013bee5d204c0273dcb84098064fdb0e81300c8eea1d0260163d43aa04c037501c34eca81300da7e90c82601b2f521904c0361e843209804a7fb962130093fb72c4260125ee5d084c0247dcb810980143b930213008ff72d04260179fc3a084c02efe874109805d7b0e821300b9ee1d04260171d43a084c031bfe431098062ff68621300cbffaea620195fedd4c40327edba9880647f9753100c7fb2ea62018dfdd4b440317dba968806279752d100767fa5da200eaf6cbb4401d1fc97688039bd92ed100727725da200e2fdcbb4401c1db97688037b972ed1006e4177dd4bb44023ffd876880477db0ed1008dfb21da20119ee43b44022ffb876880457d70ed10089f6e1da20111e5c3b44021fea876880437b50ed10085f2a1da20109dd43b44020f0493d30ed10082c122ecc3b4402070483930ed10080c11edcc3b4401ff0473530ed100a9feea5620151f5d4ac4029fdba958805379752b100a5eea596200f382219876588051ff7527100a2f6ea4e20143e5d49c40283ba9638803a6083661d8e2013ddd4a9c402059875388027330ca71009beea50e20135e5d49440267ba96288036e07c661d8a2012fdd4a94401e99875288023b30ca510094eea4ca200eecc39944011198632880336075661d86200e8cc3a8c401059865188039330e6310062c0e2cc3b04401c1987508801eb30ca11006e661c8220076cc31044021bd921088042f9242110084ee484220107cc10844020b
              0x817a7721952602f2edc32a4c05e1fa8654980bbbd50ca93017676a1952602eae5432a4c05d1ba8654980b9a0ce7f5d952602e48335ed7654980b8a0cc771d952602e0832ddb7654980b7a0ca7e9d952602dc8325ea7654980b6a0c8769d952602d8831dba7654980937b972e5300ae772a5ca60249ee5d314c048fdcb952980917db974330121fb72e0660241ee5d40cc02e1edb9819805ba11ef72e6066023bfee5a0cc0473edcb419808dfb974833011af72e10660160f6cc20cc02c1dc98419808bfb96e833009f76a5d066013ce54ba0cc050bfe8741980a0ffb0e8330140fb61d066027ff643a0cc04fbdc87419809eff70e833013cfae1d0660277edc3a0cc04ebfa87419809cfd50e8330138f6a1d066026fe543a0cc04dbba874198083fb96a833011dffa15066023bec3aa0cc0473b875419808df50ea833014777195066028cedb2a0cc0515a96541980a2350ca8330143413cebb2a0cc050904eb6eca83301414138d3b2a0cc03efdcba319804d3aeca63300996dd94c660130d3b298cc03dfedcb219807b7b97443300f5f72dc8660128ebb290cc024da76521980987fda8433012fffad0866025df6da10cc04b7fea421980967db48433012bf72908660255edd210cc04a7ed8421980947b9084330127f6e10866024df54210cc0497da842198092775084330123fb5d08660245844be8742198090e111f61d086602418443b874219808fe10fea1d0866023d83e1d864219808ee12440febb2a10cc0487fed321980907fd66433011fc1b9ee5990cc047bdba3219808efb726433011cf6a4c8660237f6c190cc046bfe73219808cfdae64330118fadcc866022fedb990cc045bba73219808ae05b6a5cc8660229f43990cc044fd8732198089770e64330111ea1cc8660221e53190cc043fa9632198087750c6433010dc0deebb190cc043303736ec6433010bc0dad3b190cc042bdc532198084fd6a64330108f6d4c866020fdd2990cc041bc9532198082f72a64330104ea54c8660207dc2990cc040ba8532198080faea64330100edd4c86601ffd3a990cc03fb8753219807ee05a5d94c86601f983f1))
          (cond (Nat.blt j 4)
            0xa194c0dc07e3532941b80ee2c530e3501db54a61c6a03eb994ba8d407d3329841a80f9e652e83501f2d4ca1c6e03e3b99420dc07c3632841b80f7ea650837014b594dd06e0294b293a0dc07b30a72c64e83701ebd4c9d06e03cb8701642721b80f4e14b58c9c86e02a2b13a98d4074b874ba0b80e8f0e9621701e550cac42e0254cba5405c0501765a10b80e6f0e9421701e150ca842e02a8bb519054054d76a410a80eef2d4421501dcc2a2bb510854076f95a210a80ed6cb4421501c5dd0a042e03b2a194085c04d5652740b809cac64e81701335945d02e026eb18ba05c04c5652710b809aac64e21700ea425eb2ba185404b9657420a8096acae6415012c595d042a026eb13a085404a9657310a809aac4e621501cac250b2b90854061fedcba89808fbfdb7313011e430bf6e5cc4c0613fdcba4980c1fdb974930182fb72e1260303ee5d424c0461edc9849808c3db73093011742fdee5cc24c05f7edcb74980be7b974e93017bf72e5d260206f6d4ba4c0409dca974980d37fdb0e9301a5ffb21d260349f6e43a4c068ffeb874980d17fb70e9301a1fb6e1d26034185cbdcb874980cfffd50e93019eff6a1d26033bf6d43a4c0673dca874980cdff750e93019afaea1d260333edd43a4c05abedcb64980b4fb974c9301807b6e192602fe859fdcb864980b37db96a930165f72e952602c9ee5caa4c05ebfed854980bce162f72e152602f1f6d42a4c05dfdca854980bb60f57fa6152602eb83d9dc9854980baffdaea930174ffadd52602e7f6dbaa4c05cb0ad7b96ea930171ff69d52602e1f6d3aa4c05bfdca754980b77f74ea93016dfae9d52602d9edd3aa4c05afed9754980b57d92ea930169f725d52602d1edcbaa4c059ffe8754980b37fb0ea930165fb61d52602c9fe43aa4c058fec8754980b17b90ea930161fee1d52602c1f5c3aa4c057fdb8754980af7f50ea93015dfaa1d52602b9ed43aa4c056fba8754980c3bdb6ca9301864283ee5b2a4c0615eda654980c23d94ca930183772995260304f5d32a4c0605dba654980c03b92ca93017f76e5952602fced4b2a4c05f5fe8654980be3fb0ca93017b7b619526
            (cond (Nat.blt j 5)
              0x449fcbadd25c093b875ba4b813d32cb749702796196e92e04f0874d765ba4b8130750f70970248c394cc2dc25c0923a75b84b8123f2eb709702736996e12e04e4cb2dc25c09c50e62ecb70970259ea1edd2e04decb2dba5c0907875b54b8136acb75095023fc360cbad425c09ad965a84b813521c55d96a12e04d2cb2d3a5c088fdcbe43b80e12ecbc8770221f2eb60ee0441e5d6a1dc087fcb9d43b810f7971a87701b5726350ee0439e5bea1dc0691a97d43b810d796da8770219f2d750ee0370bb2ea1dc085fcbda53a810b797b0a750215f2f690ea02de8853cbd743a80dc2ed96a75016d6571d0ea0362bb2da1dc06d576ba53a80b534d6e875016965add0ea02d0d2dba1d4059d95b743a80b32cb6e875016769ad50ea02cccb5aa1d406a1765a43b80c832f50875016165a9d0ea02c0c353a1d4057d95a743a80af2cb4e875015e656990ea02bccb52a1d408a1659873a80ad2cb2e8750196726350ae0480a1ec3954064d98da52a80cdaecb7457019a5d96d0ae0332bb2d215c060597a742a80c032f4c855011742fecbd2a15405f997a632a80d02ed4a655021b59661caa0434a9cc3954087f874db1b8119e23350cb6c6e030ee4c6d0dc0873874da1b80ccaec5a837021ae1d32c6e0460b2a658dc067576cb41a810bf0e974370226e10ae86e0455c995d0dc08a7832ba1b81146e6574370227d8cae86e044d8899432ba1b8113aca97037021fdd0ae06e0447b195c0dc088b11128657037020ce1d2dc6e0444b2a5b8dc082b874b41b80c3aec56837021de8cad06e0439c995a0dc086f832b41b810d6e6568370219d4cad06e0407c3a590dc085f32ba81a810b66574835015b65d6a06e02b4cba540dc07fb874a81b810a2ca95037015765cea06e02accb9540dc05e1762a81b8104f28550370208dd0aa06e0419c99540dc082f732a81b81056c6550370209d4caa06e04118821432a81b8104aca94e37014c65d6906e03e1c3a520dc05b5762a41b8101f26548370202e0ca906e0403b99520dc0803632a41b80ffea65483701feccaa106a03fb9953a0d407f9654981b80fdec65303701fad4ca606e03f387e5
              0x7afe1daa0573ee5f535c0ae3dcbe86b81687b9d0ed502cff6fa1daa059ded743b540b37cae876a8166775d0ed502cbf67a1daa0563e5d6db5c0ac3cbad86b8157f975aed702aef2e75dae055be5ed43540ab3cbdb76a8155f97b4ed502a172b65daa05858aa7cbd876a8160f95b0ed502c0eeb61daa057fe4ec3b540afbb9d876a815ef53b0ed502bcea361daa0577dd643b540aebb9c876a815cf5390ed5029ff2e7616e053de5ed4ad408f576cba5a817072d752b5023b5dae9d6a0535ee5ff25c0b1fd87fe4b8163790ffc9702c5ee1ff92e0589f43fea5c0b0fd87fd4b8161790ffa9702c1ee1ff52e0581d43fea5c0aa7875fd4b815f7d0ff69702bdf61fed2e0579d43fda5c0aefd87fa4b815d770ff49702b9e1ffb52a059eb2ff6a540885c98ed4b815b7b0fda9702b5f21fb52e0569dc3f6a5c0acfa87ed4b814de21a6617b52e0537e3af6a5c0a6bb75ed4b814cf2ebda970298e1d7b52e0588c32f6a5c09fbdcbeb4b810a3b31d69702aaf61fad2e0553e43f5a5c0aa3a87eb4b8148f0ebd69702bd6197ad2e04efee5f525c0835d98ea4b8151fb0fd49702a2ee1fa92e0543d43f525c0a29d86ea4b815b22115d97a92e04e1ee5f425c0ad165ed84a81033931b697029bf21f6d2e0535d43eda5c0a0f975db4b814170ebb69702ae71976d2e055ad32eda5c0ab1965db4b8155b0cbb69702aa440abb2eda5c0993cbada4b8131f971b49701fa7263692e04c3e5bed25c0a3bc87da4b8146f70fb497028cea1f692e04ebdbaed25c09d3875da4b815038cbb497029f6d97692e053ccb2ed25c0a75865da4b814e21f75d97692e04ade5d6c25c0957cb9d84b812a796fb09701dc6a5f612e0501d43ec25c0947cb5d84b813476ebb0970267e9d7612e0526e32ec25c0a49b65d84b8148b4cbb09702906597612e051e87a9765d84b814736cbae970276e1f6e92a0518b2edd25409d3a87cb4b812ef4eb9697025ce5d72d2e04b7c3ae5a5c0a1da65cb4b814332cb9697028561972d2e0508877d765cb4b812b70eb949702826597292e0502c32e525c074d98cba4a813470f97495027e5972e92a049f8745985ba4b8)))
        (cond (Nat.blt j 9)
          (cond (Nat.blt j 7)
            0x447adcaea1dd2d70eb54a99352ca6510b7db65d43b82d5fe5b2c42c34020c32d21dc010d96a10ea033200dc3248691154209bb045625bc38b8ae7100616ac2d3808b0f2e317444f89ab0ca604bc0c9dcb21c401d466986b9b95328800c8ac30056cb30855329904400d45bb800d005e0f5ea5750ee15ea00454a6106a0ca7db082135cb994464e8215019ec545863395a843a8574db6d4ad4a52e835064900898055002b97db53506290ce22a0400bffd96717f65ac5fd96d17f65cc422cc1e9871f02fe1eac3158107186a00cc2a58983158e0154028800beda858332f6d3ac1bac3eb8a730ed62aec2bd857f0c36059c008804b659843aa5aa10ea152e01750e2bfdb4d17f6d4c40084007893907620e66d4c9a166e002436f80530f962abc3af856b0ae6055ee994a2b65328a99750ee00778087cafed8a8510803114b218742a487e100758163183200544a580170ecfdae8b001fcafed4abfb5da2cafed7a803ddb6521d42356e729daafb964bed8ca2006c8c07da847849bed43bc1d47f29da2fca438bf2a4e2fca96884428705001a2437b6116ca7ed4b80308c1ffb9658b2a11202bbd950b01c301b0d4b6a1ddf726515c99044014c4b580170b0e1c8ee58ca2023a05ef00ff953da97078911ea144400c8a913fb72a2fedc88bfb29a2feca88bfb2a620c1a2864005dd7f6c55db0eb077903421c3428e88e5020b74c6516536a1dc0a3f144e26cf2a750eedca9529809be54ebb5c236456e87e5033229c7fb21a20dbe0bb3dcbfeab8175fb97db57032efb7eea6a065bee75d4d40ba3cbdca9a8173fb97fd17027f72e7fa2e04faf64fec5c09eded9fa8b813dbd93f517027a727fb62a04f4dcff6c5409e5b9fec8a813abd3fb9150276727fae2a04e6f4fedc5409d1c9fdb8a8138bd3f97150272727faa2a04def4fed45409bdd9fca8a81383b73db17026f72e7b62e04dee54f6c5c09b1dc9eb8b8169fb97d517026a7727aa2e04d4edcf545c09a1c9edb8a8133b93db5150265767b2a2a04ccdcf65454098dd9eba8a8131b93d751502634595e5cee45c0b27cbadb8b81647975b5170260458fe5ced45c0b1bcbdca8a812fb53b951502c4f2f6ea2a04b6e4edd4540b0bdcbe87b81253b53d0f702c0f2e771ee057fe5ced3dc0afbcbad87b815ef973b0f702d5fb7e1daa05a9f67c3b540b4f
            (cond (Nat.blt j 8)
              0x102722d3465a87d5016e00cc43284b5cb964b2e58a2cb963885578a17cb6328adb610ea132e009463b805907b603c4543802dba841800180c9001e23e4167e208c4058b83b6d873a8009e5c7f25d50f68770a551a1201c44688681ba7e43ba5a9ccaa05998bcf96a875a834887859853288076e5d42c5975095c2ea1dc2db72e14a2b87d43ba14a906e17cfb74821300e9058f80db965a42b8218896d00428c83167772fa8770b91003a0a1403883450fca234452c8bb50ceb974871067700e72c6454b1925b748700bd97326861380bd09de304c023f6c390cd74fa877000d0cc630cc617cad439552b4e6555aec31541d64066e5d4344019618a906e00348c67cb9658813488b50f922e6432e80a90ca22a445d2cb291400472e54a2cba6480078011013b74da877029100922844356801192a631ab27594aa17ca0aef16ce2dec5cb825f101602bc4c58099182e003402c87bb114e2e2c323864fa9d652a804c809b0c8396ca51003fcbfed6ab2ff61aad65e43b81408ac100018b27002e202c44d8b9f0c7608ad0f8a18e45be8b9d0c8201540468293c525eb2195ae86509ffed645806a82d10563fdaeb100d7cbfed7ab2dd4e213b6323c4d58377f65328bb6196172e284c00be5ff6c5412b72ffb6aa161f974ed102b1ba7ed4baebfb5eaeba858257fdd4344005500b22abc04a8045005600a40b3802719b2017ff2e42200be018458889550faa33cc3668023feda88800289df016fdb48b00b906ba0ced0f9f73a8615005b001a017e58c9a17b62f2c0048a8beda741990c40600272a6211098d117a2334004805900160d0db96d43b83e0baa09c180c2ffcb190442d8400c834500a21814c95042aba7538bb6904260e7e166ee769daa0545e5d76c5c2bb466786a9028200effb61a2122e2b0ffb6122014a028c03a878510da1fd44ecff6d242cbc2f7fdd3b4417c45ac803d0022010400489b5a86d43ba19750eeba8658810c396dda97027395b642abfaa1a217561efc2ed8b3f0017b2dd21d4268eebfb52a04f38a6b0022005400781d703ce00ac00f8347b6d875aae594a0cfe056c0c189d711961d9c02d8033b9743885648ba90fea19c429883d908b372ea515cba9c400ddd4a106e130600cc0168037052eff6dcc5fdb7117f6db4431e439980a7103e0a4c12389c716061ecc2e185c7134e262c0d58b2fb86d43bbf2e1a20d360067f2e4e2fcb958bf2e5a2
              0x408c811504978617019bdb0e61365b2844cb2e61500dac1bd81250196044d965ccaa01a22b541856270c00483770c1e043c16ea224404180171d8227041b2837106ea0c44044e4b29c4029c50184e3093e134c0c7815714e7dae82130b4916ca296403b800d02c6001c400801118b20ba461280bf01dbb72e83331cba154013c05e8ac9018a05630ace178dd6a10aa191a012d8e5d4aa006602dc0188000c2ae800f00aa07f3eda8419862482d900b2305402888b5062d874f00fe349c0198837188e25cc3f7e5d7f45c00742aa801b009b74a651019b035a01340f08557096e326c5a7f6c20ceb508757f422c016c582ed3f21ddb4bc877000902dbb0fc8770ca70356069d4aa106a003b8db4a550ceb045482e5ba7528ae9cca202d606840ce838e461f853ba9843aa604e0e5e017c683812d0e661bde5d4d218da0584634889d05bb2a55037032b06760b5e5d49a009a0224042812d19a212644368a21b6da73a9cea10aa002e049c0c6b95420d4c530835636d3954333c1c461c740268cf502363034152806517c2220405480190e4231745ae888da875219818d832b97524a5d4822007601dc0398cbf542008228807dfda4209a1ce90ae97320880888115872a41ba1d6906eb6d872a98a5d46a19760c11051a2f24048886917ea377f6a6160e0600cc66dcba994401dc0a88163c6532880ca88bb1d4210df1b6a16ac6da95a802b8ae3875a43b862a8125000e03fc0778165973108862ff6c398cc0075752a41ba54a906e853a41badb69d6a012e00c409a8aab629531ab61790ee19376db0a5519750b0bc9cb86685eb894f10ce101c02fe5b29c41f1436e8c1d188b6db50b5000b0dbe289c6598051027b70bae77014500ae037c02d802c4004ff6c2c402b40ac8bbd0047b50a5094310b60fec02980eb0da6304c61db299341b5465480470266013409e804f01ae014c15bffda8710daf1b17dae830d27014a0e9c44b8927024a2abc00f8c0f00321b2c2a78073186e034c063f6c318cdb0dc8774b188442d17f9d160607975fcf765d7ec5d74e8710bb5da7fe4b83d1e5fed45407e317a6003c68980091c92323c641b29924033461e8739000600bc04687a9009a01441737970cb1092101e21ac460e833bc68580719865081f6cb2ea1dc21dc549808300722e4c48d8833003a005f))
          (cond (Nat.blt j 11)
            (cond (Nat.blt j 10)
              0x1199225a4044809b00fe006c008839d070a2457aa11e1a46307c009807b1d1fb73ced776dcb94c194c6ef8bf7039e11dff6616000e35440bf81afdb9578493feca94407341a6fb730b015702dffb0cb10d230502244c05a80dc402783f51db63c5c0288bf11dae30a47088cbd08220a0c137f6dca94db72ab0df11042361415c89f104fa02b41a8e26fc026804f004a208c02483ef1daa3c440258bebedb7585088ecf184232b772e4600abfb725100111e07b6dd4970bff0d3e00972e59a0cab2b6c6550de3102635dc136e4ed435423f4686f6dd424c09ac15383fbdbae76b8652862dcb6fe4b85e783e9c4028bc91d87b7085004500232a649020109b2375400f8bed100a09c46b4fe3294407064ae106a13a2096ff219207e6366c47581b719f6070eea10e178209642208445052a06fc20e8c95052df6dba0cddb70b0ecdfdb84881f22264c044887b0362092c0168e83fdb968800d83c11d4e3b8c00e8bbd1d462fd45848c8102abdb6c63300311766004725b50eec9da76a8095f6d390cc862070c5f0fce36de56e9caa95a742abb6e9d263f2596200a60c565ae10ea116e052466383404698f6db2c0e9c7468ec9ed64785d08e8717b225d6dd946fdb75886de83d507c3b70e3022701ef96ca564b2b432dc5c5e4a9944003c00683ddfdb958a56e1cea95b843a859381317632185c28125db6e43b819c239bc5e081691b9a0b3411b8a1505221f04071639b45dfcb2da1dc09176e59210c60bcd198a3107fb726211c7fdb8d17f6da45fdb6b101effedb7880f581e9170e269ffadda20327fd965765d3c05bc06e80f30306034c704ee430c0e2c0da824bba6438876388b500822d8719750ee03ea00ac73c807319362f1c4e380e500ae01d400d83a3075e0ecc0aee5b2b400cf2d4ca21046201c387800901ea089c323b294c0ddfdb2d17f42184c3584007800d05d38cb7027e0eaf2ffb66a068a16f6d76a4ea03861c4c3d986f304c21f8c3c9e5a904592c6515aecb954085f65fa12e17b60c9500b238fc4f283c9171a2a043c48b4903c20844137e53721ddb4dc8776d3284594ca510ca10fea1df65aa10aa03ce351c69db15420d56bb4c550072c72b881918e221841808c3d020a004c3bc800f08922d742fe8007024205d6e76a1aa02fe04240e6ed3a2c34c467e8cd50fd21dc40bd8d3d
              0x201569504e114208840b18ec9000a01240158ea162ba41a81af200146dc80171b7a196400a8cf100263a771b61caa000a0495020a36343ba833dc32989eb1ea6019450f8d730456006404581ed03f2001418e81b1b752485148e89038e07640e18ddd01a6034bedb8419aa104e974108807f86e501d201d40438013061e005419d78db0eb506451b4bfb70909db1e8601545078da7ba62286b0b15ba8d421ac0e48dcb01820d740abdd4b0438846ba833901ba11f40348215a74138039b14ba0d4074c03b81df05ff72a411293a085401f7c653480e3801dc63208843b8e73058b974a714b5d29d4182c065dcb1140c944b2819d06f98da30dceeca6301170e62cb70e756dbf425c00b465a8c99061a0b6c051f6dd204c01546d5b2dd41d421661ce906e036ecb706550e09c65208b19492527310a872bc18d205cc570635034b47dff6dd2a4c03a40758f590046319c00c889f004e03f439b80bb65ba73a8006856d0aa23204638872105861bf413c803f10923814096815f18bb975fc977e5bb45f96c906cbfc6508996dcc2a06c88d1d0e5202b4384f6cc2c0a741d580f5054e079470b8def015e244c469b2dd39540277b6e8866013e0a2c3a1809d00121c3f6dfa92e19aa0d131fc62b8c0448ff1fed8388184fedbb4507b50350659a8411801080c77b6d16063e162c10f206a47288de51b7a341406180c5001601fc1438395001fb50c10d270c970d74a75070513aa005c048882986ba75a80b98183875d43b86e6821bc0cf8e4719f6266c4ef8dcb1b5e21cc15f8a2701c2000c755800d0d06022c13ba36b4438816f10da067472282bd1f2e00440b982cf03c614f46288f2318e2395467c8eb500f3fb70d109130797db72a93001b058e004400a82d907e20b7c614ed47f25dfb52d112d74eb5063102e3db7483302467b6a5526059e36cc1a3a0817b6e5d2605960f0b022f50bc8770dbb02ae0afc49d82bb95a873a815b8da906c78853053e213c0bf8e2703ba07041ae2335404b89e9083201dc77f8079feb758badd1e183a01b402588491b6a00261ad94ea05bbfd70d10849edb8786c189b306b28d491a820c6c033840d1de63cbc0348c0913ba01ac036808b00ca010c4208dadc86d43b800f8a2f1ddbdb74f0e25)
            (cond (Nat.blt j 12)
              0x8dbd1b7350fa87710711d6616ec2b58bdf081e00bc18d83eb129624ac2198005148fdb5f097003500620a47fedc588110e2ecb95408a40a723ef46168ea917aa000c1b7e016c4878db307be41942af83704015805d1ad372ca110a2f08dbd72cb15cb29440f542018fb31f2e14bc76389a7134611dc7b7da9924004c6d88a45da845b6a10e1d32362422f8a8dda872198275850f0016358c2fd800509861074313dae439547657ea5c12c65b290ea007e07d500760f931f3e41a420e8e8b1b2e36dc5db9049a96d84ba58ea02e123e163fb2d962cb630882018377b6da43ab690caedb658815c8a1107c78f7309fe3e0c7eb856f0b27972cb05a1171a2db437e8b2117ca2bf4794fec3ac360c75fee4390cc26041e687c11a8a350430285d1002e29a473a8a1d07aa0027aebf62e1d1e0c5c7a389771db7d6ca510b49ebfc86a81f0228542788595206e31c47e4851916d22f6481d8dfd001625c47a08b8d95a842a800b8e83b9ec76aaebfb22aec7fd4b81d960ffc59ddd7643540e6f1f76143c5b5841109c6161c5e5e5cc2c290472284ed1cb373950d5103d1686108f29ff52e1d821347aff2a2a12b7fd72b10f2916ea04e31ece39ec1f289fb1ca628fc7ab816b084a0f47b25962ecfda9a81ea835946b484d11cea42c45dc88b511735082b05770ae60e0c72383dd075e0e06e594e2b9656820884ff083f2c950370d090756401c5d48ba51b82332446a83bd093211b4c99042aeca958bfb5d066b53208bb2bf62ecaed76aad7298ea077a0e45eb9858233ff5cb4405647ba8709965a43b86938350469a8739dbae84b8012835911860d4105f633e405a836dc0bc817b1b7605dc07980e3dcb61bf6d922fdb658bf6d8a2fdb638b6e99edba65881ddd329440f403f8deb0a56012451189f71f160274002879700cbb6fda970ce5069790b51bce011450f8f870132294c01490491bd774c650da5036e009405d86e9024a0176e58ca1a7e2cfc4df8477015e236c46b80130d06193c01f8c0f063a2a9c096aa0814383594c422b75108bb6ea06610d6001446bba9c215c00441a084bd01058369e875319a54ea06e094e0834046bf8ca71003f040a016c0368041532980b87588303b9532b2e54e203bbfb6a710407db5e84bbfa104260684e4b21c440846e18d7f
              0x8a6b096e6e3284401445738a5f006a40be5769caa073391291e8e398c8e282a9015602672594a2c96508852b8adf159e407c03ae2ed39543ae40158396c88686670922398c8968f4f10ce395c00b81250866013c56f82c90542198c1ec243ec1938a211f3a00af6a506012a0fec72b91090ca626cc52983b3007a46244e980470cc6397c4318e4f13c6419c038809bed9f84bbb72a62eda76880448651ca7d84b83d9ed3fc25d94c651653a9c4292424a80091dabdb72b15d3ec25c10743c6846795ba43a81fc848d1476402c21c638e487385f100b639148838f211c8243cc724884dedbfdabbfb6e06600b6018c4b0d36da1d4cbb68750075eda65880088013054aca550370ab50c7a3ff69cae06e00cb2b94e5503cdc03683d31c5e4384315898b14560e2c00a916113563bbee5d0e0efa0bec4fa8f71003a449c71290d313720ad7b690e20052003c2ed800b145611dd97690ea0897daca1176b29440ed454a8a1dedba4801b8feb08da0e2921e63c547128811105a38841f780090f022007b6dda2008a00fc1e4a0bac4f28f61001a0a9402d83c11c3a433c30c897914320de6e58de229a265c88a8e1f21c23bfc71190ed1e1e385c8628827134e00241448417004e188c531802504c239dc0118a9f0bbe1bec49f801f07e611943fd8fe3da753885088a19dc65288231b2e5a1d40f1b00a20edc70990c50c3e11244cf910d05c2276c7abd4ba0c25b40078e1521ae3bd470c881d1c1a45ce594d296ba43aa5b690ea01a7b74830041d96508b6594a20056429413b8a8514ea27f4009897100363f14730804f1252013400a8501002e0e03216a17fc4ff835f00ee381c8648ee71c16435477b880f1bfe45976d94e2076e0a3c03c8db913f229c47e48fc1002e07d714c921cb72bb487562ed21d4247c0078043fed958853e86d9d96e84b81e7ecb194574fd0974b65a1d413b7725962084788391be242cc768914f841038723890fcb43087648df121763b746f0908f0fea37a4fefedb809bb6fe12efedba8982c8f6e21c5b96836dd3b45b7487176b19452b968755d3fc25d483701776e4ac4131d8f6906ac96d84bbb65962c96318a5b6d0ea06e78edf1f963efc2a3803d07da006400a806f148635ec00789bf1376004c2478f871f06361c00d848900570e8610dc1))))
      (cond (Nat.blt j 20)
        (cond (Nat.blt j 16)
          (cond (Nat.blt j 14)
            0x11ecfdb7f0f700f501efb6e8710045013a062404683b947ee8ee122ee49ac76a91870226439401180ef01061b54766917b00d3b2e87176cfc3dc04241cf8a99202a29165d09a20e61b2f2d90e208e21b647cc8ed5233e3f0476888bd11b2296400c80f3ba764825180eb10263bac056f6dc9c4020c05e882923f6021c5228513096e4244840800f003e0b6c20080090a2a00fc2758b110283fdb02135b1ec0dd6c9b037041f02ea11730d7a39e41f0e5329c420ac511f6db1c412ec0d084b91482116d0d6e2acc238882709bbdb6c51050562b741a855b8807090a115701e64314067806300ce456c332917b1f2a459c03888951e8201b403c80d313b2004c04180f115622ad419185010d7a01f40738091010a2ab483e8011c75b91791f2e3aec8c28fa7117e28fc017801700062cdc667848b00220ebd1d823f3475891630d8214f47568015008e28f4022802d22b619f65d0d21d6e46047d180ed08a60bd42c180f70d6e06e400a834902be399c16f800bdcba187668053741a80b8517815dc5da63ab14c8220754916b1f123ab44588fbd08fa066e9d2e06e1dff718a6350ae9c5da73a81c68df307548e9d229e0f743228fb5125a001417186a5c9654819a82cb1ca60ea91d4a3a648a583d90c823ec44948019144a00b400a8e9522863ed435485250ccbb4c8710e9b22ba3dec759862f0eee32cc00ee5ba1c426e5d06e02e0016285f2e98e210f34c970376d329c404fc722ca990440fa51222001c2428011dca658848d89eb09a612141d223a048978fa11d0a44dc34a85110ca23a248a58f6923ce47cc54081a5da6328804c8edf134e003f29d0e212132d4e85502ed206e1a1d8a9d06a05861d7772ba1eea6cb43ab7298a207f08a717641187c78e73224a1a0c27f8e7b10fe39bc73b80b1082e002400c809910a6020402d8a73097e001415c80110cf792c8310264c53591190c661d3c2b5805b0102001c03f807700f6191c1eea3e24736911f0cfa39c48998f511cd2445c73a8879067628d47d889f9015610448b3805d139229a400a84f9da7e84b80088091109601e4004862f0e96321c2b3898f00fa01ec03b807500e6000c0298057
            (cond (Nat.blt j 15)
              0x1ecb628893f8293118aeb508357ec2084c65d40c41445588cf1ecb328bb6a0621343fdb4a93047ec7b292c7032e45a40b9810700d641d4919849901b6002f2a10e2221e036c003806b0dfe305c2af85d5001b2b74c55111d169a179467e89e9eca62882cf820d16a632ec847847cc0c7916102d603fc031922b00a2009c95f8a1121eb750871004d19ee1d3c60780090ece1ccf2e99608d2155466281cd19d230942e5f65cac4421c607cadc39542d2488885951682262485281cd03b63c2468a8fcd0f32073c237e47a40c2915702c203d402c80450e8e301c8fc9063256a032487f9221008e2bfe9d042215a330cad105b1fae3f4c266e5d194416b41ab910916720054199e5c21c40d047e5821b001bd97fb1706190e1a009c0028589167a41e6eb5d4ea0fb6319c01881f7144e109565b843a82a584ed1df63bdc3ed877fcbfe86a8066a3efc8478fc723cbfb08b0cf519323bc72fb61aa05ba15f42728473c0b5913d028e036f72a1e210e33dc3958bebdca6588fb801520ca2ca42ba8b1d0a3a0044806844709be00147da8023004200944188825130a004c0078fa90c0a1e37b3f61aa08408201dba4580098ef719e615c47738ee30f561ddf2bae1aa0bfbd9f70d5765fea5dd8ca5101070005800d0bea3b772bb61aa0a5611b723c604bc0618715d875384058c3f00163e7f6ea1e192a3fd7fb2e126cb8ed4b82f4ff6a084c071c4fb9fdb6e930017cadb76a851c8407c93880852176021c8eeed421c42bf405be5d31c25de9ae10ea202a0c4c8628af506f2264465685491f122bf7fb6d526fedb849881a8fd918ebdb5f71776d31441fd69b6d4eafedb419851c8464477d812d21fe402c7798eef234200f4084809d0dde006c21789770d2e406c8038a6b12fe137429c90a7216e0014573807306d7974c5108d508c68efb1dee3bac8ce801708561a4c8038973025243ec01c810501321bac00792091dde46c47e58ee3232200247518a73005a089c4698a4fba5d84bb6e98e2edba688534800d02021384007805309c611851de63bbc771919508461a2c7fd89731db6462769d0e2edaf87b808e90ef01f2023436fe5321c43b848d18fbd1f8214a40298971164b974cb100a51e6e1b7c02689ff
              0x82fba8b741aae9d0e01d20cc7db9628892084ab15b22ae455286c302876e8277f6d424c4ae4618f6d4a4075fb658a2000b2db74b504b4c125f6e4b4432dc919ee54b44ac72e956ba54581c3ca95a0dc431ee904e0f7228b451a835308420154610812d023e124c882801d00d2004c88a859596a873aa5aa1caa1a830eb68775c3aad0e7683711d3c96208a5aa14ea1846324ee14c42606d38cff0af645ac8a7870b22eeea568370c11ed952885a9e4edbad52bb6e75043b08ba938b005a46c61c8428731488ded43da15d70e6b10f11683951a8774b54195412fd22ce31ec00f91af1c16423c00e80331b56421c76dd32da15c473460091b10b0e3f3401581eb06f63ef6e995623362b0ee98d624524d9c8cadba1256ea830ab91b4a2634008d295a0dc2c9e5b294aa96ca32abb729526ca5d43b8216cb52995403ac596e56da9d40e1101e2109c2296460c6f58be77621188ca856b17c22a84554e54b3594db69706bd1f5a3e747cc81e9ca6ed4b805d86b3093b91a926c61474876919d079229b6e99161f7e294c2d58a63ba74180659071052e47740f5817f218242f42b4800b18a2001431e80131f4a28b6996d0ee0196001c1fa23f344dae536c25d94ca11049a486f8a5723a607840ba9067000e18cc7e58fc71f7e03644d78113feda81980c7ed4b0c03bdca8db4b806380cf213f0e5683704af492e8bb718f61edc28b8ccf00c64ac465b81f9239607540b4810f0b6a03345a3cb298c418140d5934b177216d42a390f50b6e45c4003800562ba81a816f8c5303ae10dc0cc861b11fe245c07e8001c07e90a903aa0cc7001214445d1ff6c20cc5438ac34d45c8db6c29d403cc010f6dfd45c25c48448310c0e385af0c26319eea5420f62057c248a2e7c88581bdcbaed4bbfb2e926002a3d8c07385ed00222e5c8b59167a8525a572a0aa95ba82a80e5ff64ac4002c3cfff6d3a4c3157b6a162c9ed86a82d185a50b4e10eb0a8a168c3c58061189e05910736051c1fdff6dd24c05fc0c3a0f8fb3f69aa00da1227250e43548fe8f9598626888fd410ac00a4618cbb10c448c89b8aefba762bb2dda21c8f74e4d5d4105d970510cad036617ce9d50618fe2dbc2b69183031a04842df816515f62dcc2b7dd299442b42b8856fecb5388659f653b44002ffb2a126044a334c3b3809f))
          (cond (Nat.blt j 18)
            (cond (Nat.blt j 17)
              0x21507276e1aa06060d57259619cc0348ccb246e001c0098cc724572ca491285009e014460092bd0032011c85c80a90e3e31a438c86a5199b0d4ea7500191c26136b1aa24b14336943305c60bef2594210b7db8cb1013bfedba1980228651962ba1b815a926d213b8db6855006109af944b250a12c4a13929116ea513c082938f218a015c7ec82d71a8a4ae4966826b044600372e54a95cb93a8026cadba15413b45f99357036206fc021843925b6428c009812d20f6005c59b92a7dba86885fc868d0026193c91c801b1a6a0a1400c84d549d88d3b255e4b0f2a54a270642e4025941b0596097c0169289fcba3bf6e8eedfba8abeea120d1245d48c0fdc21c4289c9b880372127748470081033e06ac964800f286649e49368b61865a42b824b80370cf6489e572dceafcb43868f8be3a72b41b831b826dca7d43bbf6d1e20b20c9323fe1694647cb293447c492686e70c6a1b87b618a217b70db6a7504fb6a0ad06e1c4235e42fa80f3239247c492a8c8d17a2321436cb2edb9d4141c13380bdedfba6a82653fdb67029f1a1a4a0494a82331ada49d72ea1a22ce354c9aa908b028a0076ea11e149a20540068053099091cf246e2ecc08092231a0e010c9ee926305320a7c07a917314964d44843801918f72c641001900124a440c2847f01aa34f4702fd4390cdb90e70881164a46d41558c7995c872a8361923f028231bc07484c5c9b993d327be0a3c8aaedc21c44cf451ddc2a0c05ac8d6817710c200b463892f105461af72e542000e4c3c11bcae5a15448d463291c90c46092451e868fedfb86a882388db092683eb001640b4822868b044e036c3598c6124620b971dae451c05f801341429159266e036c676802909a6c64050257214ff508b76dfd25c1dbc14d802b00b692151722339401083df1e6a2c148fc827b20aa408479e9031249a46176e9120fde00dc5fd8bf70c66005400384c9158605540028d470b861d4c8df8027173f2db6e7504be48d384c50dba45ac06c91fb04e2337c9299267040a451c8a18019243e17bc04b8419466eedca24058ee504e06b72c8270fbf189792c690013c93208b6dd1205f605c4858837ef276ddaa109a108409f92fb
              0x44dd80210027519683565a08440bce5b2d0aa23b32b4c655131f265e357c9618f37000ffdb89022910e2089fb254a2046e0e3c073e4dc441e8931103a09044d48209feb8582d1849f44ae89dd28261fe41cd936d281e4574782d3b29d94ec9106dcbfed4a811d88330482249f2a3b52e102210444fad420b415a75d956251a07e498c90f9295240843ce804f0432110f222648ff2a19a28470d968750807045e20941ba24d149ac82f71292091470482430a96504c91484fa49058dcf06c2507407080571a8644ec957805900da51b401c824d278e01940078d47191e4a0e1b2d4ea016b50ea70ecbedc86880cce46da9d4487c58381b502364cbf6ea0e201122344670810f96c832a897986db19ae02a438980911d0613db23fa015c6e0940f009244b4025805f28be00ac11f8353266a4d2417391f5005a004e1d4ca2753249d4c8a0c5e3aec981929715ee210c0d4810f23b601fc463848197dba5a85128103028612cffb6d02621e600143678d3b2576a6368170da9097392e386a532a809e814309e48045009a030469193fd290a36bc8f18341006a03e445d8017033a064c00692fb001649fc007f6dfd3ddf4e8b7d3a90cc43f72769d6a0016153c01fe3a948fe817509f691230c8e2eec3cf9083146616bc87f801109f5912128ee04240868549000a43f487a8a31017202ec414817195db43a80528109002a1de423b236749f580252212009c01d9437005200ac0578d0ddb6528801888a70313db74b1437b9541810aeda99444f7c88a91c926132f7487502c90e5a1acc3b48cdf529731a83bc800b144392fb4970769c97328ae104e0ed60247ea1042602b27f6d20cdfdb481329dd20d50e3481703e1731038236e35ec9e4d4ba3c43976e50e2002a5046e5906fedb649898d9455cb960854acb2da15c2b7c86792bb03c217ac985923f96cb75a806a84e14004807d05fa35ac96f92f30522372ca20944d1cee2b5c32580e1a87b41b89b8921d03b649145da8ce1184a4ad4329d42db9dc32ce5b2a16a019602bc26fa01d466b924305ea358c96b92eb0512370ca1c9445001b50d68770e6d1b8a2b34558864101af950c965432c448443e681cf03ba48e4a098cd5061a3064938872100fb0cb6e770045)
            (cond (Nat.blt j 19)
              0x129124c1cabe91f700421c5c2008395004a3e3c4f388cb011a526404791e7001600c481d9257298217e4173829905220af42509047093631dc3ed800325960aac93d89ff0c7e232401980350932467c1ae8521c66083ff20a2343402d9271013a159ffb6c42622be427c56ddb881c00e4021931d532710b825fa51fc9a4870d07ee005c1c58f850106017c4ee949300c21f14a4791dd010b952c90069117e00641b48dd7268622f4018800d0022004c9c7800f020a006ed904aba647800392ef24d601c49cf8dcf000a01340b292630ab2086729f6d2e10820a4415484bcca3a870307da00341c08f7b00f201544e9948900ae1eec45b8dcf2676001400388b514a600442ea802324be12bc25e251cc38083eb00160dfc7bc807700a62744a4380550f7222d46e69339a8631bb6a0e2a86338456dd4324001c4a289a5003213d327663dbc45780031d064c9c6d384f54201893d27a240448128c6913ba004428ca4b8c37983dd06e2227c7b589c3132651e4531885f25fe11fc0398c0322d6009425c24744378802728c2150c92693a913722704a3becba3c46bc9818f6700ca019f72a0e055bb94c70495dca85844e8009203233a40bfee53a0cc402c913929b074e09ec92589cf0c1e2266e994e2dca64198232916b18ae0ca41f88c2304d206e11b5a224c9f2803f000a522e9d04a04ae0174237a52bc9668da9111e4f8401d83eb277b4c649135f00a20b8698c8220f46516c8d48051a6430851386d7146e5276e9d1610c23956e990608ae48dc3de803d0dfe4daedbb50ea1b32109413787ef04cb4ca6514ad329d4097c3cd82710a1e92eb076a28aca7c9505ecb4188648802d005e0c869b2d0aa165e2c7f29d9a1a434ec431347250e49fc663b165a0d40127b718a22437b94c3137508cfb750b098b287a427c50591fb2316005446987931b0e4e6c951e5d3140056a5946004208bc9a788431affd9529086104a6008c12483b1048e09642546260c84b8f2b005200ac9dbe54b0d95b4ed51435da747b6e91e0303b94e43353a1059748510151240a48249468265a9653896d824b28c3b8c8f142322e2533ca6d91352263db88b04f1
              0xd32e21dc1f7c45d836b4ae589ddd95e43b83e99357da8e43ba56a0caa04d7b2a49141d27eb4c56837495418d5b4c411418da05c3b640006421c59d815924ae0d7c29f633c4674847307c22fc49148d7deba45800bed3f5a5c41c76994a20d9a00547258ed31d86495e106c42e283222f4950dd42084d4e5963709bd07d2115424b653b404280712b460056990d2236a24b4a1a83f7005e00c401980c108c632b446a820f20f22fb41e88be1016a48646b6d329a5974e565375a5db4dd697105d23f21aec992d365c254490e9b210eafdc841989878d2b251e394c75388370762463c8cf8cc30bce20ac85bcaed39d4268422084daca6c958b2b1e010406f801b26565434859e5438c01ffb29d066ca743a9d32c6e137626dc071815987cb81a8a0cf6e544424144c9927f00c3708235c388c4aec220ff65a0cdfd8e833042b00864e2c4578bc71787b5d8ed54aed31d439fc9af839523ae1351297e009c062957500ae4274984802528120f2ff72a62dca92b72a562011e1fbc21888a30d8600140018baf17fe410c08a8001c00b9191001600241c58389239a0ca310fe0dc490b902fa7cb84a824364a0c93d92f3134e48ac1bd837d04ec801120ba244497894d720ea004c3f59291090d918721164bdc4459063140e0cfcad68e5b097a00149779227204e243d90ae02e06f6416400489d509ab94d1223e41bc70dbb210c1f8c92a9289a64cb1b8004ed3214400142b2a0df402b89cb24d6413c30889030fe64b8c00594c920cfb5d6ed57f5ba0cc1f6493f84cb4ac7907925ca4ba69d8ce013e00c400e8f9f13ee010401f8085295a442c827904b24ce415c21a800d10ee1824003860d190e4efc3f5800911b2013c507928b250e00142568003015e4a0c036906325b60aec46984b3213e30dc3fa8059085090b10fe6015c25ee1ff443f87b127ee170c28f24c2415387f90ac292f313de497c300906f25b6411c43792df006e413c01480151f2e01f43f19581000e281c941927f00061fe443d87ad27e616fc22ca45a483692dd006a27b4822f6e42c40fca5084a10146129c93b88c700c20abc82b92cf08fc8f910c8200d401b91a109360d7c)))
        (cond (Nat.blt j 23)
          (cond (Nat.blt j 21)
            0x849509ba84d509b9848709b884e509b788a309b6898d09b7849309b6848109b5ecb21c413670cc21369b95438824eb2a84110512435d8512f726160a2586090a2487150a2385db0a24883b0a01ed4bac143fb98578287f530af050eea614e09f9d4baac13efa975382b3e0f942b3b30ca5051040e8850fe9d9560a1d81c10a1c806b0a1bcbb28c1417b98438282e1f6c27a20874279f52e8705817615160b00dc2a2c15fd051e15ff061a15fd97543828572ec630509c31b84bf445b84bee9d0ca097d88af097c80a1097b8141097acb21a412f5e5430825e32a86904e76a5c8e0a1283570a11bb290c141f0196141d0e0a13d30f3215c78541382b8e22fc285eec623050ee9d8060b2886cd0aad84d30aac93d701e2027c23284d11286528c09789b7014200bf72a52013601ac758802f1a9a00ac94e800d003bb94eb16e53b4404769d9462a3f74ec30d2d18a22b64828e543ac1f5c86b8ae3142651fc6ef92670e1a0af4a318767006e0d411d4a504421380df02874ca610067da6e84bb6a19228d6212f7254a224e24a747c28e990dae133432693fd1e722b66196d0ee2706496f6bae1aab87e43b82a76521406980831a6200246948081088e12cc492811100fe013c01f95fb120a001c8648421186249a402b8059008bb51d69700450e224e0c7478f171e0e307ca2fda081c27f4972849d009210c42a6a0334220947f0216012403c807d00f612b448f8d2ba6cba4a801b95f3072a3ca69b2e0ea26e6347c15f8f3ba6cb73a8024e5322c49cc913ee549c552a636e5494402acaf795e31b9209846e2840d27d32a74837151f25562aec134924b247e325ee9b90ee0df21cf400a86e3091200443f4d43e59dd50e67081b02621cdc0019451288a0a1420c86f703c23bf41ce64f5c466c365d2d42314145cb6d3ad52db4a5553ae21dc50ac73f8544c0558059083e122c47e805b004e025c9ae8009001609d4a1c94291cd239f400f8253
            (cond (Nat.blt j 22)
              0x45608e1f178651bca7b82792b4e3f5ca9d89f3298600249cd9187009b974a5114712a4a3f444c9844f132a12bc004889b2ae34b70e75495298d4168927ae304c49e8991094226341bda264772b9dae130620640236000cbaf95990f8a0119041206dc2be811714b656ec12381b5030a3f2c1fa8fc70036359c6b5817d007b2ca6d0b9900922724b3b93c9000652c4568802722623f34a848358c0bc8b972cea4f1ca938d6bdaec86a8007822b00124e649ca8c8918fa30a4a4eee7f4355b91d69705af65c843a82a3a358484c88df12ee16b6972d0ea024216a4008ee7dc3544de4600803dc7dd8017137253dc6a78c772276523ffad0426dcfeb8a802d63eb40f7819d0ac603f452095a1045a066c0ed83db271a478464a93dd17da4ec49b8801d00220f44ab68153001e52672e1122cfa02d4b4a905f217642ac4088969000a27fc10a82cf22a76ea6f03a102a63bd4a84951507260e5c7de902d050a150ba65338087db2f21dc0567ae996021a50b483a8540c81f8aab1b1e459c1048b6708e225741f424d747d28eed29c2000ca44903d15523634884851916e2150bb875388908d9d21534d96a75051d03ea07576baa1aa2aa3d750f0ecf283e067c8658074c0bf91c52b025614108814f1f22000c1d5801517a24d542a38c79272a00341ba963526c24f049b880e301c206fc7a48e050022004c0108009208a40c44c683d70ff6008ca3e8017004a2c2476c9511025224040743b74a51532914157d028e072c29f817901b2287406d81771f1253b401091bd277258b49ace5d2344ddc5e3934bcba4481b48f3d001b97505084718d64e1c9b181b11bef4b708755d2f21dc0e640079033203e502f7294a2022225e4a349051001f4b97075153b001e3b0c7c794fb06ca23ac4798113139e039c072820f4ab6813d1ef25374a38ee5414408cc1549655c86538082833dca65781c6d29da0dc4096972dcea1c4e25ac07e9513731b40b8417c15398d400b92aba07a7729c22017a02fc0ed80b100ae578c9d780c31a262e6e9ad502a222245348cc8ba506fe41d456a8ea1265237043e795292a4a3ad412280f910521377
              0x93f902a207f42e0e53769dc2c4c28df647ea5c532427595052263d74cb10ac3ba6508885882b9000657e4814827b25225c2c2838531001d801d185e4d0c9f98845108628242b2a00e49f8814313ea006c1398021001a003f6991e00260ac49ff93eb185631dc00d801d051a2c3413082c5bada86a813095f109fe1464003e5321c11448918b0329760a97b1bf52e040213a430895090a164a4480e8004c01793e7027227ac0088269002fdb52b1029bdca9389ef8c1f18d60044140812f15765c5475b80052966000ca47928b02ca540c50984e325ae2bec36d85c0cb89826f098a0b2c186648ec93d84c3001293dd025e2784003825f001bb95dad70ef72c2e528c5518799059e08d421feda1944e44096902d04da15ff2bf6587ca4f85c10dbe056c003a4f548dc8da92bf25ac4a4e8793000c93c700364f4c09289d7279e096c2c19643eda65814d864b2c3a2ba40069549195a31a45f08bc1292200545e2f5b29c4469f2e99e293a000c2db81f102a22a5400264f1c2758d9b29ae137c6038d0318a7fb68b04c9ecfdb8a8a73918709dc824d2c6a0a3c31f961100162b74aa0d4329c08dc0dc800b021e4efff5d1627822a647fe93a501ba271c5f0f67ebb54050ca47f6329c4169c2688bf9041a4a44a34825113ee00032776041c5498bc70d66325c06b9533273e022f0436083c0d581311fe25574012919d17ea2b6414196a7021f52c670ad504960924114897f2b4e0c74006823b00165e047f9ca991cca64309ed2a56456c8ab84dd22ce29bc603948328fe25e40fe92c70986139488dec211d9708510ed70d4e12bc5638067c7f2955100322b3410f831304621e9f2b6a1aa047a566c8c780cd051e033c05e8ac902020884106827517ce09244718e270ee62f2ca9f94ff28f625c414095af1fbe550e99482213f21c6400296ab217a240c4cd84c128e242e72b6e1aa028a4edc9d9820f192639cc4f684b700cb8011158a3f745618e21178a53e413d95a91fb254f44fa947128ea2f84b4993e104365314005939d000612ac39384c9113e000f17be06547ed8ac3))
          (cond (Nat.blt j 25)
            (cond (Nat.blt j 24)
              0xee529c42a1fb2950660bf986090c0e58f4023e00aca2397592ae62d17b3fb62a004e2bfc005a3c3c00497552ae604740ba80051d1e5adcae5951f1586440c613918b137a295446391eb25ae32ecadda953a0d41eb4a1c907d2c5224bc49f893900168f0b000a04640018c2323ce4b4cadb907320f623dc5638f0f07848003003a0014300a58fc4358009c054974b2aca044400885b7121e2b0463e88bbdcaeb7b82fcf6e538cc003fb72a0661ffe18ec9bf80070746000cb138007c83485f120da188c2c0d35ba9d4485c8cd94ef012d92b914ce0c2c53294ed63a742a890985d7000a801701325cecaaa8101283a3be444a85db11c2162c2e5905d18da22ac2f5ee575c5c095495983050352539c4cdf5d320cdd74c63307110c2a000f2af24dc48e492b51a1a21cc2ef9599285a5894b0a905d20aa178455488d90ae2123c2e62551caa7952715b62ce4531936f15ce53cca758871242e09a4b11826246668169008e1c97b2be1ee15e7b95daf714e10012226400065dc4000603d400b60594a098a17007a0a5401c8043006e0cfc002800905d7fdb6908910001965b00ae503c01c8c4b199600ec09882f304b61bfca9f8b072e420055006e3124b7d9449007200ec15590f10d0e2b3400a600d400681070a3a311c01b812d05df52cad02bf0d060014a6c84fb0012004c56a8015218a0b3400b960d207a0a3ca5a8ecd1daa062c12e897d164fb94c633000c415d867f2ca2001cb2280fd009a50040178c41191a00cc151812705d250140a88add00060a2ca5892ad1da2061ca928a350a0a4be458e86fd001782b90cfa593c0258155005a0a1400a8027058a504c01882a127fe500c81d8023003211a458d85230036171c31582d90a4a581c81b8315489c929d004200472f064d8c0148c3b2dda50ec9ff815114060a04017802b02420b8c00e801b0006003c9d99037050a52acb8a8ecb09da094c1278c1f299e0029008a4ff40a78a01004e09fc0168019056619dc00d800f00420afca068c392dd650e408f82e1
              0x186ba43aa1ee90ea228e59cf67ae1aadceb86a8b4b80850e7640fc5bf80390926cb96e7500bb0e3644a4241644acb4b803dca745811b8ab9157e5b4455d96e516521ce455b819f004a008eea1d6257e558eea1c866265a599403d8b7565ca43a800991ef001e4c2c227dd4310cc5a04a78e43114446fa9fed2e2dd3b9d4ed56cf53b552bb8c5507230005ee7543541c7c380801d221e1284b6f84444b3e80232bd3b90c9000f87ca43a837decf5435459cc883871728c6026400acae539d40aa9002a001cfeba74980178adf214615d9002a3a645ab964116a244142dc7fd96b11cd18a25f1ca8297cb30b20bcc41790311ffa4d941839331263200afb2bee2efeca4198af6937d1536007438780170e0bb92a5000d29ce008c3b0cae521d5b9d751515cb1d163f9cb19954b2216000c8a3946b0cda00e4a578ea72c6e165d15e30d948750045dc8658859e8b432e9d1e95cba4a8561caa08444e6418ae003c75dcb65d255b3d6ed501890ac08e7d001bb92c716e4b2424fca269319189bb8c6510b5ffeba41984088e9507e992ef2aee401c983982f2d6646ac0c996db16c6001476f8e731307b92c515c1126e4d4461e80214007802d203e4e5c7e792eb20064c0cb5791a7031e5b5c5af8ac330565e64a6b800d163e2c9c4bf95bf00264d3cad380171877d95090e891f8224cc36c94bd2a4a3d4459190e504425957b21962000a58dc1c290e7159644ee5b69cea000a01ff22374e79657063f05220079edca380128ff525ea0adc55a981d2f1651f4b0286b79653088731800915822afca218213052a393ca8b86ab0026005c00c896f2b5fb950d133ddc8638b72a1a22862006ddceca6a8a38ee329c457dc00b8fb3259e603cbbe936726b63eac9a38a8feca8688a8495f126634e9621729ba105456754c9d02e842b10b84ac8aa963a842a800b65ae40a18015eca65885bff65324154fb298aeca638bb2a5a21e660cefb718e18b23c94756801915d226f772982051a2c940028035152e2a648158fb3eda7109895a82bb2afa575499484ebc9d3957b185e4acc0978fb3002396a50026005fb729a20c3a183772a5a21e4a3c647508add001a0a0c00193a9274255d461492ad02523eb4008200f77298e2004ea74e8550a87)
            (cond (Nat.blt j 26)
              0x956997cb43a8438800d06864f6c00590eb00ad82f12f0a48d4b4e922d2d820404c0c8b8113825ea461a96492d2a5a64018962d194a013cc3792752b5a051c02387330e460be400d801d001e0a4c3dd8bf5154a00ec0248313b87320982d39577001e520c2c495632dfe0cfc005975f62a831a8001879100821e3c0238168cae593d300220d1c2c4b2d4195423de594822021a85a1279a43742d0e0b8cbbb92272d1e487cb5980f330162dcc4d9979b184e4adc1348023192e587c020968b24ce04e4175800d001e2c34b1d8fa316160c142bf956bfeb45ae14d60af2554e9d4ca2065a3c84ade93c5832b40ba14ed06e0b2a4674ba4803e416b835d0172013f532038bfd967b0026583c018925702520b6c38a967705a65d9c90b967f241e5a8c0718b6313465e2c60b92a7cba668115989f252258a4162918523122e1cb62856d2a5215cc58b97410072c550a3515af276ea656817428da05c00ee9f2d4eaa751088c9d442a257bb4e651004ac90282c12cda47f4b4880d12fd22d441ea9619001e4b17ae9d0260f0a0acc8b995730e5a000cb2d920f15ae19ec7bf8bfd00121a2c5828bc32e5e03245ba89f70e5e21f40088c7b000e012724020af4b3491f92d1a0334bf28b4d0f0655c40058b532c2a599497a96b115ca45d45e08007edca849bf729a20dd60b04008800505ae36a4a96804845ed8bc301f227ac8b38047cbee966123e22d148fc82b52d0a0317ae9d06616924bacb53916b2c162b6c5dbdd3f5a5c54e43aaf6e53a4d4f968756e53241b743a6b2d439d4cb4e65575c3994c010d05465cdc8f3964f23be59cc05997cb166625ccbad8be7076e57ecb43963f2c6e47ccabb937707fa2aec79ddd401d4e9701706b5ba81387aec995405c468c14786650e122f6432b8b410cce19e4b8589d3174e2e7c0528b510e7621643748040c14c972d23ba59148ea966901525f0459489692ea22f74b20921db875209807686d9053e3b6f69d4a262a751a817bc3ada0dc06442a3e55bc557b995a05c5aa403160abc17795930dbe0bdc227a2cf43a696a92e4201049068c91301647b7b290e21dd7b948717f652c0364b15800d26a6473caa98f03
              0x21ff40018d631b3e3b7c51195eb009e1ffc0376000c3fd832500aa5a3497c98d3256a637c40d805300662e9c09295f50766013462d95d9013e0144bc697651032555494492012eda0014be8838d16e6571472080990082028c3ec806e4170968b008a5dbc02992f731a24acc96f98dd2fc62e5453a83332f7e5eac0188b7b174a006c2318a1f013a4d4c048f5d390cc57c46cc853b240a314462b97892ef25d845a8927524b247f4010cc288445f2c5d1c31d20dc2ce40068003012200e404d87d10b4180471c6e56ec0078b6904930b4e6356e43145d6e62134365b9d4167901165d448f6817f011a57142558821020a00b411fee7dd45570dc8775d3ff25c56ac2ce200ac52d801730722decbd28029178b974eb1149b27ce461f727a9ee0013748231417000a30cc5f29597eba41098b908fad05dd98ad005e009c8318fb71f36570c51996b71d660094116899b2b66006c1a280f5101e5cfcb2d816d23b6002d316657a487add20ac436c7d38b691f2e5c6cadf96b323be3abc00682291856265ffae0e2c84348009833d21c72b9065517352f42474424c62decb2d80152e7e628494197b32556627401193ef24d643ac86990d71f3e5c4c8eb8c23001256dc7598e9b1d4fb93ced7048b131a0cdcb9880e5239bb91d497021d2f372b9085500090865809701322fc427fedc32c5b70c9172f0972307486b91c302aa1e24295886bfdc958ae7aa1aa196e4a8c2c92000c0028bc1000798992a8646fc02c90bf17364f6c249a2d94b22988b24da1ecc00380051f2a1ed450895a1eb74587418e8f2b1e1f3c43f856a4928903d172a07ad000e4aacc48979724d6105c4e9f5d3ac2d5cad28d4d18161f2cb9ecb65b9d4488ca8180014b4c8003001f80052c6e0009247a0be4b5292352d920424c108b89081a594492493cd16221c3c02e8fb9235a1b0c5d68c3700b0981f2d4648cc5c3923b05ee5b1c08380a91956598c003969b2f16271cbd78c3b2596102cacd964f2d3e61d493d95b3029a1ca417f802123562eac61a858d0b32296c18c95130b5e467cabf8017153a30354c80a)))))
    (cond (Nat.blt j 40)
      (cond (Nat.blt j 33)
        (cond (Nat.blt j 30)
          (cond (Nat.blt j 28)
            0x8f250b3219648e2868f0cda198c07297d52c722e040018c1d251260242a892f90c1b98330aa6101c59b859949869719127e0314af083ad174a61341aa999f2e5a0f04b28964d2c9240047be842315b637a7657ad2e2816516eea1cc662f6206e5d4c4edcaeb4bb654c6297ca43a80ba8565079a0061068e000c002910b126204d4b8592ff0b2a964920723ce45108015c02e96eb014a5f3cc238167326201242089637000618b4a679497200614740268d550562530cb9d85ba4023840f2c6a02c49aa92f918062f64bbe80a3172260e402a805b308a0594c97836926da00d4be480210102000c5b9800d078a17cb2dce581c93192138753682cb899d27c24eb7ae956186e579c8fdc3e5a9d46054b988beb054f2d96a750041010580a526922fdcb86992f074260d4492800701d200fc079801996ca75abae94866274214ac61691f101eb832f26862fc4a158005fec96887f680111d1258341658bbb224230a407a664949d38b4b16a65e9c5ad8065c9ea75a85db9609ea7fe4b8741ee7f54550f96875171b000a97a900764b64b7294e52d920fbcb0a8091266a2f8c01a96f9064260940a2990f06924d341c592b9125a24bcbe880110a3bd74a6334b65d2d52f974b503c7004b2ea2110d2b75311bae1cc66ec873198140970b06198b2301172f96a75146322f616b507b65804962806f16ba601401080272f3201f49909811026263ec96e9309320e000c026860d193251846478fcd09ce48c400b8d1f2eda4e949d8970504f6158732ca2f345d1e5d41c45ac45d591d523a22e9f2e9ce298320880389375016655d417f855f02f76ea6b18b31732150e172dcea0017b90a51003104da00d6e1790ee2bba16a300ba2d2cbf9800f002a0bec97b806b25563f7c7f58fe717523fbc074e5cb142384bac943513aa5e07f725a2222e3bac685921b25ee2e3463cc2dd21d432045c9ff52084d0f748350b9323d373d50b50bbb000382ed326e5a54027805d2602638cb0c929d256235a7b7255261926520c771939b27ce2cecaf7974b175a5f8c90792a318da28fc3e680d9176e5dcc6388c77ea84109800ae5a3c97d98e1252e5f9c5d78005
            (cond (Nat.blt j 29)
              0x4964982d02661814a5a8125140a622400288bb65ca73a80cf81690312084c82b8046420a98a927420e24c688d592763b50c510061272e06640dac315a0dc3e04188808c40899a45033e613dd080a03365864aa2945930024b1468892c100b64e4470a88d7081a62849cc8381319235449d4999b311a093c00b904d000e001446681cb091a1964238ff5a104c0e2900167ecb2c423246fecb6539d4232f29fed2e2d0a15372566607c0c694bb331a066c0c180072936177cb4396831edf94fd697019586ca73a80d381c301d601ac000a068c2098f692d0200fb345a061ccf6984b2a5e4aacc0b804526f60fdcc45938306d662cc69d939332f24d6cb4394df0bae188c8f9ed432c52bb505505d901ea22cc45b8177099e97492d2a00fc07a997f12de009cc068025000a4a94001943d32725f949548bd5000e61f42676000c951980f01e665f401e80253016008c9b98df732e24d4cc4183ef188a385c0d88b0903a6410c2e194d727b61a0c8f580b10c9e02b461a8c4730be003b26e237d4cb780f132ee5ab4cbd83ed33fa274c3359525038a535401de340460a8017324e000c0bc80072bee003726da37c4cb5934d07d238440d58b0396dc85a80e5807b2076056cb6380de4ce180e907ca61e49b88359314234a49c0951d290234140028aff1f432db50b5166f000e00e532d6112c01793651bd20f84c3a936d06aa6274692937d32c64d1400583f90026004767ae16a0042599c16fd42da1dd0a568376d429440cf10cd23cec16b80da401193591bba655c99c80d932be0f5402681b915de37f767ae96a2a160584a37eca994433c4aee843b00060fa4675925d1e6a16a41688034ccae85e702f60504090900f0396017f035a016c916808c4b3793172e46252400c934f1ba65cdc06799592bd60edc5d79857000bfd74a93017b0352010c4de809724622e345be97d9170a1313019600549a58dcf000e2f9c60e966b2e3e2514af383b31756614c1e3985b26a60cecc418d0b32920e0c9c3932bedba180c38ded2ea22b7c01b80210352192cb5294ad
              0x1dceb76a811680024ce5800d0d0a026c9e88e552f72547485ecbe5d2545f5c511820da4103bfae84260ce180050cfa434404993c91c9a671c0a499cf2e0a674c133844534aa13bc51586c30a0607ec8fc952d2a2a0874107890f0ecf93d6ed50023c9e28e4933860514ce78263088201441e980210022289edd0560d7a07d48f98169043e549c10097cb23ce554cba58de5fec858ae840e0a26424cc3b984f26b64c4c9a7d215885c110661482285ca42abb7290660008804126fa5b54c6492e530a2001c0018493001e01e40ef81f7009999bd000a0604007807d276638dc217800330d6610cc13936726ae4b7c095832f315e07843258e57116e23bc0f6801ecae0864125c261342109379001a320c01e96d1335e0fa49f68131337634dc3218d3111ae18649728ce1313a608467181dd065a07bc360922d2f7232142d09455000a12df3096107c9bb800b190200ecb678079025e10acc5f93b7073e639c6b793c7335a0f9c9f582232f6e001cadf863f000a34d43208d2f11aa185c9718cdf3136607c670945306561afc9158c830b3ff90c5100a4403a8003028e5a6c095842731764ecc1cd98e31ad64f0c10f885925b6611c00399a9271666d4c31983b303e07bc9af934f25ae048c0748327314e076491186431c9e06044738b9910f6028f02da4b64c228005006a4dc4b648073084a62e49d8839931c235a409499b3317a121fb2d0e1c960744471907b0b22617cc1b981b34724d6c9a592d322b6628c21581990145803100de1084c5a93ad072a63746b28125335e55640d794dd001260f422e8c41346e6894b5896a92c0a418400394bd30ba60d49ac934925a26284002806902d210a729facee032a38fc46f80484aaa8003297260c4966825f005a0014c1c8c3d2d4a3e34a34981125a25c3403593a11c4a239c9b496c13356107449d81e103ba069c086808d008f802b000660dc61d96a31f165aac82d955300d24e7c71188e526ce5afccd4841b042e33c40318939034a011d2aa25194c0692d11a3a60a40d3999b26fa669cb12800b))
          (cond (Nat.blt j 31)
            0x40d0800f30723aa4ae4935127da689cbae93e1000a33e45b98bc329c262449aa8da1000e332c724943928623917aa1d62a9e68a46ca8699192e062c0bf8b6122d63254b878067400598351d4a5714a6e988d26a3750e70cc5285638fc9ed980f34425d5c9f3cbdc21d410ecb269965282a69ce5b21d6a1b4e373c098991f1b5204f45bd8b8119e6190c6d6f54398cc04f4c568db100c99a192e9e648c2479a0d2836100c06e941308023a5cbfd804f220e1b1c887988300964d0c9a38cb9003269b48898011dceb96a85d38eb50022003400380bd000640346e48c711b460a3cc8c91012aba5d7492c819b12e200dc25280050016004b221661fc023934301b2503c8818cb5002a69a4245991f282e0ffc887800d174a001405d9a090d863acc00793cf30065c8cb138ccd0c72083448080132ab65d6c8f18ceb242e3684c8b8035841ba0b80039b2bd49700a72e3a04941b3a4c3c8018127024a00cf33fe010435c8481322a50341fa800b220bb72c50b991d4ffd74b10f521fa61c401c9335194e50049e097f52aca3fe6e905a2e26585c31481fd02370f7485511d1013648146c780a9320a008c477811b19b20474982800cc9959897006e43dcc35932f018a4fecc85940307d64eec23b8cd31af600147f9970f124607dc6a8893b02ca07ec30e8937264fb72a502b711d6003321e6619c017932b1aee03049fb8e7b127a67d4d0e9423264e321cc4981773402641c239e5d204003cd499a870b8224e448a98e1126a166400481912dca2d8c003f5bfd25c5c0c0f78d4903cf93d70d506130f1e4c7435c98ed0013802b21ee11ac00e8241121a24ac98d820931d60025005243d4cf5846931fa27b46288163edb41800a823d100a249c98bcaeda154639433ca6834a09801f262e31dc9d38cbf1202008c87198572636359c05893e71cd624b4c4190ef2f9e63dc231dd20940054916921d125205bc4828cab1a2a2494c5ec395d0dc00241aff6da084c055c005c36da1d408c43fc8d1d12364c2c7e1caec3954636408aa35dc60a9873873ba1b8001e4c1c00990df33aa05371bad0ea
            (cond (Nat.blt j 32)
              0x2202cc77996b1b622654a95934f3056620c00190df21c63604c3f8faf219e531c68788fd101223ecfda41098359804300a638b400ae69ccc468337005e27ac0168bf3000a6874ad291b92d03f50eb17b3100621d45118d6133a63e9c0198014c1ad802917de5d8448f802b0666638400f98751f4a003f6a1c63136625c5d1800910e208e46fd9aff35f61fdc0028017280e257468188ab1a0bb74cb10a1d138a035306aa61bcd349883310e2374bffd3a6c0dc10fc7a488c71f4a2294489982d12ae294c4de9809121e232421b8011c45893e7dca81098fda768bfb69e000a5e7c45493df34d3fd50213187d04a1842d086a6964c39885d1a924e2cd759ae70fc6001c5058cf119de4fce1c40e1196233c521980911ce61f7fb6a02603f289512bfa23acc4089b3135a003500162f4400689c92e862404d28986b062a630cd1e944b2f162e3442a8a033366002400aed438424e47be8d3f27026b7455b92710d1bfdb4213438d085c4eb49f289f919c20333066a6924c318b85301e68d4bc19a5d242e20d4416821505ba5fccaeb8a3d1c02362c4548887001224e451a80cc4199cb299c5cdc5d788e5137a23d48b78309316fb92cb0f85345e5df442380051716001cd2b841b05aa48444178827041e1cdca1e82d72fda5744c048a371bf636144518881dba641984988a2d08fc801f2eaa3f940652007cd149777108268f4c2d998f17fe5d6c0068df513ce0014c698bf31b92372c7b18b7330d6517ca2b82c30fde5cdc4ed8fcf04a3d9f50d5085b000d84a126d6004ff69d0660b765744ae2f653ac460fc514f67ed4546174af282fccba79a1d2ed668c4c25984f00064d8c00495c32fee2db4063620ccc628be51a3e36ec6de8f55cbea86a85b1985b1fe6512cb95e5f6d35437e409224d6f69d48661aa256e76e9d06602eb97db5150d652baa614423b658bcb9f973b316e344484d908f204e20b44208dd9106a000306160b1c034668a4baf80113076002475593ef199a572ca718e4b312650ec9ab80071b4620840018b8d05c24d3cc598d0d2a5e3d0c
              0x94151b466544ce691452afa001c45a8c11009a22f400298a91bda24a446c9565192a3bb44e6ec209c3b3c4848386444680ef4d6a98f3344e561cc6f9903ba8468d7186cb2b3a01749de8b1b12aa00144598879b6da53a87ff8d6704dc80ad2a8a3a1c04e80ee4a6391f7359a63acc73994700a62524d0f8027001263ec45c9add164a001470194032cce59fcc6b8003136e02ac04b8e850136140125da6b2cc7294c5180e5c64438870900fe3fe489a8d25328244f41aa89490036005c1c0214fcb53968f25d659ecc9ff6d43440d4c03d942501d69ac531be3004c4591e731c6227c0038dfb1bfa14ec9b1edd2a0cdb750213001301d5970d27ea5934001835912d22acc7008e7709f9937b0722585c04c8dcf01d391e535766364c6a9935146639040208333126e4774c608ff1092e3454d8580250a760054696884536fe004c8b08df1000662047c2890f13724de415084fbcd5c98d30006212c509966331ce039f074624249f69ab731aa47844e98931126a4544988930163b842a98edd4aa30920014c708d63113e5c24667984532530854217033b05f29609a843286b88b231b7e5b5d4e9082a010e50a41ad80e56e1042210626cc7fb616238e6a94c5f98c3239e13746ee966326864c2c97b9667134660ecc3589c1009ea650217113d0bff70a65742994369cc8a886b09f3fd96e33166b1d5e632cc63e54721dc2f44afad42984005c00f60e0c03c98ed001e31ac7ec8011002662748e09a97316a62c4c888a0f1c3a007448991b9002fb50e718c3317e2f2c003934b001636f4c2dedd314427cccc289e9189a46b440e800310ea4f344bf89850c19893911e6118400e350829002b13ba006f06ee63872a59618ba3f2fb724e2ca9328c458e0b26764d1c6d6997700063d9cbef880508ba245406d62be446888d5187a203400ca621fb721a1f6a69fcc4c989d2352629445c98311a324ed49dc8d471a2a63d4cb888072a82326c408899b12022b1c481800921aa43972dd4a20ce69a29344a125cb9a9665a86558ac795872ec635046d79757)))
        (cond (Nat.blt j 36)
          (cond (Nat.blt j 34)
            0x1005e16c4a368029002665a46f58eeb002a392472595591ff264d46e692590012001ca3a8e73336200e46ab8d593432000c8d4876f17922e94d108555f6a11a1ce63b546b08d4d170668741ad6327c01d80051ae6614c022e1c246598cb536666534924855b07ee014c88e99a928da377c64ee4aed25d93b50b50003304a42941688051166e1b191a4a35f4ce58ecf1cd23b2c6f28d43c6d852a8d088104408680b7008a007400b86ff1952585c1098cab37121544d9483ed18be49accd7990331f655bc76c8f41000638e46d08007213e6c54024981f333e3484a3199c71a2a3b2c68f8ec71a4634fc6929a0f008586fd3473fd9630b2d0083900524c20f9ccca967d1a5e34c4d008ca3194a38cc68680071ab23234689e4aec25d92bd097073b1a2260540128d1d1a26125b28a6164ca2b8e550036395cacb80091d7792fb097636c21d42e0f18c9233fa0d291a5634b4cfd803dca248a95192a48e4d898eab170e5f44a26e329b4661c8bf8031305e000c623924f24a64b3c73d98eb1a723fdc7f9966b27963a3c72580251c42562c327a00f403d80191f9a1cfcc84803c46468c8f0052009c9199b0d325614d4dcd8025320e3a2c91580fb1c365a7c00d993b1b7a23e4bb198bf0b1a38ec0078015002e339d8e610aadc97419a5d2e86ec9754b25d4e2312b92a611038b00a20d3518d350ea63364ec3ad40e3127de5b1cc49996f0146195416d6347f1b61cea2f2e03df01ae002cc76921132ca0e1490c8e7118ea0034040896f185248d4c668e032c9a613470e85632722260c9f685731c4200271b69d6a753a81b86928e2716c6345f1b69cea274e0b5d1a462d7c7118033435f9a2b1f4e3a64b4d8f6b322e59ecb218fcf26fe130c241a65446bd8eed24523e94a0e8c1d2d32645407a203240398961240e6b94c7d98ff075239ac2298cb90016319435d9027c9dba6a80019959283a59d460f800718c200c50d6e63dcc7d95832b0ffb70b75ff6c542b94078e0d4c7308a5312ae47f4caa9adb31ea63e4902806100426b1ca6a8c173142003cc429411
            (cond (Nat.blt j 35)
              0x2495c05b8e3b1a8a537ca718093d975388d468d53182218e73762672cce9891b13e24b2c973806932f62bfc374666f4ce080bf38064b24034802b19be019c00b80032eaa51d48308bdd003e01940c087e100c19ba1337e0054ae1885925666ec405e92c7337600a466e8065359e5a3c0339c01256e119400995eb00c6666c00e98bf257e00447268d0b14a2375c6ef9a33001e05fcaddf65fed5c0a2727b616ac95ed4b8c4c8b17a85d43b8d1bdd429443ce614b506e138a09390fa21ebc6ec811e4a659a072cb605bc4b887cf28f636f402294a300920f23179253248269a052cb2016f002a664c05480a733fe6fb772a55262562046422799b9336a66c46608f4525924b34d089965084e00bcb728ecdda95219b6a550660befd972d1147f2b9e3c66e548a000a52f4cfc8eed2c4a55c45bb8bed1e7269b4b2cdb293419292e1a3adc5b9db190443cced94d22ca2003f012a4a7cdec9b79332655cc0049c0b1206000ccd38caf2576654cca796d315a6503c01e85530056417c5d986e0cb949721da84188198907006a2ebc01cdcec3ad4001d006e56fcab5808d252e6f44db8998b2956679c0088009333e027c06ed43aaddb509002d30961eac97793fbcb32088b84348003dc190445f7c008949f0056557c040928b378a326c95192a71d9e64fcc9d904b25762afc5cfdd19044009ca28801511da000d2936675c01395af00fa6f042c499d3001fdb50d1625331a3254950f6d4b4552bb0970011002aa65081719f3a9d853a8027201c493d801b2a9e422c3d38861376a10647748cbf2b3e016c01a994f11be49cc76080211b16660c64592971a8a64bc6aa9037021d801912665534037927936a665b42bd948d3392003c3c8943d000665e4808898d2c2a2eac4729469002e002c003810e4ce389312a966ec4007885332fe4a3c9498ebb324e40dc5558b8b002b72bb0975ced29d5fdb081365c99446530815010b4cdd8925374a0016a1f696e108a65c494092851d5a64648148a9d16fa001c0028659c7ff960316f6234ee57692eedb9688023e015c9309b9b01926ceccac856307fe32f465d8711
              0x83911af7fb0621376dfec5c200e1f6e0ea0da61611243a3ee410c87e700e98829dca841986ea9a191f6a486451c813646d184812a3e71fcbcff65420cc685409aa60dc00999c3006e649cdf88a2326563ea40059c7b27fe5ddc474977b2eb7fb50b0fa1340a5e342ee8797364a66b47d68a310e7e4864a9a9a5d000a63647ba8a97fda6588ab7953715aa2b94099e297c7b4845b243a11bc236fed31c43c5c23784710265802d323a0024cdc8f9f2642270c50c861b0946694432a95152a220eac5678ea71e2a36547b29ad11e2e5464d2a92112d0a3e640028d99102fb70821302030f1a668c098ff94c510a27143e3eacb61999f1432288c510945b02618025322a6924d808a13211a38b4ad69731301a57a4ba48b9ba841088e3383a1000e3d6c2a1887b2a1e692c001967b01ea03fc036e369eea19e36e6444c0a38d510ad285fb003a3894ba094e5002600440439c61297a124c6e4930d35f26c64c869c2f26226d04d2ae54b1401247a58de31e1ffd9751309f91b6a39acd5882b5319263049928069000a42b40548b252c32023ee7614ea00ae53cc79a8dff1b9236e4095e06acb06966ded8738adf8dbd3477fd0eb0d451da66984a7e98411b7e36bf6979cee059b9609383e019f00161204d1785a31ea22fdc0199aff0b6a567c59a972f389e3d6401794f7b95248cf499e534626a34ac8c95420d44bdc97df6549443c84d1e909d1b9a5974b2c9aa120722eaedb2a4aa1ed6001131ea63b4ddf92f1373e67840018f4717da6bd484c970d0b1a3c74a2494ed024e8193001e63ccdde99db33be63ac2f292f7027e28b49699bb13396443c0038003382a70442cd860713fa05341cb970b029e3b9c5578a5b2a5e65dc07a8126c0c88193001a63a42f1910d000a6e6ccda98f137766764cee813d1456496497a92d1375e6724d10805500c2002c029f6d31c44bbc28d84251b0227e40a490ef07265c1c0a58ee316322aac1fe9c6d32e65f5c078812b2a56040c031e0024c7692e9975368dda99d731c66e54c6f81371a5634a492590eb183637846be92cf))
          (cond (Nat.blt j 38)
            (cond (Nat.blt j 37)
              0x374eab16cd2dab0a4271d012aee286cd058afdc7532884d08a1b328410a84ceff63b4409b72e95a0c0e26441768c6913278fd70b5094d103e3714804ff41884c38f7697a0ee010f8067342e022c33c8501355e015400b87f12e66003cd0180232ae60014937970b2dc6009c0059a6734c63fdc6bc8029365e5a5c801cb5429542a141718086c10e808700a2018cd0980132e5e002ccff801f3932700cd578ee32ae6596c7728da315d200144a2e4aeda5c651476c82dd35aa04247ec804509858893328e0b6c0a3e08545919a0d24ca5c04b6c801d19de6974d2c8fed1ade007cc98968d1ff2693467c863b14e629f441f9579084a0f7476f895700b252d47b483e787db53a81f49acf07de005900121914ba69bdd1e826824c049aa10fc6011ce2199fd00fa13cc3ef965d2d72082cb8c8ed92aca29f761d48662dd72d4ea551a4902966c7452c841b3252002c6788a5b07a32d4ea750f611ebe0513007e70ec02899f500ea13ac2ca801535422a8c7d6974537aa3ce400499ed0fafb75083316af04025c3c34bb29420dc5564aae8a7111223d64d4c9b151eb65b842099a4102870eba8370a4f14a20049001a6a64b9e9bcd1e623e942c68037386601b46b89b59000a5554aac8ee7352a6c4400180014927872b4bea802b348201fb0a0a3354c8b80071f3e2a5431e80310086678c033865509ba5b9cb5fec3aac6904d1e8fd11aa61d7f6e14a2cde009cd178a5f1042729c203954b06262c141e6803b079205810cb6641400b8f3b360a000ccec800d354a33649229911199e04fd0076017c465993727963c8c0149c2533be1354b1fedd41c289c0f59a3900466474a9eedd329cc0f9c79d8a5bd87310998a9cc6a1db2641cc8187ef2036275c51383df00f598f91ae22a9c0188055118264b49e08f19003e706c2658d59001268b4be09539353a0e8cb928c75da8628693813f1b0a57fc3fcf6c32408a458c8b15160bdb5f697190700f081e3367215b4c78ca99143c94d778d67153a012c2608011001a723ca97952b07323cac635800b344e0f5c4bcec39ac642465b896731f2292408c8937
              0x90312bca201ce9c9a5904aa3f8c124954901468595051601b4d57801100266b4c00e8617000e39448f58e290d9a04047b78f75370e3dc4dcd8b9901a66a0c8f980f733ce15b4d8d80032bb611d4aeb8e5f144a288c7eb8483002a22d4a4789e315de27943c3843f0cf29d39011a28c481ad36c21d42ea4050e005c03380f10ace5764e9a985d302a6b24d609841002600140018e2323ca06a473b8e0d332a058d0b16159407795d73a66604cd5f8065002a616cd63983f002370ea4331aa5000e0024d269ac915c6001458d8ba333222d3cb148c8b2bdb4c9b63707f5013e9b1135425744e96980d3573b70e776dc2463a405499d5204b4db0eb5050d01d2147c29295530a47951b63707eb02be82752b8e748cca59a970df2391c5b591d31c22286c56a933b16f60394997b1d3a954026f016e699c9e78003356e001404f95c33a3e026f39d6013cd488039129a6114bac9c59360209ecae2899702ae026b01661a7cbd39c371f36698cc3193cb35f620f40269a8f019a032c2a69ab31e6600d400d809b1fea41f4cc38011349e5c4cbb9805fa7522856a9b791e32179423b9779ba5d43b9d46102e1fe6c54a63516cf003e109c02c95ab1f6f75b0a750fb714f22abcca9442aba5d41b80aca096c0519a5327766a8c4fa99872da63c8cd4f8b690d1e5e5ce13803d34fe031c01180092d8e2aec4bd8ac3110a6a4c5b18997132a11acadf8423133b4db0a7553ec29d43eac55d842908ca10b4b798433ca7328804a6095400d9a9b006a69dc04d9a4b27660074832996f135a020ce8189ed32fe14d478d8fdddca84098b6486852f1a70747c0822b399e46e4d7880bd125202cc0589a691bde40d4bae8e17130e264cacc8dd9163e000c14a961d004e26444d68565cac78983962a41bbf258a2131792c4964aff25c6ccccad8009753841b80098c8708a2e6308170e5592a731a82b463a4d4c6102e2de25844448cb9da0dc02390a7e08ec0409a3127326a044e99871003669772a3612e2092654c4c8996300ce146477f8fc12d5e19acbb99c031ece0847b7212122a6fb48ce9b4536723c6c0148019132225de9d6d0ee)
            (cond (Nat.blt j 39)
              0x9ba73666065c47e97cf3a2a05240a3987334d62ad479895ef1842371fb6e1a238a25f04bda9b21361a5d5411a8ae315536fb4a75122f1f2e08c45c18d6562b851a8bb8c28d205d96e65104b90d9388f12f86732c7e88fa9362e5edc9fd800f2e8e6bfc9959363000e08c400195cf20165e0cd5f88ed16860a0d1f63fb682131ab7016b9b952052272cddc8fcd141224c459e919135725df7f6e90662006595ccafcb65d1d50d9747503d711ce1894bcf9af701678f9b36124fb4bd49b1902fa6724c5c88e3ed8538804b897900a7b90a71769152e3fe48da95bd13e7f7482134b6429d4406c80c8173416282c3025e042c0529ae700aa1c14327803f17a23a247d4901724466f4c730972f004a5ebce459b0b360e3fccb9d801520ce673c00987572032003cb05d4299401a46aa80091d32124c045807114b6434c587eda09c0014d518b1f11d26bdf6e14e2092613341ec85d8c02d805f09922b4c02b805d05928b1da6b853a858c97272f166bcc056a2974072fdc2084c090c58a8ab317762ef49b78bc30eb0984135da6264d3e900702dc82b1055e0044bcd9af335ee0244020863b005639d49078e4d177a6b4c08d9a0b0006757cc1f8a5701be6bac014905b2f062f4458880abc2db82ad001e1c4e1d4d601e65e5ce398fdb35e60234d67803d0dbb30a6d0635004a3e3660c9a373639b49038e45fed821987c59bb5022268042c39b352bea123caf88e79320a035402a8a3f1fe3b0841102d339e0184e9f8071145b94ea510b0d12be02dc054216a404080310c56006c73291ff1c7a6b0c08599fb0b026ccc0069ae3dba818b709875004a57b4afa88af36a239c48208b052fb2000cce08bbd144e2f444b69db1f697125965d843abb7ea1aa1792059d052a01d4012861f001e39648f98e311ef26e8c36280db08c669fc07f896b33ae15d48ff9c5f1f860014d679acb3046686c56f8af33a8666bcd3b95e323de3e046cc9b471f422bfc698b29c20dc029c7ee804f0148807104326b5cd9180210c36002c72a91ef1c5a3f8c07d99eb363e000c00289af15e211e4c258165c1468b27
              0x419686312cfe6fac0349b7730261d0c0ed8941031a062cd1380171d963b2488797ab242e5f0c00a8007300e1b8c85d8e211b9a3784bdb8f752c66538e1ee94ea147a3824dfc9be51ddfb70c51e012c4e36f48448f6f04b23f5cbf58d911b7270ac281800d00920325064e3b0cbd28ec500c66dc40ea9765030e0614d9e860736c2098cbca89fb250b2f70a7518af354e3ba41258f6d1ff32d70a754bdc29543f3ce0d8f671b132db0e551c211daec530a350f692f8e00f765cca209ea031900aa6d8cbff872f21f63ad475b99030bf23d440bc8177365e060ca1b943336a609540c68f53270608fc93b9c1334a641b476e8c6320e23f1c7b08f5f1eca3604e0d859a40299b610bee3d3c3cd97fd33121e7c0bb8175365a06040109c259642484cf9d95000650cca179437369e6d2c0d681f103422dcc0fa80c4c0279b5d0be63d2c3cb9665003a70844ce8ff737a263f44938005313a3f7cda697ed00062b7c00991fd33f228ec21480c44c4d9af3238e5edc7f3803d207e4194b49999b008200fc49384172fbe1994d9b8184c1879661003270747f9804b36b2248c0bc87672c2a005c7ed8da136925fa40079af1238a5ed76e956fdba549881c99ed2d325a440019ca10822248432f97d936621af3080b2d9745565af6a5d745a8370b4f018082ff0c0a6d2c566891123d62d9c514e52eda5d2d94a7500bec4b481db14462b1c8f2817f4b258003380e3f74ddb8035368605640ab9b0f387e5d6c9af8ac51bae36340ec801303225ebc0c297d3366605fb340a00ccda0815702aa6c3400d9c3d2eb2001c82489eb032e1da461f81993aee5fa72d882200063cf4afd8d591b122b047d181d51e825eac005e6cf4bec815302a261f4a089415365a6ca40c581cf05da253405de00b400a9b3b31b65f5c0a8814f02b6411400295e330f7b948213140d27da6ca4d8a9359052a05f100526cdcc6b904112025f4ce8c814d0296055c001940b364e6c8ce2d935716965eecd89823b05262ba455795f31aa248dc5c58f9f047205f30bde009c0078b43ba7608ba59c2f))))
      (cond (Nat.blt j 47)
        (cond (Nat.blt j 43)
          (cond (Nat.blt j 41)
            0x11f2a59ec7f797c704f750a6f16dd2db2270c27b905f1fe270f472190d5353a38e47cd886585ba73aa1cc5ac9db85a8bd78edd1fe209dce4396ab20672d70e750e751e8e4494760912b01c08007189a6b0c05e9bcb3b5a07aced2866124d6288c78e8aa9004a2644ebbdba0bc51c48909555224e33ece1896cd001628acdd0f6c32c456bc47888f32dd65ccc1e09c3b01bd800f381a02dcde29da703ca767cd449a7d3502ea64716cf381e68dcc899667368f0d96eb51901131a41ac271992d32e20dbfee9d06621926d5c92f8ecb1e222a761b6dd6a143f2d90e7576c31c44304d1c80db40549bb703ae76444c09957000e786c544965b31f66e9cc97948b000a02ec0018e6124ae3c2454a8bd33ac64eeca2f9b8f0dee286485f980b348633a431ea6d34c089099348270a485e805b00529bb30006595c0e99e1731ee6e8ca4398f3366e201485982893256611c4be803b1f76473c00f9b6736e64ecc240800d3696603c00990972b1e03670cd6028cdd8897b0f4a191c7cf9845042a071c0e29b7d0076ea6411c1f006a6a9c01b8fbf23961f247db9b63220e4534c0d93af30ae01ac0179b9f307e006c5468009368e01fc005980b30d7750c11c712d8a0014e22972d2072381cb2a973521225f14d728f6b531a40b8131a415400498e908ea096d1786035b96b532a8e738acb012a003c5408c253676002c3fa90a3dba5319a94c4e08d6657cc6fcb5d1954654821500d3cd98808b000a29dfa54ca20c5a408c002800f2042001cda390152f8e12352ffa2c5cda8920101a4864d010a6e4c3149b5314e21184a179b0312b26cac005803f3686472c068e1e8ce46972d162647f4da697f914df2d90a550007367e46ffa57f52ec85d43b8d2b84cc65fb6d6a34ae2e24a67da96a0dd2d96a5500cd40399b812eea185cbd28a0bb853288c5f8f9b20125a5e5ae14aa3882006d36f606440c79b470336513ca259b6b1f064e6c7c59a6b01978ecb2f5a3fdc03592191d9a3ad4dbc81dd031e0634da2860f34e23e247c0878b2fca5f8485d9b311c4646740738f9520066904b488f9b38620884
            (cond (Nat.blt j 42)
              0x22e3400a9c7d22e663f48b69285001e427c84d800b3ac213444f0800335c2022c84c80090e3e6d3fea5c30041d8c2e5a1d5d90a5106e9c26b8a3302b396ffa971ad50018802d01f2701cef49b9f000bb74e70b7d2f8242bc34d83b32e1271b4c76927500826bf48b1915d009e768484184e5000a424400f885709824414268806501dc802d00526e6c84f804d3b3e00fc84080f53806088c0029e67330e5a9cdc3994732860394509885537e6138c8739273220665eea14c6339a0184e269159112a13344e684bd32da1c2cdee80ed40149b9700760124e318695002a73fc56e8295000e455c7539017a75238c9eedd290cc131c041e083400291830d1e5bf4e308023003e6e445f19ad9212a00d477c9af1008671740759bf93bb60e1c8ab96f910ce006c53890f901925fa45b88a09edafd4b85049cbb25de403cd6190b9202a398c7278c4b2d56396ce338e5d20fe54acdf380ea434596f938ba00c477a9aed007e71640739bf52fd2082c104800f201a4cd428b8e8b00260034d968b6314da45345c3f65c34472dc8a896f32fae192c8798d63357e54bc00392eb216a2e5c72fb15b98d4e63481701aac7ba97d91a762dc471f9d25215e039f0d521a04b778f7338a600540089b83210e009c7939ae3006a713c06e9beb2fbe773410081ff0456002c00290030a1a00272e90e192a45041bc914705ea1904bea8d5916da6ad400226dfc5e89ac7004631a40189d87042203645679073324e032441c915b370e41a47fc9c57119e6f5c256edc398cc6f04377814147458b510462002b003a3c7415c800b000e5eb433b9b7920fa034cdf09dc3388a0884ebe905f18c607dc0fa916b000644e4f0998a1093a08649288217356234bc10d9c51043a455410f8be3033a96e3388e00240029ad701a26f7cab5913d2dbe430c64d82eb21be2d2cd578d2d16ba718c725ed39884c039136e6260c00180e3c79486990348838d004275cc00990551e266b3ce1d80c937ae76e40f681eb0cda731c0068efb16b239047408e2d13a63cac7948283
              0x23354018800910127a2459882f5013a77cc0a29c5305e200d413e9cb73c6a09cc374800f376e002ffb2e86608ba002c2869063000a7104cca9eb5238a73076a1cc6620c64afc897828f020180973bda09dc019800b199e00aee90daba31480159bada3103882cdd20a411447c080051646778486187fb3cf60b9cd9a853900ee66f403091b9396a03f900062c840129d3f026a710cf12802913560234ef1826d391669ac1319b531802096412b9e1d360e6becd7f974f391e3fa476c9ea73d466f1ca8d831d330e663c8549c332c9666ecdd3811301a22a347a78f9722b22d0ccd38315063e1a7c185836501fb80233a7a04cce209e23004e26a40459c8904c2000cd829afd2e9a723476b9ea5330a70c4b2499b9022229f45458f9300108025026270fc12f86d51982000ce5397433d467a7ccc19c2f212e591cdd183c72ee65eac3099cb301f98cbf0036008c12982510a5a54548ca8f79003e74e412e9e2b2a3200648b58007002bdb68710011c9db65a85418f8b08ca801d22ca544c0949c3704ae1b34005800900ba000c99790f92e76079ccd7997b384e06f307d2049ce1a98290d1b950c1001922c2092412382533c421b24cdb973721ea4174c0b800336066bfc8ac9397237a368c1e58619184a06c7024670c4cda9735048e09140228baf237603e5002274ac0909c2f14560224c0f8f811e4603e301fa29a40438f7f01259e190d83b6c8b6dc22c2884e09972b2c5e03db194e000c005823b04721454a7e917d000e045ce1282450d766c54d869759288a6e24e0a962d28aa4e84b9480f514c23ddc03f8ac719f23434000a0024b21dd21946e14baa80f540889c1f3c0200144c3806938ce08fcefc86b52142539c85a85412206703cd879b0735b667fca27939b1eb640a4e43863d1eb253ec0778a5b1ee201e44f28ac1112e341c4a48cf3295fb742b163d01e8806538fe76dc0869c1b3bfa08ecefa86b13626015c84c804537663014d7d804100325f5c1e4edd3ac0057f6e9d26376e13dc84b90c121325c6f6dd4866))
          (cond (Nat.blt j 45)
            (cond (Nat.blt j 44)
              0x47d3984309268df51ac2483f6e9c86617de459c00461cfc8f091f9ca654b2a542000e801b0e72085c00c9b4b1e12704cdad8db3368e000ce0d912518d661ec92f9c7714660019085a006c18d9b690d1a005cda482b1368a6084e3c986d0da237a429a99391b862b2c9018d4317ca0017003210acd8b8015368e0abce1998df20fe084c7829c0f36ae36bc18c9b670d160ca4dc19b43dc95319b725486639a6583c8f5800d3bd6420c0039cd72606449c69e800539b64746594ca1cce64c4461852d027231848449c11011e60b42ee6693cb89841d335e454c04a665576a19639a7b4ca43300024003872506326dcce6391df04060014d9b8ef537fe6d1c6cf9b330006701c62b924b143e4444e31986700028419000e0c5cdb89cc523ba0c1cdaa8679c95d43b8d99829b365e602ce3198570d76374c28f99231b5a445c8f68d2d179e0003112204150dea09d4139815138be02a4eff9dfb05120114020801f102a2cf4f4a801d1f36338486e82fd19a20c04a9b9b4f055a154c048800d000a713c8729667307e1174042982b0006612c149851b052e0a54630829d020986f3003a2cec00d8f99029e7174f1f88133d260bfc0539cc13bf2436c0219b4d0aa2023c0019c4d307a020c14e800b19be77f4143966508b6438c1398271199e54d4155803f06024b34873851907760a44082209c41378041003600647cb8ccd2a6646ac85f88113d222ce417e80a53bee436401e814d38b609ec37890cd3646001c0018faf227a44ecc25916920fa0bfc8729077060641ece89810342078005003209e4137826d007e005c7ca8ccb2a620a9c62b851518b26ca44079e8f166e0bec0519df90296716417b9df521ae72f4c269e3b0dde609414c8c5b051e4b2414b8293ca852880816005413a826b04d200ec0098f91198e54b41518c530a226664f5c91a510167a2c59982f7013e77d40a39c5505e6335c13f9cb93c6e1bac45391c920ce73140039069258a44d414a8102413482670072004c0088f8f198a54ac8d182a1
              0x40169279313673ccf6c98af3bde6fac0429a3318be59fcfd29dc73b7e5e5cde1e4a88445fe4b149d651b6752c6f179b03fa765c0089d5f2f46016e1ae9cea96ba73a891c91f3230a41947ac925f3b5e40142699bb3000a38fc08991cd1f62636c8968fdfc5d862a88ca8126ce739a272f166f7cb398c5331b6778c62f8ce918d24d5f27b6daaa82d41bad8b506e18960081343e5e0cbf38059003249946259baf00de6f5cb35918f18aa776c4b78f391c5a4d3c00a800deda3109b69cd61fea400c6c4fe5ca461947a390d53742000c62d8c59268a32748b08123471592fbc5d872a884f81224026800d24b230fcdd195ff3796773cfaacadd18d404d490f9d951e7ec5746351b97212a313c9e78e2301ee44df176d8aa20260915221e613c7f18d79000a80430083972ad124d30de731cee19ead000e0164d038c333ec26e5c88d95ff2ce6cb306555439ac5dcc00c611dcc7acc2994229e194de30ca72f4d72800b3b7200d4e44958d2b2a2abe5d4ca11f65f0cbd99b2f070e4194d079a072cce707c1a8922365322858183db36c2403438a90c7c65308830ba72d4d6e9e9b30e200b4e40801b18460194002b2cba1542a941bf97bb023380293d2e61b4c2c9cb1002e307c009e5ca8442204171989b2b1e295ced5915f003e60ec0048007184ffb4e433009d15520ee422ec32d395c6ddc0059101022f804b007258d45288c291f865ec472c9a252592045d149e7a34dcb9b8f15222d4fb2fe9ee258bd97f51708471ca6724c5b594d31953db70b100104abf9bb310c23f84b0d9b431ad232748799b8f370e723ca6594c31696533ce3d922f257e1ea4727edbfd25c2d94089e00f400a885d05d3d97290c5b1487d92a111e2b2c266cee56e9cea1f6a5f748749a692cab2cb74570c25965028a5c99e1cb7458c0d980b36fe288cdff8d592c362ddc0538c2f21165d0c6ff8c5339fe6d6f2e1c6c87d43b8307a4c646e99a9923e2043b0e8a00a4013802506720ca41119b2736ae6d4cdc99b7736ce3c5434d8dbf383e69fc0089d673ab6436cb2780073cda0034eed8af1222e745c6e8981315b23544001926b184e31dc50d9c27)
            (cond (Nat.blt j 46)
              0x1027f80eb018218e40079d6d37e24674e729ce93e5e3a740b78f21256a4b840019d4927d264e4836804d245a7104b6a803a40069d6b02da3c7c95992df20be516cdf7919b3e5a413eea11605fa70f4c2698492da276e48ef9e1920be25f44fe9df538422de481c993525a247a48f28200427b94573e0a7ca4c87801b003232fcb679db71c0a41749138cbb276793db4d500050006498492f92e116f20c9c6b9993518f247e4e6c8703ce0592e715ee006ce9d9557327e211ce698479c9de925b2446703401ba02ccf9080b53c6e638ce9d8087196201cc06580492c3600d400f944f18067bf4c83edba3c32d40c993a5003674a40088e032d8a022c829e4f53b54003494280a7195e76acc6193a7000e004cb419c073806533fa9ff52ecbfea8a825b3fdae4331bff865d72b8925924f0dd79833000e3bb438327044abcf6bfd25d93daed504a04921e4fd43546fb4a428640cd4b954f304e703cec986f30a0e45dca59923f37de11cd38624114022800d31d22374730800327122d9c005802f4f6e80073a16000c84a895b374e608cdc79a9f34f63b7482d938b081e4aa482c922b08218e19cb8fa4b8dff86a34aa2981d380a423c70a85ccc0b690211cb673fc846971b303615f139d250a4002908b12a26064dc29a8d00062d6c63a971939fa00b11bfa3754822904f0e108e0d37ea2ee7b63e92e264f2db08750e4d005484bd002a020401f8b4d169e025cde5807f236e014c020928d315e741cf019c1b3dda396c09783b3160663dc00588bd205e36d49959893000a42048188e0737ee6fcca9394df39ee000cc1d9c6b2e1e13f4c0580333ba6187d07c26da41286602cdbb9c8734cf8bb0e750d6730ba3afcc18cb25d0dc718c15f25774a088bc5000a6fa4b449017212247e4d78980596ba42a8eb79dbf000a1eb71ef25344f6990071fee0feb28162bccb4192550d964044ec3f5c32c4453484491f130e23eec24f914508a677048a191a1377a003489b81ec404a84a90056020c03591a33a3601b401f8c69
              0x800d3eb675f4e208009000a249c8d29ca935526654f3c9da51d8e48b46cd930f25ea4b74f888a99198234fc9658ce3238e3b4492f8003292224cc87b8f39137a6214c048ddf24f23cec6f58de3041c99073eb275ccf9c933724366b7ca61852518ce620cc7b9c433c8e78fc71e92eb21fe441c002820cc08d852f106e6644f3a9935285a25ecb8a9f372e527c34e429da11d8648a469d92c719be2a548e18ecd24b66b74a60988130fa2004e208e3b3c8a43f717698aa008b81150a567d4ceb89d752d1a7664e9092592e224bb4b449c85390271f46c984e33e8e7ccc1f68e3d0e5a376ceb094893a1a39147118ec9261a63b470b9bd51bc61f513ae65a2c4c89c6b30162b6cd4f9257008985273eae721407480373b2a70648e28015000e71a4e2e8ad9a8cba4a8015962f24a675ac5fc940f25fe6d3ceaf8f1f212e38740299e3b31f6626c76181952727db7421315450ac60264021a147c290800f0062763ce0991bf3a2e038cf438f3d2dee3c6c8498e19249e2bcff2a5231ea0014cae88eb069a32dc590e547f25c407cfe59c37385e616cc3598e325a678ecf19920b241a4824e7f8cb30abe3aec97f8bd7225a385c020e00acec49c0d23725bc492480093a223cdc78a9f4b3ac22fbc0019405241e4f9484492c324964f44e1a91bb028c8e1131de422c789995f32c6656cd77874739e679bce7d986b30ce637cfd690dd3c5e0d0cf0593d3000a3adc9c3808fc5da82a8a8e8be1116a136303723a8c7538e61386e0cc401fe14440119d81380a46c4e7e80d53cf27d0c06b9a1d002a004c5838cd3018e0334c74801123e600148e4995111be356c9009d4d1953b70e4331cf315ba16e5247a41cc48d9d5517c60014cac9ae53cca73c4c6a81b3183e0ce4aa896c13a6a70c427ced3fda5c16e1247247ace7a891727ea47fc9598d3f0a0604fce1a985d3b92001ce10dd3fea5c350fb3eea2a16261e3c203246943c68859007780c700260314f349d7137ea4684002800319866834e769c452c5a02bc053891f05698009)))
        (cond (Nat.blt j 50)
          (cond (Nat.blt j 48)
            0x49458fa12e0244740079ca93f4e73749ac97752042445489795ed245a40a48139cb93d024bdc8ecb14c18d441c480e9e2b20564084814815ec0b39dc528ca07ac5e099b528aa764488c80413d4a67e40839e0d021610a4d2e89a32d2a68b4837edd7525c75ec526924d280e4f9cc6dff522c79e4e44846923c6057502c2079401d9a7f3b7e517c5dd99af289e42bc9409a633b16444cfce9cd337ce789d01198633a866c2c8348a11269e5a6cb478fb5db8608081849325a66c847f691c7020e7194004800b1032778426f84893a42057102ba76ecfce89bb39767e64e679be328b63694adb95af2d26512c9a59d87cb94388b44edca2c03f42268007221656fc8e0810138bea73085518c1539742a84079dd709aa11fce8b8054ca288d9b3b6256b4a209d7d2d0203dcfc78bfbfedba098be78ba5001a000c9318cad1cf24f2ce4b8c5b02b1896f00527854d429f1dedc7688be5e3eda1d45674f449317001a27ef1cc422000f2e7743706c7cbd58d073b1e18ad00064c2c003679fc98d9313000e2e9c39622ea42b48d01186e013d0aa2696c00b9e033cf6673c06e9a8b358e7c6cedf9d4724fe5cdce2196af34c62c0ce498f6d234a4c140059993364e0024acb958f2b46129c877939f3a9e001c64c91b526124c5c5d58a59c97db4ba5f690ea26162e7c026e2e2c7529c6d06ce0549332674ace3981ed0c16439c995919f3306054502666af4eda9c393a7a5cb457c9c891ec64becb5290993b1a48341ba8cdf0a027fd496780073a52407ce308c9fa8314a0c40e1f06285c1348317321a3274640804b4ee18a113a562c34cf39a1b05ae75ec45d8d8b05b2716c000a79a4e908c391b4a367419883210c074fb70b50049c42180153ec676140018dd3022a4764b4ca01f3a623974d588049400980113ec2760c4c09c47001e79fcd5789c5001624b4c0380072d2f2ca6f00cf262243b4c269c8d39127214f269f3f2baa5804af09489255e0fdc8f4911b321a5fe40018ed11d5a3c04782814d476990ed1daa43f4106e20ec08f8533
            (cond (Nat.blt j 49)
              0x81ad3c16014401d8265010e7bacd1f814d00066a9c237949b3976775c90a964b39f6486c0a89a772db609dcd3984a13536771cefd947b345e306c913929532460a3cf67816f446381ab3c12013c01c8263010a4644a549ac533fa7f9cff59ac93dd279b4f2880172c9259f481c9cf933aa00376a1d6dba808dc48199362216c4c8892af10ba0b4c9d1936f33826ab4856849b003a001c9ab8f533cea4de400294591ae24ae470398e5a87d41b8089e364c9c499b500360217399e732c6b58f6f270e019f00f27b74efe9fdf005a7984d5e800b001279e4021825739ba52740bb9a31027e26fc4e49209241672b49b3946d174e35cc90b8007b96558b69934f19c24a1c16e9b3b149a766c7f88ae30d9a000c4829dd736ce1b049b79e6b0db8821526da79a4033201ccf6b89c3240a05c4fec9e5b0006519c5d09211345604e49019ca726c2521cf399f47088a0b1c2d3800f3bce4a0cdb78a4926d63fb4f3386c9042616351ada301426b920d00ca806f3da679bdd48463cfa47ec482904f2faa6307b25927520187abc395085c5f6ca2d857100c596c93c6258a4b2e901939b266d40059b1d333a51e4a1e98b91af64d4c001938726e26a440b360624ced80633d8e7f140bd883f33a6058400193553c8e2e449ff8f991b864d4ce5986da4fe1900f00261fd451b9359b7ca43a8f29db98844064c0302587ce678ea92d4e7ef402d9ebf02b276ac08c842d25262f84c5f8be3000a26d48f59b63da8710980c798e917ea79348a393471fa64d445f8800700be9ccb3f72015cf5d9c8323ea4d145f580050006792c9a79b5f36a6162cee58062c3d785893b926d209c2f940289eb5029e14cc6eb84091a965114aaeed42084c4d04111e161c0b99dd13f6651c4d48804d22b27ac489281f721ea2f34ce09a7d133a5184860929300260034c6e800923b6477cb089cc123c278d48009039000a3a6f1b6e56a20fe016f179241df6ebf92e23c64794e4984ad24fe464409b815fc002804535127724a3481ef178a66e4a2c90b9
              0x4c999eaf325e036cf9f9f5b340e5accdcf8a5d2ee675ac01993ef27ae4ff493493c93d7e6c1c9e680051b764f3c8d98285156201349368c5b20aa7b2fb6a4c66007e01fd3406296406b9f3b3ace4f4cf5d93c92fd6317f2ea0e143678c49b693e1000e7b2400188c7203e6ee470093cd030580d33e6e2864d0f93d33786774ea721cea00867b04397fb90e6337ec398cd2e6451e2920267ae7fb2106620175390875017ec0f49b0701867abcf939e47404a68ecead808d3a4e01dc150800327ae5fcc8c999fb2cd61374f0991373a6e4c249d2937525e2227cdc3804921424e6496d92fb189605fb03ce79140458075053e749501394e5360a0304f9281bf140e00ecfbe8bc3191b92c4500333d7e7a9cf45800b00925c6e5aea16a2afa4e54e7292dd2756001c0029de10006314419192cd1a5252c45498db7206e2ca4389804912967874dd68707276a7ac401767c7c0dc925724b21d845f4823b295e36dc2e2a67e4dbe90e524aa01dd0bde78ecd17a019016e7c6cd37817d039e11d49728893007a05ed03b678e4d16a01729b202d4f8c81b33f327e242678309000e15dcb4e966d344a6ef40e69a053a5265149718891274600e4a46846d1b5e001400192ed1e064e2c01d880540329917274a00d4adf8e390ddc8a87275240acf52870703ce01d5402202bcf8981ad34ce05d44ff94c3090200440028dad2946178c48f9ce317ba788c9ce924d00062a1401d90290e0a12bd00b65be403a277ed0088a2f1b4e4c8c61f8c4139ff5282718d126fe4b04c8292e1272e64346188c43210e7a749d0b995205c38b6e769ceab97d41b8258994b885401c3038a80145119d23296601acef79c4bb97da4b825a965100de4b54f08938b273a1744ed28a73202f2a62700070b4a653cca9994ba05573b487504a52e4f686eb94da1b824f994a085401b30362784402b804104d60234f789aad23fe5284eee8005094e69f40abcba914487c9619cff094601af3c1a11c4d54803d295a0224f7696e53a0a4aa490e815304f269d4d4e9dc93bfa51f4d188c1d05224a5c))
          (cond (Nat.blt j 52)
            (cond (Nat.blt j 51)
              0x1273641b4bd783d33b1e1cbc0019eb33d5e4ccc7028d8b27ea3dcc096812f0d568045297236cc0cd20114b938c3104b7806b022e6524096923900626964029800328224f7cede937340de56e412da09443328069005e695cbe197bf00a254ecfd5811515e265fc0959237323e651ca2692b9e653288a0b9b55002e2bfc850dd2084442843bd90ad011a1df4c8f80070a424ae4a1b91ff34ee3f5c65d955f0a82024452a8e230006556c52b941d3226507c32fa03c42998097000f729b0370eed032d9f0500be042c57381213f0a29cc003a0632e0a5c64b4a9559284247e452786111dd667e4ca6042aa9d843a8f868194c02c81053226691c24e97b3008e7e6c57099733dde2984ed58007dca9419bb6a50661212325c1608df73ce64ebca11804920c27c2cdfd940f0d2084973f2a021c01f9f051bea00f415f8c95011c823700a203f456c9967286a6cfca00992f002e00e47b09a3f2f56770ccb59ee702267ddc004800700067bdca07850f3b461a3d152677040889f752806000c01d9405102896f32a8e503c51e8ef50119864715a66594f709dbd941a80b8caf9299346e2a34a8d9f8b324e1414a0d800924da4ff494e95c327fe478c8fca04d1f76550c2928a391de2502ee5f612e3cb25b954ae506a000f6bb087500073b1a3f64045218f4a12a0a525227b9c26b93ff3b26762cb7d96ef23b647c47d98fd7edb528ad7690ea011186350076039c5619951323203f4f749b7140027d840fd9ab503867e64fca9ea53c5a4d9408692e5cb96088840925d368e4144cdf9187a84178819cb1540dd8ca6317e4a9444caea084296a410a8f95810b000a00245199e4b292e35c40019e6f25de17dcd4f8dc1276203a40758642406f966d01ba38840422760e57610ea2dda3f546b5800b3cca51c4d328187c1069173286274ec9de85010c8200241c38e7f3a86795c0018db918c2799c6b49a6328de061d01ae71543308d551ada36e4124259bf1b6e96a38a219746a08186410291b723a259af1b654aa019e2c0cf2e9d2901f60615040200640628aa1
              0x32b9507519bb228a83a46ef8e8327fe580ceed93933df660fe5ae0caa95b832a8fe59fdb34164c7c43a93c9264a45a47ad916b22da02a7004e00b50589701207a1844eee84d7000582a5313e001305462e1c002e0a86e54ce0009829d30ee001300363554003226d414ccae531d40015052a764c00260a4cc2a8004c004863d000980190fba0011000a13c4002a002c69d8005434dee54ac00110d33db9290003434a901d000586930c5200090d2236e4000e1a3c91580014f4b8000cfec8264413a814f24b6002c004800305f242ac002943f013980053da205340048f7d2bca824c125938318f6016c1309f39353a06a472681af013880033d9e09240a58007270201647bd95e304be7cdca3394f3357e5a9c8e19dbb285a098b04de052492a8005a965087bb95df4112775ca2182451a223af4499a08d26fa31d412d986b3de61854f999bbb34e606350258181286e4794178946317064704ed385bb1c12026b0cfe19f40a29f313f526bf41058083377204bd0248b0b32c2666400ca00d2f425f04b0297dd3722426c03592a720fe4b4c9d6800b0006487400a9ec5268a1934d7a8e17280e04fc0a0809a44c28009002e802c308824102867e9c040812d2c064a94028815f35f730a4d1f6d32ba425c86390bb162e7cb4ddaa0452f3a019c9d48b07332a4b3cbec907b370b972c701fd37165eec10296cb3b4604c4f5f933fca8fd4b89ff9b393b1a04dca729e5900b6097d04c219d43398079001e800cbe9813b3f3e0494afd929d370e2c04cc7995721224b24d7982010c1208e40248157001b92a491f5d217e42cc5879f25375a80f4bca805f27427c44839d4a99c7a4ca409d8b000a483c17094532d8643ac8d886b33b3604a61d4de27ee01546eb9eb5083a054c2159d81085a4a046959287079a7dc421d99d104ba82590cd601c40039ffb2f9604ccfcb811d2be64a54dbf8af9330e653c84492c135d607e430082310082053c0029f1f374e80dcbc78059)
            (cond (Nat.blt j 53)
              0xedba2c60d4821801ec17a80750006813c0098d9d075a65cd07f908b0178804f0e0a0bcc03c8073002284bc00b9fe135ba7ee44b99e4912ca637402194350b5e0014f7483ab41fa322484489513c5276c4291846d35924034f949a7518f664e69cb6c6e34a640ad01180bb403a805300960bbc0378a0b12de7914c6c94313dda00340099fdd35b27ed4da68f37066a1bec16f82cb279b9750511e2b358e808d00f8b7f21072b974551025431e7fc6a084e07f63d272dfb52e2a1a36c4a949da11e6b0b4e6551e0f27ca09ff00920b8c025800741727d04f9ed43294269400194b735ce005467b8f713dae783c9fb8016c16f805500760194f9e801f200e82e4fe69ac9164a4204f269e493c825e447ca9421001c806300960b74021805300c21bc44fc801f416e7cec0098191002a783c00b801d200a0014a599e4b3c8e3d671f6e12a2f1a23c4a0e900920027b44007e27d4376804700ba1bac02c82d9008200dc02f801b4166003c0c680113c16004c8f79f333e6e2d44d6f923f0a36126c7429ed795cba3a8a0ca1993452785425b8ba300167b34202800927da120c9eb93bd1ece29944719f25090280544518f3552a731a88b984a51e6aa5462155d1ea0dc06e1009e0b3c4f58e7b3c1a4194efe9df919ca3c74a88827a4370803b00a2014c166804d0dbe00cc0209f271cf2782c287a18f3e4637fcf959233414f94ec1017fdc7458efdcb2e21dc477459f8f391e83db7fa970d0140967c3c70a9def95cb83a87078e2f32da7e145e38e313fea7f94d128507111e53048c18f3917a222243c2e06b40ed800d4369803f057e010c022a0fb3c632b90875125d0016784cf079e0b3c065fdcbeb973b19ce7c2cba3974b95c873a817683e9000bb90871eef041a003d2f430fb68750d5d32660033004e1b1401c800f056600a401e9b0516562494a3790e31fb64c877290e12ce7dcc0059def06d22df4f5383df361e4ee4d659c4f3c8e09ecce19f7f0006186c82e9ddf3bb639ec83f94990360802f055e00d40058021004a00241b39ea5361a4edcd64827933827df48b39b01
              0x4000a000d03e8001400580dd1dae000500166b34000a02cc3b38ed90006800b005e3a7c001a79ec001a00cc00d8ecb000580c3069b2a768370002405e803b284600093f2200090196008c0408001c06480211f7a0005003e031c1fc8000c06280251f6200033e66000d003e02640038009003600bc00e833b07020e7c273dd3aa451ecf339e630736845d089fed22c7fe4e3e93a52bba0b6cfa2973d000180b9004e217c003a023c05280250132001400a8029002e02e404980b70666006d0469b3902aa7344d968f133f220544ffa8c1b283641fc9d09187420a0b5cd548be33742815420184093e826f04ae895c105a7975fa9704053cb600930032008404580a1012a0044012832f0136004c05a808f0166005c05ba0b9391a3e4ce448007366a0544e669f8d3fe2305c9ce918305a76ea6511aa317ba6f3d0278f1d08063be7b25c60a2a00af011a006c0568087001a004c00a800b01520ca47c69f1f4166720cf93885306fa13541b99e573ca6016cff58f773f06144c9cb972795c753a80022799c001e84b4001e1ccc03880034f388003502d8003404698710005808b309e000901166224000e0264c0d8001404b98290003807d27860005061e0bf400067edc0616020438e808b00ce02540179ff93fa26bd4014801940ca6c9416a80133c926344004897d31ea40cce5482fb343a80f4002928919fa3c240018ed505ca3becf1a98a50184806500fe023c0448027005a7f3c00ba063000e40c417ca03b36460b4ce539a1b95b732a8ffa919f35c2004c0079e45319a414cd789e351ece6286dcb506e0016007900ce0c0c0448083001e002cf2098c9209e42640088021427e79d495180273fe26bb4fe49e512f025e24bcc9f51ecb75886e5e5f6d25476e4d6a9a913d821b8ccb2db96d0dc697e572dcaa405a005d000a001d0298f41))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem caseCertificate : empty (outer [] caseBlock 54 400 55 0 start).last = true := by
  decide

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4]
  intro h hp h678 h789 hLeft hRight hBothCaps h456 hBothA h123 h478 hBothB h234 h111213
  refine Classical.byContradiction fun hc => ?_
  have hPins : ∀ r ∈ CC8.pins ++ ([] : List CC8.Clause), CC8.Sat (CC8.value h) r := by
    intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [List.append_nil, CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · revert h678
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hLeft
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hRight
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert hBothCaps
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert h456
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert hBothA
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert h123
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert h478
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
    · revert hBothB
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v3021]
      cases h 2 3 4 <;> cases h 11 12 13 <;> decide
    · revert h234
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert h111213
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
  refine CC8.refute (g := h) (extra := []) ?_ CC8.caseBlock 54 400 55 CC8.caseCertificate
  apply CC8.premise_sat (g := h) hp hPins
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
