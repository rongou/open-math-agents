import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/baf544d789489c1c21b792d8b5e9296db0cdfdf2/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.lean (via LTS Wiki)

/-!
# The third finite packet case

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
   [(3021, true)]]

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
  (cond (Nat.blt j 28)
    (cond (Nat.blt j 14)
      (cond (Nat.blt j 7)
        (cond (Nat.blt j 3)
          (cond (Nat.blt j 1)
            0x3752a110037661942200c6cc398440189987208801a330c411007dee8842200f9dc9084401ef982108803d74e42110079e5c842200f1c39084401dfc62108803b76c42110075e58842200e9c31084401cfb52108803972a42110071e14842200e1b2908440133fdcb48025fdb969004afb72ca0093f6e5840123dcba68023fb972d0046f72e52008bee5c9401a7fba9480347d75290067f6ea5200cdedd4940197dba908032797521003ef72e1a007bee5c2400f3dcb828020b930e1003af72d9a0073ee5b140177ba966802e7752c9005beea58a001ce4c3040035b986080063530c1000c6e5d920016dcbb040029a976080123b0ec50023761d820044e43b140085c87608010370ec5001f6e1d82003cd43b140075a8760800e202d661d92003680b1987628012fb96a50049eea55a0091dd4aa4011fba9528013b30ead0026661d520028c3b2b4010fba9448021775285003cfe1d160077fc3a1c00ebe8745801cfd0e870038f61d16006fec3a1c00dbc8745801af90e870034f21d060067dc3a0c00cba87458018f50e870030ea1d060005d4320c000ba76418000a0044000a002c000600b401621f43b22400ab876418014f0ea83002e719506005adb2a1c00b1b65418015b4ca83002a6595160052cb2a1c00a1965418013aeca8317f6e59940013987348001f30e65001d61d0de0003cc39340fd30e49001d710c8e0038d2192c006da4323800b70e82f0015e1d0560029c3a09c0065654138008388627000f690c56001cd2189c0035a4311800630862b000b5d0c460016d210ac0029842158004ae842b000de0c8460019b9908c002f6321380056c64230009d4c8560011a9909c001f532118003600650c856000b80154321388fa1d00e0005a1902c0007432038af9fe2f85f93e
            (cond (Nat.blt j 2)
              0x7b50c86601f783edfc43219807d60fa7b10c86601f383e5dc43219807c60f87ad0c86601ef83ddcb43219807b60f67e90c86601eb83d5ea43219807a60f47690c86601e783cdca43219807960f26e90c86601e383c5c943219807860f06a50c86601df83bdf843219807760ee7a10c86601db83b5d843219807660ec7210c86601d783ada843219807560ea6610c86601d383a5072f0e8643300e8c1d082e376432198073e0e741d2b2a190cc0059fecba098030bfd4ec1300604028e5d3b04c004decba409800939750813001172ea04260060e5cc084c00c1ca9810980073974e213000d72e904260038d4ba084c035ff874109806b7d0e821300d5f61d042601a9e43a084c034fa87410980597fdb97100b1ff72e620161f6e5cc40353feba988069ffb753100d2fb6ea6201a382b3dcba988055fdb971100aaff72da20153f6e5b4402a3dcb96880667f752d100cbfaea5a20195edd4b440293dcb8688051fb96ed1007c7f65da200f6f6cbb4401e9dc9768803cbf72ed100787ae5da200eeedcbb4401d9060f752ed100907fa1da2011efec3b440239ed87688046bd90ed1008c7721da20116f5c3b440229db87688044b970ed100887aa1da2010eed43b440219ca87688042b750ed10084412afcc3b44020d04a3b30ed100824126e4c3b4402050493730ed100804122d4c3b44022bfdcb588044fdb96b10088f72e5620159fdd4ac402afeba95880557b752b10084f72e1620107ee5bac4020bdcb65880537752cb10075410ccc3b2c401ffdcb948803f7b97091007df72d9220143fdd49c401efdcb838803d7b96e710079f72d8e2013bdd4b1c401b103eb30ec710076f72d4e20135dd4a9c401e99875388026330ca710072f72d0e2012ddd4a1c401c3dcb928804a7d75251006ef72d8a20125dd4b1440185039330ec51006bf72d4a2011fdd4a94401bd9875288020b30ca51008ceea4ca200d8cc3994400f9986328802ca06a661d86200c7ee5a8c401a19875188033b30e631005540cccc3b0440213
              0x817a7b21952602f2e5c32a4c05e1fa8654980bbbd50ca93017676a1952602eae5432a4c05d10673fceca930173419afebb2a4c05c90663d8eca9301714196ee3b2a4c05c1065396eca93016f4192fd3b2a4c05b90643d4eca93016d418ee53b2a4c0269ecba819805c3db9303300987b2e9c66014ef6d4b8cc0299eca97198060bfceca3300947f2e90660126f65d20cc0249cba84198058bb73083300b072e61066011ee5d3a0cc0279ea97419804ebb52e833009c72a5d06602afff43a0cc055bed8741980aaff90e8330154fb21d06602a7ee43a0cc054bcb8741980a8ff50e8330150faa1d066029fed43a0cc053bca874198040b974c833008072e95066023ee43aa0cc0479a87541980a7b96ca833014e6a595066029aec32a0cc0531c86541980a5b50ca833014a4148e3b2a0cc0525051b4eca83300767b2e8c6600eae5d398cc0211ca97319804fb8eca633009e69d94c6600e2e5d390cc02c1fe76219804dbceca433009a71d948660132d3b290cc04ddfed4219809b3db8843301357fa908660268fed210cc04cdeda421980993d94843301317729086602608195cba42198097bd928433012e76a50866025afe4210cc04b1dc842198095bf508433012a7aa108660252e54210cc04a1dc742198093bb4e84330126729d0866024a849be87421980922125f61d086602468493c87421980912123ea1d0866024284a10412eca84330125fb70c8660249ff5190cc048ffca321980917b9464330121c0a2e5d190cc0483ec83219808ff9706433011efaa0c866023bed4190cc0473ed73219808df96e6433011afe9cc8660233f53990cc0463da73219808bf94e64330116c0acd4b990cc0457d873219808a790e64330113ea1cc8660225e4b190cc0447a9632198088750c6433010fc0e8fbb190cc043b039b8ec6433010dc0e4d3b190cc0433db532198085f96a6433010af294c8660213e4a990cc0423a9532198083fb0a64330106f214c866020bd42990cc0413e7532198081f8ea64330102edd4c8660203d3a990cc04038753219807fe05b5d94c86601fd83f9fe43219807ee0fd7f50c86601f983f1))
          (cond (Nat.blt j 5)
            (cond (Nat.blt j 4)
              0x21c8d909d06e03ef8571632741b80fb6a64e83701515949cc6e03e98565632731b80b1ac4ea63501f250cb282e029abb2e085c07b3874c10b80f7a8658217015e5d8a902e0292bb2d085c07a3874a10b80f5a865421701665da90c2a02cabb519054059176a410a80f372d4421501e5c2c4bb5108540787741840b80f06e85021701e350ca042e03bdba0c085c076d431810b809e2ca4e817014458c9d02e0286b193885c03d109cacae86150138595cc82a026eb2ba08540529627410a80a4ac4e621501d7c268b2b908540499fedc98980933fdb731301157b72a5e60208ff65d24c040decba84980903fdb309301207b7261260240f6dcc24c047decb9849808fbf953093011e7b2a612601f8fe5d3a4c03edecba74980853fd52e9301097b6a5d260210fe54ba4c041deca974980e17fdb0e9301c1ffb21d260381fee43a4c06ffedc874980df7fd70e9301bdfb6e1d260379f65c3a4c06effea874980dd7fb50e9301b9fb6a1d260371fe543a4c06dfeca874980db7b950e9301b5c1d2e5d43a4c061ffed864980c37db90c930185fb6a192603098395cba864980723f974a9300e37b2e95260302ff6c2a4c0601fec854980bfbfb90a93017e7fae152602faf6dc2a4c05f1eda854980bda0dc72ea152602f483e5ed9854980bca0fa76e6152602f083e5cb9854980bba0f972a6152602eeff63aa4c05d9fdc754980babdb8ea9301747b6dd52602e6fe5baa4c05c9ecb754980b8bfd4ea9301707f69d52602def6d3aa4c05b9fca754980b6bd94ea93016c7729d52602d6832dcba754980b53d92ea93016976e5d52602d0e5cbaa4c059d06bbd52ea93016641aced4baa4c059506ab952ea9301647fa1d52602c6f6c3aa4c0589fc8754980b0bd90ea9301607721d52602beedc3aa4c0579cb8754980aebf50ea93015c7aa1d52602b6ed43aa4c0569ca8754980c5bdb8ca93018a7b6d95260312f65b2a4c0621fea654980c3bdb4ca9301867b299526030aee532a4c06110593974ca9301837b6595260304f64b2a4c0605db9654980c03972ca93017f7aa5952602fced4b2a4c05f5ca9654980be3db0ca93017b7f219526
              0x20725b98c43b80d4374f887701b76a5f10ee034cdd3621dc0695ba5c43b80e82ecb887701d85db294ea0344dd6429d40621b9c743a80c3b538e87501866db1d0ea030ad363a1d40611b5c743a80c1b2b8e87501825971d0ea038cbb2da1dc073976ba53a80dc33174875017e65add0ea02fac35ba1d405f195b743a80bdacb6e87501a365d6a0ee037cbb2d21dc068597a853a80d032f50875017665a9d0ea02eacad3a1d405d165a743a811f2cb30e7501725965d0ea0334d4bea15c06d5765ca2b80c43751885701976a5f10ae038cbb5a995406c5765a42b80ca32f50a55019365ea10aa0258870976a542a80e0aed4a655023259661caa0497c3a6e0dc092b874db1b80ceb731b437019a6613686e048fc3a6d0dc0931654da1b80ccb731943701786e93286e0487c3a650dc0921654ca1b8122f66594370244dccb286e0487890d432ca1b80b93751903701716e9f206e02e0dd2640dc08e9a42c81b811f623e50cb206e02dadd4620dc05f1a97c41b80b5b74b8837016a6e93106e046bc3a620dc05a1ba3c41b80b3b745883701a65d8b106e046bd19620dc08d3832c41b8119ee6588370232d4cb106e0466b2a5d0dc08c3632ba1b8117e22f50cae86e045dc195a0dc08b7732b41b81166a656837016b65d2a06e0458b2a540dc05a5973a81b80b432e550370222650aa06e0442ba1540dc0897932a81b81126e6550370223d8caa06e0445a99540dc0887110a8655037021ce1d29c6e0442b2a538dc087b932a71b810cf0e94837021e5952906e02b6cb9d20dc0629762a41b810cf26548370218e0ca906e042fb99520dc085b632a41b810aea6548370214ccaa146a04279953a8d4084b32a841a8109aca930370210d8ca606e041fa994c0dc083b10728653037020dd8ca5c6e0419a994b8dc082f105a8652e37020c5952506e0413b194a0dc0823532941b80f4ac530e3501e854a61c6a040b879d329871a810266530a350203cca5d46a0405994c20d40807329741a80fda1fcdd0a106e03ffb99420dc07fb632841b80feea65083701fcc3f8a19410dc07ef0b02c64ea370156594dd06e02aab293a0dc07cd)
            (cond (Nat.blt j 6)
              0x1059888adbac876a8165b7390ed502ca6a721daa0450e5d73adc0b4fa8dcb5a816972fb96b502d1e1f72d6a05a1cb6e5ad4088dbac875a8177790ffc9702edea1ff92e0480dcc7ea5c0bafc87fd4b815f38ebfa97021d72ebf12e05d1f43fe25c0b9fd87fc4b8173790ff89702e5ee1ff12e05c9d43fe25c0b8fe87fa4b8171790ff4970232663fb12a05ccb2ff625408cdb98ed4b816f790fda9702b07217b52e045cecc7625c08bdb98ec4b816d7b0fd89702d9f21fb12e05b1dc3f625c0b5fa87ec4b81553aebd89702a961d7b12e05b4c32f625c0b4fd87ea4b8169790fd49702d1ea1fa92e0548c3af525c0b55c65ea4b816a30cbd49702d3445abb2f525c0801cbae84b8107b52fd097029e69d7a12e059eb2f6e2540b3965eda4a8166acbd9495021a6e63712e0412d4bee25c0b13c87dc4b8161f70fb89702c2ea1f712e0528dc2ee25c0a4da85dc4b814922116617712e0524d3aee25c0a45975dc4b814830ebb89702c16d97712e0580d32ee25c0afd965dc4b815f30cbb89702bd442ebb2ee25c0a27a86db4b8144b0ebb69702086e63692e0567e43ed25c0acba87da4b8142b2ebb497028461d7692e056adb2ed25c0ad1965da4b8159b0cbb49701f06a5f612e04fee3aec25c09f9a75d84b8157b6cbb09702ae4511b2ee5a5407e598dca4a815370fb949502ab5977292a0549c3edd2540aa565dba4a813b30eb969701f56e63292e03a8dd3e525c0a7fb87ca4b814f750f94970270ee1b292e04e0dbae525c09bd975ca4b813730eb9497029f6d97292e053ccb2e525c0a75865ca4b814e21f65d97292e0392dd46425c0721ba7c84b80ebb52f909701c66e97212e04cadbae425c0991a75c84b814ab6cb909702946997212e0526cb2e425c0741a97c74b8148b6cb8e97029069971d2e051ecb2e3a5c0a2387ca84a812d30b95095028c5972a12a04b2cbadd25c0961875ba4b8144b2cb749702886196e92e050e8785765ba4b81432285d96ea52a04a6870d975a84b814232cb5097028343babb2d425c0a09965a74b8140b2cb4a9701be6a5f50ee0396cc6e29d4072998da43a80ddb52f907701aa6ea310ee
              0x452980910037fb52710005eda85803c81cf12be023c059809305448a45ca97583cbfed3b459530b7ed4245fb50b10a63fda868863487f10edbb4fd897055b15b6253c589c3298d50b8877029d454e814d0c4a01ff6a616019601843a7809302ec801119221d045e08abdfda96883c7860701efdb52a9304f5077a1da4578801965326804b836f16c602654a5d06a05118bf7139e19fc4e58063feda68bfb6a2200c7fb94d17ee53c5fb9511005bca971802a8049002e1cac5d58aa7986328007882900260ee4574cb9904001c16d82cb005e006c303851b0a2f74c651536439d4001900132cb8857039f0043db92e930078c107839bba65388068600d438b8abf172e26bc32fcc3284319448e8815064a0e9400e86250bea2f06a721cea00de19af71fa12e128b539087576e420cc13f5965ccaa166774ca5153643ad4ea508374ba9052d8ea550ab5fdc968b2a54eedc954980032000c50a879d000c88f30fee23fc4c7863ffdc8588017801500670cb88570a0f16361acea1f10ee14fa2ad401ecc29944ca6411542ea1dc64e82155d4294400be14b106e04bd8a3b01d6170c02ddd7ee454004c4fe81b50f0223a7b711609de006c46dcb19142a96a1b50ee1537750cb1001104b5f6e52dfb95317f6d4c42c7451e8991019a1b37ee5962003e001ff710e203922347fb61a2027e00d10b53fb90d1078b05e6257c46787c7b96c43ba19710eea96c42ba594ca215a6002ea71d4ea0c2a006443883d1963208bb710426325410a8112a1327f71d6200220805143a0b744f88a6d0013b8e8b54aee25c0026550920f3e2b2c1472299450a82d513d222c43d482c5a95c42bbf71da2158bdb8e83304ab04e4ee4ff45c09c1ed9fa8b81383b93f51702706e7fb62a04daecff645409b9b9fec8a8136b73fb915026c6e7faa2a04d6dcfed45409a9db9ec8b81353b53d91702677727aa2e04ceedcf545c0999cb9ea8b8132b73db9150262767b2e2a04c6dcf6d4540981d9eca8a8130b73d9515025e767aea2a04bedcee5454097da9dca8a8126bb53d8f7023c72eba1ee0496ed4f43dc0929ca9e87b816d3dbf0ed5023872eb9dae05b0ee743b540b5ddbe876a816b397d0ed502d576ba1daa05a8e5743b540b4dd9e876a8169373d0ed502d16a7a1daa05a0dd6c3b540b3dc9d876a8167373b0ed502cd6a761daa)))
        (cond (Nat.blt j 10)
          (cond (Nat.blt j 8)
            0x22d361ca906e05ac8a7d17122b245728b65dc985836b873f0e1e336c119818b015b72ca115cb294402b7b7259260d6a02c72594afdc65880fa8d1914b2005c00280b501662cf4460801f0c5b6b90e550c3f05368d1514aa027c5eaff54ac5d52c833754b10cd6b92c550c350c42a53083508b302ea2a6c599844f10f76a6411000d326410aae58ca206e98c1fb96318adb21caa96a843abaa1c866012a2c7c14a20117f72920d3630bff6e9a15322ad46a887f518fa0187b7299260056323f2a582174a2de7faa5a2fea868b2a18201f3db50f012f107a1a7407d86d50b3a1684005e4a9944000c024804d08e600ac1518a2706a0800ba95e43b851189e300fe009eea3f92e008e2c2401487a903bd859b16e76d92a7554af425d6c6495b190442fcc096b14c20d5db082137f42084c2b3453085f1629741ab25d4e2c97d84b8144229b43e48c51006a347400b83b90782018c0388aed000a000c5b0879102c2054406b801b06a2007c037856d04dd85e7003621bc06a815f01da805f15d22a14002814d029209a43c686b113d2003659690ee005203b100b62b945068a650f822a04556fdcb24003c3a9861b003200fc0048c53019a041433981570d56cb308750785fb6538adb21d6a01d3805115b60ebc02f833f0016003c4f1805d17d600540098b7b05068a590e1229d403080ef003a02b43da8c3d00423427b729526002602041d183ab009a016c56b86b700e604fc3eb8a9ffb9608bee58e2028e1d0c30580bd005e0cde5b29d6a96ca53aa59728ae13aa013c2a68bdd9753289d4a906e875a43b85b3833f433a816d00e210b44788b35b6ca95a94e5d0aab65328813e201140698afd003a2cd44ca800fba961806a8021004b74c8710121004a00a436c86b5005750ca165432c5fb4cb10029da6e84b801489cd05bd8623164e2d4c5178c2b0337972e4330c9d193219d468189d10057b950f0b8f0057fb50310cada82118015f6e510cc00ac20a83f101d2269771fa92e001480b7144200140c6801b0cd22224061ee522c0c1c13a22b7405bdcb21c572ca715cb2a403ffb6a592612dbb50ca735ca994419c7f6a56218660fac5478023da7e84bbb72a126134f2b508750281c0b9dcb6215c31c43268b811353b950b00a5ca843881748c85edca419bb729d2609d37394ed50008455c81690c83fb90900d7
            (cond (Nat.blt j 9)
              0x400a8c75b753284518c6bba53686008bfdecb521983c18011002772a43062510fa00cc15cee5743dc33cc6418c57ca753898add46aba6309d6a106a071618dc07d821d04420d110dd22b044b88bf117dbdb750336e57f45c18d44a8dd299597d0eb50c5106f98d071576316c3d5816117c6121c6f1d42a0c0597b6e95260027fd9731000718a22ab436cc3653ad4253ffb21a20433e43aac10c7b2e16cb85280a9dc3a8c193c40d84ff170e079502962f346e681511d03972a4330151b9ca75aa5949a152e330c61d863308460524168233645a28177000ffb72717edcb44134444e82ad020a1e24053814b00be01245ce8061153207d461c8c3502760e544d482bcc5e78b3f0fde039c052805b008e064c44d8d23020e37bc05480e900061e1c03c81e1043e06a421380ed015603c40a080db0c7e0d4d040200f401080030002886b04e792ca30061045a011441e8921185a1ad4166e224c6f78b530053fb8c717ee3244375c0068da70996114c0cee4b1942384112819f0c821924322803dc9532805980b5fdc538865281dfdc5e84b98b2106a016a0dbb0fce2d0c0f6817f03b6ea827069db6c753a803d80a701532d8ea750c9903a6062f2588a0e5e084c053802b01560d2d03c21f745c28b39c75328994c9201b78ca6510ca7085e107c05d884701ea05cfb721026753841ba1d4d6fdc628bfa91602e2ca62110a67b6c752a9cc6102edc7e43b863eb16398d404e90e5a00140508711058205ac536cb2e21dc0aa5153211240aaee754b54128c01f82be45ca800904ca00d407080370dda29440138021c965080f5803bfea858116ff4390cc236c01c866318ee0aa515e2358439c80ef032607445b8818b1ae203d407b8a110d5a3084066dcb6515c31ac2ed80f107b772d9497436521d406be590c22fea4309806280234025f6e50c2b8c023800314762f6c06580dd049e252c6a9819d018a069c1e782b840c58005fea84880e981c31ac6001c0bc80e3001a03946a784ab14ce297c1e580bd03460addeca878009fee4ac4001c390f6439c03540dbf543bc2d540b788791aaa036c06c81b4f2a54a15a2338411e8195001a003c05d86c5018211d409480af032e29b4528864101932b948750c57018a03465721caa
              0x1078201745ee8315b86c43b817dcb193437a400fee54ac40124003806f95a872a8065f64390cc08cd0112001c0688a090c63d50eb0bebdbfea8a82948cd13b29c866865a72bb6e1962dc8658804dedfe545590dc877653ff25c2eb419ce0997b2a5426ca9e76b84598cfb153e333f6ebfa2efe875818b20037fb29e2011e004c00889eb19e600746258335462a83ad15ea3ac72e59600f639ec0378245ca74785e28033fea438bb2e96feca68803f8083eda47bfb2d2172e30ec00c800ddbfecaabf6dda2000636dc3cf8a23147601d4659839a402dcadba154002f6dfb12e172a0adb1867b74ed100090f2a36b4029cad3a15552b88775d3f625c2e2c14322844646806107438d3fcb8653980118043feb86880118187004a001461180031706007415e801f0052000507f20164642800145bff6422c0fe402b8c950699d32e21dc0acc136801d060f8bbf0076022c73b8baf1cf7d97437f5d2dfd687176da3c2d9fb29de0047d8e8b65439432045b4805fb65c43b801389ef0052360c3b58d1fdb6528a19750ee053bb90cd6e3294400145ffdd6e4354002c0dc9b7f90d56dff63540ddf19790ee168a76dd324ddb75093024365a843a81cbe211f72a1a2ea7458016e53f625c2d645a2c32d21dd72b88770cf99532483a18d5b0546859d16b22d46e57292e07960a3403b8d57096e28bc679831876e59621dfe2c8e594ca008bb72a71004100239730b033100f601fc6a08007197223844ee88d5094230d40048bd100163124478d43a9c002c451802f15c61abc138f652084c09cc161e1cec00689bb136630bf6ffb22a1793b75d9170c3f1c76271c006ff654440c7b16ce2c3c0198d7f00b7fd9531000b160a1cc457cee53ac5cecab7653a0cc0b8c717dd3a1c407f4618896105a223c44ac86851732007c12f867504b60b5f1dbe327c0038c13062635dc0098173dba8484aa86751cb3b74a71082f065ce43a90cc22cc027bb290dd950b004dca85280098c11a8751868b84cf10f6258c0038687057880151d9bb950907df0ffe0bfc6db8c1b03cfb94ed1002b11b221d4320b29540ddb94c516e531c574ea714b2924194c3d982af1a0e08e58a9d06a16ea08ec16762b7e594d218fa3ae4694802317da0bb41788d55dcfea8a80a581d3190e009c47d89031c66202c6cf8da71777fd4ed1084d))
          (cond (Nat.blt j 12)
            (cond (Nat.blt j 11)
              0x20f4d00a20e7c1e7815b1aea003400dedca8c4371e5944acb9e76bb2e7a9ee15ba2b0772bf9ee06420d2d00ce37c46f28dcd1b3a3e447cc894100da0014011e5d21c195c0378d4f192e019cfea44bfad1218da324464286dd0d7a06446a48c01cb7e43b871ddc398c003b0372257c01e8f231a8600a47c3800f000e35cc0c48b0f174621ec749813995b842a8003e5c21c007c00a8c63057c850110ea3214746813395b873aa1f290eac87e43b80048c5b07be8f8904ce0c04710e532944299c003894309ee041c63d81090d8e04959729cea003605e41348be9dcafe4b87118c53001e0e191ee232746ae817314ea0024628ee47f25c120d97210eadcfa86a807e835540b5d32f21dd50fc8776e7f5354cb90e7500f3064b8f1f1d0e359c6b188eb151e0b840bd80570f6624ac088844b1cd60aac00380fd18fe3cff72ba12e0832cb9487500ed0426814b158b74ca5041b1b2e02dd02c61ae4560833910920eff9865681a7837f00a23a746bc8179024201ac0018321c00f8017ecb8380bf8925edb8787738d0700163bbc6a9813b11ae29ec01f80430f3e31afb611e01f72a641100eb185e394c0188413006a0a4c195f65320cc20e47de8abd196a34c410f8325061b4d9087502494496dd438db950d00e51a522ad425e8c410d1a03ac0968e0d1bca22d441880651c932b74e5503344005e5d43c3a3c6b78d3f01bffb7090f391a2a23842b28c410d0a038c0928e051bba042c456882900ba391616e9caa06648011cba8586bf8d671a6e3cac79988db000a19fc61f8c330be796fd4970ce9216e9cea025a046404480d3ca7e43b86158c0785ba43ab6ebf92e047c8d15008a001c792890d0087b950b1004f148f50bc877010d17fa01441d7e348c08588a714961dbc032ee521c401a458a8c01002a38940068c39017bb94cb103e3000a0bef6e996210120144540832af2e99eecba3804683fb078e236c575807906208eedca7e84b81d980e303268285cb7e84b8613802de56e90aa04fe126c6118346464c832f1c5a332405d8d450183972ef03ef143e3bcc7778b37119796e8f0bf90083730af6dca845b72a517edcac52ca054b2914016443487ed1b4a00c4036806ffeb958bfae162
              0x8931090e0d7708ae39fc6ddf6e53c08242968a05a9dc86a8815851f04060fc413bcaa1a407c4002873da9dc76a823e8059125e001c7738349469084710be2164472e8e39bafed8a8fec4486858d1b02ba063c22a805b1cae10fc02a8370473682691b5202047ae802908ae00bf2e556cb957b2e95e1dbffd96b15cb2840e4ffb2562feca58ad944a0932396403784dd1ff234e400a800300fe0e8c5ae80830036821b1ff7d4e8f0d191cb2003c70c8b9d12220bc40028cf5014614a65b290ea08ce00241cab92dc87754b721ddb92cb16e7f54d40fe71a4e0e0411182eb16e60b8c481834f4250801b13e20dbc706f654b24c263c08e837f079a90b919ba39f41b684e509e2273400ee43290cc2bdc087845ffb9528811a8499161200ac1c78a8916da39d447e8014c71f823b1af610a401684970022106415d82bd06d2118c22d897306de01440f5800311ee001416b89e70ace072c675800905b884ed0392044c0e78759047988eb05a63c0c77f875396a873a8022800509d352d8877055719c601c10216039c0868d11021f6b908750ddb01020f3c66788cb01932b4e6550121c78f8f2b1ed6133c26ddcee535573b94f506171fb626cc5898cf3b9dc86aae769daa025a04cc665dcb6a1dd72fa877000b1bce377c1b88b4f0a7e236c6678e9307de1b9c0aacb9934004c4688ecddc7fe4b8773f6c390cc32e407a810b1c0b75fd91503f644dc8b6506ef73b50d508cf19863a1ea1b10ee01fe8f03041e353c00384bf13360d446e98fd306ae0d6457b871fdcfea7a866cdcee3b5418ec1a0233f41fb8e0d0412352479883e705120a2c19b8315086210a4210892d067a0adc00f8017039a3737b72a0660682078c00680171d9e01cc45de53a1c5d4e82130b2f43101824cda988440a3654ea06e0407dae531d400344028003052a1c5400b60cf466bd3a09c0a644588291000481b707c23edc59d853700760cec4538cb7067a3aec139da992424a6d729ceab5ca43a81498c21007609dc72e8c8d00660f4f15a6033403d234a7fb6e6202c2057c1ea80551d9fdb7430123000bfd971101cb092625bc1928da71f4e0cac1968acb0de6055c0628caf015e17bc0638d97)
            (cond (Nat.blt j 13)
              0x205242228ee31dbf7508b0113edca809a592a06e0236e83501703ab075a0e051d7a4094003906d1d1a36b47fa800321aa0aa476a81730af2032c77c85c1079d8ff397631875c9021cb87388338e871b4e29dc00f916b138e0e9c26d807509fa16ec0778fcb23323bcc7dd816d154e003fa9fe92eea7fe4bbfa9c8661b8a36940c5813b1fa226e47b68273cbea86a87a98f030012cb74e757f5398cc10591cf2002c0c88dc1066a20346ce804702663d3477eb15b98d4cb7487532dc39d4300e1ce906e03fd820d1de63efc2bbf65b2c00ec64a88011eb20d3c6d886410c7a17b773fa1aa04820de1000e006c00edba18441fcc775856f1c360d6c075852b953108876887ed063b8997002a005c3f780311dce005700fa0b94712805d1e42098415284d30822458405280ff04c600fc74885910b2a3fe423c82cd04e62e848228e61000a000c0012453c7d1804d085c8dd506022344007801517a20374754801119ba31054edd0aa1e2e3c3c6b9e5f53ad40dd31b9e161c1f390cf154e0044268aa0814132ee944221a76264e94c46ecb741986298007019ffd4e833001b1dea0a958edd0aa11b6332c0648e93014d800517f20aa41b8615dc1eb90bf152e001414ce543b437e4152898916223c041b76006c56b80c3001e00dc069890b130e0a9477f82971dee2b6c0088f17002a0a658ae906acb5e84ba1d6906e1b9a3a24742ba8d205c282c14dcb28844cb50835038b06d68223029b97d4ed55ba1943c1477ab15aa0d5d96821365af525c225c76f83ad4808d3b2ac236c6f38d3f00363b8c09f85f362b741a82968ef9073f800dfec76880068287ec87181188223053a08a41508edb1ec62ffc57be43a9c17a7abfb22ac7ea85a81238ac1049a3404466848f001a124cfeca487f68cf918222dc4364827b963248244f653add94870f530912090ffa9042611820e931b9e005c235819d043e14dc2a190431436006400acb29b43b06a77216a001b2ca6310ec508ee44140258bf904863d240028017a9dc75a80038d130c3e3afc1512123f21d4612863aec19c22104239847508ee05271b7e346c0f88f4b000634cc697847d0b3e00342308c1f0c4e3b9c1f021d140d9800b
              0x109ce445c7bd88d306c60d24134817d1d26054c2778aff07848fdd1c9aeca637f6535f974301131f5e457c59b802beca73bf29d60227fd4eb63ff6255d8e870c71fe745872782991c7f0eb88776e549c409d411a8fffa9731800882ff06123d84185818320ca33440ef8a4dfe752198523901b65a873a87fef53294590dceb700a9fe73109babfb1aa00538cbce7702dd07b08309097a22a418f8a451ffa097c00385710ab205b481c80030bca0bc4129825504b209bc065a2ccc0e6cad439d40f8705fa158420f85df0b462cbc0e4814f32a1de0012176c00382f908748f511daa07b470c853b006a2c241fd84bf02663d043f2914122921314215e5d31c001c00280030ab20fec2cd8cb30d7628dc55383b3082e03ac70d8027136e07047f583d4417c912d098622247228e3d0f521e1435c849b1e5a05bc1808245025282eb09820e69096e3ce489c8d6d1eba3b741ae801d000638e401582df0116020c096a3cdc58791371c1e220c0118eef010e28bc7f385650006083c03d8f6b1ee60d94585807103660b847ed83b248928235cba73825887d71e66382f2e9061cf231e40ddd4209c382c0d0800b036f2b74e75436539d40b677219204a640c415bb29420dc5439bce6548174195205c3f2c00681a103260d340078126e5b2a0ea96ca73a8428800b10cb2d748750101ba760862e819f1d9a26344c48df11f83b906510185032a061c1a0e5c1940e1b1c1e1f3c0ef8ec706f28ef520ba00fc8528ec5004e004c816800fecb9639ae58ce10832d70e7510331e5600440eb80f9034a381c1bd80f11b1e378c2448179cb5e43b8026cadb99543e6c805a95b98d40f3fb965280068f391dfa16f4079838bc8db8f3b002a214c2f1844307ca374c18f80d70bce0ee40058efb026211c4010813d963a81bad94c602876c62110ff94310384f1801d01d68a6508b60ebc76c90ed159238642b280e396c843ab723a92efdc840980bc8deb235e371c06a8a3f01b211b6e5482201920e7c1ce8386c7bd8e170b9e10bc1e88dbf1e4e004c18580c30ba611441df84577632186c289dd00aa04740288007157a35b42accae439d40354061e4f53b540e131ce6275c0938461))))
      (cond (Nat.blt j 21)
        (cond (Nat.blt j 17)
          (cond (Nat.blt j 15)
            0x10696165c5cf82fd03ef2a5483705e5074a0ff71f6e0b9480b9007b965588e68f05013e15cc1e683af0cf20bdc01a8e8104663ec41cd82e9db9648025858d0cb6314c749edb29c443b7fb2da2f6532882ea88390e3a4a8c7628005003e0feb02f6470c77d8f53173e01149079193005200ac02180410576373c017802d1d86439c01383931966001c04a83c3074a00643378b031f4e08b420b8c4b003a000c1cc904b18ce222c1cd8fc7019c802d1d82142c2e8807520ea14341ca82110baa0084840f64398cc00841cb8fc307f28175004232b4600838d24124634011802500760ad46e4802721c205ec2228ead00523af48de8ef5007a229461883a3054e2b24254cb53a9d42b2c03785c90b972d50eb55c2e21dc2ecea1cce0cc20a9c83a84090b9205d614a906edc8528b6e14a2c85e43b81c283f4c7a9802d001e326c1bd91f722f600440098029054636dc00a90cf002e3aac8d58ee3005601f41d5838dcba83832a8ae91f1a084c1fe8c31b97c43b818f800306fa40bc6258c5706fe3eac00223a9427785b500b241642788379edba41980f985b7071f2e621110611f4b970e633047a48b6f654aa4db952d100170522369659690ae2177d948b0e9510fb52ca30c6b073243fc8cbe4ba3c3ad4812d4aa0c3d1c1e3885b17562d2c675cb5d3ad4287460084d9071a41045068041186242742fccb5d295405147adf65290cd2d74a754bee52d428642678473c7518e9f109e0d2479d812bc25a8e9d0f7a03cf1e1e05040b38137004603ac029801d21b63edc1db82a9002e000c46988ef010a2cec46f806706fe09a41618e6f06e28e69026a0cfc123909924b60db4818800306fa3b4446e80db01060f231cce0cf484b917f0267974ef0021026a0b4401280291d2a326401580330c8239a43408263ba5328b29790eedca52894a9cc6a000a29c453a80d92052159721cc426065a00ac1938b6b00928cf501a3fd90b103612306209c1caa3d9433290cd06ce2d445b2fe541c444c88d8f7ffea878798836516023294134826d1d2a0c9c18c90810ab20874006e393c08d8fb700063d7c7ad86670cc60d841468433086a13845af8aeb
            (cond (Nat.blt j 16)
              0x80830c6a12ff1d790ee098e13148a384c962a731a823e6417c05c802f25063f1c609804f000e00240018053240e026c04e84071a4e027c01a86e307de0a842458d4b081a0dac85f903b19ce11f1005a104420a8d511a6214e47f88003217a2d146de8dcd04de413419ae33ac136904b09188f69135215940588ec90f0a3fd404c8f3117ca24f41c78623076e0fd7016249ec23f8fbf0b0a12ac035863f22a61e1c79780250716102c2078467198631dc695893b1a3e15e431e8ff31fd6038c2f2839321c6120c00985b30746437e6148a007a00347da85f1000a030c34e8645201219c6e5f712e07dc8c052453d90a4337642084d6db90b50509009e2f2c000640e412d8da900c618d4870836fc315863321be12fb17f248841eedcee42d572bb8975ced42d4001c32d826702fe01dfb214c66049e40b76a1cc661b5e434c3138ea588370627b9dc75a83118243048e3bf40308471c81980470ec63c2c009884f090e44bc30d8023011b30ca51255001e4764036806f07b2313467c80710c2e014c00386b507820bef6e58a208b6001c68dcb5399540df419c861900ae0f6402980fe45ff8ca70096102911d233c41e8803d0eb23c0400488450c224b7c23e91251fca1154644805b0a96010405a83e300920bafb29cc2617f63bbc8718343b87c43b819e9001001b87531df7aca651083d08ea4474304854f23fa01ec22491c1206200ac2be808318da06d69d4ca015642afb1d486600163b94115db6e3ad4007c0038fd7061a0084026a94b98d5d94e633047b4792913d0d3219b45f48d75200a00d41cf80550af22ee484e85b1016a80190d2e0f8405a8d7321360c542d78bb708f6806b0342009c00d8091034a025404c809b1db20b4c00680050006000f08c6442c2462000c69a804b153a41a423ce005419d8def061a012e54e90ae1193f72a7103c50c9e2bbc641906704accb2d39dc2e9c021847740c8805b002e002c0ca8089010202140458ec92342018c032855d05860cc429785e9b6dca5abfb6da200061a0432a809f1aba421417f859917420ffb05d2406c17682ef
              0x2172498f805d023a464c02d8773005219bc39f866dfe845887a8fd1199a17bc2f18440c81190c7210e005c92f90971a4730ea10c71006e01ac02e8329a974788018011001a4e8c8f985570676295c307901720164bac1c7e4bf425c22148768357dc97588190ee4f425c2ce6d7250ea04560b0c891e5f54b54000518c600a402eb294c0dc2f440038e1114924294010843bf2610e23da000c2fe90051ff24b6495c837d21ba1e54189846b165a0dfc229e490c92f81c72126316c0108055248e41fc00fdcbe425c005430d85430daa4c042fe80ff0eaa004c0058ff5000e42765f210ea000e1b5c00785e397ca84a827683fbc391871b001219242ef8a270da772e65100f14124a95ba0d44594219625dc3edf542084c3e94364836122ea0aef1c960bf486382f05d4c8e15d7d92e8330e1d1e7a0bdf725ce20b5a42fc3998c9707f6802905ea30f72a58a006a489c82f9233b97438b25d0e2974328007e5cf43ddb93d0f764f43ad403577250e2001a174475885efb6530882f58b43539420a85f68ffd2e721d6a22324a047688fc1001a1bb425e90a5000e38a42ca87210422032c2e485e71eea179727a9d6adc953881736193c307ee4a9452b90875049d470085a597410880c32127c1048205a74108893784ab0b3e1065247203fc266900d008e488483c90750ef208a423df6540d950e702df08f2192c01990f1207a03843268013a9c875aa5b21d6a224a43e7fb25a2001219a41e88c270e66370c61f92631d662cbc59589ef659742a87d091050d024657b2a50660aaa18cc32f8fef0cba652821511290327865f13ce278c47be4bf625c19647b48b5512ea196c19f6323c959800b97531882d7cba9944cbc8738017a95c84b81df865116a22d5431cd36429d412a909c2000c4ec890511d230a41f9864d07763d745a483e512d219443278137c7a1f6e3bc18f426a917d001bfd945103b511ee060417c86471e8e1364327ebaf21dc006c26fdd6ba955b8ea5104df228213868b1cc6a0670870d0167d0ea43310fb97522820be11146a18927a96538496808d084a3e072a10eeca8419bb2a1026ca84585ec8d15084632c405e82df1c9211d403b844116923cb40538d2d0a520c9c8b08259))
          (cond (Nat.blt j 19)
            (cond (Nat.blt j 18)
              0x21bcc2ca80251752009c5228e01182200fc34686b3020e032c0668bc901ba068edb294ea005219fc34092730f5a1a0c34384836a1d561e26386c7ff86670fd61fcc149913b033a378c356810197534881a80d5973208adb214ea00161e8c33a831d24d20ae58a5cc6a098a9201006233b402092e50cbe16546fe801d25b244446ce80b301ce474439691fd25aa4e942ee801127762b44009cc298c41d9439d94230aee00348b5d43a90cc3c1470685490cb21f743f28db9225a03240c7801b1bab92bd497001db652498e5d4aa0cd2496c3cab14ba8d40c3416e845dc6c7c3a9bc1d5c9d585cd9753081c886d10ae7530270b85a9843850f8ddb17d60064333e4f439d4028c052817b016a003c005e4af425c307c32c865f0f0a055b058a37542b484e649d0cc218447348fc85bd226a00340b989ad13ab6d90e7500470d9a1c9c5e18c27c9ea73a8326864f2482194401d8cd90d7e4437724ca2228e36ccca5d42a875a40b80f7a0e946f2dcba9c4450c5038cc708a68cbd00224ad43178565258394ec102d3254e437c9b991f723b646bc01193271a060b5444d8eaf0bea1ae48138c37227628ac99d86bf003e492dd484608a6002e60c8220006478c54d8679002e00540ae87b30022178c353800504589035076e0ed480883bf03998fa301f72b94e750603012a112f265e1acc657e54b244a9430f8555253243449b2c3993d0e6410a8d0cd61c9439480f1001217ec0468007029e1e97b2e55261f061a5e572a0ea04c180050d4a196c12c232e435181470cb36d94eb503a4460a800d0d963dc4540e439ac1129231a4a1485e8c992202007f2611e20763c9f723b12e07461bc72a50a1ffe3fbc9c38a03181e002491192170036cb30655035da984184a78ca70d0a1a44175dae541d42e04191601440429277215e019c8bf937f180e19ef25790ee24e22fe4374800d025e18b4325db2904429ac31384a7192e251c33e90cb00d7db948131105c97e43b94a5cc2a873a40b824d242843bc8c950b9e466433a85f70ce617ac87e8cd508859267213e015c8b7926324fe079c859918b003e00249c9938726de180d96610aa0c322fd48f892090c7619a6db210aa
              0x2516c8ed8e0b10ae1f54100db6542d428e405bc29d20dc0844069846124ef0a7481710b10e1f2ea6110cdb1c8e4b2c8cddb64295420b41088458c01b801b001618dc96f87cb15461d4c14e8a9b0e8a473c757801f1ce63d4c6d384ed129e49bc1e190cf015bd4ea43301f30dfa08b40a39171015a181439e80030e9e115c0f490a902620314231f2f94875067b025a1a6c3bc8101ecb974983e380f70548873b238a000c7348f492472330422ae2a6c3768011151e1ce48e18a97106e001c002802300061d142168a2314f607a48b3883f08aa9051001e3104011822725724594362883d008e079c14461bc43a08c3f03a08d3d00463a4451086edfec938839e8fb7753a42bb2a4ca07fe30dc613922b195e2b9c26583330d1e45bc9598e930bb6380c73785c524861149003a2a3436fe5d29c29fc39491b31eaf52cab13e9b9653837886d1b65348a3090610d9752ca4330807b65228022dd29344a7c94187030016486c71b80311c96463c833881b101636ec08380030cfe003464f8a3728361e0c206b2d90a7506a9023bb92c5107d300772c54837034b05348713233a3d043618c99222a3c843e788110d47b92c71102b068c93d126224c14980922923fa037c036868b227a044c2e0805d1c5246046d6802d003a41b40019199272a1b4c71e90c12142426440a89d9055a06fc35c8a210db6116b235e431c02d93cf261e4bfc91391fb260644ec68b80dd022201ac34485bf1c4e45fc6d5802b003641ac02383cf015242ac98d8283229e0034386800f0b5e2b7c0208e1b0016215c07291e723a6037ee5d4a22782033c00185fd0f224a943bc80c721621a845748795018a06b365b943a8856e5cf425c10bd22c2469402885a51c2221143818037278a4c1497a921d23e24be48988d0d01a6041c030867f0b6a38748ba8da100420047b72a0e615a600ec1e1809d07822f0c5edee57545c41741b281af000e1b2c57886a90016030c85290a1013e10a7727e12e08536b928550513251231d414160194853bad421d40ae70d3e024c84d842c48f291950d8a4eb4353820b0e9a00148be83b3)
            (cond (Nat.blt j 20)
              0x2004c5688051038e1ddc6b4b1cba15400c7b65d066007bb2ea71003d091c8623006a1ea4182e33ec001876d10c6011c67f80090c4209fc46f800b4610dce521d4477c46b922715762a8c01b800911b7fdb6710279294bb96c10c1f157e00fed8c9a0f3e4d54447876523aa1d9c6ac876b0036047c245e516c0b6916f2456001c2b0800f004e002c40581db23a6122d280254548ea80730096014471888cd157a007c11e8ac1dc860843a802d003e02dc05e921b155e523c3048a9728ae05a48b5908f0056455c4e79233003600344679227db943882ad84b30c1e00844028795239a21441b18d7d0d96003e54c46b94ca1bae4f286e039fb726510421c8a7944700ca12841318a530f1a027c0a280e75420289a087510013fd942130bf71806336c3a68879237ffb082130d410ea772fb097010506b480110e8ec73085504b4400991b900ae00bc01a8e1511622a8772592dc6538853c9071286a003430c8141036aca5943700cfb97ca4bbb728426254e480e10a842e1152a6e84150247030a00dc29c24cf434a8469c0218003226631ec53584610e9648ac8a9942708de80410086469400d80211722375441e8dd90e87b52c506adfed9688008848f098e29941b485b3dc650883a1925f1b2e452c89fdb6521d4507765fa12e243e485c22a815918a6345c687edb19444c876faa5aab5d972abfb6d62093e91e9277a46444148b7d1b8a1cbf6a59203ee16f76a182105e4a84015f6e51c511e594ce004a0086a5d1616de0a67fb296fedc6800eff65204dfd948337657c25c122c874911921ba2bc4390ec3f21dc03c7fb2a12623fa3756a1cd60e6a0d0c63792b7253603ac98580c30d6200344398213b6d875aadb61caa01e24bbd49cc42a629831aa0c6902e08df84f5046a07ac0b32167c86af657e25c120d231a094c9aa870308b1862304aa055c00180134558910d00061bfc38290ed049e2894904845dc017801500061d942268a43153608248c3885f08ba8013009200b400e81d5140a19249788ab50eca0abc556875723c2518400391850c0a2a641208e9905621c642359281217a1c6c38bdba994438ac8cb937b16b7970cb02d9265a23648e291991cda20d4
              0x84ed43ae84edc4a284ed449984cbc20784cb423384daf6a5c609b3892509b2894f09b1dd4b8c131f0cee131dcba658272b930af04e5434184e5ea615e09c9d4c29c134ba97578268f52ea70545c30d854541a884ebf1d95609d584f909d4d3b29c13a5a7651827432eca304bb72e91e0974e5d22c12e50b76135bd9843826b609bc26c207cc26360964263352e87055472150e0aa8e3aa1c154dc754182a936ea83055169d5160aa0d3aa1c153da7541825739746704cd6e60ce09c2d3b1ac1381a7633826fa111426f60e8424838e861048f69d0d2091cd3a1941235a7430824620934245f2e861048bf590d20915d321a41227964348244e12dc258352e47052466188a09bccbb10c111d123e137307f612edc9813825e20604255752e2704e1dd90460a6fc2a09c14df0e4e11050102158307aa11f925323e84a6280df248202dc02080c30a1a36f43ce80bf0a9e4684a6080c1a840380ead4a01d4e80700d5234e20848e380b71d2e24cc9418ea72846201ca7787e91dde025400aa993a05ca6548172994a05ca65081700f926572f94a75066fca8538803c8113085e24ac165805502721edc9d5b14c28d40546146902e1e4664ea21501dd00629227013a52ac01480a31d063b6c03f87ed0e2a229440d8f5b0032236c00582c3124649ec2d880bdb97c41b86b283f1871a40b89a9994b88540e1402cdce539d4121d0176024c04c8e79122a528400f88b51d02010edb7256ab6da85a80bdca9620dd2a7883702d3267212643e988ed1b43b0bc877138fb6d852a82a9e499ca4984db0742224c384933f95313a54e906e07af2e62154baacea6234ba8a4142d2402027c03b807d1cba23e4a42ff653a4c42eca3f805904ce52ec5738aeb0c6bb92c500e7008e0384015805d113e00a400f801bca4148026e538a54820753881c367400480050f762b6400d829111e249240168045329740a8114ea64e217100f25ce11ed11ca48d45648ab110da00244748289)))
        (cond (Nat.blt j 24)
          (cond (Nat.blt j 22)
            0x8039005225dc518965d002a029c032dcbaa40a7c02d8fdf12d606c418a95930896002c482844fdbea95a80078003269a24f46c28a3106c215530d9fb75d097067d52ba41a8a618266432f8e79133e5316e548a133e52fc9a186c7db5e84b833aeda9944139d005250844cb8ce903ee07d487e958500be59444a58ced2962195c0a494851d6a00544abe52994425844ce8fe7004608e410c88372cae084400689cf2976001c4d182cf53a741a86bc8379b95318819c2253c11982972af210c40028989b95c84b8427933b052e14b10452263438d96a1002e0df4019608b4106938f019e0cec0c893370a5227bc149a9d42054238c424dca984452ac4c384e24a06898b1faa004432181351d525236a504e1302334c0618225040a208c50f8e8b1d7e0074a3d8427975268a7a800f1e0a51f484682b9102a4184004833113cae5508350ed3121e06eca7ff6dcba4d6db4e55041b04878ed129f206d4482edcf43dc0a1420b955f010b81f726f215b4322802309fd897119864fcc01582bd066a3bdc039e084c9ba81eb03e22834afc8fe11fb23f440ba820f03ee4b843208ce91de2002416189f511fe39b477adce541d56db50751469b932088205856f1d7629ac83393c30105936d03c605b40f781ed25f257c40b781e91f924334aaa802f2c42246c0e381c5025a20a449494910ada24ac002840914d24f0483289271d7204dc0d2dce529d4016925ea070c0e0820726d2077c0f595ed02d604a44128925291a249c2b48fd5b9ca85a821286331dc6079433a92c703ce078c7e18a5f2036552c00189e51242085482f8ef32766538c51f815702aa10c511824eb4aa680272c32244c80c812f045604d4137824911da538409c82890276417409e8319098bee3a1c41313db74388261fb4e87104c2c30984c243d684c1f65d0e20981831d098083190981edb21c412ffda6438825f794c87104bdc48584bd76590e2097889230979dd2a1c412efb954388268e1cac268bb974304d0433984cfc33c84cf41f684ecfb661609d9885d
            (cond (Nat.blt j 23)
              0x80071e5e558c00a81d32b4625b4ad997371c060abc8478b2f10da28f4a6d815b13da27c4aab80370b4651bc074814915620ac7fb2d926cb645814993ab05920abc285873d27364e3c007800702f6db6539d453ac1e1a0acc2fa849d293b2b70e5500172b663e6c4f1cb2904420c41c582b52a6a0ae58ae0c6a015f94fd29b251645948779002a005c78e95712a9255448068f950e3200e4ad6801300360064003612ec15e941f052a0a6c83d8b1b10b22c5c34a8f031f36571cb51802521164b6cb918def0046163ca2d9737053a2374324cb63a1552d948554b5d2154160e5ae9cea0f360ac42798725203e3c3c789939327064dde5ae0caa2a8b2d6e6556dc721ddb6fc87714830906511c58bc32da1ddfdb2b1155b95db72a88008ff5b72c41b800f8501413d95ad05460a0cb60825f04ba00dcadc94d1295a50b436f9659b9651827895f31a7e44ec2728d531ab604df6ebb12e099fdb748131007dba6584d588a3050a207c364f6dd3a4c1c24a3fcb5d42d43dd426e9359096e09844daedd721dc546c2fb89b5003e3bec53bba991454942e080132aeb2d6a6554b5d19552d70a556daf21dc6548215108bfec41098a2e910915e209245b8cb6da9556a5883703b9c7b7a98d205c0a3c7eadc2994454ec83fc31520dc5146ea18221f6504c2a1a3634261c35d29d40b84a0986011512503ca73dbe529d4555487a88672892427483aedb9944c570a3501a9034e02292d164f3c122826d049a44bcae995b728160244511968312fa016ca29944b13a21a244e4886b0af2406c0bd8ea31cfe347ca7194b71dce007c1288007100a07c6df290ea077a01dc74680031d3a015c0f4821d07720144029857b08d22a0cad88957046213cb04d209244e690170d0b5082103b900e63a7411f824b03d605d477494cd138634542b98865044209144c78a49005e260cb3a8cad2b5a11940128005030e003edcc4221cf605f5941a80b82b8edaf525c27d401182110d2a5054a6eedcf525ca57283503b6c9dd8231001200b41d3804103d607cc1df994c0855729903776e4084c006706ce0dc451b84ec401e94350cd605744d58d0129323b24a628cfd01da3a144d98ffd049e08bc42691112b3201ccb32895f04160824113822d
              0x1060a0bc46b9875d002e2c845ad9273001e19dc096d3a0bc53a7fb21624d65ddca758adf2cce0504016851b2cc65accbc5954305f61d4c17189d7000e0af400194fb0c4a10f44ed81310dda114c37a80514b7e90d928f250a45ba86f30c272c9943709d713aa153da31038141860720ae274c37286030dda1cc45b794fb24fe09b52dd24304758883d02ae0b1f2a1c20dd2406c001904f203e273c3708272482cdaec39d44dec2c421c8c5ee8b372dc207452c3e0b64184946b05c2005c1768d5b00ce2c64004826d000e29d43908bdb1c77db8e716dd27d3d8ff497000469d04a03424fecb4b805f0602518c16c82df15f60b840958b011346269459d905b209e3f5c1368693eda41098af4829f18ba1cc4009daed21d40ff61cb286e27ba3cc7727a92e298fb91f49707130d9e1bae5b2a12a2806005116065464a2a82cb05e65d64712801700121cbc16196092d120014a6c8a570e1e293c8508bc101ba2f1408b8997feca64987e387192bb61c8c2eaa01341779451058e0b3416796d5215a3cd41298b491f9a296c3638aef1322264c4d68b2920923f142de86bf131657647a6875fb5d872a8abf93af05aa17511c3a0124175944d05860b276fa9daa1716159cb5791db0adbb95ced713a9020fb6dc8770005299e5b2c8518f2b04922d0f6faa1aa1f8221fc4398a4f2ada53b47dc80052ba216a327c600fca8395eb05c20b04a21811f111a218446f86bd210e48bc5d98fbf1f6e53acae7cadb1954174300762bb4a81943f056a579c16e82bd0086136c08096f311ca002ca6394c310c2222446d9083018e3eec153800729fe212f6d942205423ec481482c10e961d84ae489cd27b24e747a689a1008f2b74655099729c62eacba65082ff885b011e4f5c00622b8cb9c8e052bba00e42d2947109a2052c559815d13de0b4ca1a82ab05620accb5c909113e63c6411b803b166255647d8886f053a28fca6e801703aa56d4ad2896f00123cc4ab280032a8a18c40b48165006a00dc81e874327624e949ca8015001a002f15c20b44a1982a92d6e08d4aed84cf00723c5c7d7829b))
          (cond (Nat.blt j 26)
            (cond (Nat.blt j 25)
              0x10102417c02f890d003a009ca318fb70f3a559cbb1948f0036029c611edf64354327403185a1c1be94df06aa0d6c06d808b06c2016c013802500fa416c1098e232a36373c5c690d721960ba4387831dedba1098483801b1ef2577401097c928ba3ec49d2f65fd25c1e54aaf975b290e0044acd80070686306c013973f192e01d7b1d1e00b65d47b21120674edcf3b5c370c1b8edb751dc39b4006806b2af3b72a509e7018a064f67b1daa0749b2dc21d4002f6e3a92e2a76364ca7f8bcf017602f4af780bf2076594c03f23824a80db9650dc5f8ca618da7b6c843a84668659206a54b4b2680651136026f6dfa92e1b1602dc5e380b500f88e8d0d0a01ccabe832506420059206e23d44fd8643176e429cabd8791222e1bacaa188e512aa01c47c78323063e003506ae52e41978065067607b46fe94f51b5202d40e78b3716ce0cd4019966511e61cbc01595352e7a5ce47c882bb0d1a519400892a500765484b968ef5fec74198184edf63b540b0400d87ef000e2d9c3118e71002250f400492a5fed85885aac2edb9d435149ce96012132025527a64e6c9dd8ab92aae39cc3d8f6dba0cc4ab6576dcea1766028400365494b949455068e52a418f8325014a2d5c02a832b03ba37b4a72972d0cfa0aaca528f81004a008cb2a871f11c654145f4ff6c244a5c00782f9056600343f08003042e2d641dc93cb27662ac4005954f013a1ea45d792a70bce94a51cc32d708750639cb745bb6e106615fe506ca89950b253e535c5d38093012a57be5761cea210a4e94039e411c83d86630606556c17f8053c12bdba650dc3b4cb898e531cbe301e58c4222aaa54f6d8f286e00172b7087502f90f9627ac0116523c19683050616002c00488c900760c440e18b3d2c6e0c344dc9297133e434ca8b927b17fe1a0c494f6dd404c2f34a9a81371ec218ec0a1cadd21d4002c32987c52a960bbc179906b13ca0a5ed93286e058e0b83132e1114939813b021a0323290a0bec01883071aea0204180875f05e6006cbbe8019164627145ae9275002253c457280031eb21cfca848015001240c416b800bca4183210602006403f82f9
              0x4aa383bd00420f24b77902b039e573c8c5899101f195450776007c1e3814100a261f4a5089812c72179450196c5206a0f04b76800502922e64025800321820734a9e80f84aa183b9077e00741e2813f009e61eca4f897f2c6e178c50096c32066000c00483ab064080f72493d0eab1213149fd50a509a70b37804707b254ec1d88015077a40fcb7183b91092526c0a2dd298458a409a9871292a25d4b1685d913ee5ae442e83b9164a2734208dd31bc0b16994d2cb6518bf3803915c2276421e815d2c8655aee988a0e5a4944ad280050126c5508351093076e0c04ad981570e5e5d420cc5708350e5915722714024600cca4189a7e965388009962130ba5b341e1952504b238447348e652ac255746fe8df12b32008469c805f01ba004400e9831edba319800c97030b960dbc70396332c0e26dc00689b1039a00145ea874d00525a8c004873b214601976dd4e218edd4aa1fd200143eb96152b4210e42a2e1b24acf86c50b608fb1001a3f9401e87d32b3a39249ea836d06de002328e60ed4b098e03002600342df8dfb2bf6545c69580cfca653881248e552a9a3784ac4804f02222656594c222d765ddcbb993c31a361dffaa1022c13d50e1108f06ca542c00a8bc11f4ec770855003106c20c4b0056344c046960325ee422c047a60865ba90aa2d0e3fdc38196171bd616bc05e8c470ee65dac00225184b008df1047204072594e20742540c1bc837f26e603a4b4180030e661bfcb098de70b56310c01194f3010a420c90595fb0006945d2bfa08d472095391b9a55d7b6e161bd603ec4bf96a7073a00249778c5b16a600145d8b1dd215457846f085a5187a0074974807f000380f728ae25ec002839929f60dc41bb96a317624cdc7eb8fabfeca71983d981a32afa1ba418480af060a168400e8f8d01589073175a2ea401e20e4ca7a836b06e25a745d180a106ee01c401e82a720cb4c8250913002a2206e99422c965088917ee4f535db92a11000328de1c6c51082a90d86038729d20d7c04a836b01ca2e5cbfaff6518cc091c0049637865ba3b8a8e8db12ab30cb9477002b)
            (cond (Nat.blt j 27)
              0x1001243ac2d0a10ac20592252b1bdb90b176f007e003c20e8471edc831983308ef5251a0c3c25984ad2d1a59f41018599217a13e4391ff6420cc067dd46102e21d352b88370497a9c853a858596ad329510a82ec262a4b7c8b05093a124471090e11616002f10aa325ca6b9677260e5e8c4f5826f3166185cabd97ef238e196c12e950f2cfe07d4859966f0abe186c0168b67652941b88548a45255a00341d38c1b000e118c22e90ad001630bcab890f92ce228a495492852972580491080190ca249f40fa84bf2dd2000c6168dd500521264b7a800861d7106e08061264b78855cc8df8255004e213464794cf2cde4bfcbcd89e304ce5f9c32995072cee07b485585573156599c309802516be28fc95380072f16002400a90a3001a2b3c0028c292ad6003c87994b314af90eaf055bc8dd97e32996182c57c84470b7a1eaca5785ed000e52ecb33855b48dc824f0042211c64494c92cd24be4bca89dd04c25f8432695012ce2079c8528551314a5984306801f16b228e4950909d0c125d8401187a9295a002f71d82001a001c6108005158e2bd422180030bd2598ca5b800744218c850c0a4a64af892111e7a005400492752b2a1eec21c651dc419964f1d7e1565107e5f648d88017313a006464086010806557487090e5158259744e392952bda483400296792b2218f43db926924e2078425596d5001605f460c8d55002a0024b70852fcb2f801929465d5cab1883d2fae46bc00a989b002e31fc2ff840104fa520ca578abf2cb6271494995eb24172d50a750f352cea563431c87b324ca4b4493681dd094e5dc4b68ff6bb44002c60a800502ee304c6a7800fb6d752a8b6c92c58837439620dc5b4c1f282b7c233db6c39d4516c295a165c6d68ae30852552456d8c070a55964b2e064abc65987eb139e2834002937f2d9e1e2c40282690f1e526c6d3964701f5954d0786052402c94a92c922ce400288272e0232f4be09199140a1fa4bc28e39c8655810a83cd0f0e2be482788011dae014500aa52944e48003218a43245fd9641000a03e5
              0x21b1443c86a50aae1c4454e9075000a00948bc976d0b2b82cd24be231494d802718d21a1c9ab96ff2c2e20f400494f31fa60f642218bb107a218e41ea8c73853c41b8b8483d90e4a5d958a54c6a070a8e4117122eac2e26007c9738b9d0cfe22f424095e30e0e3d7c2cb8c452eee00145d48e3f08dfdb8870467002655041eb6115c7e589c30c4a5bfc649865f873c41b818b63f0c3658b7f29c61acc6db84ed2a963d5c31d2005400295e5011a001c0049549000631647e086c929c21ac42758f55023aff6da45786a10422ba8ec4bbfb1162a5e54fc79f88a92f063d0c99591bfb9620880048669010265082150c4f0a7f2d5065516f92bea1a8440d92cd089e2e0c37696ed08aaa4e82150545003c889f19c2571401080112c62001499080032c9a001c1bd98bd003a45043b68b2100ae56a463d84f4c97991432d76162d306a5474b5e98f9175a2174039884312a2138f1e16001c15f94f32d66002cb15889900e661ec78796d32d4e57ac34b88110012000c9d3913b227e01442828c7508022d34001258a4c16956528ea19641e9804f18e656d45a58b4fb6d843a8b9b8b430002962528e25454b5a806d112633540378a690c1e2154b588287174a44e4ad893c90ce25a8434893a1079e2df402596ad18df952a83300044c60842329ba5444328979900d2223c668976900265e34ae48453086656d4900924d1a4a16b400a827d174258f400c9875ba833aa0c4a31aa00a7b720866000a4dfc6078eff1d761a1c2c48f1b1d5616fc19a96a32d66432c5b9d4a6415c56248ba858901b098a303c750825110d224a4036ea3712e0976316c5988c5d002c887f19825404b5093312f9a285414c8413299a6374bacff6dc445dec31f8441084200a4b07960b1a1e344c2cd923b17ee09ac5c7e5c29c422594a906e30bf70a6d03010006001c7588037002e2be4880847f0a79911b0ca74e8230671068e164c860968d021a81192b2e0034025968f25464a7c2b5848108f7b92c11000906a77482110c4996a410aa60c4222fbe199c00382091df6431c86184a12d062c642cf803d)))))
    (cond (Nat.blt j 42)
      (cond (Nat.blt j 35)
        (cond (Nat.blt j 31)
          (cond (Nat.blt j 29)
            0x4bf4c2081c633ea5b612e2d9233e41548c55a72c81b800780014a1491d52cda007404a8933301a0434b2c9849277223c46de8dc91a0e6314c6098cd31924a94afee4209c004c5dd801f002e3424685800f19b65e1c02124b64c3e8ac52cd200649648091125e602426184f32caa00b4681800b13de01046788c67000623b46dc8dc51c6a4a84ae28087149656d48e484db2fc21e4454385c5ccb191cf258e2e545d78cf11726471c5db88df3016492c91f97df2fb602b45e991af1a0e239cad9d39620ddb4fc8775aed39540087004633e4b87995b238e597c00789252c9636fc00f98bf252e003721cce001200145d28ce7175a235cc00dd47e25c56cc2c8a36a447d8fcd325256d4a848e2518ae225c67096f1a95dc3b84428137c25f96411682239cad0858fcb818db3251662cc009807b19da46ecbb99653dba83895884ab122e136c25d97812eda2324cb28b9919de219c6d088d919825ef4c54800f1f8a28cc47991b1edc7219b71d1e11be5f14be08ced2b3352b8e57431620dc5b86d7618aa110bb0dc877058bc6d1927b3147952cb15a12b3a3a6470680cf187e21fca8a8cc92db352bae77086d048192d900ca329c362980d2c5200f493a800d000640442a88bef17a2033f2c4e02749cb98370192131448086c300c664dc021804700b2561c9958be10c8649cc6cd973b2b363e8cc0584a5230632265cc8a2f725d4464187bf000e12745178a090b465d1432686a500be2c8c66ca949885552788370600c5f28bc71622321c58c80c3163a5e6c29a812ecb0e8031edc8380ce88f50d6e015cc95803700760134abd94872026563c7c580cfdca4688ca937516ea4a74c208a89251a4b2464bee54945b952506ed19623d9445086cd965a82b838195e32f4e2f6464986ad0006480c024804700961585198a06c694b106e00132d4a65504f3da5e43b8bc3db6d29540bcd22c65e1ee589200725da64aa0c6a00162bd54c6102ea7532888f992eba73c41bae9cca20579918515effd0621353ae21dd254e6356d3f41dd6db4eb50122caf688c70d1200a4c7e8009001a007caa695611eba45a49a48b4924c24a7463580a12cb200546508003
            (cond (Nat.blt j 30)
              0x11d12005c006801f044e28ec6038ce5002a003c69a801102a686a725e6007c99183c72877d750d176dd3c367f6ea1a232525954cb2815d31321e0428396d10a12000c8488c4d1a4a3a04b0c8005c2a2869f25d6365cb7d8f772c660394a5b992709fe349c0049617054e39fc006cbdd21d4004c10d8a2f17f63364004ecbf625c349f65cca2006e8d1f09ee1a5c971991f0de395082130005056a39d7657b12e17e200245128acb098693c931c2035c68b8cbf1a3f50f88370d1f23afb3d90b517b5d95328853b805142979691017a25ac39693411b5a033468780192e326444344963d25ba0057fae5a200065d4c05a80ab2c0602bc6858cb50dc20a9c83b8d1509ce315468b86dd00a089671b520054b8a8f5d2c326434b1c933d0192342c3948003015230ac9fa960118a634a465992f108ea013f12ca369c00997132936481c0078be7321654ac27c8529179a34a45e591ff1ac64a0c93b9813ca87219ad7610aa32ca08e7b61162fda3994af6829da96d43baa0b106e1a3b6bb505512e3009889571b320014b82948d23f25ec4b3e86752593950eb1427016e60bc9ed8919122e34a44938cb51d7657bc692892b1a1e00b512a660b4b46812d2cf200f400a80132e7a349c00189111bd20834c7692c5282a00d400225cec009996f288e04ac97d989f15ce02cc2728515067e319468a8bb718d6353ca338ddf1a260034c73d4b6425c5b745078c7120abdb4e83353a640ddfd90213123b178e495ed769cea2ad20007000a34246a1945b014e316462f83332e5e658ca1d84d9023e1424b0980e5179e319cb698bc7140a598c208e54b20cc55c45e181fb178200a30006657ca1b8fb318421c0cc258941023614147db96930e7e22e4002944f28ae583c070905301065b3c61695db09e61e2c02324ba4c468ad501421c04c2484d3127e140cb328011287250d47d88c1f001a00147da96910e7a22dc001960d01be003c0408c092d9a57640428d19185633943c4809719d213c4ae2979509d60f6f1ebe30a4827847745de83292cc25c945d18ba1207a2f148ea9259249a5824b029601
              0x1037a1f84002992d16f26714b848183200a1c6487a86f5305215846c4edd743dc34ec1d9809706a64b4c1a78d65306600152f1a670403a81b90b460014b9c87dd164e2e7c5a7844109624e64001922102fe5fe438a8499c9298183305e1a3900225e249d49781324a01c42cf857f20a21ee4a34872d16465b44a688d691b3a514457099f924cbb51d8976dd31444fa493cd42994066e5a9d4aa16ae36ac10198790622c54ea35116302e6060cca9442a2ec3b74651138b210601a50b1e65c4ad6969d00720f6470687c90fc2000cb32965d1eaa1544700858b084a29647d2902d0fbe1da4b8c850d0cb7969b034600dc1eb87c70fbe151c705805f0b1a5bbc016854f00323d4c00a902b021e004c001910320e6001c3de91df254e61bc18387d501c2002b0a9a00440d08035dca83885ad800796dba5a8564906d27ab50a6303f91aca64ac32ca5a440cc802d079a1ef43ea80230a8a00246b280550b0665a4220800b004a0034bac96e51e92041408b96451c02003c810853d07fa2c340099435148e0bac5c582ef0f660b9c3e487df194203c4c04ba9904500cc09971b115e0c04c33c35d29550d7465500d105ea364c009a00942bd9961087206465b7296a0037b7d9515174d2db23cf407c8df5db96288098b4596dc85a86fa8d7107da2bf6a194e282fb94cd6e4b043d7cb9d99432a0657fc485cb6e3ad45864be28b0f27da4ee4b828003155a2dcc3cd82f702ce6004007615a4af7928b2ffe0bd45b880051b020b8c135914723772db745518490af5927b1af2566e5b6e8ea0ca1966f02ee002c1d5879b0f662cc4b978ddf2e2e2894ca3841f0ac2505c6e984c5feca54985988b13dca5388001961323865edc2a08f9f09b4851502e2156c69d87351ee214f429f925d18f21def6588222fbe1f7c63a93b31fde5b8c96182cd1b861dd4265a64e4c9e83d132ea00a42ab9445007e53249f486b11f1203dc00899012fba4bf4b228d37057e36a40058c570a2231fc69ce53a90cc4fbc3cdedcb045b7428a80052c4a34c466d87072fca34ec166801f228234f48fa8021147e008ee571cee0b8282b1))
          (cond (Nat.blt j 33)
            (cond (Nat.blt j 32)
              0x45d680051ee20e1767aa1aa11e2003c2de20e647158dfdd9ec86a8c61800b03060da4046203b7b6e9630064f7c55f99ff34e64bdcc5786191c1e000cb85837b22965bac5f58a2b0afa3a2c164e016407486172fca4ef47348bb333da67f4d3892f5315a08b485e97b515fa002c8a482ef86ba43a84728be716062c8f658ca20aefb3d4ed50e8314465b8cb6f8f5fea7fc4b858a8013c06f860d2fb64ecc72f8ba933c669ff7210e234ca4ba4d389a592df25bc4b76857720bb9508f0305052239ec15b8e730bce16a42e9e5c33c58c414a8697c971989b257e6a0c0238e1508fa3794c95981b1c06008496d98f30a162e665698caa00322d1c00b98b526ba4d4400997e5004a4f645888005224a2d1489a96f52de2236e576e92a206e0d647359b750b16dd40c464846fc85fb089256c42af84f5346e631469d80052d9a35fc5a1caed395439cc1a885d646bf8e69069f2bb88754aedd15438248e884f4c02ad432945b0455e90d109539803166269ae56a10aa000b74e8b16db16f2028c9df97cb110e013495396bb13be430c16520014cb69119000e5b64b6a800921125ef4bc090150c378009164fb74e51969222bb50eb16d32d9fb750d10812f6a5de48068007c2338acf077662bc5dc98bf0636619cc818ddb2e9e4a5cd2780af03e61774ac9800fdca428823496b90662002c5b08aa9da652887538e83daeb86a89be80171bc65aa4b528f311e423b84bd6edff4355b71d8970b4104da128ba74208d0c8b5f01124e94bd89a29255a5c0401996a11bb642a400590b1a653180198a9b21661d9c42d8013251630b69d482a732094a8c42a02c600dc1a091a106b7ed319443a476bb21aa26ce009103aa00c4ca297a92f42007400490710fb252243a696cd168653c46de947110222c0401180250af25034b488d8902474ea4500271823b74a51189d2142c54a6350005401497a1011207342db99052e9a1fc41ed8b3b16c65074ce6845526ba334c5df8011346a68a493486a50c3a6114c568d7752a841a8636ff64204dd91fc975d2904460c4b38870b875e43b9d4a102e000f74ea510169c03c80192f225cf45a9934d2eea0a2c5d184b5
              0x1347a02b409e866b05025de48908c3d2ed26897b2be1ee311e3cff6fb2a6a18063ce4c3898352ed20014be490c1ca74585d39753083e0cf45fc8b0132a64e4c99d841302ae00a51ce604d41d0a99014000cbb7976b2ec64e3cd2191173466688cc258f2f1e065e5c7138bcf252e469c4c590bb08362e8c31d2028473780070006004cace8079004f8b4f31be620c139865d2f7e468c8cf8b291c4602147959a3328165edc1848a010afa396c4cbed763b54582431c6004404d8e69025609bc32c97bb26560024d2184fb233e1eb772a122ea843885908e1b091e3c8f2e10426344a5004176815f174e2f041e697c51dea3eb43d0807f00498b4331a6636c0048e610ca2690c002997700d6393c03490ab2e8605745f0810b2b062f5c6d780791317b4dd897056f07921a3f000a023c72e811f00162f3443edd421c4240c0116396408d825f0c926aecd518045002664dc98f98d3000668ec1d8800717962f24b9d83ab1c1e60cc8bd971b0022306c5d1896b0b5a2edc004804643239a31231b7508310e0b17e23c4c9f58633487297dd000a2f4c08a896d17620d8412c9175182a190cd1a85a7178a2f0f6fb29aa1c0e60ac5cd8f8f2e26011104aa18fc28e972d2e4242469f7292a20d7b94ed18110876005c19b82d505d22ea40216093cb95886907362f2494b970b1786632c70b800ccd5480791c8e6174084824d0c6e2f2c0018bbb17c636549ee8b331e1a0107003a6a3c03b824b0c6a607cd0d93fb073a2b6cc0193db1d0e001661042227024104c728b232e422f0c58e916506162ef44768c05072a5a44b8298c51c2201030c62091c00c981b27ee2b5cbff93d71d065f9cd0b83990a6e00241c482c595dca4aa57728ea15aa5c6c8af830517fe0e3c0e083a72dde04fc909839931ff2f746550604cd4193073536000cc6d800f2706006901f2189c11e800f27da2b34bfa93cd1cf22f0ccfe80052e325c54b8490c920f20c8cbe082bd20aa0054bfe82e7b8dca4a800ca03d4311823900164fa456497f1279239d45df9a09071645545d98bf5)
            (cond (Nat.blt j 34)
              0x1000a018c01f98c100924e04ccc8c3f1c1257740b299cd01da3aec9fc802932ba5e7461d8143c5c998c31732015c9fb800d401d804500be03a40bc82bd011e003cc328363000a4e149be99950b5a30ec004989100ba51b4003895f169a3c1446b9875188600948a68a2702da365cc22801195d843a801083fd315e004c7ab925301263abc001605d40458031006e0ae4351819315a201a446984a322920d3cc20800d000e003c002988d28d3d50e71613168e3bfc007986f247e00e1318a05c415a869f1846312c6fe944517363dd402de00ac56588cd351e307c018803b00aa6bbc06f8ead0a2a39f4159869d18622ce4cc5966318de180401c818f2f162d6cc5b95ff30e6049cb07988718423124611827903222da459ec3881c39149ee805ac040802700a2036c75485111cf20abc34c8021183a2544005988311922cfc89f9867306e69bca1f8eeb00120d14bf992372c17d96eb05b7000a000c4e8964918d217ec01981212f0a61b45aa95f931620029009a059c155858d06ce0db41ac978330d6019cafb83ed1dfe00d505521a4c1938b7d07d62e0c78285f70c6631949cc8034c750804902c600644a488c10d220a9c03cf6d420cc2cd4c2e94351dc2005489a982d34ca2dd401180850336304cc3c802d26da4d94c92997d0b2a308c0068155841a10b8203f65a2c001c18f83e300ca3bf7fa19620c530dd88751235000c803d05360d5c1ae80332ee63bbc02b83dd02cb80c505324f4659042216e3b2ca110b6996dca4a81aa976b0d1e8d6d2b923e642cd934d27925d744da8b6b06a62d943476001cd35814b17f6003401880bb1d120a3c33c912f005e2ffc6258c2505d794e87035bec87781908d6727860007005605143399a5d0a2a12040148003019e307c3e0835701439a5b003612ac0598e81236e00140078029028619c4ccb9887167e39bc8d98f3f180a2c34d23995f268e58cc18e95d32f96005cc23848d066a579e9ae10ea1a5602b4015e39f409f97772ede68fcd178f3b000611ec8d980c916761775
              0x82950006331c9a389250db2463c0bf98cb03799511007a00449ea994d27a266240e2e53abc29fcbc1817b08fa631cc459573000693cd1d3204c401c97ad19a229ecce893d13292070418286ef0d9e62f4c5c94e9197e0f4c423d43e42dc555c59298d7197e000c0a48c71198e455c16493b30642218466180c0409699111f8208e477498b9197662d44218b23006a5ea46668009279229dcce693cd328a0d5c375984d185a05476e98622a6e331c0aa88c5da753888a08ca71cd634e423082c5256a293699446001681b505f21b8cc228003307a6104c1a9415281262c4c568fb134d2633409884910a0e32d4c0c81d535f24c542789145027e328c024600acbcf8e2f19861b84c2180111df23bd4bb183d734163b7c00295931f5fb4ca711ab5010a0e2c023e009cbcd8cbf001a3bd47788019366e06bc17986dd1d26000c24b890d2fbe265499f8093196a32248a782b9008e80252f3231e4c1e8e29197a002c7798eef2eba0f4463d8029a54108800a96bf00366ccc1948c1bdba6388b0a930563a742a8d5f96ef95ba84a8c5098091d2a4ff489a80071926000d2d6e004c089801b2f1e387c190992f03460b9c3689833365e59acb3396632cbe0f1c62d8ed533f6590cb118ecf31760024609960f000e6b9cb23964b173e3244971a9d3a15460149fca9d2105404ef09ce3e64085947107c388f909db4c82700b6c0038c973676003cbc19923032e459c14a985f2c4e626c194961700123e0c73d80031dba596c96b8c4f198258dcc5780034bc08195064e58547c08e79363a04142a68c6197536865182d70d823b5439a971f0b462e2c352814b2c6662ac6368cbd053a4bbc8998c99008080092efa3284ba2965d1da63b5cdba438b6e91201b6166c845965f34862fec01f23b1c022801133ba3ad400381a72bebb74ed0bf7019e12e4d1d85832ca645ac8f380c530265e9c4c680d7954108805998890816585478e8002cc6399d3008a013c03480f30d624e1cccf85b7188a383caf1896918dfb708710007000a5fd6106e82e00525f3c)))
        (cond (Nat.blt j 38)
          (cond (Nat.blt j 36)
            0x9241002a00b7b619622f670db6e75001a401a98d7194600eee9d0efedb749800aff5d3a4c5394b4c85911a5a011cd988c85309202842d38c41307256a42e79b0100963cec02799e131e396ea433142f33c600a47b48f3b12e72db6eb5152d0422056c7e89645ed96288329800bedfcb8a8c8c8005304248b61a9ccaa2f3e3cdc2019897002225c400ae00c482e80090023fb0a5119df12da3cccc498014ffb6d6323e53ec008c2eda1d4002cc0afe522ddbf95151909ed8528a1f6d0ea12be6744c428f2504ac921712c30b4e655095b1e4262040083fdb68330019ba4138c01895512a3d70a51000e4cdd8005320e31cc00594bb0ace340c00e9b0718b6607c2be8c17301e629c660848703d6632c00795070b1fdbf96d50bfd002e26f4009890500225ff4006a628c2b18cff00326c0c62b981b00e6001cd8fdd320dfdb6c930c6b2cce6becc198019003a62fcc9f802129be339c011971b179a00a409f8943342e3ce49ff83c3192e002f0aba33e42b9801335fa3034c029af930626274d12ff6e2c532cb9f8c67002a62ecc9d9b0f23be31a40678f353426157c6558bf10b02003c9fd99af2c06000c00e801f2bf60efc1d38c93001598f9db86486478c8d2fdfdb7f897103565db43abb7ee1aaed65288003e59b4b3c800f31da001d18ae0014004854b19ce622cd0998ab31c63f8f2a1c6002e2f84496916d1e46496400320014cb598870a8e4fccb279afb0177b7509105492ce263940028007001a59949a08ffd199e00152ab6620cd0598a3196263dc2a4958f31c7fdb703376dfe45dfdb70937f6dc04d750271575ba843aea00e319a3f348d8ff6e424c14845e5802722ae6c4c99592432476457c7888f0d197aa6550170616c37c813b00865edc66d801727ae4f6c1b28a8532a6676c00195ab1f8e006ca538a7b0536545cd118ef71f46027c82792db08e6013900825ed466c801527aa2a0ccec93d932a20d8c37b98590012529489c82992fca688477a800302ba00f466a983d269230e4aa2801102c639ec1728471001f801327ae653c0038a77226e1bd4a4d8519361604dcbd98cd727a62a04ceb81c7061633f465098df
            (cond (Nat.blt j 37)
              0x1003618fc3449abd30ea68648bc90a5fedc4198c25e5209c0064a0c9a4d0060800b00866d0cacf8d77331e638c01c86392b26000c3b9800730de684c1fd963b2bce019c00120104c7080370b764ba401f9899cb7fa4b8017600f4d9e95991ae26624c6e80330b6e001423a989136725ae40038fe532b20074994929900123b3c0059a392d820a6c03885e9006e3164cc0863332525de47689a3d039a3e544c691c923a3f94821316db00be026c4c38f97348600b700726cd4b5afd43ac3f7cca985e331ae00c4629997b366e564c6b59983263e18b4ca5801924a618fcc4f988b25be1d9c003997300b6565cb6b8d6d97dba5a876494111d8e68c61d6d0ee005799c533d2647401898d1004e16ac32cff6daa4c0014c2b99ff22f6422c037983327570fb6a751a350054802b327e491cc4992d30eb618ccc3f99bf33c6002c3109917262e3e0c943c3edd2d4689475eba95a0dc638c033805f345ee6562170f81fedb109898d8027c2e6802131826c7400d8c3d32ca185cc869a9530ca01e400599d9326b970ef123b0c4e621c84d9873cb437896280410e9a65648b48055343267b4d128eb130936e64718d71ee766582170f7500164c34012a640cc2d806f002e62dc00685913026688c30686573516113c007986b00460054cf587470016649c01d922f32a6188c8b1804fca4378d0899e5343a3aa4c20d3991c633c7b5d196085c3db7fb704262606008b30a20034c56edd3a416172dff12e300a6854c7a80610882617400a80070e72615489685b5360b51b74f50c2332966c1cab18d3b32a65a2c13285ffa86578afe806523526754a2e9869006e3d6c7ae80c1007200b4ca0802040019b032abe34dcca798a303264aac00a9867004e469c00fe63b4cc685ad1a9232e42e1806700c66d34da48c5d31026154025994d002e69946858ed5001216ccaa696a932b22857fb6a1262866252fb69da216d261069f6d0ea00a60077001e1ca4d30804319620124b56944d340a6394008801329f216946a0805b368a3264c2e85bb18aa6134114817319fe31f4004983d00a374ff897436da1d5dbf7515000500378c5f
              0x1313a6914ce299a9250a49947b38f45001a0024a8e9ad500063aec9b88007019a48740358704ccdd926b341e4a3c00899a7324e647c90dee3fd25ddb90d1109f00ce4a1c6969ac31ba2543c39f9b270e0699b524ca6824944800b33426644bcafee3a0cc426c03180051a523e846e697d30306013b001644147768c65eb9658876a806f3636427c0059507277e01372502620404190613112093cc468317313a7044c9e984d33ea01340069a35336a6667b71da224e6494f721c61ea63cc6d721cea21f6003c7718c5b0ca63b34008806736263b9ffb6842629fb2c9b43719831dc2012b013667a4070985137224154c3a9881006200ff71d9a33de085c016800532f64efffb728661be2427467497bd002664040b6801103e200dc024a413c9b3f6cb2c52db0e7532ec39d400cccf299dd29ea40ac8048ed573203bb64ca221b3b726500090046336cc799133000a000cd7f94e7353603e4248801b06d18005008a8673002a689c008923b33c601130d424ac4cd48d4718de015c91c80b900889cbd0d3e4abccd394fb842ca0ba1cb282e000a683c00194db35e636642a08d4109ba48ccc7380b300a2010b351a35dc075900f19160034c729125008486471eda1e1491798e333afdb1f4971121edbfa8bb6e10eedb958862b9ae72f7e6a0c0709005edfc86a801fa611fb73e9ee019e1a243d69003e6532887e989cb381e4a3c8bf802f240e65ec3c8ff6e504c361c90a938d27323d147eacaee39d5083941776ca9443a8401de0084c22863b30826354004f6e7d45c3d3400a99b31b6e418ccd593170147db5091a411fe63f14019800f1f93b7487127f2506005ccbd80cb007398cd32ca6574ca4f6e54c5fb948336e521db9482137f6d20cc018c82193071fca3edcb4b8fbb05525cdccd3f5fee4543becb988edd006c800bca4158c5e982d1e6e368482693011fbe3ec4006800f00964d36e93706e1f6649ac00ef6dcb45db7f9570033cc9e9ac500a21a443238031001e66348f098b925f21e04004933d1f524ab40149a4d1dca4d849cc990d00170fb88751a57732a10b87d4e5081c4cfc01e8031c2fa8007330a4744c9a804931d200fc2e18671))
          (cond (Nat.blt j 40)
            (cond (Nat.blt j 39)
              0x209f488180b3278e691cd2d8fbd214a41dc0039bef343e032c1b49a2f2227fdb949300b91fb602f4d0c99690f663e7455f8a69158a6997721cc66017e00c9032e5d4499699f90186034c08580cb2b1a00c7032a65ec05680b587ba43a872e910934c24ef4047909b01824ca4018606440079977004a6b8c00b803f0f2271acccb873f36ee210c70e93bb0013fdb4e9300b3014e02bf72906175e157472b96c707e602f4ca9f6db2c4022c8ce8c83080242d47a08069004a00bb031265bc9d980c7003a718ccc79adb0de2043c134d3aea1dc48c4dc2994932aa030c6e283ed33d2028fb29da21fd2029c4308db106a243ac8d597eb1f06572c78f950ea1001535fe001414c925b22afb4ea4331961195a6d84654805f40089c5714161cac108870b359f4ea6b00290ef6660400e9a390262024404f8013029e0034e609955314201d400c870b214a023cd0c9a4197d843a84c388e52afe000c7bb930f158220ac04099fb1f8e47fc41181cd10220224a07900700bb9c51002a022cd1e9191346a01c4cbe907f0026cbb08750f2b226601840029b5b0006550cc19940b1c7e013c02e66bd40a984eb00ea017100d61bfc9879a07389665dcc438dfd1b4a14ec05a806f022e68fc94b805bcae286fd261a6814d7c876fa87528e239aeb0bf6332cd19808102d2617c05c8701fa752198dac9b5112a22d1c61d9a6d186644d4790805a4d1392b3388665bcd3399e7339600d49539287006e3e247b391331e0a3c7c0029943192f2db48750c91008a6d2484895352f8a016532d6017fea11696d843a8845803f00af9ae900126974cee99c1253a49f47bf8f5d000e44a40138efb1df24314ad895a101070fb48751563005f0e5b43713e11dfe54a4d9e8006c65b801500ab92612be2109c0189a1d27fa32d40459931edcfa4b802a670b4cac98a9314a6274c5c833304d6027c83e80650dc24a7400e95ed24ba003402c8067005bb90e16e3b2408f49fa93e527e2014ca92b2ee39d44e3cd6d804300570db8e75151996dc73a806e9b2f1dfe4b8c6ea8c5933b600d49378ca500a39899
              0x7fadda2034bdb52d113e7b7eda5a83b1800708d26fd4b008475000a5f54d3e821702af4fb90b5048b0d4c84a52ed25994512955d010a99d72ee61f844638021352e5d9c511955b00166fbe5aa14aa094a128c009ee209c43ce5f7216a04166a340958009ca5d43b82be2252f694c426092e595c040e6f84dee8499b6ca52a824ad296a0ddfda8213007fc0228029004e404c0119745001e6a5447f93310cca6e243e588b1005a1ec44b397892f0a5df46128b1722526a74956800dfeda549bb6bf52eda53288cdb800534f65c1cba590d1354e6a8c480916f2bbe017cde79a7722ae241f21750ee00fa99c32f5e011cd2b800d02620054024a07ccce09739ba7628d4388f126463cd43c9900505a2455fb6a1a235325cf4ba0811d34a20107fb715260253fdb8813653aadb8a651000786a532a8de19b9b2b9658cd4c7102e03d68893085a4efe94f106e163e5714ddc8077495ded422c69e4d5a91052eb2137f126e3fb403ae74d43aa9d4133ba6764ce68013a84118e579337390e6acc74f9163003203d4d29801526266edc7fa8ea1000e06d403a674c400c87510eaa436c7f393fd1fd66ad4d568009a841680028e4f1d3a671c0069c8365da43a88ae81af03a78fe13a5643549fb80131fca6abcd53800335561cd4dd99baf1cb2003481199cf00124cbc0768e9700e59711eba768aea3b52e029666240a6804100e299c333764affb6be12e029201c13a67b94831000dfedca898d5d81ce4e2e9b39361a013c01d909375a532a801f9c93a8535a994de33760064e939d132a1e541ca858fcb37466e6cdcb8867282639040098005b5ca42a80229ab100d880e3006e541cd9d9d0f000a000cb75841701c265fccbb925b026e32a400680b101921604035e39e48098015342201ad3a163d8c7208075214a3d1caff8f41000e40b4891911b00266aac8858f51c87d43b8cb6996923abd95fa9710e300d3997532da49248dc910d21a3db5f8970083007e01a301aa3e8444c8971cb9652989b793b332dffdb74931229019a00cf033a6bbc01180313636012cd93801b3306036c006801f068200cc15a837d01d200240608123)
            (cond (Nat.blt j 41)
              0x7b6a0e2eda8588041985723ce067c5d7dd3ee25c68f40d59441035b50e630b8537ee554e1771cea0302088c04d2066c8b8891b377e751c01587d53a0e450406d818d018bdb48b6dd39c68ae1ae9d6a17426bd45bb8005b9da75a80c781912e4638741f18b7916fa025f032274e46079139122200843eb8f290f9673f485688ab00be000c57e95f916b2403c5bb8e531c365b64211818f009e057c97480974debf5ca94422ac74c91c91f5e5c74898f6fe54d46fdc0b4e539884d2bb4e750094ce969d31346a00543e582e726ea385400796a9228bdb9fd571af302ea648cb83cbe5215435d45ff9c191fc60014e1e800322ae2e34d68936d1eca3ffc84e8a911fbe0dcd000a16210fb25864a5e9c311a36388c6899b4d200242bc37963ad4768ee75435402453a460b64e8f9a4b344e001c3de9b4335866a9c6b9938321524d8c7adf5a994435b4831f5caa4708c81f91a71fba0594b078d670042800d000672f482b80093442016f047a002c3dd87eb0012055769d1603820014d8e9b19362a30f7fb6a066132e559cd1d9a2f273673ac78191c700fa0564d9b9ab71ace4ddc6b19059383601ac7828219011b807d263200147c297b5209e6674d0e883726e2033cd7e814b0001807b342e01c4826805d362e6c3c035808cc003807939b25de43ff90471266003c89d97912f1a4f6402b8157002e0014d6892e13402000c0219ac926ca05c40b79a95029e5e14bf6815535ba4664bdc9b1530ba4ff4ec284c32cfa131426084114bc5f6d4a46b343fd913739625274c088005232a6ac4d6c97810116807339a61eacec5805b000a72bce5593db2936515cabb81ab300e603cc09904511be700c5a29157208224b4d6580510006722cd579ac32e765dfc9af910535b66b5c8d19193012600ccd55918b33d624ec01b808ac96c99f92fca4f04d4687b90122059c5b8804b0ec3806f00a60144001904136166c0c02f805641138051009e2f5cbb68037357a017c02a903b0d1a249dd4c8222efe4e0c9ab8027360e6bfcb9384d9feba849802e9a4d034f50a65119ef
              0x135766acc9c18067376e01a439ca3c5cdca9b4d36c26da405688573b12470c4318f2922d6303c1038009133aca64511752212470c5f18bc39652085538209dca731985d58007238610db1ed606ac95681352f03fb94e936e53a0cdd90cb116b338d63b37ae1962ebfca8a80ffe53fea5d90da8771a9301699b3536a26f4404a8f6f38a276c4d5a884b0066372c0fb812f01b3fdb481376e52437d4d4a9a8ddca738a4d8a8d21da0014001906920ce5a6cb8f9caf20c237dc8388df90246588ce2b8430ca869c39135e33c4b0e8a99154629144da9ca1137226dc100a489fb725a2031e409c058a767c039e5420c7684d52808510760a5c09482bf1f1a247c025801f026a079c08f99951bd26a24b4c9c5100122084dea8eb3000648e47a281c31e961114764807cc1609783232e07c4e2595030382685cdef8db920ef2db4e750da7033a019c057a70dc03181cd1df648ac032977f00f682bb3b32378402b807d10663e143ff98b50016cbb88750003393e5a1ce1d8f0905323d040098f3b2ef602b703d23d0c7478c6902325837b6dda219236fb88750078c158804d03da031ccbb80031e663ce4e2d9c332e0659fc25d9c971ca201e1055e012cbb89185a87c42b8e2d9c7ba73c40b825ab2ed39d43924e4796771df20a27b7f29aa00eb82a5005a019c40e805302163dbcec1802f00621f94d4388113a87db52b10383eda75880429207036e02cf6a1c6212e059c7939c49384208ccb78801103bb49b8e3501d9005e00340049c832cd6544c108e3881c0014b48c36e21d4709cb69838acb6c8c4933da01c7052a015c4009d33004e0014b738b331e42002c623801533d74fb887502072daa5a2405225b8c0c880371b422cbc003967f00220814038275b46da90232cca5974e209c1d38f271d40a2800d000a0087f6e9d2634b60044739946f1b3a0e2b1c66062c73bf6dc2c43664a359a57349e4c7f69ff12e36a3d7fb51500a0e9cb706ea72c10b80f9809f40d781b922ca121cab19a3f1c3a35aee9f50ee00d58279049a755c01d87f1004e037c7a188d5ca741bfb71d260fc2744c8a69bcb124e45f40068355))))
      (cond (Nat.blt j 49)
        (cond (Nat.blt j 45)
          (cond (Nat.blt j 43)
            0xcaee41d4009404889ff2dce19b13c5204344619c49375a000c1ef8e79235e39d40099d2d21ce5c64069209ecc03842937564f8cd8b801d1faa3f4c1249817004e75eccd7971f39ae3ce401597e33006789c08588c1001263fc0cd92510006007cc95923500de6c2cd83804300e64adc0388f350dd493113b223f44c0a98111ca2098c91a84f51f0a492c8cb8deb2fd200ec799dcf6c35573d90d50fab26da6c14068270fccd3971727b66c3cf0f90f70012717c10490dd2472436c714970f2f265e1c12e9d23da87219813098091cd36b9505510e13cea4aace7fd416a0dc04ec9b2803524ea399c0c9969135f2731400a84f4cd839b9b2a0e6edcc0388ab3236139c0028f9d2af6004450e913534eff6ca510b05019a80f71142774c0048bd337664f3cd819e0f13ce455490796cfda85219aa1f506e146e5fec5ee84f5da841098097801b21be008c9aa84fb0dc79bab278e6beccc99e0b01de2264ee592053a26729cb7d9caf321e00247db8f6b1c160924bfb8025b9ca86a8863800322962bac5188025240e6bb43c066cbcab59127a87d43b898c9ae5019297f33316742cb799ca7320e134c9df9af3dba808eaa96f939623c4eea19a23be6e0f6a1ce2f725f740708fbb3bfa222cede91f722da3acc5ac9035002a5fa48cf8bcb0477db94d111fd1ede4894f1998d731c60404003801109d373db0b5000b852d41b808c87244e7e97b9fdc410986d291f70d6a9ad1b95ed4bbf711609b7d7fb9551d950d107fdca7ed4b88f19ac9018280c71f42778cd7380b300826d9c00c8b3f2036003cd698f8f1f223a64e75800302ee00dc01c86de4062886f3b42476c60b9b6539fa5f44ef09269012604548c18011004a5b44e428f8b241662f42678f2f2f420017aea12000a0a7c37920b1460b822123ba2f34e448007c00e80250446009cd5de53ea1dc04142adf642944475c608821b0114808135b202e489b8089241fb5db89576e5445d74eb101bd0206635eebb712a38e21afccd48f7b39aa02ed0052738c04d882d3b966b3c425913b03da019400d815f00960344929807d01fe024c76c8003
            (cond (Nat.blt j 44)
              0x1394b75db9151221399e70ac17080a9200640548289dab2f26687c1449c8f05d602f50786783402d9ca5030a187c0018cd52ada19dca889b91077e3504e4480f040c1893900b2727c102908b120a66ec02d9e0b394623d4dd192c9001e769c82680072b16568c0019c87271e4e2c1de80311f6a730c78c96772bf61e443c595132ce66edc0858045017883bf3942008cf469e8902966f0476782bf3cb248546aacad4195419c45c0969f05f202ed07767814dc49b812cea5204337821700567204f4293c5377a4844f2a9cc50233d75f917137b1f4a79fee7b5daaed7fc4b805ca0ecc95d9dfd0096725400a9f0d37026de4b36ff6e18cc1994106802138ee79ecdd9902f008bb74cf1465001674c4936f5b29450cbb8771361308a4ec6ebb61aaebfd86a8e0680b5c1d2965f002a71acf379ba722c625cffb71ce634ba5dc40058e4b37ea22fc08089bb23f21da479b9799062f4c7b837000b2486455405a20e7c01692a7006e71f40f19c81fedba898e3b815f0bf255fc00d976b3dde1e2cce3829d3c6e0024f359e6737de67ac0949b9fedafc8baeb71daa202e47bc01688b500563cb491d97cf229a5e2e993706e061603952ec6055c486905f11b2716c9adff6e404dfdb903308ad2c776e99037105b2b4a56b47a98f23a64c81b800289a522821d4c917d31e40dc0389379ee83901776e7c3dc21f4070671843dc800938924d241bf889f2482302f699061ffe6ddfb5be12eedcf84b81ae80c50156837b38ba5514e2c81bf069e7144f228cf930426064dbe9cf91f9643ffb29962208e33fc7fbb15418d42cec31582b3031a17d60c7102e14be1d4d65213882280dbc916f6d32c45cee9b710ea2c720a9c05360da4da5812b11aa781c92088e13c8e60dc48f8065304e500c023804b339e1124d9b9d9b30065cfce7b8f590092482c00f925b1c160a94d1786392067b94856e541414a405c83e7ca54188f192393d3603bc0bb9ced3a4a05f4b24853da8dc73aa9b71ceaba8328bb69922c7b90a6f6431ac00143dc8e4d24be095c105cadd41540cd4e9d9723014283532de200d4bf6888b33725ca49f69b21302210cc1409109180773b90750209233ff72651022d
              0x86853de670ac0109bf71b4e0304e8595f30046002c2fa9c8f3dee741cd2982633ef65ffc8ef8003250a019400e836520ce36fc6ad8bed1a765c2c8e2806d2fee783c084e6ba4df49ef103d2264cf6292ff0847b90e7027b045f90fa8571ca1317a76b47848db9203276449388fb73c1204249808223c87d41b808497b7165e77dc06a2107cf749c2100322504f9c80b73a02020cf0e9cf5209662f48d1800900226644d3a98c12fea475400191dd1a6207f41739e350e53f654b44043f72a55260f709c19002202bce7c9d913a4207d402f89ad2c926994d8097ed2cfa4734ef091d5fc872198e9996872426780c9778cef238bf90e6337e42084c766c9778029ce76926b3db27044f6e800939e20744335800737ba3634001904d24ca35040f68d213c4a0b5c067e1034ec580a539de01c4003833b39ce496c84c9255b9d875a8ef88d1d314a725493b804703de065c1a38e9f198e04090676000c4959f23014273ac03683370d7a32ec92f9257019c809f39d3b750b004338ce66fc9e7930d3da67b3ce03800b37a66f2c35ce476e2545264a4a931b2103db90d1ccb007a0b34e5fdc76e2547424e32f5d32c46ddca0184870f1e13ccef19ab73afe0144a5f805701fd9c5d278a7b24cda930339f27914e6e95dd25fa0b1c1649895006a6944c4e97d13b1239fc97289f53baa7604ee2ee4390cc005cbe39ddf3bb642147f790833b3e73fc7f0983f001a3f96e7b1daa0166001ca109bb903ee048e18b506eb5c862a81dea02bfb1ff52e02366eb4063e0fb4e7b9ccf00a277ace61901901c3d75fb171889fd87588b699d7eca958b2a75dae01f198852b8a0abc158987d38c2411ceb2803725ce003c0058007121e71248468015002e62049ecf643246e7fb194a2002e1d5f397e000cdcf8233208a358c01a929b0f529bdd280a085400490592532654ea1dc1814dcc9b9532fa50049e69295000a0024e1e80f54eab92d938a640e401495b705420a8cc3782f10172409c9498005387600b6ebb21aa20764ff4dca80317aff21aaebfdc6a8e9993c3a9c652a8dc4e32ea1dc02f92b520a4ce5488fb))
          (cond (Nat.blt j 47)
            (cond (Nat.blt j 46)
              0x124f62cacf738345001201cc4cd9f9304761b541ca90b7258e059f1d750ee875d43b8e998025266e47048e586e93c960473056e11bc67d8cdd2c3a369408e200ace9b81093a9e77acedf8009056a11b7fb720e601ba037c8319635287a57145279d8d3b9a5ad6a53206e163e4d1c97d80e5150a332c8e09df315775279037011a4ef1802300c67aac4c281013a86759ce73800f038fb52a912d307160a941f58199dca538c7f849738b627ef2a542001bdb92b1125f283675fc90f9217b5c963a8c1a92111f0a484c4af9ca5edaf87b839b27564eea801500aa25f400789f1000a0034ebc941dda96419832b9c57242e483c52c982f376e729c194920d241604570432270c66c9d1d161249dc90395bd24b3b90876c3a90cdfdb08331d0f0b4a924d2a8271343aae771c003804701ca74bce3b9a77050e7e7ce0798232c0e480c3129d6b000678ec57f93092d1e600c08967034b029f9d041a26dc6668d2530324c34926926b18465a3436f98012346092c3408683a93d41b8ee780de4223804101be7484e929d29005272b4309801d3b82002c37d9a7107960a04fcc81a538126c24c0e96012d2247f4f08861f3aca000c041829d3ba25a2457c93212fc24c94013824702229f0f388e7c4cc4d828903a20e0412dee54841b0cb8287472d6a78c468e97dd0d830e388171dcb14f65c9cee3d4ee39d4043d002676dc00f9ca33e0e70fcf85803701aa745ce8f800f00f2072400191fb23e66edcc098ee53516066c05180db421d801101a6746401a9db5001a4a5c8179d1d003a728403b9f05387a59b44e89d890c0e027c1b49d153ab248e435d8aed23d618fc1bb800b391a6a24d3e8a530142463c0cc8a89000e7706a7710eaa93dc1b8c1683ab021a9e6b3e0635bce119d93153a324cc13d4a6e0dc0e9c08624afc66894bf187e0854987809700421ef9386259844e29a85300a47948f69d4d245a2b849848d0923be0a5f72104263b6e4c2c004a00342fb9ef5385a7be44a69f45018607b4343802337f236a4001928124f2007c939811b3502001469e9d6d021481eb
              0x25c74f5c84b72fba6294080e1354562801d39ae7e7ca4d89f13fc7b4a8b02db39b27eb4eda813739927e14a309d993b5a76c41f582951a7b52a6f170b052e08c40088299953a80b856a97fd2fdaca609089d05fe3bbcee783cd095a0d0ca4bdced21d56db487509b5000e015cb1b8cc73b8e080cf55dae4995593b48750130c4f29cc93f3a7674142800b0512088c14597f1feda8098ecf9cb73ee6777c763800724ee0d6c753839f1d5609a7b67e1ee15af94ff09709c539fe45a4c45830107ba7a7cedd8feb1fce189124de3b0c097209ec0a89d9b3b2602cc4ed9fd300e675fc024d4aa2db528300253ba64bf41be9251249e520c9819ecb1c96008c10a8005261672ac004f6cfc25c0e440962640caff9cdb35b60bac256a0534006619ce399daf079a638cc3f98f71d4e7a4c1588f9fa72d41b80da800d0256826f028a761c01e80a7003a4bd497d801b041a5b9c0339dcb28f6491c9249d733dde762cec78a253946003c7e5800305e2047400b9177269e1a5cc41812ace549f6d3ad263f4ed483c70022002ffb60426a74d81ba9cb606e30e76b94e551e850c6798c71f7a638c7e697c3024f9861393a7d84eaeff6c10cc097c09a9d77005a025c00692e525d6002c0fe96d700ae76eca3592373ac675fcba39ccb021a630cecd83b9249e637f29f612e1f8f4e7b0570125c083811b2ea25d065b710ea2f76492c09260b4420b9c8925d20491004204a4eb59d7338e600145b192890006289c9738043390e09d41678123ce8c8413059209cce28800d024681253ad6021c4d79fa7008e754c00e801b3a16759ceb7824f0dd22cfc95683952a1657cc9479c5b0072476c00791e1154a00140309637349e4d3ce5b84110bde17748f2f6d49441b84b2e9e490de6048904961b9402192a93a0e4a2cea795ef006a002c6249ef706abb94e30b39002e02044d49fa13bea003c037806dfca96886fc800b000a5afc0bf82f7388e09a6a5750ee075986f51532795c02a91d72686047f2397b0ea633002d3a76000528ea70e408f2740cef380333a7e4a64e7b95df004a0e04a7b9c47)
            (cond (Nat.blt j 48)
              0x2147428c9de33a06648cb1d962b17924b3421397b30856658c0a367ed4f0e9e953d8200c416e9103001a81e457a8af13a0273e4e7ad421942ac72a5162c6bd508b03b322124c4cef5943f178e4cd49f791b13b66594cc8d83c33b262f04f4f83c108525eee5f710ea3bb237b61cf286e0f5a90f700ae000c9978417000e5634ec683832c9a050d00aa57dc011833f2616009ccbbf6cb240509003e0144b658c9b3cce7e8cf059e8317764f8c00885053b9e000c214841307c6589c833979f25727a4c20b93e702838439009e009cf5690ef186a299cf58d432ac79fcfcf841d2d461d1c8c390f900164e4cccb843504a21016df690ea2bab72fb49712b100067f6c35f8b1927be26546879ba3021880472ba24abc00a9de13bb3751b49700cd2e5e04fb36ca6d24eea8161027c93d31756653cecd9f8f1c9a79cc0078a8d0bcf4b908750cff254e102c0b281671ba2001419d90eb1c9e002c04593af52a741a8f3d816d1aa61dd126a3f50e6331b4ffa841098f3c93cd0fc38003055e1d2453291b721c21b5cb218d2d020e84eb0066100c1568a6339e273b4e709fc53f6a7e74ee29db128f20024158824b0566606400388bb3bda52d40019e65001a4a140028015063a46d410e90df173a056cb2086d526f204e9083673acfd9800500621004e779fc33b860aace6f9f9b000e0abc12482b1302e22e4ef594b315b251dced79dc7002a4a0fb5942200ea0c64eb293072c9a041709ca73acfdf9dbf054e00b4e6d9f9700060aac12282ad3026771c0a494733b86739cfd783fd266645c41429ecb082659eca5793ed3a8e0c5c19484c502a204e313c62ae4043f6d21c4041109be7384fd49f793bc252a4e729fb93b82050cedc9dbd004e0a84152823f054e60340019dfd24f63b04a56835521a6005c19183ff003a77748069291026e9ce33f6e76dc14f8025054608f41529e5739be7e9ced18a55000e469c10790d1029658ce9d3202e659740a809ae6014e669f8928ca7374fd89db539b27e84e70801f06360fdceea9d55200a02048008309
              0x4f5b8021056e0a2c23c80132d2e00549bc801726ae58bcf3b91432a4629ec00e90872616420cf9d9927001e664c0028a5f00ee764cecfcb2538dc4c2c0aaa7b3c0119e53013a01acff79f4b08aa589c00d9eb3003a0acc14384750032420c83f9f3731de4c1c005998f0b66774cb49937526a644fcc919e57156a7fac53c800f0022004cb15951f14ee79ce9d05617721094bec9e110156001c9d8ed421c5951b037008f1eaa02540a9a000cf638063012a7f9c00d9f43089a587cee580133d560054155827f08da5a2c9b6934b226e792c008907b20ee7cbcc95991b25fa4bfcf278aad3fc629c400380090016588ca8b8a6f06e6376cf13805b3b4651dc980842b0842054b3d8a01840499fe500327d04225961d3b920044f548013055209f4235968926d64d2489a9e49001e41e483a9f2d32524bec97ee54ed25c4b5c0749e4b15527f7c536e52ed25d950a176e42c45864a868a65c96da4b8f2fe4b1944005c1ec8dcd083a0134a34814f4042800b00a67f5cf99843d2c1f308651e99da945814b826b08b20bed04da0971626745cc338021feda319b29f68ee00420bf4f0591d107c62cd41eb83cd02999fcd3c6a012417a8aab001e000d0488b0d16127464e889d0d00362b2c00e85c72ca2007c1e883df224e4e5c9989e0928ba10348e784112fb20f8404f8b3325d20531001a661cfe59e33008e01e41798aa9000a0dd4228ff6e53cc1024f06964d27264cb47ff8ff725ca6414dc697c5088677d40a5a117cfe38a8d008601d41778aa523ee43a489080032ee64caccdf95ff08ba10b408ba14ac039804b05da2a8cf2494f900626404001a00d06a20bc4f0299ed04d6116ce78842b2a7a408ca2a92e108120f140a52116c01f80710bafb508112e503167fa496e842729ca052508ae002cfdf9e273d3e2a140369e7b17af4ca651134308564ff46fa801fa96578b6195a300521474ef38005000611041ca91a3222a009ccb393af3366114421095f300464b44ffd86df028f851b3bca7ee4f109e9921c258f483e842907f24b3cf54842d2f6a4ff4)))
        (cond (Nat.blt j 52)
          (cond (Nat.blt j 50)
            0x439391ab026a85a301d602e402593f9079279f400284bb12e67a9400b8365163618dc71893332d82501c9ac843d20d6000c9d0848120e62b6ccfc9a3d087605a10006458c00380b718a64f04b6f9e1f33ee12ac23d9e431bc632dc73d9351015e12d4f33868f21fe60dc2579f2b28fe059f000a004c00b80b501ce0d85080a0fd16f27614ebc98cd010e669403486331c5a10f41b38471249679f4a64801fdca33891c9e3b08967c9c21f9e5b086a125c2588427165a1094f318ee5273602349f58c4f0be239dc2568166c00780430162038c1ae9475225fac641113ef16fa0efcf399235000a83dc5b99d7f3ae6111c316f6b7d25c10e4cec9e550162124421181654263800929424de4316912928de00f406e84ad1f6f2bb487500cb1eb67ab7654822080e313ccf584c109624897f2a54a61d824e1c097e16340028035014603541a78af9405651945c6996341be001c890933f27c65f1c1d98f3dba7da4b8f32922737ea6fa421c8b65227a3cf4f4e9be53cb2121c2459501095642e4f44849f08ca7944c10803441a580a905d22d7c1a7812e42c3995d41aa67042f2a0d9053e65a4e7e802f013a033c1a48aff00322a6d04a80b5071e02dc01680231552005c22c980d3c8a037c006dd3ed0dc2a2c003853b0127f94e833122f27cfb94271de3302e1254f23815fc0429e452a93b90271ddf0ece0f04914812b42bd80910526008c0619cf1001a2a3d04480a9070602ac0108017411a6544cda8a9d00161134c009e39fed85906584912a6e17dd063800f16f2009ea1c4e316229ecbd880953cb2795460493c52407f0e6413007b3eb77390e751dd524b6077c094615c4e73f6d7bb5db74c7194341760a1594c8200262f461c6842e002e792cf239e4314da5e8c037f6d7f45c4ed48f995313e9a77240e990ed02b2993b4166667c2e1a0b7328e001c21b8bcb632a10b8006d4b1b4055f2fc210cc9ae843d3cfa52243a88f6500da0c1ff2a042602ad9931261e76c4ed09e3500f2026c050801bc0508ab93fe67fbcf699e5b14fa009cfa79e573bae1164b15801f
            (cond (Nat.blt j 51)
              0x100019f4100039d9f0002a1750001a17702f185150256022c00a8ae9303bfdb74f3142f000a2c0c287a0fbb95da4b80a1e177402a8051024a003f69d0241425644a3e80f941222b6fb6bf9eefe7478ec8ed3721dddb5f8f77e3a3c765c03c980b24ba7edca0f80e7416619fca17a0af09d25d9c0eb94d9082a603c378999f047a035c0a02173c023811709ce0e441ca801b283a496c1b79fb50016000c27e976529ae0014cce9c3901aa7ac4acc9e31082608ec0b9a13fc11884fd3d5e6a3c09fa172c0039f4d3762044c271a0b5ba6458a43802b01be0fec92385a907dfdbf50d51ea12bb26a24ec68321243204f70b8a00449289fab021a0e2c1c3941306ca009c01e800b09ba7a8cd3d800909e65d6ca66800333267d1c926924705361394f138379027a85c30216136c1c48385001e50441b1800709e25d64a659ea1006e7d44012c36d21d42ce4e0f800324921554d2d8577007e104c99a8459239213540b7e7a74e0e9241052a788426984993d0a615409de16f401aff6d2c7a64d388007248e7e841be8b2740b2524c08184d3003a45c4f66800529863f7400199893832705425b9e890f9d921f2482273c09d216dcfd6858b09ce000c9219f9d280a0de4591a055291e03fc267801922da7b2400ea0cd2e9a78e492392cd155615ac01a8c133afa1ce4f428ed31d0a3b3cfa084ff292a05b509ce0ddc590a053291a03f4266801722d67b1c00d805d01962cb4a05898507b67a3c00984d524fe166c0078c6727ab72caf00052a5248d4f3084b3232e39dc3b484e30b2a3a347568ba909f7f94e633148f0ab204e10b5e002463080f7018a015ca0283d53d120044263897f003a0054d3884df095e5a0400194d906ae57048f69d7501e99e87382e792c25ecbed21d43a149ade54398cc1d9cf999487026c85a706d22c7c0778005098e49c400f82d90af6300c20d80bd009e4ff41e69e81001212fc4bb801b3e6a1a2c1b68fc900060b9cd349d6d09ae56e420e84a729a2427c40e935d090a11042a36489c252922d
              0x804d00962d84d049f8137527be400188c73e226cc4f84a0ad21524ce4dd09dc904d6518cf5c9e9508ce152c494855507826fd44c99b4906360af427d99090024804b118a7c3c5afa10f003281dcbeb98630576001cf4795f7000a681c4c89f7f374e429cdcf9ef704d3db9091e913dd21544b6e9b45062e13dcc82800fc023801500067a2caf9a0f740e6617c4609f0b16b6720cf3d9c7f3de609942749e8f3966153ca9c84ed2a6a13d4ed18010c313803f008a8424009a0712fa20ad4c2e8b2d08d60014f7695ed0c460a5414b94d52f2263572a04e25ea4bcccad994b25f654c414e95350020803f0c46155401da105001e81b4be682b130b22ca445d9efd41e274d41d7800731e204a4f3a855f000a54bcece86470517db4c7114cf2db60551006e00f4a979cb1392a0a1cfb894cd19166554f2c800ec30e80350a9e83ac61899f333ee4bccfb79b870507db4c5100032daa5b34a6495d1030c80370a962efc21683a50aaa42ccc818281a6dc53a8a5c800b4018802f0c2a00cc5d788ad3dde7bdc59b945b425e5f1cfc19e9f0022863ccf599e733de678c73099c3539741a89ffd3a1247d8cfcb9f5f3fce7f8cfeb93f31b178c8492111000a00842119ed536f209d41f99529a9dc53a82a498f70014860b3d12091cbb89b7d03be7b349e399c91af3b90a7163735e61024f63c396a0dc00230042181400e944b2f6e7a3c593a11f3d0e2e7c5f19f6316162274f6f9ee7002a7a0c120dd76e3d40014fa89979284200446049e35344b96ca43303c91c6a0f9471b9ce7000b801d0bfe71550a894452f627d04590a11917a22bfc002997132da000ca879e453c9a068cf5e83e3035e001c002a17f400493e11a5e3644bb19d5b03527aec0d68004c2fd801928825eb4f9e8b1d422a79f45e68b95180278b41e187f707bf52bb0976d4aa0cc069ca839eb5a732088e819d5318ca36249ec80044cb494113c4a73c4d0a97691812372c000a7adc001800342f7817d04be7cf45f89965000585ed39fe62ec079940b0a520f44f9d9507))
          (cond (Nat.blt j 54)
            (cond (Nat.blt j 53)
              0x42d78f2f32ba7f14d248c8718521c1c18884873eaa6dd4fa69bdd26fa256416c9e0d00066ee45ef9a193ff2019c22b896d0faa813402d87d700b2008d011e19c4009800f349600342d689093ea66dccfe1937b2aa6634d01d897532b60114613a0ef096a4cec382830f090a7d2cded82d70bef4fb8a750955090a69145e980132682233ca889ba119420167f698a2851c40b8d06b15428d47fbd021805d96a872a82258020c2cb86653f6e23f5071800709524cbc01c9f3f07ee4cdcb8797c70bd619841659f2b379e066300f6020447da0e1000a129c99680373e8a86c4e4c884dca74109800282d12ae2543cf939cd732d67eccf478ccd0d7e00770cbe01f401988f73e727d0506e9edd001e86c4e4a9c89ba764824a98032a160a64e59a0cb0a520024003944100060674212906532ce55b400e601e4f6c800b11e67cf50d69c85300283640179c9109260a5ce58a0c90a4e001c002943f3d7a5894a50980516fa85d42f0843f3abbb4e82131c972ad251dc0319fa7003780750cae23bcf9c800743527204f5ca0d5005672342478293395a5884a4e98013f327cc4ce48c5d083e177421d9d59392a331c00da01cce558d871bd2612ca2b9cd32f77b8e82131e0503fe558c6de80051b7e006900de7accf6788e93e666d4d067808518ca689cd158023417e7c5cb0d851d0afe525ca038021003e0014ab094351b0637949c697b72e8e794c0018dbd30fe620cd079c7b03279a053b5a07fcf86801a4035864d3f76689cfcf9a1b34467b2cf979b4f17627c9c009cc29947e640069e750b9e12142179d0d08966e94c4ad4aea0dc804c004a01f1b8f8eba83743aea0dc246c9c09f0328526cbc490d4ec29d47f24284636ec01b8016c02e9a193f226834d0a8bd52fca377c0019d2d04266294a12a009402a50846dc8035002c9a0b3d3e7aecbd18e431b6e50a50098015c31d805300b26854fc69a093baa7744cfcec3aac718c106c2082c7bd4bee979dfed840986ea8f3719a2244ca1080144d9a892d2fba67c4e2e87aec2348f4136ee0561
              0x2713cf3785e500627e5c637980b09ca7adc29b964700265784f919aa7001682ac8aa802f005bb94e7105313e1a68942fe9a2d40b2006c809edd2ad74bb8976dc28c1814dd999b33f0e00ac01ca00cc36380373a820024aeb9c450bb67e34c00852d26c6000c33e9c010c1e4e44d08800d401886c501c6710c2ec9f8b3a7e001caea9f173536814cbff852b268e38b4f31802518c61364fc197770c0266bc301c36e29d42d07b618a200158029005e1afc06a9c3d0ba67e14bfc85252c6a4d0400495cbdb96388f1d9a933c5e143c09dd3a620dc19c42fbf6c31c45dec0046009c2f486b701aa70d42e59f7d2fe21474b169e9d1c3e795400b8c5509965f4400a9381358a004c28c85e596b853a80049c2bedb84bb6e0e23ede5d8c2f6e5a09c6664cd4986d1cae00190d5a0044340a1233ef67ddc842974bb8dca5a8dd09e110bce2114246db99044661edfb28ea000886a5384641b4c1b85d33ee61684001e175400986a3018270842db9f692fba1424b0c8e0b3c83b90a710c3f096a4cf4df39bdb0ba2195c2e79f5f15ca5d4cefb85dd4056662e1f714ea00038c5300039db10002a1730001a17500029f7300018bc9034880af0b8624a50878065188e00cc26a935b0e4a0cbc252801b00327d5c0019bd70846731c2e69a6b32f67f8c0038977001267dc0d1e02b42e080a7002e7d5400c803100c63114493a10d09a64d64391832d09467dc4dc880332a7a002cff0802b26c24e642e584a5a75c41b8cbb9a53badc53a8acbdd190444d8c02b99eb1f76007cdf3cba884400a30d0a02740069f4b429e003c0138059123a840c264934f0e0e1044ec59f673c6e697cf15a1d703174db8eb51cad0c12018e9d3706e0bea001cfe1958d1f26c75085509c7842c10b86968026433d8093003a12fc4899f5d18ce4d54024a1951f5a022ce5e819e404b891141ee006c25e9343009a19d417497cb2fb6218c9a59a53004a8677121e83d400c84bb2682012c00a9a5100067cf433997c92fb24d24012219d404980170092243507984b9267e1bdc2008013349fb8ea71000f)
            (cond (Nat.blt j 55)
              0x816900aa01bc00d8033004600fc03380b7009a008400396b10a9e19bc23d82e735524694757cb6d29d52fb4a7515290dd6847475b8d7522da35dd0688d790019800d001e01940368043003a006401e803b02c601a403180a9006bd72a71090f00ae4f4c9b784bfeb63288331fed22c2dbc7569a9d3dfa6a54e168ea341928007f7295260b26198c000601843348001402c9cf30002a2510002814d281e00031a3e00090052014401d804f000a46d4a73a10b2df65654c359a7b0ca6000301367e140006052c019963d0001800b001080490126050400e80270e527a9cd7f958d249e55bc0028043eb96388c08968d0c960045005200bc046801735f689dceab8ea11b8a7a4c2a4d4211c56acef88002c021808f0272024400b8041008a00fc390801f009200440158ec93caf7506d00973c92540cb158e51b6ca83a8745dcb651dc6164d36863b0c7218fcb4088e7268e1904e049c8d3fba000d3f6e000d006730a69000340989ea500069fdb00068c4f0006870d2c6e000d02527aa40022009ce258003c6378003c0139c7f0006806f3912000b00da71fc001201ac7338001c08c80691ce6000500ce75d4000601949ca8000d02480184009805f0032005400d810d0dea044cf519acf18da068cfa59d533ab6105cb0f940b1d6a55642fa80071c4e54ec004965b0016003400781ebed6538800185c532fa65c4b019a6529ae0057002a016c007801102121bc402c805d021e6b2cea7961b3d3e31a420995552a6e067ceab8eb1eb6538bae5922ca7fdb4e334b6d3ad5db2c710f1b1b2e386511c9d193e7a35346ca8d511b0e532c000a6fcc001a014c1f88002cfa180024faa8001cfad800150688000d0698010c02080ed0dae011c07a800740aa80a5d4c863d066abcf3d9f2b3a66742c2f484733f367d9d0d1996b0d6e11842d7c36e3ad44dfc9aa96493c520544eb086010d12578c58b801b2bbe7914007a010430180350da203bcea58e39
              0x20003000a84f4000e003401b955100048007b65268001a01fc0058e09000580813136000b000a304c0016013437e8002c02d8fd9000480611dea000900e219cc000e006c00b81730002801b30720003006a60ac009202bc3a58069))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem caseCertificate : empty (outer [] caseBlock 56 400 57 0 start).last = true := by
  decide

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3]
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
  refine CC8.refute (g := h) (extra := []) ?_ CC8.caseBlock 56 400 57 CC8.caseCertificate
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
