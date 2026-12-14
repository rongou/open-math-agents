import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @dzako
-- New frontier H1 certificate generated independently on 2026-12-06.
-- Target reduction by @paulogeyer; generic verifier source credits follow.
-- The generic soundness lemmas retain their original source credit below.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bbb6516520f25cab040f7d79443838f3ec29202c/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.lean (via LTS Wiki)

/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise pins`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def packedTriples : Nat := 0xdefcefbefaef9ef8ef7ef6ef5ef4ef3ef2ef1ef0efcdfbdfadf9df8df7df6df5df4df3df2df1df0dfbcfacf9cf8cf7cf6cf5cf4cf3cf2cf1cf0cfabf9bf8bf7bf6bf5bf4bf3bf2bf1bf0bf9af8af7af6af5af4af3af2af1af0af89f79f69f59f49f39f29f19f09f78f68f58f48f38f28f18f08f67f57f47f37f27f17f07f56f46f36f26f16f06f45f35f25f15f05f34f24f14f04f23f13f03f12f02f01fcdebdeade9de8de7de6de5de4de3de2de1de0debceace9ce8ce7ce6ce5ce4ce3ce2ce1ce0ceabe9be8be7be6be5be4be3be2be1be0be9ae8ae7ae6ae5ae4ae3ae2ae1ae0ae89e79e69e59e49e39e29e19e09e78e68e58e48e38e28e18e08e67e57e47e37e27e17e07e56e46e36e26e16e06e45e35e25e15e05e34e24e14e04e23e13e03e12e02e01ebcdacd9cd8cd7cd6cd5cd4cd3cd2cd1cd0cdabd9bd8bd7bd6bd5bd4bd3bd2bd1bd0bd9ad8ad7ad6ad5ad4ad3ad2ad1ad0ad89d79d69d59d49d39d29d19d09d78d68d58d48d38d28d18d08d67d57d47d37d27d17d07d56d46d36d26d16d06d45d35d25d15d05d34d24d14d04d23d13d03d12d02d01dabc9bc8bc7bc6bc5bc4bc3bc2bc1bc0bc9ac8ac7ac6ac5ac4ac3ac2ac1ac0ac89c79c69c59c49c39c29c19c09c78c68c58c48c38c28c18c08c67c57c47c37c27c17c07c56c46c36c26c16c06c45c35c25c15c05c34c24c14c04c23c13c03c12c02c01c9ab8ab7ab6ab5ab4ab3ab2ab1ab0ab89b79b69b59b49b39b29b19b09b78b68b58b48b38b28b18b08b67b57b47b37b27b17b07b56b46b36b26b16b06b45b35b25b15b05b34b24b14b04b23b13b03b12b02b01b89a79a69a59a49a39a29a19a09a78a68a58a48a38a28a18a08a67a57a47a37a27a17a07a56a46a36a26a16a06a45a35a25a15a05a34a24a14a04a23a13a03a12a02a01a789689589489389289189089679579479379279179079569469369269169069459359259159059349249149049239139039129029019678578478378278178078568468368268168068458358258158058348248148048238138038128028018567467367267167067457357257157057347247147047237137037127027017456356256156056346246146046236136036126026016345245145045235135035125025015234134034124024014123023013012

def denseTurn (a b c : P) : Nat :=
  c.val * (c.val - 1) * (c.val - 2) / 6 + b.val * (b.val - 1) / 2 + a.val

set_option maxHeartbeats 0 in
theorem dense_facts : ∀ a b c : P, a < b → b < c →
    denseTurn a b c < 560 ∧
    digit ((packedTriples >>> (12 * denseTurn a b c)) / 256) = a ∧
    digit ((packedTriples >>> (12 * denseTurn a b c)) / 16) = b ∧
    digit (packedTriples >>> (12 * denseTurn a b c)) = c := by
  intro a b c
  revert a b
  fin_cases c <;> decide +kernel

def turn (a b c : P) : Nat :=
  if a < b ∧ b < c then denseTurn a b c else 560 + 256 * a.val + 16 * b.val + c.val

def value (g : Table) (n : Nat) : Bool :=
  if n < 560 then
    let code := packedTriples >>> (12 * n)
    g (digit (code / 256)) (digit (code / 16)) (digit code)
  else
    g (digit ((n - 560) / 256)) (digit ((n - 560) / 16)) (digit (n - 560))

set_option maxRecDepth 100000 in
theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  by_cases h : a < b ∧ b < c
  · have hf := dense_facts a b c h.1 h.2
    unfold turn
    rw [if_pos h]
    simp only [value, if_pos hf.1]
    rw [hf.2.1, hf.2.2.1, hf.2.2.2]
  · have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    unfold turn
    rw [if_neg h]
    unfold value
    rw [if_neg (by omega)]
    congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def premise (pins : List Clause) (code : Nat) : Clause :=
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

theorem premise_sat (pins : List Clause) {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise pins code) := by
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

A block is a number whose top set bit marks its end. Two-bit tags encode
end-of-clause and new-premise tokens. References use twelve or fourteen payload bits.
The original soundness proof is independent of the token decoder. -/

def rdv (_ s _ _ : Nat) : Nat × Nat :=
  let tag := Nat.land s 3
  cond (Nat.beq tag 0) (0, Nat.shiftRight s 2)
    (cond (Nat.beq tag 1) (1, Nat.shiftRight s 2)
      (cond (Nat.beq tag 2)
        (Nat.add (Nat.land (Nat.shiftRight s 2) 4095) 2, Nat.shiftRight s 14)
        (Nat.add (Nat.land (Nat.shiftRight s 2) 16383) 4098, Nat.shiftRight s 16)))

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
def inner (pins : List Clause) : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner pins f t s'
            | some c => inner pins f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise pins (Nat.land s' 268435455))
              inner pins f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner pins f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (pins : List Clause) (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner pins F t (blk j)
       cond (Nat.beq t'.n 0) (outer pins blk NB F f (j + 1) t') (outer pins blk NB F f (j + 1) t'))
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

theorem inner_ok (pins : List Clause) {g : Table} (hprem : ∀ code, Sat (value g) (premise pins code)) :
    ∀ f t s, St.ok g t → St.ok g (inner pins f t s) := by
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

theorem outer_ok (pins : List Clause) {g : Table} (hprem : ∀ code, Sat (value g) (premise pins code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer pins blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok pins hprem F t (blk j) ht
      cases Nat.beq (inner pins F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute (pins : List Clause) {g : Table} (hprem : ∀ code, Sat (value g) (premise pins code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer pins blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok pins hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer pins blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8


namespace CC8

def Witness (h : Table) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

theorem from_certificate (pins : List Clause) (blk : Nat → Nat) (NB F G : Nat)
    (hok : empty (outer pins blk NB F G 0 start).last = true)
    (h : Table) (hp : Packet h) (hs : ∀ r ∈ pins, Sat (value h) r) : Witness h := by
  refine Classical.byContradiction fun hc => ?_
  refine refute pins (g := h) ?_ blk NB F G hok
  apply premise_sat pins hp hs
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

theorem single_sat (h : Table) (a b c : P) (color : Bool) (hc : h a b c = color) :
    Sat (value h) [(turn a b c, color)] := by
  refine ⟨(turn a b c, color), by simp, ?_⟩
  exact (value_turn h a b c).trans hc

theorem false_of_not_true {b : Bool} (h : ¬ b = true) : b = false := by
  cases b <;> simp_all

end CC8

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bbb6516520f25cab040f7d79443838f3ec29202c/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H2.R2.H1.lean (via LTS Wiki)
-- Chain conversion lemmas adapted from the proof credited to @bajisci.
namespace CC8

private def NoMono5 (g : Table) : Prop := ∀ a b c d e : P,
  a < b → b < c → c < d → d < e → ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)

private def NoMono6 (g : Table) : Prop := ∀ a b c d e f : P,
  a < b → b < c → c < d → d < e → e < f →
  ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)

private def NoJoined44 (g : Table) : Prop := ∀ a b c d e f : P,
  a < c → c < d → d < b → a < e → e < f → f < b →
  ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)

private def NoJoined53 (g : Table) : Prop := ∀ a b x d e f : P,
  a < x → x < b → a < d → d < e → e < f → f < b →
  ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)

private theorem packet_middle {g : Table} (hp : Packet g) {a b c d : P} {t : Bool}
    (ab : a < b) (bc : b < c) (cd : c < d) (h1 : g a b c = t) (h2 : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with h | h | h <;> simp_all

private theorem chain_triple {g : Table} (hp : Packet g) {S : Finset P} {t : Bool}
    (hch : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t)
    (a b c : P) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a < b) (bc : b < c) : g a b c = t := by
  classical
  by_cases hcon : ∀ x ∈ S, a < x → x < c → x = b
  · exact hch a ha b hb c hc ab bc hcon
  · push Not at hcon
    obtain ⟨x, hx, ax, xc, ne⟩ := hcon
    rcases lt_or_gt_of_ne ne with xb | bx
    · exact (packet_middle hp ax xb bc (chain_triple hp hch a x b ha hx hb ax xb) (chain_triple hp hch x b c hx hb hc xb bc)).2
    · exact (packet_middle hp ab bx xc (chain_triple hp hch a b x ha hb hx ab bx) (chain_triple hp hch b x c hb hx hc bx xc)).1
termination_by c.val - a.val
decreasing_by
  all_goals
    first
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt ab) bc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ax
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt (ab.trans bx)) xc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ab

private theorem card_cons {a : P} {S : Finset P} (h : ∀ x ∈ S, a < x) :
    (insert a S).card = S.card + 1 :=
  Finset.card_insert_of_notMem fun ha => (lt_irrefl a) (h a ha)

private theorem chain3_of {g : Table} {t : Bool} {a b c : P} (ab : a < b) (bc : b < c) (h1 : g a b c = t) :
    ∀ u ∈ ({a, b, c} : Finset P), ∀ v ∈ ({a, b, c} : Finset P), ∀ w ∈ ({a, b, c} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw _
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    first | exact h1 | omega

private theorem chain4_of {g : Table} {t : Bool} {a b c d : P} (ab : a < b) (bc : b < c) (cd : c < d)
    (h1 : g a b c = t) (h2 : g b c d = t) :
    ∀ u ∈ ({a, b, c, d} : Finset P), ∀ v ∈ ({a, b, c, d} : Finset P), ∀ w ∈ ({a, b, c, d} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc; have hcd : c.val < d.val := cd
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl | rfl
  · have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; have := hcon c (by simp) (ab.trans bc) cd; exact bc.ne' this
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact h2 | omega
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;> omega
  · rcases hv with rfl | rfl | rfl | rfl <;> omega

private theorem chain5_of {g : Table} {t : Bool} {a b c d e : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) :
    ∀ u ∈ ({a, b, c, d, e} : Finset P), ∀ v ∈ ({a, b, c, d, e} : Finset P), ∀ w ∈ ({a, b, c, d, e} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
  · have hv' : v ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain4_of bc cd de h2 h3 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))

private theorem chain6_of {g : Table} {t : Bool} {a b c d e f : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) (h4 : g d e f = t) :
    ∀ u ∈ ({a, b, c, d, e, f} : Finset P), ∀ v ∈ ({a, b, c, d, e, f} : Finset P), ∀ w ∈ ({a, b, c, d, e, f} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e, f} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de; have hef : e.val < f.val := ef
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · exact (hcon b (by simp) ab (((bc.trans cd).trans de).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) ((cd.trans de).trans ef))
  · have hv' : v ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain5_of bc cd de ef h2 h3 h4 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))


end CC8

namespace JP
def pins : List CC8.Clause := [[ (CC8.turn 6 7 8, true) ], [ (CC8.turn 6 7 9, true) ], [ (CC8.turn 6 8 9, false) ], [ (CC8.turn 7 8 9, false) ], [ (CC8.turn 4 5 6, false) ], [ (CC8.turn 9 10 11, true) ], [ (CC8.turn 5 6 8, false) ]]
def block0 : Nat := 0x1133b2a59525059e164bb2195250596162b7219525058e160bae19525058615eb6e19525057e15cb2e19525057615abaa19525056e158b6a195250566156b2a19525055e1548526f9865494155854a147ba619525054e1508516d9865494151853a143b2619525001e0878006822200160898004822a000e0a8800282d600060dc80008376051e14484e6a98654941458446ea765494143843eda7654941418436ca765494090bea5d0e5023aea97439408cb6a5d0e5022aca97439413784d2129a61950e5021afa974294084baa5d0a5020ada974294080b2a5d0a504b612a847e9865429407cbea5cca501eaea973294078b6a5cca501daca973294074aa5d4ca5047a113a6194ca501c2a974329406ebea5d06501b2ea97419406ab6a5d06501a2ca974194115844a107a61950650192fa973194062baa5cc650182da97319405eb2a5cc650172a97431940a5a61d0c650162ea972194056aa5d486504020f5a6194865014aa974219409ba61d0865013aa97321940eda618c865030698532194048bea5d025011aea974094044b6a5d025010aca9740940ef83b20e1a619502500fada9730940e883769865309403aaa5d0c25020e98743094036bea5c82500d2da972094032b2a5c82500c2a9742094079a61d082500b2fa97109402ab2a5c42500a2a9751094026aa5d042501be98741094022aa5cc425025e9853109401eaa5c842502f698621094091a6148425025a0fba988409483aea621024a0dba9884090832ea621030a0fd976840c083b65da102fa0fc976840bc83b25da102ea0dc976840b883ae5da102da0db976840b4832e5da1000204a807d82c60ba976840b283b61da102c20ec876840ae83721da102b20db876840aa832e1da101c60ba9838406f82ea58e102860d97638409f8325d8e102760b97638409e82e1d8e101960ba9538406382ea60a101860ba962840938365d8a102460c97628408f82e5d8a102420b87628405782ea54a101560ba9328408a821d8ca101460ba961840838365d86102060c97618407f82e5d86102020b87618404782ea546101160ba9318407a821d8c6101060ba9218403f8036ea4100f600cba90403b802ea61100e600ba9824037802ea5d9000a00b98714000003f402a61c500c200ba966405180326185013e00b9861405e80365d81017200c9760405a802e5d81016e00c87604059802e1d91015e00b87624055802e1d81007200ba9544013802a61450046009875140118032594d003e00c96514040803a194500fa00c8655403c8032194d00ea00c86514038802e194d00da00b8651403480a600986554032809e0098653403980c200876524000005f402ea5190002009800a807e009864340028029d905000200a802e80160087642402680319505009200965414022807e0086545402080760086543401e801d9505003a0098633401d8025d8c9007a0087636401c8021d8c900460086537400f802194d5003600865334000002f4026188d003a0097622400f8021d8990036008762240028021949d000001bd00865254000004f4019509d0000007d00976124000000f4021d849
def block1 : Nat := 0x1066edbaec3b419ab2eb90ed08daa97e43b4234aa5f70ed0652cbad43b4230aa5f50ed08baa97ca3b418eae9f10ed08aaa97c43b42a6a1aea4e90a9265ba93a4224a5d2a4ed088a975a43b42cca19690ed0b2a2bfa1965ced0b222bda19650ed0aee869753a42c49961d0e9085aa97e32b4214aa5f50ad084aa97d32b4210aa5f10ad083aa97c32b416eaeb290a90ada865b42b4286996ea4a90a1263ba92a4204a5d6a4ad080a974a92b4200a5d690ad0aaa865a42b41fca5ce90ad07e6873a42b41f8a5d68cad07da974a32b41f4a5e90ca90a7a293a1965cad0a46863972b4265a14e5cad0a6228da19650ad08d6873942b4289a18e50ad0976853942b42908a16865932b422da1d24cad0a4a143a0e5d8a90a42639762a427da1a5d4a904f6839752a4279a1a5cca90936859732a4275a1a54ca909ce869432a4247a1650ca909ea658742a42789961cca90916657432a41c8a5d6906d08fe965a41b4270a196906d070a973a41b41bfa1ce906d06fa972a41b41bca5d68c6d06ea974a31b41b8a5ca8c6d06da975a21b41b4a5ce886d094e862971b4113a0ca5c6d096a24fa196506d0936863941b4221a14e506d07ce872941b4247a18a506d086e852941b4105a0ca506d0932241a1964c6d08fe862931b4213a14a4c6d091a23ba196486d08e6863921b420da14e486d08d6869751a40f6a0a5d46908c6869731a40f2a0a5cc6908b6869531a40eea0a54c6908a6869431a40eaa0a50c690896869721a40e5a0e5c8690886869521a40e1a0e548690876869421a40dda0e508690866869321a42229961d0690882658731a421e9961c8690872658421a41e9995d0c69079e657421a40eb8c95086905a2974a50b4166a5d6902d0592974a30b4162a5d2882d0582973a20b415ea5d6842d0572974a10b415aa5ce842d07e6863940b40b9a0ca502d07d6861940b40b5a0c6502d02d2821940b40b1a0c6482d02be832910b41eba1a54c2907a6869430a41e7a1a548290796869420a41e3a1a504290786869210a41b9995d082903ee321540b40b188550c2902e6315420a40cf8c9504290336215410a4094bfb72ea50246fedba494090bfb2e925023afdcba49408cbb72e9250226edba7494088b72e9d250492fea97494122bf6a5d250482eda9749411ebf2a5d250472eca9749411ab72a5d2501e6edba5494078b72e95250652fed95494192bb7255250642edb9549418ebb2e55250632dcb95494198bfb61525065aedc85494194bb6e1525064adcb85494187bf71d5250616edb75494183b72dd5250606eda7549417f8172cba7549417dbfa5d52505eeed975494179bb25d52505dedc975494175bae5d52505cedb975494171b2e5d52505be0eabea5d52505b60e8baa5d52505ae0e6b6a5d52505a60e4b2a5d525059eed875494165b721d525058eeb875494161b6e1d525057ecb875494187bfb595250616fec65494183bf7195250606edc6549417fbb6d952505f6ecb6549417bb72d952505e6143bb65952505de141bb25952505d613fb725952505ce13dbae5952505c613bb6e5952505be139b2e5952505b6137baa5952505ae135b6a5952505a6
def block2 : Nat := 0x1fe42109427ab6da75a7a9d4ca5a75e43b40aa007b90c84250049d690ca9053e17f996e90e9ea943197693f8ed00432107f8c84250e5a14d8bee0fcb86843f2e5a128f81aadcb9749403b6a4500da9734aaa2708d323268c3a30482b60b9752842e5d4e10feda884b860ba861842ea18a10ba8638400219e80360c2e30184f6026809ea94d32b41508421537421a4016ed97329451e00753217b4c84250543218403ada94329459602e5cc611618c5d0829065310842e284c2200865200b819484210b852187b508425a85d42b45920ba853842e5c861188885d0c29da9430945621a28194c861d4321094c85d02d141866e0b5a1248066527431a418c8421da9431954c9d06d150866a0b853284194c821ed432196a1750ed13882ea14a10b97328470a327410a4026000217880320058117b6a50825da94219545d08291f482d94421044a0b652084012527410a4016da9410940161b58628741a462e0b65218402d9491521740b42d884210adedcbfeab42b5bb2ff6ad0acaedbfcab42b0b6ffb6a90abecbfedaa42acb6ffb2a90aa6ebfdcaa42a9b72fb6ad0a72edcf98b429abb6fe62d0a6adcfe98a429cbb7f26290a92edfa98a42a2bb3ea6290a82dcfa98a429eb2fea6290a3adcbe98b428eb2fb66290a3adbec98a4296b73aa6290a52dbea98a4292b2faa6290a42cbda98a4327aa7729e90f5eb9e976a43d5b2f65da90f3686db95a43cba1b6a5690f2686dc75a43c7a1b69d690f1686cb95a43c3a1b2a5690e3a96ca75a43bfa1b29d6909cebac975a43bba1b25d690e2e3b9a1aea5690ede86ba75a43b5a1ae5d6909a2dbafe4b4267b2ebf92d02e2da7fe4b40b8b65ff92d02dac97fe4b40b48bf6a97fe4b425db2ebf52d02baea7fd4b40ae8bdea97fd4b4256b6ebf12d02aa2f3aa5ff12d02a22f1aa5fe92d093abafed4a439c997fb5290936cbaed4b409eb29fb52d027ac97ed4b409cae5fb52d026a2e3aa5fb52d0dbec85ed4b436dae17b52d0e32c65ed4b438aad97b52d0e22385a197b52d08e2dbaec4b408cb65fb12d022ac97ec4b435fb617b12d021ad97ea4b4084b25fa92d020ab97ea4b40808b26a97ea4b4355b617a92d0d4eb85ea4b4348b5d7a92d01e22c1aa5fa52d01d2220ae9f712d01d2b97dc4b40728aeea97dc4b4347ae17712d0d9ab65dc4b43648d86865dc4b406ab25f692d01a2b97da4b40668abea97da4b405e883aba5da4b432bb257692d0ca6b95da4b4335b217692d0cceb85da4b4328b1d7692d0c9ab75da4b4324a5d7692d0c8a875da4b434ab197692d0d22b65da4b43468c42965da4b43448d06865da4b43428c3a765da4b4048ae5f652d011a28faa5f652d0cf2c65d94b433aad97652d010297dc94a43369976e5290cd265db84a403aae5f292d00e2281aa5f292d0c36b85ca4b4302add7292d0c02975ca4b42fea1d7292d0c9ab65ca4b43248bba965ca4b43228c7e865ca4b43208bb2765ca4b402689bea97c94b42fbae17252d0bc2875c94b4318ad97252d0c5a313a197252d0072265aa5f1d2d0c4a65cb84a431099721d290b92975ba4b42e2a1d6e92d0c2a307a196e92d0c222d49d96e92d0b72875b94b43048c06865b94b43028bfe865b74b4300996e1d2900122d280038b4e00a75414003893200a97454001892a00a974342f78bd22e9a1965d2d06a2cbafd3b4244aa5fe4ed090aa97f43b41a2b2ebb4ed08faa97ed3b419cae93b4ed
def block3 : Nat := 0x112580420cf81a20e883420d8833612984aa02b83460d38baac6d952a40ca0fda246890ac6d975a72365d690028326420baa5086529f800a00384ba02ebaa504252e4823d8fb223f900601b822229d84360c6520840319491007521340a6eb872194b9e2df808a00a941540be01f802a4c45126bfa9d065b8ea75a5d4e90ad0c6532843214ca10e3ae17a8ed004801e0b0847d8f923df8fd243c802a5d553938e160b88026259833a220887a00b81721b6803a90d5fea43097fa90c65fea432942aa05432087fa8c425fea32094ae227c821d442109f828200541004ce200d803e0fce016836e18e10feb868414239186aa0948216095801626f89ae00ea4257fa908650078396335bfa88425083802a484d2b78b4e00c8318c42110a6638752a4252087520840150801fea42094012329800afea41094cba0c63208422e0049056085a00a9413400e2bb80c632184222c6d973a498a02460c621084a7ac6d972a43bd884a3a688161ff83fae0e1dcb9439772e5025db9fe4b772e9025dcba41941360097403494e00d88ae86b953a4272953a40b654e906d0753208585d4c29627530a41d4c421932a40b432184210c862084b0686b932a7f90c425db9e43b40c86308404200c863458dd4829632740b4320c821952a40b60ee54a90e7e1f58e820fdb76843f6e5a1014803b6e9533abb6e5d253198442444801a0fdb85843f6e1a14ad877212e8d9e08a80c223783f6d8e121498edd4a986b753a43218ca107aa1e68e5a105bb6e1d2532b8fae3c58eb63a3821d0821262821d0ca12178ae603e832e14a10cb85387aa50825518740a54a1d0690098531490e0c6510842b20b4b1b6a56908981fe0e3a1de83fb6da10fedb884dca08e835e00fecb24c0e0fda98843e600cb864432e18210cb8618432e18a10cb863850a2341806adb9740976e5d0a5db974397b2e5d25329bae5d06514d84ce187859e23c87fa00fda45400a0cb650840da2d888aaed94209439680da003823203088b22288296098829e0a4890206187e224282a60aaae5750edb97d43b432e54a123981520ab814e0de20b982e9486128f802a549d006802a50852918896221bf50842502bae5750adb97d42b40ae0cb95384162285814e046824e047815606787b6237813e095ae5f90ed09688c20daa37fb72e90a502abb69086500881fa00e820a015bb690ca51e8a5ee90e908589ce08481b68e7238486ea37a90022f680820097427402a508ddcb9429406a005421041da02b8f82016832d946116485ca021b6938cad00da42540365095eda2109404a261832d8c6100481a6031bb65d0a507081da07180020748082007802a0010c84d05e80290c9105b836b8bf61fb88f600a32134021d44906e832e1461ed943294010c80d85b943a61ee50e908532084002008e0118dda236821d4c6108731084ac20936275bb648425b87d92b419c8e4aed942194562b87d94b400a214829d89961f987d60cb6328432d94a1b6da93a4516153adb6a56900eda437b6908250058021d4d1087532846fe2e38766b6d973a40121dc821cc82108732184a8229a805e018802a230886208080360d3600dbb65d4e51d486ca3c48021d4910875218403690cd00da4357b690c25eda43194a5200d94374150c42108721087f64c425eda3109484622badb65ca9072817f8cbe037adb65d69ed974097b65d0e5ed97419404a0fea988403fa91500c86961ef801a045814a054bf90c8651ec8156d95e43b401e0588166ed941097b690425217a54a906d066adb654a9018e018805600e4325765790add97e43b6db654e904fa54e90ad04381060016ed943097b650c65019806a04280da03c806e03bb65f8cad0ec61648c4e00ea9754016193802a50c5ea94309404edcba439549d0c2903b82e5482102e801e00e815d800e02d80eaea7521940e203b801e00e875203d82961d6aa5790edfe43209404e82e54861a95e42b6a578cad
def block4 : Nat := 0x1240ae3aa5695ac8ca2570850a00b800e00865214c7e317997aa4a9338816e05c840608a83ee094827287ba43a45e6335817226689d2073842617b85ea0f986020ae22b4801a06f84ea10884f20058996002817e380800238483fe0f893f2062808a0ade15d81a2b95e42b400a021847f8ad617586061198636315852a18e8cae19084f2329ae5790ed01f807afdb974941a6014a07181ca059867609d84ee354849381ae05183ea05881aa0ac2eb9743944ca4f593ce00b9754539a04b8517430a46120cb85e206685fa15d8dc214284f48aae45691ae2a7850e435902e3cf921e46f919645d944250295660ba761842e9d8a10ba763840662558322062800e00965314b4e2c9851e14080a2155850614285b2325848a627431a585d0c29292801e0a2802a311803a17d83b2061803617183da114a44f8a82008807e07c8082291878613f83961e5802a50cd2ed800e14b8b4601a82de637421a58e5d4a9140a9d790ad16c851a0436173ba9d4c6514784961688c5209e83218861629431a4297919642f836e182103981c60c38b223068022398805eea9531944e6006532445b216280060df8152a94e32b455e0e8839a8d8a102800e1dd876e1d9803f6e55005b1b6e569133a56e90a935b809285aa35a857a13684e20a36ea9530940120068d3230482aec6da75a454216a8bbe1d485a203684d635784ce0a2a5488022575815e0c85308403194d100190820638aea16794dd0829073829a2eb843890d6005818a00689de1c781f6ea753094c362b782a20c863187a9d4425639751a443190ce430828e003803aea0105c83faa1a127086fa11ebaa54ca52aa812a09f6415bae14c250a983194c212eb8aaeea9432944b22fc855a01e844790b627d89e60d4825a097b1b6e1690feb858402e1d550d08021d48900a84e646f80020fe91560358b5614580e231d8592036848089e2274800609781360052102526631b825205d803205a82728c7a310817203980ea001bae1d06500a813e05882f21608b46034827490d22ee94e1d0a9008742240c603a836e10a12a191fe45d94a10c290ebae13a8ed041826a9066438907a26e927200e8b4a2ca82d600a942540820ae803e0c542187176e12900783c2006ae1fa92d0874218520600082223178d06045800a044847090a226880f6518420a5226b84ea2b54e1d069040802a0ba8a5612a90f6109203d80fe04082e63128c5a129802603484460ae8263897e42781fa33f852a082840d904a262897a52080b60b97518446611a86820db861840de03882261e3805a00a806a01b801e0c6521840322c38aee29fae17a8ad00a93214292010827a000838a42181e2339851207c841c896a03780fa03882c630a848607b80b21438426fea742943194c610209d4e886d09622569022a752109452201d9166fea7409436e095600c835e0a5836219c851a31d800e0fb801ab85e42b7236a5690c8521844118c76112820ed94e32b445e112b65ff8ed1128402114848e0a789ee092aea4210943cea942109436ed97e42b4aae11c84760df89de2c183660db84b2121847e0338376c6d953a441389263f9842600280365d150cb833218f82b22a48aa21148486120848e0dd8af22748afa
def block5 : Nat := 0x1184914e58980ea528410a6e13686d0d925248372e1a100dcb6440372e19332802a007800e55d80965578f6e10184860028e2e39195be54d946e51991be1dc89ea14c961e05689b2053902e065bb24c425b87c93b435e80460d1850a04e91c2580851d8d76527888a5358e3610283421458ed604e95d655391b621d84ea5879036638721a7b248425b87c92b435994660b8742842e1d0e154d94be01b88720d4ab87da4b416202b8082551807201980520078e0601f814a0008452115802614085488ee23d282d48421ea93219402a4c8d26abb68c865033b1d368edb5c742a40b6532842fe22784c2570917a0d1e34b942e0097437405254482e1cca100394de50394061c4898a03e895203b96523f3a1d368ed931a30b7fb68c250d0609e801a1f3bea50c6525d80e624f963e2ef801e1e0949cc429943a10b61cf686d01483408cf244c83ce0032103441e39b8dae0dfaa50c42544c95321d8bea50c25215895a0b8752840c62e7891e587851d941633786121fb86360ba4218436a18d8e7a00a94374006140a33494c239e87e218aaa4c84250094322402a50d513d23348cc24fe87e650c803a50a83660b4829eb6c653a446e393831600094ae00b87ce0cba1f3829a0e583bafa94219650a842d0b3210854dc8429247808e0edcb3848e2feda1096cf21ca9576a1cb686d0d5e0b8753852224868b4e24195ce01d88ce0c9e54193ae4e990de24082d8c42101b8f5a231803e571805600e832181221f9814c84210b532184d3e0a4aa50c825943a42b40250c95943a32b650ea4adfa9432948da0d0804a0edcb58489efeda3296d721ce9565a1d768ed0b87518400e874da2b401a921a20b650e882d3c381a213483f084ce1fb945cc82900a420361cf68adfeda209438998e1d0a90ce83da41a87a60f98cf21fc91ba46c83b618a12268862002813683b618e122a885a0fedcb844b28c164c982e94ca137c802a54dd0097537403632cbfae90e52f085e617a8321d4a100532124026a943219400e17b85eada4e93b7693a8ed17b903afe93109434617b8ea638f83aa0eb82fe92fa2b18aae00dc86642f6c87da4b445250a93a240a85de0e7948a3a698a1cc69178b21f64ed0c9636f830613c8a9a128616682dd4ca10c7532843ba2e78b86462919243c802eeb9fd4b7fae90250fdcb884da6fd4320943a20ee885e43cb2e750ed0ea83c200cb86043b2dda10ec81520edb8684037219100190160fed7684496bfae50e5011bfae50a5eb9fe4b72e7692dcb9ea4b4d723888fb23b28d1a12882da0c98cba30c802a18c85d22f6800e00e80061548d6a2d1913a0d8801a0dc885d4c2905da3f0a1ee54e90ca848d8025d48116c85c250b855ac87d95b4b2e0c87218434687ba32a4c86902d0753218431216e824601d484210c5b1b5d4a925e800afeb94194f7a0bb82f6163a1ee54a90b1e13185120b4848491fe2d592160feb9885162574837a00fdba5403fb6c91cb803f72d93f7803b72d91ef8032e1995228392051963602385520009086427951a53694a25079456513902e06c847c91e62ce803e00ba8624aea20a88320bf8302168843a20ebae5d0a501c83ea0188bd2316832e58a10cb963856da5a780160097522409e335836e54a10dc831a02a8bda0219d4e902d753a41b58a54c2918f80420c5816f9d4a902d752a41b4019480908086360bf80b200182222ef831203898e5482901d802616681938cce169802a0aea46992222be8176095825a0e796ee372967e2ec803ae14d
def block6 : Nat := 0x1cba74197b69d0653048ca2318837a0faa3e88325d4e103b800e0debfb69d25034bfb690650da7538401646a88160f8e590941e30482e9d4e120e803b2e113d0bb2e9025ecba4195d46902d46487fe0f7e56b95065bd98da2ba9af240d81021f3859e96a23da963a2a3802a002902a18385461c690fa22585c222a800229e8b1222080e20f6658d864200080de22b89261b993b648d86ea0f7253e968a40a8a760f5e58b84de2a1887a03585889616696802e10c8f1e00cb65141dacba43294032e9551c9872a3ffa1ae94e9863a41b45ea14894c6902d1b1858195fa3d19ae26b6875a14a8a421d783b218e11778a8a56e95b20c832184032a1454388032e94d0118032e1855648eee30981ae4ec93c21c0870620f8c2e01b914a41887b616e80319489951a40b4426257803214994399486626800601a806612da1ae94a915e256d8122637210a43208421451801600cb953432e5ca151f83b6e6214dc83fb66210469456c3d972a41caa0ae54690edb83870f6e0a94d6810615b256d8ef600b8632479a01c8016016b2fb6a2954794764e196fe59996060ecb638584642884ceecfda8a4032d94d0fecb384a6a1198072006821e0eda3b08ed24de8b5600a801e0abbfb69525feda4297fb690253fd854e01d820e00a74035486902d621740b4a86112907a86da52a54360a283ae8b1eedc974954365af95c600cb973499226589b61ee8fda14c805a29d81f20eae07d804e2c480464cf83a3955255a95625598e9a3aa8036991500da9454036e90d35c8d6a3588d5200dca6643b6a62139280371d990a68037218500dc9664037290d336982a5fc977e00d9a1a0b8630849761b4872a14594ea00cb9844afa364802a632741b58dd042900493ee59d957efa9410944ea254895625d90da00586ee3f8801d440d13b856e5b78a3218690c606bacf218a906c800a2b3b73faa294bd83988e522a7822e0fdcb384ac24f7966655b855224f8942258802508553f284dab3c652a4a1a065839495c256e8ab6087839380ba2b2979a1b986f237e807603d825a0a48321d46108d8321d4e100896360558002159808e26c96ce154238c94ee3bc8eea05a823658a85860c873284016001903612f853a26788ae050813204b803e873ba1b454d94e257ba1d2e8ed207b72e8c25043a4ca8c2d4348fba175852a0e1613c81263e5812a1298986497966615223888e125338936560801a594957a3b48eca063819e06581a613b8002011804246480061a781d20e0e07081c6435836a1a6838294c6462869626d8014c401942a20b56aa00d8321cc61873ba2b454b8e065318df652c849a10183d21698f863d987221138022241830c842105195da13c813a0f48816299813e162b72e8425872ba1b65cae86d5c1804e0fedc3843fb61a1c3d872a761fa92d0dd252384ae239964a874ba2b521edcba209454e05f909a14d63718dd653f800a23a95363a58321d0e1119839e15c8f523cc8196106963256a9212234854659e90920178542c87da2b4706147636e8dca56e80da56883fe0c874284fae0cb8428444212f84c21d88c7e0078602003856e25e964a3feb72e8c650018e6e3998e7e06ca5d2e8ed06f96ca0d88135838247f85460db247891ea13495ea39c836b9516974ba1b7b6fea6d5ad836885f630b862a18194a1d029
def block7 : Nat := 0x10298f56a95d42b4cde18ca4648ca23348d3a4c48649918e615919e2b08d6234d8d02359931e26a8c9200c8632424e0a98a42639210a431e60197fe00eca864de60aa96420a983fb18e1b6ca92a4f36a92d41b40ba11726a998420c180194c9903e809a171870627381fe4cb935648d934e33c844a0298010c8150188d2a003933a00f91da47c803a47a8cf202e8cce04d915600ed7454eba3298ef201094060118e6a0fa80323109686cb8ed7b4ce20568da602e808285ca43a46089162da732194cbe34b8c9600b632453f23388006089a1ae9ce90f495e6115a167804e01f800202e80526c5833380963a680123088daa00283cab6ca43a6db25d6902285fd914a60280a65ce96020418ec65968cba04ca1729ce935e80560d8639d8112269801634588660458ede1a625ff802a5ccd466996246c91aa32c807a32380f600ed9454eb239e8c66da7521948364f08e26b6ca75a53ae0e880062fe80fe2648e62340a16e90e903f884e3b180418d7a0b87308410a355806a0ec872861f290e90c9e004310152d230e98b2007531345e681fa33d84de2f48441802a00695beb6ca95a43760018c7220996120348cd60358e9ec8ed95a403200d8c85d43b6e1750ed31b83b214a1254820607f80d600372a11338803a2118c563a28016006801e10e2434979a5ca903637183fb7221fed97494042dc43219403a4a180218c914628c3e4a88c460e7802a01c9732003803244c9a8e36592925628c2a31680223338c0232088324d88c520098c4239dae3b6569fed4109654b506d10c242c977a30ebf50c8653048e422fb83fb25a1ecafd4b43b2a5a155a912a0edca884caa49b880e30d8e523178c1e4cfaa1710ed30a842790a65d480372e9554a969255684de3599056365aa5750ed21a85922fc8bce109200c801e5328bee5be8a5200284ca363952217be42380b649b8a4e0e86218402a0058e4e5bc84c25468d86a75d43b4b3afed4309425d486152f85eab690c86502792560d286060b8621840225b6801a10665dd85e600d943340720408bbe2f6aa5368eda94dc3b4b7e49888ca17480163ef800608621084b964858bc61722005949a2ea8c1e00283b72e215af82e184214da91324508b6a005802217022b096464028492171241085da21192024c88bb22f78b82da32109770c84252e4935a626912244c8b5afd3210943b2a62100ed435403b64d541ab293b4eda94fd3b4fe63dd82a6003997e2bf83b2e1a140d8c0212c83fb21a112ab21fb52d372e1d2531c82e1c8210fecb684c4aecafd3b43b21d6187ca32a44018ff66bb9ae66b39ac611380372591021801a42c85720ca83f600d943549da000962e5bb8b4a2d9999247d9bae19f86fe15894361ea85ae96fa5a28ffa05889da277bfb690e50ac89e203982aeed93109518219c86f250a879e4a687ea00183c6315813a5b69996627430a45a58c66295888e3e785c396a63f98fd63f387060ec653840150c810053213540a00ec86457a602786d6029878202d805604f800a01a97c6087985e27f8b421db94ca906d422925a554954a21d8c3631383a603e8bfe86da53a439616823f08abe206800e002954a5488c2e64d814e632751b4029d04d00a80220e584a580120fba5998fb2a7532194b225c9971e
def block8 : Nat := 0x10be803a460803652395563ce8f423d280026939a460c980166238392454800a1a8a4f082ea18213af97ce59582b63df84c790ae427914e0ceb69d4c650c28eee0c3bf50c42513ae00484d60fec62843fb182100c86224032180958d97ae3d78296139a0ec860843b218a15e8962a0a28f521a564e79a5e3a4803e6859a0e24582ee09a98560d6911a41c8202114820e12d8694939a01793fa0048e8e00e85163109a12682851e1488fee0ba86da083210842ca613820e83ca92a6cf2a4a90fdc83844aa67484a210f850f95063ba8ef23be8652000802e3c3802255184dc9a3a4e08f320ad960a39c802e1889308801a67d8fd20b383b2d8a160c8276da9521942d6009532058a54c6974c80fe0098022151a238884200b862442e188210b863285d1a0b82108589d042950382b6593828a007532540e2009532258a4c429743aa4f506d133a4d099a266692f640f87722f397ca3859036005a9d7506d08290b209c88b6fed431942aa097532853ee5df8218c8211326676932e0ad93de06a8e7e004998e66192e240a875e2ee97b630c8e0240883b2e5a1291909e097531853de026889ea75d42b40ee05688965d88218c4211a424c299d24c6875e0a7820e532823e6368e260ed62185a5600dc627408277a995a3fd874e00cb86240372145cbedc8a40063818e6a3b381623a79ad65218ec637e8482104803665f816e123803a095803e5ef90ba86ca92a423605e84bb8ec2009887205293b600c8633438601e807e38882d94c613f2800a0018e8a04b962642a811604783fad861009804d8e120a495ce19a200dc42161750869c63d42b42ea1461007802212c666392d639b805e511945e3a48e160048052863c42b4dc604783ae18e16518122ebfdc8a421a0feb638577e41e8f8a37f811e12c20f3ad8f10ad4dd803e0108f9200632044002021903608197720828eb60198a1a37b905e12b6004803fb2d1284800202b80a23dd81e25da8de6080805e1c3204195ce0948018c401036803a03a80254c4972a84a692a2656bfb25d25feca74941e65d481ea3a5991201189fa3618dce56eae3b2569c95d42b4651928e1b580ee03a80d250580de3738218c861006321442d8c8614ceb69d4ca5532740b4096dc421097690842501194c5d02d00631024a5e562802a3af801e00e823e001b21750ad02f8d9a6fa806e015971e0658e622718648926200b8b4e3fd8c763e7800a365ae329d69400803b29cd26e81a639597121256a85c42b617290a905981965c1819a08feb6c853a43b214e108a8e760d68f8635f8b2e020e2a98e12084800e23ca16e90a9b85d42b4faafed421943f2812e35980860079bb218e248a80560c8531840214c490ba83184012284950e0069cc60ba5318694f10ad00dca5456ca00681e237981e63eb8112352a54f50ad11fa48298b600e802253e9860c829575b6a54ca5a83c42b402a500d04496b2b8ca95a40372e090cb831849b683ba42a462791e60018cd22a1800a6138e3a0148f8200696963478022009862691e2544826e00b861241823328a7e0ec861843ae18610b85318401a619320a5836388803a3dc83b2d86159ebfb50825b6ca93a6a4f50ad11aa2218d4e1cb985d08290b8631849a608f94923368cd6186646b931e4cb8d6a1e28ca200482620ae8a561c898e5486960698120058dfe0b0965a0af801a
def block9 : Nat := 0x12a397522c482020ed963846ce96da52a40508a823ee9746001810e07d801d8c951b185619c421c285b20c963284222093a5b694e96f7953267183b658a126a99da12b81a2413866617d8e52b9da53a6e57506d0cb93284ca5442920765579c0e555801d94dd002800216f868e15a80da2c88c7e2b480de00f90b243580ea155611f89326e999e64768d6a2ce8e061b980194c494938f8228f8032800e15427149be25549bfe580b19764ed2af85de3cb8f32155900a32490623ce863e248bb64c8251558f56471855e3ed96da5fa96fa53f8dea6068a92153671b9c467339bd65519bf20028ab61758f263ca854e400856641680150c4118c89162b780194c513d291ba1548faa5bb94f2377980e2a186f295320058afa1658132eda7429524a189890a46c800266f8489813a12d970a374800a420903e40e800643d985200096b26188cd238e8fca3de8f6e30185478e4a2fe8df638b90324128714902a4238eba5aa81aa90923d083a642696f60238f4641f90ae33490563d38c063d486f3950a5489bde02780922af9072425849e003849a40096d227e8aaa12e84a66da995a6e094d611084962548cea660864a3fd8a02196860e37eae7694a937b832e4861219530a46e88029d4953ee8010c85500289fe2ea856a3cc84a217e8010c40d42396c640bbb65cc650fc87889ba653f9bba40b8fa6f43210969cc8425a75f43b403ea5d5015861e104911aedaf43b49da25c9c86902d00dba335d768ca9275a5f68ca9c6da32a57e675ba32a50160ec620843b61861c6db75a402e5d0d6a2b1bb6569c6ed75a61b68ca9fedb74965768ca9ed7f43b442e1658f3600952026e75cca96c0832e48210fecb8859821b2616183b63b59ade5958a1e1c1a36d8dda1028f3e1bb66c7948e6ce813a3e68baa36f8d9638f85ba3e3857e2188dc63738f964428d922c994423ea8d2e36386cc947a01f8036e9cd2918029d4d50218d8a3678b9e5808018c849000952e0018ff2146a6de9b0a27a847a3978482399856a213848612397221b3251d8025d0cd00889fe5de89d67819e1e00585a211e895262a431a65a90c690ba4318403e631810a154ae3298a969e88920cb96184f321aea6c1854a0de882e0109a52503b23658a9307853624d802e144a5149ae21238e6212c85421f8a50f9b066be944e6b99b0a01380523558d6a2da95be3e78fc20065212401e2449aaa4ff914621e8c123058f1e24a893e24ba18a906d0ecb98843f2e621005801a3d998a64528c3e00883fb2621c97e43b58a5cc695c689021449a4a00c8624451a69d988e0d385068012156848a03b890a2f0891e24388594c295ab8325d4a13d280bac97d43b5cc6902d02f97021aa64ff85060cd87ea00fedc45a5a636908e22e8cb600feb4556965798e3238a8f9639395ce1a9a7d194026b6993a119bb69d025115bb69d0e544584f21f5801d904d621907a0064210495243b82e9d4a13268c923618532256967e55d8e4a3868f5a52995ce3e88f6238497fe3dab69f90ed95a732a4f761d0e6a49f264f693ea6aa9e063b18036a5d5685996e621987e6fd9b5e6bf9ad667f9dba75e9d427a78c1a00764235fca7e49f5602c801908491468025884524f98a5d4693db82323cf948602482ca
def block10 : Nat := 0x10b8721844a884ce46680c2009adb254e9617320a48821bba1a90869699851212c873c8c5a2e19ba21dfa76796f22db9b9e20a9d56729a1be815806e70b8f1202391864a3877d80160019d9a5bb8b6a6e688267549ca286ea05286b973a4066709986602190fa000a4a090f63b484ae618803eb6c973a40294c9526788624e990fe81d96d67369b8a2db86d5927e43789fe5b49cd66e18b6a1286832a41b4021cc99442994200a801a4e5898e03092e20b483ae18a10ec8ade00632024efa86da73a473e732a40b7fa94c251cc89deb87ea5b50ba0fa20fb99862d18eaa00c632471b69ce9c6da53a40061c788b242a9c921daa5a887921639b4e732a41b47d60c973285c4e63fa1ae5ca9417867a1e3804a1d9689691d200086e600297761d6a5b09d8276196d21f285fa2398aae0b19c227489ba24d58ee632d8f2a2e08f8203c968e03d8ea23a997fa203871601c885e00087b623599021f38204880e31787aa16ba5b29d8e1fe87fe20086da1cc92fe5fe97f2201870e6348aa20198b023dea1c274a96867309b321ef87d273a9c3a8549fea0edb7685bbe00b880a0cb6218401a10f908e5fe8325cc6100390f21ff98ee54a9b6da52a43b6d8e1004e45083963b58c5d48291ade2cd8ace00680363a18b160c97218432dc8615fdadf68ca906981b611ce432a1ae54a93af86320c0989d4c692068e720d890320b9532854ca902db6da53a6df694e90edb62858add46962b951a72df696d1d0832dcca1327510a473292e60c287e612d88de26c87ee637521a400a0076211479e62289a2b3c972a4177879a1e492221cdadb25ca961f88639d0a594964a34e81fe09480fe03a832a0c6970a00975324025d4d144b86a244fb725d025dc9742940660097630604a80283f258e10ec9638535a0e580165fb97e600386921d986962fd98460029c9601082ce0b8320842e0c8610029a5e1aa82d2641858a9ce62968ed243f95de2bf9a8a71087161cb65879cd21c5854627e9c1e71b9aae4a8803a07d86923b386de39095da6958dee37c870660d98fe326510a469e212e72b9616732801d949d0039772001870a14e89ee7049aa24a5802e2dd86863b08029d8955728dde3788b062c28036451804204b992e160a5849cce19b874219c8bd22c08b060408032450812a64a805e00b8634401a5708a3e69b90e21be8ae2709857e9cc65828042dc972197725c825c97e42b4d020075203400a1c983c610c8f1697ba42a592e68d9a5601086e2b8c763a5c0a2888ac6431871f95e65759c9657786de14389c26f99c3669d9ab649ab23658e92a48e9200fedb4559aedba4294efe5c29112316520a507600299161c6a57495c2721800a1b284fa26b81c67089a626a892563798bb638a8dea2a086463a087622d3802a1d781cafeb4219558a3ff8320c4211a296ca366978a2b180c244080ea41a98ea328857195b6573862a1bd86fa1bf862e13c8b8e5bd803e0c96218401ec97d42b40022ae977615799f60ce802a15c271f853a43c8ab202c80dac75d42b58d600089ee399909255c8eb668786aa6f58eae2a480161c1ab8c753a44020b8310858c5d02d03760f88b1e67a828a03fa0a18652319520a402a0cb93184
def block11 : Nat := 0x18ac888eb72e8ca51b763c386dc91861b6eca9432946dda2d6221afedba194885bb72e865220aedba419488193261b5655986d4bb25d0651b4adc9741946d0b6e5d0651b3a8a886cda2a61b328aa86cba2ae1b1a38586c595de1b125a286c3b2a50c651b168b1886fb2e908651afa39086bd91f61af25a686bbb2a508651af68b386b88ee62196fedba094864bb72e8252186edba4094860929e1ad253686b3bb25d0251ac611f86b0936e1abe8af86aea2c21ab68b186aca2ca1a9e36d86a695121a9657c86a4b2a50c251a9a8b486a1bea508251a7e4be869e961e1a76ca94209469fa2de1a6a37b8848b2e904251a5e2fe8696915e1a565858694b2a504251a5a8b88840b2e8c4251a3e354868e911620f6983210948338b2e20d217f883383f7262120c60edc98848388ed220de2c3883685de20d617588348372e62120ce5088832929e20c62db883083f2a62120ba26d882d8372a62120a65388828952a209e535882695622096532883694ee208e1818834911620ce4ee883c94ca206a00feba548198e6e206247b8818803b2e95205a24288188036ea01205a00cba80480a803b6611202a00ec984480880372611203e00eb984480d8036e611202e2bc880b8036a611202600ca984480184d6200600cba73489d846222724eb889b8562226a50888998032a5d5225e00ca97348958032a5c51fd600cba6747f38032e98d1fd237887ef8036e94d1fba27387f0802ea149222600a97574887902a221a00a97534883802a1d5d1f8a00eba4747e0803ae90d1f7e28d87df8032e90d18ba00da941462c8032a50518b200da745462a80369d0518a200ca7414626802e9d15189a3dd862580325d15188e00c97434621802e5d15187e0ee861780369905185a00da54548e380325515218600a9737485f802a5cd521761c5885b802a1cdd1ef642f88d4801d94cd182a2d486098b5e182236886098029d0cd18262be86088025d0d5181a0e988d4801d90cd1f0e009543047ae802614852306009652748c181da2302007652345f68e3217d644085f68029d08d17da43c85f58025d0951ef61fb85ee8ed617b63d785ee87fe17be009741347cf90da17a200a940545e685ae179e23685e18029900d22d6007640347ec80150c011faa3c387e98eda1e3e00a8635404244c98f687da53a599a00592aa4b791a61e98002776972e2ea9bda2199ce28249c6a3d380de3d58712038800ca0c24fc89ea00199461be8412037989cc42920783d18f4a3d480d61c4933669badb254a910bb25750ed089e00886e686a432a401a82a93da274800a6e38be6098992e09c8f3687da32a4bc2
def block12 : Nat := 0x1000875e129e36898361db80028e0e08683fb71a1769b72faa6d9c583d3854614b857e00dc6474dee00dc65363ca8f0803719550efa3f6a1980371d9127f83e20f780372a45599979200eda454032a59913d84ba1e284e68d7a3568cda3168c383ce9f0a7829d297f61bf807a0e78cfe46c89ca8f5a32690981ce6968942a13a6be69c92869ca8032d9491fca3ba002a52a79c96e65ec97b637b81ee0ff97c24259d9675fbb64c8657c5a6ee9b79f668b1803fae5546a800096da07885fe75e9786059600483fe22796d27ba925e00382f209b86025fda0620028029d4c137c86da1b79fde0008d5e56f872e1948e721f9a8129f925f7956e5f894a20e6200a96621a895521d6e4b49d66597977254c800082d675a92ce758965a595976e5cb952e7b5802a5b997de5bb862e7ff9506060a1818eee85c933a0cb63085f86009800e1249d6239481f6863a42b400648d92325f1a1ae8ca97798874800a1c4953e0099eda5658656163e00db8604faa008a1ca007bb694ca587ba53a4b76001950a8ca9d3ec6d873a41d654b85a67c387aa9e9a5ae96925cea0ba8728e125c1952e7e885eb822a00a410745fa74b8028840d5339fc6000a7be9e8216496425aa81ce4a49d265bc8e0286e951e5bd9f9212025cb9f4647f97928c3954e76d91de47e8361c861219e543a0aec6da93a4676543902218f9f820768ea2822800274581b21609e8a477a09a60085b7971a38496e201423a38e9235a8dc2663844a15e9e8216e852e77e859a9a39ed27b89e12177802ea18100ca86043820de8372468a15a85a9fe27cc8cce2e48016189970e177b21f50ed184a6a26748fca0028029d4813a2886a81c85fa2af80026288ace5e6860211d621485f2218887da52a461a4719f1646b951e187262994ee5db8646192864e1958d6e19696fa7d6a2e21728f021d2e342874aaa53e8ed1d32974da3b474aa5d328ed1d12a94c43b47468f5e1d167698740aa5370ad1cfa6018741a5d328ad1ceea94c32b473da5d2e8ad1cee781873a9e321ce6974da1b4737a5d3286d1cc6a94c31b47338f221cba943a41b472ca50a906d1cba7bc8729a50a886d1cae974ca0b4729a5d2e82d1c9e8078722a506902d1c92808871fa50e8c2d1c86807871c902a1c7e80b871a8f6e1c663ec8718a506842d1c623318717bb729d251c568378714a0e21c562de871489b21c4efdc974947118d8e1c4251e870f94f61c3a5c3870da0c61c32832870ba0ce1c2a8348709a0d61c2283687018d461c02edca54946fea0d21bf683588acbfb6e8e522aeedcba3948a8bb6e90e5229eecba43948a596561be657c86f8b725d0e51bda52386f5a2b61bd28ae86f3a2be1bca8b0889bbfb6e8a5226aedcba29489785d2225efcba429489594ae1ba6ec9742946e7a2a61b9a8aa86e5a2ae1b92
def block13 : Nat := 0x1b8da43a76e390ed6258b2244f8862525a3eeb8da32a41ce00660e683e61a981764f9802e1f4a0b66d592d2002a45e49d80ce7409cfa06585e2b9dca7a5e2e037bfb710e501fe0edc6284f9600383690ca195a432a4076871820a447a44e0db862845c67399cde0eb94ca6a598c23d8a4224488f5e2b298ba2b38ad21b3a2baa03e2be80067e69ce2736850e91183aa531946e170823eb9da32a4c2e2b19c9e2b298b21882508a1ae90f84eea95f43b5232a3a833202780768fde1bf9f8a331924661e9876506aa5e90ba88601d83ca139840e00edc64417605e83b71da132d800a11584da111807a6c79226c7db94a5971d0e905e64b8807285480359491002a8ce7b082a2015981e6c193ca8b3943e016818e0a0bb6fe8ed6f9a1f6cca9a388482803b6e55fedb93943d213ebfb650e500998066bbb21f652d5088068819a60a833e0e2937a4df806600dcb6544b20e5a4120f69f4e322983e60e983600db86261664698022a2b8196edcb939435a0ef9a126d783f719610fdc86841ae003802a10184de16d97ea6b4baa4c825edc874961ee4ca94ff80ba43285a2a6879ac606ea0b28256001873e00da0220cb65384002a50ee82d6ab800a89da5ee8ca9200e84d9aae0278087430863566a7a50ee8ad15d8c86e82dea32109403aa4d5dcbea3b56766e9915aa1f81ce87cb32a467b984a6a2a0fa6a481479366469861a7ba9c3270a86621159cfa0ce82f60bc94167f58a9a6a1803fb10d00fec454a9a4edbf1084250038532179a9d710ada75c43b4e9afec4309635602fe00dca45400e6708029d48d64b97f600da486902db9ca32a40120e7e4f7a33e40f93e2fdc43096e7294a9b95c43b436e48612778920a47291a84fa13d84e202284da944a462a5ca89ea008372dda101692c26d482d20ca532852ca004915a33d9eb67a79776db9ea4b44060e0832e8f182ea63fa0062149f7e5af96c24dc9306213a406036934e4db9a2a0db72186df28ca980bb72b90ed63d80369b4a923988e0139f6eedca4395e2677dae1f292d7809dfa0dc862840929f2a7c200184fe0f4a0b267ea692538836e14a16cc974e0049e0a464804a7e183ae13da75e0138031a90c8425477971e81384228bd9a7a0b752185dfe00975255ff600dcb604e9a9d69806fea32195736feca2197727a8ed6c4ae1f28adb8c932a4021c8490db8218409c9abe43a83694ca100edcb0526a0068e5a4b3a4426108025d4d57c78e8e7548ffe44b924e76ea7869dfbb73ea6d0edcb685dc24529f3e0f8836612ba7160018046000a2b64679a3a803812b9a420e09a3a8188628751a611a9bc90ee68490f287089339e22383859afedca4940959ae24909246001a3ae742842601782463e48f963b1a2be7bf9f8610d92f2607a3be9059e12a02a2c611092aa8f38036e5dd9dea3521f387b258f80561f28018a7fa9d1803a39c8272015a02e7849e0278292422d3a7769db805e01683b719610edc86850ae4a69ce243f96ba0cb85085dee192946a00875024025d49d9849f8a87c91da465b21f68edb87da1b400a98aa03265ca6ea0038021c8410cb8218411699860af9ef63e8c8425453bb67e8edb8d932a40099eba4ab97da007532463ce772a2960d182c20fb801a8dd81fe8bb803fb65589e83654ca18d583f2496803b6e5957b9a9e00db9534776a23873e
def block14 : Nat := 0x1891a5768c1800e263ab521ec80da0029ce60a880214c81050ac4a2078002755806a71c83509c1a6d896d2015896ea3126f4809a01c88169be80624408d3e01482618062621940b5d3e009ab0679b9e467899b2a41f91064e49a0a8d68022734a30a1e580167738f8a03a8fae02e9cb603b94e5086977a9c16151aa1790ad00feca5530e452837214e1c85e42b467493da9788f2e60783614861605b63aa569075852a74b896395e672d9c068c7a1a60a09dca0b180064f3a5d60d78222a9d8b02816a65e809e594800a96287125789cb20429c0200b82669ee827e4348df6b8ca32a63160af9b96038ae365d690352727a14e90ad6e4805a00c87d69eaa6ba4a585020dc953865729ca9316800600d84fe672828e404985e87e8f8e2cc8b622e3a47a9168ecab97c42b4001803261580363b08e1287ca57a91c8b2a2e18abc9bc2917ae729d696f79622edc432942320009c7e6128016879a78e3de8b1e2d38b7a255a1b880da8bea78a42b873a9486502d496a2d234aa2daab7800295480d237aa78258090a633e871b8aee6d989f2001ae3294e900021bf9a0e963a0ca82e96c666e99b68b1a43673689cca68213593823c79e06667982e1338dea872836e58e10db95384e7e5a09cce57e800eb95c42b7b7108253a2a542639421a4dde0f4e37691a62d5ae7294e90db93184aa6aa62a81a9fe48a8022655abe6001997a00edcb54ef626c6971836d88615549aa68849c020039ca6a95210952166efadb294a999682da4d28372d8e162a8a1239280009dce629a1f2286836f933e95182ce3a484965e09c9a9738142272a745a682413800a609974608c836e14e18edae3294a939895a647ea17a6a5a1e202c2007a63e8779d2a7489a9265191f6082800602bead4ab4aabfaaaea9baa36a81a9fea74a9ca47d9d0640f802a7029b02006a63a980a1da1aa9d267479ad2650820600091f229480123c1a23a38d9a76003a1ea28a896e417a3da8fa99aa6fc886ca52a49860dc86386db294e988a8e260a3e6cc8ef2631a226617520a4e1e4119ae68f49ade6ce80a895e26df9b820b953185c5e5ed9b9e6c99c563da81e60fdcb68591edcafe4b5cfe6ca9b2224be00c935a897ab466db802e1d51005811891fedca43094686422a4ba412867afed32096606a95d32b55be6c1823385c216f867e19b91ee469809d826e001a1690ca96e89c3223185ba00586761b12c4321095ae600c9cd2732866e63b800e062adb7216922e94ea85ca32a5c226e48097a5ea978a5da974a0f297286621949cd651eaa06059816a7e191d2001825672fbb729025a6488ae53791923f6a22688b982e6bf94be05e88fe412871f9182a5f88aa4638fd6888a22a60a830252e88fa299a0cb8328402e9a89ffe1dd879e000a5d205586422afe343803e029863e1bea6761639e7aa76abf646080263f981d6fedc7497fb7102500f8646a9dc75a4c87102da95c43b5d4f102d2c5aa42a9c432a6a770ca92cabb73d0ed03c29239d123e18f8e6dc8087928a62f80372d9d879a1ee6af9b6a2c68f761838122337800e
def block15 : Nat := 0x139ba18600289f6a3287164ac803b7291103bfb710a5053224d893206184be23f80de0e480372ddda4c80de00cb6326e9a049814989669e09f367bf871620c87ae1d686f21ada2d602fac6600db8645a7a66683321bc809e55b80ae8f5a4ce2498022254963265da68e512837194610db6518548e89c8446561a76e0d080820d183b59461001aa6a00753234096540800098a6796801a1972a4e965da43a432604fe01ba46a018836d94a1011832201980620ed65285f6e0008916790966e8e88001899a1c5a04a00e80327879b52793be9d48651ef80829309a0e00c91be1f1254fac12afda1ea29985ca38c800278583aa2aa830e1e42752ba1b650ee86dc8db75a638692b99fa79290cae86d0039bde00680b287db43a6176d0e90ed852865566ce80065b49e4e52186f491969209b26792a552941ba0b41b8a0160019dea786a54a6cb878e2bc884a8daa4924c69e2efa432195e3e5b097ce51d8782a472295a2ca0b68db60ce8110a706225951e87083de874abbe11d821d0421328741a43de53f836e0ca16c586ca20cae3290e97739afe432941b433a1e02003a41e073800210aa6ee86e9506049600edcb444360bc96ca077e01e94e2280ab9a048aa339e92002ad0e00d9dea0ada40663c742a477601c94da0ad81ef85d6535ab8e1e3e0038969958a4e89d7a633831d0861766967e518805676582a61f694ca06ce15d94c6adf8207a3f221f81a2003800a661b2369d6964689f6a20652eab72138a00ea0e27ee991252d9e22adba40e8808ac4901e00093868378116ad2e4c480e2404acdeb2d89462329e620edc60843b718e109f8e9e00c963250ae00c763263c63f08ffe0f185ea006ab926ab92b685b942a401200196869a887521b3bfb6e52587a9002ad39c1200685967e6801679a887b9f2686ba70a475e00d8029d00520ba3fd8fba3fe8ff27e887a988e217d85d23f79e7e1dea636be908425003bb6fe92d1d1e9529d42942ba0b5d3a250ae86d421ba0b639285db42a43b614e108e286c9ef21c9a66e997865264687da286a3267118012b5e8f726f098ee94a9763a42b63264cb800616ea75e1f68ece493976e7da8c4a30b8ed230c83b69da11748ac19d0e734a6de8c38b3619be8a8a6da9d4ab0203ea0029186092840a00088ca8669ed217e870e26ca28628e9d36756a5ae06584599a8200089ae00a803647a91aa20387da05886128ae9d2a93c88a3827e8ed9d2e74c8ce274da39e88fa1f61f5930e33c8a32599a5be0e881d2588a63e50d82a2abb8219a83ab1e915e8ea802a00788deaf5a38a009751240028a1a3ae74994a274a9d2e434a3960d5a2367948267801adc943194226c94da3b403290d5473bfb290e51f987f27859172dca310947b646984d21409d4a42e80018986dc94329400a46f917e1f887ae04d85e604e971e935915a2262094a38a740947e7419d0a05591128dc9e2e3648332418875ca5e6567a35e04ab7250c2522b814e033a0b4803b7295052853a161bb729065edca429772bb52d1d5896215989ee27a883a26c89ae
def block16 : Nat := 0x1da93209595615586fb925257f8b862b281b4af1231188f2282a32a8eaaa3600db97362f626180162a684d2ab48146c1e80026f9924a57d8b7e2b08013800e006808e01fa67642880822b7944a4588dae4448876acf9a2a45b8b4290683f72a21020b7290c65dca4109624695a9dca667807e0369fe242182c642795ea15f250ea6663e98006290a0258a9a8f181ac8a7e00e8652aad8042001b0960ade7f680e29868578942a99d80022a794ae31c856a95597720b5600da9356a5770ed02fb69c8425006a3ea8ea803218492c78a7600cb966675e9e786b2a75d21b4e920aabfb48425484951600ed32567b22a9a4a294ba32a542e0bb60078aca0058a62506801a0b1942e0b08a9e067a2e88bb20168a460edc618447a185aa7a00dc97740325849039b052c06801e00c8012a66a9d770ed29792c256893ea98d800a2adae3729e92929402a75c32b42aa50482a62a0820d827229782c2803729d9292866a55f803b7299319801a96f9f7e025d482197d9022005320253c64378d2a66990ea2afb6e50c65271a1ca93b9922762a41b405a43f9f62091901a55a900640784c0992a2ba949628b855b824a0632b5c987200edb84552a2c3aa8a8ffa3f68f7a116aa8adf7192900db9434b4e2d28b42bd98b762d783aa015805284790ea2118022893af8e006a116002841a2868ad6a9dc65a6aee65c9976556800227b936e1fe8a2208d816b841a10584f60a4a013a5867d18002971990a4b894762b28a0e06165f693aa007a0f60008a0a18b803a0ac2a8faade4dfada2659903665c90d2432803b71151ee89da0aa61ea879a27b93a616589fe0f080461018a0ea8d83ca006801e0f4ad9a008a5d6095321850920b5939a0602be4af8a5f380194c897d29f6e0085322624200dc860531e0e8632861aa00589e62a8aa1eb60af9e003a0e21e489d64e3857e0ea802e0fb89f6826ae5310ed00ca43343b2753c41b439241c937a134e42893524e799420d79376a75d32b68124d481da93de50d83ce8228ba24db98ba000879a4dd85660f583d212c8628a08e65790627289096295613689c60bfa018b6e5086522c8010c85d94c9e0a00b8a7ea7ea9521e7ad56b47a0be4c4a1ee019837e0e0bfb71065022aa57106d019801e82b8a5a1d389b20df806e86a753a400a44a90824b8a7e6532c41b534a01c8fdab5d9d47102d39080096321591ea93c42b5d4b106d011ada247c8dfa41f86ad8472a75c41b644e951990e3ef910a4cba7c60596266852211e85261cd87820fd88baa0088360e681428218032d88900cb9604032dd812f08032588904d9a9e00b76224136064801225d875e16680067ab9872002a57eb97da5b4cdab24a86a27a6011881b8365d4e194798e61c590e2377a79e4c18287a8f2b88a0661cb894e837913641192e294698e240990de3e492ce0bae266a6de00a895ea65a8ee1f3a19ab30a0624b7aeda636800225b84f61c2875600d8b61873e00cb97552aefedc54943160c680260c79d4b102da95c42b6dd710ad753c42b42dd4c616e494f10869408aa7714e9366ad4206ce1c694662768a222fca02e
def block17 : Nat := 0x108743184021cc493089482003865e1c490c6882d00853235a26b83da2b45e3979239f8eba72484821906db8740956625e18e2639c847a9f880008e3e085638d8e2e3888bb62ce8ada2a18a8229f8a7a24e8ebe3208c763168c4e3128c46310aeea00c8cc6b268037219d8ac8a6ac35809621287f2bfc832a5958d765f1a4d29809a92936802abe6a5e27ac800263d80088002728895e57e8916005af32015881620382fe800e00a3215400664989ae0178062b8da42a4802000618b80461ff80219d7e240ae1368edbc6803ed94ea3b47f2b8d942a43168b2ea03a1567a680fe25a80d201d88a787a295980e602180663158b2a0822bd6800220687c6589a5725e581d18d4695ba5569738062014804e622a53e002af5e66da286001806601ca4ca8c6da1180429e98bd67a78a2e806807a875a1de25ee01d879600021cf800e0e322c4891e30f9f5e56eb728c8651d5992601aaeaedca21095fde235875e92faf021d9877e1d69e8a1d8a26e1da82009c569f99c3200980622eca5421d28012234aefe1debb7250e57a0a26670cae1328ed218430a6e3250a91d58005bb728c2579b8952421a30b624e218740a6e3290a91d081f6875a841a51a1c88006105bfb728e52459e5a791a23e1c28228800ebb380aa1d28706795a23a07ca271aee222b8b9d99d6a1b8bfa00a93155cd22b280162da800e229985ebb6ae1f28ed1ef982e07be30ba21e27587b617aaeaa5709866005a16285e9856860988a07ba48086ea16fa21a07b6fda31097f28c425621a1d328edbb4aee2874a20a1e881e986d29988b062a289ce2f4a206b8e85aa47b80061c999b2a129822fc93109462ea9d29caa156079ab3b8dc6016929e00b6532402d94d1285802e94d900b7536402e54d9006a9b2569ad6ab54801d8c8509ba08a0b73208613a486a632634a1edd4a9a6fa13eabd86a600875204b1687580321491849857600c862041da82e8c8610b9321852da0b732184025cc9db21ac8e86e875264898e6860a6d6ba0800e1a1ae1f68ed6458ad2296a9922e19ece62dadfa9e897defeda2196e1f68ad189e5f9801d4c0d653a8e261d98fe63889798e0e60282d94c214908002827986e9ae8828ad262b68006a5f864f86ea63da0ea00290b22b580069768e025ff82d8c821a5d8b44adc27ba8b5aa5c8a125fda5ea1936528731a60ea761adb214a9866869e1eaeb99a1961a6a45e5f9a5ca28997c6830a0da5faa0e20c4a01080162c3951e590964655dbb6bf12d337a5aa34a8d6a67c99f69709b8a7fc9a569a0801a818a03a75a431a4ffe0359fba80f90c22b19996fc43109500e12e902252384d614b901e8138b1200dca3365f28ca9b80867e0d381c08bb62ecaa862328a46272896624b80de01788a6da75309546a024afb26dc9fda68f82e54c2101a8fe602f91d2a75dc2b41164d3962e016806a51da03601b803b509500edc256076b4e8aba00086b2752a03e0006b8c845a0cca01a32c95762c48b0a5269496527aa170cad97287a250c8ae6116a42619894be006290c860e52b82fe82cb2e7b4ed55a94ae2c194b2
def block18 : Nat := 0x17bc80123a4ae0eb598baec4ca88e52b83fb2a21000954622a9d4a3b108425fec420946c6b0194a60dca371861a01a8270abee35d80163f5a8aea4b837194a1003b1068149a2a817a05a815a1ee90a98558cce2ec8002c338b0e210887a3de805789b200dcb954b7633c8b668dea30643188229fd8832895a18e803a2f620a9c2e0e36009882ba0d283a8269847e2e097aa634bb6bf92d35e8e863da8ffa3fd9c26a138c85902d8bc837194e150d802a3e7a35a634a0765c6a96ea55bfb50ca5836872a4a5a066a02a7aa88a92a6c5f8d9a365a3beca5e42b52d64b08002357890e0358241891ec22a5f290e9098625f85da9a5800a0ca4328597290e9136a22269184d69af88c6800a3e632fa7c28b4a2fe0122fda4329615288b9fd28aea236228901a8ada83a87ca42a63d2c2a81118afe5dc8d466eb8369d4a10da73284f2e3978efe1c1a81a89082920e62b3bacc6a1faae63598d62c52b10a621750b403600dca4756da000ab861be88a894ce8668002225a67e16a8d22234acaa1a99022a208ffe35e8d72ad88006562800e8026088ea9aa6761688d1a23294b63fe889d800aa77a2b200b8324510e5eb93e6000a8c29fe9772b34acba352a36e0079b0aa72a30a577869623088be235b04299d84f798ba446800e5eeaa16229e4e8a8ba35298b6611adb241f800aa3c8302875a3ee8be9b0a8c0bb7f2a29a6f8b0a05f8d3e902803729cd0932b2faca6b258d368d6b0a26bf980a0cea9569a088c233f84deb2198f25ca922ea617a8d6619acb6b278d2e8d48037294d6bca8a25278676228889e22db0229958248b06a7ed998e7f09fbe7f1acce21aab76cb7b3120edb65848be9ab80165c89846612977a3b98f323dc8f6e3d4a88aa268012383807a01f800a091a7d2a0ea0ee00180921b3a9b289faafa61488deb8da52a43f9973e612a276087e8318029d4dd6ba823a07cb0221f6e7daa88ea65852688d802ba58e66a9f6a7d9a7c27d8808a0079c9e89da252321800a1ad845a328740a4ca229f8ca1042969199622e3650e91b78792fa4320950ca842d886bb67e92d68c9f5abf389fe1d1201d8c622fa89f23458006882a9aa538421a5a820019a9a000a6a5ae1368ad01b8c6108295388291805e318740a46b6536823288ea4f3999204d872aac1aaf65108c46a119a8a31e996e8729a1e006e39b8e66bd68e72004a33e210a60604a9ae6663a7729e08c7265aaa2a0b87318625e0008ce2a2d812289e8c0e28ba21e8ba99a2672afea69580198c3e2cca2e6bf9a5666959c0669a8a3669c9a760dea5af97e25f98e823b38f0e9d9a8360009982049aae650c897da62e56b827eab8a0fa50ba9a2181975e2ffa7d1ac5e234801e338800a00cb8525f0e02099525f597da3b0a4c6902da05a9568758365a52eb8da75a6e36a5695a888b65f28e66519a0c6902da1b80350c955289f66002afaa24a817a000e7bd8021d4d994580165a497b65ee949a395a7ba3b8ae3694e981284a624794c9cc6d002a0078021d0d1
def block19 : Nat := 0x159e9752cc9857e02ca9199e86b0b98c22aa21738f2e001a2c2b6dca5a45c25bfac365da96fa62e96a65aa82dda19a6c880123368f4a81c8002b86807a91196be1f8a8538846b0bac1e940ae3b1d6916d8cb6fec7219728a59ba54f1cad256a7de8836b07ae1710ad16987921e58b9d8d5ac0ba9ae904a3fa0af64078032909d008b3de3f4af4ebd1a5dabd9801e0038ef604a8037288d3ae8ae611d988a00eda256eee170847a233845e3b0ae5b486dcd8804e33023e6af16b9b8cba352aefec8e8f2e169b35ed149e5200085aa040a16a43d8c7e338a5d2a5f944a90b810627269bfa71e0d8631865ca010a98eca75329499a1656010a712336accc8012bc0ae5a3298ca23858d9a34db29ec97b226164b4b2d1eb43e681984ea9ea48e0008e7e594803ea8ea70e921800742106c3278d970ea5ea3c60018002436aa32afca47e3b896e27cfa706bce803200a804599ea3418ee2851994e9c0a96e57181ed9702617ab8aafaabaaaf2a456434801e91681128988ede221878a0aba3af80f20578e862ac844258f8006baf99e25bb844a43380d6af9985a0ab6403a8660048eba056963a00dc4237136a4a96ef8036909d89580fe674bf6884253b18e622a7a01264ca1ae037ab5aa54974e9fda7e69ed95aa910b216b38911a701a2c6ac49e161fc8d0694183d6ae2e37a8d0abdd9df277d9dfa6769822a93a4620058e52589aa0e9b8a45a000e001acfa3278ce2419a9ea42ca94aaf28ebabc4b6fb2a298779f128f980be0e6e470a11a11883b6d86166eaee65ab90a6aef802f895e993837684486e69dfa88d80de5b48eaaa4f991687aa38aa4da3fa8eba392565afce23da206aa42a3e808a904a643980a8968ea2837982e0028dda005a3c67309efaae38ec2a59b693b0edec32109429d821e39e8e76046800629b83fe27c987a23283de39aadfa30f8dcaccaa3baae0b0c2a52bfb4c865609982e2cb984ac6e983e910a88e6109cf26119cee099600b83108c3e9f28b420edca6843fb29a1fec943964b683898622168e529a38296820207f8e5e39680fe0038f9226087d23898a520f8801d0c11216430a4031d8490fb829281f2003800a29089c6613889e38fadce3048d9ecbfa38ead5a916c25a91e584a1325ffa5da9628e36608ba93f4edc639812022a4167309816c87ea4b41a58c0a879984238b9a4a01e828e8e564da83f618610e7aea23a5803b6a1100fda8443b6220a1d601a89a2800201ce6b2b16e92789a20dcb618563ead39ee617ea61a95ea48a829bb73e92d9118996fedca0971420dc94285087282d943ca0b61f710a98d390ae0a06142a3be138b0ba001a4669a189fe16c883263c852a669200380066b2800aa29813a01a6c4d874a9cda97a0028854c8296b0a8a6a2d9a9e6c0800c8405368a3522f46b07825e55a827ba196866a0f2645905eafeab1a279a392003a08a00b8602578a9188372d821619420a6722c6c801ab858b8ca78e8198c222e2e9e2a0623c08b76966a4ca
def block20 : Nat := 0x101e8e2639c837232c835e45e911e9c380329889303800a4709bba32a9bbe90e92a64b99886902dafea646a73aa06656862e074957a86995a2ad0a56e635894a639721a4a53a90ea37a8fea35a91ea459bfa96da0fa959a76664cb64a30a98e698fa906afcabda65ca92a5032cc98002001b3aa9aa8ede3f9adee986a61e04260759e3687aad32b4ea61a7f18df6aca83b213a9dde0002985ade6b739e16729aa1212ea4058002ca8ab1a71683ae17760e984de95c9dd278398e1d0690c6ac8d92ae00521034032405912e0edca78400e0c97518673e9cd9636db7510946625a8a61a4ab8f9e3e68db63e489de413904afeda5095f9637983326e0a6ce0938bd2a658454afd6bf3afc6c85afb625b9046410a67acd98de238b832ecde91360caa6ca2d78bce004b1a649f80254c957718006a45a8c6a39a8be6f09e1a784a1b254e9a62824217ce3179b726a89a4a8fb929a6de82e263ca52a478a80194c81199801d4c815b49d3e0b1a8de0f66be19b6a97c99b2af780f58c2e956802a421b0a2c22904240e80ceaf6abfaaea9d96ca7521965863c1aad6affa59a00a43254082aa689eeaf8b3deca7321965a63eeacaeb29903a65ca58e02180123fb8c1a1b983b710a1c0880372a59371803725cd0eda7384db664a99222ed837080060009e4e8928daa97f806636d8a1080ba027807606de26faefa3f79e46005800dca824372a1610889946368802e1b489b20af8fd24c985c6c13802aaddaaae025a55a00f800a57faba67b38371d4a1a05998a5a3b3ae18c89b2586863619098a5442903969528ecaaa6a55e001a836a09a81676ca55aaf0804aa98a17710e995a871e95bac763e0800b8622a968032904d18fa14a906d9a1ae371d691c39d9e951a1771ce9ae49ccb106d166a0139d9a7d0862aa05860a0f8692b8d96005a252893b01e000806659980466d29d06036e5a28002adcab929488ea2a9cab9a72380228da898e036a655965a5959f2259996623a7aa6e722a8028d9800a015866a262964ab2db3825d3aa4f106d59b80d88a8e2a4ab66925994e9f89f1aedc431940d68d4e982802259d800a2a18a8aad78365d4a1650a7767c3bfb10c65034e56aa6969409c1226d8a0a3a0ab726ecaa52adea51600c43256a1625aab5ecd6a5263ceac2e2b5ae1710ed0d853286772d8ec95a400a952c41b400a800618699f69d58a6217b9f02fec41095652b73802b863693b9cc20018002348a5de99da0de220abf59afa6c197e6001824d82429899d4a245e0fedb384d42b3dc42a6cf6a4a9edc41096a4b106d2adea85a4c293283dc8f6aac2aadaa84a51e931a4be0b5a92198ce944997a28b8026b21ac76b198602cb68032006aad65b4800600ca85356fe92182b600187fe0ac8d0a3408b4e2b4a54e33ea0b25a397225ae992633f802d989e341801ab8dc95a61d291f8906084874685dc42a61771ca92409c87102d0f4a691a096becb6ff2a29621a17a33badb725690f4e5d39756634afa6ebfca8a415658d8cd6b6ec95a654f10adca985ce5dd976e5ada9da5ac96a6
def block21 : Nat := 0x19c79be6ce4ac1287c932a453ef93210961f250e9486906e135a3baa5cb282d1ba8046891a6f27a5a70a6f4804e23780b601492120158dbe3ac805ea06a1f70ca9d45837a91b62658d8a30581520de6491b4ca5929faa7ec9346aa1a5f718a9b25a0b60049d56aceab2a00391ae2638d823578c0eac880025099212052816190e2942da1b4f1e7c886863d7944a869a77e1a6adceb21a50f68ad00b6d33aaca006847490363b290ca450a6ce47fa6e6cc4a5f728e922d808e41191eaca321097f0c842594da32a7b6bf0ed3fb728a50e5bfb728651758ea2942ca0b650b286d1a7a6a69af91d6973ca2b488e019a50f28ad46f8c87282d359a5370ca9edcfa3b4d69924248fb1bac448f5a3d590d24158ff2a9ba9eea6fb55ed47b4e647391ca4fbb772dceb6fe7f39cc66c3ad3a9d380b600ba652400e42090fa39ca0fa674ac3e70480023cb80360d864508d7e0058066edc2109401a99d8e7e0318030c84d010919e702835eace602583d9486100698fa005913235ba8de99683fb69a18fd803b6a59271804e9a8b1da00dca62403b2a49b0c9182a6c975a406a08fae7e3c590b666d822ab03b4e208ea6ae0d5e3c0803a44a86e6c58b5d200981408a56ba199a245d997665f9afab03acd6c71802e82fa63e61890ae3bfa90ab6ed95a401a66298d66509896628835493724d9904a4308e42bafa0c26658832008999a0dc61086c026f5800a00c881600dc9444032508d0d42443b146019a65ac9fab8e20b80064c29bce45a91622af80826bcab6e1adac264508d5eca4ed2b6a8ea9f874632182ba2be6b43a68691f834daca20148376003801d084928bae5e0dc6318514a6529952c66baff6a2960ca8da657abf609da66a001804e43d834998ae62a800243c88d2005804a981825e803b729d00edc95671a2c5803b72dd446a79600fdca0740e37aaa9aafb801aaefa65eb25912206d812d8d0e43688ba00cb546813a596003a75e00280d2006a66200582e9cca19a2910a00da7356b626aca6568d8acda4b3905a078abda0a4ab326b2aa56a91870e0aa8bcb800e653b1469f89f3a6098eae0cfe45597ea8e49aca00ca8664702310802a245ac7e62d8af4826e074acca4128444986a79aab9e98fac76882910262898be0028c6e6b580372e1d00fdcb56ff6620a61a61f866499b23a4981e3229ab660f987e001084150beae0a69f8d46924e00189a3a65eb10ada24119a766468334800a4688c1a3139f0a34c8e9218e993245690b242badee0019082616800223bac5662384a5824a3b586d4adf64b7903a3c4800e09188e606328d6b0aaa81aa3e65c8e72009ab7a0079b4e846801240d8db600286669af909ab94ed2b463600d321350de9829b4aada8c83a5c2977b6e5cca55f08b7790ce6359a52186b126b87ed4b42ca67e98e23a1864e86ca93a582a63998d6105660b982ab0889620608ffaad4ac7a040ae5f10edb17a5f6606a5eeb09a1ba42c985665b97da311860ab6f986e69c97fa60e8d89973a63f98e60086326469e0beb0de80297be108a4218caa
def block22 : Nat := 0x1512b2d2cb2b2c2caeb50aca6b492c9e934a4ce8066a5b940e4359122a6fb66e3b08016b03abce7aeabd6afba10eb25ac8600c75346db1d4a98498ee200ca73668feaee98b28c69feda31960f61fe87629e5a559956241985ee755af9217886a22ef6001942e50ab29ed3bb28e38c943600a9535694e80bb64eaf39d8274a9e523cf880a9d394ee56c81b2aecea1f800aa31a8de7faa78ea39adceb7794ea2d3ae1f252dfda43095fe61be26f088daad981ae93c6ccfb29643790da49591daadcab4248290b6b71afdebaf83aea1ba89a81eaede47a8016b6faee6c43a88270d9c8e6fd92a6be7af964caa8d6001a5a67378606a389ce2000aaaaaa0a4326f88a209c3e71a9c0edb1a42e7109c0a295a00190b6000ac4a710959e719959a7009c1a43883a09ceac8490aea1c936e7019c1270f9b9235f66eb806a739a86eec9fd4b5bfe70e81a8948a5179432b1e98f250a90a598ce752941e6d5993e3a6a856003ac5e007b62600cb87340064b9a96a39bac3200ca8961eba8b6d3598b290692769eaa7529fb67f4ad9a139e42c922e46c91c2a1c9d66423ad960098046b0aa856a4ea85a7339bce77fa91a49faa2abdd9c264c0a862257a72c8f0600283254ca1000939642a922646aab4246e9086a2cad8e007803e72ca8527179bc649d85d66eca4026f7aa7aa159c1270f9c16da684b4906e42e85ba2e5e7479d5694f92ce18d906a2c3e0019502754879a813a94eb6c943a4e4e283a0078012bd698b25069009431552de003a88a0c94328402e21eadb250a96f28e3aa4d937242290864189bbea43a0ee728a9fea3b819894ee00482e14821a17924a490903e4aaa92ea379ffe7448e3227aa0beafda14f686db5b99b6065645db721d065a48ad663899f72afa8945a0ae740929a45f923ab5483250c21a049b860646061a8a63859052fedc9495c66d74b20e456918aa5e9872b8c975a4be29fc8332459a802b50809a85c943a6802017af1e1da921ed07a816569818d92fed62925a00dcb9740372e41d6f80372e014fb93e6015adee9eb8002384ab92aeca75e9d8a7de00b818992824cdb2b2c82905241391c6452ab96d83b5d6dccb82adfb801e22eaac6aabaab6aa992729d6a75e9f6915ab4a80169fa80129e89772485af0a4a58006ca43109476a00186f1828a14e89aa29c21d6a89a85da43a49a21b56001b40e9fa80c0830680cb2da14a89f3a7d2bb5a7e647e800c4215690b106d08983788436028aba2adc8f6e943ca1b4d7e2e682eab3eae227eda7ba9ef90cb286d003a76e6cdaebe8aba1cf286d00c9413400a21fa7c6b87dc4b5f12172e941ca0b6ec20dc85285abefa431096986103a85609089621126020922e01e838991d6d32946a0076213437188616e7800e4d59d9200dc943521ed4590823c5b46e463a26e9c69ebe9cc9bfacd780325cd5b1e8902036909248d804e014803f24d5015a83252cb53a2b26ad9ab564848022a05805a0fcb54618d8016d428d86edc94297fb724e5418916ad12a25a9c19eaa
def block23 : Nat := 0x1a8484138bfa3f283e2a819cfabda86ea5f8afca7258412b39e10c91fe47b89d23938bf662b85fa00c762243da76e825a14b2dcf940e06d81ba02c81be56b95a600cb977432600fedc54df20aa91e250b942a52891ca48580ea47f8006e79b7e2df283ae58a1b23ac26b51b46a19b840c87da0148f7a00cb9674032dd9d8988036e581421837258e10dc96184371d8617b2885e0dc8618402eb1bac9e016a8f2a3d80125069f8a17e9162a75b132a518022c5086020028beeadb85f6a8f84cadcf8c0e009800299c8fdaa5a8f52a65868a20b6179aebebf9846e87dc43a60e2a56a96225f290a96ec84e232385f6005aeb23a8a95219ea95abf28474934a49aad1aa70b11ea4c8036004800ec4b803a002a0a6000935ababafd6a53857a07a6a5084da5a8aeda87da42a4ecadc8ab4aa8881e7a6523ee856e161208281ca0018bdcaf5208181c6fed9429479088ce77aa78e7c49f0e3ff805256b963a57e800ed4eb212bd4af6abd893f631b86921a0ae9a2438742a459b923dd861e0dca758741646d91b2baf84860026d4c800e231a7867c29f063fd963257c9f16bd2af6275793ee0018002cdaad0e1858be1a99aa64ad1a3da8612524b40e46b91aabadb7aadcc847e04de3a9a0e62eae11d8b09ac56004a8aaa2ba8d600393d2467931648dace6d44a98ea3f8002bd492ca4d0a8cea3984f69bf2a32b290842585da42a4bba1a1a9ea6daab123a487cc820ab43acfe42c9e6e1729ac2bcea8be0648cd1acea4ef9f2e0022b03ac4eb0fb79e000a1d2a248ef6b9294b6cd0ace616e8d2a4ee81d6800eb97ae6e00c9435605200093ce083922a07e93b2075282992b24d5af9ea41a962b3aad9728ed7c681de4ea92fea3a8482592ae8a078819207aa9c6591b6ce074a81aa8eeb38ac5a7c58d265c693a6a58a8f6687adb1cca9515a8ce14580329cdd00c973765f2bdc81ce80e92eea36847258eae7a0748182076a9b658db6be1d963ea955ab8fa902a37859a17a84ef80fe0f8a507938e4e28f1a4d58912363b38edff800614e81cba04eb8c954e7849d8abde937aa5081f6497a94a8b983e0872ab3e9c2eb309e9a71eadb2a1693408f0e4d28b2a36ab38248b83662518b2e27d91224eba0e6dc942195efabb99a16a29800e67f9a02dce800a711aaf20018002a359a3a494add6991ae26bd199ee74381c7af226819d0a68da2d6071a5b6a7e27339ce275fa7de682af1e18e62268852135e3df90fa4519dc675b803729c5566952ebfcae124dfa02e7179c3219483d88dc209ca19a23299aa66b804e020a9da34b20058012000940e002807ea75843a934e448929e48892520fe83f6cf399f67b499b67299ede6ef913272298f2a4a96f2850093ee4d1912e00feda5401e4448522abaab04abb2ae8abc2af8ab9a23c933e01aa82aa8a9ebea709baa3bb8ec6af29bf6a4187b61eba90e2038806631a1528428
def block24 : Nat := 0x14f7937ab4cad12e0ba9f6a7eabfa814aada7a6aa4a00b9dc6008964200396de00e943553ea4e39466226953e54daa5a17ca76a3e2afdae1797baa75ab8e00fe9354e76acab727f8ede11830a0062bedb0de001ab52e14a7a69eba76eedb8729675a002a532248a5caa94874e43188c20e661b78e26747a00a00194b297184da72b8002c21aa4e3e0aa56bd1aa82150e361800a32260ef800a2f98013a06a1cb8acaa086b068d72a618527945a17c8224aaa2aa6b056c37a73e5269362e0c83ae00a8439803e01183fb6de19d983fb6d610f1902652fa31a7aaa0260008782a218716581ae2eb81ae1e2b9802e83a801e1c6a1a653faf8a7da800e888200cada2b5ca04eb64a0e6b8a802a006a1a2be1af965a8969e85f8016531ab3ae04ae12878a27200494fa891a252516a616522a0eeb5d873a4002a9cb18ac90801e008821e802a906a27e492a1cf28adedca209421ba1c24f39472c2eaa22a9f84ce941253889220016d8486ca6d99bc224a8002ac793fe4c7aa7ea6faa7651bb02a0862dfc8e06c0db01651ab75ea6e9436cbda21ac5da142dc921096146874c92b614e000600296668b2a98e2d8891a1aeb42aac3b7e637eade6c0ab00a88182a2517b752063a82a940aa4a50ab72acba801a8838001b49e0006429909e000251784278b7651db4b2e46b8f25f28a6ad3c805ad288037259de43802e58895dab3ead62b40acf2b44ad32b48aceab42948e52290ae11f81bae20b842e02b7ae558814a803ab12497adea237801edd1827a0038c4640e8ec6405903e73e842eb4a8412b76ad1a0048fda566b40eb4eaa52412afa6ab0b77ec01b73edf0944ab50800a594a1eeb6c753a47caa04a1f6a8c98e1d469dc38d7684123e5840e889820caa9207b836e400b7c2375922ecff93c6e7c84da2c5aa4a0c9521869b6024803287c942a4d0a02480028499726a7193cebcb8286a73a156a758209a6da410997ea74ae92a7f852a937e0008ff2076936aa69afe610760048e7a3088ea23fc901a3099cd6b6dacf6001a9a2bf8b05a89fa11a000a1ca029224b961223589528768d8e810e8968142106a204959a00dc947400e525936a001951a545b492cfa93aa4cb9cbe27cb7f6defb91ad8c81c6e84b9d61a9803b718930289ea3998c0e04084268939b260369afe03f94463f7ada274380d6483923a266b4d6521947e51db00ea6f933abc3b036a749a8a7779d7a401814e105e5149072110817e47b923a7ae9e627e290761c994e6ab596924659626bf2af0aa6281bec3a810a2798e623f68e8a51d8fca849860e0059d5674a80f2a21a23a03bb912007532256e6cefa9dac09b06e77b9af25b897be7c0841582c6512817648c9eb2796a7fe7e09f7e41b94deab3968a58796aa59a80c23d8b0babc0afc2bf68b36002b836dfdb7be7e38236001aa5e06e833a3f38cdeb6f91facf2a17250a9128a982
def block25 : Nat := 0x1497b53a9bb801ae54bb72e52542880120038329cca1aed97cec1e90b6434950a5619662ade94ae26ebaa4c42559490aa009321564aa42a8adfb75eaddb0ce0d1204db1aa3778f5a1796006b776343800e6558e02574a6e6c699de23d5805dac7e486b9325e4afbe4dc93d64c8a07200190a600597e20db653870c6016edda8d02973ba2b594637c95c2380b1963a680029b5a5be3a8aa563c08059803eb83a172d0a93a78057908e43197c6015a00091fee45afa24d59bdaaf08d5e953e6f5abbe09a2054962a53f800e5a9b5764ef94beb7c94ee166acda6f4a04ec59ab26a9c801d4845ad4ace6dec94ca9d3900600c9724714ec27868ec71803ead480d2897ba90c86555fb462aedb27a4179122d3a9ebe9c380528142575ac4ae488016eb596cad91af9ab34acda202b5c6c43b45e5419482ac595ce0dcb8386a0e935b60284ba0c6a01aac2e9891d66519c4a304b1e243c8a2a806aa2a233836d8ca1165adf254e93cb9ca60dcb6285956656b4f6828836dcca1658804c897a04a90369ca8fe2958a1decfb804e007a23e5399462d1191cee399746bdc938a4bf8dbe6eab13ec53866eabfab320bbab2e33cb07ec69b3cead08cfa0038636342a70edcbea4b61f2d0e985cb43a400a0e48396adc29bda8ce95ba43a58d2925ab42a79a7460a92c91a5cee86d33c98caace8256b5668908021d08197880160c58ee243880120a3b06aa02b192ab6a81e55380028dbab0e0102de7ab1a52cae3250e933fb392229bb724425b84c91b403c821e014b106c89aac600ee03c96962f0b6e200875324ec6bacaefa37c8376012a9d6698b226b8c953a4ce6118a03a80e2582b5dee89806e56e948e0129576afcabea184a80e11cb8c20c190d28f1803e00997765d797525d3898a42caf0abbeaf022e48ed60dc86086192ce8bb724865003968200297aedb3aa54c8659ae8361d4e1ab6a18e8ce803580ce247a2de426947e89fb16adceaaa2091a0329b4a7f18002ab4947add5a7cec59909eaa7ab16891aacea77951e4bca25e004832a0912031b75a006432249e68caa2a68b4a6a6873c92b5092daea17a78f8a26003b31a8a9800a001845880c202eb00e003ac427ed9e0e2da8eae88a8a22273a16e289a2a294baac28a7b0de8c897764b9a6e6edca1096172872ca1b6cf61ca900aa59480025e1800a36baed2bb0aeca09f8e9e886b69e8aa907e8c490d2287ab06ce594f200a683bb1d2c2eab12a9eab0a5f7ae8ea5d8daa00a2029bafe7b7898ea4daecaba6ac2ab02bb725065368906ed229782c5aafdab3d972a58a689fa71a83084f66f78239913ed2e93025009432b079b167e48dc2c2a9f0ea9aa63eaa6b6fa504afea00794cec729556001955241b9b86d6883f718a1833844d8096c42b1baabe98da41fa7bad0ea796aeb8e9a396a03e63b852a45ceaa4aa9e00282fe0a7b21790eddc9fe4b69422b5e82eac4ea85e43b693a1a12828aa428259e0a16eb6b2aa39832aa882308032ae0b41e4b4b4964b7945a
def block26 : Nat := 0x19ff948e52da7c608ead0a5458aaa2a58ef63bc80bb82f2c2d9f9a8c28ff205198c6672a96e0a79c66cd8b42a86f8eee41d803f984adc7956a55996da59795fac2a966eccfb45ec91ad82c8f953a05dacb6b24801d4c455a2b932cbeb34a00290c2001882ab5383c6000925e26faed6bd99f4e408803d82eac99886a2cd21faa482bd7803232e14c65cc0851a02d22c88002abb800af44b226c8d994200492a64a8977e57d979acdb805a3a1242ab096000977adc096bec8a9f0202ca5549116670a21ad51905204182c582c6ab89f4e0d653187072029800666095d2cb8742940be5da8aea2bc8fc63b08033802e42583614c61c1faf5ebcd80169bdacaa0049816dba95325a9962acc2ad4e54187c6002ad1e235b47accca5710ca95acbb13f0ed20c8592c8e80ac9782b1fbfb108651c887a602a25d39f4e5378fa609492527b9ac76cbda63a0014c85538b800c840900097420918543b87eb4ab63b2969790896a7c680a28002387b2b69d799464978f925cd96a6e1d9e3e0ad60a1a6c6b1eac9e003a98a2aca78258d9c225b380065cc8002498a99eb1691ca3a2a2a20378966304a1e2920e8138024808a5f7b75adac94fe53e94f659bb03e0cb9622b45b290c825b1384c21e5a992bb892567fc801f82762b1924acb8741972e1d025006801d0409d499c067fe994694c431a4f6a00ca437570eda594de50bb2b6b3ebfb0c425b18b13a007ac3200a853eb128361c4219608021c851025200094d2523909e89b8f5602a92225168932c63ac26ca9b38697a922e7a585be97aedcab68253294c65a3b2a2b39802acacb16ac568016d4080108401007420253ea149bfb0c865c47803b10d5959800a0d8720842a19652d02800eba7b61fb12d0d8732865eaca432194456ca9ac2e58aabfe0c2ac16245935a003a00c91aa1d0890211bb1aa1ea8b0786a6afda16e9ce9cd491fa021a386805600b8735402e10d52908c610c297a3b48ad26801cc40de519f9a64098fa594802a48050019dba00091da41496b2e489622cc2b232afe837fa6d649b8004800e543939a5aabf728825000a60080019806000a5968001b98e00025bf807a81e250fb55e5d4974ae9aba2ae7c8032a5595c9968a5a18ede514967603eb9c6a43808a011966a87380025eb97aa5e888be01da28ab0329be90928bb802edf5b4aecefbb724ca58be8021d0c10db8438400605faf964688faac76a6a2e4695f2006ab9a27eba90c4250028dce00180718a160078022be3919a3e889f2c74a69ae4495ea004ab92001961a0db831840c201be263b44ab84c92b7b724825331e538721a419e8b9806a89fa003963e002b72ba92ddc9ea4b5176a29920e55495fe0288da209ee0539172a28920a9e095fa3688d9e09ead6f958254194a2b8e9c1a005814aaf0916ec21a89eafc9206430917e019e48f89e6065909e408ac86554943651eb4b2bfb90a29e5a6b6413a5ce91da24a00e81b6007b5ba500957e527ae36824ac0642a90ae
def block27 : Nat := 0x16a2a7b29e8b36ed1bade6895a8227d3aabec95e43b4089821e62f9972e3b968e5a2888a0216317a57eb9cb362b9e800aa0580898212316821e63caf0abc6803b6e0ddec966659eb8aa5d596565c097dadfeb07ec0bb096656b8d2f25bc56f07ad8ab63989e122848e012974600bae1a00798de98597a2d06addab82bb250c65cd5ae1a002801d0c89d1e932ab899f3e08cbb25cc656ca80fdbb10c8650aa800243d989e59b862e2b0adbe87a9d8e62c982ad498080820607da1222c28662d16b522b86bb25042501fa07d81ee8f1ae4e098a20ed1280420199e52002875a1d4adce01a8056012807a0b9421858aab52988e4ce804a94ca32a407881ee60ca9462acb3eeb8e93024c7803a257847acd7806201de07b9aaa3daad1a0118012b6bbe4200191ca119800e0e38382d008010840da4f8aaa6229102808a026277801203ce07681e2e2cb1c6bd1803b2e1d433987659196422a6b8e6623987e00083820ddb3decfd8aa2620849e189e242976201da6abae2a5d78906242a3e246db8de8fbb1ba273bb2904250c0a07483ba6a5800e624959acf3ad8ed3ba752b6f987a18b959200a4315730a000adca23e88fe46ab8d2bcb89c257c963261880ec81c2d33a0e6b5fbb10c42586989ba58a985a57a91bebc9aa52889832601c206c81be06ea38ab84a1d2b608022c688372906146684360048222d028ac2c97ea3b52e6ec94309400e2489866c97e32b52f2b408d3adcafe3b406681aa6998f26ec9432943460ceb3ba00a421550ba7f78064819a00398e6581960257f9872295b8a2612983a0009a5a3c696aa0cf8332ce6b3b2297983e116806581fecf9b43ec97ec3b5deaca6800af4e994a24bbb6e50e521fb3f618220c98001b36eb5688f6b74801cc8415db9296050b3ea32eecbd8a4226586d660c968e036e617bb4eaa5acf256a95f657697fe019bcfa63bb86ac6faef6bbf8a2edfab882ccc822664d993264aaf6e5ca96a6bf3960edce9a226989a46caa800e631b842de695e657895dee38bb9eed9bcc228d8369d8a10da7638400224392da85eb63ad9492e221e92de3999eca016e05998321f480b20ba60d5980228d95de4b8ad2a9bbac2600b82e58ca1085800eb568006dd995b2ce9836e58a19b3a18af68a756786883e89b92f60019e823afebbab6ce38793e202b8ada0053103513e8ad82126db8b43a6ca00fbd62ad8b3fe0089ec67ac8018c859963a41b7b72001baeeb30ad62dafb3de63b951a5b6a8a980ccb7465649e9e77fae722b0b61e89490de21b836e4ca1b95c41b5c620002eb690badcea7421582da9bb3aa7aa34a78b80d8632843618c2100d863440024299572da5bb2aa76a33a7878f49a3369caa28e0d83218771ecf5a0ee5ca9224a4feb25e2a48dd603062d382fe3a0920aa78a8fea0791b69cda4128ecbd26f43bd96f58bd46dd6802a5f480125ea9586000b252c98996e4b492ce0b4a04382fab31800a435b466d0599d66748ffe00a921152caedca21969f6
def block28 : Nat := 0x7c66d81809e3fa999603f80a65f79c0e6a79bcace2811e03d805a607809abdeb546a998f5a2fc200b80166e5ba2201f80d26a69a9600980da55e810201abe2ef7d80ce0329cce732aebe717b52a004a132bfd800e04fa42a84ba1b294e986ca73a5df284ca53676781167458365cca10268dc2b65ac12ae9ebaca31e01c93d6d948d6e35fe980a5fa9efa55a14fb6a63f32000bdd604b811a01bbab2cf19a8269f800e03a80b2da0b146a5bb62ad8ca112791a11e795b75293d8ffa8016b8b800669f9b32eab984e61299c2651b392f828009c0029d0b036d49b03e655809a2e76cad8052035827206c804b80a6001ae72ceca33e013bfb2906502c80da7f9a95ea539c36d86af4ad46a102be4a10e813b772dd48ac227289ccb00ec09b516c0b9c324a8b37af84af46022809201c97ea03b865880ca01c9a6acd580eac0297ea7358eed80026579096031806e6999bd6cd480e6bd08f225f9aa2e000272599fe64a80b6e289a62b9780b23b2b3ae3ca80fed7682bd80fa83da5d2ceaa9ce976b5fe009632565da94ba792b3d942a40dedb7acf614a90008ac20018066031850a0136c88b29203780bd8aba0608a62062a93601eb11603ae0e9866e03aa1a080e98b0603a630d816292c20396bfd80e493920586c63815fb1ea0576113815db1fa0382cd1815bae2e0562b8d963a40dca5f2d0e9035e2178368b5ee03561e980d4884a035a973c41b40d4a5cb106d0d86a4f8360af360d7eb90835ea91a0526e108148975e051e5e98147b90605165ed814494e2050e5fc81429212050660f814092060502612813e820604f6035813dad2604ee62a813a933604e60bcbb71d02504e262b8137adce04d612c8134841a04ce2828133ad9204ceafc8132a57604c627b80b5853e02ce4aa80b291e202c652180b0871e04a20d963284127882e049a00edca340ab8b8602aa00dca9740a7883e029a00dcb8545489382151e51980a0803f710d046a00edc434119803b651d026200cb942409687b2026209a8256099844ee3c979e5a7974a608b842c31b0de134837258a1134bda6f98be9efb58012e9180026488026d17898eb8798fe7e3a46a48fb966a19a476c908b1a5b1808a63da7e25a1afc20446094825a909a26ed26aeaeb7dbb25cca5000b456201b46eba898fac68b12ac8a8b2247899a2e4796c25af96ba14580919896ec9420968527fba12ab81b396b788321823eb24800e1d3a416897b48ad2aae9e000a5a6ba5b38ad3480a6024e10cb192268b11ac86ac7e2c4b257b0ed4a780c2edc430949ae022e09082361098c7663fbb250865d0dadf60048992c42b20aedc42194032908d001922a59593ea447a18e
def block29 : Nat := 0x100060008052004afde000600980b6b4e800180720279446000a01d8026c4b80028046302800280aeb9d8002807edd6800280ba024803600580be019807a02380aa4b48001802a02985d6000202280a2ba780008092003acc200ba013802a0008006015807e02a802605b816ace281822fb80fe170b10e08d92c6e058002801e02792ae000a008b0f2000a016b97a0006016b74e0002d88800080660229292000a00a8192000a012b736000a006b0c6000a005b08e000a004802a00c80462fe80018042db58000b6c20002011806a4cf80009b7e007201e8066016802a009800e0068006004803e01a800a017804200bb10ae198002e2dae6e150bc9ec14932a14db826006e00f8062016802a0098022005806601d804a015804601a800a010801e0149af62999336dacaee214fb6ca07a8536b32aaf2044ae3abe280088016dbb80098012d7c800981ce002e012983a002a012985e00260139882002200eb4ca0022013a95e001e00aaab2001a009952e0016008ab920012007ac6e000e00695760012634800582060012f868004b4b2002a071800a80ca0026071800881b6001e04780068132001604d80048122000e051800281ae000606c80009b1e1ab2ebabf4afc882be6d3bb220868166057818606b81d66a3803224f9b5a6b09abe0098029c022005825227b9a6e003bfc2c21b902001808ecc9afaac23ab6a7489a1604f9ad200dca754136c6680921bf6b9b8142d5ca78e3cbb8f2334802e14d9d8f9e8e058b4120a8ba4e682b676c208cddb2fecffae62b6da85a6e62069811a0a69b72ebbba46624988e6229a02fa2be4af84bf6e009f0067002b0faa5f2520a43a71bb686d998076c1e873e83a50861833b7dec1a81a690ca452cdab2f2cfcae56330ae5a06582921b6bae6e8f988662099fa456be82f82a426619520a40720358972681806b9a5a73bb06224cb362ce68082b948bb22fc872b801cf61202a9cba72d9a560009aaaeb6ba326439a1a648be76f7fb55225a8022c005efaea85bbea8bba1b2d56afcabe9803bb3f2022b3b2cf88142ac5af82000b54e02880fe048ac0e606b756033b03e21a23c2af9e68683f6e36a83e9ffb75a1aca6678002
def blk (j : Nat) : Nat := (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) block0 (cond (Nat.blt j 2) block1 block2)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) block3 block4) (cond (Nat.blt j 6) block5 block6))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) block7 block8) (cond (Nat.blt j 10) block9 block10)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) block11 block12) (cond (Nat.blt j 14) block13 block14)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) block15 (cond (Nat.blt j 17) block16 block17)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) block18 block19) (cond (Nat.blt j 21) block20 block21))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) block22 block23) (cond (Nat.blt j 25) block24 block25)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) block26 block27) (cond (Nat.blt j 29) block28 block29)))))
end JP

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem certificate_checks :
  CC8.empty (CC8.outer JP.pins JP.blk 30 601 31 0 CC8.start).last = true := by
  decide +kernel

set_option maxHeartbeats 0 in
open CC8 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1.H1 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1.H1]
  intro g hp hno5 _ hno6 hcent hflank hsplit
  by_contra hnj
  have hm5 : NoMono5 g := by
    intro a b c d e ab bc cd de ⟨h1, h2, h3⟩
    apply hno5; refine ⟨{a, b, c, d, e}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans de),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact de), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain5_of ab bc cd de h1 h2 h3) x y z hx hy hz xy yz
  have hm6 : NoMono6 g := by
    intro a b c d e f ab bc cd de ef ⟨h1, h2, h3, h4⟩
    apply hno6; refine ⟨{a, b, c, d, e, f}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de)); exact ab.trans (bc.trans (cd.trans (de.trans ef)))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de); exact bc.trans (cd.trans (de.trans ef))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact cd; exact cd.trans de; exact cd.trans (de.trans ef)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact de; exact de.trans ef),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact ef), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain6_of ab bc cd de ef h1 h2 h3 h4) x y z hx hy hz xy yz
  have hj44 : NoJoined44 g := by
    intro a b c d e f ac cd db ae ef fb ⟨t1, t2, f1, f2⟩
    apply hnj; left
    refine ⟨a, b, {a, e, f, b}, {a, c, d, b}, ac.trans (cd.trans db), by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ae | exact le_of_lt (ae.trans ef) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt ac | exact le_of_lt (ac.trans cd),
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt db | exact le_of_lt (cd.trans db)⟩
    · exact chain4_of ae ef fb f1 f2
    · exact chain4_of ac cd db t1 t2
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ae; exact ae.trans ef; exact ae.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ac; exact ac.trans cd; exact ac.trans (cd.trans db)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans db),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact db), Finset.card_singleton]
  have hj53 : NoJoined53 g := by
    intro a b x d e f ax xb ad de ef fb ⟨t1, f1, f2, f3⟩
    apply hnj; right
    refine ⟨a, b, {a, d, e, f, b}, {a, x, b}, ax.trans xb, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ad | exact le_of_lt (ad.trans de) | exact le_of_lt (ad.trans (de.trans ef)) | exact le_of_lt (ax.trans xb) | exact le_of_lt ax,
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (de.trans (ef.trans fb)) | exact le_of_lt (ax.trans xb) | exact le_of_lt xb⟩
    · exact chain5_of ad de ef fb f1 f2 f3
    · exact chain3_of ax xb t1
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ad; exact ad.trans de; exact ad.trans (de.trans ef); exact ad.trans (de.trans (ef.trans fb))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact de; exact de.trans ef; exact de.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro y (rfl|rfl); exact ax; exact ax.trans xb),
          card_cons (by simp only [Finset.mem_singleton]; rintro y rfl; exact xb), Finset.card_singleton]
  have hw : Witness g := by
    apply from_certificate JP.pins JP.blk 30 601 31 certificate_checks g hp
    intro r hr
    simp only [JP.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact single_sat g _ _ _ _ hcent.1
    · exact single_sat g _ _ _ _ hcent.2.1
    · exact single_sat g _ _ _ _ hcent.2.2.1
    · exact single_sat g _ _ _ _ hcent.2.2.2
    · exact single_sat g _ _ _ _ hflank.1
    · exact single_sat g _ _ _ _ hflank.2
    · exact single_sat g _ _ _ _ hsplit
  rcases hw with h | h | h | h
  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,h1,h2,h3⟩ := h
    exact hm5 a b c d e ab bc cd de ⟨h1,h2,h3⟩
  · obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,h1,h2,h3,h4⟩ := h
    exact hm6 a b c d e f ab bc cd de ef ⟨h1,h2,h3,h4⟩
  · obtain ⟨a,b,c,d,e,f,ac,cd,db,ae,ef,fb,h1,h2,h3,h4⟩ := h
    exact hj44 a b c d e f ac cd db ae ef fb ⟨h1,h2,h3,h4⟩
  · obtain ⟨a,b,x,d,e,f,ax,xb,ad,de,ef,fb,h1,h2,h3,h4⟩ := h
    exact hj53 a b x d e f ax xb ad de ef fb ⟨h1,h2,h3,h4⟩
