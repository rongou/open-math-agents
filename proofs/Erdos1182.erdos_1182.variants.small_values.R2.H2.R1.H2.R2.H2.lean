import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2

/-!
The extension checker adapts jonradoff’s generic proof in pull request 165298
of lefttosolve2/open-math-agents, commit 063a05a2a6bfd5af343b7a5bc7135e0815209407.
The witness encoding and table assembly below are specific to the larger instances.

# Kernel-checked extension certificates for `R(K₃, G) ≤ 2n - 1`

`BBHFinite.covers` (in the R2 reduction) turns lists `A k` of maximal triangle-free graphs into the
Ramsey bound: every triangle-free graph on `N` vertices has the target `G` in its complement. It asks,
for every listed parent `p` on `k` vertices and every subset `s` of its vertices, for one of four
witnesses. The checker below visits the subsets by a depth-first search on the bits of `s`. Two
pruning rules close whole subtrees (a vertex outside `s` with no neighbour in `s`; a non-adjacent pair
with no common neighbour); otherwise a certificate number, read by division, supplies an embedding of
`G` into the determined non-edges, or an isomorphism onto a listed child. Only the final checks are
trusted: the decoders need no proof. Loops use `Nat.rec` and the kernel's primitive operations
(`Nat.beq`, `Nat.blt`, shifts), so that `decide +kernel` stays cheap.
-/

namespace E1182Large

open SimpleGraph

/- ### Primitive Boolean operations -/

/-- Bit `n` of `m`. -/
def tb (m n : ℕ) : Bool := Nat.beq ((m >>> n) % 2) 1

theorem tb_eq (m n : ℕ) : tb m n = m.testBit n := by
  unfold tb
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  by_cases h : m / 2 ^ n % 2 = 1
  · rw [h]; simp
  · have hb : Nat.beq (m / 2 ^ n % 2) 1 = false := by
      cases hb : Nat.beq (m / 2 ^ n % 2) 1
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h
    rw [hb]; simp [h]

/-- Equality of Booleans. -/
def bEq (a b : Bool) : Bool := cond a b (!b)

theorem bEq_iff (a b : Bool) : bEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

/- ### Loops -/

/-- `allBelow p n` is `p 0 && … && p (n - 1)`. -/
noncomputable def allBelow (p : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun m acc => acc && p m) n

theorem allBelow_iff (p : ℕ → Bool) (n : ℕ) : allBelow p n = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => exact ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩
  | succ n ih =>
    show (allBelow p n && p n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      by_cases hkn : k < n
      · exact h1 k hkn
      · have hk' : k = n := by omega
        rw [hk']
        exact h2
    · intro h
      exact ⟨fun k hk => h k (by omega), h n (by omega)⟩

/-- `anyBelow p n`: some `k < n` has `p k`. -/
noncomputable def anyBelow (p : ℕ → Bool) (n : ℕ) : Bool := Nat.rec false (fun m acc => acc || p m) n

theorem anyBelow_iff (p : ℕ → Bool) (n : ℕ) : anyBelow p n = true ↔ ∃ k < n, p k = true := by
  induction n with
  | zero => exact ⟨fun h => Bool.noConfusion h, fun ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    show (anyBelow p n || p n) = true ↔ _
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨k, hk, h⟩ | h)
      · exact ⟨k, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨k, hk, h⟩
      by_cases hkn : k < n
      · exact Or.inl ⟨k, hkn, h⟩
      · have hk' : k = n := by omega
        rw [hk'] at h
        exact Or.inr h

/-- Every element of a list satisfies `p`. -/
noncomputable def allL {α : Type} (p : α → Bool) (l : List α) : Bool :=
  List.rec true (fun a _ acc => p a && acc) l

theorem allL_iff {α : Type} (p : α → Bool) (l : List α) : allL p l = true ↔ ∀ a ∈ l, p a = true := by
  induction l with
  | nil => exact ⟨fun _ a ha => absurd ha (List.not_mem_nil), fun _ => rfl⟩
  | cons x xs ih =>
    show (p x && allL p xs) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h1
      · exact h2 a ha
    · intro h
      exact ⟨h x List.mem_cons_self, fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

/- ### Graph encodings -/

/-- The edge relation of the triangular encoding used by `BBHFinite.covers`. -/
def edgeP (p i j : ℕ) : Prop := i ≠ j ∧ p.testBit (max i j * (max i j - 1) / 2 + min i j) = true

/-- Its Boolean form. -/
def eb (p i j : ℕ) : Bool := !(Nat.beq i j) && tb p (max i j * (max i j - 1) / 2 + min i j)

theorem eb_iff (p i j : ℕ) : eb p i j = true ↔ edgeP p i j := by
  unfold eb edgeP
  rw [tb_eq, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e => ?_, h2⟩
    rw [e] at h1
    simp at h1
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    cases hb : Nat.beq i j
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h1

theorem edgeP_comm (p i j : ℕ) : edgeP p i j ↔ edgeP p j i := by
  unfold edgeP
  rw [max_comm, min_comm]
  exact and_congr ne_comm Iff.rfl

/-- Row `v` of a rows matrix for a graph on `k` vertices. -/
def rowv (M k v : ℕ) : ℕ := (M >>> (v * k)) % 2 ^ k

/-- The rows matrix `M` describes the graph `p` on `k` vertices. -/
noncomputable def rowsOK (p k M : ℕ) : Bool :=
  allBelow (fun v => allBelow (fun u => bEq (tb (rowv M k v) u) (eb p v u)) k) k

theorem rowv_testBit {p k M : ℕ} (hM : rowsOK p k M = true) {v : ℕ} (hv : v < k) (u : ℕ) :
    (rowv M k v).testBit u = (decide (u < k) && eb p v u) := by
  by_cases hu : u < k
  · have h := (allBelow_iff _ _).1 ((allBelow_iff _ _).1 hM v hv) u hu
    rw [bEq_iff, tb_eq] at h
    rw [h]
    simp [hu]
  · unfold rowv
    rw [Nat.testBit_mod_two_pow]
    simp [hu]

theorem rowv_adj {p k M : ℕ} (hM : rowsOK p k M = true) {v u : ℕ} (hv : v < k) :
    (rowv M k v).testBit u = true ↔ u < k ∧ edgeP p v u := by
  rw [rowv_testBit hM hv u, Bool.and_eq_true, decide_eq_true_eq, eb_iff]

theorem testBit_false_of_lt {x i u : ℕ} (hx : x < 2 ^ i) (hu : i ≤ u) : x.testBit u = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hu))

/- ### The extended graph -/

/-- The graph `E` of `BBHFinite.covers`: vertex `0` is new and joined to `s`; old vertex `x` is
`x + 1`; old edges inside `s` are removed. -/
def EP (k p s : ℕ) (i j : Fin (k + 1)) : Prop :=
  if i.val = 0 then j.val ≠ 0 ∧ s.testBit (j.val - 1) = true else if j.val = 0 then s.testBit (i.val - 1) = true
  else edgeP p (i.val - 1) (j.val - 1) ∧ ¬(s.testBit (i.val - 1) = true ∧ s.testBit (j.val - 1) = true)

/-- The four-way condition of `BBHFinite.covers` for one parent and one subset. -/
def Good (n : ℕ) (G : SimpleGraph (Fin n)) (A : ℕ → List ℕ) (k p s : ℕ) : Prop :=
  (∃ v : Fin k, ¬ s.testBit v.val = true ∧ ∀ u : Fin k, s.testBit u.val = true → ¬ edgeP p u.val v.val) ∨
  (∃ x y : Fin (k + 1), x ≠ y ∧ ¬ EP k p s x y ∧ ∀ z, ¬ (EP k p s x z ∧ EP k p s y z)) ∨
  (∃ f : Fin n ↪ Fin (k + 1), ∀ x y, G.Adj x y → ¬ EP k p s (f x) (f y)) ∨
  ∃ b ∈ A (k + 1), ∃ f : Fin (k + 1) ≃ Fin (k + 1), ∀ x y, EP k p s x y ↔ edgeP b (f x).val (f y).val

theorem EP_congr {k p s t : ℕ} (hst : ∀ u < k, s.testBit u = t.testBit u) (x y : Fin (k + 1)) :
    EP k p s x y ↔ EP k p t x y := by
  have hx := x.isLt
  have hy := y.isLt
  unfold EP
  by_cases h0 : x.val = 0
  · simp only [h0, if_true]
    by_cases hy0 : y.val = 0
    · simp [hy0]
    · rw [hst (y.val - 1) (by omega)]
  · simp only [h0, if_false]
    by_cases hy0 : y.val = 0
    · simp only [hy0, if_true]
      rw [hst (x.val - 1) (by omega)]
    · simp only [hy0, if_false]
      rw [hst (x.val - 1) (by omega), hst (y.val - 1) (by omega)]

theorem EP_symm {k p s : ℕ} (x y : Fin (k + 1)) : EP k p s x y ↔ EP k p s y x := by
  unfold EP
  by_cases hx : x.val = 0
  · by_cases hy : y.val = 0
    · rw [if_pos hx, if_pos hy]
      exact ⟨fun h => absurd hy h.1, fun h => absurd hx h.1⟩
    · rw [if_pos hx, if_neg hy, if_pos hx]
      exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
  · by_cases hy : y.val = 0
    · rw [if_neg hx, if_pos hy, if_pos hy]
      exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
    · rw [if_neg hx, if_neg hy, if_neg hy, if_neg hx, edgeP_comm]
      exact and_congr Iff.rfl (not_congr and_comm)

/-- Row `x` of `E` as a bitmask over `0..k`. -/
def Erow (M k acc x : ℕ) : ℕ :=
  cond (Nat.beq x 0) (acc <<< 1)
    (((rowv M k (x - 1) ^^^ cond (tb acc (x - 1)) (rowv M k (x - 1) &&& acc) 0) <<< 1) |||
      cond (tb acc (x - 1)) 1 0)

theorem Erow_testBit {p k M : ℕ} (hM : rowsOK p k M = true) (acc : ℕ) (x y : Fin (k + 1)) :
    (Erow M k acc x.val).testBit y.val = true ↔ EP k p acc x y := by
  have hx := x.isLt
  have hy := y.isLt
  unfold Erow EP
  simp only [tb_eq]
  by_cases h0 : x.val = 0
  · have hb : Nat.beq x.val 0 = true := by rw [h0]; rfl
    rw [hb, cond_true, if_pos h0, Nat.testBit_shiftLeft]
    by_cases hy0 : y.val = 0
    · simp [hy0]
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨_, h⟩; exact ⟨hy0, h⟩
      · rintro ⟨_, h⟩; exact ⟨by omega, h⟩
  · have hb : Nat.beq x.val 0 = false := by
      cases hb : Nat.beq x.val 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h0
    rw [hb, cond_false, if_neg h0]
    by_cases hy0 : y.val = 0
    · rw [if_pos hy0, hy0, Nat.testBit_or, Nat.testBit_shiftLeft]
      cases ha : acc.testBit (x.val - 1) <;> simp
    · rw [if_neg hy0, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hc : (cond (acc.testBit (x.val - 1)) 1 0 : ℕ).testBit y.val = false := by
        cases acc.testBit (x.val - 1)
        · exact Nat.zero_testBit _
        · exact Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow hy0)
      rw [hc, Bool.or_false]
      have he : edgeP p (x.val - 1) (y.val - 1) ↔ (rowv M k (x.val - 1)).testBit (y.val - 1) = true := by
        rw [rowv_adj hM (show x.val - 1 < k by omega)]
        exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
      rw [he]
      have hy1 : y.val ≥ 1 := by omega
      simp only [hy1, decide_true, Bool.true_and, Nat.testBit_xor]
      cases ha : acc.testBit (x.val - 1) <;> cases hr : (rowv M k (x.val - 1)).testBit (y.val - 1) <;>
        cases hb : acc.testBit (y.val - 1) <;> simp [Nat.testBit_and, ha, hr, hb]

/- ### Pruning rules -/

/-- A decided vertex outside `s` whose neighbours are all decided outside `s`. -/
noncomputable def prune1 (M k i acc : ℕ) : Bool :=
  anyBelow (fun v => !tb acc v && Nat.blt (rowv M k v) (2 ^ i) && Nat.beq (rowv M k v &&& acc) 0) i

theorem prune1_sound {p k M i acc : ℕ} (hM : rowsOK p k M = true) (hik : i ≤ k)
    (h : prune1 M k i acc = true) (s : ℕ) (hs : ∀ u < i, s.testBit u = acc.testBit u) :
    ∃ v : Fin k, ¬ s.testBit v.val = true ∧ ∀ u : Fin k, s.testBit u.val = true → ¬ edgeP p u.val v.val := by
  obtain ⟨v, hv, hc⟩ := (anyBelow_iff _ _).1 h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.beq_eq, tb_eq] at hc
  obtain ⟨⟨hacc, hlt⟩, hzero⟩ := hc
  refine ⟨⟨v, by omega⟩, ?_, ?_⟩
  · rw [hs v hv, hacc]
    simp
  · intro u hu he
    have hrow : (rowv M k v).testBit u.val = true := (rowv_adj hM (by omega)).2 ⟨u.isLt, (edgeP_comm _ _ _).1 he⟩
    have hui : u.val < i := by
      by_contra hui
      rw [testBit_false_of_lt hlt (by omega)] at hrow
      exact Bool.noConfusion hrow
    have hand : (rowv M k v &&& acc).testBit u.val = false := by rw [hzero]; simp
    rw [Nat.testBit_and, hrow, Bool.true_and] at hand
    rw [hs u.val hui, hand] at hu
    exact Bool.noConfusion hu

/-- A decided pair, `x` in `s` and `y` outside, not adjacent, whose common neighbours are all
decided inside `s`: they have no common neighbour in `E`. -/
noncomputable def prune2 (M k i acc : ℕ) : Bool :=
  anyBelow (fun x => tb acc x && anyBelow (fun y => !tb acc y && !tb (rowv M k x) y &&
    Nat.blt (rowv M k x &&& rowv M k y) (2 ^ i) &&
    Nat.beq ((rowv M k x &&& rowv M k y) &&& acc) (rowv M k x &&& rowv M k y)) i) i

theorem prune2_sound {p k M i acc : ℕ} (hM : rowsOK p k M = true) (hik : i ≤ k)
    (h : prune2 M k i acc = true) (s : ℕ) (hs : ∀ u < i, s.testBit u = acc.testBit u) :
    ∃ x y : Fin (k + 1), x ≠ y ∧ ¬ EP k p s x y ∧ ∀ z, ¬ (EP k p s x z ∧ EP k p s y z) := by
  obtain ⟨x, hx, hc⟩ := (anyBelow_iff _ _).1 h
  rw [Bool.and_eq_true, tb_eq] at hc
  obtain ⟨hxs, hc⟩ := hc
  obtain ⟨y, hy, hc⟩ := (anyBelow_iff _ _).1 hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.beq_eq, tb_eq] at hc
  obtain ⟨⟨⟨hys, hxy⟩, hlt⟩, hsub⟩ := hc
  have sx : s.testBit x = true := by rw [hs x hx]; exact hxs
  have sy : s.testBit y = false := by rw [hs y hy]; exact hys
  refine ⟨⟨x + 1, by omega⟩, ⟨y + 1, by omega⟩, ?_, ?_, ?_⟩
  · intro he
    have : x = y := by simpa using he
    rw [this] at sx
    rw [sx] at sy
    exact Bool.noConfusion sy
  · unfold EP
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rintro ⟨he, _⟩
    have := (rowv_adj hM (by omega)).2 ⟨by omega, he⟩
    rw [hxy] at this
    exact Bool.noConfusion this
  · intro z
    rintro ⟨h1, h2⟩
    unfold EP at h1 h2
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at h1 h2
    by_cases hz : z.val = 0
    · simp only [hz, if_true] at h2
      rw [sy] at h2
      exact Bool.noConfusion h2
    · simp only [hz, if_false] at h1 h2
      have hzk := z.isLt
      have bx := (rowv_adj hM (by omega)).2 ⟨by omega, h1.1⟩
      have by' := (rowv_adj hM (by omega)).2 ⟨by omega, h2.1⟩
      have hb : (rowv M k x &&& rowv M k y).testBit (z.val - 1) = true := by
        rw [Nat.testBit_and, bx, by']; rfl
      have hzi : z.val - 1 < i := by
        by_contra hzi
        rw [testBit_false_of_lt hlt (by omega)] at hb
        exact Bool.noConfusion hb
      have hacc : acc.testBit (z.val - 1) = true := by
        have := hb
        rw [← hsub, Nat.testBit_and, Bool.and_eq_true] at this
        exact this.2
      exact h1.2 ⟨sx, by rw [hs _ hzi]; exact hacc⟩

/-- Verify one specified obstruction to maximality. The lower five bits give the excluded
vertex; the upper five give the selected vertex, with 31 marking a domination obstruction. -/
def pruneAt (M k i acc w : ℕ) : Bool :=
  let y := w % 32
  let x := w / 32
  Nat.blt y i && !tb acc y &&
    (if x = 31 then Nat.blt (rowv M k y) (2 ^ i) && Nat.beq (rowv M k y &&& acc) 0
     else Nat.blt x i && tb acc x && !tb (rowv M k x) y &&
       Nat.blt (rowv M k x &&& rowv M k y) (2 ^ i) &&
       Nat.beq ((rowv M k x &&& rowv M k y) &&& acc) (rowv M k x &&& rowv M k y))

theorem pruneAt_sound {M k i acc w : ℕ} (h : pruneAt M k i acc w = true) :
    prune1 M k i acc = true ∨ prune2 M k i acc = true := by
  by_cases hx : w / 32 = 31
  · simp only [pruneAt, if_pos hx, Bool.and_eq_true, Nat.blt_eq] at h
    exact Or.inl ((anyBelow_iff _ _).2 ⟨w % 32, h.1.1, by
      simpa only [Bool.and_eq_true, Nat.blt_eq] using And.intro (And.intro h.1.2 h.2.1) h.2.2⟩)
  · simp only [pruneAt, if_neg hx, Bool.and_eq_true, Nat.blt_eq] at h
    apply Or.inr
    apply (anyBelow_iff _ _).2
    refine ⟨w / 32, h.2.1.1.1.1, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨h.2.1.1.1.2, ?_⟩
    apply (anyBelow_iff _ _).2
    refine ⟨w % 32, h.1.1, ?_⟩
    simp only [Bool.and_eq_true, Nat.blt_eq]
    exact ⟨⟨⟨h.1.2, h.2.1.1.2⟩, h.2.1.2⟩, h.2.2⟩

/- ### Packed fields and decoding (the decoders are untrusted: their output is checked) -/

/-- Field `x` (5 bits) of a packed number. -/
def fld (F x : ℕ) : ℕ := (F >>> (5 * x)) % 32

/-- The fields `x, x + 1, …, x + fuel - 1` are pairwise distinct and avoid `seen`. -/
noncomputable def freshAux (F fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => true)
    (fun _ rec x seen => !tb seen (fld F x) && rec (x + 1) (seen ||| 2 ^ fld F x)) fuel

theorem freshAux_sound (F : ℕ) : ∀ fuel x seen, freshAux F fuel x seen = true →
    (∀ a, x ≤ a → a < x + fuel → seen.testBit (fld F a) = false) ∧
    (∀ a b, x ≤ a → a < b → b < x + fuel → fld F a ≠ fld F b) := by
  intro fuel
  induction fuel with
  | zero => intro x seen _; exact ⟨fun a h1 h2 => by omega, fun a b h1 h2 h3 => by omega⟩
  | succ fuel ih =>
    intro x seen h
    change (!tb seen (fld F x) && freshAux F fuel (x + 1) (seen ||| 2 ^ fld F x)) = true at h
    rw [Bool.and_eq_true, Bool.not_eq_true', tb_eq] at h
    obtain ⟨h0, h1⟩ := h
    obtain ⟨ihs, ihd⟩ := ih (x + 1) _ h1
    have rest : ∀ a, x + 1 ≤ a → a < x + 1 + fuel →
        seen.testBit (fld F a) = false ∧ fld F a ≠ fld F x := by
      intro a ha1 ha2
      have h2 := ihs a ha1 ha2
      rw [Nat.testBit_or, Nat.testBit_two_pow] at h2
      have hs1 : seen.testBit (fld F a) = false := by
        cases hh : seen.testBit (fld F a)
        · rfl
        · rw [hh, Bool.true_or] at h2; exact absurd h2 (by decide)
      have hs2 : fld F a ≠ fld F x := by
        intro e
        rw [e] at h2
        simp at h2
      exact ⟨hs1, hs2⟩
    refine ⟨fun a ha1 ha2 => ?_, fun a b ha hab hb => ?_⟩
    · rcases Nat.eq_or_lt_of_le ha1 with rfl | ha1
      · exact h0
      · exact (rest a (by omega) (by omega)).1
    · rcases Nat.eq_or_lt_of_le ha with rfl | ha
      · exact fun e => (rest b (by omega) (by omega)).2 e.symm
      · exact ihd a b (by omega) hab (by omega)

/- ### Embeddings into determined non-edges -/

/-- Target adjacency read from its mask (set bits are non-edges). -/
def gadj (mG n a b : ℕ) : Bool := !(mG.testBit (min a b * n + max a b))

/-- The pair `X, Y` of `E` is a non-edge for every subset that agrees with `acc` below `i`. -/
def detNon (M k i acc X Y : ℕ) : Bool :=
  cond (Nat.beq X 0) (!Nat.beq Y 0 && Nat.blt (Y - 1) i && !tb acc (Y - 1))
    (cond (Nat.beq Y 0) (Nat.blt (X - 1) i && !tb acc (X - 1))
      (!tb (rowv M k (X - 1)) (Y - 1) ||
        (Nat.blt (X - 1) i && Nat.blt (Y - 1) i && tb acc (X - 1) && tb acc (Y - 1))))

theorem beq_zero_false {x : ℕ} (h : x ≠ 0) : Nat.beq x 0 = false := by
  cases hb : Nat.beq x 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem detNon_sound {p k M i acc : ℕ} (hM : rowsOK p k M = true) (s : ℕ)
    (hs : ∀ u < i, s.testBit u = acc.testBit u) (X Y : Fin (k + 1))
    (h : detNon M k i acc X.val Y.val = true) : ¬ EP k p s X Y := by
  have hX := X.isLt
  have hY := Y.isLt
  unfold detNon at h
  unfold EP
  by_cases h0 : X.val = 0
  · rw [h0] at h
    simp only [show Nat.beq 0 0 = true from rfl, cond_true, Bool.and_eq_true, Bool.not_eq_true',
      Nat.blt_eq, tb_eq] at h
    rw [if_pos h0]
    rintro ⟨_, hb⟩
    rw [hs _ h.1.2, h.2] at hb
    exact Bool.noConfusion hb
  · rw [beq_zero_false h0, cond_false] at h
    rw [if_neg h0]
    by_cases hy0 : Y.val = 0
    · rw [hy0] at h
      simp only [show Nat.beq 0 0 = true from rfl, cond_true, Bool.and_eq_true, Bool.not_eq_true',
        Nat.blt_eq, tb_eq] at h
      rw [if_pos hy0, hs _ h.1, h.2]
      simp
    · rw [beq_zero_false hy0, cond_false] at h
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, Nat.blt_eq, tb_eq] at h
      rw [if_neg hy0]
      rintro ⟨he, hn⟩
      rcases h with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      · have := (rowv_adj hM (by omega)).2 ⟨by omega, he⟩
        rw [h] at this
        exact Bool.noConfusion this
      · exact hn ⟨by rw [hs _ h1]; exact h3, by rw [hs _ h2]; exact h4⟩

theorem fin_min_val {n : ℕ} (x y : Fin n) : (min x y).val = min x.val y.val := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (Fin.le_iff_val_le_val.mp h)]
  · rw [min_eq_right h, min_eq_right (Fin.le_iff_val_le_val.mp h)]

theorem fin_max_val {n : ℕ} (x y : Fin n) : (max x y).val = max x.val y.val := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Fin.le_iff_val_le_val.mp h)]
  · rw [max_eq_left h, max_eq_left (Fin.le_iff_val_le_val.mp h)]

/-- The target of the reduction: `i ~ j` unless the bit of the pair is set in the mask. -/
def gr (mG n : ℕ) : SimpleGraph (Fin n) where
  Adj := fun i j => i ≠ j ∧ mG.testBit ((min i j).val * n + (max i j).val) = false
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
  loopless := ⟨by simp⟩

/-- The edge list `ge` contains every edge `a < b` of the target. -/
def edgesListed (mG n : ℕ) (ge : List (ℕ × ℕ)) : Prop :=
  ∀ a b, a < b → b < n → gadj mG n a b = true → (a, b) ∈ ge

/-- Membership of a pair, with primitive comparisons. -/
noncomputable def memPair (a b : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  List.rec false (fun q _ acc => (Nat.beq q.1 a && Nat.beq q.2 b) || acc) l

theorem memPair_sound (a b : ℕ) (l : List (ℕ × ℕ)) : memPair a b l = true → (a, b) ∈ l := by
  induction l with
  | nil => intro h; exact Bool.noConfusion h
  | cons q qs ih =>
    intro h
    change ((Nat.beq q.1 a && Nat.beq q.2 b) || memPair a b qs) = true at h
    rw [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact List.mem_cons.mpr (Or.inl (Prod.ext h1.symm h2.symm))
    · exact List.mem_cons_of_mem _ (ih h)

/-- Checked once per target: the edge list is complete. -/
noncomputable def edgesOK (mG n : ℕ) (ge : List (ℕ × ℕ)) : Bool :=
  allBelow (fun b => allBelow (fun a => !gadj mG n a b || memPair a b ge) b) n

theorem edgesOK_sound {mG n : ℕ} {ge : List (ℕ × ℕ)} (h : edgesOK mG n ge = true) : edgesListed mG n ge := by
  intro a b hab hb hg
  have := (allBelow_iff _ _).1 ((allBelow_iff _ _).1 h b hb) a hab
  rw [hg, Bool.not_true, Bool.false_or] at this
  exact memPair_sound a b ge this

/-- The packed map is injective into `0..k` and sends every listed target edge to a determined non-edge. -/
noncomputable def embOK (n k M i acc F : ℕ) (ge : List (ℕ × ℕ)) : Bool :=
  allBelow (fun a => Nat.blt (fld F a) (k + 1)) n && freshAux F n 0 0 &&
  allL (fun q => detNon M k i acc (fld F q.1) (fld F q.2)) ge

theorem embOK_sound {p k M i acc n mG F : ℕ} {ge : List (ℕ × ℕ)} (hge : edgesListed mG n ge)
    (hM : rowsOK p k M = true) (h : embOK n k M i acc F ge = true) (s : ℕ)
    (hs : ∀ u < i, s.testBit u = acc.testBit u) :
    ∃ f : Fin n ↪ Fin (k + 1), ∀ x y, (gr mG n).Adj x y → ¬ EP k p s (f x) (f y) := by
  unfold embOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, allBelow_iff, allL_iff] at h
  obtain ⟨⟨hle, hfresh⟩, hedge⟩ := h
  have dist := (freshAux_sound F n 0 0 hfresh).2
  let f : Fin n → Fin (k + 1) := fun a => ⟨fld F a.val, by have := hle a.val a.isLt; simpa using this⟩
  have inj : Function.Injective f := by
    intro a b hab
    have hv : fld F a.val = fld F b.val := congrArg Fin.val hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact dist a.val b.val (Nat.zero_le _) h (by omega) hv
    · exact dist b.val a.val (Nat.zero_le _) h (by omega) hv.symm
  have edge : ∀ x y : Fin n, x < y → (gr mG n).Adj x y → ¬ EP k p s (f x) (f y) := by
    intro x y hxy hadj
    have hg : gadj mG n x.val y.val = true := by
      unfold gadj
      have := hadj.2
      rw [fin_min_val, fin_max_val] at this
      rw [this]; rfl
    exact detNon_sound hM s hs (f x) (f y) (hedge (x.val, y.val) (hge x.val y.val hxy y.isLt hg))
  refine ⟨⟨f, inj⟩, fun x y hxy => ?_⟩
  rcases lt_or_gt_of_ne hxy.1 with h | h
  · exact edge x y h hxy
  · rw [EP_symm]
    exact edge y x h hxy.symm

/- ### Isomorphisms to listed children -/

/-- The image of the row `r` under the packed map `P`, over positions below `m`. -/
noncomputable def permRow (P r m : ℕ) : ℕ :=
  Nat.rec 0 (fun y acc => acc ||| cond (tb r y) (2 ^ fld P y) 0) m

theorem permRow_testBit (P r t : ℕ) : ∀ m, (permRow P r m).testBit t = true ↔
    ∃ y < m, r.testBit y = true ∧ fld P y = t := by
  intro m
  induction m with
  | zero => exact ⟨fun h => by simp [permRow] at h, fun ⟨y, hy, _⟩ => absurd hy (Nat.not_lt_zero y)⟩
  | succ m ih =>
    change (permRow P r m ||| cond (tb r m) (2 ^ fld P m) 0).testBit t = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, tb_eq]
    constructor
    · rintro (⟨y, hy, h⟩ | h)
      · exact ⟨y, by omega, h⟩
      · cases hr : r.testBit m
        · rw [hr] at h; simp at h
        · rw [hr, cond_true, Nat.testBit_two_pow] at h
          exact ⟨m, by omega, hr, of_decide_eq_true h⟩
    · rintro ⟨y, hy, hr, hf⟩
      by_cases hym : y < m
      · exact Or.inl ⟨y, hym, hr, hf⟩
      · have : y = m := by omega
        subst this
        right
        rw [hr, cond_true, Nat.testBit_two_pow, hf]
        simp

/-- The decoded permutation maps `E` onto the child with rows matrix `MB`. -/
noncomputable def isoOK (M k acc MB c : ℕ) : Bool :=
  allBelow (fun x => Nat.blt (fld c x) (k + 1)) (k + 1) &&
  freshAux c (k + 1) 0 0 &&
  allBelow (fun x => Nat.beq (permRow c (Erow M k acc x) (k + 1))
    (rowv MB (k + 1) (fld c x))) (k + 1)

theorem isoOK_sound {p k M acc b MB c : ℕ} (hM : rowsOK p k M = true) (hB : rowsOK b (k + 1) MB = true)
    (h : isoOK M k acc MB c = true) (s : ℕ) (hs : ∀ u < k, s.testBit u = acc.testBit u) :
    ∃ f : Fin (k + 1) ≃ Fin (k + 1), ∀ x y, EP k p s x y ↔ edgeP b (f x).val (f y).val := by
  unfold isoOK at h
  set P := c
  rw [Bool.and_eq_true, Bool.and_eq_true, allBelow_iff, allBelow_iff] at h
  obtain ⟨⟨hle, hfresh⟩, hrow⟩ := h
  have dist := (freshAux_sound P (k + 1) 0 0 hfresh).2
  let f : Fin (k + 1) → Fin (k + 1) := fun a => ⟨fld P a.val, by have := hle a.val a.isLt; simpa using this⟩
  have inj : Function.Injective f := by
    intro a b hab
    have hv : fld P a.val = fld P b.val := congrArg Fin.val hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact dist a.val b.val (Nat.zero_le _) h (by omega) hv
    · exact dist b.val a.val (Nat.zero_le _) h (by omega) hv.symm
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun x y => ?_⟩
  show EP k p s x y ↔ edgeP b (fld P x.val) (fld P y.val)
  have hr := hrow x.val x.isLt
  rw [Nat.beq_eq] at hr
  have hy' : fld P y.val < k + 1 := (f y).isLt
  rw [EP_congr hs x y, ← Erow_testBit hM acc x y, ← eb_iff,
    show eb b (fld P x.val) (fld P y.val) = (rowv MB (k + 1) (fld P x.val)).testBit (fld P y.val) by
      rw [rowv_testBit hB (f x).isLt, decide_eq_true hy', Bool.true_and],
    ← hr, permRow_testBit]
  constructor
  · intro hb
    exact ⟨y.val, y.isLt, hb, rfl⟩
  · rintro ⟨z, hz, hb, hzf⟩
    have : (⟨z, hz⟩ : Fin (k + 1)) = y := inj (Fin.ext hzf)
    rw [← this]
    exact hb

/- ### The search -/

/-- One node of the depth-first search over the bits of `s`: node `(i, acc)` stands for every subset
that agrees with `acc` below `i`. A ternary flag read from the certificate says: `0` a pruning rule
closes the node, `1` an embedding closes it, `2` branch (at a leaf: an isomorphism onto a listed
child). Returns the unread part of the certificate. -/
noncomputable def dfsStep (n k M : ℕ) (ge : List (ℕ × ℕ)) (nxt : List (ℕ × ℕ))
    (rec : ℕ → ℕ → ℕ → Option ℕ) (i acc X : ℕ) : Option ℕ :=
  cond (Nat.beq (X % 3) 0)
    (cond (pruneAt M k i acc ((X / 3) % 1024)) (some (X / 3 / 1024)) none)
    (cond (Nat.beq (X % 3) 1)
      (cond (embOK n k M i acc ((X / 3) % (32 ^ n)) ge)
        (some ((X / 3) / (32 ^ n))) none)
      (cond (Nat.beq i k)
        (cond (Nat.blt ((X / 3) % nxt.length) nxt.length &&
            isoOK M k acc (nxt.getD ((X / 3) % nxt.length) (0, 0)).2
              (((X / 3) / nxt.length) % (32 ^ (k + 1))))
          (some (((X / 3) / nxt.length) / (32 ^ (k + 1)))) none)
        (match rec (i + 1) (acc ||| 2 ^ i) (X / 3) with
          | none => none
          | some Y => rec (i + 1) acc Y)))

/-- The search with `fuel` levels. -/
noncomputable def dfs (n k M : ℕ) (ge : List (ℕ × ℕ)) (nxt : List (ℕ × ℕ)) (fuel : ℕ) :
    ℕ → ℕ → ℕ → Option ℕ :=
  Nat.rec (fun _ _ _ => none) (fun _ rec => dfsStep n k M ge nxt rec) fuel

theorem dfs_sound {n mG k p M : ℕ} {ge : List (ℕ × ℕ)} (hge : edgesListed mG n ge)
    {nxt : List (ℕ × ℕ)} {A : ℕ → List ℕ} (hM : rowsOK p k M = true)
    (hnxt : ∀ q ∈ nxt, rowsOK q.1 (k + 1) q.2 = true) (hA : A (k + 1) = nxt.map Prod.fst) :
    ∀ fuel i acc X Y, dfs n k M ge nxt fuel i acc X = some Y → i ≤ k →
      (∀ u, i ≤ u → acc.testBit u = false) →
      ∀ s, (∀ u < i, s.testBit u = acc.testBit u) → Good n (gr mG n) A k p s := by
  intro fuel
  induction fuel with
  | zero =>
    intro i acc X Y h
    change (none : Option ℕ) = some Y at h
    cases h
  | succ fuel ih =>
    intro i acc X Y h hik hacc s hs
    change dfsStep n k M ge nxt (dfs n k M ge nxt fuel) i acc X = some Y at h
    unfold dfsStep at h
    cases f0 : Nat.beq (X % 3) 0
    · rw [f0, cond_false] at h
      cases f1 : Nat.beq (X % 3) 1
      · rw [f1, cond_false] at h
        cases hl : Nat.beq i k
        · rw [hl, cond_false] at h
          have hik' : i < k := by
            have : i ≠ k := fun e => by rw [e] at hl; simp at hl
            omega
          cases h1 : dfs n k M ge nxt fuel (i + 1) (acc ||| 2 ^ i) (X / 3) with
          | none => rw [h1] at h; simp at h
          | some Z =>
            rw [h1] at h
            by_cases hsi : s.testBit i = true
            · refine ih (i + 1) (acc ||| 2 ^ i) (X / 3) Z h1 hik' ?_ s ?_
              · intro u hu
                rw [Nat.testBit_or, hacc u (by omega), Nat.testBit_two_pow]
                simp
                omega
              · intro u hu
                rw [Nat.testBit_or, Nat.testBit_two_pow]
                by_cases hui : u = i
                · subst hui; simp [hsi]
                · rw [hs u (by omega)]
                  simp
                  omega
            · refine ih (i + 1) acc Z Y h hik' (fun u hu => hacc u (by omega)) s ?_
              intro u hu
              by_cases hui : u = i
              · subst hui
                rw [hacc u le_rfl]
                simpa using hsi
              · exact hs u (by omega)
        · rw [hl, cond_true] at h
          have hik' : i = k := Nat.eq_of_beq_eq_true hl
          subst hik'
          cases hc : (Nat.blt ((X / 3) % nxt.length) nxt.length &&
              isoOK M i acc (nxt.getD ((X / 3) % nxt.length) (0, 0)).2
                (((X / 3) / nxt.length) % (32 ^ (i + 1))))
          · rw [hc, cond_false] at h; simp at h
          · rw [Bool.and_eq_true, Nat.blt_eq] at hc
            obtain ⟨hlt, hiso⟩ := hc
            set q := nxt.getD ((X / 3) % nxt.length) (0, 0) with hq
            have qmem : q ∈ nxt := by
              rw [hq, List.getD_eq_getElem _ _ hlt]
              exact List.getElem_mem hlt
            obtain ⟨f, hf'⟩ := isoOK_sound hM (hnxt q qmem) hiso s hs
            refine Or.inr (Or.inr (Or.inr ⟨q.1, ?_, f, hf'⟩))
            rw [hA]
            exact List.mem_map.mpr ⟨q, qmem, rfl⟩
      · rw [f1, cond_true] at h
        cases he : embOK n k M i acc ((X / 3) % (32 ^ n)) ge
        · rw [he, cond_false] at h; simp at h
        · exact Or.inr (Or.inr (Or.inl (embOK_sound hge hM he s hs)))
    · rw [f0, cond_true] at h
      cases hp : pruneAt M k i acc ((X / 3) % 1024)
      · rw [hp, cond_false] at h; simp at h
      · rcases pruneAt_sound hp with hp | hp
        · exact Or.inl (prune1_sound hM hik hp s hs)
        · exact Or.inr (Or.inl (prune2_sound hM hik hp s hs))


/-- One parent, its children and one certificate for each fixed low-order prefix. -/
noncomputable def checkedParent (n k : ℕ) (ge : List (ℕ × ℕ)) (p : ℕ × ℕ)
    (next : List (ℕ × ℕ)) (d : ℕ) (xs : List ℕ) : Bool :=
  rowsOK p.1 k p.2 && Nat.ble d k &&
    allBelow (fun t => (dfs n k p.2 ge next (k + 1) d t (xs.getD t 0)).isSome) (2 ^ d)

def parentCovered (n k : ℕ) (ge : List (ℕ × ℕ)) (next : List (ℕ × ℕ)) (p : ℕ × ℕ) : Prop :=
  ∃ d xs, checkedParent n k ge p next d xs = true

theorem universal {n mG N : ℕ} (ge : List (ℕ × ℕ)) (L : ℕ → List (ℕ × ℕ))
    (hge : edgesOK mG n ge = true) (h0 : L 0 = [(0, 0)]) (hN : L N = [])
    (checked : ∀ k < N, ∀ q ∈ L k, parentCovered n k ge (L (k + 1)) q) :
    ∀ H : SimpleGraph (Fin N), H.CliqueFree 3 → gr mG n ⊑ Hᶜ := by
  have hr : ∀ k ≤ N, ∀ q ∈ L k, rowsOK q.1 k q.2 = true := by
    intro k hk q hq
    rcases lt_or_eq_of_le hk with hk | rfl
    · obtain ⟨d,xs,h⟩ := checked k hk q hq
      simp only [checkedParent, Bool.and_eq_true] at h
      exact h.1.1
    · rw [hN] at hq; simp at hq
  let A := fun k => (L k).map Prod.fst
  apply BBHFinite.covers (gr mG n) N
  refine ⟨A, ?_, ?_, ?_⟩
  · show 0 ∈ (L 0).map Prod.fst
    rw [h0]; simp
  · show (L N).map Prod.fst = []
    rw [hN]; rfl
  · intro k hk p hp s
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨d,xs,h⟩ := checked k hk q hq
    simp only [checkedParent, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨hrow,hdk⟩,hf⟩ := h
    have ht := (allBelow_iff _ _).1 hf (s.val % 2 ^ d) (Nat.mod_lt _ (Nat.two_pow_pos _))
    obtain ⟨Y,hY⟩ := Option.isSome_iff_exists.mp ht
    exact dfs_sound (A := A) (edgesOK_sound hge) hrow (fun z hz => hr (k+1) hk z hz)
      rfl (k+1) d _ _ Y hY hdk
      (fun u hu => by rw [Nat.testBit_mod_two_pow]; simp [show ¬ u < d by omega]) s.val
      (fun u hu => by rw [Nat.testBit_mod_two_pow]; simp [hu])

end E1182Large

/-! A Boolean subcube represents every neighborhood that includes one bit set
and avoids another. Its complete truth table is built by doubling a bit vector
once per vertex. Every embedding and obstruction therefore needs just one
graph check across all its neighborhoods. -/

namespace Erdos1182Cubes
open E1182Large SimpleGraph

def cube (pos neg : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let prior := cube pos neg k
    (if pos.testBit k then 0 else prior % (2 ^ (2 ^ k))) |||
      (if neg.testBit k then 0 else prior <<< (2 ^ k))

def Fits (k pos neg s : ℕ) : Prop :=
  (∀ v < k, pos.testBit v = true → s.testBit v = true) ∧
    (∀ v < k, neg.testBit v = true → s.testBit v = false)

theorem cube_sound (pos neg : ℕ) : ∀ k s, s < 2 ^ k →
    (cube pos neg k).testBit s = true → Fits k pos neg s := by
  intro k
  induction k with
  | zero => intro s _ _; simp [Fits]
  | succ k ih =>
    intro s hs h
    rw [cube, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · cases hp : pos.testBit k <;> simp [hp, Nat.testBit_mod_two_pow] at h
      obtain ⟨hs0,hold⟩ := h
      obtain ⟨hl,hr⟩ := ih s hs0 hold
      constructor
      · intro v hv hpos
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
        · exact hl _ hv hpos
        · simp_all
      · intro v hv hneg
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
        · exact hr _ hv hneg
        · exact Nat.testBit_lt_two_pow hs0
    · cases hn : neg.testBit k <;> simp [hn, Nat.testBit_shiftLeft] at h
      obtain ⟨hk,hold⟩ := h
      have lt : s - 2 ^ k < 2 ^ k := by rw [pow_succ] at hs; omega
      obtain ⟨hl,hr⟩ := ih _ lt hold
      have eq : s = 2 ^ k + (s - 2 ^ k) := by omega
      constructor
      · intro v hv hpos
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
        · rw [eq, Nat.testBit_two_pow_add_gt hv]; exact hl _ hv hpos
        · exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hk (by simpa using hs)
      · intro v hv hneg
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
        · rw [eq, Nat.testBit_two_pow_add_gt hv]; exact hr _ hv hneg
        · simp_all

def detCube (M k pos neg X Y : ℕ) : Bool :=
  if X = 0 then Y != 0 && tb neg (Y-1)
  else if Y = 0 then tb neg (X-1)
  else !tb (rowv M k (X-1)) (Y-1) || (tb pos (X-1) && tb pos (Y-1))

theorem detCube_sound {p k M pos neg s : ℕ} (hM : rowsOK p k M = true)
    (hf : Fits k pos neg s) (X Y : Fin (k+1))
    (h : detCube M k pos neg X.val Y.val = true) : ¬ EP k p s X Y := by
  have hx := X.isLt
  have hy := Y.isLt
  unfold detCube at h
  unfold EP
  by_cases h0 : X.val = 0
  · rw [if_pos h0] at h ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, tb_eq] at h
    rintro ⟨_,hs⟩
    have := hf.2 _ (by omega) h.2
    simp_all
  · rw [if_neg h0] at h ⊢
    by_cases hy0 : Y.val = 0
    · rw [if_pos hy0] at h ⊢
      rw [tb_eq] at h
      rw [hf.2 _ (by omega) h]
      decide
    · rw [if_neg hy0] at h ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', tb_eq] at h
      rintro ⟨he,hn⟩
      rcases h with he0 | ⟨h1,h2⟩
      · have := (rowv_adj hM (by omega)).2 ⟨by omega, he⟩
        simp_all
      · exact hn ⟨hf.1 _ (by omega) h1, hf.1 _ (by omega) h2⟩

noncomputable def embedOK (n k M pos neg F : ℕ) (ge : List (ℕ × ℕ)) : Bool :=
  allBelow (fun a => Nat.blt (fld F a) (k+1)) n && freshAux F n 0 0 &&
    allL (fun q => detCube M k pos neg (fld F q.1) (fld F q.2)) ge

theorem embedOK_sound {p k M pos neg n mG F : ℕ} {ge : List (ℕ × ℕ)} (hge : edgesListed mG n ge)
    (hM : rowsOK p k M = true) (h : embedOK n k M pos neg F ge = true) (s : ℕ)
    (hs : Fits k pos neg s) :
    ∃ f : Fin n ↪ Fin (k + 1), ∀ x y, (gr mG n).Adj x y → ¬ EP k p s (f x) (f y) := by
  unfold embedOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, allBelow_iff, allL_iff] at h
  obtain ⟨⟨hle, hfresh⟩, hedge⟩ := h
  have dist := (freshAux_sound F n 0 0 hfresh).2
  let f : Fin n → Fin (k + 1) := fun a => ⟨fld F a.val, by have := hle a.val a.isLt; simpa using this⟩
  have inj : Function.Injective f := by
    intro a b hab
    have hv : fld F a.val = fld F b.val := congrArg Fin.val hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact dist a.val b.val (Nat.zero_le _) h (by omega) hv
    · exact dist b.val a.val (Nat.zero_le _) h (by omega) hv.symm
  have edge : ∀ x y : Fin n, x < y → (gr mG n).Adj x y → ¬ EP k p s (f x) (f y) := by
    intro x y hxy hadj
    have hg : gadj mG n x.val y.val = true := by
      unfold gadj
      have := hadj.2
      rw [fin_min_val, fin_max_val] at this
      rw [this]; rfl
    exact detCube_sound hM hs (f x) (f y) (hedge (x.val, y.val) (hge x.val y.val hxy y.isLt hg))
  refine ⟨⟨f, inj⟩, fun x y hxy => ?_⟩
  rcases lt_or_gt_of_ne hxy.1 with h | h
  · exact edge x y h hxy
  · rw [EP_symm]
    exact edge y x h hxy.symm


theorem dominated_sound {p k M s y : ℕ} (hM : rowsOK p k M = true) (hy : y < k)
    (hf : Fits k 0 ((2^y) ||| rowv M k y) s) :
    ∃ v : Fin k, ¬s.testBit v.val = true ∧ ∀ u : Fin k, s.testBit u.val = true → ¬edgeP p u.val v.val := by
  refine ⟨⟨y,hy⟩, ?_, ?_⟩
  · have := hf.2 y hy (by simp [Nat.testBit_or])
    simpa using this
  · intro u hu hadj
    have hr := (rowv_adj hM hy).2 ⟨u.isLt,(edgeP_comm _ _ _).1 hadj⟩
    have hzero := hf.2 _ u.isLt (by simp [Nat.testBit_or, hr])
    rw [hzero] at hu
    exact Bool.noConfusion hu

theorem separated_sound {p k M s x y : ℕ} (hM : rowsOK p k M = true)
    (hx : x < k) (hy : y < k) (hne : tb (rowv M k x) y = false)
    (hf : Fits k ((2^x) ||| (rowv M k x &&& rowv M k y)) (2^y) s) :
    ∃ a b, a ≠ b ∧ ¬EP k p s a b ∧ ∀ z, ¬(EP k p s a z ∧ EP k p s b z) := by
  have hp : prune2 M k k s = true := by
    apply (anyBelow_iff _ _).2
    refine ⟨x,hx,?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, (anyBelow_iff _ _).2 ⟨y,hy,?_⟩⟩
    · rw [tb_eq]; exact hf.1 x hx (by simp [Nat.testBit_or])
    · simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.beq_eq, hne,
        and_true, tb_eq]
      have hr : rowv M k x < 2^k := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hlt : (rowv M k x &&& rowv M k y) < 2^k := lt_of_le_of_lt Nat.and_le_left hr
      refine ⟨⟨hf.2 y hy (by simp), hlt⟩, ?_⟩
      apply Nat.eq_of_testBit_eq
      intro v
      rw [Nat.testBit_and]
      cases hv : (rowv M k x &&& rowv M k y).testBit v with
      | false => simp
      | true =>
        have hvk : v < k := by
          by_contra h; rw [testBit_false_of_lt hlt (by omega)] at hv; contradiction
        simp [hf.1 v hvk (by simp [Nat.testBit_or,hv])]
  exact prune2_sound hM le_rfl hp s (fun _ _ => rfl)


inductive Witness where
  | dominated (y : ℕ)
  | separated (x y : ℕ)
  | embedding (pos neg F : ℕ)
  | child (s j F : ℕ)

noncomputable def support (n k M : ℕ) (ge next : List (ℕ × ℕ)) : Witness → ℕ
  | .dominated y =>
    if y < k then cube 0 (2^y ||| rowv M k y) k else 0
  | .separated x y =>
    if x < k ∧ y < k ∧ tb (rowv M k x) y = false then
      cube (2^x ||| (rowv M k x &&& rowv M k y)) (2^y) k else 0
  | .embedding pos neg F =>
    if embedOK n k M pos neg F ge then cube pos neg k else 0
  | .child s j F =>
    if j < next.length ∧ isoOK M k s (next.getD j (0,0)).2 F = true then 2^s else 0

theorem support_sound {n mG k p M s : ℕ} {ge next : List (ℕ × ℕ)} {A : ℕ → List ℕ}
    (hs : s < 2^k) (hM : rowsOK p k M = true) (hge : edgesListed mG n ge)
    (hn : ∀ q ∈ next, rowsOK q.1 (k+1) q.2 = true) (hA : A (k+1) = next.map Prod.fst)
    (w : Witness) (hw : (support n k M ge next w).testBit s = true) :
    Good n (gr mG n) A k p s := by
  cases w with
  | dominated y =>
    simp only [support] at hw
    split at hw
    next hy => exact Or.inl (dominated_sound hM hy (cube_sound _ _ _ _ hs hw))
    next => simp at hw
  | separated x y =>
    simp only [support] at hw
    split at hw
    next h => exact Or.inr (Or.inl (separated_sound hM h.1 h.2.1 h.2.2 (cube_sound _ _ _ _ hs hw)))
    next => simp at hw
  | embedding pos neg F =>
    simp only [support] at hw
    split at hw
    next h => exact Or.inr (Or.inr (Or.inl (embedOK_sound hge hM h s (cube_sound _ _ _ _ hs hw))))
    next => simp at hw
  | child r j F =>
    simp only [support] at hw
    split at hw
    next h =>
      simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hw
      subst r
      have hm : next.getD j (0,0) ∈ next := by
        rw [List.getD_eq_getElem _ _ h.1]; exact List.getElem_mem _
      obtain ⟨f,he⟩ := isoOK_sound hM (hn _ hm) h.2 s (fun _ _ => rfl)
      refine Or.inr (Or.inr (Or.inr ⟨_, ?_, f, he⟩))
      rw [hA]; exact List.mem_map.mpr ⟨_,hm,rfl⟩
    next => simp at hw

noncomputable def covered (n k M : ℕ) (ge next : List (ℕ × ℕ)) : List Witness → ℕ
  | [] => 0
  | w :: ws => support n k M ge next w ||| covered n k M ge next ws

theorem covered_sound {n mG k p M s : ℕ} {ge next : List (ℕ × ℕ)} {A : ℕ → List ℕ}
    (hs : s < 2^k) (hM : rowsOK p k M = true) (hge : edgesListed mG n ge)
    (hn : ∀ q ∈ next, rowsOK q.1 (k+1) q.2 = true) (hA : A (k+1) = next.map Prod.fst)
    (ws : List Witness) (h : (covered n k M ge next ws).testBit s = true) :
    Good n (gr mG n) A k p s := by
  induction ws with
  | nil => simp [covered] at h
  | cons w ws ih =>
    rw [covered, Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (support_sound hs hM hge hn hA w) ih

def certified (n k : ℕ) (ge next : List (ℕ × ℕ)) (p : ℕ × ℕ) : Prop :=
  rowsOK p.1 k p.2 = true ∧ ∃ ws, covered n k p.2 ge next ws = 2^(2^k)-1

theorem universal {n mG N : ℕ} (ge : List (ℕ × ℕ)) (L : ℕ → List (ℕ × ℕ))
    (hge : edgesOK mG n ge = true) (h0 : L 0 = [(0,0)]) (hN : L N = [])
    (hcert : ∀ k < N, ∀ q ∈ L k, certified n k ge (L (k+1)) q) :
    ∀ H : SimpleGraph (Fin N), H.CliqueFree 3 → gr mG n ⊑ Hᶜ := by
  let A := fun k => (L k).map Prod.fst
  apply BBHFinite.covers (gr mG n) N
  refine ⟨A, ?_, ?_, ?_⟩
  · show 0 ∈ (L 0).map Prod.fst
    rw [h0]; simp
  · show (L N).map Prod.fst = []
    rw [hN]; rfl
  · intro k hk p hp s
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hrow, ws, eq⟩ := hcert k hk q hq
    apply covered_sound s.isLt hrow (edgesOK_sound hge) (A := A) (next := L (k+1)) _ rfl ws
    · rw [eq, Nat.testBit_two_pow_sub_one]; exact decide_eq_true s.isLt
    · intro a ha
      rcases lt_or_eq_of_le (show k + 1 ≤ N by omega) with lt | eq
      · exact (hcert _ lt a ha).1
      · rw [eq,hN] at ha; simp at ha

end Erdos1182Cubes

/-! Swapping two interchangeable old vertices transports all four extension witnesses.
Requiring the larger numbered vertex to be selected only after the smaller numbered
one removes symmetric neighborhoods by strong induction on their integer codes. -/

namespace Erdos1182Twins
open E1182Large Erdos1182Cubes SimpleGraph

theorem transport {n k p s t : ℕ} {G : SimpleGraph (Fin n)} {A : ℕ → List ℕ}
    (e : Fin k ≃ Fin k) (hs : ∀ v, t.testBit (e v).val = s.testBit v.val)
    (he : ∀ u v, edgeP p u.val v.val ↔ edgeP p (e u).val (e v).val) :
    Good n G A k p s → Good n G A k p t := by
  let f := (finSuccEquiv k).trans (e.optionCongr.trans (finSuccEquiv k).symm)
  have f0 : f 0 = 0 := (finSuccEquiv k).injective (by simp [f])
  have fs (v : Fin k) : f v.succ = (e v).succ := (finSuccEquiv k).injective (by simp [f])
  have hf (u v : Fin (k+1)) : EP k p s u v ↔ EP k p t (f u) (f v) := by
    revert v
    refine Fin.cases ?_ (fun i => ?_) u
    · intro v
      refine Fin.cases ?_ (fun j => ?_) v
      · simp [EP,f0]
      · simp [EP,f0,fs,hs]
    · intro v
      refine Fin.cases ?_ (fun j => ?_) v
      · simp [EP,f0,fs,hs]
      · simp only [EP,fs,Fin.val_succ,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,hs,← he]
  intro good
  rcases good with ⟨v,hv,hdom⟩ | ⟨a,b,hab,hn,hsep⟩ | ⟨g,hg⟩ | ⟨b,hb,g,hg⟩
  · refine Or.inl ⟨e v, by rwa [hs], ?_⟩
    intro u
    obtain ⟨w,rfl⟩ := e.surjective u
    rw [hs, ← he]
    exact hdom w
  · refine Or.inr (Or.inl ⟨f a,f b,f.injective.ne hab,fun h => hn ((hf a b).2 h),?_⟩)
    intro z
    obtain ⟨w,rfl⟩ := f.surjective z
    exact fun h => hsep w ⟨(hf a w).2 h.1,(hf b w).2 h.2⟩
  · exact Or.inr (Or.inr (Or.inl ⟨g.trans f.toEmbedding,
      fun a b h adj => hg a b h ((hf _ _).2 adj)⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨b,hb,f.symm.trans g,?_⟩))
    intro u v
    obtain ⟨x,rfl⟩ := f.surjective u
    obtain ⟨y,rfl⟩ := f.surjective v
    simpa using (hf x y).symm.trans (hg x y)

def sw (x y a : ℕ) : ℕ := if a = x then y else if a = y then x else a

noncomputable def swapOK (p k x y : ℕ) : Bool :=
  allBelow (fun a => allBelow (fun b => bEq (eb p a b) (eb p (sw x y a) (sw x y b))) k) k

theorem sw_val {k : ℕ} (x y u : Fin k) :
    (Equiv.swap x y u).val = sw x.val y.val u.val := by
  rw [Equiv.swap_apply_def]
  by_cases h : u = x
  · simp [h,sw]
  · by_cases h' : u = y
    · subst u; simp [h,sw,Fin.val_ne_of_ne h]
    · simp [h,h',sw,Fin.val_ne_of_ne h,Fin.val_ne_of_ne h']

theorem swap_sound {k p s x y n : ℕ} {G : SimpleGraph (Fin n)} {A : ℕ → List ℕ}
    (hxy : x < y) (hy : y < k) (ha : swapOK p k x y = true)
    (hfit : Fits k (2^y) (2^x) s)
    (ih : ∀ t < s, Good n G A k p t) : Good n G A k p s := by
  let a : Fin k := ⟨x,by omega⟩
  let b : Fin k := ⟨y,hy⟩
  let e := Equiv.swap a b
  let t := s ^^^ (2^x ||| 2^y)
  have hx : s.testBit x = false := hfit.2 x (by omega) (by simp)
  have hY : s.testBit y = true := hfit.1 y hy (by simp)
  have bits (j : ℕ) : t.testBit j = (s.testBit j ^^ (decide (x=j) || decide (y=j))) := by
    simp [t,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow]
  have hlt : t < s := by
    refine Nat.lt_of_testBit y ?_ hY ?_
    · simp [bits,hY]
    · intro j hj
      simp [bits,show x ≠ j by omega,show y ≠ j by omega]
  apply transport e _ _ (ih t hlt)
  · intro v
    change s.testBit (Equiv.swap a b v).val = t.testBit v.val
    rw [sw_val,bits]
    change s.testBit (sw x y v.val) = _
    by_cases h : v.val = x
    · simp [h,sw,hx,hY,ne_of_gt hxy]
    · by_cases h' : v.val = y
      · simp [h',sw,hx,hY,ne_of_lt hxy,ne_of_gt hxy]
      · simp [sw,h,h',Ne.symm h,Ne.symm h']
  · intro u v
    change edgeP p u.val v.val ↔ edgeP p (Equiv.swap a b u).val (Equiv.swap a b v).val
    rw [sw_val,sw_val]
    change edgeP p u.val v.val ↔ edgeP p (sw x y u.val) (sw x y v.val)
    rw [← eb_iff,← eb_iff]
    have h := (allBelow_iff _ _).1 ((allBelow_iff _ _).1 ha u.val u.isLt) v.val v.isLt
    rw [bEq_iff] at h
    rw [h]

noncomputable def symmetries (p k : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (x,y) :: rest => (if x < y ∧ y < k ∧ swapOK p k x y = true then cube (2^y) (2^x) k else 0) |||
      symmetries p k rest

theorem symmetries_sound {k p s n : ℕ} {G : SimpleGraph (Fin n)} {A : ℕ → List ℕ}
    (hs : s < 2^k) (ih : ∀ t < s, Good n G A k p t)
    (ls : List (ℕ × ℕ)) (h : (symmetries p k ls).testBit s = true) : Good n G A k p s := by
  induction ls with
  | nil => simp [symmetries] at h
  | cons pair rest hr =>
    obtain ⟨x,y⟩ := pair
    rw [symmetries,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      next hc => exact swap_sound hc.1 hc.2.1 hc.2.2 (cube_sound _ _ _ _ hs h) ih
      next => simp at h
    · exact hr h

def certified (n k : ℕ) (ge next : List (ℕ × ℕ)) (q : ℕ × ℕ) : Prop :=
  rowsOK q.1 k q.2 = true ∧ ∃ twins ws,
    symmetries q.1 k twins ||| covered n k q.2 ge next ws = 2^(2^k)-1

theorem universal {n mG N : ℕ} (ge : List (ℕ × ℕ)) (L : ℕ → List (ℕ × ℕ))
    (hge : edgesOK mG n ge = true) (h0 : L 0 = [(0,0)]) (hN : L N = [])
    (hcert : ∀ k < N, ∀ q ∈ L k, certified n k ge (L (k+1)) q) :
    ∀ H : SimpleGraph (Fin N), H.CliqueFree 3 → gr mG n ⊑ Hᶜ := by
  let A := fun k => (L k).map Prod.fst
  apply BBHFinite.covers (gr mG n) N
  refine ⟨A, ?_, ?_, ?_⟩
  · show 0 ∈ (L 0).map Prod.fst
    rw [h0]; simp
  · show (L N).map Prod.fst = []
    rw [hN]; rfl
  · intro k hk p hp s
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hrow,tw,ws,eq⟩ := hcert k hk q hq
    have all (t : ℕ) : t < 2^k → Good n (gr mG n) A k q.1 t := by
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro ht
        have allBits : (symmetries q.1 k tw ||| covered n k q.2 ge (L (k+1)) ws).testBit t = true := by
          rw [eq,Nat.testBit_two_pow_sub_one]; exact decide_eq_true ht
        rw [Nat.testBit_or,Bool.or_eq_true] at allBits
        rcases allBits with h | h
        · exact symmetries_sound ht (fun l hl => ih l hl (by omega)) tw h
        · apply covered_sound ht hrow (edgesOK_sound hge) (A := A) (next := L (k+1)) _ rfl ws h
          intro a ha
          rcases lt_or_eq_of_le (show k+1 ≤ N by omega) with lt | eq
          · exact (hcert _ lt a ha).1
          · rw [eq,hN] at ha; simp at ha
    exact all s.val s.isLt

end Erdos1182Twins

/-! A packed adjacency matrix permits relabeling every row simultaneously.
Moving a column uses shifts and a mask. After all columns are moved, one
comparison per source vertex checks the corresponding row of the target. -/

namespace Erdos1182Columns
open E1182Large

noncomputable def packRows (m : ℕ) (row : ℕ → ℕ) (cnt : ℕ) : ℕ :=
  Nat.rec 0 (fun i acc => acc ||| ((row i % 2^m) <<< (i*m))) cnt

private theorem slot_lt {a b m c : ℕ} (hab : a < b) (hc : c < m) :
    a*m+c < b*m := by
  have h := Nat.mul_le_mul_right m hab
  rw [Nat.succ_mul] at h
  omega

theorem packRows_bit {m c : ℕ} (hc : c < m) (row : ℕ → ℕ) (a : ℕ) :
    ∀ cnt, (packRows m row cnt).testBit (a*m+c) =
      (decide (a < cnt) && (row a).testBit c) := by
  intro cnt
  induction cnt with
  | zero => simp [packRows]
  | succ i ih =>
    change (packRows m row i ||| ((row i % 2^m) <<< (i*m))).testBit _ = _
    rw [Nat.testBit_or,ih,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow]
    rcases lt_trichotomy a i with lt | rfl | gt
    · simp [lt,Nat.lt_succ_of_lt lt,show ¬i*m ≤ a*m+c by have := slot_lt lt hc; omega]
    · simp [hc]
    · have h := Nat.mul_le_mul_right m gt
      rw [Nat.succ_mul] at h
      simp [show ¬a < i by omega, show ¬a < i+1 by omega, show ¬a*m+c-i*m < m by omega]

noncomputable def firstColumn (m : ℕ) : ℕ := packRows m (fun _ => 1) m

theorem firstColumn_bit {m : ℕ} (hm : 0 < m) (j : ℕ) :
    (firstColumn m).testBit j = true ↔ j/m < m ∧ j%m = 0 := by
  have eq : j/m*m+j%m = j := Nat.div_add_mod' j m
  rw [firstColumn,← eq]
  rw [packRows_bit (Nat.mod_lt _ hm),eq,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem moveColumn_bit {m A a z u y : ℕ} (hm : 0 < m) (ha : a < m) (hz : z < m) (hu : u < m) :
    ((((A >>> y) &&& firstColumn m) <<< u).testBit (a*m+z) = true) ↔
      u = z ∧ A.testBit (a*m+y) = true := by
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_and,Nat.testBit_shiftRight,firstColumn_bit hm]
  constructor
  · rintro ⟨hlo, hA, _, hmod⟩
    have eq : (a*m+z-u)/m*m+u = a*m+z := by
      have hd := Nat.div_add_mod' (a*m+z-u) m
      omega
    have he := congrArg (fun v => v % m) eq
    simp only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hz] at he
    refine ⟨he, ?_⟩
    simpa [he,Nat.add_comm] using hA
  · rintro ⟨rfl,hA⟩
    simpa [hm,ha,Nat.add_comm] using hA

noncomputable def moveColumns (m P A cnt : ℕ) : ℕ :=
  Nat.rec 0 (fun y acc => acc ||| (((A >>> y) &&& firstColumn m) <<< fld P y)) cnt

theorem moveColumns_bit {m P A a z : ℕ} (hm : 0 < m) (ha : a < m) (hz : z < m) :
    ∀ cnt, (∀ y < cnt, fld P y < m) →
      ((moveColumns m P A cnt).testBit (a*m+z) = true ↔
        ∃ y < cnt, A.testBit (a*m+y) = true ∧ fld P y = z) := by
  intro cnt
  induction cnt with
  | zero => simp [moveColumns]
  | succ i ih =>
    intro h
    change (moveColumns m P A i ||| (((A >>> i) &&& firstColumn m) <<< fld P i)).testBit _ = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih (fun y hy => h y (by omega)),
      moveColumn_bit hm ha hz (h i (by omega))]
    constructor
    · rintro (⟨y,hy,he,hf⟩ | ⟨hf,he⟩)
      · exact ⟨y,by omega,he,hf⟩
      · exact ⟨i,by omega,he,hf⟩
    · rintro ⟨y,hy,he,hf⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hy with lt | rfl
      · exact Or.inl ⟨y,lt,he,hf⟩
      · exact Or.inr ⟨hf,he⟩

noncomputable def fastIso (M k s MB F : ℕ) : Bool :=
  let m := k+1
  let original := packRows m (Erow M k s) m
  let moved := moveColumns m F original m
  allBelow (fun x => Nat.blt (fld F x) m) m && freshAux F m 0 0 &&
    allBelow (fun x => Nat.beq (rowv moved m x) (rowv MB m (fld F x))) m

theorem movedRow {M k s F x : ℕ} (hx : x < k+1) (hF : ∀ y < k+1, fld F y < k+1) :
    permRow F (Erow M k s x) (k+1) =
      rowv (moveColumns (k+1) F (packRows (k+1) (Erow M k s) (k+1)) (k+1)) (k+1) x := by
  apply Nat.eq_of_testBit_eq
  intro z
  apply Bool.eq_iff_iff.mpr
  rw [permRow_testBit,rowv,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight]
  constructor
  · rintro ⟨y,hy,hr,rfl⟩
    have hz := hF y hy
    refine ⟨hz,(moveColumns_bit (by omega) hx hz _ hF).2 ⟨y,hy,?_,rfl⟩⟩
    rw [packRows_bit hy,decide_eq_true hx,Bool.true_and]
    exact hr
  · rintro ⟨hz,hm⟩
    obtain ⟨y,hy,hr,hf⟩ := (moveColumns_bit (by omega) hx hz _ hF).1 hm
    rw [packRows_bit hy,decide_eq_true hx,Bool.true_and] at hr
    exact ⟨y,hy,hr,hf⟩

theorem fastIso_eq (M k s MB F : ℕ) : fastIso M k s MB F = isoOK M k s MB F := by
  apply Bool.eq_iff_iff.mpr
  simp only [fastIso,isoOK,Bool.and_eq_true,allBelow_iff,Nat.blt_eq,Nat.beq_eq]
  constructor
  · intro h
    exact ⟨h.1,fun x hx => (movedRow hx h.1.1).trans (h.2 x hx)⟩
  · intro h
    exact ⟨h.1,fun x hx => (movedRow hx h.1.1).symm.trans (h.2 x hx)⟩

end Erdos1182Columns

/-! A balanced index locates a certified child graph. Membership in its level
follows from the tree structure, independent of the numeric split labels.
Columns of a candidate child are relabeled simultaneously with bit masks. -/

namespace Erdos1182Quick
open E1182Large Erdos1182Cubes Erdos1182Columns SimpleGraph

inductive Tree where
  | empty
  | leaf (q : ℕ × ℕ)
  | branch (cut : ℕ) (left right : Tree)

def Tree.entries : Tree → List (ℕ × ℕ)
  | .empty => []
  | .leaf q => [q]
  | .branch _ l r => l.entries ++ r.entries

def Tree.lookup : Tree → ℕ → Option (ℕ × ℕ)
  | .empty, _ => none
  | .leaf q, _ => some q
  | .branch c l r, j => if j < c then l.lookup j else r.lookup (j-c)

theorem Tree.mem_of_lookup (T : Tree) (j : ℕ) {q : ℕ × ℕ} (h : T.lookup j = some q) :
    q ∈ T.entries := by
  induction T generalizing j with
  | empty => simp [lookup] at h
  | leaf a => simpa [lookup,entries] using (Option.some.inj h).symm
  | branch c l r hl hr =>
    rw [lookup] at h
    rw [entries,List.mem_append]
    split at h
    · exact Or.inl (hl _ h)
    · exact Or.inr (hr _ h)

def Tree.All (P : ℕ × ℕ → Prop) : Tree → Prop
  | .empty => True
  | .leaf q => P q
  | .branch _ l r => l.All P ∧ r.All P

theorem Tree.all_mem {P : ℕ × ℕ → Prop} (T : Tree) (h : T.All P) :
    ∀ q ∈ T.entries, P q := by
  induction T with
  | empty => simp [entries]
  | leaf a => simpa [entries,All] using h
  | branch c l r hl hr =>
    intro q hq
    exact (List.mem_append.mp hq).elim (hl h.1 q) (hr h.2 q)

noncomputable def supportFast (n k M : ℕ) (ge : List (ℕ × ℕ)) (T : Tree) : Witness → ℕ
  | .child s j F =>
    match T.lookup j with
    | none => 0
    | some q => if fastIso M k s q.2 F then 2^s else 0
  | w => Erdos1182Cubes.support n k M ge [] w

theorem supportFast_sound {n mG k p M s : ℕ} {ge : List (ℕ × ℕ)} {T : Tree} {A : ℕ → List ℕ}
    (hs : s < 2^k) (hM : rowsOK p k M = true) (hge : edgesListed mG n ge)
    (hn : ∀ q ∈ T.entries, rowsOK q.1 (k+1) q.2 = true) (hA : A (k+1) = T.entries.map Prod.fst)
    (w : Witness) (hw : (supportFast n k M ge T w).testBit s = true) :
    Good n (gr mG n) A k p s := by
  cases w with
  | dominated y => exact support_sound hs hM hge hn hA (.dominated y) hw
  | separated x y => exact support_sound hs hM hge hn hA (.separated x y) hw
  | embedding pos neg F => exact support_sound hs hM hge hn hA (.embedding pos neg F) hw
  | child r j F =>
    simp only [supportFast] at hw
    cases hlook : T.lookup j with
    | none => simp [hlook] at hw
    | some q =>
      rw [hlook] at hw
      change (if fastIso M k r q.2 F = true then 2^r else 0).testBit s = true at hw
      by_cases h : fastIso M k r q.2 F = true
      · rw [if_pos h] at hw
        simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hw
        subst r
        have hm := T.mem_of_lookup _ hlook
        obtain ⟨f,he⟩ := isoOK_sound hM (hn q hm) ((fastIso_eq _ _ _ _ _).symm.trans h)
          s (fun _ _ => rfl)
        refine Or.inr (Or.inr (Or.inr ⟨q.1, ?_, f, he⟩))
        rw [hA]; exact List.mem_map.mpr ⟨_,hm,rfl⟩
      · simp [h] at hw

noncomputable def coveredFast (n k M : ℕ) (ge : List (ℕ × ℕ)) (T : Tree) : List Witness → ℕ
  | [] => 0
  | w :: ws => supportFast n k M ge T w ||| coveredFast n k M ge T ws

theorem coveredFast_sound {n mG k p M s : ℕ} {ge : List (ℕ × ℕ)} {T : Tree} {A : ℕ → List ℕ}
    (hs : s < 2^k) (hM : rowsOK p k M = true) (hge : edgesListed mG n ge)
    (hn : ∀ q ∈ T.entries, rowsOK q.1 (k+1) q.2 = true) (hA : A (k+1) = T.entries.map Prod.fst)
    (ws : List Witness) (h : (coveredFast n k M ge T ws).testBit s = true) :
    Good n (gr mG n) A k p s := by
  induction ws with
  | nil => simp [coveredFast] at h
  | cons w ws ih =>
    rw [coveredFast,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (supportFast_sound hs hM hge hn hA w) ih

def certified (n k : ℕ) (ge : List (ℕ × ℕ)) (T : Tree) (q : ℕ × ℕ) : Prop :=
  rowsOK q.1 k q.2 = true ∧ ∃ twins ws,
    Erdos1182Twins.symmetries q.1 k twins ||| coveredFast n k q.2 ge T ws = 2^(2^k)-1

theorem universal {n mG N : ℕ} (ge : List (ℕ × ℕ)) (L : ℕ → Tree)
    (hge : edgesOK mG n ge = true) (h0 : (L 0).entries = [(0,0)]) (hN : (L N).entries = [])
    (hcert : ∀ k < N, (L k).All (certified n k ge (L (k+1)))) :
    ∀ H : SimpleGraph (Fin N), H.CliqueFree 3 → gr mG n ⊑ Hᶜ := by
  let A := fun k => (L k).entries.map Prod.fst
  apply BBHFinite.covers (gr mG n) N
  refine ⟨A, ?_, ?_, ?_⟩
  · show 0 ∈ (L 0).entries.map Prod.fst
    rw [h0]; simp
  · show (L N).entries.map Prod.fst = []
    rw [hN]; rfl
  · intro k hk p hp s
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hrow,tw,ws,eq⟩ := (L k).all_mem (hcert k hk) q hq
    have all (t : ℕ) : t < 2^k → Good n (gr mG n) A k q.1 t := by
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro ht
        have allBits : (Erdos1182Twins.symmetries q.1 k tw ||| coveredFast n k q.2 ge (L (k+1)) ws).testBit t = true := by
          rw [eq,Nat.testBit_two_pow_sub_one]; exact decide_eq_true ht
        rw [Nat.testBit_or,Bool.or_eq_true] at allBits
        rcases allBits with h | h
        · exact Erdos1182Twins.symmetries_sound ht (fun l hl => ih l hl (by omega)) tw h
        · apply coveredFast_sound ht hrow (edgesOK_sound hge) (A := A) (T := L (k+1)) _ rfl ws h
          intro a ha
          rcases lt_or_eq_of_le (show k+1 ≤ N by omega) with lt | eq
          · exact ((L (k+1)).all_mem (hcert _ lt) a ha).1
          · rw [eq,hN] at ha; simp at ha
    exact all s.val s.isLt

end Erdos1182Quick
namespace Erdos1182TerminalNine
open E1182Large Erdos1182Cubes Erdos1182Quick SimpleGraph
def edges : List (ℕ × ℕ) := [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
abbrev level17 : Tree := .empty
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem edgeCheck : edgesOK 2251801971660822 9 edges = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_0 : Erdos1182Quick.certified 9 16 edges level17 (1318843439238699244352997527627302144,57444615611531029093413262361596598872265922372644761621151776394328923984416) :=
  ⟨by decide +kernel, [], [.separated 2 0,
.separated 0 2,
.separated 4 14,
.separated 7 2,
.separated 8 4,
.separated 0 8,
.separated 9 2,
.separated 12 5,
.separated 10 0,
.separated 1 5,
.separated 6 10,
.separated 11 1,
.separated 13 7,
.separated 3 8,
.separated 0 3,
.separated 12 13,
.separated 13 12,
.separated 14 7,
.separated 12 6,
.dominated 1,
.dominated 3,
.separated 13 1,
.separated 11 2,
.dominated 2,
.separated 0 13,
.separated 9 3,
.dominated 9,
.embedding 0 1247 1102905093191,
.separated 0 6,
.separated 12 2,
.separated 14 6,
.dominated 0,
.separated 8 1,
.separated 12 3,
.separated 5 9,
.embedding 0 11535 1102031827081,
.separated 13 4,
.separated 3 4,
.separated 10 2,
.embedding 0 32991 1101897670789,
.embedding 0 53880 6601873735914,
.embedding 0 43411 1101933258252,
.separated 8 0,
.separated 2 12,
.embedding 0 32516 11007339969987,
.embedding 0 31506 9910975174029,
.embedding 0 2271 1101897412741,
.separated 11 0,
.embedding 0 38508 3303071459851,
.separated 10 3,
.embedding 0 32017 9911007679885,
.separated 13 0,
.embedding 0 5357 3306186776934,
.separated 9 1,
.separated 5 2,
.embedding 0 8667 1104952106280,
.separated 15 1,
.embedding 0 32292 11009447664014,
.embedding 0 10455 1108172283269,
.embedding 359 0 2236776457446,
.embedding 0 32528 9910988739979,
.embedding 0 10934 2207955489900,
.embedding 0 8415 1101899511939,
.separated 15 4,
.embedding 0 11477 1108478465132,
.embedding 0 30504 11009381603694,
.embedding 0 9689 1105257242761,
.separated 15 5,
.embedding 0 10707 1105291844681,
.embedding 0 5868 3305354207370,
.embedding 0 9146 2204734267529,
.embedding 0 4846 3305114083655,
.embedding 0 479 1101898458213,
.embedding 0 9503 1102032868457], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_1 : Erdos1182Quick.certified 9 16 edges level17 (1287690319280806491066596463275649376,56087684264268411285064989894051423644598432111328567994800100413415509467600) :=
  ⟨by decide +kernel, [], [.separated 3 0,
.separated 0 3,
.separated 12 7,
.separated 9 3,
.separated 4 12,
.separated 10 9,
.separated 5 4,
.separated 8 10,
.separated 11 5,
.separated 2 8,
.separated 6 11,
.separated 1 2,
.separated 14 6,
.separated 15 1,
.separated 13 14,
.separated 0 15,
.separated 7 13,
.dominated 0,
.dominated 5,
.dominated 11,
.dominated 2,
.dominated 12,
.dominated 10,
.dominated 14,
.dominated 1,
.embedding 0 36367 1101999386979,
.embedding 0 29846 14308786804072,
.embedding 0 39093 6611566604389,
.embedding 0 27753 13210381392231,
.embedding 0 34695 3308243132770,
.embedding 0 29636 8812504757575,
.dominated 9,
.embedding 0 51825 6604632626666,
.embedding 0 27592 7711954022696,
.embedding 0 45490 5506229344713,
.embedding 273 0 2239125438764,
.embedding 0 39034 5510982251654,
.embedding 44 0 3339710873933,
.embedding 0 38159 2200402670948,
.embedding 0 29168 8801972856013,
.embedding 0 34635 4407754759522,
.embedding 0 22769 6610237228199,
.dominated 4,
.separated 10 12,
.embedding 546 0 2240198132044,
.separated 6 15,
.embedding 0 10188 9906820582628,
.embedding 0 22406 3310624409933,
.separated 14 0,
.embedding 0 54309 3333236962827,
.embedding 0 12105 4410103498028,
.separated 7 9,
.separated 10 11,
.embedding 0 46358 2209126760805,
.embedding 0 35419 4415630321733,
.embedding 0 26872 7702466465992,
.separated 12 10,
.embedding 0 52777 1110656401766,
.embedding 0 38959 1101873549731,
.embedding 0 37287 3316153328678,
.separated 13 1,
.separated 7 15,
.embedding 0 47344 5504478134540,
.separated 9 5,
.separated 4 8,
.separated 2 14,
.separated 5 9,
.separated 8 4,
.separated 11 10,
.separated 2 5,
.embedding 0 15642 2203760141707,
.embedding 0 22772 6606076480679,
.embedding 37888 549 3339717181933,
.separated 6 8,
.embedding 0 24101 1103142300075,
.embedding 0 50703 1102878096738,
.embedding 0 50085 3307169359366,
.embedding 0 41818 4405639719429,
.embedding 0 34079 2203428853089,
.embedding 0 31856 13208348241062,
.separated 1 11,
.separated 0 12,
.embedding 4353 0 3344074916329,
.embedding 0 25576 7707797264868,
.separated 11 1,
.embedding 0 23595 1112835330406,
.embedding 16392 3075 12131651453059,
.embedding 0 42255 2203428862305,
.embedding 0 34351 1102878087522,
.embedding 30960 0 6776796201421,
.embedding 0 33703 3316051642568,
.embedding 0 15630 2211314044044,
.embedding 0 23280 6605031057580,
.embedding 0 14578 5510725568711,
.embedding 34575 0 2236951606788,
.embedding 0 21031 3333274638818,
.embedding 36354 0 2245533251076], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_2 : Erdos1182Quick.certified 9 16 edges level17 (1287691166064733713166726773793331576,56087693484615011204963835170788257359498052637245427735494827368765100396760) :=
  ⟨by decide +kernel, [], [.embedding 8704 0 3344137929065,
.embedding 36 0 3342934196558,
.separated 12 2,
.separated 10 5,
.separated 6 9,
.separated 15 2,
.separated 4 10,
.separated 6 13,
.separated 11 6,
.separated 10 9,
.separated 0 11,
.separated 9 6,
.separated 3 14,
.separated 1 15,
.separated 15 3,
.separated 14 8,
.separated 11 1,
.separated 6 11,
.separated 0 15,
.separated 15 0,
.separated 6 12,
.separated 1 11,
.dominated 3,
.dominated 8,
.separated 11 0,
.embedding 0 61896 4406074884397,
.dominated 14,
.separated 13 2,
.dominated 7,
.separated 7 14,
.separated 14 7,
.separated 12 6,
.embedding 0 7920 5505454350540,
.separated 2 13,
.separated 10 4,
.embedding 0 57735 3299887036898,
.embedding 2177 0 2242345681228,
.dominated 12,
.embedding 2306 0 2243419423052,
.separated 15 1,
.separated 9 5,
.dominated 15,
.embedding 0 36466 5504078585355,
.embedding 0 27941 1111631573443,
.separated 13 6,
.embedding 0 41464 4404765276453,
.separated 8 14,
.separated 2 15,
.embedding 0 31176 4406074881324,
.embedding 0 53910 2202421181866,
.separated 14 3,
.embedding 0 52771 1101872512394,
.separated 10 2,
.separated 5 10,
.separated 1 9,
.embedding 0 35816 7701218734376,
.embedding 0 24198 2211116823011,
.embedding 0 30840 4411373361390,
.embedding 0 44152 6602912841963,
.embedding 0 34614 11012668597317,
.embedding 38913 0 2237018941933,
.embedding 0 7794 5509615093964,
.separated 9 10,
.embedding 27 0 5534271259018,
.embedding 0 59141 1103045832206,
.embedding 0 20118 2211108598083,
.separated 4 1,
.separated 12 3,
.separated 3 5,
.embedding 1280 519 3335355073035,
.embedding 0 23702 2211108598179,
.embedding 0 27687 1111728000486,
.embedding 0 12069 1106066747721,
.separated 0 8,
.separated 9 8,
.embedding 43 0 4439354589577,
.embedding 0 54918 2202523905549,
.embedding 0 49959 1109253396995,
.embedding 0 39514 5505154552234,
.embedding 0 37872 7702261019974,
.embedding 0 28421 1111639798243,
.embedding 0 26403 1111635757262,
.embedding 0 20261 1111631573315,
.embedding 43010 0 2237018941934,
.separated 11 3,
.separated 1 7,
.separated 4 7,
.separated 4 12,
.separated 5 13,
.embedding 0 43496 4405871522248,
.embedding 0 58149 1102944157130,
.embedding 0 34485 11012668596261,
.embedding 0 33530 5506360412388,
.embedding 0 27911 1103150687586,
.embedding 0 14712 4404932912581,
.embedding 12355 0 2236850056717,
.embedding 51716 0 3344137990505], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_3 : Erdos1182Quick.certified 9 16 edges level17 (1318843753660050843090577124499918976,57444619035423275249256351921667521955340086777201262773735779998755483302016) :=
  ⟨by decide +kernel, [], [.separated 1 0,
.separated 0 1,
.separated 2 11,
.separated 0 2,
.separated 9 5,
.separated 3 2,
.separated 8 0,
.separated 7 12,
.separated 12 5,
.separated 10 2,
.separated 11 7,
.separated 13 1,
.separated 4 11,
.separated 6 14,
.separated 2 1,
.separated 9 3,
.separated 14 4,
.separated 5 14,
.dominated 2,
.separated 13 2,
.separated 12 1,
.dominated 0,
.dominated 1,
.separated 11 3,
.separated 10 6,
.dominated 3,
.separated 14 0,
.embedding 0 32895 1101830560902,
.separated 8 3,
.separated 13 6,
.separated 0 3,
.separated 9 1,
.separated 11 2,
.embedding 0 8446 8798411667590,
.separated 10 0,
.separated 8 4,
.separated 1 13,
.embedding 0 4843 2205601406280,
.separated 12 3,
.embedding 0 2525 3304039259432,
.embedding 0 13966 2213087226123,
.embedding 0 1151 1101830270086,
.embedding 0 50517 1103241789673,
.embedding 0 7096 4411138417930,
.separated 8 2,
.embedding 0 14050 2213223541003,
.embedding 0 32528 9908841289131,
.embedding 0 9447 2206641625448,
.separated 10 1,
.embedding 0 11732 3311660377355,
.separated 15 3,
.embedding 0 18275 1110495962182,
.embedding 0 16511 1104953982083,
.separated 9 0,
.separated 0 8,
.embedding 511 0 2236776457446,
.dominated 15,
.embedding 0 18233 1109387619461,
.embedding 0 13542 2206984506571,
.embedding 0 13034 2205944287466,
.embedding 0 10716 3304382140649,
.embedding 0 18261 1109422221413,
.embedding 0 14022 2211116722627,
.embedding 0 13994 2210042949060,
.embedding 0 13895 2211307750634,
.embedding 0 13867 2210201535691,
.embedding 0 18191 1109253274755], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_4 : Erdos1182Quick.certified 9 16 edges level17 (1287691842033177487442260313080241400,56087700844752852652518981784995583120727321603575590996497408991478146416760) :=
  ⟨by decide +kernel, [], [.embedding 65 0 2244526522727,
.separated 12 0,
.separated 4 6,
.separated 13 0,
.separated 10 4,
.separated 9 6,
.separated 5 13,
.separated 15 0,
.separated 11 6,
.separated 10 9,
.separated 9 10,
.separated 2 14,
.separated 14 5,
.separated 2 11,
.separated 5 9,
.separated 11 3,
.separated 1 14,
.separated 3 7,
.separated 7 8,
.separated 14 2,
.separated 12 5,
.separated 10 12,
.separated 15 2,
.dominated 7,
.dominated 3,
.separated 3 15,
.dominated 14,
.separated 8 11,
.dominated 4,
.dominated 10,
.separated 7 10,
.embedding 0 52806 2202490351116,
.dominated 12,
.embedding 0 47528 4408186683660,
.separated 13 5,
.dominated 13,
.separated 8 7,
.separated 15 1,
.embedding 0 27797 3310817358085,
.separated 11 8,
.embedding 0 26352 5504380673294,
.separated 5 14,
.embedding 0 43399 1103043639810,
.embedding 0 31080 4404899429677,
.embedding 0 59512 4406038216908,
.separated 10 7,
.separated 6 11,
.embedding 0 23394 7698940145997,
.embedding 0 14211 1111633606978,
.separated 4 10,
.separated 0 15,
.embedding 0 35719 1101931229513,
.embedding 0 31144 4404901552558,
.embedding 0 23623 2212345908583,
.embedding 0 50160 6602748345672,
.separated 14 1,
.embedding 0 51527 2212448484391,
.separated 1 15,
.embedding 0 26261 3303949024712,
.embedding 390 0 2236882465290,
.embedding 0 41464 4403724040455,
.separated 2 1,
.embedding 1280 519 2236917088779,
.embedding 0 50838 3303981687307,
.embedding 0 42885 1108440791401,
.embedding 0 30840 4404899452334,
.embedding 0 57916 5504116462058,
.embedding 0 38787 1101937358346,
.embedding 0 8069 1111633595724,
.embedding 0 8006 2212251415843,
.separated 14 3,
.separated 13 4,
.separated 6 12,
.separated 4 13,
.embedding 0 44181 3299788468680,
.embedding 0 60423 3300114514284,
.embedding 0 52038 2206651098636,
.embedding 0 45496 4404767307269,
.embedding 0 39811 1109253333516,
.embedding 0 37368 4404729520649,
.embedding 0 34695 1101931228489,
.embedding 0 33532 5506393967812,
.embedding 0 28182 3310851926405,
.embedding 0 29112 4404967613613,
.embedding 0 15623 1102141826467,
.embedding 24611 0 2236816535054], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_5 : Erdos1182Quick.certified 9 16 edges level17 (172421132978818605135872583788412961,7509324905007082963991601937160718133597008422568779969265450624496296875010) :=
  ⟨by decide +kernel, [], [.separated 3 0,
.separated 10 1,
.separated 0 9,
.separated 1 2,
.separated 9 3,
.separated 2 10,
.separated 4 0,
.separated 5 1,
.separated 6 9,
.separated 7 10,
.separated 12 8,
.separated 8 1,
.separated 1 6,
.separated 15 11,
.separated 11 13,
.separated 10 5,
.separated 14 10,
.dominated 11,
.separated 4 11,
.separated 13 8,
.dominated 1,
.separated 3 7,
.separated 2 6,
.dominated 3,
.separated 10 4,
.dominated 6,
.dominated 4,
.separated 8 5,
.separated 14 11,
.embedding 0 10653 1102872721673,
.dominated 0,
.separated 0 6,
.embedding 0 509 1102872617190,
.separated 4 3,
.separated 2 7,
.separated 3 5,
.dominated 2,
.dominated 7,
.separated 7 8,
.separated 1 4,
.separated 9 7,
.separated 5 0,
.embedding 0 17658 2203693064422,
.separated 9 12,
.embedding 0 35181 1102873772265,
.dominated 5,
.embedding 0 33525 1103074173158,
.dominated 8,
.embedding 0 7574 2202686336265,
.embedding 0 19814 2202754493673,
.embedding 0 765 1103912773862,
.embedding 63 0 2236776457446,
.embedding 0 23642 2203693068525,
.embedding 0 43605 1103074177262,
.embedding 0 11161 1104282003721,
.embedding 0 35689 1104350161129,
.embedding 0 21930 2203694114061,
.embedding 0 41893 1103075222798,
.embedding 0 43609 1105425011020,
.embedding 0 23638 2204903050604,
.embedding 0 41897 1106432758058,
.embedding 0 21926 2205910797611,
.embedding 0 41829 1103075222766,
.embedding 0 21866 2203694114029,
.embedding 0 43669 1103074177294,
.embedding 0 23706 2203693068557,
.embedding 0 35245 1102873772297,
.embedding 0 10589 1102872721641,
.embedding 0 8953 1105090394247,
.embedding 0 5366 2204602053735,
.embedding 0 35445 1103074177254,
.embedding 0 33765 1103075222791,
.embedding 0 35061 1102973510022,
.embedding 0 2809 1104047055238,
.embedding 0 10461 1102872721671,
.embedding 0 8637 1102872623366], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_6 : Erdos1182Quick.certified 9 16 edges level17 (1318843468928410422455213092258226432,57444615935022004503401373323125239996305944220560728426404449576060077499456) :=
  ⟨by decide +kernel, [], [.separated 2 0,
.separated 0 2,
.separated 3 13,
.separated 0 3,
.separated 9 5,
.separated 8 3,
.separated 1 9,
.separated 11 0,
.separated 6 14,
.separated 3 1,
.separated 1 6,
.separated 10 1,
.separated 14 7,
.separated 2 14,
.separated 9 2,
.separated 12 4,
.separated 8 14,
.separated 12 0,
.separated 7 11,
.dominated 3,
.separated 14 8,
.separated 5 14,
.dominated 1,
.separated 13 3,
.dominated 0,
.dominated 8,
.separated 8 1,
.separated 10 3,
.separated 4 13,
.separated 13 9,
.dominated 2,
.dominated 10,
.separated 12 1,
.separated 10 2,
.separated 8 4,
.embedding 0 4287 1101932999811,
.separated 10 6,
.separated 9 1,
.separated 14 2,
.separated 13 7,
.separated 11 3,
.dominated 11,
.separated 9 13,
.separated 3 2,
.embedding 0 32528 9909914015115,
.dominated 9,
.separated 1 15,
.embedding 0 32292 11009187625350,
.separated 11 2,
.embedding 0 37683 1102100906185,
.embedding 0 20172 3310627563655,
.embedding 0 39321 1105287627017,
.embedding 0 39589 1106360320266,
.embedding 0 16137 9906477806987,
.separated 2 1,
.embedding 0 703 1101930899589,
.separated 15 2,
.embedding 0 31505 9909900383630,
.embedding 0 30482 9909901432174,
.embedding 0 32959 1101931223173,
.embedding 0 447 1101931947109,
.embedding 455 0 2236776457446,
.dominated 12,
.embedding 0 32024 9909709520261,
.embedding 0 38502 2205838393578,
.embedding 0 52428 3303340917003,
.embedding 0 35005 1102905356550,
.embedding 0 33463 1101931227333,
.embedding 0 33211 1101932274854,
.embedding 0 16138 9906478855532,
.embedding 0 38234 2204765700329,
.embedding 0 33918 2202416983270,
.embedding 0 37671 1101998244041,
.embedding 0 33183 1101932274851,
.embedding 0 5043 1105222606921,
.embedding 0 19117 3300120727754,
.embedding 0 18030 3301193388234], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_7 : Erdos1182Quick.certified 9 16 edges level17 (179561145417945451700646942714425536,7820296566830883847751508007879362016411023401653618075682514910116165210192) :=
  ⟨by decide +kernel, [], [.separated 1 0,
.separated 0 1,
.separated 2 4,
.separated 0 2,
.separated 12 5,
.separated 3 2,
.separated 6 5,
.separated 4 3,
.separated 14 5,
.separated 7 3,
.separated 8 4,
.separated 4 12,
.separated 13 4,
.separated 9 1,
.separated 3 1,
.separated 15 4,
.separated 5 15,
.dominated 4,
.separated 11 4,
.separated 10 5,
.separated 0 11,
.dominated 2,
.separated 2 10,
.separated 9 0,
.dominated 3,
.dominated 0,
.separated 0 8,
.separated 8 1,
.embedding 0 2959 1101931032713,
.separated 4 14,
.separated 7 2,
.dominated 1,
.embedding 0 22370 2205909756203,
.separated 9 4,
.embedding 0 44173 1103207345420,
.embedding 0 34471 1102936812872,
.separated 2 1,
.separated 3 10,
.separated 1 11,
.embedding 0 9643 1104010489128,
.separated 7 5,
.embedding 0 23118 2202688530572,
.separated 6 2,
.embedding 0 14808 4403859235116,
.separated 3 6,
.embedding 0 43937 1114896642248,
.separated 6 3,
.embedding 0 943 1101930997894,
.separated 0 3,
.embedding 0 50900 3314926562471,
.embedding 0 21488 7702160320813,
.separated 8 0,
.embedding 0 44047 1103207336300,
.embedding 0 43661 1103211538572,
.embedding 0 23882 2203829282219,
.separated 0 7,
.embedding 0 13784 4412288576679,
.embedding 0 24134 2202688432619,
.embedding 503 0 2236776457446,
.embedding 0 23394 2213333479623,
.embedding 0 49372 5600980766991,
.embedding 0 41893 1108443937059,
.embedding 0 23630 2202685385964,
.embedding 0 41763 6631707904334,
.embedding 0 44677 1103211407883,
.embedding 0 33703 1106057373000,
.embedding 0 44425 1104352257483,
.embedding 0 36391 1102199501126,
.embedding 0 11563 1102133440806,
.embedding 0 51727 3300114567500,
.embedding 0 33967 1102936805736,
.embedding 0 41897 1108410319172,
.embedding 0 9131 1106090862888], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_8 : Erdos1182Quick.certified 9 16 edges level17 (1287690601564075801183227566786582872,56087687337747171094623708353557233479522699175360240759093792965072970584280) :=
  ⟨by decide +kernel, [], [.embedding 8704 0 12144090785162,
.embedding 258 0 12131614828652,
.embedding 16512 0 12179555658120,
.separated 10 7,
.separated 6 14,
.separated 12 6,
.separated 15 0,
.separated 6 12,
.separated 10 8,
.embedding 16640 0 12145197001097,
.separated 7 10,
.separated 11 5,
.separated 9 10,
.separated 10 9,
.separated 2 15,
.separated 15 1,
.separated 11 3,
.separated 13 6,
.separated 6 13,
.separated 4 11,
.dominated 3,
.dominated 11,
.separated 0 15,
.separated 15 2,
.dominated 8,
.separated 11 4,
.embedding 21 0 2239124455818,
.dominated 12,
.dominated 7,
.separated 5 11,
.embedding 34880 0 13439461703885,
.separated 14 6,
.dominated 2,
.embedding 0 42885 9896950511978,
.separated 1 15,
.dominated 15,
.separated 3 11,
.embedding 0 38790 8798546179434,
.embedding 38 0 2240198197642,
.separated 8 10,
.embedding 0 44301 3299752750604,
.separated 15 6,
.embedding 0 22650 5510692046982,
.embedding 0 14712 4404932977836,
.embedding 11 0 3337561260425,
.separated 6 15,
.embedding 0 34455 2207657760099,
.embedding 0 6092 8806200617091,
.embedding 0 26663 13228883548258,
.separated 10 11,
.embedding 0 51075 10996461092201,
.dominated 1,
.separated 5 14,
.embedding 0 24210 2204769957196,
.separated 12 7,
.embedding 0 6098 8807274357922,
.embedding 0 20261 1111534046540,
.embedding 0 15756 3303207810348,
.embedding 145 0 2239129698636,
.separated 9 0,
.embedding 0 10209 9906819539137,
.embedding 0 52771 1101871427084,
.embedding 0 33703 17593537992802,
.separated 2 0,
.embedding 0 28449 1106333120844,
.separated 4 1,
.separated 0 5,
.embedding 548 0 3339716084044,
.embedding 0 59512 6601873768684,
.embedding 0 41464 4404765276453,
.separated 12 1,
.separated 3 12,
.embedding 0 51751 1101873548778,
.separated 0 1,
.separated 1 2,
.separated 12 3,
.separated 3 13,
.embedding 0 45404 4405677528521,
.embedding 0 24198 2211279513708,
.separated 5 0,
.separated 4 5,
.separated 14 9,
.embedding 0 53490 5505157700008,
.embedding 0 51832 5504240169482,
.embedding 0 34191 3307168338274,
.embedding 24600 0 5641883599308,
.embedding 0 23702 2211011071404,
.embedding 45059 0 2237121577419,
.separated 7 1,
.dominated 4,
.separated 2 13,
.separated 0 14,
.embedding 0 45292 4405678578088,
.embedding 3360 0 6641607459180,
.embedding 0 43303 1102947289545,
.embedding 0 5112 7701217457352,
.embedding 34833 0 2246615502309,
.embedding 0 20118 2211011071308,
.separated 8 0,
.separated 2 1,
.separated 0 2,
.separated 3 2,
.separated 2 3,
.embedding 3616 0 6642646630764,
.embedding 2816 0 13238678261062,
.embedding 0 49912 5504276905284,
.embedding 0 28421 1111802488940,
.embedding 0 28419 1111837058124,
.embedding 0 28195 1111535061484,
.embedding 0 27941 1111534046668,
.embedding 0 18311 12095972523113,
.embedding 34850 0 2246615502310,
.embedding 34852 0 3346093574598,
.embedding 0 12067 1111535061292,
.embedding 53249 0 2245734674858,
.embedding 57346 0 2245734674890], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_9 : Erdos1182Quick.certified 9 16 edges level17 (1287690982812995371122531307069464851,56087691489529177707292520629176800997408297144882829522654313123783320875270) :=
  ⟨by decide +kernel, [], [.embedding 1090 0 7768797359561,
.embedding 148 0 5602929025450,
.embedding 2088 0 6735694147943,
.embedding 4353 0 9934533572071,
.embedding 41472 0 15739280343244,
.embedding 16387 0 2238961958282,
.embedding 34048 0 12407594762477,
.embedding 2624 0 11236815679844,
.embedding 36896 0 14502329794892,
.embedding 648 0 8934913485287,
.embedding 1072 0 6770020330888,
.embedding 34820 0 13299742097741,
.separated 3 9,
.separated 9 15,
.separated 6 10,
.dominated 12,
.embedding 800 0 10104149125576,
.dominated 13,
.separated 2 1,
.separated 15 5,
.dominated 7,
.separated 0 14,
.dominated 14,
.dominated 11,
.dominated 6,
.separated 14 0,
.separated 4 1,
.separated 11 5,
.dominated 10,
.embedding 1664 0 11271141862789,
.embedding 112 0 6770018229642,
.embedding 42 0 4470166002089,
.dominated 3,
.dominated 4,
.separated 15 8,
.separated 12 9,
.separated 13 5,
.dominated 1,
.separated 5 9,
.dominated 2,
.separated 10 6,
.embedding 704 0 11236815675748,
.dominated 8,
.separated 7 4,
.separated 0 15,
.separated 0 9,
.separated 14 12,
.embedding 36865 0 14332714271051,
.embedding 769 0 9934533568999,
.embedding 2068 0 5602930078121,
.embedding 34880 0 13436208005387,
.dominated 15,
.separated 5 15,
.dominated 5,
.dominated 9,
.separated 8 15,
.separated 6 7,
.dominated 0,
.embedding 2180 0 8901561430473,
.embedding 1034 0 4470166007209,
.separated 13 12,
.embedding 74 0 4470164954538,
.separated 9 5,
.embedding 0 50285 7697760533862,
.embedding 56 0 6735694140775,
.separated 6 15,
.embedding 0 47506 2204870557996,
.separated 4 3,
.embedding 0 47654 2202653901133,
.embedding 0 19123 13195285970182,
.embedding 0 46412 3303307395371,
.embedding 0 37661 4403526895017,
.embedding 0 20057 1104221281605,
.separated 15 9,
.embedding 0 32292 12107627576646,
.separated 7 5,
.separated 13 8,
.separated 8 12,
.embedding 0 26081 7705555608769,
.embedding 0 41326 3306128150982,
.separated 12 8,
.embedding 0 51417 1105124143588,
.separated 14 13,
.embedding 0 31890 13208381795397,
.separated 5 0,
.embedding 0 49501 4405740441057,
.embedding 0 35510 2205644492168,
.separated 15 0,
.embedding 0 45846 2202422229418,
.embedding 0 23067 5508811884580,
.separated 4 7,
.separated 4 11,
.embedding 0 34537 1106096169322,
.embedding 0 13926 3305425542466,
.embedding 0 31820 12108836614244,
.separated 3 6,
.separated 11 4,
.embedding 0 43430 2205776622019,
.embedding 0 20193 1106469333224,
.separated 7 6,
.embedding 33920 0 12371056115948,
.separated 3 4,
.embedding 0 54044 4403525860778,
.embedding 0 22045 4409299209253,
.embedding 0 38508 3303042200935,
.separated 9 0,
.embedding 0 33753 17593566242983,
.embedding 0 12774 15395548607688,
.embedding 0 11491 6606041843751,
.separated 10 9,
.embedding 0 20121 1105262518596,
.embedding 0 27090 8806174530629,
.separated 7 11,
.embedding 0 14902 2210243450051,
.separated 11 10,
.embedding 0 41191 6604661982659,
.embedding 0 57801 7705315523041,
.embedding 0 39602 2204604315016,
.embedding 6153 0 4438155051436,
.embedding 0 37686 2202423269801,
.separated 6 2,
.separated 11 7,
.embedding 0 35569 1106130771338,
.embedding 0 34414 3305122564455,
.embedding 0 14156 3303311583465,
.embedding 0 26060 7706629349476,
.separated 4 15,
.embedding 0 40473 10996630831275,
.embedding 0 15250 2204874746121,
.embedding 0 19689 1107442503880,
.separated 14 8,
.embedding 0 11493 6605000608808,
.embedding 0 50393 1104082906597,
.embedding 4099 0 2238964053384,
.embedding 0 49563 5506292255201,
.embedding 21 0 3337401931111,
.embedding 578 0 7768797358537,
.embedding 644 0 8901561428425,
.embedding 0 11815 6608288875618,
.embedding 33794 0 12166978027853,
.separated 13 7,
.separated 4 9,
.separated 11 9,
.embedding 168 0 6735690998122,
.embedding 0 36529 1106132872584,
.embedding 0 36457 1106099319143,
.embedding 0 35762 2204602213770,
.embedding 0 18029 12095806848230,
.embedding 0 32265 12107661162817,
.embedding 0 22938 5507638595656,
.separated 2 8,
.separated 14 10,
.separated 2 12,
.embedding 0 39702 2204503650729,
.embedding 592 0 7869760547304,
.embedding 0 37710 3302906928554,
.embedding 0 34668 3303039051114,
.embedding 0 15142 2202661233990,
.embedding 0 19697 1108483740871,
.embedding 0 14770 2208062445737,
.embedding 0 13676 3306499283081,
.embedding 0 21852 4408093414503,
.embedding 798 0 3377066424645,
.separated 14 6,
.separated 8 7,
.separated 14 7,
.separated 14 11,
.separated 7 15,
.embedding 11 0 2238964044168,
.embedding 52 0 5602930071977,
.embedding 33808 0 12267941249356,
.separated 7 1,
.separated 8 3,
.separated 12 3,
.separated 8 4,
.separated 12 4,
.separated 14 4,
.separated 1 5,
.separated 1 8,
.separated 1 12,
.separated 3 15,
.embedding 259 0 2238961952138,
.embedding 261 0 3337398789482,
.embedding 0 45342 9897890036133,
.embedding 0 53593 4403660076513,
.embedding 4101 0 3337401939303,
.embedding 0 49401 1107204512228,
.embedding 0 38670 3302907981225,
.embedding 0 37782 2204502598058,
.embedding 7206 0 3374076871084,
.embedding 0 43698 2205642406282,
.embedding 0 42604 3305119431018,
.embedding 27873 0 6639323693516,
.embedding 0 35513 1105092678024,
.embedding 30028 0 4509020963277,
.embedding 0 34425 1104018937191,
.embedding 31122 0 5575280148941,
.embedding 0 13086 14295936350501,
.embedding 0 22297 4403798451521,
.embedding 0 15014 2205914964291,
.embedding 0 20025 1110764296325,
.embedding 0 13870 3309754028226,
.embedding 0 14742 2209103678632,
.embedding 0 17881 16494054616231,
.embedding 0 22931 5506597356617,
.embedding 0 13646 3308581750919,
.embedding 0 21837 4406010938473,
.embedding 621 0 4440035179846,
.embedding 691 0 5540588043590,
.embedding 486 0 3373948938536,
.embedding 34824 0 13333094187339,
.embedding 393 0 4438027118888], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_10 : Erdos1182Quick.certified 9 16 edges level17 (1318843907162808599475974688433312256,57444620706937500889318569603902138304567806926287749413898315204622947460736) :=
  ⟨by decide +kernel, [], [.embedding 33024 0 17628931499141,
.separated 0 8,
.separated 1 0,
.separated 9 7,
.separated 2 0,
.separated 3 9,
.separated 5 9,
.separated 10 2,
.embedding 0 32880 17770535452706,
.separated 11 3,
.separated 14 1,
.separated 6 13,
.separated 12 2,
.separated 0 14,
.separated 13 7,
.separated 12 0,
.separated 3 2,
.separated 10 1,
.separated 8 3,
.dominated 3,
.separated 14 5,
.separated 4 14,
.separated 12 9,
.dominated 1,
.separated 9 12,
.separated 7 6,
.dominated 0,
.separated 13 2,
.dominated 2,
.separated 11 0,
.separated 9 3,
.separated 9 1,
.separated 10 11,
.separated 1 2,
.separated 11 5,
.embedding 0 24323 9906378157548,
.separated 0 4,
.embedding 0 16140 9906447364555,
.embedding 0 383 1101897344133,
.separated 8 1,
.separated 13 3,
.separated 12 4,
.embedding 0 32640 11007244607916,
.separated 8 2,
.separated 0 3,
.separated 11 10,
.separated 1 3,
.separated 1 10,
.separated 0 15,
.embedding 0 32005 9907453016492,
.embedding 0 31497 9906380323213,
.embedding 0 39245 1103140143337,
.embedding 0 34702 2202584596745,
.separated 10 4,
.embedding 0 30470 9906445303149,
.embedding 0 28426 9906713727468,
.embedding 0 53527 1102098972841,
.embedding 0 51499 1102066467017,
.embedding 0 33119 1101897671844,
.embedding 0 33135 1101897671814,
.embedding 0 22897 1112578434278], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_11 : Erdos1182Quick.certified 9 16 edges level17 (505225093045159508025507432330429712,22004649124182672702266344722006461404169255544399479249591971814347133959200) :=
  ⟨by decide +kernel, [(12, 13), (14, 15)], [.embedding 4160 0 14502329786604,
.embedding 16388 0 16631564080233,
.embedding 4112 0 14369157483692,
.embedding 16512 0 16531670441225,
.embedding 520 0 4438093012488,
.separated 0 2,
.separated 5 3,
.separated 1 6,
.separated 1 0,
.separated 0 1,
.separated 2 0,
.dominated 2,
.separated 8 12,
.dominated 6,
.separated 5 4,
.dominated 1,
.separated 3 7,
.dominated 0,
.separated 7 4,
.separated 4 7,
.separated 0 6,
.embedding 0 8446 6599354890469,
.separated 7 3,
.separated 1 2,
.embedding 0 65026 13205260208591,
.separated 6 2,
.dominated 10,
.dominated 5,
.separated 2 6,
.dominated 3,
.embedding 0 63240 9907767546381,
.separated 11 9,
.embedding 0 32991 1103879225571,
.separated 14 8,
.embedding 0 9708 3303306272009,
.separated 12 11,
.separated 4 5,
.separated 10 8,
.embedding 0 63236 9907765513679,
.separated 3 4,
.separated 5 7,
.separated 6 1,
.embedding 0 64272 11008319362573,
.embedding 0 52568 16497384105189,
.embedding 0 2295 2204499194081,
.embedding 0 15238 14296111591683,
.embedding 0 51826 5505412503951,
.separated 10 3,
.embedding 0 64800 12107828959695,
.embedding 0 12687 3307428317325,
.embedding 0 52049 16494161831079,
.embedding 16394 0 5534606926058,
.separated 8 3,
.embedding 0 50300 4405938623599,
.embedding 5123 0 3344976616868,
.separated 8 0,
.separated 14 3,
.embedding 0 64258 11008317327823,
.embedding 0 65040 13205262243341,
.embedding 0 13740 3305283988749,
.separated 1 4,
.embedding 0 63233 9906727355917,
.embedding 43 0 2238860994756,
.embedding 2085 0 2238861158599,
.embedding 0 479 1102905091298,
.separated 7 0,
.separated 4 1,
.separated 11 1,
.separated 2 3,
.separated 11 4,
.separated 6 5,
.embedding 0 14950 2212022692294,
.embedding 0 49613 1104112262415,
.separated 10 2,
.separated 9 4,
.separated 0 7,
.separated 3 8,
.separated 5 11,
.embedding 0 50552 4410041411078,
.embedding 724 0 3341656859874,
.embedding 458 0 2242112694499,
.embedding 0 50003 1110499829250,
.embedding 0 14983 2209875243457,
.embedding 0 13500 6606033458285,
.embedding 0 12732 8802842121325,
.embedding 4129 0 6633714627813,
.embedding 0 35539 5499037163754,
.embedding 0 1263 3302903524577,
.embedding 0 735 1101798844643,
.embedding 65280 0 11318696878572], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_12 : Erdos1182Quick.certified 9 16 edges level17 (10102638955368575210987026624217088,439966677082867269117151234042898519037077735570063922406098805113781017600) :=
  ⟨by decide +kernel, [(1, 2), (3, 4), (0, 5)], [.embedding 1025 0 2236810079401,
.embedding 130 0 2236879120676,
.embedding 520 0 4438116901090,
.embedding 2049 0 2236810080425,
.embedding 0 51 2239931678857,
.embedding 66 0 2236845565252,
.embedding 32769 0 2236815163716,
.separated 12 9,
.embedding 8198 0 2236815161668,
.embedding 0 8913 7737389289738,
.separated 8 12,
.embedding 0 29 4437979693127,
.dominated 7,
.embedding 0 263 2236815147332,
.separated 14 15,
.embedding 8202 0 2237078508745,
.dominated 13,
.separated 14 13,
.embedding 0 36406 2202652907882,
.dominated 8,
.separated 12 10,
.dominated 5,
.embedding 16387 0 4437978659943,
.embedding 0 56342 12108052272237,
.separated 12 6,
.embedding 0 29409 7705520717249,
.separated 7 10,
.embedding 0 56528 16504733483176,
.embedding 0 19644 4403787962760,
.dominated 6,
.separated 9 6,
.separated 14 3,
.dominated 10,
.embedding 0 62912 14302793145643,
.separated 11 6,
.dominated 11,
.separated 13 15,
.embedding 0 46854 9906724911618,
.embedding 0 34110 2202618304681,
.embedding 4105 0 7737824449802,
.separated 15 13,
.embedding 0 30936 7705587792356,
.embedding 0 46048 15403072274632,
.embedding 0 8697 1106227174569], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_13 : Erdos1182Quick.certified 9 16 edges level17 (1318843439222374171970348813165594112,57444615611508814392711704651200111955011990804139228563316210814118166288416) :=
  ⟨by decide +kernel, [(9, 10)], [.separated 9 0,
.separated 0 10,
.separated 1 5,
.separated 9 1,
.separated 6 13,
.separated 0 6,
.separated 2 10,
.separated 4 10,
.separated 3 6,
.separated 8 3,
.separated 14 4,
.separated 11 2,
.separated 2 3,
.dominated 3,
.separated 5 2,
.separated 13 7,
.separated 7 3,
.dominated 2,
.separated 0 3,
.separated 12 3,
.separated 8 14,
.dominated 10,
.separated 14 8,
.dominated 1,
.separated 12 1,
.separated 9 4,
.separated 11 6,
.dominated 0,
.separated 8 2,
.separated 0 7,
.embedding 0 34575 1101964624010,
.dominated 8,
.embedding 0 1247 1101897411717,
.separated 1 3,
.embedding 255 0 2236776457446,
.embedding 0 30467 9906712721485,
.separated 13 3,
.separated 8 1,
.separated 2 6,
.separated 9 2,
.embedding 0 32991 1101897667720,
.embedding 0 3956 3311598282086,
.embedding 0 42705 1105357816074,
.separated 15 3,
.dominated 15,
.embedding 0 14824 4411213948103,
.embedding 0 6066 2213160428902,
.embedding 0 12747 4399565315145,
.separated 5 3,
.embedding 0 28421 9906712721516,
.embedding 0 20208 16498452439274,
.embedding 0 479 1101897409669,
.embedding 0 24326 9906713769068,
.embedding 0 10193 1114722542951,
.embedding 0 33495 1101897672872,
.embedding 0 10701 4399530713193,
.embedding 0 6574 4400603373673,
.embedding 0 47336 4404966506764,
.embedding 0 41179 1103982246146,
.embedding 0 41181 1103982246147,
.embedding 0 37054 2203492824323,
.embedding 0 16137 9906477772236,
.embedding 0 16138 9906478853548,
.embedding 0 16140 9906479902093,
.embedding 0 1943 1102000267369], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_14 : Erdos1182Quick.certified 9 16 edges level17 (1287691879123034405995643122550511096,56087701249086233563444635900366461829705389719059407893219429019602415784120) :=
  ⟨by decide +kernel, [], [.embedding 68 0 3340789858638,
.separated 12 2,
.separated 9 6,
.separated 14 6,
.separated 4 12,
.separated 13 2,
.separated 10 9,
.separated 8 3,
.separated 11 10,
.separated 15 3,
.separated 3 14,
.separated 2 15,
.separated 9 4,
.separated 14 2,
.separated 4 11,
.separated 0 11,
.separated 8 10,
.separated 13 4,
.separated 11 1,
.dominated 11,
.separated 6 14,
.separated 3 7,
.dominated 1,
.dominated 5,
.separated 15 1,
.dominated 7,
.dominated 12,
.separated 0 15,
.separated 14 5,
.separated 9 5,
.separated 10 8,
.embedding 0 52803 1101904981516,
.embedding 0 29852 14308955307364,
.separated 3 8,
.separated 10 7,
.separated 11 0,
.separated 2 13,
.embedding 0 30840 4403925299437,
.separated 4 13,
.embedding 0 33784 5502195474665,
.separated 15 0,
.embedding 0 6044 8806196226404,
.embedding 0 51832 6604758465930,
.embedding 0 32259 12096140454286,
.separated 7 3,
.separated 1 11,
.separated 5 14,
.embedding 0 50055 3299879697737,
.separated 7 10,
.separated 12 4,
.separated 1 15,
.embedding 0 51783 1101904973324,
.embedding 0 23687 2202659168673,
.separated 5 9,
.embedding 0 58693 1102977674766,
.embedding 0 63592 4404966572429,
.embedding 0 54822 2202456796685,
.embedding 16640 519 3335355073035,
.embedding 0 20293 1111567600972,
.embedding 0 12099 1111568615724,
.dominated 0,
.embedding 0 58949 1102978723342,
.embedding 0 51545 7700919850508,
.embedding 0 39482 6602518696362,
.embedding 0 42759 1103104524617,
.embedding 0 27719 1112512372066,
.embedding 0 20134 2211044625740,
.embedding 52740 0 3344003775881,
.separated 1 7,
.separated 5 7,
.separated 0 8,
.separated 1 12,
.separated 5 12,
.separated 0 13,
.separated 6 13,
.embedding 0 14584 4403824632045,
.embedding 2435 0 2237015763243,
.embedding 0 45528 4403726071303,
.embedding 0 30086 3310791140430,
.embedding 0 57671 1102983989705,
.embedding 0 42821 1102977707466,
.embedding 0 38535 2202615071048,
.embedding 0 35824 5504310456648,
.embedding 0 34631 1109253266947,
.embedding 0 31064 4403926345101,
.embedding 12307 0 2236782947853,
.embedding 0 14214 3310624356674], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_15 : Erdos1182Quick.certified 9 16 edges level17 (1318843476357854529135797656627578944,57444616015904311951945162143780224029252866237673659539544223219673699727376) :=
  ⟨by decide +kernel, [(8, 9), (9, 10)], [.separated 8 0,
.separated 0 10,
.separated 1 4,
.separated 8 1,
.separated 5 14,
.separated 0 5,
.separated 2 10,
.separated 3 10,
.embedding 34304 0 2236956844388,
.separated 12 2,
.separated 11 6,
.separated 8 3,
.separated 14 7,
.dominated 6,
.separated 1 6,
.dominated 7,
.separated 6 5,
.dominated 10,
.separated 13 1,
.separated 8 2,
.dominated 5,
.separated 4 3,
.separated 3 6,
.dominated 4,
.dominated 1,
.separated 11 4,
.separated 7 12,
.embedding 0 1263 1101863857287,
.separated 2 4,
.separated 11 5,
.dominated 2,
.embedding 0 1871 1101999152483,
.embedding 0 32513 9906756748749,
.separated 2 5,
.embedding 0 14094 9898191950155,
.embedding 0 33007 1101864116359,
.separated 0 6,
.embedding 0 31856 13208348241062,
.separated 3 5,
.embedding 0 1839 1102804523337,
.separated 4 13,
.embedding 0 32514 9906756749773,
.embedding 0 47344 5504478134540,
.embedding 0 32516 9906756750797,
.embedding 0 16631 8797341072482,
.embedding 0 16635 7697829477506,
.embedding 0 16637 6598318898307,
.separated 3 15,
.embedding 0 26375 9897150745931,
.embedding 0 26379 9897150746955,
.embedding 0 22285 9897118241099,
.embedding 0 8446 5499914565763], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_16 : Erdos1182Quick.certified 9 16 edges level17 (46286704808848601332102857979406852,2015996954223463245620180232659836970066002747812461354909505420359463401472) :=
  ⟨by decide +kernel, [(5, 6), (7, 8)], [.separated 7 6,
.separated 5 8,
.separated 12 11,
.separated 10 6,
.separated 5 10,
.separated 9 8,
.separated 7 9,
.separated 1 12,
.separated 10 14,
.separated 4 1,
.separated 13 2,
.separated 3 13,
.separated 2 3,
.separated 12 4,
.separated 9 15,
.separated 10 1,
.dominated 0,
.dominated 8,
.separated 11 13,
.dominated 6,
.separated 2 11,
.separated 9 2,
.separated 15 14,
.dominated 10,
.embedding 0 1005 1108206658886,
.separated 1 11,
.separated 14 15,
.dominated 3,
.embedding 0 7059 2210202420616,
.separated 9 4,
.embedding 0 63572 16505808306339,
.separated 4 11,
.separated 2 9,
.embedding 0 63754 17605387041860,
.separated 11 1,
.separated 15 9,
.dominated 9,
.embedding 0 43916 4409262489891,
.separated 3 11,
.separated 14 10,
.embedding 0 1011 1108271670598,
.separated 12 6,
.separated 13 11,
.embedding 0 27756 3310822505700,
.separated 9 11,
.embedding 0 29156 6605064615203,
.separated 11 2,
.separated 10 11,
.embedding 0 23666 5509812206818,
.separated 10 3,
.separated 11 12,
.embedding 0 36379 2203496857985,
.dominated 11,
.embedding 0 61794 14303835163078,
.embedding 0 8082 2210202430856,
.separated 5 12,
.separated 5 13,
.embedding 0 28236 3310820501895,
.embedding 6145 0 2244562169224,
.embedding 0 11884 3310820239750,
.separated 7 13,
.embedding 0 40722 2210202660233,
.embedding 0 60430 13198949877870,
.embedding 42 0 2240165553413,
.embedding 0 1013 1106293071016,
.embedding 0 1003 1108405889158,
.separated 7 12,
.embedding 0 27764 3304380148972,
.embedding 0 61904 14301720253896,
.embedding 0 55830 13200056093773,
.embedding 0 35723 2203655349516,
.embedding 148 0 3341859232964,
.embedding 0 1523 1106026732904,
.embedding 0 1515 1108472996998,
.embedding 0 1661 1103107529924,
.embedding 49163 0 2244628292101,
.embedding 49173 0 3345248229860], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_17 : Erdos1182Quick.certified 9 16 edges level17 (49937330414795984622392176593609216,2175010925215593465204380591894384138742087170656006779276845397153044035584) :=
  ⟨by decide +kernel, [(0, 1), (1, 2)], [.embedding 2051 0 2237011270917,
.separated 3 2,
.separated 0 3,
.separated 4 2,
.separated 0 4,
.separated 3 11,
.separated 12 3,
.separated 13 9,
.separated 7 8,
.separated 5 12,
.separated 11 7,
.separated 4 11,
.separated 8 13,
.separated 13 7,
.separated 9 12,
.separated 6 9,
.dominated 2,
.embedding 4099 0 2237044826341,
.dominated 11,
.dominated 12,
.separated 12 10,
.embedding 8195 0 2237078479077,
.dominated 13,
.separated 10 11,
.embedding 0 998 3367294478631,
.separated 3 12,
.separated 3 13,
.dominated 4,
.separated 4 12,
.dominated 3,
.separated 5 11,
.separated 9 15,
.embedding 0 1599 1101863915877,
.embedding 0 25806 4405833739374,
.separated 4 13,
.embedding 0 37686 5504338764909,
.embedding 0 1213 3332966132997,
.embedding 0 64704 16505808306536,
.separated 15 14,
.separated 14 15,
.embedding 0 735 1101897405764,
.embedding 0 23694 4410138801634,
.embedding 0 47920 5504480325965,
.embedding 0 35638 5504305211500,
.embedding 0 831 1101830361382,
.embedding 0 64536 13208572669413,
.dominated 15,
.embedding 0 21710 4405934399597,
.embedding 0 19662 4407008140396,
.embedding 0 1247 1101796840711,
.separated 8 11,
.embedding 0 63640 13209612853733,
.embedding 0 29774 4405945547234,
.embedding 0 28878 4405845931490,
.embedding 0 27790 4407018240482,
.embedding 0 26830 4406886117858,
.embedding 6145 0 6637169845356,
.embedding 0 23630 4410106294754,
.embedding 10241 0 8835052280940,
.embedding 12289 0 7735574208621,
.embedding 16415 0 2236776488422], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_18 : Erdos1182Quick.certified 9 16 edges level17 (1308460036537225441735730447442549171,56992315730841724588575210627360317514658404633578097071391839020029690058950) :=
  ⟨by decide +kernel, [(1, 2), (0, 3), (4, 5), (6, 7), (9, 10), (11, 12), (13, 14), (8, 15)], [.embedding 18 0 7774001337868,
.embedding 768 0 4443518510286,
.embedding 8208 0 4437987309929,
.embedding 0 34360 5636077495818,
.embedding 577 0 5536454552905,
.separated 11 9,
.embedding 0 297 4439026270730,
.embedding 0 12294 3381630599655,
.separated 0 15,
.separated 6 12,
.dominated 14,
.embedding 41216 0 4438254524938,
.embedding 0 9225 4444567831013,
.separated 11 6,
.embedding 0 39108 7801816917516,
.embedding 15 0 17902734610533,
.embedding 0 30264 11007076546021,
.separated 9 4,
.embedding 0 390 3376089039372,
.separated 1 8,
.embedding 0 31940 13208213794279,
.embedding 1600 0 6770186883594,
.embedding 0 34296 5504307047943], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_19 : Erdos1182Quick.certified 9 16 edges level17 (258464361427662659673498149751648478,11256864658237012950085871992283007026347866095235702486212771998716894421020) :=
  ⟨by decide +kernel, [(0, 1), (2, 3), (3, 4), (1, 5), (6, 7), (8, 9), (9, 10), (7, 11)], [.embedding 7 0 2236813226249,
.embedding 448 0 2240135147786,
.separated 6 5,
.separated 8 5,
.separated 2 11,
.separated 0 11,
.dominated 5,
.dominated 11,
.separated 6 4,
.separated 8 4,
.dominated 4,
.separated 2 10,
.separated 0 10,
.dominated 10,
.embedding 832 0 2240135274827,
.embedding 0 3043 1101868118281,
.embedding 29 0 3337365041417,
.embedding 0 7842 6665831560586,
.embedding 0 14578 7705576551621,
.embedding 0 50994 9906713803973,
.embedding 0 42780 3303137622378,
.separated 13 12,
.separated 14 12,
.separated 12 13,
.separated 15 13,
.embedding 0 22753 6631504457997,
.embedding 0 22305 6631506554189,
.embedding 0 43228 3303070450056,
.embedding 0 43676 3303305259528], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_20 : Erdos1182Quick.certified 9 16 edges level17 (1324036013401543794060754707472711680,57670775055344505029577492857624719642556707624488685658111678000344690884480) :=
  ⟨by decide +kernel, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (6, 15)], [.embedding 143 0 2236776718566,
.embedding 0 32888 5641676000320,
.embedding 0 32640 8806136757676], by decide +kernel⟩


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem conclude {n k m : ℕ} {q : ℕ × ℕ} {ge : List (ℕ × ℕ)}
    (hedges : edgesOK m n ge = true) (hc : Erdos1182Quick.certified n k ge .empty q) (s : Fin (2^k)) :
    (∃ v : Fin k, ¬s.val.testBit v.val = true ∧
      ∀ u : Fin k, s.val.testBit u.val = true → ¬edgeP q.1 u.val v.val) ∨
    (∃ x y : Fin (k+1), x ≠ y ∧ ¬EP k q.1 s.val x y ∧
      ∀ z, ¬(EP k q.1 s.val x z ∧ EP k q.1 s.val y z)) ∨
    ∃ f : Fin n ↪ Fin (k+1), ∀ i j, (gr m n).Adj i j → ¬EP k q.1 s.val (f i) (f j) := by
  obtain ⟨hrow,tw,ws,eq⟩ := hc
  have all (t : ℕ) : t < 2^k → Good n (gr m n) (fun _ => []) k q.1 t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      have bits : (Erdos1182Twins.symmetries q.1 k tw ||| coveredFast n k q.2 ge .empty ws).testBit t = true := by
        rw [eq,Nat.testBit_two_pow_sub_one]; exact decide_eq_true ht
      rw [Nat.testBit_or,Bool.or_eq_true] at bits
      rcases bits with h | h
      · exact Erdos1182Twins.symmetries_sound ht (fun l hl => ih l hl (by omega)) tw h
      · exact coveredFast_sound ht hrow (edgesOK_sound hedges) (T := .empty)
          (fun _ h => by simp [Tree.entries] at h) rfl ws h
  rcases all s.val s.isLt with h | h | h | ⟨_,h,_⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · simp at h

end Erdos1182TerminalNine
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2.H2 := by
  intro p hp s
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_0 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_1 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_2 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_3 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_4 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_5 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_6 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_7 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_8 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_9 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_10 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_11 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_12 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_13 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_14 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_15 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_16 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_17 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_18 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_19 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_20 s
