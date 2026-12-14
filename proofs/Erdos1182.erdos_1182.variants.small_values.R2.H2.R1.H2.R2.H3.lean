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
namespace Erdos1182TerminalTenB
open E1182Large Erdos1182Cubes Erdos1182Quick SimpleGraph
def edges : List (ℕ × ℕ) := [(0, 3), (0, 6), (0, 7), (0, 8), (0, 9), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 4), (2, 5), (2, 6), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9), (7, 8), (7, 9)]
abbrev level19 : Tree := .empty
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem edgeCheck : edgesOK 618970019714747783169716278 10 edges = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18_0 : Erdos1182Quick.certified 10 18 edges level19 (492282955758933788201912695948939604185602568,736726854860280391813978651872793379073331414115264964847549761698317380147177259267935019712520) :=
  ⟨by decide +kernel, [(7, 8), (9, 10)], [.embedding 2564 0 460765674223850,
.separated 0 2,
.separated 3 11,
.separated 1 0,
.separated 5 3,
.separated 6 4,
.separated 14 4,
.separated 2 3,
.separated 11 0,
.separated 3 14,
.separated 1 3,
.separated 0 1,
.separated 3 2,
.separated 6 5,
.separated 2 0,
.separated 11 2,
.separated 7 5,
.separated 3 1,
.separated 0 11,
.separated 11 3,
.embedding 0 34079 319030518353955,
.separated 6 1,
.separated 1 2,
.dominated 4,
.separated 16 6,
.separated 2 11,
.embedding 0 68715 213718010473700,
.separated 4 6,
.separated 14 3,
.embedding 0 30727 460765668817285,
.separated 2 1,
.separated 9 1,
.embedding 0 182572 637820101696012,
.embedding 0 13681 216638428723559,
.separated 1 11,
.embedding 0 133605 214439604570504,
.separated 3 5,
.embedding 0 245838 601501990406628,
.separated 5 6,
.separated 14 13,
.separated 5 9,
.embedding 0 104216 398573050311813,
.separated 7 3,
.dominated 2,
.embedding 0 141232 325661644887406,
.separated 7 2,
.separated 11 1,
.separated 9 5,
.separated 9 3,
.separated 7 13,
.separated 4 15,
.embedding 0 230824 569684806675761,
.embedding 0 27052 497082947836204,
.embedding 0 24106 461864184551788,
.separated 7 17,
.separated 12 4,
.embedding 0 173464 326005317548165,
.separated 7 0,
.embedding 0 943 142112257771715,
.embedding 0 225384 534603590341038,
.separated 9 4,
.separated 9 12,
.embedding 0 206947 430115642739153,
.separated 13 4,
.separated 15 2,
.dominated 11,
.separated 17 6,
.separated 15 4,
.separated 13 5,
.embedding 0 104209 398195089228841,
.separated 7 4,
.separated 1 6,
.separated 9 0,
.separated 16 5,
.embedding 550 0 460765674158310,
.separated 13 11,
.separated 6 2,
.separated 17 8,
.separated 15 17,
.separated 15 1,
.separated 6 16,
.embedding 0 72747 213752280027180,
.embedding 0 165300 326005545310371,
.embedding 0 14256 216878713091433,
.separated 17 5,
.embedding 0 188756 638919613333959,
.embedding 0 100146 398573243504802,
.embedding 0 141733 214439374932424,
.separated 16 10,
.separated 14 12,
.separated 9 16,
.embedding 0 227368 534775217079748,
.separated 0 5,
.separated 13 14,
.separated 15 16,
.embedding 0 50462 180388974011907,
.embedding 0 231328 569822046405993,
.embedding 51289 0 179290730111212,
.separated 12 1,
.separated 0 10,
.embedding 0 96337 465505818711585,
.embedding 0 231502 601502087793159,
.separated 1 4,
.separated 0 8,
.separated 5 12,
.separated 2 15,
.embedding 0 246060 638266778359919,
.embedding 8194 20501 460765674275052,
.embedding 16385 12374 460765171005676,
.embedding 0 37975 178155590762915,
.embedding 66053 0 460765674387690,
.embedding 0 7275 213339963003303,
.separated 12 5,
.separated 12 16,
.separated 13 17,
.embedding 0 173457 325627356399659,
.embedding 0 79457 464028677031370,
.embedding 0 96360 534603786392013,
.embedding 131779 0 355212591703303,
.embedding 0 71480 398229646120077], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18_1 : Erdos1182Quick.certified 10 18 edges level19 (3434785039788858742299421784669740586327347489,5140383646081242040474588031276859302244067641065316140923154251636435242096739943711591476126722) :=
  ⟨by decide +kernel, [], [.separated 2 0,
.separated 0 2,
.separated 3 0,
.separated 0 3,
.separated 4 0,
.separated 0 4,
.separated 5 0,
.separated 0 5,
.separated 2 1,
.separated 1 2,
.separated 6 1,
.separated 1 6,
.separated 7 1,
.separated 1 7,
.separated 8 1,
.separated 1 8,
.separated 9 0,
.separated 0 9,
.separated 6 0,
.separated 4 1,
.separated 1 3,
.separated 0 7,
.separated 8 0,
.separated 5 1,
.embedding 111 0 179290562183398,
.dominated 0,
.separated 4 5,
.separated 2 6,
.separated 5 3,
.separated 7 2,
.separated 1 5,
.separated 9 1,
.embedding 0 34391 359643785565698,
.separated 1 4,
.separated 3 1,
.separated 7 0,
.dominated 9,
.embedding 0 31524 361842451388846,
.separated 8 7,
.embedding 0 21135 360743431541154,
.separated 9 4,
.separated 6 8,
.separated 3 9,
.embedding 0 207216 253059519817262,
.embedding 0 230616 287110053011024,
.separated 0 6,
.embedding 0 217512 288209533216303,
.separated 1 9,
.separated 0 8,
.separated 15 10,
.separated 10 15,
.embedding 0 10839 359643919881602,
.separated 13 11,
.separated 11 13,
.embedding 0 54924 360742972297709,
.separated 17 16,
.separated 16 17,
.embedding 0 44628 359643460670924,
.separated 14 12,
.separated 12 14,
.embedding 0 4549 465197882426380,
.dominated 1,
.embedding 0 196827 287110512320034,
.separated 8 2,
.separated 4 3,
.separated 3 4,
.embedding 0 156730 497048316619983,
.separated 6 2,
.separated 7 6,
.embedding 70656 0 465197949404681,
.embedding 0 104505 426645212676301,
.separated 3 5,
.separated 6 7,
.separated 7 8,
.separated 5 9,
.embedding 197127 0 601502963544330,
.embedding 0 156870 636686261795083,
.embedding 137216 0 463033518797354,
.embedding 20547 0 460765475090698,
.separated 5 4,
.separated 4 9,
.embedding 34051 0 566318591226122,
.embedding 10371 0 425581069418794,
.separated 8 6,
.separated 2 7,
.separated 9 3,
.separated 2 8,
.embedding 0 3671 359643919783298,
.embedding 0 105016 463031874662736,
.separated 9 5,
.embedding 0 104900 465196540249388,
.embedding 0 67833 599406180245892,
.embedding 0 132538 635655671719269,
.embedding 0 157570 530342677652808,
.embedding 0 105105 564461896769861,
.embedding 1020 0 250792876777673,
.embedding 0 157450 530342677652804,
.embedding 0 104777 599646369485095,
.embedding 183 0 284843679465702,
.embedding 0 156898 635895860926696,
.embedding 0 105153 564461896769863,
.embedding 287 0 320028184655109,
.embedding 0 156954 635895928038564,
.embedding 0 104477 564462131646565,
.embedding 739 0 214475038077224,
.embedding 0 156838 530342912530536,
.embedding 0 104625 599646470152389,
.embedding 843 0 144106193240329,
.embedding 0 156718 530342912530532,
.embedding 0 104525 564462131646567,
.embedding 915 0 179290565329161,
.embedding 0 102969 462929164518724,
.embedding 0 100921 426645314356549,
.embedding 0 100805 601467665137959,
.embedding 0 72249 426645413872966,
.embedding 0 37797 458599841438216,
.embedding 0 35685 423415502903815,
.embedding 0 156998 636686228237614,
.embedding 0 39481 426645447426250], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18_2 : Erdos1182Quick.certified 10 18 edges level19 (5763000924217431985662599557325875112422424588,8624843116817537618387762005045459024146638719158577864713217145199567531481993554672716063282184) :=
  ⟨by decide +kernel, [], [.embedding 192 0 251892458719530,
.embedding 288 0 216708086696234,
.separated 0 5,
.separated 2 8,
.separated 1 6,
.separated 3 7,
.separated 9 0,
.separated 4 3,
.separated 0 1,
.separated 3 2,
.separated 1 0,
.separated 2 3,
.separated 3 4,
.separated 4 2,
.separated 7 3,
.separated 6 1,
.separated 0 6,
.separated 2 7,
.separated 1 5,
.separated 3 8,
.separated 5 0,
.separated 8 2,
.separated 0 9,
.separated 9 1,
.dominated 4,
.dominated 9,
.separated 2 4,
.separated 1 9,
.embedding 131616 0 636790585465224,
.dominated 2,
.embedding 0 8383 216638489366978,
.separated 7 2,
.embedding 15 0 216673961719939,
.dominated 3,
.separated 8 3,
.separated 5 1,
.embedding 0 6995 424446457623847,
.separated 17 0,
.separated 6 0,
.dominated 0,
.embedding 896 0 357445575051564,
.embedding 112 0 357445572954348,
.embedding 0 16815 323291016597986,
.embedding 0 158100 533366261106988,
.dominated 7,
.dominated 8,
.separated 1 4,
.separated 16 14,
.separated 14 5,
.dominated 1,
.dominated 6,
.separated 4 0,
.separated 9 5,
.dominated 5,
.separated 11 6,
.separated 10 7,
.separated 14 15,
.separated 15 14,
.embedding 0 255 107786806726918,
.embedding 0 104034 464062768497995,
.separated 6 3,
.embedding 0 92769 428844003083598,
.embedding 0 180579 529999242445382,
.embedding 0 234824 577381120657643,
.embedding 0 223396 543261865855180,
.separated 8 1,
.embedding 0 234658 575113441920269,
.separated 12 8,
.embedding 0 169368 568585026455851,
.separated 6 5,
.separated 5 6,
.embedding 0 223553 540994189215022,
.separated 9 6,
.embedding 0 74940 497082677079589,
.embedding 0 140963 494814768737862,
.separated 16 2,
.separated 13 9,
.separated 8 7,
.separated 13 10,
.separated 11 12,
.separated 12 11,
.embedding 0 138051 424446025610823,
.embedding 0 72476 426713836467749,
.separated 10 9,
.separated 11 4,
.separated 10 13,
.separated 14 8,
.separated 7 8,
.separated 15 8,
.embedding 0 223556 541062843648238,
.separated 7 0,
.separated 11 9,
.separated 17 10,
.embedding 0 234664 575182096353485,
.embedding 0 223393 543193211421964,
.separated 5 2,
.separated 13 5,
.embedding 0 234818 577312466224427,
.embedding 0 91244 604834814733550,
.embedding 0 137811 424446155634247,
.separated 16 10,
.embedding 65936 0 431182004698414,
.separated 12 4,
.separated 10 5,
.separated 17 4,
.separated 16 5,
.separated 16 6,
.separated 13 7,
.separated 4 8,
.separated 16 9,
.embedding 0 215365 540961368783081,
.separated 5 3,
.separated 8 6,
.separated 4 7,
.separated 5 7,
.separated 6 8,
.separated 16 11,
.separated 17 14,
.embedding 0 169362 568516374244653,
.separated 7 1,
.separated 6 2,
.separated 9 4,
.separated 7 5,
.separated 12 6,
.separated 11 8,
.separated 4 9,
.separated 17 11,
.embedding 0 103530 464062966678763,
.embedding 0 92261 428844233770222,
.separated 8 0,
.separated 15 1,
.separated 12 9,
.embedding 0 117324 605934192148812,
.embedding 0 104040 464131420897611,
.embedding 0 92772 428912655514958,
.embedding 0 158097 533297608866092,
.embedding 0 221349 543160392036552,
.embedding 0 16847 289206122615266,
.embedding 1113 0 391496374429926,
.embedding 17158 0 320027816864007,
.embedding 4153 0 461865051531463,
.embedding 20614 0 320028118855943,
.embedding 2102 0 425581134264519,
.embedding 34825 0 637786979316008,
.embedding 8278 0 495949878407398,
.embedding 40969 0 637786912209161,
.embedding 0 141717 636652104333605,
.embedding 0 68213 355177098101926], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18_3 : Erdos1182Quick.certified 10 18 edges level19 (268927570482155226033025264074719895859814656,402457592254341025782158955776650048129219031793792351557000497372471397385378281159760718037184) :=
  ⟨by decide +kernel, [(6, 7), (8, 9)], [.embedding 4100 0 390396998204836,
.separated 11 2,
.separated 4 12,
.separated 0 4,
.separated 5 12,
.separated 6 2,
.separated 1 4,
.separated 10 5,
.separated 4 11,
.separated 0 5,
.separated 5 0,
.separated 1 5,
.separated 11 4,
.separated 12 5,
.separated 10 3,
.separated 4 1,
.separated 8 0,
.separated 10 15,
.separated 3 10,
.separated 11 14,
.separated 5 1,
.dominated 5,
.separated 5 10,
.separated 6 4,
.dominated 3,
.dominated 2,
.separated 4 0,
.separated 2 11,
.separated 8 2,
.dominated 0,
.dominated 1,
.separated 6 1,
.separated 1 12,
.embedding 0 88099 428879898852771,
.separated 0 1,
.separated 1 0,
.embedding 0 131571 216844654085698,
.embedding 65617 0 179290461742316,
.embedding 0 46099 392595981613476,
.embedding 0 160305 634899558537389,
.separated 8 5,
.separated 0 12,
.embedding 0 169186 569616320874763,
.separated 6 3,
.separated 8 3,
.embedding 0 202962 603701147781388,
.embedding 0 2967 179254891717001,
.separated 6 5,
.embedding 0 101580 602635526095115,
.separated 8 4,
.embedding 0 156564 362358044593326,
.embedding 3184 0 179290428024166,
.embedding 0 145185 499213151947083,
.embedding 0 154385 533297978853708,
.separated 12 0,
.embedding 0 230100 289790346431664,
.embedding 16658 0 179290428123436,
.embedding 0 214182 604834718271563,
.separated 4 9,
.embedding 4456 0 460765404734667,
.separated 17 4,
.separated 6 16,
.embedding 0 28428 532266750458187,
.embedding 4419 0 460765473946859,
.embedding 0 80931 469526340912578,
.embedding 0 56355 469526307357154,
.embedding 0 213956 636857961987400,
.separated 8 14,
.separated 6 15,
.embedding 0 230128 642355621828784,
.separated 15 7,
.separated 2 1,
.embedding 0 2028 215744867806473,
.separated 17 14,
.embedding 0 125962 434857303292996,
.separated 13 17,
.embedding 0 174617 498216519354412,
.separated 2 0,
.embedding 0 130080 469903831767504,
.separated 8 7,
.separated 13 9,
.separated 15 13,
.separated 11 16,
.separated 3 1,
.separated 8 13,
.separated 10 13,
.separated 4 6,
.embedding 0 214565 534466043365419,
.embedding 0 130064 470968982607344,
.separated 12 1,
.separated 17 13,
.separated 14 17,
.embedding 8546 0 495949776791846,
.embedding 33121 0 566318554522854,
.separated 13 0,
.separated 6 17,
.separated 0 2,
.separated 3 9,
.separated 14 11,
.separated 16 11,
.separated 12 14,
.separated 16 14,
.separated 12 16,
.separated 8 17,
.embedding 0 156592 644623295289518,
.embedding 0 213924 636823634749743,
.embedding 0 172952 637888786606382,
.embedding 0 213732 636823700809999,
.embedding 0 235666 603700846840332,
.embedding 1347 0 320027949902054,
.embedding 2371 0 179290461579497,
.embedding 0 125961 434788581786660,
.embedding 0 2719 179255061651778,
.separated 15 1,
.separated 3 2,
.separated 5 9,
.embedding 0 172760 637888852666638,
.embedding 0 234658 569615986379307,
.embedding 0 99022 289240482589220,
.embedding 0 174234 568585194260556,
.embedding 68913 0 179290595960166], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18_4 : Erdos1182Quick.certified 10 18 edges level19 (142693461622515358845322465489245752021508385,213547878857141747871524039641990046981545881073792258784496092591650041552261613270904084976642) :=
  ⟨by decide +kernel, [(3, 4), (2, 5), (7, 8), (6, 9)], [.embedding 2176 0 214818670061063,
.embedding 3 0 214474937381192,
.embedding 16456 0 533403338720551,
.embedding 131140 0 640020432437543,
.embedding 8324 0 499282808942920,
.embedding 32840 0 568586603546919,
.separated 12 11,
.separated 3 6,
.separated 2 7,
.separated 17 11,
.separated 16 13,
.separated 10 16,
.separated 16 10,
.dominated 10,
.separated 10 15,
.separated 6 3,
.dominated 12,
.dominated 1,
.separated 12 14,
.separated 13 15,
.separated 15 13,
.embedding 0 14962 359987360733634,
.embedding 0 17381 214439672757543,
.separated 16 15,
.separated 14 12,
.embedding 0 35623 214439405423114,
.separated 2 6,
.embedding 0 66521 180354879407399,
.embedding 8576 0 498217859238183,
.embedding 0 217490 635792738792751,
.separated 3 7,
.embedding 60 0 215608504658152,
.embedding 0 16829 325490341756100,
.separated 7 0,
.embedding 0 237969 599508855109936,
.embedding 0 115974 565462006246886,
.embedding 0 44641 388368230203724,
.separated 10 13,
.embedding 0 19302 214473863835977,
.dominated 0,
.embedding 0 136090 180389205690666,
.embedding 0 74586 180389070551369,
.separated 14 1,
.separated 11 17,
.separated 6 2,
.dominated 5,
.separated 2 0,
.embedding 204 0 71712167503110,
.separated 15 10,
.separated 17 12,
.embedding 0 33766 214473998942503,
.embedding 0 20261 214817637213537,
.embedding 0 146001 458737006889292,
.separated 15 16,
.embedding 0 116130 565423962107183,
.embedding 0 164275 325489941547590,
.separated 0 4,
.separated 12 17,
.embedding 0 2655 359574866659716,
.embedding 0 144153 180354512664009,
.separated 14 17,
.embedding 137228 0 496293575731440,
.separated 13 0,
.embedding 41028 0 566456097225096,
.dominated 4,
.separated 17 8,
.separated 2 1,
.separated 2 11,
.separated 7 17,
.embedding 0 205594 180904473700930,
.separated 3 12,
.embedding 0 11890 359918710494594,
.embedding 0 495 71571678204104,
.separated 6 1,
.separated 11 5,
.separated 6 11,
.separated 2 15,
.embedding 0 33183 325490006198788,
.embedding 0 24162 424652113886539,
.embedding 0 79442 495020890572107,
.separated 13 4,
.separated 16 14,
.embedding 0 182533 529178156085766,
.embedding 960 0 359644531134758,
.embedding 0 52006 214920545479170,
.embedding 0 180627 326074057099311,
.embedding 1037 0 215608506756424,
.embedding 0 11859 360021478475819,
.separated 11 15,
.embedding 0 237849 599371554570414,
.embedding 9228 2657 359954065330624,
.separated 3 1,
.separated 7 14,
.embedding 0 210456 507012545326257,
.embedding 0 182689 529140078424368,
.embedding 0 36646 214783244969346,
.embedding 0 14947 359952726558765,
.embedding 0 143643 180938660579373,
.embedding 0 136025 180354744399177,
.embedding 41096 0 497152707347015,
.embedding 33984 2597 214818534793728,
.embedding 0 115121 326005819643361,
.embedding 0 36135 214954801498155,
.separated 3 0,
.separated 11 0,
.separated 14 16,
.embedding 0 56868 434410418091215,
.embedding 0 144154 180767173191106,
.separated 6 0,
.separated 10 1,
.separated 17 4,
.separated 14 5,
.separated 15 5,
.separated 3 13,
.embedding 0 217370 635655438253229,
.embedding 0 13923 359918366819405,
.embedding 0 7793 359953102738785,
.embedding 0 82355 325524301252134,
.embedding 0 74649 180354879538474,
.separated 1 4,
.separated 15 8,
.separated 6 10,
.separated 17 15,
.embedding 0 229810 326040077638210,
.embedding 0 35557 214417937873959,
.embedding 33985 0 252991906523404,
.embedding 0 13937 360021752977825,
.embedding 0 2021 214439537454408,
.embedding 0 34726 214473998975274,
.embedding 0 18150 214416863084615], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18_5 : Erdos1182Quick.certified 10 18 edges level19 (52703503252108486964391972943818173164027905,78874246356489389550361408419729581045717169004411756668097162633844596413220854966789014490114) :=
  ⟨by decide +kernel, [(7, 8), (6, 9), (12, 13)], [.embedding 1025 0 359644527013037,
.embedding 65540 0 359645039476164,
.embedding 224 0 324460154921165,
.separated 1 8,
.separated 6 1,
.separated 1 9,
.separated 7 1,
.separated 4 0,
.embedding 640 0 355383919452333,
.separated 0 15,
.embedding 0 535 355383920492685,
.separated 17 1,
.separated 11 14,
.separated 12 17,
.separated 11 7,
.separated 10 9,
.separated 5 0,
.separated 16 1,
.separated 10 15,
.embedding 0 232834 646581766897963,
.dominated 8,
.embedding 0 62213 506909498523754,
.separated 15 10,
.separated 14 0,
.separated 11 3,
.embedding 0 43429 325489942605934,
.separated 3 11,
.separated 4 14,
.embedding 0 126480 615005202954412,
.separated 12 8,
.separated 15 0,
.embedding 0 78785 506909731112264,
.separated 12 9,
.separated 5 15,
.separated 0 14,
.embedding 0 216642 610297848610124,
.embedding 0 230818 565355549607496,
.separated 10 5,
.embedding 0 79430 360124588166509,
.separated 6 10,
.embedding 0 26189 359574834490478,
.separated 4 11,
.embedding 0 257280 651426731009579,
.embedding 0 9021 106790345062597,
.embedding 0 144197 506909498361959,
.separated 14 11,
.separated 11 4,
.separated 6 12,
.embedding 0 3389 215676157535585,
.separated 5 4,
.embedding 0 90709 359575113417829,
.embedding 0 172453 325490252990566,
.separated 3 0,
.separated 15 16,
.embedding 0 85560 392938039847119,
.embedding 0 1998 143039766244680,
.embedding 0 25179 359574767372462,
.separated 17 5,
.embedding 4298 0 460937035719946,
.embedding 208 0 360744038636717,
.embedding 0 75350 359712622229858,
.separated 6 0,
.separated 16 4,
.separated 11 16,
.embedding 0 255504 615005203019952,
.embedding 0 43405 325490007617646,
.separated 7 0,
.separated 2 1,
.separated 7 12,
.separated 12 14,
.embedding 0 83534 359609201212963,
.embedding 0 26197 359574801984622,
.embedding 0 178562 643489394540621,
.embedding 0 216120 434478965639311,
.embedding 0 41387 325489906944206,
.embedding 20492 0 497083919676744], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18_6 : Erdos1182Quick.certified 10 18 edges level19 (1083780482717591282601013575545729344246136883,1621943118950875630306274945513938082771145364036278405881836033592597346151106377869748561413126) :=
  ⟨by decide +kernel, [(1, 2), (0, 3), (5, 6), (4, 7)], [.separated 4 2,
.separated 1 6,
.separated 5 3,
.separated 0 7,
.separated 0 14,
.separated 5 2,
.separated 10 14,
.separated 4 10,
.separated 1 11,
.separated 11 3,
.separated 8 17,
.separated 0 6,
.separated 1 7,
.separated 4 3,
.separated 0 8,
.dominated 3,
.separated 5 9,
.separated 8 2,
.dominated 6,
.dominated 2,
.separated 14 10,
.dominated 7,
.separated 9 7,
.separated 4 8,
.separated 10 5,
.separated 17 8,
.dominated 11,
.separated 16 8,
.separated 1 15,
.embedding 0 12665 461829517326630,
.dominated 13,
.separated 15 9,
.dominated 12,
.separated 14 11,
.separated 5 16,
.separated 15 4,
.separated 17 9,
.embedding 0 42390 179289559939371,
.embedding 0 72297 215539116455244,
.embedding 0 12921 497013889414470,
.separated 16 0,
.separated 9 17,
.separated 11 15,
.separated 17 1,
.embedding 0 138342 214473964598636,
.embedding 0 29081 180354611068361,
.separated 14 3,
.embedding 0 183684 531373530623500,
.separated 13 0,
.embedding 0 42102 390395621261766,
.embedding 895 0 144106056918216,
.separated 12 8,
.embedding 0 206440 359746499069387,
.embedding 0 88457 321091931782572,
.embedding 0 88361 426645112997289,
.embedding 0 26009 287007245315209,
.embedding 0 84873 532198164310316,
.embedding 0 200296 606037103685963,
.embedding 0 79977 215538982110668,
.embedding 0 6041 287007375273097,
.separated 10 16,
.embedding 0 142438 214473931045259,
.embedding 0 59032 360811650891211,
.embedding 0 167206 636686193668457,
.embedding 0 9115 287007340693642,
.embedding 0 21147 287007210702986], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18_7 : Erdos1182Quick.certified 10 18 edges level19 (1563255201643284660930831731066793546243776801,2339504517817360518660951117945508930971944867174656332046961032999541439890529256715869791662082) :=
  ⟨by decide +kernel, [], [.embedding 20 0 538934043324612,
.embedding 40 0 538968370588835,
.embedding 3 0 493890279193672,
.separated 6 0,
.separated 8 1,
.embedding 32784 0 391599590188554,
.separated 7 0,
.separated 0 4,
.separated 1 3,
.separated 12 17,
.separated 10 11,
.separated 2 1,
.separated 3 1,
.separated 5 0,
.separated 9 1,
.separated 14 15,
.separated 17 15,
.separated 1 9,
.separated 0 5,
.separated 13 16,
.dominated 1,
.embedding 0 141473 429293801277002,
.separated 11 10,
.separated 17 5,
.dominated 0,
.separated 16 13,
.embedding 0 70235 180766960322082,
.separated 4 0,
.separated 15 14,
.embedding 0 34139 251067188283905,
.embedding 0 209946 612496935824558,
.embedding 0 24113 538795197216102,
.separated 9 0,
.separated 8 3,
.embedding 0 12859 357788465366466,
.embedding 0 164301 572880323856644,
.embedding 0 210982 648780852015309,
.separated 1 2,
.separated 6 1,
.embedding 36864 1113 391599464104256,
.embedding 352 0 569651789012268,
.separated 7 6,
.embedding 0 117833 575079247758572,
.separated 0 6,
.separated 8 0,
.separated 17 12,
.embedding 76 0 390465687367914,
.embedding 0 35239 285186442070529,
.embedding 8289 0 499283044834698,
.embedding 0 237958 642183754891811,
.embedding 6144 8742 499283927577856,
.embedding 656 0 536666303894860,
.embedding 0 52277 529277752185963,
.embedding 132096 65866 605970876385440,
.separated 1 8,
.separated 16 4,
.embedding 0 160294 499247177350563,
.embedding 0 115993 391460744054277,
.separated 7 1,
.embedding 140 0 426715211345162,
.embedding 40960 2213 425718717890880,
.embedding 0 94298 463478884613346,
.embedding 0 21053 538795430851747,
.separated 8 2,
.dominated 16,
.separated 5 1,
.separated 2 0,
.separated 9 2,
.embedding 0 7733 527973255359811,
.embedding 9984 0 538040697621892,
.embedding 0 101825 572880059778408,
.embedding 6912 0 538075023806819,
.separated 0 7,
.embedding 0 233802 605899904696900,
.embedding 0 54361 391460840551911,
.embedding 0 166693 425545637906950,
.embedding 131217 0 642219420161417,
.embedding 0 79386 462963354316330,
.separated 9 3,
.separated 6 7,
.embedding 6144 16945 538934017994880,
.embedding 0 11173 425545869605192,
.embedding 0 233674 605899937202756,
.separated 17 6,
.embedding 3086 0 391530369490314,
.embedding 0 182437 425545670576646,
.embedding 0 225330 506943921274065,
.embedding 0 28209 538795164678533,
.separated 7 5,
.embedding 2064 21001 538934010839398,
.embedding 81932 0 390843672700426,
.embedding 0 60037 425545572039144,
.embedding 0 5977 391461008094535,
.dominated 17,
.embedding 0 24101 539173490898017,
.embedding 1632 0 394863629048137,
.separated 9 12,
.embedding 0 209482 460180148529390,
.embedding 0 71282 462963256667686,
.embedding 36876 0 390877898222057,
.embedding 0 28794 462963456851396,
.embedding 0 94746 462963327155652,
.embedding 0 94266 462963457179076,
.embedding 0 52281 529243391400076,
.embedding 53312 1561 391599455814112,
.embedding 8972 0 537800172122443,
.embedding 0 100121 391460743890437,
.embedding 0 159910 499797160541442,
.embedding 0 239878 281788008643148,
.embedding 0 183681 576178562255147,
.embedding 7200 16921 538934012686688,
.embedding 9216 4634 463034368997600,
.embedding 47104 0 505985180975432,
.separated 5 4,
.separated 13 4,
.separated 12 5,
.embedding 0 116297 391460809065994,
.embedding 2288 0 428982887779815,
.embedding 9856 0 431113191828681,
.embedding 18576 0 431113187628521,
.embedding 131852 0 574084190023979,
.embedding 0 59557 425545702062568,
.embedding 17504 0 394863629048297,
.embedding 0 28185 539139096590465,
.embedding 34912 0 428914300657162,
.separated 9 10,
.separated 9 11,
.embedding 0 116489 391460744054282,
.embedding 0 230864 606140290897416,
.embedding 0 229594 605899936940612,
.embedding 1424 0 392664742076714,
.embedding 67856 0 392664744177898,
.embedding 132384 0 428914301709578,
.embedding 0 57765 422317094616329,
.embedding 67584 33217 573087732215936], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18_8 : Erdos1182Quick.certified 10 18 edges level19 (11239577539411639924090265172804429666160610546,16820963826334802798344765221295548115838083676377457018919574751017190896079750996319184424575284) :=
  ⟨by decide +kernel, [(4, 5), (10, 17)], [.embedding 768 0 289241665284684,
.separated 6 8,
.separated 7 9,
.embedding 9217 0 283915905841740,
.separated 14 6,
.separated 2 16,
.separated 3 15,
.separated 13 7,
.separated 16 0,
.separated 15 1,
.embedding 0 131521 289241672614252,
.separated 11 13,
.separated 4 17,
.separated 1 11,
.separated 0 16,
.separated 1 15,
.separated 15 11,
.separated 0 1,
.separated 10 2,
.separated 16 9,
.separated 13 14,
.separated 15 8,
.embedding 0 229948 216741618158928,
.embedding 0 108838 578446634299686,
.embedding 0 131395 248765900816748,
.embedding 2128 0 356483540272619,
.separated 4 14,
.embedding 2053 0 249659243546988,
.separated 14 5,
.embedding 0 213609 356276515674351,
.separated 8 6,
.dominated 11,
.separated 12 16,
.embedding 0 221748 217188051405283,
.separated 10 1,
.embedding 0 132462 645722737447010,
.separated 4 9,
.separated 12 0,
.separated 16 2,
.embedding 0 63778 578789903407180,
.embedding 16394 0 354181868659052,
.embedding 0 132781 645757097217153,
.separated 6 12,
.separated 10 0,
.embedding 0 96801 615039461955629,
.embedding 0 143782 320027155306920,
.embedding 0 181048 216741618132303,
.separated 11 7,
.separated 14 12,
.separated 9 5,
.separated 12 14,
.separated 13 5,
.separated 4 13,
.embedding 0 151240 359677786825292,
.embedding 0 205116 216707425178057,
.embedding 8768 0 289241834269099,
.embedding 98307 0 470661256724007,
.embedding 0 132291 289241967273996,
.separated 16 12,
.embedding 0 96323 470625607530735,
.separated 4 8,
.separated 12 8,
.embedding 0 133090 645688313845831,
.embedding 650 0 356311971216651,
.separated 11 9,
.embedding 0 145543 284120912972163,
.separated 15 3,
.separated 3 11,
.embedding 8197 0 283778466913869,
.embedding 15 0 249659243705700,
.embedding 0 199273 356276648876423,
.embedding 0 125480 614764613482828,
.embedding 0 132775 645688508880961,
.embedding 0 133068 645653919501604,
.embedding 0 141766 283983689101415,
.separated 0 14,
.embedding 5141 0 647682447480071,
.embedding 0 188728 217153657096644,
.embedding 21584 0 468633729254760,
.embedding 0 200233 356276648876427,
.separated 9 7,
.embedding 0 63780 578790379264387,
.separated 7 11,
.embedding 0 138178 289240324319657,
.embedding 0 137867 246704266103204,
.separated 1 0,
.separated 11 1,
.embedding 5120 2243 289241665259936,
.embedding 17490 0 354284515772904,
.embedding 0 188724 216707455598089,
.embedding 16709 0 320028121054475,
.separated 10 3,
.embedding 37893 0 389331580100173,
.embedding 54336 0 434549235727428,
.embedding 0 119337 614764843119942,
.embedding 2314 0 286114919821674,
.embedding 4629 0 357445645406797,
.separated 1 17,
.embedding 0 96808 615039868672420,
.embedding 5208 0 468530641812844,
.separated 10 4,
.separated 14 13,
.embedding 0 112684 616207722385516,
.embedding 18816 0 289241666502059,
.embedding 24768 0 289241834274219,
.embedding 27 0 354181872754855,
.embedding 0 152259 247665411046474,
.embedding 0 92713 614764613351745,
.embedding 0 205620 216707258427694,
.embedding 70801 0 395997173320234,
.embedding 0 125488 614798943858894,
.embedding 21768 0 394863503280618,
.embedding 17425 0 538899417285991,
.embedding 17666 0 536803570759018,
.embedding 66583 0 389331580132933,
.embedding 69781 0 284946698111565,
.embedding 70669 0 469595922668804], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18_9 : Erdos1182Quick.certified 10 18 edges level19 (11063429254802595195965716992329588055998464,16557091581753479806541079148051885380436972453356869437572795786874661810149171979437411089408) :=
  ⟨by decide +kernel, [(1, 2), (3, 4), (10, 11), (12, 13), (16, 17)], [.embedding 1026 0 180390076884163,
.embedding 4097 0 214475044202724,
.separated 3 2,
.embedding 536 0 180390044351590,
.separated 5 9,
.separated 15 8,
.separated 9 5,
.separated 14 9,
.separated 6 8,
.separated 8 0,
.embedding 1025 0 251927089751234,
.separated 1 4,
.embedding 0 147040 507253407066502,
.separated 8 6,
.separated 12 6,
.embedding 32840 0 568586127515881,
.embedding 0 8767 214473723286666,
.embedding 0 159056 434616920160741,
.embedding 224 0 284843510865066,
.separated 12 15,
.embedding 0 16735 180354470616169,
.separated 14 10,
.separated 3 14,
.separated 16 7,
.embedding 0 41559 107786708465834,
.separated 14 0,
.embedding 0 261120 652388670587277,
.embedding 0 14454 252956533796973,
.separated 15 13,
.separated 9 0,
.embedding 0 189061 574220018464815,
.embedding 0 11381 253059543742507,
.embedding 0 52505 537798894829739,
.embedding 16418 0 531134081933514,
.dominated 8,
.embedding 65798 0 284843892189476,
.embedding 0 47686 506943789084778,
.embedding 520 87 107890892669128,
.separated 7 1,
.embedding 0 216368 434616470673905,
.embedding 0 48676 507081089499467,
.embedding 0 2526 180560461176937,
.separated 9 14,
.embedding 0 8950 107958337216746,
.embedding 65566 0 180390279226470,
.embedding 0 212016 434754011338193,
.separated 7 3,
.embedding 0 703 107786738669736,
.embedding 0 27960 434444773603497,
.embedding 4296 0 288142279288965,
.separated 8 15,
.embedding 160 350 180389707785318,
.embedding 0 224896 652526339111179,
.embedding 0 15728 394930972730765,
.embedding 258 61 180389904941288,
.embedding 0 148889 537799039404193,
.embedding 33376 0 214475004363076,
.separated 10 5,
.embedding 0 61959 574014059134061,
.embedding 0 184192 650121188878859,
.embedding 0 168583 574014272850017,
.separated 0 5,
.embedding 4364 0 144106260276421,
.embedding 4546 0 320028121678052,
.embedding 0 33679 282643380315242,
.embedding 0 212036 507253026786705,
.embedding 0 85112 434444849890470,
.embedding 65722 0 180390279226563,
.embedding 65742 0 250759023371365,
.embedding 81961 0 288210662500527,
.embedding 98371 0 289241523856496,
.embedding 0 8894 107958336168106,
.embedding 192 574 107890658781351], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18_10 : Erdos1182Quick.certified 10 18 edges level19 (143825636718216739478356113245193391747117824,215242586354487844031337128252433054791080682501425417020374858899071474793010585486338958807040) :=
  ⟨by decide +kernel, [(2, 3), (4, 5), (7, 8), (6, 9)], [.embedding 2112 0 144106260312392,
.embedding 16385 0 144106260315464,
.embedding 1044 0 214474901728488,
.separated 1 11,
.separated 13 0,
.embedding 131073 0 144106227845415,
.embedding 0 2315 143041076986119,
.embedding 24 0 143040975279495,
.separated 1 12,
.separated 10 0,
.separated 11 0,
.separated 6 14,
.separated 14 13,
.separated 0 13,
.separated 15 12,
.separated 14 10,
.separated 12 1,
.separated 15 4,
.embedding 0 83561 359918328123599,
.separated 13 14,
.embedding 0 184908 542162733580423,
.embedding 0 256288 578961869937039,
.separated 10 12,
.separated 2 14,
.embedding 0 74609 216638527325513,
.separated 1 10,
.separated 0 11,
.embedding 0 67151 359574841476163,
.separated 10 15,
.separated 13 10,
.embedding 0 11571 494814870483110,
.embedding 0 162060 646616194726029,
.embedding 0 5739 248524092847430,
.separated 14 3,
.separated 7 5,
.separated 10 14,
.embedding 0 251400 542643594006896,
.separated 12 10,
.embedding 0 132045 144070794365223,
.separated 15 8,
.embedding 0 150285 144448408856879,
.embedding 0 21114 359609126829477,
.separated 13 11,
.embedding 0 112176 610400998012110,
.separated 11 14,
.separated 16 17,
.separated 11 1,
.embedding 0 252424 542677813209488,
.embedding 0 4943 107786906449191,
.embedding 0 141737 325489906895238,
.embedding 0 7751 458565205995754,
.separated 4 7,
.separated 12 11,
.embedding 7312 0 283847321488742,
.embedding 0 70266 359609396544708,
.embedding 0 75569 216638396253545,
.embedding 32982 0 284843847328996,
.embedding 33990 0 179290734175466,
.embedding 0 42547 393797197899854,
.embedding 0 154700 542162655194252,
.embedding 0 123312 578515302137032,
.embedding 3204 0 391496372463848,
.embedding 0 21101 359643450153101], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18_11 : Erdos1182Quick.certified 10 18 edges level19 (218044171901385154751391733196812272543732000,326317660356003844809006176069317790232887864725390181256889090994314661977442517273304117800960) :=
  ⟨by decide +kernel, [(0, 1), (4, 5), (6, 7), (9, 10), (8, 11), (12, 13), (14, 15)], [.embedding 16641 0 289241656835466,
.embedding 4609 0 216673924035945,
.embedding 84 0 287042633576682,
.separated 3 1,
.embedding 0 1067 213478501908809,
.embedding 96 0 213478508207241,
.separated 0 2,
.separated 2 1,
.separated 8 13,
.separated 0 3,
.separated 9 7,
.separated 12 5,
.separated 14 6,
.separated 14 13,
.separated 3 15,
.embedding 0 76198 432211185146126,
.separated 12 15,
.dominated 1,
.embedding 776 0 396993696639143,
.embedding 0 1585 216673963868297,
.separated 2 13,
.embedding 0 255112 580061450772622,
.embedding 88 0 252957807750313,
.embedding 0 69570 289240388060554,
.embedding 0 51399 289274940895311,
.separated 17 16,
.embedding 0 194820 506978526185993,
.embedding 0 14646 432279904521421,
.separated 4 11,
.separated 2 14,
.separated 6 9,
.embedding 0 50890 398263763603727,
.separated 16 17,
.embedding 0 243752 507493510328464,
.separated 12 2,
.separated 3 12,
.dominated 13,
.embedding 0 14770 432279904526541,
.embedding 196623 0 601502963544324,
.separated 9 14,
.embedding 0 50914 398263763605775,
.embedding 0 120512 579683264869642,
.separated 4 12,
.embedding 0 134962 216672655264105,
.embedding 0 69059 289206028322178,
.embedding 0 6567 432142603793475,
.embedding 0 69318 289240583095690,
.embedding 12291 0 216674029877636,
.separated 8 5,
.embedding 0 162096 507046812597449,
.embedding 0 134451 216638296574025,
.embedding 332 0 248765885026698,
.embedding 540 0 178328456007017,
.embedding 0 127032 507012919281157,
.embedding 0 254596 580026987260014,
.embedding 0 134458 216672850299241,
.embedding 0 69315 289206031467594], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18_12 : Erdos1182Quick.certified 10 18 edges level19 (4317699221802934565938591235141627968183877662,6461698322089760396622820700983826482004031815903310228528972214717470895289043278208178427326476) :=
  ⟨by decide +kernel, [(0, 1), (2, 3), (5, 6), (4, 7), (10, 11), (12, 13), (14, 15), (16, 17)], [.embedding 4097 0 652080430069067,
.embedding 65584 0 600953240032491,
.separated 10 1,
.separated 2 12,
.separated 5 1,
.separated 9 3,
.embedding 196864 0 361809695754469,
.embedding 0 197185 652080531767499,
.separated 14 8,
.separated 10 7,
.separated 4 0,
.embedding 0 244744 507253338214801,
.separated 9 17,
.embedding 0 47212 506978459955334,
.embedding 0 35227 287282292666497,
.separated 5 13,
.separated 16 9,
.separated 12 11,
.embedding 0 183442 434478927857935,
.separated 8 6,
.separated 0 10,
.embedding 0 136042 253231377233186,
.embedding 0 141923 598342046658786,
.embedding 0 232579 434341629476945,
.embedding 0 63880 579580243423533,
.separated 10 12,
.embedding 0 41932 144345470089544,
.separated 0 6,
.separated 2 7,
.separated 12 5,
.embedding 0 133843 71812442763493,
.embedding 65797 0 361809695739109,
.embedding 0 142483 434342042286149,
.separated 2 6,
.embedding 0 211522 652250949562701,
.embedding 0 134499 72087073334507,
.embedding 17921 0 433277749509393,
.embedding 0 45724 144586086754573,
.separated 4 3,
.embedding 65812 0 609336784655586,
.embedding 0 196971 252922379702353,
.separated 14 10,
.embedding 1584 0 358511205985509,
.embedding 0 33756 321160983429383,
.embedding 49155 0 287042843263369,
.embedding 0 136044 252991237343369,
.embedding 71184 0 433380901800482,
.embedding 16901 0 361843618200838,
.separated 8 0,
.embedding 0 195648 507253407358351,
.embedding 0 143715 253506486740045,
.embedding 0 35738 287281808683332,
.separated 14 12,
.embedding 1328 0 398093310304465,
.embedding 196752 0 287042910374281,
.separated 9 4,
.embedding 0 199779 600368050751723,
.embedding 0 61596 532267014766861,
.embedding 0 225384 507081124297969,
.embedding 0 45468 567451588175117,
.embedding 66709 0 287042910358921,
.embedding 82721 0 361809695751397,
.embedding 0 34707 287007309119561], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18_13 : Erdos1182Quick.certified 10 18 edges level19 (4477552705671268629534251233047077456525139448,6700928739740968022703911822563099128036379521207154688770717181573396382061878084238249027637304) :=
  ⟨by decide +kernel, [(0, 1), (1, 2), (3, 4), (4, 5), (6, 7), (8, 9), (9, 10), (7, 11), (14, 15), (16, 17)], [.embedding 16640 0 531134319902985,
.separated 0 10,
.embedding 832 0 249659444773257,
.separated 3 11,
.embedding 0 9733 495949917454639,
.separated 6 5,
.embedding 27 0 289241857966468,
.separated 0 11,
.embedding 0 138808 216741542545772,
.embedding 0 51329 579512832557283,
.separated 16 13,
.embedding 0 210480 652182506879334,
.dominated 10,
.separated 3 8,
.separated 13 15,
.separated 12 14,
.embedding 0 60934 108233225515530,
.embedding 0 39156 431249216255171,
.separated 16 12,
.embedding 0 141094 398332483156070,
.separated 14 13,
.embedding 0 3015 107787010257161,
.embedding 0 63622 579511591056771,
.embedding 0 141108 398332586838211,
.embedding 0 202992 464165847773457,
.embedding 2505 0 429979150585967,
.embedding 0 59142 495948507131215,
.embedding 0 55476 431455485496837,
.embedding 459 0 144106092605738], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18_14 : Erdos1182Quick.certified 10 18 edges level19 (11395681135412632010802669861129987038019321856,17054586802148830765881322474953234931019259319428512554192401015895263415860372630555464994782976) :=
  ⟨by decide +kernel, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (7, 17)], [.embedding 783 0 144106056917193,
.embedding 0 131320 216742310824194,
.embedding 0 130560 434651006550479], by decide +kernel⟩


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

end Erdos1182TerminalTenB
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2.H3 := by
  intro p hp s
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos1182TerminalTenB.conclude Erdos1182TerminalTenB.edgeCheck Erdos1182TerminalTenB.row18_0 s
  · exact Erdos1182TerminalTenB.conclude Erdos1182TerminalTenB.edgeCheck Erdos1182TerminalTenB.row18_1 s
  · exact Erdos1182TerminalTenB.conclude Erdos1182TerminalTenB.edgeCheck Erdos1182TerminalTenB.row18_2 s
  · exact Erdos1182TerminalTenB.conclude Erdos1182TerminalTenB.edgeCheck Erdos1182TerminalTenB.row18_3 s
  · exact Erdos1182TerminalTenB.conclude Erdos1182TerminalTenB.edgeCheck Erdos1182TerminalTenB.row18_4 s
  · exact Erdos1182TerminalTenB.conclude Erdos1182TerminalTenB.edgeCheck Erdos1182TerminalTenB.row18_5 s
  · exact Erdos1182TerminalTenB.conclude Erdos1182TerminalTenB.edgeCheck Erdos1182TerminalTenB.row18_6 s
  · exact Erdos1182TerminalTenB.conclude Erdos1182TerminalTenB.edgeCheck Erdos1182TerminalTenB.row18_7 s
  · exact Erdos1182TerminalTenB.conclude Erdos1182TerminalTenB.edgeCheck Erdos1182TerminalTenB.row18_8 s
  · exact Erdos1182TerminalTenB.conclude Erdos1182TerminalTenB.edgeCheck Erdos1182TerminalTenB.row18_9 s
  · exact Erdos1182TerminalTenB.conclude Erdos1182TerminalTenB.edgeCheck Erdos1182TerminalTenB.row18_10 s
  · exact Erdos1182TerminalTenB.conclude Erdos1182TerminalTenB.edgeCheck Erdos1182TerminalTenB.row18_11 s
  · exact Erdos1182TerminalTenB.conclude Erdos1182TerminalTenB.edgeCheck Erdos1182TerminalTenB.row18_12 s
  · exact Erdos1182TerminalTenB.conclude Erdos1182TerminalTenB.edgeCheck Erdos1182TerminalTenB.row18_13 s
  · exact Erdos1182TerminalTenB.conclude Erdos1182TerminalTenB.edgeCheck Erdos1182TerminalTenB.row18_14 s
