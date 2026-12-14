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
namespace Erdos1182TerminalTenC
open E1182Large Erdos1182Cubes Erdos1182Quick SimpleGraph
def edges : List (ℕ × ℕ) := [(0, 3), (0, 6), (0, 7), (0, 8), (0, 9), (1, 4), (1, 5), (1, 6), (1, 8), (1, 9), (2, 4), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9)]
abbrev level19 : Tree := .empty
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem edgeCheck : edgesOK 72057645653176374 10 edges = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18_0 : Erdos1182Quick.certified 10 18 edges level19 (4329981880054173840682684881659953846492909696,6480080469593839236032809799673992354529805811120452506089719338853830805587171014510729656214592) :=
  ⟨by decide +kernel, [], [.separated 1 0,
.separated 0 1,
.separated 4 13,
.separated 6 1,
.separated 3 4,
.separated 9 1,
.separated 1 3,
.separated 7 4,
.separated 16 9,
.separated 12 16,
.separated 11 4,
.separated 2 7,
.separated 15 10,
.separated 0 5,
.separated 3 2,
.separated 6 4,
.separated 17 8,
.separated 5 7,
.separated 12 15,
.separated 8 6,
.separated 7 9,
.separated 14 12,
.separated 10 11,
.separated 2 10,
.dominated 10,
.separated 11 1,
.dominated 5,
.separated 13 5,
.dominated 1,
.dominated 3,
.separated 1 6,
.dominated 2,
.separated 2 8,
.separated 6 5,
.separated 8 0,
.dominated 6,
.dominated 12,
.separated 17 12,
.separated 9 8,
.dominated 0,
.separated 10 5,
.dominated 9,
.separated 0 11,
.dominated 7,
.separated 3 9,
.embedding 0 3695 70509741316487,
.separated 4 11,
.separated 16 12,
.embedding 0 192856 176172483297774,
.separated 1 11,
.embedding 0 19351 35606624700586,
.embedding 0 242788 246687359121827,
.separated 15 12,
.separated 5 6,
.embedding 0 127650 211395420928514,
.embedding 2572 0 107069510560165,
.embedding 0 23207 35466097691981,
.embedding 0 37183 35336077131874,
.separated 0 8,
.embedding 0 184533 176372263239943,
.separated 3 10,
.separated 11 14,
.embedding 0 227474 281907130055074,
.separated 12 14,
.embedding 0 138588 105734818313580,
.embedding 0 127649 211392285687310,
.embedding 0 200390 70490488424775,
.separated 12 17,
.embedding 0 37551 35259974749704,
.embedding 0 52025 35338224746886,
.embedding 0 128608 211605027007914,
.embedding 0 178640 176422768747944,
.separated 8 9,
.separated 14 11,
.embedding 0 19367 35472648804642,
.separated 11 10,
.embedding 0 200942 70490219164872,
.embedding 0 37679 35332987292873,
.embedding 0 51997 35338023609738,
.embedding 0 240752 492979038492844,
.embedding 0 119018 211557777154287,
.embedding 0 200028 105813269582219,
.embedding 0 6559 35292017111461,
.separated 16 2,
.embedding 0 203988 106179381997995,
.embedding 0 194708 176211183088131,
.embedding 1799 0 71582446134472,
.embedding 0 54136 141303590761766,
.embedding 0 189392 492907162770698,
.embedding 3339 0 71618791779587,
.embedding 0 52131 35544151634121,
.embedding 0 200298 70765096020204,
.embedding 0 35615 35498311029834,
.embedding 0 52145 35708665676166,
.embedding 0 162480 281972728738214,
.embedding 0 194705 176211820623372,
.embedding 0 128104 211361934652907,
.embedding 0 127656 211466515397028,
.embedding 0 192852 176176656628195,
.embedding 0 184540 176373439668463,
.embedding 0 61657 176386001307076,
.embedding 0 209014 246756827892163,
.embedding 0 200418 70961825652044,
.embedding 0 52117 35372688477513,
.embedding 0 52011 35333061427586], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18_1 : Erdos1182Quick.certified 10 18 edges level19 (5764046256268580091175529473639594607706703272,8626407554506174722426447862077192728799466795606793757343453897066588097311036635427233440285736) :=
  ⟨by decide +kernel, [], [.separated 1 0,
.separated 0 1,
.separated 9 16,
.separated 0 9,
.separated 14 17,
.separated 6 0,
.separated 3 10,
.separated 13 0,
.separated 7 3,
.separated 10 11,
.separated 15 10,
.separated 2 6,
.separated 11 2,
.separated 7 10,
.separated 3 12,
.separated 6 3,
.separated 5 6,
.separated 11 4,
.separated 4 5,
.separated 9 14,
.separated 12 0,
.separated 11 12,
.separated 13 6,
.dominated 9,
.separated 2 5,
.separated 5 14,
.separated 8 4,
.dominated 5,
.separated 12 1,
.dominated 6,
.separated 6 15,
.separated 15 6,
.separated 10 2,
.separated 14 5,
.separated 16 9,
.dominated 4,
.dominated 0,
.separated 8 11,
.separated 3 8,
.dominated 1,
.separated 4 13,
.separated 13 10,
.dominated 2,
.separated 5 1,
.embedding 0 52964 105776965593480,
.separated 15 9,
.separated 7 4,
.dominated 14,
.dominated 3,
.separated 1 13,
.dominated 8,
.dominated 13,
.separated 7 8,
.embedding 0 13267 35508912892325,
.separated 8 7,
.separated 17 15,
.dominated 7,
.separated 12 5,
.separated 0 12,
.embedding 0 160938 70518439385678,
.embedding 0 166741 35297458471084,
.embedding 0 145811 35508913064357,
.separated 1 9,
.separated 4 11,
.embedding 0 149166 70480755768459,
.embedding 0 29176 140916039268840,
.separated 0 13,
.embedding 0 178513 35369535413837,
.embedding 0 168599 35470594028645,
.embedding 0 142151 35508745284167,
.embedding 0 13995 70520486172715,
.embedding 0 95352 141328521868523,
.separated 16 10,
.dominated 16,
.embedding 0 26414 70894008872260,
.embedding 0 12794 140919160910919,
.embedding 0 178311 35806507448588,
.embedding 0 178247 35600365795399,
.embedding 0 33751 35297458143394,
.embedding 0 39637 35742956302661,
.separated 5 2,
.separated 16 12,
.embedding 0 178261 35614344426723,
.embedding 0 160814 70763248433347,
.embedding 0 170631 35307049724332,
.embedding 0 145747 35509050613154,
.embedding 0 47953 35369399042349,
.embedding 0 53092 105810284128617,
.embedding 0 9175 35501196648773,
.embedding 0 178385 35370612301384,
.embedding 0 178323 35640047122946,
.embedding 0 145735 35509248593319,
.embedding 0 145799 35272724521357,
.embedding 0 43861 35366177816684,
.embedding 0 22190 70515115342955,
.embedding 0 35797 35297525317800,
.embedding 0 18350 70480789060745,
.embedding 0 47825 35373833336040,
.embedding 0 37591 35476768983269,
.embedding 0 15187 35371548580940,
.embedding 0 11095 35440033146949,
.embedding 0 62510 387110878526980,
.embedding 383 0 71576909587719], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18_2 : Erdos1182Quick.certified 10 18 edges level19 (11395681135412632010802669861129987038019321856,17054586802148830765881322474953234931019259319428512554192401015895263415860372630555464994782976) :=
  ⟨by decide +kernel, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (7, 17)], [.embedding 0 131312 216647351798786,
.embedding 287 0 71577949709895,
.embedding 0 130816 317016279400942], by decide +kernel⟩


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

end Erdos1182TerminalTenC
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2.H4 := by
  intro p hp s
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Erdos1182TerminalTenC.conclude Erdos1182TerminalTenC.edgeCheck Erdos1182TerminalTenC.row18_0 s
  · exact Erdos1182TerminalTenC.conclude Erdos1182TerminalTenC.edgeCheck Erdos1182TerminalTenC.row18_1 s
  · exact Erdos1182TerminalTenC.conclude Erdos1182TerminalTenC.edgeCheck Erdos1182TerminalTenC.row18_2 s
