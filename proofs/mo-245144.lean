import OMAStatements.S_mo_245144
import Mathlib

/-!
# mo-245144: residues reached by permuting the coefficients of b₁sⁿ⁻¹ + ⋯ + bₙ

Let `n ≥ 3`, `p` a prime with `n ∣ p - 1`, `s` of order `n` modulo `p`, and `a₁, …, a₂ₙ₋₁` residues in
which no class occurs `n` times. We show that some `n` of the entries reach at least `n + 1`
classes when they are permuted.

Proof. Write `R` for the set of values of a choice of `n` entries.

* `R` is closed under multiplication by `s` (rotate the list and use `sⁿ = 1`). Hence, if `R` has at
  most `n` elements, any two elements of `R` have the same `n`-th power: a nonzero element `u` already
  gives the `n` elements `sʲu`.
* Sort the entries. Two entries that are at least `M = n - 1` places apart are different, as no class
  occurs `n` times. Group the sorted positions by their residue modulo `M`: the classes `0, …, M - 2`
  offer at least `3, 2, …, 2` different values, and the class `M - 1` consists of two positions with
  different values `y ≠ w`.
* Put `y, w` on the two highest coefficients, in either order, and one entry of the class `j` on each
  of the remaining coefficients. By the Cauchy-Davenport theorem the lower part `v` of the value takes
  at least `min p (3 + (M - 2)) = n` different values, while the two orders of `y, w` give the values
  `v + Q₁` and `v + Q₂` with `Q₁ ≠ Q₂`.
* If every choice had at most `n` values, then `(v + Q₁)ⁿ = (v + Q₂)ⁿ` for all these `v`. But
  `(X + Q₁)ⁿ - (X + Q₂)ⁿ` has degree `n - 1`, with leading coefficient `n (Q₁ - Q₂) ≠ 0`, so it has at
  most `n - 1` roots. Contradiction.
-/

namespace MO245144

open OMA.S_mo_245144 Polynomial
open scoped Pointwise

/-! ## Horner evaluation -/

theorem foldl_eval {p : ℕ} (s : ZMod p) (l : List (ZMod p)) (acc : ZMod p) :
    l.foldl (fun acc c => acc * s + c) acc =
      acc * s ^ l.length + l.foldl (fun acc c => acc * s + c) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons c t ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (acc * s + c), ih (0 * s + c)]
    ring

theorem eval_append {p : ℕ} (s : ZMod p) (l l' : List (ZMod p)) :
    evalCoeffs s (l ++ l') = evalCoeffs s l * s ^ l'.length + evalCoeffs s l' := by
  unfold evalCoeffs
  rw [List.foldl_append, foldl_eval]

theorem eval_cons {p : ℕ} (s : ZMod p) (c : ZMod p) (l : List (ZMod p)) :
    evalCoeffs s (c :: l) = c * s ^ l.length + evalCoeffs s l := by
  have h := eval_append s [c] l
  have h1 : evalCoeffs s [c] = c := by simp [evalCoeffs]
  rw [h1] at h
  exact h

theorem eval_snoc {p : ℕ} (s : ZMod p) (l : List (ZMod p)) (c : ZMod p) :
    evalCoeffs s (l ++ [c]) = evalCoeffs s l * s + c := by
  have h := eval_append s l [c]
  have h1 : evalCoeffs s [c] = c := by simp [evalCoeffs]
  rw [h1] at h
  simpa using h

theorem mem_residues {p : ℕ} {s : ZMod p} {l : List (ZMod p)} {v : ZMod p} :
    v ∈ residues s l ↔ ∃ l', l'.Perm l ∧ evalCoeffs s l' = v := by
  unfold residues
  simp only [List.mem_toFinset, List.mem_map, List.mem_permutations]

/-! ## The set of values is closed under multiplication by `s` -/

theorem rot_mem {p : ℕ} {s : ZMod p} {n : ℕ} (hs : s ^ n = 1) {l : List (ZMod p)}
    (hl : l.length = n) {v : ZMod p} (hv : v ∈ residues s l) : s * v ∈ residues s l := by
  rw [mem_residues] at hv ⊢
  obtain ⟨l', hperm, rfl⟩ := hv
  cases l' with
  | nil =>
    refine ⟨[], hperm, ?_⟩
    simp [evalCoeffs]
  | cons c t =>
    refine ⟨t ++ [c], (List.perm_append_singleton c t).trans hperm, ?_⟩
    rw [eval_snoc, eval_cons]
    have hlen : t.length + 1 = n := by
      have h := hperm.length_eq
      simp only [List.length_cons] at h
      omega
    have h1 : s ^ t.length * s = 1 := by rw [← pow_succ, hlen]; exact hs
    linear_combination (-c) * h1

theorem rot_pow_mem {p : ℕ} {s : ZMod p} {n : ℕ} (hs : s ^ n = 1) {l : List (ZMod p)}
    (hl : l.length = n) {v : ZMod p} (hv : v ∈ residues s l) (j : ℕ) :
    s ^ j * v ∈ residues s l := by
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    have h := rot_mem hs hl ih
    rwa [← mul_assoc, ← pow_succ'] at h

/-- If at most `n` values occur, any two of them have the same `n`-th power. -/
theorem pow_eq_of_card_le {p : ℕ} [Fact p.Prime] {s : ZMod p} {n : ℕ} (hn : 0 < n)
    (hs : s ^ n = 1) (hord : ∀ k ∈ Finset.Ico 1 n, s ^ k ≠ 1) {l : List (ZMod p)}
    (hl : l.length = n) (hcard : (residues s l).card ≤ n) {u v : ZMod p}
    (hu : u ∈ residues s l) (hv : v ∈ residues s l) : u ^ n = v ^ n := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hs
    exact zero_ne_one hs
  have key : ∀ u v : ZMod p, u ∈ residues s l → v ∈ residues s l → u ≠ 0 → u ^ n = v ^ n := by
    intro u v hu hv hu0
    have hlt : ∀ i j : ℕ, i < j → j < n → s ^ i ≠ s ^ j := by
      intro i j hij hjn h1
      have h3 : s ^ i * s ^ (j - i) = s ^ i * 1 := by
        rw [← pow_add, mul_one, show i + (j - i) = j by omega]
        exact h1.symm
      have h2 : s ^ (j - i) = 1 := mul_left_cancel₀ (pow_ne_zero i hs0) h3
      exact hord (j - i) (by rw [Finset.mem_Ico]; omega) h2
    have hinj : Set.InjOn (fun j : ℕ => s ^ j * u) (Finset.range n) := by
      intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      have h1 : s ^ i = s ^ j := mul_right_cancel₀ hu0 hij
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact hlt i j h hj h1
      · exact hlt j i h hi h1.symm
    have hsub : (Finset.range n).image (fun j : ℕ => s ^ j * u) ⊆ residues s l := by
      intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact rot_pow_mem hs hl hu j
    have hcardI : ((Finset.range n).image (fun j : ℕ => s ^ j * u)).card = n := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcardI]; exact hcard)
    rw [← heq] at hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_pow, ← pow_mul, mul_comm j n, pow_mul, hs, one_pow, one_mul]
  by_cases hu0 : u = 0
  · by_cases hv0 : v = 0
    · rw [hu0, hv0]
    · exact (key v u hv hu hv0).symm
  · exact key u v hu hv hu0

/-! ## Sorting: entries that are `n - 1` places apart are different -/

theorem sorted_ne {p : ℕ} [Fact p.Prime] {N n : ℕ} (a : Fin N → ZMod p)
    (hmult : ∀ x : ZMod p, OMA.S_mo_245144.multiplicity a x ≤ n - 1) (m m' : Fin N)
    (h : m.val + (n - 1) ≤ m'.val) :
    a (Tuple.sort (fun i => (a i).val) m) ≠ a (Tuple.sort (fun i => (a i).val) m') := by
  intro heq
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hmono : Monotone ((fun i => (a i).val) ∘ Tuple.sort (fun i => (a i).val)) :=
    Tuple.monotone_sort _
  generalize Tuple.sort (fun i => (a i).val) = σ at heq hmono
  have hall : ∀ k ∈ Finset.Icc m m', a (σ k) = a (σ m) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h1 : (a (σ m)).val ≤ (a (σ k)).val := hmono hk.1
    have h2 : (a (σ k)).val ≤ (a (σ m')).val := hmono hk.2
    rw [← heq] at h2
    exact ZMod.val_injective p (le_antisymm h2 h1)
  have hsub : (Finset.Icc m m').image σ ⊆ Finset.univ.filter (fun i => a i = a (σ m)) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hall k hk
  have hcard : ((Finset.Icc m m').image σ).card = m'.val + 1 - m.val := by
    rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Icc]
  have h3 := Finset.card_le_card hsub
  rw [hcard] at h3
  have h2 := hmult (a (σ m))
  unfold OMA.S_mo_245144.multiplicity at h2
  omega

/-! ## The classes of positions and the values they offer -/

/-- The values offered by the positions congruent to `j` modulo `M`. -/
def T {p N : ℕ} (M : ℕ) (b : Fin N → ZMod p) (j : ℕ) : Finset (ZMod p) :=
  (Finset.univ.filter (fun m : Fin N => m.val % M = j)).image b

theorem mem_T {p N : ℕ} {M : ℕ} {b : Fin N → ZMod p} {j : ℕ} (m : Fin N) (h : m.val % M = j) :
    b m ∈ T M b j := by
  unfold T
  exact Finset.mem_image_of_mem b (by simp [h])

theorem T_card_two {p N M : ℕ} (hN : N = 2 * M + 1) (b : Fin N → ZMod p)
    (hD : ∀ m m' : Fin N, m.val + M ≤ m'.val → b m ≠ b m') {j : ℕ} (hj : j < M) :
    2 ≤ (T M b j).card := by
  have h1 : b ⟨j, by omega⟩ ∈ T M b j := mem_T _ (Nat.mod_eq_of_lt hj)
  have h2 : b ⟨j + M, by omega⟩ ∈ T M b j :=
    mem_T _ (by simp only []; rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt hj)
  have hne : b ⟨j, by omega⟩ ≠ b ⟨j + M, by omega⟩ := hD _ _ (le_refl _)
  exact Finset.one_lt_card.mpr ⟨_, h1, _, h2, hne⟩

theorem T_card_three {p N M : ℕ} (hN : N = 2 * M + 1) (hM : 1 ≤ M) (b : Fin N → ZMod p)
    (hD : ∀ m m' : Fin N, m.val + M ≤ m'.val → b m ≠ b m') :
    3 ≤ (T M b 0).card := by
  have h1 : b ⟨0, by omega⟩ ∈ T M b 0 := mem_T _ (Nat.zero_mod M)
  have h2 : b ⟨M, by omega⟩ ∈ T M b 0 := mem_T _ (Nat.mod_self M)
  have h3 : b ⟨2 * M, by omega⟩ ∈ T M b 0 := mem_T _ (Nat.mul_mod_left 2 M)
  have n12 : b ⟨0, by omega⟩ ≠ b ⟨M, by omega⟩ := hD _ _ (by simp)
  have n13 : b ⟨0, by omega⟩ ≠ b ⟨2 * M, by omega⟩ := hD _ _ (by simp only []; omega)
  have n23 : b ⟨M, by omega⟩ ≠ b ⟨2 * M, by omega⟩ := hD _ _ (by simp only []; omega)
  exact Finset.two_lt_card_iff.mpr ⟨_, _, _, h1, h2, h3, n12, n13, n23⟩

/-- The Horner values obtained by taking one value from each of the first `k` classes. -/
def V {p N : ℕ} (M : ℕ) (b : Fin N → ZMod p) (s : ZMod p) : ℕ → Finset (ZMod p)
  | 0 => {0}
  | k + 1 => (V M b s k).image (fun x => x * s) + T M b k

theorem V_succ {p N : ℕ} (M : ℕ) (b : Fin N → ZMod p) (s : ZMod p) (k : ℕ) :
    V M b s (k + 1) = (V M b s k).image (fun x => x * s) + T M b k := rfl

theorem V_card {p : ℕ} [Fact p.Prime] {N M : ℕ} (hN : N = 2 * M + 1) (hM : 1 ≤ M)
    (b : Fin N → ZMod p) (hD : ∀ m m' : Fin N, m.val + M ≤ m'.val → b m ≠ b m')
    {s : ZMod p} (hs0 : s ≠ 0) :
    ∀ k, k < M → (p ≤ (V M b s (k + 1)).card ∨ k + 3 ≤ (V M b s (k + 1)).card) := by
  have hp : p.Prime := Fact.out
  have hinj : Function.Injective (fun x : ZMod p => x * s) := mul_left_injective₀ hs0
  intro k
  induction k with
  | zero =>
    intro _
    have h3 := T_card_three hN hM b hD
    have hT : (T M b 0).Nonempty := Finset.card_pos.mp (by omega)
    have hV : ((V M b s 0).image (fun x => x * s)).Nonempty := by simp [V]
    have hcd := ZMod.cauchy_davenport hp hV hT
    have hc1 : ((V M b s 0).image (fun x => x * s)).card = 1 := by simp [V]
    rw [hc1, min_le_iff] at hcd
    rw [V_succ]
    rcases hcd with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have h2 := T_card_two hN b hD hk
    have hT : (T M b (k + 1)).Nonempty := Finset.card_pos.mp (by omega)
    have hVpos : 0 < (V M b s (k + 1)).card := by
      have := hp.pos
      omega
    have hV : ((V M b s (k + 1)).image (fun x => x * s)).Nonempty :=
      (Finset.card_pos.mp hVpos).image _
    have hcd := ZMod.cauchy_davenport hp hV hT
    rw [Finset.card_image_of_injective _ hinj, min_le_iff] at hcd
    rw [V_succ M b s (k + 1)]
    rcases hcd with h | h
    · exact Or.inl h
    · rcases ih' with h' | h'
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)

/-- Every value in `V k` comes from a list of positions, the `i`-th one in class `i`. -/
theorem V_witness {p N : ℕ} (M : ℕ) (b : Fin N → ZMod p) (s : ZMod p) :
    ∀ k, ∀ v ∈ V M b s k, ∃ P : List (Fin N), P.length = k ∧
      (∀ i (hi : i < P.length), (P[i]).val % M = i) ∧ evalCoeffs s (P.map b) = v := by
  intro k
  induction k with
  | zero =>
    intro v hv
    have hv0 : v = 0 := by simpa [V] using hv
    exact ⟨[], rfl, by simp, by simp [evalCoeffs, hv0]⟩
  | succ k ih =>
    intro v hv
    rw [V_succ, Finset.mem_add] at hv
    obtain ⟨y, hy, z, hz, rfl⟩ := hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    unfold T at hz
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨P, hlen, hcls, hval⟩ := ih u hu
    refine ⟨P ++ [m], by simp [hlen], ?_, ?_⟩
    · intro i hi
      by_cases h : i < P.length
      · rw [List.getElem_append_left h]
        exact hcls i h
      · have hi' : i = P.length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hi
          omega
        subst hi'
        simp [hm, hlen]
    · rw [List.map_append, List.map_cons, List.map_nil, eval_snoc, hval]

/-! ## A polynomial of degree `n - 1` has at most `n - 1` roots -/

theorem poly_bound {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (hnp : n < p) (Q₁ Q₂ : ZMod p)
    (hQ : Q₁ ≠ Q₂) (Z : Finset (ZMod p)) (hZ : ∀ v ∈ Z, (v + Q₁) ^ n = (v + Q₂) ^ n) :
    Z.card ≤ n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcast : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hnp
  have hcoeff : ((X + C Q₁) ^ (m + 1) - (X + C Q₂) ^ (m + 1) : (ZMod p)[X]).coeff m =
      ((m + 1 : ℕ) : ZMod p) * (Q₁ - Q₂) := by
    rw [coeff_sub, coeff_X_add_C_pow, coeff_X_add_C_pow, Nat.choose_succ_self_right,
      show m + 1 - m = 1 by omega]
    ring
  have hne : ((X + C Q₁) ^ (m + 1) - (X + C Q₂) ^ (m + 1) : (ZMod p)[X]) ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hcoeff
    exact (mul_ne_zero hcast (sub_ne_zero.mpr hQ)) hcoeff.symm
  have hdeg : ((X + C Q₁) ^ (m + 1) - (X + C Q₂) ^ (m + 1) : (ZMod p)[X]).natDegree ≤ m := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_sub, coeff_X_add_C_pow, coeff_X_add_C_pow, show m + 1 - k = 0 by omega]
    ring
  have hroots : Z.val ⊆ ((X + C Q₁) ^ (m + 1) - (X + C Q₂) ^ (m + 1) : (ZMod p)[X]).roots := by
    intro v hv
    rw [mem_roots hne, IsRoot.def, eval_sub, eval_pow, eval_pow, eval_add, eval_add, eval_X,
      eval_C, eval_C, hZ v (Finset.mem_val.mp hv), sub_self]
  have := card_le_degree_of_subset_roots hroots
  omega

/-- A duplicate-free list of `n` positions gives an injective choice of positions. -/
theorem exists_f {p N n : ℕ} (a : Fin N → ZMod p) (lst : List (Fin N)) (hlen : lst.length = n)
    (hnd : lst.Nodup) :
    ∃ f : Fin n → Fin N, Function.Injective f ∧ List.ofFn (fun i => a (f i)) = lst.map a := by
  refine ⟨fun i => lst.get (Fin.cast hlen.symm i), ?_, ?_⟩
  · intro i j hij
    exact Fin.cast_injective _ ((List.nodup_iff_injective_get.mp hnd) hij)
  · apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp

/-- The positions list `c₁ :: c₂ :: P` has no duplicates. -/
theorem nodup_aux {N M : ℕ} (hM : 2 ≤ M) (c₁ c₂ : Fin N) (h1 : c₁.val = M - 1)
    (h2 : c₂.val = 2 * M - 1) (P : List (Fin N)) (hlen : P.length = M - 1)
    (hcls : ∀ i (hi : i < P.length), (P[i]).val % M = i) : (c₁ :: c₂ :: P).Nodup := by
  have hP : ∀ x ∈ P, x.val % M < M - 1 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [hcls i hi]
    omega
  have hc1 : c₁.val % M = M - 1 := by rw [h1]; exact Nat.mod_eq_of_lt (by omega)
  have hc2 : c₂.val % M = M - 1 := by
    rw [h2, show 2 * M - 1 = (M - 1) + M by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  have hPnd : P.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    have hi := hcls i.val i.isLt
    have hj := hcls j.val j.isLt
    simp only [List.get_eq_getElem] at hij
    rw [hij] at hi
    exact Fin.ext (hi.symm.trans hj)
  rw [List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, hPnd⟩
  · intro hmem
    rcases List.mem_cons.mp hmem with h | h
    · have : c₁.val = c₂.val := by rw [h]
      omega
    · have := hP c₁ h
      omega
  · intro hmem
    have := hP c₂ hmem
    omega

end MO245144

theorem OMA.solution : type_of% @OMA.S_mo_245144.main := by
  intro n p hn3 hp hdiv a s hmult hord
  obtain ⟨hn0, hs, hord⟩ := hord
  have : Fact p.Prime := ⟨hp⟩
  have hnp : n < p := by
    have h1 : n ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hdiv
    have := hp.two_le
    omega
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hs
    exact zero_ne_one hs
  have hs1 : s ≠ 1 := by
    intro h1
    exact hord 1 (by rw [Finset.mem_Ico]; omega) (by rw [h1, one_pow])
  -- sorted positions
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 := ⟨n - 1, by omega⟩
  have hN : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
  have hD : ∀ m m' : Fin (2 * (M + 1) - 1), m.val + M ≤ m'.val →
      a (Tuple.sort (fun i => (a i).val) m) ≠ a (Tuple.sort (fun i => (a i).val) m') := by
    intro m m' h
    exact MO245144.sorted_ne a hmult m m' (by simpa using h)
  generalize Tuple.sort (fun i => (a i).val) = σ at hD
  by_contra hcon
  have hbad : ∀ f : Fin (M + 1) → Fin (2 * (M + 1) - 1), Function.Injective f →
      (OMA.S_mo_245144.residues s (List.ofFn fun i => a (f i))).card ≤ M + 1 := by
    intro f hf
    by_contra h
    exact hcon ⟨f, hf, by omega⟩
  -- the two positions kept for the top coefficients
  have hc1 : M - 1 < 2 * (M + 1) - 1 := by omega
  have hc2 : 2 * M - 1 < 2 * (M + 1) - 1 := by omega
  have hyw : a (σ ⟨M - 1, hc1⟩) ≠ a (σ ⟨2 * M - 1, hc2⟩) := hD _ _ (by simp only []; omega)
  have hQ : a (σ ⟨M - 1, hc1⟩) * s ^ M + a (σ ⟨2 * M - 1, hc2⟩) * s ^ (M - 1) ≠
      a (σ ⟨2 * M - 1, hc2⟩) * s ^ M + a (σ ⟨M - 1, hc1⟩) * s ^ (M - 1) := by
    intro h
    have hM1 : s ^ M = s ^ (M - 1) * s := by rw [← pow_succ]; congr 1; omega
    rw [hM1] at h
    have h2 : (a (σ ⟨M - 1, hc1⟩) - a (σ ⟨2 * M - 1, hc2⟩)) * (s ^ (M - 1) * (s - 1)) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hyw (sub_eq_zero.mp h3)
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · exact pow_ne_zero _ hs0 h4
      · exact hs1 (sub_eq_zero.mp h4)
  -- every reachable shift is a root
  have hroot : ∀ v ∈ MO245144.V M (fun m => a (σ m)) s (M - 1),
      (v + (a (σ ⟨M - 1, hc1⟩) * s ^ M + a (σ ⟨2 * M - 1, hc2⟩) * s ^ (M - 1))) ^ (M + 1) =
      (v + (a (σ ⟨2 * M - 1, hc2⟩) * s ^ M + a (σ ⟨M - 1, hc1⟩) * s ^ (M - 1))) ^ (M + 1) := by
    intro v hv
    obtain ⟨P, hlen, hcls, hval⟩ := MO245144.V_witness M (fun m => a (σ m)) s (M - 1) v hv
    have hnd := MO245144.nodup_aux (by omega : 2 ≤ M) ⟨M - 1, hc1⟩ ⟨2 * M - 1, hc2⟩ rfl rfl P hlen hcls
    have hlen' : ((⟨M - 1, hc1⟩ :: ⟨2 * M - 1, hc2⟩ :: P).map σ).length = M + 1 := by
      simp [hlen]; omega
    obtain ⟨f, hf, hfl⟩ := MO245144.exists_f a _ hlen' (hnd.map σ.injective)
    have hcard := hbad f hf
    rw [hfl] at hcard
    have hl : ((⟨M - 1, hc1⟩ :: ⟨2 * M - 1, hc2⟩ :: P).map σ).map a =
        a (σ ⟨M - 1, hc1⟩) :: a (σ ⟨2 * M - 1, hc2⟩) :: P.map (fun m => a (σ m)) := by
      simp [List.map_map, Function.comp_def]
    rw [hl] at hcard
    have hlen2 : (a (σ ⟨M - 1, hc1⟩) :: a (σ ⟨2 * M - 1, hc2⟩) :: P.map (fun m => a (σ m))).length
        = M + 1 := by simp [hlen]; omega
    have hPlen : (P.map (fun m => a (σ m))).length = M - 1 := by simp [hlen]
    have hu : (v + (a (σ ⟨M - 1, hc1⟩) * s ^ M + a (σ ⟨2 * M - 1, hc2⟩) * s ^ (M - 1))) ∈
        OMA.S_mo_245144.residues s
          (a (σ ⟨M - 1, hc1⟩) :: a (σ ⟨2 * M - 1, hc2⟩) :: P.map (fun m => a (σ m))) := by
      rw [MO245144.mem_residues]
      refine ⟨_, List.Perm.refl _, ?_⟩
      rw [MO245144.eval_cons, MO245144.eval_cons, hval, List.length_cons, hPlen,
        show M - 1 + 1 = M by omega]
      ring
    have hw : (v + (a (σ ⟨2 * M - 1, hc2⟩) * s ^ M + a (σ ⟨M - 1, hc1⟩) * s ^ (M - 1))) ∈
        OMA.S_mo_245144.residues s
          (a (σ ⟨M - 1, hc1⟩) :: a (σ ⟨2 * M - 1, hc2⟩) :: P.map (fun m => a (σ m))) := by
      rw [MO245144.mem_residues]
      refine ⟨a (σ ⟨2 * M - 1, hc2⟩) :: a (σ ⟨M - 1, hc1⟩) :: P.map (fun m => a (σ m)),
        List.Perm.swap _ _ _, ?_⟩
      rw [MO245144.eval_cons, MO245144.eval_cons, hval, List.length_cons, hPlen,
        show M - 1 + 1 = M by omega]
      ring
    exact MO245144.pow_eq_of_card_le (by omega) hs hord hlen2 hcard hu hw
  have hbound := MO245144.poly_bound (by omega : 1 ≤ M + 1) hnp _ _ hQ _ hroot
  have hcardV := MO245144.V_card hN (by omega : 1 ≤ M) (fun m => a (σ m)) hD hs0 (M - 2) (by omega)
  rw [show M - 2 + 1 = M - 1 by omega] at hcardV
  omega
