import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: uniform block-peeling reduction (`R6`)

Everything is at the uniform measure on the full cube `Fin n → Bool`. For a block of coordinates
`Y : Finset (Fin n)` and a point `y`, the restriction `x ↦ f (fun i => if i ∈ Y then y i else x i)`
freezes the coordinates in `Y` to `y` (they become dummy coordinates of the restricted function).

* `P_Y(A) = ∑_{S \ Y = A} f̂(S)²` is the marginal of the Fourier spectrum on the complement of `Y`,
  with Shannon entropy `H(P_Y)` (in bits, same convention as `spectralEntropy`).
* `I_Y(f) = ∑_S |S ∩ Y| f̂(S)²` is the influence of the block `Y`, and
  `I_i(f) = ∑_{S ∋ i} f̂(S)²` is the influence of the coordinate `i`.

The key Fourier identity (`restr_coeff`): as a function of `y`, the Fourier coefficient
`f̂_{Y,y}(A)` of the restriction has coefficient `f̂(A ∪ B)` at `B` when `B ⊆ Y` and `A ∩ Y = ∅`,
and `0` otherwise. Consequently `E_y[f̂_{Y,y}(A)²] = P_Y(A)`,
`E_y[I(f_{Y,y})] = I(f) - I_Y(f)`, and every coordinate of `Y` (and every irrelevant coordinate
of `f`) is irrelevant for every restriction.

* `H1` (**block-marginal Gross LSI**, proved unconditionally in `R6.H1` from the Gross
  logarithmic Sobolev inequality on the cube):
  `H(P_Y) ≤ E_y[H(f̂_{Y,y}²)] + (2 / ln 2) · I_Y(f)`.
* `H2` (**block conditional-entropy bound**): there is `C₀` such that every `f` with
  `I(f) ≠ 0` has a block `Y` containing a relevant coordinate with
  `H(f̂²) - H(P_Y) ≤ C₀ · I_Y(f)` (i.e. `H(S ∩ Y | S \ Y) ≤ C₀ · I_Y`). `H2` follows from the
  conjecture itself by taking `Y = univ`.

`main` proves the entropy-influence conjecture with constant `C₀ + 2 / ln 2` by strong
induction on the number of relevant coordinates: peeling `Y` off strictly decreases it.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R6

open OMA.S_wpc_entropy_influence_conjecture

/-- **Hypothesis 1 (Block-Marginal Gross LSI, proved unconditionally in `R6.H1`)**:
for every block `Y`, `H(P_Y) ≤ E_y[H(f̂_{Y,y}²)] + (2 / ln 2) · I_Y(f)`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (Y : Finset (Fin n)),
    (∑ A : Finset (Fin n),
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S \ Y = A), fourier f S ^ 2) *
        Real.logb 2
          (1 / ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S \ Y = A), fourier f S ^ 2))
    ≤ (∑ y : Fin n → Bool,
        spectralEntropy (fun x => f (fun i => if i ∈ Y then y i else x i))) / (2 : ℝ) ^ n +
      (2 / Real.log 2) * ∑ S : Finset (Fin n), ((S ∩ Y).card : ℝ) * fourier f S ^ 2

/-- **Hypothesis 2 (Block Conditional-Entropy Bound)**: there is a constant `C₀` such that every
Boolean function with nonzero total influence has a block `Y` containing a relevant coordinate with
`H(f̂²) - H(P_Y) ≤ C₀ · I_Y(f)`. -/
def H2 : Prop :=
  ∃ C₀ : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), totalInfluence f ≠ 0 →
    ∃ Y : Finset (Fin n),
      (∃ i ∈ Y, 0 < ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), fourier f S ^ 2) ∧
      spectralEntropy f -
        (∑ A : Finset (Fin n),
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S \ Y = A), fourier f S ^ 2) *
            Real.logb 2
              (1 / ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S \ Y = A), fourier f S ^ 2))
      ≤ C₀ * ∑ S : Finset (Fin n), ((S ∩ Y).card : ℝ) * fourier f S ^ 2

lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> simp [sgn]

lemma fourier_eq_div {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourier f S = (∑ x : Fin n → Bool, sgn (f x) * ∏ i ∈ S, sgn (x i)) / (2 : ℝ) ^ n := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier
  rw [one_div_mul_eq_div]

lemma sum_chi {n : ℕ} (T : Finset (Fin n)) :
    ∑ x : Fin n → Bool, ∏ i ∈ T, sgn (x i) = if T = ∅ then (2 : ℝ) ^ n else 0 := by
  have h1 : ∀ x : Fin n → Bool, ∏ i ∈ T, sgn (x i) =
      ∏ i : Fin n, (if i ∈ T then sgn (x i) else 1) := fun x => by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i b => if i ∈ T then sgn b else 1)]
  have h2 : ∀ i : Fin n, ∑ b : Bool, (if i ∈ T then sgn b else 1) =
      if i ∈ T then 0 else 2 := fun i => by
    split_ifs <;> simp [sgn]
  simp_rw [h2]
  split_ifs with hT
  · subst hT; simp
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hT
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_pos hi)

lemma parseval_gen {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n), ((∑ x : Fin n → Bool, g x * ∏ i ∈ S, sgn (x i)) / (2 : ℝ) ^ n) ^ 2 =
      (∑ x : Fin n → Bool, g x ^ 2) / (2 : ℝ) ^ n := by
  have hS : ∀ x y : Fin n → Bool,
      ∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i) =
        if x = y then (2 : ℝ) ^ n else 0 := by
    intro x y
    simp_rw [← Finset.prod_mul_distrib]
    have hsub : ∑ S : Finset (Fin n), ∏ i ∈ S, sgn (x i) * sgn (y i) =
        ∏ i : Fin n, (sgn (x i) * sgn (y i) + 1) := by
      simpa [Finset.prod_const_one, mul_one] using
        (Fintype.prod_add (fun i : Fin n => sgn (x i) * sgn (y i)) (fun _ => (1 : ℝ))).symm
    rw [hsub]
    split_ifs with hxy
    · subst hxy
      have hterm : ∀ i : Fin n, sgn (x i) * sgn (x i) + 1 = 2 := fun i => by
        rw [← sq, sgn_sq]; norm_num
      simp [hterm]
    · have hne : ∃ i : Fin n, x i ≠ y i := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨i, hi⟩ := hne
      have hzero : sgn (x i) * sgn (y i) + 1 = 0 := by
        cases hx : x i <;> cases hy : y i <;> simp_all [sgn]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
  have h1 : ∀ S : Finset (Fin n),
      ((∑ x : Fin n → Bool, g x * ∏ i ∈ S, sgn (x i)) / (2 : ℝ) ^ n) ^ 2 =
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        g x * g y * ((∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i))) / ((2 : ℝ) ^ n) ^ 2 := by
    intro S
    rw [div_pow, sq, Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp_rw [h1, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have h2 : ∀ x : Fin n → Bool, ∑ S : Finset (Fin n), ∑ y : Fin n → Bool,
      g x * g y * ((∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i)) = g x ^ 2 * (2 : ℝ) ^ n := by
    intro x
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hS]
    simp [sq]
  simp_rw [h2, ← Finset.sum_mul]
  field_simp

lemma prod_mix {n : ℕ} (Y A : Finset (Fin n)) (u v : Fin n → Bool) :
    ∏ i ∈ A, sgn (if i ∈ Y then u i else v i) =
      (∏ i ∈ A ∩ Y, sgn (u i)) * ∏ i ∈ A \ Y, sgn (v i) := by
  simp only [apply_ite sgn]
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff]

lemma restr_coeff {n : ℕ} (F : (Fin n → Bool) → ℝ) (Y A B : Finset (Fin n)) :
    (∑ y : Fin n → Bool, ((∑ x : Fin n → Bool, F (fun i => if i ∈ Y then y i else x i) *
        ∏ i ∈ A, sgn (x i)) / (2 : ℝ) ^ n) * ∏ i ∈ B, sgn (y i)) / (2 : ℝ) ^ n =
      if B ⊆ Y ∧ A ∩ Y = ∅ then
        (∑ z : Fin n → Bool, F z * ∏ i ∈ A ∪ B, sgn (z i)) / (2 : ℝ) ^ n
      else 0 := by
  have hstep1 : ∑ y : Fin n → Bool, ((∑ x : Fin n → Bool,
        F (fun i => if i ∈ Y then y i else x i) * ∏ i ∈ A, sgn (x i)) / (2 : ℝ) ^ n) *
          ∏ i ∈ B, sgn (y i) =
      (∑ p : (Fin n → Bool) × (Fin n → Bool), F (fun i => if i ∈ Y then p.1 i else p.2 i) *
        (∏ i ∈ A, sgn (p.2 i)) * ∏ i ∈ B, sgn (p.1 i)) / (2 : ℝ) ^ n := by
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [div_mul_eq_mul_div, Finset.sum_mul]
  let e : ((Fin n → Bool) × (Fin n → Bool)) ≃ ((Fin n → Bool) × (Fin n → Bool)) :=
    { toFun := fun p => (fun i => if i ∈ Y then p.1 i else p.2 i,
        fun i => if i ∈ Y then p.2 i else p.1 i)
      invFun := fun p => (fun i => if i ∈ Y then p.1 i else p.2 i,
        fun i => if i ∈ Y then p.2 i else p.1 i)
      left_inv := fun p => by
        ext i <;> dsimp only <;> split_ifs <;> rfl
      right_inv := fun p => by
        ext i <;> dsimp only <;> split_ifs <;> rfl }
  have hstep2 : ∑ p : (Fin n → Bool) × (Fin n → Bool),
        F (fun i => if i ∈ Y then p.1 i else p.2 i) *
          (∏ i ∈ A, sgn (p.2 i)) * ∏ i ∈ B, sgn (p.1 i) =
      ∑ p : (Fin n → Bool) × (Fin n → Bool),
        (F p.1 * ((∏ i ∈ A \ Y, sgn (p.1 i)) * ∏ i ∈ B ∩ Y, sgn (p.1 i))) *
        ((∏ i ∈ A ∩ Y, sgn (p.2 i)) * ∏ i ∈ B \ Y, sgn (p.2 i)) := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hF : (fun i => if i ∈ Y then (e p).1 i else (e p).2 i) = p.1 := by
      funext i; simp only [e, Equiv.coe_fn_mk]; split_ifs <;> rfl
    rw [hF]
    simp only [e, Equiv.coe_fn_mk]
    rw [prod_mix Y A p.2 p.1, prod_mix Y B p.1 p.2]
    ring
  rw [hstep1, hstep2, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hdisj1 : Disjoint (A ∩ Y) (B \ Y) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_sdiff.mp hi2).2 (Finset.mem_inter.mp hi1).2
  simp_rw [← Finset.prod_union hdisj1]
  rw [sum_chi]
  have hiff : (A ∩ Y ∪ B \ Y = ∅) ↔ (B ⊆ Y ∧ A ∩ Y = ∅) := by
    rw [Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset, and_comm]
  by_cases h : B ⊆ Y ∧ A ∩ Y = ∅
  · rw [if_pos (hiff.mpr h), if_pos h]
    have hAY : Disjoint A Y := Finset.disjoint_iff_inter_eq_empty.mpr h.2
    have hA : A \ Y = A := Finset.sdiff_eq_self_of_disjoint hAY
    have hB : B ∩ Y = B := Finset.inter_eq_left.mpr h.1
    have hAB : Disjoint A B := Finset.disjoint_of_subset_right h.1 hAY
    rw [hA, hB]
    simp_rw [← Finset.prod_union hAB]
    field_simp
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    simp

lemma sum_split_sdiff_inter {n : ℕ} (Y : Finset (Fin n))
    (φ : Finset (Fin n) → Finset (Fin n) → ℝ) :
    ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), (if B ⊆ Y ∧ A ∩ Y = ∅ then φ A B else 0) =
      ∑ S : Finset (Fin n), φ (S \ Y) (S ∩ Y) := by
  have h1 : ∀ S : Finset (Fin n), φ (S \ Y) (S ∩ Y) =
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        if A = S \ Y ∧ B = S ∩ Y then φ A B else 0 := by
    intro S
    rw [Finset.sum_eq_single (S \ Y), Finset.sum_eq_single (S ∩ Y)]
    · simp
    · intro B _ hB; simp [hB]
    · simp
    · intro A _ hA; exact Finset.sum_eq_zero fun B _ => by simp [hA]
    · simp
  have h2 : ∀ A B : Finset (Fin n),
      (∑ S : Finset (Fin n), if A = S \ Y ∧ B = S ∩ Y then φ A B else 0) =
        if B ⊆ Y ∧ A ∩ Y = ∅ then φ A B else 0 := by
    intro A B
    have hc : ∀ S : Finset (Fin n),
        (A = S \ Y ∧ B = S ∩ Y) ↔ (S = A ∪ B ∧ (B ⊆ Y ∧ A ∩ Y = ∅)) := by
      intro S
      constructor
      · rintro ⟨rfl, rfl⟩
        refine ⟨(Finset.sdiff_union_inter S Y).symm, Finset.inter_subset_right, ?_⟩
        ext i; simp
      · rintro ⟨rfl, hB, hA⟩
        have hA' : ∀ i, i ∈ A → i ∉ Y := fun i hi hy => by
          have : i ∈ A ∩ Y := Finset.mem_inter.mpr ⟨hi, hy⟩
          rw [hA] at this; simp at this
        have hB' : ∀ i, i ∈ B → i ∈ Y := fun i hi => hB hi
        constructor
        · ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
          have := hA' i; have := hB' i; tauto
        · ext i; simp only [Finset.mem_inter, Finset.mem_union]
          have := hA' i; have := hB' i; tauto
    simp_rw [hc, ite_and]
    rw [Finset.sum_ite_eq']
    simp
  symm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun B _ => h2 A B

lemma avg_restr_weighted {n : ℕ} (f : (Fin n → Bool) → Bool) (Y : Finset (Fin n))
    (w : Finset (Fin n) → ℝ) :
    (∑ y : Fin n → Bool, ∑ A : Finset (Fin n),
      w A * fourier (fun x => f (fun i => if i ∈ Y then y i else x i)) A ^ 2) / (2 : ℝ) ^ n =
      ∑ S : Finset (Fin n), w (S \ Y) * fourier f S ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_div]
  have h1 : ∀ A : Finset (Fin n), (∑ y : Fin n → Bool,
      w A * fourier (fun x => f (fun i => if i ∈ Y then y i else x i)) A ^ 2) / (2 : ℝ) ^ n =
      ∑ B : Finset (Fin n),
        (if B ⊆ Y ∧ A ∩ Y = ∅ then w A * fourier f (A ∪ B) ^ 2 else 0) := by
    intro A
    rw [← Finset.mul_sum, mul_div_assoc, ← parseval_gen, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp_rw [fourier_eq_div]
    have hK := restr_coeff (fun z => sgn (f z)) Y A B
    rw [hK]
    split_ifs <;> simp
  simp_rw [h1]
  rw [sum_split_sdiff_inter]
  simp_rw [Finset.sdiff_union_inter]

lemma parseval_bool {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  simp_rw [fourier_eq_div]
  rw [parseval_gen]
  simp [sgn_sq]

lemma entropy_zero_of_TI_zero {n : ℕ} (f : (Fin n → Bool) → Bool) (h : totalInfluence f = 0) :
    spectralEntropy f = 0 := by
  have hz : ∀ S : Finset (Fin n), S ≠ ∅ → fourier f S ^ 2 = 0 := by
    intro S hS
    have hnn : ∀ T ∈ (Finset.univ : Finset (Finset (Fin n))),
        0 ≤ (T.card : ℝ) * fourier f T ^ 2 := fun T _ => by positivity
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h S (Finset.mem_univ S)
    have hc : (S.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))
    exact (mul_eq_zero.mp h0).resolve_left hc
  have h0 : fourier f ∅ ^ 2 = 1 := by
    rw [← parseval_bool f, Finset.sum_eq_single ∅ (fun S _ hS => hz S hS) (by simp)]
  unfold OMA.S_wpc_entropy_influence_conjecture.spectralEntropy
  rw [Finset.sum_eq_single ∅]
  · rw [h0]; simp
  · intro S _ hS; rw [hz S hS]; simp
  · simp

lemma avg_TI_restr {n : ℕ} (f : (Fin n → Bool) → Bool) (Y : Finset (Fin n)) :
    (∑ y : Fin n → Bool,
      totalInfluence (fun x => f (fun i => if i ∈ Y then y i else x i))) / (2 : ℝ) ^ n =
      totalInfluence f - ∑ S : Finset (Fin n), ((S ∩ Y).card : ℝ) * fourier f S ^ 2 := by
  unfold OMA.S_wpc_entropy_influence_conjecture.totalInfluence
  have h := avg_restr_weighted f Y (fun A => (A.card : ℝ))
  rw [h, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← add_mul]
  congr 1
  exact_mod_cast Finset.card_sdiff_add_card_inter S Y

lemma infl_restr_zero {n : ℕ} (f : (Fin n → Bool) → Bool) (Y : Finset (Fin n)) (j : Fin n)
    (h : j ∈ Y ∨ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S), fourier f S ^ 2 = 0)
    (y : Fin n → Bool) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S),
      fourier (fun x => f (fun i => if i ∈ Y then y i else x i)) S ^ 2 = 0 := by
  have hW := avg_restr_weighted f Y (fun A => if j ∈ A then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at hW
  have hR : ∑ S : Finset (Fin n), (if j ∈ S \ Y then fourier f S ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun S _ => ?_
    split_ifs with hS
    · rcases h with hY | hI
      · exact absurd hY (Finset.mem_sdiff.mp hS).2
      · rw [Finset.sum_filter] at hI
        have hnn : ∀ T ∈ (Finset.univ : Finset (Finset (Fin n))),
            0 ≤ (if j ∈ T then fourier f T ^ 2 else 0) := fun T _ => by
          split_ifs <;> positivity
        have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hI S (Finset.mem_univ S)
        rwa [if_pos (Finset.mem_sdiff.mp hS).1] at this
    · rfl
  rw [hR, div_eq_zero_iff] at hW
  have hW' := hW.resolve_right (by positivity)
  have hnn : ∀ y ∈ (Finset.univ : Finset (Fin n → Bool)), 0 ≤ ∑ A : Finset (Fin n),
      (if j ∈ A then fourier (fun x => f (fun i => if i ∈ Y then y i else x i)) A ^ 2 else 0) :=
    fun y _ => Finset.sum_nonneg fun A _ => by split_ifs <;> positivity
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hW' y (Finset.mem_univ y)
  rw [Finset.sum_filter]
  exact this

lemma rel_card_lt {n : ℕ} (f : (Fin n → Bool) → Bool) (Y : Finset (Fin n)) (i : Fin n)
    (hiY : i ∈ Y)
    (hi : 0 < ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), fourier f S ^ 2)
    (y : Fin n → Bool) :
    (Finset.univ.filter (fun j : Fin n => 0 < ∑ S ∈ Finset.univ.filter
      (fun S : Finset (Fin n) => j ∈ S),
        fourier (fun x => f (fun i => if i ∈ Y then y i else x i)) S ^ 2)).card <
    (Finset.univ.filter (fun j : Fin n =>
      0 < ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S), fourier f S ^ 2)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, fun hmem => ?_⟩
    have hpos := (Finset.mem_filter.mp hmem).2
    have h0 := infl_restr_zero f Y i (Or.inl hiY) y
    rw [h0] at hpos
    exact lt_irrefl 0 hpos
  · intro j hj
    have hjpos := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    by_contra hneg
    have hle : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S), fourier f S ^ 2 ≤ 0 :=
      not_lt.mp hneg
    have hge : 0 ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S), fourier f S ^ 2 :=
      Finset.sum_nonneg fun S _ => sq_nonneg _
    have h0 := infl_restr_zero f Y j (Or.inr (le_antisymm hle hge)) y
    rw [h0] at hjpos
    exact lt_irrefl 0 hjpos

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C₀, hC₀⟩ := h2
  refine ⟨C₀ + 2 / Real.log 2, fun n => ?_⟩
  suffices hk : ∀ k : ℕ, ∀ f : (Fin n → Bool) → Bool,
      (Finset.univ.filter (fun j : Fin n => 0 < ∑ S ∈ Finset.univ.filter
        (fun S : Finset (Fin n) => j ∈ S), fourier f S ^ 2)).card = k →
      spectralEntropy f ≤ (C₀ + 2 / Real.log 2) * totalInfluence f from
    fun f => hk _ f rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro f hk
  by_cases hT : totalInfluence f = 0
  · rw [hT, mul_zero, entropy_zero_of_TI_zero f hT]
  obtain ⟨Y, ⟨i, hiY, hi⟩, hH2⟩ := hC₀ n f hT
  have hrestr : ∀ y : Fin n → Bool,
      spectralEntropy (fun x => f (fun j => if j ∈ Y then y j else x j)) ≤
        (C₀ + 2 / Real.log 2) *
          totalInfluence (fun x => f (fun j => if j ∈ Y then y j else x j)) := by
    intro y
    refine ih _ ?_ _ rfl
    rw [← hk]
    exact rel_card_lt f Y i hiY hi y
  have hH1 := h1 n f Y
  have hTI := avg_TI_restr f Y
  have havg : (∑ y : Fin n → Bool,
      spectralEntropy (fun x => f (fun j => if j ∈ Y then y j else x j))) / (2 : ℝ) ^ n ≤
      (C₀ + 2 / Real.log 2) * ((∑ y : Fin n → Bool,
        totalInfluence (fun x => f (fun j => if j ∈ Y then y j else x j))) / (2 : ℝ) ^ n) := by
    rw [mul_div_assoc', Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hrestr y) (by positivity)
  rw [hTI] at havg
  have hexp : (C₀ + 2 / Real.log 2) *
      (totalInfluence f - ∑ S : Finset (Fin n), ((S ∩ Y).card : ℝ) * fourier f S ^ 2) =
      (C₀ + 2 / Real.log 2) * totalInfluence f -
        C₀ * ∑ S : Finset (Fin n), ((S ∩ Y).card : ℝ) * fourier f S ^ 2 -
        2 / Real.log 2 * ∑ S : Finset (Fin n), ((S ∩ Y).card : ℝ) * fourier f S ^ 2 := by ring
  linarith

end OMA.R_wpc_entropy_influence_conjecture_R6
