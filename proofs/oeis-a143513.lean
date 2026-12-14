import OMAStatements.S_oeis_a143513

-- Problem: A143513: numbers of the form 2^a*3^b*5^c*17^d*257^e*65537^f.
-- Upstream: formal-conjectures statements/oeis-a143513.lean:0 (declaration OMA.S_oeis_a143513.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The set of terms is the set of positive integers whose prime factors lie in
{2, 3, 5, 17, 257, 65537} (Mathlib's `Nat.factoredNumbers`), and its odd members are those with
prime factors in {3, 5, 17, 257, 65537}. Mathlib's Euler product for the completely
multiplicative function m -> 1/m gives the sums as products of (1 - 1/p)^(-1): the full sum is
T = 2 * V = 4294967295/1073741824 and the odd sum is V. Splitting the full sum into its odd and
even parts (with indicator functions) gives the even sum T - V = V. -/

namespace A143513Aux

open OMA.S_oeis_a143513

/-- The completely multiplicative function m -> 1/m. -/
noncomputable def finv : ℕ →* ℝ where
  toFun m := (m : ℝ)⁻¹
  map_one' := by simp
  map_mul' x y := by
    push_cast
    exact mul_inv (x : ℝ) y

theorem finv_apply (m : ℕ) : finv m = (m : ℝ)⁻¹ := rfl

theorem finv_lt {p : ℕ} (hp : p.Prime) : ‖finv p‖ < 1 := by
  rw [finv_apply, norm_inv, Real.norm_natCast]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

theorem mem_insert_iff {s : Finset ℕ} {p : ℕ} (hp : p.Prime) (hs : p ∉ s) (m : ℕ) :
    m ∈ Nat.factoredNumbers (insert p s) ↔ ∃ e n, n ∈ Nat.factoredNumbers s ∧ m = p ^ e * n := by
  constructor
  · intro hm
    obtain ⟨⟨e, n⟩, hx⟩ := (Nat.equivProdNatFactoredNumbers hp hs).surjective ⟨m, hm⟩
    refine ⟨e, n, n.2, ?_⟩
    have := congrArg Subtype.val hx
    rw [Nat.equivProdNatFactoredNumbers_apply'] at this
    exact this.symm
  · rintro ⟨e, n, hn, rfl⟩
    exact Nat.pow_mul_mem_factoredNumbers hp e hn

/-- {3, 5, 17, 257, 65537}. -/
def s5 : Finset ℕ := insert 3 (insert 5 (insert 17 (insert 257 (insert 65537 ∅))))

/-- {2, 3, 5, 17, 257, 65537}. -/
def s6 : Finset ℕ := insert 2 s5

theorem p17 : Nat.Prime 17 := by norm_num
theorem p257 : Nat.Prime 257 := by norm_num
theorem p65537 : Nat.Prime 65537 := by norm_num

theorem one_mem : (1 : ℕ) ∈ Nat.factoredNumbers ∅ := by
  rw [Nat.factoredNumbers_empty]
  rfl

theorem mem_s5 (m : ℕ) :
    m ∈ Nat.factoredNumbers s5 ↔ ∃ b c d e f : ℕ, m = 3 ^ b * 5 ^ c * 17 ^ d * 257 ^ e * 65537 ^ f := by
  constructor
  · intro hm
    unfold s5 at hm
    obtain ⟨b, n1, h1, rfl⟩ := (mem_insert_iff Nat.prime_three (by decide) m).mp hm
    obtain ⟨c, n2, h2, rfl⟩ := (mem_insert_iff Nat.prime_five (by decide) n1).mp h1
    obtain ⟨d, n3, h3, rfl⟩ := (mem_insert_iff p17 (by decide) n2).mp h2
    obtain ⟨e, n4, h4, rfl⟩ := (mem_insert_iff p257 (by decide) n3).mp h3
    obtain ⟨f, n5, h5, rfl⟩ := (mem_insert_iff p65537 (by decide) n4).mp h4
    rw [Nat.factoredNumbers_empty, Set.mem_singleton_iff] at h5
    subst h5
    exact ⟨b, c, d, e, f, by ring⟩
  · rintro ⟨b, c, d, e, f, rfl⟩
    have := Nat.pow_mul_mem_factoredNumbers Nat.prime_three b
      (Nat.pow_mul_mem_factoredNumbers Nat.prime_five c
        (Nat.pow_mul_mem_factoredNumbers p17 d
          (Nat.pow_mul_mem_factoredNumbers p257 e
            (Nat.pow_mul_mem_factoredNumbers p65537 f one_mem))))
    unfold s5
    rw [show 3 ^ b * 5 ^ c * 17 ^ d * 257 ^ e * 65537 ^ f =
      3 ^ b * (5 ^ c * (17 ^ d * (257 ^ e * (65537 ^ f * 1)))) by ring]
    exact this

theorem mem_s6 (m : ℕ) : m ∈ Nat.factoredNumbers s6 ↔ m ∈ A143513 := by
  unfold s6 A143513
  rw [mem_insert_iff Nat.prime_two (by decide) m]
  constructor
  · rintro ⟨a, n, hn, rfl⟩
    obtain ⟨b, c, d, e, f, rfl⟩ := (mem_s5 n).mp hn
    exact ⟨a, b, c, d, e, f, by ring⟩
  · rintro ⟨a, b, c, d, e, f, rfl⟩
    exact ⟨a, 3 ^ b * 5 ^ c * 17 ^ d * 257 ^ e * 65537 ^ f, (mem_s5 _).mpr ⟨b, c, d, e, f, rfl⟩,
      by ring⟩

theorem odd_iff (m : ℕ) : m ∈ Nat.factoredNumbers s5 ↔ (m ∈ A143513 ∧ Odd m) := by
  rw [mem_s5]
  constructor
  · rintro ⟨b, c, d, e, f, rfl⟩
    refine ⟨⟨0, b, c, d, e, f, by ring⟩, ?_⟩
    simp only [Nat.odd_mul]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> exact Odd.pow (by decide)
  · rintro ⟨⟨a, b, c, d, e, f, rfl⟩, hodd⟩
    cases a with
    | zero => exact ⟨b, c, d, e, f, by simp⟩
    | succ a =>
      simp only [Nat.odd_mul] at hodd
      exact ((by decide : ¬ Odd (2 : ℕ)) ((Nat.odd_pow_iff (Nat.succ_ne_zero a)).mp hodd.1.1.1.1.1)).elim

end A143513Aux

open OMA.S_oeis_a143513 A143513Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a143513.main := by
  set g : ℕ → ℝ := fun n => (1 : ℝ) / n with hg
  have hs (s : Finset ℕ) : HasSum (fun m : Nat.factoredNumbers s => g m)
      (∏ p ∈ s with p.Prime, (1 - finv p)⁻¹) := by
    simpa only [hg, one_div, finv_apply] using
      (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
        (fun hp => finv_lt hp) s).2
  have hT0 := hs s6
  have hV0 := hs s5
  have hpr6 : ∀ p ∈ s6, Nat.Prime p := by
    intro p hp
    simp only [s6, s5, Finset.mem_insert, Finset.notMem_empty, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact Nat.prime_five
    · exact p17
    · exact p257
    · exact p65537
  have hpr5 : ∀ p ∈ s5, Nat.Prime p := fun p hp => hpr6 p (Finset.mem_insert_of_mem hp)
  rw [Finset.filter_true_of_mem hpr6] at hT0
  rw [Finset.filter_true_of_mem hpr5] at hV0
  have hVval : ∏ p ∈ s5, (1 - finv p)⁻¹ = (4294967295 / 2147483648 : ℝ) := by
    simp only [s5]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_empty]
    simp only [finv_apply]
    norm_num
  have hTval : ∏ p ∈ s6, (1 - finv p)⁻¹ = (4294967295 / 1073741824 : ℝ) := by
    rw [s6, Finset.prod_insert (by decide), hVval, finv_apply]
    norm_num
  rw [hTval] at hT0
  rw [hVval] at hV0
  -- transport to the sets of the statement
  have hS : (Nat.factoredNumbers s6 : Set ℕ) = A143513 := by
    ext m
    exact mem_s6 m
  have hO : (Nat.factoredNumbers s5 : Set ℕ) = {m : ℕ | m ∈ A143513 ∧ Odd m} := by
    ext m
    exact odd_iff m
  rw [hS] at hT0
  rw [hO] at hV0
  have hTi := (hasSum_subtype_iff_indicator (f := g) (s := A143513)).mp hT0
  have hVi := (hasSum_subtype_iff_indicator (f := g) (s := {m : ℕ | m ∈ A143513 ∧ Odd m})).mp hV0
  have hEi : HasSum (({m : ℕ | m ∈ A143513 ∧ Even m} : Set ℕ).indicator g)
      ((4294967295 / 1073741824 : ℝ) - 4294967295 / 2147483648) := by
    have h := hTi.sub hVi
    have heq : ({m : ℕ | m ∈ A143513 ∧ Even m} : Set ℕ).indicator g =
        fun b => A143513.indicator g b - ({m : ℕ | m ∈ A143513 ∧ Odd m} : Set ℕ).indicator g b := by
      classical
      funext n
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rcases Nat.even_or_odd n with hn | hn
      · have hn' : ¬ Odd n := Nat.not_odd_iff_even.mpr hn
        by_cases hA : n ∈ A143513 <;> simp [hA, hn, hn']
      · have hn' : ¬ Even n := Nat.not_even_iff_odd.mpr hn
        by_cases hA : n ∈ A143513 <;> simp [hA, hn, hn']
    rw [heq]
    exact h
  have hE := (hasSum_subtype_iff_indicator (f := g) (s := {m : ℕ | m ∈ A143513 ∧ Even m})).mpr hEi
  refine ⟨?_, ?_⟩
  · have e1 := hV0.tsum_eq
    have e2 := hE.tsum_eq
    simp only [Function.comp_def, hg] at e1 e2
    rw [e1, e2]
    norm_num
  · have e1 := hT0.tsum_eq
    simp only [hg] at e1
    exact e1
