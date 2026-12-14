import OMAReductions.R_mo_306499_R1

/-! Small exponents force a repeated value through contraction along the orbit. -/

open Finset Function

private theorem split_product {a g : ℕ} (ha : 2 ≤ a) (hg : g < a) (hg0 : 0 < g) :
    (∏ x ∈ g.divisors ∪ g.properDivisors.image (a ^ ·), x) =
      (∏ x ∈ g.divisors, x) * a ^ (∑ x ∈ g.properDivisors, x) := by
  have disj : Disjoint g.divisors (g.properDivisors.image (a ^ ·)) := by
    refine disjoint_left.mpr ?_
    intro x hd hi
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    have ep := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp he).1 hg0
    have ge := Nat.le_of_dvd hg0 (Nat.dvd_of_mem_divisors hd)
    have hg' : a ≤ a ^ e := le_self_pow (by omega) ep.ne'
    omega
  rw [prod_union disj, prod_image (Nat.pow_right_injective ha).injOn, Finset.prod_pow_eq_pow_sum]

private theorem orbit_inj (f : ℕ → ℕ) (n : ℕ)
    (h : ¬ ∃ k p : ℕ, 0 < p ∧ f^[k+p] n = f^[k] n) :
    Injective (fun k : ℕ => f^[k] n) := by
  intro i j heq
  rcases lt_trichotomy i j with hij | hEq | hji
  · exfalso
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hij.le
    exact h ⟨i, p, by omega, by rw [←hp]; exact heq.symm⟩
  · exact hEq
  · exfalso
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hji.le
    exact h ⟨j, p, by omega, by rw [←hp]; exact heq⟩

private def divisorProduct (g : ℕ) : ℕ := ∏ d ∈ g.divisors, d
private def divisorSum (g : ℕ) : ℕ := ∑ d ∈ g.properDivisors, d

private theorem product_ne_zero (g : ℕ) : divisorProduct g ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ hd => (Nat.pos_of_mem_divisors hd).ne')

private theorem small_data (g : ℕ) (hg : g ≤ 17) :
    divisorProduct g ≤ 2000 ∧
      (g ≠ 6 → g ≠ 12 → 16 * divisorSum g ≤ 15 * g) ∧
      (g % 2 = 1 → 5 * divisorSum g ≤ 3 * g) := by
  interval_cases g <;> decide

private theorem valuation_of_divisor_product_six : (divisorProduct 6).factorization 2 = 2 := by
  rw [show divisorProduct 6 = 36 by decide]
  have hlow := (Nat.prime_two.pow_dvd_iff_le_factorization (n := 36) (k := 2) (by decide)).mp (by decide)
  have hupp := (Nat.prime_two.pow_dvd_iff_le_factorization (n := 36) (k := 3) (by decide)).not.mp (by decide)
  omega

private theorem valuation_of_divisor_product_twelve : (divisorProduct 12).factorization 3 = 3 := by
  rw [show divisorProduct 12 = 1728 by decide]
  have hlow := (Nat.prime_three.pow_dvd_iff_le_factorization (n := 1728) (k := 3) (by decide)).mp (by decide)
  have hupp := (Nat.prime_three.pow_dvd_iff_le_factorization (n := 1728) (k := 4) (by decide)).not.mp (by decide)
  omega

private theorem next_exponents {g h a b : ℕ} (ha : a ≠ 0)
    (step : b ^ h = divisorProduct g * a ^ divisorSum g) :
    (g = 6 → h % 3 ≠ 0) ∧ (g = 12 → h % 2 = 1) := by
  have valuation p :
      h * b.factorization p = (divisorProduct g).factorization p + divisorSum g * a.factorization p := by
    have heq := congrArg (fun n : ℕ => n.factorization p) step
    rw [Nat.factorization_pow, Nat.factorization_mul (product_ne_zero _) (pow_ne_zero _ ha),
      Nat.factorization_pow] at heq
    simpa using heq
  constructor
  · rintro rfl h3
    have e := valuation 2
    rw [valuation_of_divisor_product_six, show divisorSum 6 = 6 by decide] at e
    have he := congrArg (· % 3) e
    rw [Nat.mul_mod h, h3, zero_mul, Nat.zero_mod] at he
    omega
  · rintro rfl
    have e := valuation 3
    rw [valuation_of_divisor_product_twelve, show divisorSum 12 = 16 by decide] at e
    by_contra! h2
    have hz : h % 2 = 0 := by omega
    have he := congrArg (· % 2) e
    rw [Nat.mul_mod h, hz, zero_mul, Nat.zero_mod] at he
    omega

private theorem bounded_growth (g : ℕ → ℕ) (x : ℕ → ℝ)
    (gx : ∀ i, 0 < g i ∧ g i ≤ 17) (xpos : ∀ i, 0 ≤ x i)
    (hstep : ∀ i, x (i+1) ≤ Real.log 2000 + (divisorSum (g i) : ℝ) / (g i : ℝ) * x i)
    (htrans : ∀ i, (g i = 6 → g (i+1) % 3 ≠ 0) ∧ (g i = 12 → g (i+1) % 2 = 1)) :
    ∃ C : ℝ, ∀ i, x i ≤ C := by
  let L := Real.log 2000
  let D := max (32*L) (x 0)
  have hL : 0 ≤ L := Real.log_nonneg (by norm_num)
  have hD : 32*L ≤ D := le_max_left _ _
  have hD0 : 0 ≤ D := by linarith
  have small i (h6 : g i ≠ 6) (h12 : g i ≠ 12) :
      (divisorSum (g i) : ℝ) / (g i : ℝ) ≤ 15/16 := by
    rw [div_le_iff₀ (by exact_mod_cast (gx i).1)]
    have hc := (small_data (g i) (gx i).2).2.1 h6 h12
    have hcast : (16 : ℝ) * divisorSum (g i) ≤ 15 * (g i : ℝ) := by exact_mod_cast hc
    linarith
  have odd i (hodd : g i % 2 = 1) :
      (divisorSum (g i) : ℝ) / (g i : ℝ) ≤ 3/5 := by
    rw [div_le_iff₀ (by exact_mod_cast (gx i).1)]
    have hc := (small_data (g i) (gx i).2).2.2 hodd
    have hcast : (5 : ℝ) * divisorSum (g i) ≤ 3 * (g i : ℝ) := by exact_mod_cast hc
    linarith
  have all (i : ℕ) : x i ≤ D ∨
      (g i % 3 ≠ 0 ∧ x i ≤ D + L) ∨ (g i % 2 = 1 ∧ x i ≤ 4/3*D + L) := by
    induction i with
    | zero => exact Or.inl (le_max_right _ _)
    | succ i ih =>
      have hi := hstep i
      change x (i+1) ≤ L + (divisorSum (g i) : ℝ) / (g i : ℝ) * x i at hi
      rcases ih with hb | ⟨h3,hb⟩ | ⟨h2,hb⟩
      · by_cases he6 : g i = 6
        · simp only [he6, show divisorSum 6 = 6 by decide, Nat.cast_ofNat] at hi
          exact Or.inr (Or.inl ⟨(htrans i).1 he6, by linarith⟩)
        · by_cases he12 : g i = 12
          · simp only [he12, show divisorSum 12 = 16 by decide, Nat.cast_ofNat] at hi
            exact Or.inr (Or.inr ⟨(htrans i).2 he12, by linarith⟩)
          · have hm := mul_le_mul_of_nonneg_right (small i he6 he12) (xpos i)
            exact Or.inl (by linarith)
      · have hm := mul_le_mul_of_nonneg_right (small i (by omega) (by omega)) (xpos i)
        exact Or.inl (by linarith)
      · have hm := mul_le_mul_of_nonneg_right (odd i h2) (xpos i)
        exact Or.inl (by linarith)
  refine ⟨4/3*D + L, fun i => ?_⟩
  rcases all i with h | ⟨_, h⟩ | ⟨_, h⟩ <;> linarith

theorem OMA.solution : OMA.R_mo_306499_R1.H3 := by
  intro f hf n _ hn
  by_contra hcontra
  have inj := orbit_inj f n hcontra
  obtain ⟨K, hK⟩ := hn
  have fin : {k : ℕ | f^[k] n ≤ 17^17}.Finite := (Set.finite_Iic (17^17 : ℕ)).preimage inj.injOn
  obtain ⟨T,hT⟩ := fin.bddAbove
  let offset := max K (T+1)
  have early (i : ℕ) : K ≤ offset+i := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have large (i : ℕ) : 17^17 < f^[offset+i] n := by
    by_contra! hb
    have ht := hT (show offset+i ∈ {k : ℕ | f^[k] n ≤ 17 ^ 17} from hb)
    have ht' : T+1 ≤ offset := le_max_right _ _
    omega
  choose a g hg primitive hp using fun i => hK (offset+i) (early i)
  have a17 i : 17 < a i := by
    by_contra! ha
    have hpow : a i ^ g i ≤ 17 ^ 17 := (Nat.pow_le_pow_left ha _).trans
      (Nat.pow_le_pow_right (by decide) (hg i))
    exact (not_le_of_gt (large i)) ((hp i).le.trans hpow)
  have gpos (i : ℕ) : 0 < g i := by
    by_contra! he
    have eq : g i = 0 := by omega
    have ht := large i
    rw [hp i,eq,pow_zero] at ht
    norm_num at ht
  have steps (i : ℕ) : a (i+1) ^ g (i+1) = divisorProduct (g i) * a i ^ divisorSum (g i) := by
    calc
      a (i+1) ^ g (i+1) = f^[offset+(i+1)] n := (hp _).symm
      _ = f (a i ^ g i) := by
        rw [show offset+(i+1)=(offset+i).succ by omega, Function.iterate_succ_apply', hp]
      _ = _ := (hf _ _ (primitive i)).trans
        (split_product (by have hh := a17 i; omega) ((hg i).trans_lt (a17 i)) (gpos i))
  let X : ℕ → ℝ := fun i => Real.log ((a i ^ g i : ℕ) : ℝ)
  have xlog (i : ℕ) : X i = (g i : ℝ) * Real.log (a i : ℝ) := by
    dsimp only [X]
    rw [Nat.cast_pow, Real.log_pow]
  have xpos (i : ℕ) : 0 ≤ X i := by
    rw [xlog]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ a i from by have hh := a17 i; omega)))
  have estimates (i : ℕ) : X (i+1) ≤ Real.log 2000 + (divisorSum (g i) : ℝ) / (g i : ℝ) * X i := by
    have hlogs : Real.log (divisorProduct (g i) : ℝ) ≤ Real.log 2000 :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (product_ne_zero (g i)))
        (by exact_mod_cast (small_data (g i) (hg i)).1)
    have hcalc : X (i+1) = Real.log (divisorProduct (g i) : ℝ) +
        (divisorSum (g i) : ℝ) * Real.log (a i : ℝ) := by
      dsimp only [X]
      rw [steps i,Nat.cast_mul,Nat.cast_pow,Real.log_mul,Real.log_pow]
      · exact_mod_cast product_ne_zero (g i)
      · exact pow_ne_zero _ (by exact_mod_cast Nat.ne_of_gt ((show 0 < 17 by decide).trans (a17 i)))
    rw [hcalc, xlog]
    have gn : (g i : ℝ) ≠ 0 := by exact_mod_cast (gpos i).ne'
    rw [show (divisorSum (g i) : ℝ) / (g i : ℝ) * ((g i : ℝ) * Real.log (a i : ℝ)) =
      (divisorSum (g i) : ℝ) * Real.log (a i : ℝ) by field_simp]
    linarith
  have transitions (i : ℕ) :=
    next_exponents (a := a i) (b := a (i+1))
      (by have hh := a17 i; omega) (steps i)
  obtain ⟨C,hC⟩ := bounded_growth g X (fun i => ⟨gpos i, hg i⟩) xpos estimates transitions
  let B : ℕ := ⌈Real.exp C⌉₊
  have hbounded (i : ℕ) : f^[offset+i] n ≤ B := by
    have expUpper := Real.exp_le_exp.mpr (hC i)
    change Real.exp (Real.log ((a i ^ g i : ℕ) : ℝ)) ≤ Real.exp C at expUpper
    rw [Real.exp_log (by exact_mod_cast Nat.pow_pos ((show 0 < 17 by decide).trans (a17 i)))] at expUpper
    rw [hp i]
    exact_mod_cast (expUpper.trans (Nat.le_ceil _))
  have hinj : Injective (fun i : ℕ => f^[offset+i] n) := fun i j he => Nat.add_left_cancel (inj he)
  let emb : ℕ ↪ Fin (B+1) := ⟨fun i => ⟨f^[offset+i] n, Nat.lt_succ_of_le (hbounded i)⟩,
    fun i j hij => hinj (congrArg Fin.val hij)⟩
  let _ : Finite ℕ := Finite.of_injective emb emb.injective
  exact not_finite ℕ
