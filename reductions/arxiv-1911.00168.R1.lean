import OMAStatements.S_arxiv_1911_00168
import Mathlib

namespace OMA.R_arxiv_1911_00168_R1

open Polynomial Filter Finset Asymptotics
open scoped Classical
open OMA.S_arxiv_1911_00168 (lcmValues rad)

noncomputable section

private theorem eval_natAbs_ne_zero (f : ℤ[X]) (hd : 2 ≤ f.natDegree)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (n : ℕ) : (f.eval (n : ℤ)).natAbs ≠ 0 := by
  intro h
  have hdeg : (f.map (Int.castRingHom ℚ)).natDegree ≠ 1 := by
    rw [natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (Int.castRingHom ℚ))]
    omega
  apply hf.not_isRoot_of_natDegree_ne_one hdeg (x := (n : ℚ))
  rw [IsRoot.def, eval_map]
  have he : f.eval (n : ℤ) = 0 := Int.natAbs_eq_zero.mp h
  rw [← map_natCast (Int.castRingHom ℚ) n, eval₂_hom, he, map_zero]

private theorem eval_natAbs_bound (f : ℤ[X]) {n N : ℕ} (hN : 1 ≤ N) (hn : n ≤ N) :
    (f.eval (n : ℤ)).natAbs ≤
      (1 + ∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs) * N ^ f.natDegree := by
  rw [f.eval_eq_sum_range]
  refine (Int.natAbs_sum_le _ _).trans ?_
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  calc
    _ ≤ ∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs * N ^ f.natDegree := by
      apply sum_le_sum
      intro i hi
      have hid : i ≤ f.natDegree := Nat.le_of_lt_succ (mem_range.mp hi)
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hn _).trans (pow_le_pow_right₀ hN hid))
    _ ≤ _ := by
      rw [← sum_mul]
      exact Nat.mul_le_mul_right _ (by omega)

private theorem log_eval_bound (f : ℤ[X]) : ∃ K : ℕ, ∀ {n N : ℕ}, 2 ≤ N → n ≤ N →
    (f.eval (n : ℤ)).natAbs ≠ 0 →
    Real.log ((f.eval (n : ℤ)).natAbs : ℝ) ≤ (K : ℝ) * Real.log (N : ℝ) := by
  let B := 1 + ∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs
  refine ⟨B + f.natDegree, ?_⟩
  intro n N hN hn hne
  have hpow (b : ℕ) : b ≤ 2 ^ b := by
    induction b with
    | zero => norm_num
    | succ b ih =>
      rw [pow_succ]
      have h : 0 < 2 ^ b := by positivity
      omega
  have hsize : (f.eval (n : ℤ)).natAbs ≤ N ^ (B + f.natDegree) := by
    rw [pow_add]
    refine (eval_natAbs_bound f (by omega) hn).trans ?_
    exact Nat.mul_le_mul_right _ ((hpow B).trans (Nat.pow_le_pow_left hN _))
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hne) (by exact_mod_cast hsize)

private theorem log_rad_eq_sum (L : ℕ) :
    Real.log (rad L : ℝ) = ∑ p ∈ L.primeFactors, Real.log (p : ℝ) := by
  rw [rad, Nat.cast_prod, Real.log_prod]
  exact fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero

private theorem log_eq_sum (n : ℕ) : Real.log (n : ℝ) =
    ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) :=
  Real.log_nat_eq_sum_factorization n

private theorem term_log_nonneg {p m : ℕ} (hp : p.Prime) :
    0 ≤ (m.factorization p : ℝ) * Real.log (p : ℝ) :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))

private theorem term_log_le {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    (m.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log (m : ℝ) := by
  rw [← Real.log_pow]
  apply Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _)
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) ((hp.pow_dvd_iff_le_factorization hm).mpr le_rfl)

/-- The gap is bounded by the prime count up to the cutoff and the number of inputs
with a larger squared prime divisor, times a common bound for the logarithms. -/
private theorem lcm_gap_le (S : Finset ℕ) (u : ℕ → ℕ) (B : ℕ) (M : ℝ)
    (hS : S.Nonempty) (h0 : ∀ i ∈ S, u i ≠ 0)
    (hsize : ∀ i ∈ S, Real.log (u i : ℝ) ≤ M) (hM : 0 ≤ M) :
    let L := S.lcm u
    let A := S.filter fun i ↦ ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ u i
    0 ≤ Real.log (L : ℝ) - Real.log (rad L : ℝ) ∧
      Real.log (L : ℝ) - Real.log (rad L : ℝ) ≤ (Nat.primeCounting B + (A.card : ℝ)) * M := by
  dsimp only
  let L := S.lcm u
  let A := S.filter fun i ↦ ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ u i
  let W := L.primeFactors
  let D (p : ℕ) : ℝ := ((L.factorization p : ℝ) - 1) * Real.log (p : ℝ)
  have hD (p : ℕ) (hp : p ∈ W) : 0 ≤ D p := by
    have hv : 1 ≤ L.factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hv))
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
  have hgap : Real.log (L : ℝ) - Real.log (rad L : ℝ) = ∑ p ∈ W, D p := by
    rw [log_eq_sum, log_rad_eq_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    dsimp [D]
    ring
  have hwitness (p : ℕ) : ∃ i ∈ S, L.factorization p = (u i).factorization p := by
    rw [show L.factorization p = S.sup (fun i ↦ (u i).factorization p)
      from Finset.factorization_lcm h0 p]
    exact S.exists_mem_eq_sup hS _
  change 0 ≤ Real.log (L : ℝ) - Real.log (rad L : ℝ) ∧
    Real.log (L : ℝ) - Real.log (rad L : ℝ) ≤ (Nat.primeCounting B + (A.card : ℝ)) * M
  rw [hgap]
  refine ⟨sum_nonneg hD, ?_⟩
  rw [← sum_filter_add_sum_filter_not W (fun p ↦ p ≤ B) D, add_mul]
  apply add_le_add
  · have hcard : (W.filter (fun p ↦ p ≤ B)).card ≤ Nat.primeCounting B := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      apply card_le_card
      intro p hp
      obtain ⟨hpW, hpB⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hpB), Nat.prime_of_mem_primeFactors hpW⟩
    calc
      _ ≤ ∑ _p ∈ W.filter (fun p ↦ p ≤ B), M := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpW, _⟩ := mem_filter.mp hp
        have pp := Nat.prime_of_mem_primeFactors hpW
        obtain ⟨i, hi, hval⟩ := hwitness p
        have hlog : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast pp.one_lt.le)
        dsimp [D]
        rw [hval]
        calc
          _ ≤ ((u i).factorization p : ℝ) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hlog
          _ ≤ Real.log (u i : ℝ) := term_log_le pp (h0 i hi)
          _ ≤ M := hsize i hi
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM
  · let Q := W.filter (fun p ↦ ¬ p ≤ B)
    change (∑ p ∈ Q, D p) ≤ (A.card : ℝ) * M
    calc
      _ ≤ ∑ p ∈ Q, ∑ i ∈ A, ((u i).factorization p : ℝ) * Real.log (p : ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpW, hpB⟩ := mem_filter.mp hp
        have pp := Nat.prime_of_mem_primeFactors hpW
        by_cases hval : 2 ≤ L.factorization p
        · obtain ⟨i, hi, he⟩ := hwitness p
          have hip : p ^ 2 ∣ u i := (pp.pow_dvd_iff_le_factorization (h0 i hi)).mpr (he ▸ hval)
          have hiA : i ∈ A := mem_filter.mpr ⟨hi, p, pp, lt_of_not_ge hpB, hip⟩
          dsimp [D]
          rw [he]
          have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast pp.one_lt.le)
          exact (mul_le_mul_of_nonneg_right (by linarith) hlog).trans
            (single_le_sum (fun j _ ↦ term_log_nonneg (m := u j) pp) hiA)
        · have hv : L.factorization p = 1 := by
            have hne : L.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hpW
            omega
          simpa [D, hv] using
            (sum_nonneg (s := A) (fun i _ ↦ term_log_nonneg (m := u i) pp))
      _ = ∑ i ∈ A, ∑ p ∈ Q, ((u i).factorization p : ℝ) * Real.log (p : ℝ) := sum_comm
      _ ≤ ∑ _i ∈ A, M := by
        apply sum_le_sum
        intro i hi
        have hiS := (mem_filter.mp hi).1
        have hsum : (∑ p ∈ Q, ((u i).factorization p : ℝ) * Real.log (p : ℝ)) ≤
            Real.log (u i : ℝ) := by
          rw [log_eq_sum]
          calc
            _ = ∑ p ∈ Q.filter (· ∈ (u i).primeFactors),
                ((u i).factorization p : ℝ) * Real.log (p : ℝ) := by
              symm
              apply sum_subset (filter_subset _ _)
              intro p hpQ hp
              have hpf : p ∉ (u i).primeFactors := fun h ↦ hp (mem_filter.mpr ⟨hpQ, h⟩)
              have hz : (u i).factorization p = 0 := by
                by_contra h
                exact hpf (Finsupp.mem_support_iff.mpr h)
              simp [hz]
            _ ≤ _ := by
              apply sum_le_sum_of_subset_of_nonneg
              · exact fun p hp ↦ (mem_filter.mp hp).2
              · exact fun p hp _ ↦ term_log_nonneg (Nat.prime_of_mem_primeFactors hp)
        exact hsum.trans (hsize i hiS)
      _ = _ := by rw [sum_const, nsmul_eq_mul]


private theorem prime_count_littleO (C : ℕ) (hC : 0 < C) :
    (fun N : ℕ ↦ (Nat.primeCounting (C * N) : ℝ)) =o[atTop] (fun N ↦ (N : ℝ)) := by
  have hCr : 0 < (C : ℝ) := by exact_mod_cast hC
  have hnat : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ ↦ (C : ℝ) * N) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hCr).mpr hnat
  have hlog := Real.inv_log_isLittleO_one.comp_tendsto ht
  have hbound : (fun N : ℕ ↦ (Nat.primeCounting (C * N) : ℝ)) =O[atTop]
      (fun N : ℕ ↦ (Real.log ((C : ℝ) * N))⁻¹ * N) := by
    apply IsBigO.of_bound ((Real.log 4 + 1) * (C : ℝ))
    filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1)),
      ht.eventually (eventually_ge_atTop (1 : ℝ))] with N h hN
    have hfloor : ⌊(C : ℝ) * (N : ℝ)⌋₊ = C * N := by
      rw [← Nat.cast_mul, Nat.floor_natCast]
    change (Nat.primeCounting ⌊(C : ℝ) * N⌋₊ : ℝ) ≤
      (Real.log 4 + 1) * ((C : ℝ) * N) / Real.log ((C : ℝ) * N) at h
    rw [hfloor] at h
    change ‖(Nat.primeCounting (C * N) : ℝ)‖ ≤
      (Real.log 4 + 1) * (C : ℝ) * ‖(Real.log ((C : ℝ) * N))⁻¹ * N‖
    have hl : 0 ≤ Real.log ((C : ℝ) * N) := Real.log_nonneg hN
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hl) (Nat.cast_nonneg _))]
    apply h.trans_eq
    rw [div_eq_mul_inv]
    ring
  refine hbound.trans_isLittleO ?_
  simpa only [Pi.mul_apply, Function.comp_apply, one_mul] using
    hlog.mul_isBigO (isBigO_refl (fun N : ℕ ↦ (N : ℝ)) atTop)

/-- Counting arguments supporting a large prime square controls the entire LCM loss. -/
private theorem lcm_gap_littleO (f : ℤ[X]) (hd : 2 ≤ f.natDegree)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) {C : ℕ} (hC : 0 < C)
    (hcount : (fun N : ℕ ↦ (((Icc 1 N).filter fun n : ℕ ↦ ∃ p : ℕ,
      p.Prime ∧ C * N < p ∧ p ^ 2 ∣ (f.eval (n : ℤ)).natAbs).card : ℝ)) =o[atTop]
      (fun N ↦ (N : ℝ))) :
    (fun N : ℕ ↦ Real.log (lcmValues f N : ℝ) - Real.log (rad (lcmValues f N) : ℝ)) =o[atTop]
      (fun N ↦ (N : ℝ) * Real.log (N : ℝ)) := by
  obtain ⟨K, hK⟩ := log_eval_bound f
  let E (N : ℕ) := (Icc 1 N).filter fun n : ℕ ↦ ∃ p : ℕ,
    p.Prime ∧ C * N < p ∧ p ^ 2 ∣ (f.eval (n : ℤ)).natAbs
  let L (N : ℕ) := Real.log (lcmValues f N : ℝ) - Real.log (rad (lcmValues f N) : ℝ)
  let U (N : ℕ) := (Nat.primeCounting (C * N) : ℝ) + (E N).card
  have hua : U =o[atTop] (fun N : ℕ ↦ (N : ℝ)) := (prime_count_littleO C hC).add hcount
  have hmain : (fun N ↦ U N * (K * Real.log (N : ℝ))) =o[atTop]
      (fun N : ℕ ↦ (N : ℝ) * Real.log (N : ℝ)) :=
    hua.mul_isBigO ((isBigO_refl (fun N : ℕ ↦ Real.log (N : ℝ)) atTop).const_mul_left (K : ℝ))
  apply IsBigO.trans_isLittleO (g := fun N ↦ U N * (K * Real.log (N : ℝ))) _ hmain
  apply IsBigO.of_bound'
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have h := lcm_gap_le (Icc 1 N) (fun n ↦ (f.eval (n : ℤ)).natAbs) (C * N)
    ((K : ℝ) * Real.log (N : ℝ)) ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    (fun n _ ↦ eval_natAbs_ne_zero f hd hf n)
    (fun n hn ↦ hK hN (mem_Icc.mp hn).2 (eval_natAbs_ne_zero f hd hf n))
    (mul_nonneg (Nat.cast_nonneg _) hlogN)
  change 0 ≤ L N ∧ L N ≤ U N * (K * Real.log (N : ℝ)) at h
  rw [show (Real.log (lcmValues f N : ℝ) - Real.log (rad (lcmValues f N) : ℝ)) = L N by rfl,
    Real.norm_eq_abs, abs_of_nonneg h.1, Real.norm_eq_abs]
  exact h.2.trans (le_abs_self _)

/-- Quadratic values never need the large-square hypothesis. -/
private theorem quadratic_large_square_empty (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    ∃ C : ℕ, 0 < C ∧ (fun N : ℕ ↦ (((Icc 1 N).filter fun n : ℕ ↦ ∃ p : ℕ,
      p.Prime ∧ C * N < p ∧ p ^ 2 ∣ (f.eval (n : ℤ)).natAbs).card : ℝ)) =o[atTop]
      (fun N ↦ (N : ℝ)) := by
  let C := 1 + ∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs
  have hC : 0 < C := by dsimp [C]; omega
  refine ⟨C, hC, ?_⟩
  have hzero : (fun N : ℕ ↦ (((Icc 1 N).filter fun n : ℕ ↦ ∃ p : ℕ,
      p.Prime ∧ C * N < p ∧ p ^ 2 ∣ (f.eval (n : ℤ)).natAbs).card : ℝ)) =ᶠ[atTop]
      (fun _ ↦ 0) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    suffices h : (Icc 1 N).filter (fun n : ℕ ↦ ∃ p : ℕ,
      p.Prime ∧ C * N < p ∧ p ^ 2 ∣ (f.eval (n : ℤ)).natAbs) = ∅ by simp [h]
    apply filter_eq_empty_iff.mpr
    intro n hn h
    obtain ⟨p, hp, hnlt, hdiv⟩ := h
    have hne := eval_natAbs_ne_zero f (by omega) hf n
    have hval := eval_natAbs_bound f hN (mem_Icc.mp hn).2
    change (f.eval (n : ℤ)).natAbs ≤ C * N ^ f.natDegree at hval
    rw [hd] at hval
    have hsize : p ^ 2 ≤ C * N ^ 2 := (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdiv).trans hval
    have hCN : C * N ^ 2 ≤ (C * N) ^ 2 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    exact (not_lt_of_ge (hsize.trans hCN)) (Nat.pow_lt_pow_left hnlt (by decide))
  exact (isLittleO_zero _ _).congr' hzero.symm (EventuallyEq.refl _ _)

/-- Cilleruelo's ordinary LCM asymptotic in degree two. -/
def H1 : Prop :=
  ∀ f : ℤ[X], f.natDegree = 2 → Irreducible (f.map (Int.castRingHom ℚ)) →
    (fun N : ℕ ↦ Real.log (lcmValues f N : ℝ)) ~[atTop]
      (fun N : ℕ ↦ ((f.natDegree : ℝ) - 1) * (N : ℝ) * Real.log (N : ℝ))

/-- Cilleruelo's ordinary LCM asymptotic above degree two. -/
def H2 : Prop :=
  ∀ f : ℤ[X], 3 ≤ f.natDegree → Irreducible (f.map (Int.castRingHom ℚ)) →
    (fun N : ℕ ↦ Real.log (lcmValues f N : ℝ)) ~[atTop]
      (fun N : ℕ ↦ ((f.natDegree : ℝ) - 1) * (N : ℝ) * Real.log (N : ℝ))

/-- The large-prime-square tail for cubic and quartic inputs. -/
def H3 : Prop :=
  ∀ f : ℤ[X], 3 ≤ f.natDegree → f.natDegree ≤ 4 →
    Irreducible (f.map (Int.castRingHom ℚ)) → ∃ C : ℕ, 0 < C ∧
      (fun N : ℕ ↦ (((Icc 1 N).filter fun n : ℕ ↦ ∃ p : ℕ,
        p.Prime ∧ C * N < p ∧ p ^ 2 ∣ (f.eval (n : ℤ)).natAbs).card : ℝ)) =o[atTop]
        (fun N ↦ (N : ℝ))

/-- The large-prime-square tail in degrees at least five. -/
def H4 : Prop :=
  ∀ f : ℤ[X], 5 ≤ f.natDegree → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∃ C : ℕ, 0 < C ∧
      (fun N : ℕ ↦ (((Icc 1 N).filter fun n : ℕ ↦ ∃ p : ℕ,
        p.Prime ∧ C * N < p ∧ p ^ 2 ∣ (f.eval (n : ℤ)).natAbs).card : ℝ)) =o[atTop]
        (fun N ↦ (N : ℝ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_1911_00168.main := by
  intro h₁ h₂ h₃ h₄ f hd hf
  have hlcm : (fun N : ℕ ↦ Real.log (lcmValues f N : ℝ)) ~[atTop]
      (fun N : ℕ ↦ ((f.natDegree : ℝ) - 1) * (N : ℝ) * Real.log (N : ℝ)) := by
    by_cases h : f.natDegree = 2
    · exact h₁ f h hf
    · exact h₂ f (by omega) hf
  have htail : ∃ C : ℕ, 0 < C ∧
      (fun N : ℕ ↦ (((Icc 1 N).filter fun n : ℕ ↦ ∃ p : ℕ,
        p.Prime ∧ C * N < p ∧ p ^ 2 ∣ (f.eval (n : ℤ)).natAbs).card : ℝ)) =o[atTop]
        (fun N ↦ (N : ℝ)) := by
    by_cases h : f.natDegree = 2
    · exact quadratic_large_square_empty f h hf
    · by_cases h' : f.natDegree ≤ 4
      · exact h₃ f (by omega) h' hf
      · exact h₄ f (by omega) hf
  obtain ⟨C, hC, hc⟩ := htail
  have hg := lcm_gap_littleO f hd hf hC hc
  have hd' : (f.natDegree : ℝ) - 1 ≠ 0 := by
    have hdR : (2 : ℝ) ≤ f.natDegree := by exact_mod_cast hd
    linarith
  have hscaled := hg.const_mul_right hd'
  have hscaled' : (fun N : ℕ ↦ Real.log (lcmValues f N : ℝ) - Real.log (rad (lcmValues f N) : ℝ))
      =o[atTop] (fun N : ℕ ↦ ((f.natDegree : ℝ) - 1) * (N : ℝ) * Real.log (N : ℝ)) := by
    simpa only [Pi.mul_apply, mul_assoc] using hscaled
  refine (hlcm.sub_isLittleO hscaled').congr_left ?_
  exact Eventually.of_forall fun N ↦ sub_sub_cancel _ _

end

end OMA.R_arxiv_1911_00168_R1
