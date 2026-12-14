import OMAReductions.R_Green43_green_43_variants_general_exponent_R2
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Int.CardIntervalMod

/-!
# Green's Problem 43: the classical exponent range

An elementary dyadic prime count and a second-moment estimate give the uniform bound.
-/

-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped Topology BigOperators

namespace Green43ClassicalRange

private def dyadic (n : ℕ) : Finset ℕ := (Ioc n (2 * n)).filter Nat.Prime

private theorem dyadic_mem {n p : ℕ} (hp : p ∈ dyadic n) :
    p.Prime ∧ n < p ∧ p ≤ 2 * n := by
  simpa [dyadic, and_left_comm, and_comm, and_assoc] using hp

-- The central binomial coefficient gives a quantitative version of Bertrand's argument.
private theorem binomial_log_bound (n : ℕ) (hn : 4 ≤ n) :
    (n : ℝ) * log 4 ≤ log n +
      (√(2 * (n : ℝ)) + (dyadic n).card) * log (2 * n) + log 4 * (2 * n / 3) := by
  classical
  let S := (range (2 * n + 1)).filter Nat.Prime
  let f : ℕ → ℝ := fun p => log ((p : ℝ) ^ n.centralBinom.factorization p)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hprod : (n.centralBinom : ℝ) = ∏ p ∈ S, (p : ℝ) ^ n.centralBinom.factorization p := by
    have h : (∏ p ∈ S, p ^ n.centralBinom.factorization p) =
        ∏ p ∈ range (2 * n + 1), p ^ n.centralBinom.factorization p := by
      apply Finset.prod_filter_of_ne
      intro p hp hne
      contrapose! hne
      simp [Nat.factorization_eq_zero_of_not_prime _ hne]
    exact_mod_cast (Nat.prod_pow_factorization_centralBinom n).symm.trans h.symm
  have hf : log (n.centralBinom : ℝ) = ∑ p ∈ S, f p := by
    rw [hprod, Real.log_prod]
    intro p hp
    have hp' := (mem_filter.mp hp).2.pos
    positivity
  have hbin : (4 : ℝ) ^ n < (n : ℝ) * n.centralBinom := by
    exact_mod_cast Nat.four_pow_lt_mul_centralBinom n hn
  have hlo := Real.log_lt_log (by positivity : 0 < (4 : ℝ) ^ n) hbin
  have hb0 : (n.centralBinom : ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero n
  rw [Real.log_pow, Real.log_mul hn0.ne' hb0, hf] at hlo
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  let A := S.filter (fun p => p ≤ Nat.sqrt (2 * n))
  let B := S.filter (fun p => p ≤ 2 * n / 3)
  let C := dyadic n
  have hpoint : ∀ p ∈ S, f p ≤
      (if p ∈ A then log (2 * (n : ℝ)) else 0) +
      (if p ∈ B then log (p : ℝ) else 0) +
      (if p ∈ C then log (2 * (n : ℝ)) else 0) := by
    intro p hp
    obtain ⟨hp2, hprime⟩ := mem_filter.mp hp
    have hp2' : p ≤ 2 * n := by simpa using hp2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hlogp : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
    have hlogn : 0 ≤ log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
    have hbound : f p ≤ log (2 * (n : ℝ)) := by
      apply Real.log_le_log (pow_pos hp0 _)
      exact_mod_cast (Nat.pow_factorization_choose_le (p := p) (k := n)
        (show 0 < 2 * n by omega))
    by_cases ha : p ≤ Nat.sqrt (2 * n)
    · have ha' : p ∈ A := mem_filter.mpr ⟨hp, ha⟩
      simp only [ha', if_true]
      split_ifs <;> linarith
    by_cases hc : n < p
    · have hc' : p ∈ C := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hc, hp2'⟩, hprime⟩
      simp only [hc', if_true]
      split_ifs <;> linarith
    by_cases hb : p ≤ 2 * n / 3
    · have hb' : p ∈ B := mem_filter.mpr ⟨hp, hb⟩
      have hexp : n.centralBinom.factorization p ≤ 1 :=
        Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (lt_of_not_ge ha))
      have hle : f p ≤ log (p : ℝ) := by
        rw [show f p = _ from Real.log_pow _ _]
        have : (n.centralBinom.factorization p : ℝ) ≤ 1 := by exact_mod_cast hexp
        nlinarith
      simp only [hb', if_true]
      split_ifs <;> linarith
    · have hzero := Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
        (show 2 < n by omega) (le_of_not_gt hc) (show 2 * n < 3 * p by omega)
      simp only [f, hzero, pow_zero, Real.log_one]
      split_ifs <;> linarith
  have hAs : A.card ≤ Nat.sqrt (2 * n) := by
    calc
      A.card ≤ (Icc 1 (Nat.sqrt (2 * n))).card := by
        apply card_le_card
        intro p hp
        obtain ⟨hp', hps⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(mem_filter.mp hp').2.pos, hps⟩
      _ = _ := by simp [Nat.card_Icc]
  have hAr : (A.card : ℝ) ≤ √(2 * (n : ℝ)) := by
    apply le_trans (show (A.card : ℝ) ≤ (Nat.sqrt (2 * n) : ℝ) by exact_mod_cast hAs)
    exact_mod_cast Real.nat_sqrt_le_real_sqrt (a := 2 * n)
  have hB : B = Nat.primesLE (2 * n / 3) := by
    ext p
    simp only [B, S, mem_filter, mem_range, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, hp⟩, h⟩
      exact ⟨h, hp⟩
    · rintro ⟨h, hp⟩
      exact ⟨⟨by omega, hp⟩, h⟩
  have hBs : ∑ p ∈ B, log (p : ℝ) ≤ log 4 * (2 * (n : ℝ) / 3) := by
    rw [hB, ← Chebyshev.theta_eq_sum_primesLE_log]
    refine (Chebyshev.theta_le_log4_mul_x (by positivity)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by norm_num))
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := 3))
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, ← Finset.sum_filter] at hsum
  have hA' : S.filter (· ∈ A) = A := by ext p; simp [A]
  have hB' : S.filter (· ∈ B) = B := by ext p; simp [B]
  have hC' : S.filter (· ∈ C) = C := by
    ext p
    simp only [mem_filter]
    exact and_iff_right_of_imp fun hp => by
      obtain ⟨hp, _, hpp⟩ := dyadic_mem hp
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
  rw [hA', hB', hC', Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hlog : 0 ≤ log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hAr hlog
  change (∑ p ∈ S, f p) ≤ (A.card : ℝ) * _ + _ + ((dyadic n).card : ℝ) * _ at hsum
  linarith

private theorem eventually_log_le {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, log x ≤ c * x ^ r := by
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound hc,
    eventually_ge_atTop (0 : ℝ)] with x hx hx0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 _)] at hx
  exact (le_abs_self _).trans hx

private theorem eventually_dyadic :
    ∀ᶠ n : ℕ in atTop, (log 4 / 6) * (n : ℝ) ≤ (dyadic n).card * log (2 * n) := by
  have ht : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)
  have hh := ht.eventually (eventually_log_le (show (0 : ℝ) < 1 / 2 by norm_num)
    (show 0 < log 4 / 24 by exact div_pos (Real.log_pos (by norm_num)) (by norm_num)))
  filter_upwards [hh, eventually_ge_atTop (4 : ℕ)] with n hlog hn
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  change log (2 * (n : ℝ)) ≤ _ at hlog
  rw [← Real.sqrt_eq_rpow] at hlog
  have hs := Real.sq_sqrt (show 0 ≤ 2 * (n : ℝ) by positivity)
  have h1 : 1 ≤ √(2 * (n : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 : log (n : ℝ) ≤ log (2 * (n : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have h3 : 0 ≤ log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have h4 : log (n : ℝ) ≤ √(2 * (n : ℝ)) * log (2 * n) := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg (2 * (n : ℝ)))
  rw [← mul_assoc, mul_comm (√(2 * (n : ℝ))) (log 4 / 24), mul_assoc, ← pow_two, hs] at h5
  linarith [binomial_log_bound n hn]

private def residue (N : ℕ) (m b : ℤ) : Finset ℤ :=
  (Ioc (0 : ℤ) (N : ℤ)).filter (fun x => x ≡ b [ZMOD m])

private theorem residue_bounds (N : ℕ) {m : ℤ} (hm : 0 < m) (b : ℤ) :
    (N : ℝ) / (m : ℝ) - 1 ≤ (residue N m b).card ∧
    ((residue N m b).card : ℝ) ≤ (N : ℝ) / (m : ℝ) + 1 := by
  suffices h : (N : ℚ) / (m : ℚ) - 1 ≤ (residue N m b).card ∧
      ((residue N m b).card : ℚ) ≤ (N : ℚ) / (m : ℚ) + 1 by exact_mod_cast h
  let x : ℚ := (N - (b : ℚ)) / (m : ℚ)
  let y : ℚ := (0 - (b : ℚ)) / (m : ℚ)
  have hxy : y ≤ x := by dsimp [x, y]; gcongr; positivity
  have hdiff : x - y = (N : ℚ) / (m : ℚ) := by rw [show x - y = _ by rfl, ← sub_div]; ring
  have he : ((residue N m b).card : ℤ) = ⌊x⌋ - ⌊y⌋ := by
    unfold residue
    rw [Int.Ioc_filter_modEq_card _ _ hm]
    push_cast
    change max (⌊x⌋ - ⌊y⌋) 0 = ⌊x⌋ - ⌊y⌋
    exact max_eq_left (sub_nonneg.mpr (Int.floor_mono hxy))
  have he' : ((residue N m b).card : ℚ) = (⌊x⌋ : ℚ) - (⌊y⌋ : ℚ) := by exact_mod_cast he
  rw [← hdiff, he']
  have hx := Int.floor_le x
  have hy := Int.floor_le y
  have hx' := Int.lt_floor_add_one x
  have hy' := Int.lt_floor_add_one y
  constructor <;> linarith

private theorem residue_inter_le (N : ℕ) (a : ℕ → ℤ) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ((residue N p (a p) ∩ residue N q (a q)).card : ℝ) ≤ (N : ℝ) / ((p : ℝ) * q) + 1 := by
  let T := residue N p (a p) ∩ residue N q (a q)
  change (T.card : ℝ) ≤ _
  by_cases hT : T.Nonempty
  · obtain ⟨b, hb⟩ := hT
    have hmem : ∀ x ∈ T, x ∈ Ioc (0 : ℤ) N ∧ x ≡ a p [ZMOD (p : ℤ)] ∧ x ≡ a q [ZMOD (q : ℤ)] := by
      intro x hx
      have hh := mem_inter.mp hx
      exact ⟨(mem_filter.mp hh.1).1, (mem_filter.mp hh.1).2, (mem_filter.mp hh.2).2⟩
    have hsub : T ⊆ residue N ((p : ℤ) * q) b := by
      intro x hx
      obtain ⟨hxI, hxp, hxq⟩ := hmem x hx
      obtain ⟨_, hbp, hbq⟩ := hmem b hb
      refine mem_filter.mpr ⟨hxI, Int.modEq_and_modEq_iff_modEq_mul ?_ |>.mp
        ⟨hxp.trans hbp.symm, hxq.trans hbq.symm⟩⟩
      simpa using (Nat.coprime_primes hp hq).mpr hne
    have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hqz : (0 : ℤ) < q := by exact_mod_cast hq.pos
    have hup := (residue_bounds N (mul_pos hpz hqz) b).2
    push_cast at hup
    exact (by exact_mod_cast card_le_card hsub : (T.card : ℝ) ≤ (residue N ((p : ℤ) * q) b).card).trans hup
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, card_empty, Nat.cast_zero]
    positivity

-- Double-count incidences and ordered pairs of incidences, then use Cauchy–Schwarz.
private theorem moment_bound {ι β : Type*} [DecidableEq β] (P : Finset ι) (D : Finset β)
    (A : ι → Finset β) {L V : ℝ} (hL : 0 < L) (hV : 0 ≤ V) (hP : 0 < P.card)
    (hsub : ∀ p ∈ P, A p ⊆ D)
    (hlow : ∀ p ∈ P, L ≤ (A p).card)
    (hdiag : ∀ p ∈ P, ((A p).card : ℝ) ≤ 8 * L)
    (hoff : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ((A p ∩ A q).card : ℝ) ≤ V)
    (hcard : (P.card : ℝ) * V ≤ 8 * L) :
    (P.card : ℝ) * L ≤ 16 * D.card := by
  classical
  let I : ι → β → ℝ := fun p x => if x ∈ A p then 1 else 0
  let r : β → ℝ := fun x => ∑ p ∈ P, I p x
  have h1 : (∑ x ∈ D, r x) = ∑ p ∈ P, ((A p).card : ℝ) := by
    dsimp only [r]
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    simp only [I, sum_boole]
    rw [show D.filter (· ∈ A p) = A p by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp (fun hx => hsub p hp hx))]
  have hpair : ∀ p ∈ P, ∀ q ∈ P, (∑ x ∈ D, I p x * I q x) = ((A p ∩ A q).card : ℝ) := by
    intro p hp q _
    calc
      _ = ∑ x ∈ D, (if x ∈ A p ∩ A q then (1 : ℝ) else 0) := by
        apply sum_congr rfl
        intro x _
        by_cases hxp : x ∈ A p <;> by_cases hxq : x ∈ A q <;> simp [I, hxp, hxq]
      _ = _ := by
        rw [sum_boole, show D.filter (· ∈ A p ∩ A q) = A p ∩ A q by
          ext x
          exact mem_filter.trans (and_iff_right_of_imp (fun hx => hsub p hp (mem_inter.mp hx).1))]
  have h2 : (∑ x ∈ D, r x ^ 2) = ∑ p ∈ P, ∑ q ∈ P, ((A p ∩ A q).card : ℝ) := by
    simp only [r, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    simpa only [inter_comm (A q) (A p)] using hpair q hq p hp
  have hj : ∀ p ∈ P, (∑ q ∈ P, ((A p ∩ A q).card : ℝ)) ≤ 16 * L := by
    intro p hp
    calc
      _ ≤ ∑ q ∈ P, ((if q = p then 8 * L else 0) + V) := by
        apply sum_le_sum
        intro q hq
        by_cases he : q = p
        · subst q
          simpa using (hdiag p hp).trans (le_add_of_nonneg_right hV)
        · simpa [he] using hoff p hp q hq (Ne.symm he)
      _ = 8 * L + (P.card : ℝ) * V := by simp [sum_add_distrib, hp, nsmul_eq_mul]
      _ ≤ _ := by linarith
  have hlow' : (P.card : ℝ) * L ≤ ∑ x ∈ D, r x := by
    rw [h1, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hlow
  have hhigh : (∑ x ∈ D, r x ^ 2) ≤ (P.card : ℝ) * (16 * L) := by
    rw [h2, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hj
  have hcs : (∑ x ∈ D, r x) ^ 2 ≤ (D.card : ℝ) * (∑ x ∈ D, r x ^ 2) := by
    simpa [nsmul_eq_mul] using (sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℝ)) r)
  have hpos : 0 < (P.card : ℝ) * L := mul_pos (by exact_mod_cast hP) hL
  have hin := (pow_le_pow_left₀ hpos.le hlow' 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_left hhigh (by positivity)))
  apply le_of_mul_le_mul_right _ hpos
  nlinarith only [hin]

private theorem dyadic_range {X : ℝ} (hX : 0 ≤ X) {p : ℕ}
    (hn : 2 ≤ ⌊X⌋₊) (hp : p ∈ dyadic ⌊X⌋₊) : X ≤ (p : ℝ) ∧ (p : ℝ) < 2 * X := by
  obtain ⟨hprime, hlo, hhi⟩ := dyadic_mem hp
  refine ⟨(Nat.lt_of_floor_lt hlo).le, ?_⟩
  have hne : p ≠ 2 * ⌊X⌋₊ := by
    intro he
    have hh : 2 ∣ p := ⟨_, he⟩
    have hpeq := (hprime.eq_one_or_self_of_dvd 2 hh).resolve_left (by norm_num)
    omega
  have hlt : (p : ℝ) < 2 * (⌊X⌋₊ : ℝ) := by exact_mod_cast lt_of_le_of_ne hhi hne
  exact hlt.trans_le (by gcongr; exact Nat.floor_le hX)

private theorem sieve_bound (N : ℕ) (a : ℕ → ℤ) {X : ℝ} (hX : 0 < X)
    (hn : 2 ≤ ⌊X⌋₊) (hN : 4 * X ≤ (N : ℝ)) (hN' : X ^ 2 ≤ (N : ℝ))
    (hk : 0 < (dyadic ⌊X⌋₊).card) :
    (N : ℝ) * (dyadic ⌊X⌋₊).card ≤ 64 * X * Green43.sievedCard N a X (2 * X) := by
  classical
  let P := dyadic ⌊X⌋₊
  let A := fun p : ℕ => residue N (p : ℤ) (a p)
  let D := Green43.sievedSet N a X (2 * X)
  let L := (N : ℝ) / (4 * X)
  let V := 2 * ((N : ℝ) / X ^ 2)
  have hn0 : (0 : ℝ) < N := by linarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hL1 : 1 ≤ L := (le_div_iff₀ (by positivity)).mpr (by simpa using hN)
  have hV1 : 1 ≤ (N : ℝ) / X ^ 2 := (le_div_iff₀ (by positivity)).mpr (by simpa using hN')
  have hsub : ∀ p ∈ P, A p ⊆ D := by
    intro p hp x hx
    obtain ⟨hxp, hxm⟩ := mem_filter.mp hx
    obtain ⟨hx0, hxN⟩ := mem_Ioc.mp hxp
    obtain ⟨hlo, hhi⟩ := dyadic_range hX.le hn hp
    unfold D Green43.sievedSet
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hxN⟩,
      p, (dyadic_mem hp).1, hlo, hhi, hxm.symm.dvd⟩
  have hcounts : ∀ p ∈ P, L ≤ (A p).card ∧ ((A p).card : ℝ) ≤ 8 * L := by
    intro p hp
    obtain ⟨hlo, hhi⟩ := dyadic_range hX.le hn hp
    have hpz : (0 : ℤ) < p := by exact_mod_cast (dyadic_mem hp).1.pos
    obtain ⟨hl, hu⟩ := residue_bounds N hpz (a p)
    push_cast at hl hu
    change (N : ℝ) / (p : ℝ) - 1 ≤ (A p).card at hl
    change ((A p).card : ℝ) ≤ (N : ℝ) / (p : ℝ) + 1 at hu
    have hl' : (N : ℝ) / (2 * X) ≤ (N : ℝ) / (p : ℝ) := by
      gcongr
      exact hX.trans_le hlo
    have hu' : (N : ℝ) / (p : ℝ) ≤ (N : ℝ) / X := by gcongr
    have he : (N : ℝ) / X = 4 * L := by dsimp [L]; ring
    have he' : (N : ℝ) / (2 * X) = 2 * L := by dsimp [L]; ring
    rw [he'] at hl'
    rw [he] at hu'
    exact ⟨by linarith, by linarith⟩
  have hoff : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ((A p ∩ A q).card : ℝ) ≤ V := by
    intro p hp q hq hne
    apply (residue_inter_le N a (dyadic_mem hp).1 (dyadic_mem hq).1 hne).trans
    have hpq : X ^ 2 ≤ (p : ℝ) * (q : ℝ) := by
      rw [pow_two]
      gcongr
      · exact (dyadic_range hX.le hn hp).1
      · exact (dyadic_range hX.le hn hq).1
    have hdiv : (N : ℝ) / ((p : ℝ) * (q : ℝ)) ≤ (N : ℝ) / X ^ 2 := by gcongr
    dsimp [V]
    linarith
  have hkX : (P.card : ℝ) ≤ X := by
    refine le_trans ?_ (Nat.floor_le hX.le)
    have hh : P.card ≤ (Ioc ⌊X⌋₊ (2 * ⌊X⌋₊)).card := card_filter_le _ _
    rw [Nat.card_Ioc] at hh
    exact_mod_cast (show P.card ≤ ⌊X⌋₊ by omega)
  have hc : (P.card : ℝ) * V ≤ 8 * L := by
    calc
      _ ≤ X * V := mul_le_mul_of_nonneg_right hkX hV
      _ = _ := by dsimp [L, V]; field_simp; ring
  have hm := moment_bound P D A hL hV hk hsub (fun p hp => (hcounts p hp).1)
    (fun p hp => (hcounts p hp).2) hoff hc
  dsimp only [L] at hm
  have hm' := (div_le_iff₀ (show 0 < 4 * X by positivity)).mp
    (show (P.card : ℝ) * (N : ℝ) / (4 * X) ≤ 16 * D.card by simpa only [mul_div_assoc] using hm)
  change (N : ℝ) * P.card ≤ 64 * X * D.card
  nlinarith only [hm']

private theorem classical_range : ∀ α : ℝ, 0 < α → α < 1 / 2 → Green43.SievedLowerBoundExp α := by
  intro α hα hαh
  change ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
    (N : ℝ) ^ (1 - ε) ≤ Green43.sievedCard N a ((N : ℝ) ^ α) (2 * (N : ℝ) ^ α)
  intro ε hε
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htX := (tendsto_rpow_atTop hα).comp hcast
  have hfloor := (tendsto_nat_floor_atTop (α := ℝ)).comp htX
  have hprime := hfloor.eventually eventually_dyadic
  have hwide := ((tendsto_rpow_atTop (show 0 < 1 - α by linarith)).comp hcast).eventually
    (eventually_ge_atTop (4 : ℝ))
  have hlog4 : 0 < log (4 : ℝ) := Real.log_pos (by norm_num)
  let c := log 4 / (12 * 64)
  have hc : 0 < c := by dsimp [c]; positivity
  have hlog := (hcast.const_mul_atTop (show (0 : ℝ) < 2 by norm_num)).eventually
    (eventually_log_le hε (show 0 < c / (2 : ℝ) ^ ε by positivity))
  filter_upwards [hprime, hfloor.eventually (eventually_ge_atTop (2 : ℕ)),
    hwide, hlog, eventually_ge_atTop (1 : ℕ)] with N hp hn hw hl hN a
  let X := (N : ℝ) ^ α
  let n := ⌊X⌋₊
  let k := (dyadic n).card
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by positivity
  have hX : 0 < X := Real.rpow_pos_of_pos hn0 _
  change 2 ≤ n at hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  change (log 4 / 6) * (n : ℝ) ≤ (k : ℝ) * log (2 * (n : ℝ)) at hp
  have hk : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz, Nat.cast_zero, zero_mul] at hp
    exact (not_le_of_gt (mul_pos (by positivity) (by linarith : (0 : ℝ) < n))) hp
  have hnX : (n : ℝ) ≤ X := Nat.floor_le hX.le
  have hXn : X ≤ 2 * n := by
    have h := Nat.lt_floor_add_one X
    change X < (n : ℝ) + 1 at h
    linarith
  have hbig : 4 * X ≤ (N : ℝ) := by
    change (4 : ℝ) ≤ (N : ℝ) ^ (1 - α) at hw
    calc
      _ ≤ (N : ℝ) ^ (1 - α) * X := mul_le_mul_of_nonneg_right hw hX.le
      _ = _ := by rw [show X = (N : ℝ) ^ α by rfl, ← Real.rpow_add hn0,
        sub_add_cancel, Real.rpow_one]
  have hbig' : X ^ 2 ≤ (N : ℝ) := by
    rw [show X = (N : ℝ) ^ α by rfl, pow_two, ← Real.rpow_add hn0]
    calc
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = _ := Real.rpow_one _
  have hplog : (log 4 / 12) * X ≤ (k : ℝ) * log (2 * X) := by
    calc
      _ ≤ (log 4 / 12) * (2 * n) := mul_le_mul_of_nonneg_left hXn (by positivity)
      _ = (log 4 / 6) * n := by ring
      _ ≤ _ := hp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.log_le_log (by positivity) (by gcongr)
  have hlogN : log (2 * (N : ℝ)) ≤ c * (N : ℝ) ^ ε := by
    change log (2 * (N : ℝ)) ≤ (c / (2 : ℝ) ^ ε) * (2 * (N : ℝ)) ^ ε at hl
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn0.le] at hl
    have htwo : (0 : ℝ) < (2 : ℝ) ^ ε := by positivity
    convert hl using 1
    field_simp
  have hlogX : log (2 * X) ≤ c * (N : ℝ) ^ ε :=
    (Real.log_le_log (by positivity) (by linarith)).trans hlogN
  have hklarge : 64 * X ≤ (k : ℝ) * (N : ℝ) ^ ε := by
    have hh := hplog.trans (mul_le_mul_of_nonneg_left hlogX (by positivity : (0 : ℝ) ≤ k))
    apply le_of_mul_le_mul_left _ hc
    dsimp only [c] at hh ⊢
    linarith only [hh]
  have hs := sieve_bound N a hX hn hbig hbig' hk
  change (N : ℝ) * (k : ℝ) ≤ _ at hs
  have he : (N : ℝ) ^ ε * (N : ℝ) ^ (1 - ε) = (N : ℝ) := by
    rw [← Real.rpow_add hn0, show ε + (1 - ε) = 1 by ring, Real.rpow_one]
  have hh : (64 * X) * (N : ℝ) ^ (1 - ε) ≤ (N : ℝ) * (k : ℝ) := by
    calc
      _ ≤ ((k : ℝ) * (N : ℝ) ^ ε) * (N : ℝ) ^ (1 - ε) :=
        mul_le_mul_of_nonneg_right hklarge (Real.rpow_nonneg hn0.le (1 - ε))
      _ = _ := by rw [mul_assoc, he, mul_comm]
  exact le_of_mul_le_mul_left (hh.trans hs) (by positivity)

end Green43ClassicalRange

open Green43ClassicalRange in
theorem OMA.solution : OMA.R_Green43_green_43_variants_general_exponent_R2.H1 := by
  exact classical_range
