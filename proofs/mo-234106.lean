import OMAStatements.S_mo_234106

open OMA.S_mo_234106
open scoped BigOperators Topology
open Filter

noncomputable def oma_betaChar : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma oma_betaChar_real (a : ZMod 4) : (oma_betaChar a).im = 0 := by
  change ((ZMod.χ₄ a : ℤ) : ℂ).im = 0
  simp

lemma oma_betaChar_ne_one : oma_betaChar ≠ 1 := by
  intro h
  have h' := DFunLike.congr_fun h (3 : ZMod 4)
  change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) = (1 : DirichletCharacter ℂ 4) 3 at h'
  rw [show ZMod.χ₄ (3 : ZMod 4) = -1 by decide, MulChar.one_apply (by decide)] at h'
  norm_num at h'

lemma oma_betaChar_primitive : oma_betaChar.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have h : oma_betaChar.conductor ∣ 4 := DirichletCharacter.conductor_dvd_level _
  have hn : oma_betaChar.conductor ≠ 1 :=
    fun h => oma_betaChar_ne_one (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
  have hc : oma_betaChar.conductor = 2 ∨ oma_betaChar.conductor = 4 := by
    have := Nat.le_of_dvd (by decide : 0 < 4) h
    interval_cases oma_betaChar.conductor <;> simp_all
  rcases hc with h2 | h4
  · have h' := DirichletCharacter.changeLevel_primitiveCharacter oma_betaChar
    have hh : (oma_betaChar.primitiveCharacter : DirichletCharacter ℂ oma_betaChar.conductor) = 1 := by
      have hsub : ∀ n : ℕ, n = 2 → Subsingleton (DirichletCharacter ℂ n) := by
        intro n hn
        subst n
        refine ⟨fun χ ψ => ?_⟩
        ext a
        fin_cases a <;> first | exact (map_one χ).trans (map_one ψ).symm | simp
      exact (hsub _ h2).allEq _ _
    exact (oma_betaChar_ne_one (by simpa [hh] using h'.symm)).elim
  · exact h4

noncomputable def oma_c (n : ℕ) : ℝ := (oma_betaChar (n : ZMod 4)).re

lemma oma_c_mul (a b : ℕ) : oma_c (a*b) = oma_c a * oma_c b := by
  simp [oma_c, Complex.mul_re, oma_betaChar_real]

lemma oma_char_cast (a : ZMod 4) :
    (oma_betaChar a).re = (ZMod.χ₄ a : ℝ) := by
  change (((ZMod.χ₄ a : ℤ) : ℂ)).re = _
  simp

lemma oma_c_mod (n : ℕ) :
    oma_c n = if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 := by
  have hv : (n : ZMod 4).val = n % 4 := ZMod.val_natCast 4 n
  unfold oma_c
  rw [oma_char_cast, ← hv]
  generalize (n : ZMod 4) = a
  have hh : ZMod.χ₄ a = if a.val = 1 then (1:ℤ) else if a.val = 3 then -1 else 0 := by
    fin_cases a <;> decide +kernel
  rw [hh]
  split <;> (try split) <;> norm_num

lemma oma_c_values (n : ℕ) : oma_c n = 0 ∨ oma_c n = 1 ∨ oma_c n = -1 := by
  rw [oma_c_mod]
  split <;> (try split) <;> norm_num

lemma oma_c_sq {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : oma_c p ^ 2 = 1 := by
  have he := hp.eq_two_or_odd.resolve_left h2
  rw [oma_c_mod]
  split <;> (try split) <;> norm_num <;> omega

noncomputable def oma_w (n : ℕ) : ℝ := ((n+1 : ℕ) : ℝ) ^ (-(1/8) : ℝ)

lemma oma_w_pos (n : ℕ) : 0 < oma_w n := by unfold oma_w; positivity

lemma oma_w_anti : Antitone oma_w := by
  intro a b hab
  unfold oma_w
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.succ_le_succ hab) (by norm_num)

lemma oma_w_lim : Tendsto oma_w atTop (𝓝 0) := by
  unfold oma_w
  apply (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/8 : ℝ))).comp
  exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

lemma oma_abel (f w : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, f i * w i =
      (∑ i ∈ Finset.range m, f i) * w m +
      ∑ i ∈ Finset.range m, (∑ j ∈ Finset.range (i+1), f j) * (w i - w (i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Nat.succ_eq_add_one, Finset.sum_range_succ, ih]
    ring

lemma oma_weight_bound (f : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (d : ℕ)
    (hz : ∀ i < d, f i = 0)
    (hf : ∀ i, (∑ j ∈ Finset.range (i+1), f j) * oma_w i ^ 2 ≤ C)
    (m : ℕ) : (∑ i ∈ Finset.range m, f i * oma_w i ^ 3) ≤ 3*C*oma_w d := by
  let F := fun i => ∑ j ∈ Finset.range i, f j
  have hzero (i : ℕ) (hi : i ≤ d) : F i = 0 := by
    exact Finset.sum_eq_zero fun j hj => hz j ((Finset.mem_range.mp hj).trans_le hi)
  have hstep (i : ℕ) :
      F (i+1) * (oma_w i ^ 3 - oma_w (i+1) ^ 3) ≤
        3*C*(oma_w (max d i) - oma_w (max d (i+1))) := by
    by_cases hi : d ≤ i
    · rw [max_eq_right hi, max_eq_right (by omega : d ≤ i+1)]
      have ha := oma_w_pos i
      have hb := oma_w_pos (i+1)
      have hl := oma_w_anti (Nat.le_succ i)
      have hh : 0 ≤ oma_w i ^ 2 + oma_w i * oma_w (i+1) + oma_w (i+1)^2 := by positivity
      have hle : oma_w i ^ 2 + oma_w i * oma_w (i+1) + oma_w (i+1)^2 ≤ 3*oma_w i^2 := by
        nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hl), mul_nonneg hb.le (sub_nonneg.mpr hl)]
      by_cases hF : 0 ≤ F (i+1)
      · have hx := mul_le_mul_of_nonneg_left hle hF
        have hy := mul_le_mul_of_nonneg_right (hf i) (show 0 ≤ (3:ℝ) by norm_num)
        calc
          _ = (F (i+1) * (oma_w i ^ 2 + oma_w i * oma_w (i+1) + oma_w (i+1)^2)) *
                (oma_w i - oma_w (i+1)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hl)
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hF)
          (sub_nonneg.mpr (pow_le_pow_left₀ hb.le hl 3))) (by positivity)
    · rw [hzero _ (by omega), max_eq_left (by omega : i ≤ d),
        max_eq_left (by omega : i+1 ≤ d)]
      simp
  have hend : F m * oma_w m ^ 3 ≤ 3*C*oma_w (max d m) := by
    by_cases hm : m ≤ d
    · rw [hzero _ hm, zero_mul]
      exact mul_nonneg (by positivity) (oma_w_pos _).le
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [max_eq_right (by omega : d ≤ i+1)]
      have ha := oma_w_pos i
      have hb := oma_w_pos (i+1)
      have hl := oma_w_anti (Nat.le_succ i)
      by_cases hF : 0 ≤ F (i+1)
      · have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hl 2) hF
        have hy : F (i+1)*oma_w (i+1)^2 ≤ C := hx.trans (hf i)
        calc
          _ = (F (i+1)*oma_w (i+1)^2)*oma_w (i+1) := by ring
          _ ≤ C*oma_w (i+1) := mul_le_mul_of_nonneg_right hy hb.le
          _ ≤ _ := by nlinarith
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hF) (by positivity)) (by positivity)
  have ht : ∀ n, (∑ i ∈ Finset.range n, 3*C*(oma_w (max d i) - oma_w (max d (i+1)))) =
      3*C*(oma_w d - oma_w (max d n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [oma_abel f (fun i => oma_w i ^ 3) m]
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range m) => hstep i)
  change (∑ i ∈ Finset.range m, F (i+1) * (oma_w i ^ 3 - oma_w (i+1) ^ 3)) ≤ _ at hh
  rw [ht] at hh
  change F m * oma_w m ^ 3 + _ ≤ _
  linarith

lemma oma_w_pow (n k : ℕ) :
    oma_w n ^ k = ((n+1 : ℕ) : ℝ) ^ (-(1/8) * (k : ℝ)) := by
  unfold oma_w
  rw [Real.rpow_mul (by positivity), Real.rpow_natCast]

lemma oma_prime_segment {N x : ℕ} {A : Finset ℕ}
    (hA : ∀ p ∈ A, N < p ∧ p.Prime ∧ oma_betaChar (p : ZMod 4) = 1)
    (hx : x < (N + 1)^2) (hx1 : 1 < x) :
    (partialSum oma_betaChar (1/8) (smallPrimes N ∪ A) (x : ℝ)).re ≤
      1 + ∑ p ∈ (Finset.Ico (N+1) x).filter Nat.Prime,
        oma_c p / (p : ℝ)^(1/8 : ℝ) := by
  classical
  have hs (p : ℕ) : p ∈ smallPrimes N ↔ p ≤ N ∧ p.Prime := by
    simp [smallPrimes]
  have hsP (p : ℕ) (hp : p ∈ smallPrimes N ∪ A) : Nat.Prime p := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact ((hs p).mp hp).2
    · exact (hA p hp).2.1
  let T := (Finset.Ico (N+1) x).filter Nat.Prime
  let U := T.filter (fun p => p ∉ A)
  have heq : ((Finset.Ico 1 x).filter (fun n => ∀ p ∈ smallPrimes N ∪ A, ¬ p ∣ n))
      = insert 1 U := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, U, T]
    constructor
    · rintro ⟨⟨hn, hn'⟩, h⟩
      by_cases h1 : n = 1
      · exact Or.inl h1
      right
      have hp : n.Prime := by
        by_contra hp
        have hm : n.minFac.Prime := Nat.minFac_prime (by omega)
        have hd : n.minFac ∣ n := Nat.minFac_dvd n
        have hh := Nat.minFac_sq_le_self (by omega : 0 < n) hp
        have hle : n.minFac ≤ N := by
          by_contra hh'
          have := Nat.pow_le_pow_left (by omega : N+1 ≤ n.minFac) 2
          omega
        exact h _ (Finset.mem_union_left _ ((hs _).mpr ⟨hle, hm⟩)) hd
      have hN : N + 1 ≤ n := by
        by_contra hh
        exact h n (Finset.mem_union_left _ ((hs n).mpr ⟨by omega, hp⟩)) (dvd_refl _)
      exact ⟨⟨⟨hN, hn'⟩, hp⟩, fun hh => h n (Finset.mem_union_right _ hh) (dvd_refl _)⟩
    · rintro (rfl | ⟨⟨⟨hN, hn⟩, hp⟩, hNA⟩)
      · exact ⟨⟨le_rfl, hx1⟩, fun p hp hd => (hsP p hp).ne_one (Nat.dvd_one.mp hd)⟩
      refine ⟨⟨by omega, hn⟩, fun p hpm hd => ?_⟩
      have hpn : p = n := by
        rcases (Nat.dvd_prime hp).mp hd with hh | hh
        · exact ((hsP p hpm).ne_one hh).elim
        · exact hh
      subst p
      rcases Finset.mem_union.mp hpm with hpm | hpm
      · exact (by omega : ¬ n ≤ N) ((hs n).mp hpm).1
      · exact hNA hpm
  have h1U : 1 ∉ U := by simp [U, T, Nat.not_prime_one]
  unfold partialSum
  rw [Nat.ceil_natCast, heq, Finset.sum_insert h1U]
  simp only [Nat.cast_one, Real.one_rpow, Complex.ofReal_one, map_one, div_one,
    Complex.add_re, Complex.one_re]
  apply add_le_add_right
  rw [Complex.re_sum]
  simp only [Complex.div_ofReal_re, oma_c]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro p hp hpu
  have hpA : p ∈ A := by simpa [U, hp] using hpu
  rw [(hA p hpA).2.2, Complex.one_re]
  positivity

lemma oma_prime_prefix {K : ℝ} (hK : 0 < K)
    (h : ∀ N : ℕ, ∃ A : Finset ℕ,
          (∀ p ∈ A, N < p ∧ p.Prime ∧ oma_betaChar (p : ZMod 4) = 1) ∧
          ∀ x : ℝ, 1 ≤ x →
            ‖partialSum oma_betaChar (1/8) (smallPrimes N ∪ A) x‖ < K * x ^ (1/8 : ℝ)) :
    ∀ x : ℕ, -(10*(K+1)) * (x : ℝ)^(1/4 : ℝ) ≤
      ∑ p ∈ (Finset.range x).filter Nat.Prime, oma_c p / (p : ℝ)^(1/8 : ℝ) := by
  classical
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < 6
    · by_cases hx0 : x = 0
      · subst x; simp
      have hp : 1 ≤ (x : ℝ)^(1/4 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
      have hh : -(x : ℝ) ≤ ∑ p ∈ (Finset.range x).filter Nat.Prime,
          oma_c p / (p : ℝ)^(1/8 : ℝ) := by
        calc
          _ ≤ -(((Finset.range x).filter Nat.Prime).card : ℝ) := by
            apply neg_le_neg
            exact_mod_cast (Finset.card_filter_le (s := Finset.range x) (p := Nat.Prime)).trans_eq (Finset.card_range x)
          _ ≤ _ := by
            simpa using (Finset.sum_le_sum (s := (Finset.range x).filter Nat.Prime) (f := fun _ => (-1:ℝ))
              (g := fun p => oma_c p / (p : ℝ)^(1/8 : ℝ)) fun p hp => by
              have hl : 1 ≤ (p : ℝ)^(1/8 : ℝ) := Real.one_le_rpow
                (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le) (by norm_num)
              apply (le_div_iff₀ (by linarith : 0 < (p : ℝ)^(1/8 : ℝ))).mpr
              rcases oma_c_values p with h | h | h <;> linarith)
      have hxr : (x : ℝ) < 6 := by exact_mod_cast hx
      exact (by nlinarith : -(10*(K+1)) * (x : ℝ)^(1/4 : ℝ) ≤ -(x : ℝ)).trans hh
    · let y := x / 2
      have hy : y < x := by dsimp [y]; omega
      have hy1 : 1 ≤ y := by dsimp [y]; omega
      have hsq : x < y^2 := by
        have hyy : 3 ≤ y := by dsimp [y]; omega
        have hxy : x ≤ 2*y+1 := by dsimp [y]; omega
        nlinarith
      obtain ⟨A,hA,hB⟩ := h (y-1)
      have he : y-1+1 = y := by omega
      have hs := oma_prime_segment hA (by simpa only [he] using hsq) (by omega : 1 < x)
      rw [he] at hs
      have hb := hB (x : ℝ) (by exact_mod_cast (show 1 ≤ x by omega))
      have hr := (abs_le.mp (Complex.abs_re_le_norm (partialSum oma_betaChar (1/8)
        (smallPrimes (y-1) ∪ A) (x : ℝ)))).1
      have hsplit : (Finset.range x).filter Nat.Prime =
          (Finset.range y).filter Nat.Prime ∪ (Finset.Ico y x).filter Nat.Prime := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · intro hp
          by_cases hpy : p < y
          · exact Or.inl ⟨hpy, hp.2⟩
          · exact Or.inr ⟨⟨by omega, hp.1⟩, hp.2⟩
        · rintro (⟨hp,hp'⟩ | ⟨⟨_,hp⟩,hp'⟩)
          · exact ⟨hp.trans hy, hp'⟩
          · exact ⟨hp,hp'⟩
      have hdis : Disjoint ((Finset.range y).filter Nat.Prime) ((Finset.Ico y x).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp hpp
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hp hpp
        omega
      rw [hsplit, Finset.sum_union hdis]
      have hY : (y : ℝ)^(1/4 : ℝ) ≤ (9/10) * (x : ℝ)^(1/4 : ℝ) := by
        have hle : (y : ℝ) ≤ (1/2 : ℝ) * (x : ℝ) := by
          have hh : 2*y ≤ x := by dsimp [y]; omega
          have hh' : (2 : ℝ) * y ≤ x := by exact_mod_cast hh
          linarith
        refine (Real.rpow_le_rpow (by positivity) hle (by norm_num)).trans ?_
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        gcongr
        have ht := Real.rpow_le_rpow (by norm_num : 0 ≤ (1/2:ℝ))
          (by norm_num : (1/2:ℝ) ≤ (9/10)^4) (by norm_num : 0 ≤ (1/4:ℝ))
        have heq : ((9/10 : ℝ)^4) ^ (1/4 : ℝ) = 9/10 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (9/10:ℝ))]
          norm_num
        exact ht.trans_eq heq
      have hx1r : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
      have hpow := Real.rpow_le_rpow_of_exponent_le hx1r (by norm_num : (1/8:ℝ) ≤ 1/4)
      have hpow1 := Real.one_le_rpow hx1r (by norm_num : (0:ℝ) ≤ 1/4)
      have hi := ih y hy
      nlinarith [mul_le_mul_of_nonneg_left hY (show 0 ≤ 10*(K+1) by positivity),
        mul_le_mul_of_nonneg_left hpow hK.le]


noncomputable def oma_b (n : ℕ) : ℝ := (n : ℝ) ^ (-(1/2) : ℝ)

noncomputable def oma_sum (S : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 m, if ∀ p ∈ S, ¬ p ∣ n then oma_c n * oma_b n else 0

lemma oma_b_mul (a b : ℕ) : oma_b (a*b) = oma_b a * oma_b b := by
  simp only [oma_b, Nat.cast_mul]
  exact Real.mul_rpow (by positivity) (by positivity)

lemma oma_sum_insert {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpS : p ∉ S)
    (hS : ∀ q ∈ S, Nat.Prime q) (m : ℕ) :
    oma_sum (insert p S) m = oma_sum S m - (oma_c p * oma_b p) * oma_sum S (m/p) := by
  classical
  let f := fun n => if ∀ q ∈ S, ¬ q ∣ n then oma_c n * oma_b n else 0
  have hf (n : ℕ) : f (p*n) = (oma_c p * oma_b p) * f n := by
    have hh : (∀ q ∈ S, ¬ q ∣ p*n) ↔ ∀ q ∈ S, ¬ q ∣ n := by
      constructor
      · intro h q hq hd
        exact h q hq (dvd_mul_of_dvd_right hd _)
      · intro h q hq hd
        rcases (hS q hq).dvd_mul.mp hd with hd | hd
        · rcases (Nat.dvd_prime hp).mp hd with hh | hh
          · exact (hS q hq).ne_one hh
          · exact hpS (hh ▸ hq)
        · exact h q hq hd
    simp only [f, hh, oma_c_mul, oma_b_mul]
    split <;> ring
  have hmul :
      ∑ n ∈ (Finset.Icc 1 m).filter (p ∣ ·), f n =
        ∑ n ∈ Finset.Icc 1 (m/p), f (p*n) := by
    symm
    apply Finset.sum_bij (fun n _ => p*n)
    · intro n hn
      rw [Finset.mem_Icc] at hn
      have hh := (Nat.le_div_iff_mul_le hp.pos).mp hn.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith [hp.pos], by simpa [mul_comm] using hh⟩, dvd_mul_right _ _⟩
    · intro a ha b hb hab
      exact Nat.eq_of_mul_eq_mul_left hp.pos hab
    · intro n hn
      obtain ⟨hn, k, hk⟩ := Finset.mem_filter.mp hn
      rw [Finset.mem_Icc] at hn
      refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hk.symm⟩
      · by_contra h
        have : k = 0 := by omega
        simp_all
      · apply (Nat.le_div_iff_mul_le hp.pos).mpr
        rw [mul_comm, ← hk]
        exact hn.2
    · intros
      rfl
  have hdiff :
      oma_sum (insert p S) m = oma_sum S m -
        ∑ n ∈ (Finset.Icc 1 m).filter (p ∣ ·), f n := by
    rw [Finset.sum_filter]
    unfold oma_sum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_insert, forall_eq_or_imp]
    by_cases h : p ∣ n <;> simp [h, f]
  rw [hdiff, hmul]
  simp_rw [hf, ← Finset.mul_sum]
  rfl

lemma oma_sum_limit {L : ℝ} (hL : Tendsto (oma_sum ∅) atTop (𝓝 L))
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Tendsto (oma_sum S) atTop (𝓝 (L * ∏ p ∈ S, (1 - oma_c p * oma_b p))) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert p S hpS ih =>
    have hp := hS p (Finset.mem_insert_self _ _)
    have hS' := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hi := ih hS'
    have hdiv : Tendsto (fun m : ℕ => m / p) atTop atTop := by
      refine tendsto_atTop.2 fun n => ?_
      filter_upwards [eventually_ge_atTop (n*p)] with m hm
      exact (Nat.le_div_iff_mul_le hp.pos).mpr hm
    have hh := hi.sub (tendsto_const_nhds.mul (hi.comp hdiv) :
      Tendsto (fun m => (oma_c p * oma_b p) * oma_sum S (m/p)) atTop
        (𝓝 ((oma_c p * oma_b p) * (L * ∏ q ∈ S, (1 - oma_c q * oma_b q)))))
    have he : oma_sum (insert p S) = fun m => oma_sum S m - (oma_c p * oma_b p) * oma_sum S (m/p) :=
      funext (oma_sum_insert hp hpS hS')
    rw [he, Finset.prod_insert hpS]
    convert hh using 2 <;> ring

lemma oma_range_Icc (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, f (i+1) = ∑ n ∈ Finset.Icc 1 m, f n := by
  apply Finset.sum_bij (fun n _ => n+1)
  · intro n hn
    have := Finset.mem_range.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a ha b hb hab
    omega
  · intro n hn
    have := Finset.mem_Icc.mp hn
    exact ⟨n-1, Finset.mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

lemma oma_base_limit : ∃ L, Tendsto (oma_sum ∅) atTop (𝓝 L) := by
  let F := fun m => ∑ i ∈ Finset.range m, oma_c (i+1)
  have hc : ∀ m, F m = if m % 4 = 1 ∨ m % 4 = 2 then 1 else 0 := by
    intro m
    induction m with
    | zero => simp [F]
    | succ m ih =>
      change F (m+1) = _
      have hh : F (m+1) = F m + oma_c (m+1) := Finset.sum_range_succ _ _
      rw [hh, ih, oma_c_mod]
      split <;> (try split) <;> (try split) <;> (try split) <;> norm_num <;> omega
  have hF (m : ℕ) : 0 ≤ F m ∧ F m ≤ 1 := by rw [hc]; split <;> norm_num
  have hw : Antitone (fun i => oma_b (i+1)) := by
    intro a b hab
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hab) (by norm_num)
  have hl : Tendsto (fun i => oma_b (i+1)) atTop (𝓝 0) := by
    apply (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/2 : ℝ))).comp
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  let g := fun i => F (i+1) * (oma_b (i+1) - oma_b (i+2))
  have hg (i : ℕ) : 0 ≤ g i := mul_nonneg (hF _).1 (sub_nonneg.mpr (hw (Nat.le_succ i)))
  have ht (m : ℕ) : (∑ i ∈ Finset.range m, (oma_b (i+1) - oma_b (i+2))) =
      oma_b 1 - oma_b (m+1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hb (m : ℕ) : (∑ i ∈ Finset.range m, g i) ≤ oma_b 1 := by
    calc
      _ ≤ ∑ i ∈ Finset.range m, (oma_b (i+1) - oma_b (i+2)) :=
        Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sub_nonneg.mpr (hw (Nat.le_succ i))) (hF _).2
      _ ≤ _ := by rw [ht]; have : 0 ≤ oma_b (m+1) := by unfold oma_b; positivity
                  linarith
  have hs : Summable g := summable_of_sum_range_le hg hb
  have hz : Tendsto (fun m => F m * oma_b (m+1)) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => mul_nonneg (hF _).1 (by unfold oma_b; positivity)) (fun m => ?_) hl
    exact mul_le_of_le_one_left (by unfold oma_b; positivity) (hF _).2
  refine ⟨∑' i, g i, ?_⟩
  have hh := hz.add hs.hasSum.tendsto_sum_nat
  simp only [zero_add] at hh
  convert hh using 1
  funext m
  rw [oma_sum, ← oma_range_Icc]
  simp only [Finset.notMem_empty, false_implies, implies_true, ite_true]
  exact oma_abel (fun i => oma_c (i+1)) (fun i => oma_b (i+1)) m


lemma oma_filter_range (f : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P]
    (m : ℕ) (h0 : ¬ P 0) :
    (∑ i ∈ Finset.range m, if P (i+1) then f (i+1) else 0) =
      ∑ n ∈ (Finset.range (m+1)).filter P, f n := by
  rw [oma_range_Icc (fun n => if P n then f n else 0) m, Finset.sum_filter]
  rw [Finset.sum_range_succ' (f := fun n => if P n then f n else 0)]
  simp only [h0, if_false, add_zero, zero_add]
  exact (oma_range_Icc (fun n => if P n then f n else 0) m).symm

lemma oma_reweight (n : ℕ) :
    oma_w n * oma_w n ^ 3 = oma_b (n+1) := by
  rw [show oma_w n * oma_w n ^ 3 = oma_w n ^ 4 by ring, oma_w_pow]
  norm_num [oma_b]

lemma oma_w_sq (i : ℕ) : oma_w i ^ 2 = (((i+1 : ℕ) : ℝ) ^ (1/4 : ℝ))⁻¹ := by
  rw [oma_w_pow, show -(1/8:ℝ) * ((2:ℕ):ℝ) = -(1/4) by norm_num,
    Real.rpow_neg (by positivity)]

lemma oma_prime_half (K : ℝ) (hK : 0 < K)
    (h : ∀ x : ℕ, -(10*(K+1)) * (x : ℝ)^(1/4 : ℝ) ≤
      ∑ p ∈ (Finset.range x).filter Nat.Prime, oma_c p / (p : ℝ)^(1/8 : ℝ))
    (N : ℕ) :
    -(60*(K+1)) ≤ ∑ p ∈ smallPrimes N, oma_c p * oma_b p := by
  let f := fun i : ℕ => if (i+1).Prime then -(oma_c (i+1) * oma_w i) else 0
  have hf (i : ℕ) : (∑ j ∈ Finset.range (i+1), f j) * oma_w i ^ 2 ≤ 20*(K+1) := by
    have hg : (∑ j ∈ Finset.range (i+1), f j) =
        -(∑ p ∈ (Finset.range (i+2)).filter Nat.Prime, oma_c p / (p : ℝ)^(1/8 : ℝ)) := by
      rw [← Finset.sum_neg_distrib, ← oma_filter_range _ _ _ Nat.not_prime_zero]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [f, oma_w, Real.rpow_neg (by positivity : 0 ≤ ((j+1 : ℕ) : ℝ)), div_eq_mul_inv]
    rw [hg, oma_w_sq, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have hi := h (i+2)
    have hle : ((i+2 : ℕ) : ℝ) ^ (1/4 : ℝ) ≤ 2 * ((i+1 : ℕ) : ℝ) ^ (1/4 : ℝ) := by
      have hh : ((i+2 : ℕ) : ℝ) ≤ 2 * ((i+1 : ℕ) : ℝ) := by push_cast; linarith
      refine (Real.rpow_le_rpow (by positivity) hh (by norm_num)).trans ?_
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      gcongr
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (1/4:ℝ) ≤ 1)
    nlinarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ 10*(K+1) by positivity)]
  have hw := oma_weight_bound f (20*(K+1)) (by positivity) 0 (by omega) hf N
  have he : (∑ j ∈ Finset.range N, f j * oma_w j ^ 3) =
       -(∑ p ∈ smallPrimes N, oma_c p * oma_b p) := by
    rw [smallPrimes, ← Finset.sum_neg_distrib, ← oma_filter_range _ _ _ Nat.not_prime_zero]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [f]
    split
    · rw [neg_mul, mul_assoc, oma_reweight]
    · simp
  rw [he, show oma_w 0 = 1 by norm_num [oma_w]] at hw
  linarith

lemma oma_deleted_close {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 1 ≤ N)
    {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime)
    (h : ∀ x : ℝ, 1 ≤ x →
      ‖partialSum oma_betaChar (1/8) (smallPrimes N ∪ A) x‖ < K * x ^ (1/8 : ℝ))
    {L : ℝ} (hL : Tendsto (oma_sum ∅) atTop (𝓝 L)) :
    1 - 3*(2*K+1)*oma_w N ≤
      L * ∏ p ∈ smallPrimes N ∪ A, (1 - oma_c p * oma_b p) := by
  classical
  let S := smallPrimes N ∪ A
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime := by
    rcases Finset.mem_union.mp hp with hi | hi
    · exact (Finset.mem_filter.mp hi).2
    · exact hA p hi
  let P := fun n => ∀ p ∈ S, ¬ p ∣ n
  have h1 : P 1 := fun p hp hd => (hS p hp).ne_one (Nat.dvd_one.mp hd)
  let f := fun i : ℕ => if i = 0 then 0 else if P (i+1) then -(oma_c (i+1)*oma_w i) else 0
  have hz (i : ℕ) (hi : i < N) : f i = 0 := by
    by_cases h0 : i = 0
    · simp [f, h0]
    have hp : (i+1).minFac.Prime := Nat.minFac_prime (by omega)
    have hd : (i+1).minFac ∣ i+1 := Nat.minFac_dvd _
    have hpS : (i+1).minFac ∈ S := Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Nat.minFac_le (by omega : 0 < i+1)).trans_lt (by omega)), hp⟩)
    simp [f, h0, show ¬ P (i+1) from fun hh => hh _ hpS hd]
  have hw0 : oma_w 0 = 1 := by norm_num [oma_w]
  have hc1 : oma_c 1 = 1 := by simp [oma_c]
  have hb1 : oma_b 1 = 1 := by norm_num [oma_b]
  have hs (g : ℕ → ℝ) (m : ℕ) (hm : 0 < m) :
      ∑ j ∈ Finset.range m, (if j = 0 then 0 else if P (j+1) then g j else 0) =
      (∑ j ∈ Finset.range m, if P (j+1) then g j else 0) - g 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp only [Finset.sum_range_succ', Nat.succ_ne_zero, if_false, if_true, h1, zero_add, add_zero]
    ring
  have hf (i : ℕ) : (∑ j ∈ Finset.range (i+1), f j) * oma_w i ^ 2 ≤ 2*K+1 := by
    have hsplit : (∑ j ∈ Finset.range (i+1), f j) =
        1 - (partialSum oma_betaChar (1/8) S (((i+2 : ℕ) : ℝ))).re := by
      change (∑ j ∈ Finset.range (i+1), if j = 0 then 0 else
        if P (j+1) then -(oma_c (j+1)*oma_w j) else 0) = _
      rw [hs _ _ (by omega), hc1, hw0]
      simp only [mul_one, neg_sub_neg]
      unfold partialSum
      rw [Nat.ceil_natCast, Complex.re_sum, Finset.sum_filter]
      have he : Finset.Ico 1 (i+2) = Finset.Icc 1 (i+1) := by ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [he, ← oma_range_Icc]
      have hh : (∑ j ∈ Finset.range (i+1), if P (j+1) then -(oma_c (j+1)*oma_w j) else 0) =
          -(∑ j ∈ Finset.range (i+1), (if P (j+1) then
            oma_betaChar ((j+1 : ℕ) : ZMod 4) / ((((j+1 : ℕ) : ℝ)^(1/8 : ℝ) : ℝ) : ℂ)
            else 0).re) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hp : P (j+1)
        · simp only [hp, if_true, Complex.div_ofReal_re, neg_inj]
          rw [oma_w, Real.rpow_neg (by positivity), div_eq_mul_inv]
          rfl
        · simp only [hp, if_false, Complex.zero_re, neg_zero]
      have hjj : (∑ j ∈ Finset.range (i+1), (if P (j+1) then
          oma_betaChar ((j+1 : ℕ) : ZMod 4) / ((((j+1 : ℕ) : ℝ)^(1/8 : ℝ) : ℝ) : ℂ)
          else 0).re) = ∑ j ∈ Finset.range (i+1), if P (j+1) then
          (oma_betaChar ((j+1 : ℕ) : ZMod 4) / ((((j+1 : ℕ) : ℝ)^(1/8 : ℝ) : ℝ) : ℂ)).re
          else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hp : P (j+1) <;> simp only [hp, if_true, if_false, Complex.zero_re]
      rw [hh, hjj]
      ring
    rw [hsplit, oma_w_sq, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have hh := h (((i+2 : ℕ) : ℝ)) (by exact_mod_cast (show 1 ≤ i+2 by omega))
    have hr := (abs_le.mp (Complex.abs_re_le_norm (partialSum oma_betaChar (1/8)
      S (((i+2 : ℕ) : ℝ))))).1
    have hle : ((i+2 : ℕ) : ℝ) ^ (1/8 : ℝ) ≤ 2 * ((i+1 : ℕ) : ℝ) ^ (1/4 : ℝ) := by
      have he : ((i+2 : ℕ) : ℝ) ≤ 2 * ((i+1 : ℕ) : ℝ) := by push_cast; linarith
      refine (Real.rpow_le_rpow (by positivity) he (by norm_num)).trans ?_
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (1/8:ℝ) ≤ 1)
      rw [Real.rpow_one] at h2
      have hi : (1:ℝ) ≤ ((i+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i+1 by omega)
      exact mul_le_mul h2 (Real.rpow_le_rpow_of_exponent_le hi (by norm_num)) (by positivity) (by norm_num)
    have hi : (1:ℝ) ≤ ((i+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i+1 by omega)
    have hp := Real.one_le_rpow hi (by norm_num : (0:ℝ) ≤ 1/4)
    nlinarith [mul_le_mul_of_nonneg_left hle hK.le]
  have hall (m : ℕ) (hm : 0 < m) : 1 - 3*(2*K+1)*oma_w N ≤ oma_sum S m := by
    have hh := oma_weight_bound f (2*K+1) (by positivity) N hz hf m
    have he : (∑ j ∈ Finset.range m, f j * oma_w j ^ 3) = 1 - oma_sum S m := by
      have hh' : (∑ j ∈ Finset.range m, f j * oma_w j ^ 3) =
          ∑ j ∈ Finset.range m, if j = 0 then 0 else if P (j+1) then -(oma_c (j+1)*oma_b (j+1)) else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [f]
        split
        · simp
        · split
          · rw [neg_mul, mul_assoc, oma_reweight]
          · simp
      rw [hh', hs _ _ hm, oma_range_Icc (fun n => if P n then -(oma_c n*oma_b n) else 0) m]
      change _ - -(oma_c 1 * oma_b 1) = _
      rw [hc1, hb1]
      have hg : (∑ n ∈ Finset.Icc 1 m, if P n then -(oma_c n*oma_b n) else 0) =
          -oma_sum S m := by
        unfold oma_sum
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        change (if P j then _ else _) = -(if P j then _ else _)
        by_cases hp : P j <;> simp only [hp, if_true, if_false, neg_zero]
      rw [hg]
      ring
    linarith
  apply ge_of_tendsto (oma_sum_limit hL S hS)
  filter_upwards [eventually_gt_atTop 0] with m hm using hall m hm

lemma oma_factor_bound {u : ℝ} (ha : -1 ≤ u) (hb : u ≤ 1) :
    1-u ≤ Real.exp (-u-u^2/8) := by
  let v := 1-u/2-u^2/16
  have hu : u^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1+u by linarith)]
  have hv : 0 ≤ v := by dsimp [v]; nlinarith
  have he : v ≤ Real.exp (-u/2-u^2/16) := by
    have h := Real.add_one_le_exp (-u/2-u^2/16)
    dsimp [v]
    linarith
  have hh := pow_le_pow_left₀ hv he 2
  rw [pow_two (Real.exp _), ← Real.exp_add, show -u/2-u^2/16 + (-u/2-u^2/16) = -u-u^2/8 by ring] at hh
  refine le_trans ?_ hh
  dsimp [v]
  nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1+u by linarith), sq_nonneg (u^2)]

lemma oma_b_bounds {p : ℕ} (hp : p.Prime) : 0 ≤ oma_b p ∧ oma_b p ≤ 1 := by
  refine ⟨by unfold oma_b; positivity, ?_⟩
  unfold oma_b
  simpa using Real.rpow_le_rpow_of_nonpos (by norm_num : 0 < (1:ℝ))
    (by exact_mod_cast hp.one_lt.le) (by norm_num : (-(1/2):ℝ) ≤ 0)

lemma oma_harmonic_large (B : ℝ) (D : ℕ) :
    ∃ N ≥ D, B < ∑ p ∈ smallPrimes N, (oma_c p * oma_b p)^2 := by
  classical
  by_contra! h
  let g := fun p : ℕ => if p.Prime then (1:ℝ)/p else 0
  have hg (p : ℕ) : 0 ≤ g p := by dsimp [g]; split <;> positivity
  have hb (m : ℕ) : (∑ p ∈ Finset.range m, g p) ≤ B+1 := by
    let N := max m D
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show m ≤ N+1 by dsimp [N]; omega)) (fun p _ _ => hg p)).trans ?_
    have hl := h N (le_max_right _ _)
    rw [← Finset.sum_filter]
    change (∑ p ∈ smallPrimes N, (1:ℝ)/p) ≤ B+1
    have hp (p : ℕ) (hm : p ∈ smallPrimes N) :
        (1:ℝ)/p ≤ (oma_c p * oma_b p)^2 + (if p = 2 then 1 else 0) := by
      have hpr := (Finset.mem_filter.mp hm).2
      by_cases he : p = 2
      · subst p
        norm_num
        nlinarith [sq_nonneg (oma_c 2 * oma_b 2)]
      · rw [if_neg he, add_zero, mul_pow, oma_c_sq hpr he, one_mul]
        unfold oma_b
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
        rw [Real.rpow_neg (by positivity), Real.rpow_one ] <;> rfl
    refine (Finset.sum_le_sum hp).trans ?_
    rw [Finset.sum_add_distrib]
    have hh : (∑ p ∈ smallPrimes N, (if p = 2 then (1:ℝ) else 0)) ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split <;> norm_num
    linarith
  exact not_summable_one_div_on_primes (by
    convert summable_of_sum_range_le hg hb using 1
    funext p
    by_cases hp : p.Prime <;> simp [g, Set.indicator, hp])

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234106.main) := by
  classical
  intro h
  let M := ‖oma_betaChar.LFunction ((1/8 : ℝ) : ℂ)‖ + 1
  obtain ⟨K,hK,hA⟩ := h 4 oma_betaChar oma_betaChar_primitive oma_betaChar_ne_one
    oma_betaChar_real (1/8) M (by norm_num) (by norm_num) (by dsimp [M]; linarith)
  have hprime := oma_prime_half K hK (oma_prime_prefix hK fun N => by
    obtain ⟨A,hA',_,hB⟩ := hA N
    exact ⟨A,hA',hB⟩)
  obtain ⟨L,hL⟩ := oma_base_limit
  have hw := tendsto_order.mp (tendsto_const_nhds.mul oma_w_lim :
    Tendsto (fun n => (3*(2*K+1))*oma_w n) atTop (𝓝 ((3*(2*K+1))*0)))
  obtain ⟨D,hD⟩ := eventually_atTop.mp (hw.2 (1/2) (by norm_num))
  obtain ⟨N,hN,hB⟩ := oma_harmonic_large (8*(60*(K+1)+2*|L|+1)) (max D 1)
  obtain ⟨A,hA',_,hS⟩ := hA N
  have hd := oma_deleted_close hK ((le_max_right D 1).trans hN) (fun p hp => (hA' p hp).2.1) hS hL
  have hdis : Disjoint (smallPrimes N) A := by
    rw [Finset.disjoint_left]
    intro p hp hpa
    have hh := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have := (hA' p hpa).1
    omega
  let u := fun p => oma_c p * oma_b p
  have hu (p : ℕ) (hp : p.Prime) : -1 ≤ u p ∧ u p ≤ 1 := by
    obtain ⟨ha,hb⟩ := oma_b_bounds hp
    rcases oma_c_values p with hc | hc | hc <;> dsimp [u] <;> rw [hc] <;> constructor <;> linarith
  have ha0 : 0 ≤ ∏ p ∈ A, (1-u p) :=
    Finset.prod_nonneg fun p hp => sub_nonneg.mpr (hu p (hA' p hp).2.1).2
  have ha1 : (∏ p ∈ A, (1-u p)) ≤ 1 := by
    apply Finset.prod_le_one
    · exact fun p hp => sub_nonneg.mpr (hu p (hA' p hp).2.1).2
    · intro p hp
      have hc : oma_c p = 1 := by simp [oma_c, (hA' p hp).2.2]
      simp only [u, hc, one_mul, sub_le_self_iff]
      exact (oma_b_bounds (hA' p hp).2.1).1
  have h0 : 0 ≤ ∏ p ∈ smallPrimes N, (1-u p) :=
    Finset.prod_nonneg fun p hp => sub_nonneg.mpr (hu p (Finset.mem_filter.mp hp).2).2
  have hprod : (∏ p ∈ smallPrimes N, (1-u p)) ≤ Real.exp (-(2*|L|+1)) := by
    calc
      _ ≤ ∏ p ∈ smallPrimes N, Real.exp (-u p - (u p)^2/8) :=
        Finset.prod_le_prod (fun p hp => sub_nonneg.mpr (hu p (Finset.mem_filter.mp hp).2).2)
          (fun p hp => oma_factor_bound (hu p (Finset.mem_filter.mp hp).2).1
            (hu p (Finset.mem_filter.mp hp).2).2)
      _ ≤ _ := by
        rw [← Real.exp_sum]
        apply Real.exp_le_exp.mpr
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div]
        have hh := hprime N
        change -(60*(K+1)) ≤ ∑ p ∈ smallPrimes N, u p at hh
        change 8*(60*(K+1)+2*|L|+1) < ∑ p ∈ smallPrimes N, (u p)^2 at hB
        linarith
  change _ ≤ L * ∏ p ∈ smallPrimes N ∪ A, (1-u p) at hd
  rw [Finset.prod_union hdis] at hd
  have hbd : L * ((∏ p ∈ smallPrimes N, (1-u p)) * ∏ p ∈ A, (1-u p)) ≤
      |L| * Real.exp (-(2*|L|+1)) := by
    calc
      _ ≤ |L| * ((∏ p ∈ smallPrimes N, (1-u p)) * ∏ p ∈ A, (1-u p)) :=
        mul_le_mul_of_nonneg_right (le_abs_self L) (mul_nonneg h0 ha0)
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right h0 ha1).trans hprod) (abs_nonneg L)
  have he := Real.add_one_le_exp (2*|L|+1)
  have hlt : |L| * Real.exp (-(2*|L|+1)) < 1/2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    linarith
  have hsmall := hD N ((le_max_left D 1).trans hN)
  linarith
