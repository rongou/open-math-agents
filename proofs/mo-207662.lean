import OMAStatements.S_mo_207662
import Mathlib

-- Problem: mo-207662
-- Upstream: https://mathoverflow.net/questions/207662
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_207662

open OMA.S_mo_207662
open scoped BigOperators

private theorem dp_ext {k : Nat} {b c : DPClass k}
    (hn : b.n = c.n) (hm : ∀ i, b.m i = c.m i) : b = c := by
  cases b
  cases c
  simp_all
  exact funext hm

private theorem fs_eq (k : Nat) (f : Fin k → Int) :
    finIntSum k f = ∑ i, f i := by
  induction k with
  | zero => simp [finIntSum]
  | succ k ih =>
    rw [finIntSum, ih, Fin.sum_univ_castSucc]
    rfl

private theorem ac_eq {k : Nat} (b : DPClass k) :
    acDeg b = 3 * b.n + ∑ i, b.m i := by
  simp [acDeg, dpDot, antiCan, fs_eq, Finset.sum_neg_distrib]

private theorem dot_eq {k : Nat} (b : DPClass k) :
    dpDot b b = b.n ^ 2 - ∑ i, b.m i ^ 2 := by
  simp [dpDot, fs_eq, pow_two]

private theorem ac_anti (k : Nat) : acDeg (antiCan k) = 9 - (k : Int) := by
  simp [ac_eq, antiCan, sub_eq_add_neg]

private theorem ac_add {k : Nat} (b c : DPClass k) :
    acDeg (dpAdd b c) = acDeg b + acDeg c := by
  simp only [ac_eq, dpAdd, Finset.sum_add_distrib]
  ring

private theorem parity (k : Nat) (b : DPClass k) : 2 ∣ (dpDot b b - acDeg b) := by
  rw [dot_eq, ac_eq]
  have h1 : 2 ∣ (b.n ^ 2 - 3 * b.n) := by
    obtain ⟨t, ht⟩ := Int.two_dvd_mul_add_one b.n
    refine ⟨t - 2 * b.n, ?_⟩
    linarith only [ht]
  have h2 : 2 ∣ ∑ i : Fin k, (b.m i ^ 2 + b.m i) := by
    apply Finset.dvd_sum
    intro i _
    rw [show b.m i ^ 2 + b.m i = b.m i * (b.m i + 1) by ring]
    exact Int.two_dvd_mul_add_one (b.m i)
  rw [Finset.sum_add_distrib] at h2
  rw [show b.n ^ 2 - (∑ i, b.m i ^ 2) - (3 * b.n + ∑ i, b.m i) =
    (b.n ^ 2 - 3 * b.n) - ((∑ i, b.m i ^ 2) + ∑ i, b.m i) by ring]
  exact dvd_sub h1 h2

private theorem ind_ac (k : Nat) (Eff : DPClass k → Prop) (b : DPClass k)
    (h : ∀ c, Eff c → 1 ≤ acDeg c) (hb : Eff b) (hd : acDeg b = 1) :
    IsIndecomposable Eff b := by
  refine ⟨hb, ?_⟩
  intro c d hc he hcde
  have hsum := ac_add c d
  rw [hcde, hd] at hsum
  have := h c hc
  have := h d he
  omega

private theorem cauchy {k : Nat} (b : DPClass k) :
    (∑ i, b.m i) ^ 2 ≤ (k : Int) * ∑ i, b.m i ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := Int) Finset.univ (fun _ : Fin k => 1) b.m

private theorem hodge (k : Nat) (hk : k ≤ 8) (b : DPClass k) :
    (9 - (k : Int)) * dpDot b b ≤ acDeg b * acDeg b := by
  rw [dot_eq, ac_eq]
  by_cases hk0 : k = 0
  · subst k
    simp
    ring_nf
    exact le_rfl
  · have hkpos : (0 : Int) < k := by omega
    have hcoef : (0 : Int) ≤ 9 - k := by omega
    have hs := cauchy b
    have hprod := mul_nonneg hcoef (sub_nonneg.mpr hs)
    have hsq := sq_nonneg ((k : Int) * b.n + 3 * ∑ i, b.m i)
    apply le_of_mul_le_mul_left ?_ hkpos
    nlinarith only [hprod, hsq]

private theorem small_exceptional (k : Nat) (hk : k ≤ 7) (b : DPClass k)
    (hd : acDeg b = 1) (hb : -1 ≤ dpDot b b) : IsExceptional b := by
  have hh := hodge k (by omega) b
  rw [hd] at hh
  have hcoef : (2 : Int) ≤ 9 - k := by omega
  have hle : dpDot b b ≤ 0 := by
    by_contra h
    have hpos : (1 : Int) ≤ dpDot b b := by omega
    have := mul_le_mul hcoef hpos (by omega) (by omega : (0 : Int) ≤ 9 - k)
    norm_num at this hh
    omega
  have hp := parity k b
  rw [hd] at hp
  exact ⟨by omega, hd⟩

private theorem unique_eight (b : DPClass 8) (hd : acDeg b = 1)
    (hb : 0 ≤ dpDot b b) : b = antiCan 8 := by
  have hh := hodge 8 (by omega) b
  have hp := parity 8 b
  rw [hd] at hh hp
  norm_num at hh
  have hdot : dpDot b b = 1 := by omega
  rw [dot_eq] at hdot
  rw [ac_eq] at hd
  have hc := cauchy b
  norm_num at hc
  have hsq : (8 * b.n + 3 * ∑ i, b.m i) ^ 2 ≤ 0 := by
    nlinarith only [hc, hdot, hd, congrArg (fun x : Int => x ^ 2) hd]
  have heq : 8 * b.n + 3 * ∑ i, b.m i = 0 := by
    nlinarith [sq_nonneg (8 * b.n + 3 * ∑ i, b.m i)]
  have hn : b.n = 3 := by omega
  have hs : ∑ i, b.m i = -8 := by omega
  have hq : ∑ i, b.m i ^ 2 = 8 := by rw [hn] at hdot; norm_num at hdot; omega
  have hz : ∑ i : Fin 8, (b.m i + 1) ^ 2 = 0 := by
    calc
      _ = ∑ i : Fin 8, (b.m i ^ 2 + (2 * b.m i + 1)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hq, hs]; norm_num
  apply dp_ext hn
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (b.m j + 1))).mp hz i (Finset.mem_univ i)
  change b.m i = -1
  nlinarith

private theorem part1 : Part1 := by
  refine ⟨ac_anti, parity, ind_ac, hodge, small_exceptional, ?_⟩
  intro b hd hb
  by_cases he : dpDot b b = -1
  · exact Or.inl ⟨he, hd⟩
  · exact Or.inr (unique_eight b hd (by omega))

private theorem consecutive_nonneg (x : Int) : 0 ≤ x * (x + 1) := by
  by_cases hx : 0 ≤ x
  · exact mul_nonneg hx (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem square_ge_self (x : Int) : x ≤ x ^ 2 := by
  have := consecutive_nonneg (-x)
  nlinarith only [this]

private theorem square_ge_neg (x : Int) : -x ≤ x ^ 2 := by
  have := consecutive_nonneg x
  nlinarith only [this]

private theorem excep_eqs {k : Nat} {b : DPClass k} (h : IsExceptional b) :
    (∑ i, b.m i ^ 2) = b.n ^ 2 + 1 ∧ (∑ i, b.m i) = 1 - 3 * b.n := by
  obtain ⟨h1,h2⟩ := h
  rw [dot_eq] at h1
  rw [ac_eq] at h2
  exact ⟨by omega, by omega⟩

private theorem no_excep_zero (b : DPClass 0) : ¬ IsExceptional b := by
  intro hb
  have h := (excep_eqs hb).1
  simp at h
  nlinarith [sq_nonneg b.n]

private theorem excep_quadratic {k : Nat} {b : DPClass k} (h : IsExceptional b) :
    (9 - (k : Int)) * b.n * b.n - 6 * b.n + (1 - (k : Int)) ≤ 0 := by
  have hc := cauchy b
  obtain ⟨hq, hs⟩ := excep_eqs h
  rw [hs, hq] at hc
  nlinarith only [hc]

private theorem excep_no_neg {k : Nat} (hk : k ≤ 8) {b : DPClass k}
    (h : IsExceptional b) : 0 ≤ b.n := by
  have hquad := excep_quadratic h
  have hcoef : (1 : Int) ≤ 9 - k := by omega
  have hk' : (k : Int) ≤ 8 := by omega
  have hle : b.n ^ 2 ≤ (9 - (k : Int)) * b.n ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right hcoef (sq_nonneg b.n)
  have hlow : -1 ≤ b.n := by
    nlinarith only [hle, hquad, hk', sq_nonneg b.n]
  by_contra hn
  have hn1 : b.n = -1 := by omega
  obtain ⟨hq, hs⟩ := excep_eqs h
  rw [hn1] at hq hs
  have hsum : (∑ i, b.m i) ≤ ∑ i, b.m i ^ 2 :=
    Finset.sum_le_sum (fun i _ => square_ge_self (b.m i))
  norm_num at hq hs
  omega

private theorem quadratic_upper (n a c t : Int) (_hn : 0 ≤ n) (ha : 0 < a)
    (hquad : a * n * n - 6 * n + c ≤ 0)
    (ht : 0 < a * t * t - 6 * t + c) (hder : 0 ≤ 2 * a * t - 6) :
    n < t := by
  by_contra h
  have hnt : 0 ≤ n - t := by omega
  have hprod := mul_nonneg hder hnt
  have hsq := mul_nonneg (le_of_lt ha) (sq_nonneg (n-t))
  nlinarith only [hquad, ht, hprod, hsq]

private theorem no_seven (b : DPClass 8) (h : IsExceptional b) : b.n ≠ 7 := by
  intro hn
  obtain ⟨hq, hs⟩ := excep_eqs h
  rw [hn] at hq hs
  norm_num at hq hs
  have hsum : 0 ≤ ∑ i : Fin 8, (b.m i ^ 2 + (5 * b.m i + 6)) := by
    apply Finset.sum_nonneg
    intro i _
    have hi := consecutive_nonneg (b.m i + 2)
    nlinarith only [hi]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hq, hs] at hsum
  norm_num at hsum

private theorem excep_upper {k : Nat} (hk : k ≤ 8) {b : DPClass k}
    (h : IsExceptional b) : b.n ≤ (maxExcepDeg k : Int) := by
  have hn := excep_no_neg hk h
  have hq := excep_quadratic h
  interval_cases k
  · exact False.elim (no_excep_zero b h)
  · have ht := quadratic_upper b.n 8 0 1 hn (by norm_num) (by simpa using hq) (by norm_num) (by norm_num)
    norm_num [maxExcepDeg]
    omega
  · have ht := quadratic_upper b.n 7 (-1) 2 hn (by norm_num) (by simpa using hq) (by norm_num) (by norm_num)
    norm_num [maxExcepDeg]
    omega
  · have ht := quadratic_upper b.n 6 (-2) 2 hn (by norm_num) (by simpa using hq) (by norm_num) (by norm_num)
    norm_num [maxExcepDeg]
    omega
  · have ht := quadratic_upper b.n 5 (-3) 2 hn (by norm_num) (by simpa using hq) (by norm_num) (by norm_num)
    norm_num [maxExcepDeg]
    omega
  · have ht := quadratic_upper b.n 4 (-4) 3 hn (by norm_num) (by simpa using hq) (by norm_num) (by norm_num)
    norm_num [maxExcepDeg]
    omega
  · have ht := quadratic_upper b.n 3 (-5) 3 hn (by norm_num) (by simpa using hq) (by norm_num) (by norm_num)
    norm_num [maxExcepDeg]
    omega
  · have ht := quadratic_upper b.n 2 (-6) 4 hn (by norm_num) (by simpa using hq) (by norm_num) (by norm_num)
    norm_num [maxExcepDeg]
    omega
  · have ht := quadratic_upper b.n 1 (-7) 8 hn (by norm_num) (by simpa using hq) (by norm_num) (by norm_num)
    have h7 := no_seven b h
    norm_num [maxExcepDeg]
    omega

private theorem excep_deg_zero (k : Nat) (b : DPClass k)
    (h : IsExceptional b) (hn : b.n = 0) : ∃ i : Fin k, b = dpExcep i := by
  classical
  obtain ⟨hq, hs⟩ := excep_eqs h
  rw [hn] at hq hs
  norm_num at hq hs
  have hz : ∑ i : Fin k, (b.m i ^ 2 - b.m i) = 0 := by
    rw [Finset.sum_sub_distrib, hq, hs]
    norm_num
  have hm (i : Fin k) : b.m i = 0 ∨ b.m i = 1 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (square_ge_self (b.m j)))).mp hz i (Finset.mem_univ i)
    have hh : b.m i * (b.m i - 1) = 0 := by nlinarith only [hi]
    rcases mul_eq_zero.mp hh with hh | hh
    · exact Or.inl hh
    · exact Or.inr (by omega)
  have hpos : ∃ i : Fin k, b.m i = 1 := by
    by_contra hh
    push Not at hh
    have hzero (i : Fin k) : b.m i = 0 := (hm i).resolve_right (hh i)
    simp [hzero] at hs
  obtain ⟨i, hi⟩ := hpos
  refine ⟨i, dp_ext hn ?_⟩
  intro j
  by_cases hj : j = i
  · subst j
    simp [dpExcep, hi]
  · have hs' := Finset.sum_erase_add (s := Finset.univ) (f := b.m) (Finset.mem_univ i)
    rw [hs, hi] at hs'
    have hh : ∑ x ∈ Finset.univ.erase i, b.m x = 0 := by omega
    have hnonneg (x : Fin k) : 0 ≤ b.m x := by rcases hm x with hx | hx <;> omega
    have hj' := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hnonneg x)).mp hh j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    simp [dpExcep, hj, hj']

private theorem neg_entries {k : Nat} (b : DPClass k)
    (h : (∑ i, b.m i ^ 2) + (∑ i, b.m i) = 0) :
    ∀ i : Fin k, b.m i = 0 ∨ b.m i = -1 := by
  rw [← Finset.sum_add_distrib] at h
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
    have := square_ge_neg (b.m j)
    omega)).mp h i (Finset.mem_univ i)
  have hh : b.m i * (b.m i + 1) = 0 := by nlinarith only [hi]
  rcases mul_eq_zero.mp hh with hh | hh
  · exact Or.inl hh
  · exact Or.inr (by omega)

private theorem part3 : Part3 := by
  refine ⟨no_excep_zero, ?_, excep_deg_zero, ?_, ?_⟩
  · intro k hk b h
    exact ⟨excep_quadratic h, excep_no_neg hk h, excep_upper hk h⟩
  · intro k b h hn
    obtain ⟨hq, hs⟩ := excep_eqs h
    rw [hn] at hq hs
    norm_num at hq hs
    exact ⟨neg_entries b (by omega), by rw [fs_eq, hs]⟩
  · intro k b h hn
    obtain ⟨hq, hs⟩ := excep_eqs h
    rw [hn] at hq hs
    norm_num at hq hs
    exact ⟨neg_entries b (by omega), by rw [fs_eq, hs]⟩

private def coord {k : Nat} (b : DPClass k) : Fin (k + 1) → Int :=
  Fin.cons b.n (fun i => b.n + b.m i)

private def fromCoord {k : Nat} (f : Fin (k + 1) → Int) : DPClass k :=
  ⟨f 0, fun i => f i.succ - f 0⟩

private theorem coord_from {k : Nat} (f : Fin (k + 1) → Int) :
    coord (fromCoord f) = f := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [coord, fromCoord]
  · simp [coord, fromCoord]

private theorem from_coord {k : Nat} (b : DPClass k) :
    fromCoord (coord b) = b := by
  apply dp_ext
  · simp [coord, fromCoord]
  · intro i
    simp [coord, fromCoord]

private theorem coord_inj {k : Nat} {b c : DPClass k} (h : coord b = coord c) :
    b = c := by
  simpa only [from_coord] using congrArg fromCoord h

private theorem coord_add {k : Nat} (b c : DPClass k) :
    coord (dpAdd b c) = fun i => coord b i + coord c i := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [coord, dpAdd]
  · simp [coord, dpAdd]
    ring

private def Cone {k : Nat} (b : DPClass k) : Prop :=
  (∀ i, 0 ≤ coord b i) ∧ ∃ i, 0 < coord b i

private def unitVec {r : Nat} (i : Fin r) : Fin r → Int :=
  fun j => if j = i then 1 else 0

private theorem cone_units {k : Nat} (b : DPClass k) :
    IsIndecomposable Cone b ↔ ∃ i : Fin (k + 1), coord b = unitVec i := by
  constructor
  · intro hb
    obtain ⟨i, hi⟩ := hb.1.2
    refine ⟨i, ?_⟩
    by_contra he
    let f := fun j => coord b j - unitVec i j
    have hf (j) : 0 ≤ f j := by
      by_cases hj : j = i
      · subst j
        simp [f, unitVec]
        omega
      · simpa [f, unitVec, hj] using hb.1.1 j
    have hfpos : ∃ j, 0 < f j := by
      by_contra h
      push Not at h
      apply he
      funext j
      have := hf j
      have := h j
      dsimp [f] at *
      omega
    let c := fromCoord (unitVec i)
    let d := fromCoord f
    have hc : Cone c := by
      dsimp [Cone, c]
      rw [coord_from]
      refine ⟨?_, i, ?_⟩
      · intro j
        by_cases hj : j = i <;> simp [unitVec, hj]
      · simp [unitVec]
    have hd : Cone d := by
      dsimp [Cone, d]
      rw [coord_from]
      exact ⟨hf, hfpos⟩
    apply hb.2 c d hc hd
    apply coord_inj
    rw [coord_add]
    dsimp [c, d]
    rw [coord_from, coord_from]
    funext j
    dsimp [f]
    omega
  · rintro ⟨i, hi⟩
    refine ⟨?_, ?_⟩
    · unfold Cone
      rw [hi]
      refine ⟨?_, i, ?_⟩
      · intro j
        by_cases hj : j = i <;> simp [unitVec, hj]
      · simp [unitVec]
    · intro c d hc hd hcd
      have heq := coord_add c d
      rw [hcd, hi] at heq
      obtain ⟨j, hj⟩ := hc.2
      obtain ⟨l, hl⟩ := hd.2
      have hjeq : j = i := by
        by_contra h
        have hval := congrFun heq j
        simp [unitVec, h] at hval
        have := hd.1 j
        omega
      have hleq : l = i := by
        by_contra h
        have hval := congrFun heq l
        simp [unitVec, h] at hval
        have := hc.1 l
        omega
      subst j
      subst l
      have hval := congrFun heq i
      simp [unitVec] at hval
      omega

private theorem coord_excep {k : Nat} (i : Fin k) :
    coord (dpExcep i) = unitVec i.succ := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [coord, dpExcep, unitVec, Ne.symm (Fin.succ_ne_zero i)]
  · simp [coord, dpExcep, unitVec]

private theorem coord_subline (k : Nat) :
    coord (⟨1, fun _ => -1⟩ : DPClass k) = unitVec 0 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [coord, unitVec]
  · simp [coord, unitVec]

private theorem cone_ind {k : Nat} (b : DPClass k) :
    IsIndecomposable Cone b ↔ b = (⟨1, fun _ => -1⟩ : DPClass k) ∨ ∃ i, b = dpExcep i := by
  rw [cone_units]
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.cases (fun h => ?_) (fun j h => ?_) i hi
    · left
      apply coord_inj
      rw [coord_subline]
      exact h
    · right
      refine ⟨j, coord_inj ?_⟩
      rw [coord_excep]
      exact h
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, coord_subline k⟩
    · exact ⟨i.succ, coord_excep i⟩

private theorem cone_spec {k : Nat} (b : DPClass k) :
    Cone b ↔ (0 ≤ b.n ∧ ∀ i, 0 ≤ b.n + b.m i) ∧ (0 < b.n ∨ ∃ i, 0 < b.n + b.m i) := by
  simp [Cone, coord, Fin.forall_fin_succ, Fin.exists_fin_succ]

private theorem eff0_cone : Eff0 = @Cone 0 := by
  funext b
  apply propext
  rw [cone_spec]
  simp [Eff0]
  omega

private theorem eff1_cone : Eff1 = @Cone 1 := by
  funext b
  apply propext
  rw [cone_spec]
  simp only [Eff1, Fin.forall_fin_one, Fin.exists_fin_one]
  have hz : b = dpZero 1 ↔ b.n = 0 ∧ b.m 0 = 0 := by
    constructor
    · rintro rfl
      simp [dpZero]
    · intro h
      apply dp_ext h.1
      intro i
      fin_cases i
      exact h.2
  change (¬ b = dpZero 1) ∧ 0 ≤ b.n ∧ 0 ≤ b.n + b.m 0 ↔ _
  rw [not_congr hz]
  omega

private theorem eff2_cone : Eff2 = @Cone 2 := by
  funext b
  apply propext
  rw [cone_spec]
  simp only [Eff2, Fin.forall_fin_two, Fin.exists_fin_two]
  constructor
  · rintro ⟨a,c,d,h,h0,h1,h2⟩
    change b.m 0 = (a : Int) - (d : Int) at h1
    change b.m 1 = (c : Int) - (d : Int) at h2
    omega
  · rintro ⟨⟨hn,hm0,hm1⟩,hp⟩
    refine ⟨(b.n + b.m 0).toNat, (b.n + b.m 1).toNat, b.n.toNat, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · change b.m 0 = _ - _
      omega
    · change b.m 1 = _ - _
      omega

private theorem indecomp0 (b : DPClass 0) : IsIndecomposable Eff0 b ↔ b = dpLine 0 := by
  rw [eff0_cone, cone_ind]
  have he : (⟨1, fun _ => -1⟩ : DPClass 0) = dpLine 0 := by
    apply dp_ext
    · rfl
    · intro i
      exact Fin.elim0 i
  rw [he]
  simp

private theorem indecomp1 (b : DPClass 1) : IsIndecomposable Eff1 b ↔
    b = dpExcep ⟨0, Nat.zero_lt_one⟩ ∨ b = dpSubExcep1 := by
  rw [eff1_cone, cone_ind, Fin.exists_fin_one, or_comm]
  rfl

private theorem indecomp2 (b : DPClass 2) : IsIndecomposable Eff2 b ↔
    b = dpExcep ⟨0, by omega⟩ ∨ b = dpExcep ⟨1, by omega⟩ ∨ b = dpLine2 := by
  rw [eff2_cone, cone_ind, Fin.exists_fin_two]
  change b = dpLine2 ∨ b = dpExcep 0 ∨ b = dpExcep 1 ↔ _
  tauto

private theorem part2 : Part2 := by
  refine ⟨indecomp0, indecomp1, ?_, indecomp2, ?_⟩
  · rw [indecomp1]
    rintro (h | h)
    · have h' := congrArg DPClass.n h
      norm_num [dpLine, dpExcep] at h'
    · have h' := congrArg (fun b : DPClass 1 => b.m 0) h
      norm_num [dpLine, dpSubExcep1] at h'
  · rw [indecomp2]
    rintro (h | h | h)
    · have h' := congrArg DPClass.n h
      norm_num [dpLine, dpExcep] at h'
    · have h' := congrArg DPClass.n h
      norm_num [dpLine, dpExcep] at h'
    · have h' := congrArg (fun b : DPClass 2 => b.m 0) h
      norm_num [dpLine, dpLine2] at h'

private def cs3 : List (DPClass 3) :=
  [⟨0, ![1, 0, 0]⟩, ⟨0, ![0, 1, 0]⟩, ⟨0, ![0, 0, 1]⟩,
    ⟨1, ![-1, -1, 0]⟩, ⟨1, ![-1, 0, -1]⟩, ⟨1, ![0, -1, -1]⟩]

private def cs6 : List (DPClass 6) :=
  [⟨1, ![-1, -1, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, -1, -1, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, -1, -1]⟩]

private def cs7 : List (DPClass 7) :=
  [⟨1, ![-1, -1, 0, 0, 0, 0, 0]⟩, ⟨2, ![0, 0, -1, -1, -1, -1, -1]⟩]

private theorem part4 : Part4 := by
  refine ⟨⟨cs3, rfl, ?_, ?_⟩, ⟨cs6, rfl, ?_, ?_⟩, ⟨cs7, rfl, ?_, ?_⟩, ?_, unique_eight⟩
  · intro c hc
    simp only [cs3, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold IsExceptional <;> decide
  · apply dp_ext
    · decide
    · intro i
      fin_cases i <;> decide
  · intro c hc
    simp only [cs6, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> unfold IsExceptional <;> decide
  · apply dp_ext
    · decide
    · intro i
      fin_cases i <;> decide
  · intro c hc
    simp only [cs7, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> unfold IsExceptional <;> decide
  · apply dp_ext
    · decide
    · intro i
      fin_cases i <;> decide
  · intro Eff h hEff
    apply ind_ac 8 Eff (antiCan 8) h hEff
    rw [ac_anti]
    norm_num

end OMA.Aux_mo_207662

theorem OMA.solution : type_of% @OMA.S_mo_207662.main := by
  exact ⟨OMA.Aux_mo_207662.part1, OMA.Aux_mo_207662.part2,
    OMA.Aux_mo_207662.part3, OMA.Aux_mo_207662.part4⟩
