import OMAStatements.S_mo_250904
import Mathlib

-- Problem: mo-250904
-- Upstream: https://mathoverflow.net/questions/250904
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section
open scoped BigOperators


namespace OMA.Aux_mo_250904
open OMA.S_mo_250904

lemma gamma_bounds {N : ℕ} (i : Fin N) :
    2 * (i.val + 1 : ℝ) / N ≤ gamma N i ∧
    gamma N i ≤ Real.pi * (i.val + 1 : ℝ) / N := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hi : (i.val + 1 : ℝ) ≤ N := by exact_mod_cast i.isLt
  let x : ℝ := Real.pi * (i.val + 1 : ℝ) / (2 * N)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ Real.pi / 2 := by
    dsimp [x]
    apply (div_le_iff₀ (by positivity : 0 < (2 * N : ℝ))).2
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hi Real.pi_pos.le]
  have h := Real.mul_le_sin hx hx'
  have he : 2 / Real.pi * x = (i.val + 1 : ℝ) / N := by
    dsimp [x]; field_simp
  rw [he] at h
  have h' := Real.sin_le hx
  constructor
  · unfold gamma; change _ ≤ 2 * Real.sin x
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  · unfold gamma; change 2 * Real.sin x ≤ _
    have : 2*x = Real.pi * (i.val + 1 : ℝ) / N := by dsimp [x]; ring
    linarith

lemma lambda_lower {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : 0 < a)
    {lambda : ∀ N, Fin N → ℝ}
    (h : ∀ N, 2 ≤ N → ∀ i, a * printedScale N i ≤ lambda N i)
    (i : Fin N) : a * N ≤ lambda N i := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hi : 1 ≤ (i.val + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have hg := (gamma_bounds i).1
  have hq : (1 : ℝ) / N ≤ gamma N i := by
    apply le_trans _ hg
    apply div_le_div_of_nonneg_right _ hn.le
    linarith
  have hp : (N : ℝ) ≤ printedScale N i := by
    unfold printedScale
    calc
      (N : ℝ) = (N : ℝ)^2 * (1 / N) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left hp ha.le).trans (h N hN i)

lemma energy_single {N : ℕ} {a : Fin N → ℝ} (t : Fin N → Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (i j : Fin N) :
    t i j ^ 2 * (a j ^ 2 * (a i + a j) ^ 3) ≤ eigenEnergy a t := by
  unfold eigenEnergy
  have hpos (k l : Fin N) : 0 ≤ t k l ^ 2 * (a l ^ 2 * (a k + a l) ^ 3) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (pow_nonneg (add_nonneg (ha k) (ha l)) _))
  calc
    _ ≤ ∑ l : Fin N, t i l ^ 2 * (a l ^ 2 * (a i + a l) ^ 3) :=
      Finset.single_le_sum (fun k _ => hpos i k) (Finset.mem_univ j)
    _ ≤ _ := by
      exact Finset.single_le_sum (f := fun k : Fin N => ∑ l : Fin N, t k l ^ 2 * (a l ^ 2 * (a k + a l) ^ 3))
        (fun k _ => Finset.sum_nonneg (fun l _ => hpos k l)) (Finset.mem_univ i)

lemma midpoint_refine {M : ℕ} (k : Fin M) (r : ℕ) :
    ∃ k' : Fin (M * (2*r+1)), OMA.S_mo_250904.midpoint (M * (2*r+1)) k' = OMA.S_mo_250904.midpoint M k := by
  have hk : k.val * (2*r+1) + r < M * (2*r+1) := by
    have hh := Nat.mul_le_mul_right (2*r+1) (show k.val+1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at hh
    omega
  refine ⟨⟨k.val * (2*r+1) + r, hk⟩, ?_⟩
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt))
  have hr : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
  unfold OMA.S_mo_250904.midpoint
  push_cast
  field_simp
  ring

lemma midpoint_bound {N : ℕ} (k : Fin N) : OMA.S_mo_250904.midpoint N k ∈ Set.Icc 0 1 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  have hk : (k.val + 1 : ℝ) ≤ N := by exact_mod_cast k.isLt
  unfold OMA.S_mo_250904.midpoint
  exact ⟨by positivity, (div_le_iff₀ hn).2 (by linarith)⟩

lemma first_part (f : ℝ × ℝ → ℝ) (lambda : ∀ N, Fin N → ℝ)
    (hl : PrintedComparable lambda) :
    (∃ T : ∀ N, Fin N → Fin N → ℝ,
      expands f T ∧ uniform (fun N => eigenEnergy (lambda N) (T N))) ↔
    VanishesOnMidpoints f := by
  constructor
  · rintro ⟨T,hT,C,hC⟩ M k l
    obtain ⟨a,b,ha,hlab⟩ := hl
    let s := |sample M f k l|
    by_contra hne
    have hs : 0 < s := abs_pos.mpr hne
    obtain ⟨r,hr⟩ := exists_nat_gt (max 2 (C / ((s/2)^2 * a^5)))
    let N := M * (2*r+1)
    have hm : 1 ≤ M := Nat.zero_lt_of_lt k.isLt
    have hnr : r ≤ N := by
      dsimp [N]
      have hh := Nat.mul_le_mul_right (2*r+1) hm
      omega
    have hn : 2 ≤ N := by
      have : (2 : ℝ) < r := (le_max_left _ _).trans_lt hr
      exact le_trans (by exact_mod_cast this.le) hnr
    have hn' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hc : C < (s/2)^2 * a^5 * N := by
      have h := (le_max_right _ _).trans_lt hr
      have h' := (div_lt_iff₀ (by positivity : 0 < (s/2)^2 * a^5)).1 h
      have hrn : (r : ℝ) ≤ N := by exact_mod_cast hnr
      rw [mul_comm (r : ℝ)] at h'
      exact h'.trans_le (mul_le_mul_of_nonneg_left hrn (by positivity))
    obtain ⟨k',hk'⟩ := midpoint_refine k r
    obtain ⟨l',hl'⟩ := midpoint_refine l r
    change Fin N at k' l'
    have hlow : ∀ i : Fin N, a * N ≤ lambda N i :=
      lambda_lower hn ha (fun n hn i => (hlab n hn i).1)
    have hpos (i : Fin N) : 0 ≤ lambda N i := (by positivity : 0 ≤ a * (N : ℝ)).trans (hlow i)
    have ht (i j : Fin N) : |T N i j| ≤ s / (2 * (N : ℝ)^2) := by
      by_contra! hbad
      have hsq : (s / (2 * (N : ℝ)^2))^2 ≤ T N i j ^ 2 := by
        rw [← sq_abs (T N i j)]
        gcongr
      have hw : (a * (N : ℝ))^5 ≤ lambda N j ^ 2 * (lambda N i + lambda N j)^3 := by
        rw [show (a * (N : ℝ))^5 = (a * (N : ℝ))^2 * (a * (N : ℝ))^3 by ring]
        have hsum : a * (N : ℝ) ≤ lambda N i + lambda N j :=
          (hlow i).trans (le_add_of_nonneg_right (hpos j))
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (hlow j) 2)
          (pow_le_pow_left₀ (by positivity) hsum 3) (by positivity) (by positivity)
      have he := energy_single (T N) hpos i j
      have hprod := mul_le_mul hsq hw (by positivity) (sq_nonneg _)
      have hval : (s / (2 * (N : ℝ)^2))^2 * (a * N)^5 = (s/2)^2 * a^5 * N := by
        field_simp
      rw [hval] at hprod
      exact (not_lt_of_ge (hprod.trans (he.trans (hC N hn)))) hc
    have hx : sample N f k' l' = sample M f k l := by
      unfold sample
      rw [hk',hl']
    have habs : s ≤ (N : ℝ)^2 * (s / (2 * (N : ℝ)^2)) := by
      calc
        s = |sample N f k' l'| := by rw [hx]
        _ = |∑ i, ∑ j, T N i j * (mode N i k' * mode N j l')| := by rw [hT]
        _ ≤ ∑ i, ∑ j, |T N i j * (mode N i k' * mode N j l')| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, s / (2 * (N : ℝ)^2) := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          simp only [abs_mul]
          calc
            |T N i j| * (|mode N i k'| * |mode N j l'|) ≤ |T N i j| * (1 * 1) := by
              gcongr <;> exact Real.abs_sin_le_one _
            _ ≤ _ := by simpa using ht i j
        _ = _ := by simp; ring
    have he : (N : ℝ)^2 * (s / (2 * (N : ℝ)^2)) = s/2 := by field_simp
    rw [he] at habs
    linarith
  · intro h
    refine ⟨fun _ _ _ => 0, ?_, 0, ?_⟩
    · intro N k l
      simp [h N k l]
    · intro N hN
      simp [eigenEnergy]

lemma midpoint_approx {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ∃ k : Fin N, |OMA.S_mo_250904.midpoint N k - x| ≤ 1 / (N : ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  by_cases h : x = 1
  · refine ⟨⟨N-1, by omega⟩, ?_⟩
    rw [h]
    unfold OMA.S_mo_250904.midpoint
    simp only
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    rw [abs_le]
    constructor <;> field_simp <;> linarith
  · let k := ⌊x * N⌋₊
    have hx0 : 0 ≤ x := hx.1
    have hx' : x < 1 := lt_of_le_of_ne hx.2 h
    have hk : k < N := (Nat.floor_lt (by positivity)).2 (by nlinarith)
    refine ⟨⟨k,hk⟩, ?_⟩
    have h1 : (k : ℝ) ≤ x * N := Nat.floor_le (by positivity)
    have h2 : x * N < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    unfold OMA.S_mo_250904.midpoint
    simp only
    rw [abs_le]
    constructor <;> field_simp <;> linarith

lemma second_part (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f unitSquare) :
    VanishesOnMidpoints f ↔ ∀ p ∈ unitSquare, f p = 0 := by
  constructor
  · intro h p hp
    by_contra hn
    obtain ⟨δ,hδ,hf'⟩ := Metric.continuousWithinAt_iff.mp (hf p hp) |f p| (abs_pos.mpr hn)
    obtain ⟨N,hN⟩ := exists_nat_gt (1 / δ)
    have hn' : 0 < (N : ℝ) := (by positivity : 0 < 1/δ).trans hN
    have hn'' : 0 < N := by exact_mod_cast hn'
    obtain ⟨k,hk⟩ := midpoint_approx hn'' hp.1
    obtain ⟨l,hl⟩ := midpoint_approx hn'' hp.2
    have hd : 1 / (N : ℝ) < δ := by
      apply (div_lt_iff₀ hn').2
      have := (div_lt_iff₀ hδ).1 hN
      linarith [mul_comm δ (N : ℝ)]
    have hh := hf' (show (OMA.S_mo_250904.midpoint N k, OMA.S_mo_250904.midpoint N l) ∈ unitSquare from
      ⟨midpoint_bound k, midpoint_bound l⟩) (show dist (OMA.S_mo_250904.midpoint N k, OMA.S_mo_250904.midpoint N l) p < δ by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨hk.trans_lt hd,hl.trans_lt hd⟩)
    have hz : f (OMA.S_mo_250904.midpoint N k, OMA.S_mo_250904.midpoint N l) = 0 := h N k l
    rw [hz, Real.dist_eq, zero_sub, abs_neg] at hh
    exact (lt_irrefl _) hh
  · intro h N k l
    exact h _ ⟨midpoint_bound k,midpoint_bound l⟩

noncomputable def theta (N : ℕ) (i : Fin N) : ℝ := Real.pi * (i.val + 1 : ℝ) / N

lemma mode_theta {N : ℕ} (i k : Fin N) :
    mode N i k = Real.sin ((k.val + 1/2 : ℝ) * theta N i) := by
  unfold mode OMA.S_mo_250904.midpoint theta
  congr 1
  ring

lemma sum_cos_step (x : ℝ) (N : ℕ) :
    2 * Real.sin (x/2) * (∑ k : Fin N, Real.cos ((k.val + 1/2 : ℝ) * x)) =
      Real.sin (N * x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have h := Real.sin_sub_sin ((N+1 : ℝ)*x) (N*x)
    rw [show ((N+1 : ℝ)*x - N*x)/2 = x/2 by ring,
      show ((N+1 : ℝ)*x + N*x)/2 = (N+1/2)*x by ring] at h
    push_cast
    linarith

lemma sum_cos_zero {N m : ℕ} (hm : 0 < m) (hm' : m < 2*N) :
    (∑ k : Fin N, Real.cos ((k.val+1/2 : ℝ) * (Real.pi * m / N))) = 0 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmR' : (m : ℝ) < 2*N := by exact_mod_cast hm'
  let x : ℝ := Real.pi * m / N
  have hpos : 0 < Real.sin (x/2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · dsimp [x]; positivity
    · dsimp [x]
      apply (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).2
      apply (div_lt_iff₀ hn).2
      nlinarith [mul_lt_mul_of_pos_left hmR' Real.pi_pos]
  have hz : (N : ℝ)*x = m * Real.pi := by
    dsimp [x]; field_simp
  have h := sum_cos_step x N
  rw [hz, Real.sin_nat_mul_pi] at h
  rcases mul_eq_zero.mp h with h | h
  · exfalso; exact (ne_of_gt (by positivity : 0 < 2 * Real.sin (x/2))) h
  · exact h

noncomputable def weight {N : ℕ} (i : Fin N) : ℝ := if i.val+1 = N then N else (N : ℝ)/2

lemma weight_bounds {N : ℕ} (i : Fin N) : (N : ℝ)/2 ≤ weight i ∧ weight i ≤ N := by
  have hn : 0 ≤ (N : ℝ) := by positivity
  unfold weight
  split <;> constructor <;> linarith

lemma inner_mode_diag {N : ℕ} (i : Fin N) :
    (∑ k : Fin N, mode N i k * mode N i k) = weight i := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hs : ∀ k : Fin N,
      mode N i k * mode N i k =
        (1 - Real.cos ((k.val+1/2 : ℝ) * (2*theta N i)))/2 := by
    intro k
    rw [mode_theta, show (k.val+1/2 : ℝ) * (2*theta N i) =
      2*((k.val+1/2 : ℝ)*theta N i) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq ((k.val+1/2 : ℝ)*theta N i)]
  simp_rw [hs, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
  simp only [one_mul, ← one_div]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  unfold weight
  split_ifs with h
  · have hi : (i.val + 1 : ℝ) = N := by exact_mod_cast h
    have ht : 2 * theta N i = 2*Real.pi := by unfold theta; rw [hi]; field_simp
    rw [ht]
    have hc : ∀ k : Fin N, Real.cos ((k.val+1/2 : ℝ)*(2*Real.pi)) = -1 := by
      intro k
      rw [show (k.val+1/2 : ℝ)*(2*Real.pi) = Real.pi + k.val*(2*Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    simp_rw [hc]
    simp
    ring
  · have ht : 2 * theta N i = Real.pi * ((2*(i.val+1) : ℕ) : ℝ) / N := by
      unfold theta; push_cast; ring
    rw [ht, sum_cos_zero (show 0 < 2*(i.val+1) by omega)
      (show 2*(i.val+1) < 2*N by omega)]
    ring

lemma inner_mode_lt {N : ℕ} (i j : Fin N) (hij : i.val < j.val) :
    (∑ k : Fin N, mode N i k * mode N j k) = 0 := by
  have hd : theta N j - theta N i = Real.pi * ((j.val-i.val : ℕ) : ℝ) / N := by
    unfold theta
    rw [Nat.cast_sub (by omega : i.val ≤ j.val)]
    ring
  have hs : theta N j + theta N i = Real.pi * ((j.val+i.val+2 : ℕ) : ℝ) / N := by
    unfold theta; push_cast; ring
  have hp : ∀ k : Fin N, mode N i k * mode N j k =
      (Real.cos ((k.val+1/2 : ℝ)*(theta N j - theta N i)) -
        Real.cos ((k.val+1/2 : ℝ)*(theta N j + theta N i)))/2 := by
    intro k
    rw [mode_theta, mode_theta,
      show (k.val+1/2 : ℝ)*(theta N j-theta N i) =
        (k.val+1/2 : ℝ)*theta N j - (k.val+1/2 : ℝ)*theta N i by ring,
      show (k.val+1/2 : ℝ)*(theta N j+theta N i) =
        (k.val+1/2 : ℝ)*theta N j + (k.val+1/2 : ℝ)*theta N i by ring,
      Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hp, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
  simp only [one_mul, ← one_div]
  rw [hd,hs,sum_cos_zero (show 0 < j.val-i.val by omega) (show j.val-i.val < 2*N by omega),
      sum_cos_zero (show 0 < j.val+i.val+2 by omega) (show j.val+i.val+2 < 2*N by omega)]
  ring

lemma inner_mode {N : ℕ} (i j : Fin N) :
    (∑ k : Fin N, mode N i k * mode N j k) = if i = j then weight i else 0 := by
  classical
  split_ifs with h
  · subst j
    exact inner_mode_diag i
  · have hv : i.val ≠ j.val := fun hh => h (Fin.ext hh)
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact inner_mode_lt i j hlt
    · simpa only [mul_comm] using inner_mode_lt j i hgt

noncomputable def mu {N : ℕ} (i : Fin N) : ℝ := (N : ℝ)^2 * (2 - 2*Real.cos (theta N i))

lemma entry_mode {N : ℕ} (i k : Fin N) :
    entry N (mode N i) k = mu i * mode N i k := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  let x := (k.val + 1/2 : ℝ)*theta N i
  have hl : (if h : k.val = 0 then -mode N i k else
      mode N i ⟨k.val-1, by omega⟩) = Real.sin (x-theta N i) := by
    split_ifs with h
    · rw [mode_theta, show x - theta N i = -x by dsimp [x]; rw [h]; push_cast; ring,
        Real.sin_neg]
    · rw [mode_theta]
      congr 1
      simp only
      rw [Nat.cast_sub (by omega : 1 ≤ k.val)]
      push_cast
      dsimp [x]
      ring
  have hr : (if h : k.val + 1 < N then mode N i ⟨k.val+1,h⟩ else
      -mode N i k) = Real.sin (x+theta N i) := by
    split_ifs with h
    · rw [mode_theta]
      congr 1
      simp only
      push_cast
      dsimp [x]
      ring
    · have hk : (k.val + 1 : ℝ) = N := by exact_mod_cast (show k.val+1=N by omega)
      have ht : (N : ℝ) * theta N i = (↑(i.val+1 : ℕ) : ℝ) * Real.pi := by
        unfold theta; push_cast; field_simp
      have hx : x = (↑(i.val+1 : ℕ) : ℝ) * Real.pi - theta N i / 2 := by
        rw [← ht, ← hk]
        dsimp [x]
        ring
      have hx' : x + theta N i = (↑(i.val+1 : ℕ) : ℝ) * Real.pi + theta N i / 2 := by
        rw [hx]; ring
      rw [mode_theta]
      change -Real.sin x = Real.sin (x+theta N i)
      rw [hx',hx,Real.sin_sub,Real.sin_add,Real.sin_nat_mul_pi]
      ring
  unfold entry mu
  rw [hl,hr,mode_theta]
  change (N : ℝ)^2 * (2*Real.sin x - Real.sin (x-theta N i) - Real.sin (x+theta N i)) = _
  rw [Real.sin_sub, Real.sin_add]
  ring

lemma mu_bounds {N : ℕ} (i : Fin N) :
    (i.val+1 : ℝ)^2 ≤ mu i ∧ mu i ≤ Real.pi^2 * (i.val+1 : ℝ)^2 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hx : theta N i = 2*(Real.pi * (i.val+1 : ℝ)/(2*N)) := by
    unfold theta; ring
  have hmu : mu i = ((N : ℝ)*gamma N i)^2 := by
    unfold mu gamma
    rw [hx,Real.cos_two_mul]
    have h := congrArg (fun z : ℝ => (N : ℝ)^2 * z)
      (Real.sin_sq_add_cos_sq (Real.pi * (i.val+1 : ℝ)/(2*N)))
    nlinarith [h]
  have hg := gamma_bounds i
  have h1 := (div_le_iff₀ hn).1 hg.1
  have h2 := (le_div_iff₀ hn).1 hg.2
  rw [hmu]
  have h3 : (i.val+1 : ℝ) ≤ (N : ℝ)*gamma N i := by
    nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
  constructor
  · exact pow_le_pow_left₀ (by positivity) h3 2
  · rw [← mul_pow]
    apply pow_le_pow_left₀ (by linarith [show 0 ≤ (i.val+1 : ℝ) by positivity]) 
    linarith [mul_comm (N : ℝ) (gamma N i)]

lemma entry_mul {N : ℕ} (c : ℝ) (v : Fin N → ℝ) (k : Fin N) :
    entry N (fun k => c*v k) k = c * entry N v k := by
  unfold entry
  split_ifs <;> ring

lemma entry_sum {N : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Fin N → ℝ) (k : Fin N) :
    entry N (fun k => ∑ i ∈ s, v i k) k = ∑ i ∈ s, entry N (v i) k := by
  unfold entry
  by_cases h : k.val = 0
  · by_cases h' : k.val+1 < N
    · simp only [dif_pos h, dif_pos h']
      simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    · simp only [dif_pos h, dif_neg h']
      simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  · by_cases h' : k.val+1 < N
    · simp only [dif_neg h, dif_pos h']
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    · simp only [dif_neg h, dif_neg h']
      simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]

noncomputable def grid {N : ℕ} (t : Fin N → Fin N → ℝ) : Fin N → Fin N → ℝ :=
  fun k l => ∑ i, ∑ j, t i j * (mode N i k * mode N j l)

lemma dx_grid {N : ℕ} (t : Fin N → Fin N → ℝ) :
    dx (grid t) = grid (fun i j => mu i * t i j) := by
  funext k l
  unfold dx grid
  rw [entry_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [entry_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (fun k => t i j * (mode N i k * mode N j l)) =
    (fun k => (t i j * mode N j l) * mode N i k) by funext k; ring]
  rw [entry_mul,entry_mode]
  ring

lemma dy_grid {N : ℕ} (t : Fin N → Fin N → ℝ) :
    dy (grid t) = grid (fun i j => mu j * t i j) := by
  funext k l
  unfold dy grid
  rw [entry_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [entry_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (fun l => t i j * (mode N i k * mode N j l)) =
    (fun l => (t i j * mode N i k) * mode N j l) by funext l; ring]
  rw [entry_mul,entry_mode]
  ring

lemma dsum_grid {N : ℕ} (t : Fin N → Fin N → ℝ) :
    dsum (grid t) = grid (fun i j => (mu i+mu j) * t i j) := by
  unfold dsum
  rw [dx_grid,dy_grid]
  funext k l
  simp only [Pi.add_apply,grid, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma sum_four {N : ℕ} (v : Fin N → Fin N → Fin N → Fin N → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, v a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, v a b c d := by
  calc
    _ = ∑ a, ∑ c, ∑ b, ∑ d, v a b c d := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ c, ∑ a, ∑ b, ∑ d, v a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, v a b c d := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_comm]

lemma grid_projection {N : ℕ} (t : Fin N → Fin N → ℝ) (i j : Fin N) :
    (∑ k, ∑ l, (mode N i k * mode N j l) * grid t k l) =
      t i j * weight i * weight j := by
  classical
  unfold grid
  simp_rw [Finset.mul_sum]
  rw [sum_four]
  have h (a b : Fin N) :
      (∑ k, ∑ l, (mode N i k * mode N j l) * (t a b * (mode N a k * mode N b l))) =
        t a b * ((∑ k, mode N i k * mode N a k) * ∑ l, mode N j l * mode N b l) := by
    calc
      _ = ∑ k, ∑ l, (t a b * (mode N i k * mode N a k)) * (mode N j l * mode N b l) := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = (∑ k, t a b * (mode N i k * mode N a k)) * (∑ l, mode N j l * mode N b l) := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      _ = _ := by rw [← Finset.mul_sum, mul_assoc]
  simp_rw [h, inner_mode]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp; ring
    · intro b _ hn
      simp [Ne.symm hn]
    · simp
  · intro a _ hn
    simp [Ne.symm hn]
  · simp

lemma grid_inner {N : ℕ} (t u : Fin N → Fin N → ℝ) :
    (∑ k, ∑ l, grid t k l * grid u k l) = ∑ i, ∑ j, t i j * u i j * weight i * weight j := by
  calc
    _ = ∑ k, ∑ l, ∑ i, ∑ j, (t i j * (mode N i k * mode N j l)) * grid u k l := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      conv_lhs => rw [grid]
      simp_rw [Finset.sum_mul]
    _ = ∑ i, ∑ j, ∑ k, ∑ l, t i j * ((mode N i k * mode N j l) * grid u k l) := by
      rw [sum_four]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = t i j * (∑ k, ∑ l, (mode N i k * mode N j l) * grid u k l) := by
          simp_rw [Finset.mul_sum]
        _ = _ := by rw [grid_projection]; ring

lemma stencil_grid {N : ℕ} (t : Fin N → Fin N → ℝ) :
    stencilEnergy N (grid t) =
      (∑ i, ∑ j, (t i j)^2 * (mu j ^ 2 * (mu i + mu j)^3) * weight i * weight j) / (N : ℝ)^2 := by
  unfold stencilEnergy
  rw [dsum_grid, dsum_grid, dsum_grid, dy_grid, dy_grid, grid_inner]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

noncomputable def quadratic {N : ℕ} (i : Fin N) : ℝ := (i.val + 1 : ℝ)^2

lemma spectral_bounds {N : ℕ} (i j : Fin N) :
    quadratic j ^ 2 * (quadratic i + quadratic j)^3 ≤ mu j ^ 2 * (mu i+mu j)^3 ∧
    mu j ^ 2 * (mu i+mu j)^3 ≤ (Real.pi^2)^5 * (quadratic j ^ 2 * (quadratic i+quadratic j)^3) := by
  have hi : 0 ≤ quadratic i := sq_nonneg _
  have hj : 0 ≤ quadratic j := sq_nonneg _
  have hmi : 0 ≤ mu i := hi.trans (mu_bounds i).1
  have hmj : 0 ≤ mu j := hj.trans (mu_bounds j).1
  have hlow : quadratic i + quadratic j ≤ mu i+mu j :=
    add_le_add (mu_bounds i).1 (mu_bounds j).1
  have hup : mu i + mu j ≤ Real.pi^2 * (quadratic i+quadratic j) := by
    rw [mul_add]
    exact add_le_add (mu_bounds i).2 (mu_bounds j).2
  constructor
  · exact mul_le_mul (pow_le_pow_left₀ hj (mu_bounds j).1 2)
      (pow_le_pow_left₀ (add_nonneg hi hj) hlow 3) (by positivity) (by positivity)
  · calc
      _ ≤ (Real.pi^2 * quadratic j)^2 * (Real.pi^2 * (quadratic i+quadratic j))^3 :=
        mul_le_mul (pow_le_pow_left₀ hmj (mu_bounds j).2 2)
          (pow_le_pow_left₀ (add_nonneg hmi hmj) hup 3) (by positivity) (by positivity)
      _ = _ := by ring

lemma stencil_bounds {N : ℕ} (hN : 2 ≤ N) (t : Fin N → Fin N → ℝ) :
    eigenEnergy quadratic t / 4 ≤ stencilEnergy N (grid t) ∧
    stencilEnergy N (grid t) ≤ (Real.pi^2)^5 * eigenEnergy quadratic t := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn2 : 0 < (N : ℝ)^2 := by positivity
  have hw (i : Fin N) : 0 ≤ weight i := (by positivity : 0 ≤ (N:ℝ)/2).trans (weight_bounds i).1
  have hnorm (i j : Fin N) : 1/4 ≤ weight i * weight j / (N : ℝ)^2 ∧
      weight i * weight j / (N : ℝ)^2 ≤ 1 := by
    constructor
    · apply (le_div_iff₀ hn2).2
      calc
        _ = ((N:ℝ)/2)*((N:ℝ)/2) := by ring
        _ ≤ _ := mul_le_mul (weight_bounds i).1 (weight_bounds j).1 (by positivity) (hw i)
    · apply (div_le_iff₀ hn2).2
      calc
        _ ≤ (N:ℝ)*(N:ℝ) := mul_le_mul (weight_bounds i).2 (weight_bounds j).2 (hw j) hn.le
        _ = _ := by ring
  have hpos (i : Fin N) : 0 ≤ quadratic i := sq_nonneg _
  have hmu (i : Fin N) : 0 ≤ mu i := (hpos i).trans (mu_bounds i).1
  have hsum : stencilEnergy N (grid t) =
      ∑ i, ∑ j, t i j ^ 2 * (mu j ^ 2 * (mu i+mu j)^3) * (weight i * weight j / (N : ℝ)^2) := by
    rw [stencil_grid]
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  unfold eigenEnergy
  constructor
  · simp_rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    calc
      _ = (t i j ^ 2 * (quadratic j ^ 2 * (quadratic i+quadratic j)^3)) * (1/4) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (spectral_bounds i j).1 (sq_nonneg _))
        (hnorm i j).1 (by norm_num) (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (pow_nonneg (add_nonneg (hmu i) (hmu j)) _)))
  · simp_rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    calc
      _ ≤ (t i j ^ 2 * ((Real.pi^2)^5 * (quadratic j ^ 2 * (quadratic i+quadratic j)^3))) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (spectral_bounds i j).2 (sq_nonneg _))
          (hnorm i j).2 (le_trans (by norm_num : (0 : ℝ) ≤ 1/4) (hnorm i j).1)
          (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (pow_nonneg (add_nonneg (hpos i) (hpos j)) _))))
      _ = _ := by ring

lemma third_part (f : ℝ × ℝ → ℝ) (T : ∀ N, Fin N → Fin N → ℝ) (hT : expands f T) :
    uniform (fun N => eigenEnergy (fun i : Fin N => (i.val+1 : ℝ)^2) (T N)) ↔
    uniform (fun N => stencilEnergy N (sample N f)) := by
  have hg (N : ℕ) : sample N f = grid (T N) := by
    funext k l
    exact hT N k l
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨(Real.pi^2)^5*C, fun N hN => ?_⟩
    change stencilEnergy N (sample N f) ≤ _
    rw [hg]
    exact (stencil_bounds hN (T N)).2.trans (mul_le_mul_of_nonneg_left (hC N hN) (by positivity))
  · rintro ⟨C,hC⟩
    refine ⟨4*C, fun N hN => ?_⟩
    have h := (stencil_bounds hN (T N)).1
    have hc := hC N hN
    change stencilEnergy N (sample N f) ≤ C at hc
    rw [hg] at hc
    change eigenEnergy quadratic (T N) ≤ _
    linarith

end OMA.Aux_mo_250904

theorem OMA.solution : type_of% @OMA.S_mo_250904.main := by
  exact ⟨OMA.Aux_mo_250904.first_part, OMA.Aux_mo_250904.second_part, OMA.Aux_mo_250904.third_part⟩
