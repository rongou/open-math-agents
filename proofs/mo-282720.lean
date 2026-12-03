import OMAStatements.S_mo_282720

-- Problem: Jaffard's theorem - finite matrices
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_282720.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open scoped BigOperators Matrix.Norms.L2Operator
open Filter
namespace MO282720
noncomputable section

def wt {n : ℕ} (i j : Fin n) : ℝ := 1 + |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|

def Decay {n : ℕ} (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) : Prop :=
  ∀ i j, ‖A i j‖ * (wt i j) ^ r ≤ a

variable {n : ℕ}

lemma wt_pos (i j : Fin n) : 0 < wt i j := by unfold wt; positivity

lemma wt_swap (i j : Fin n) : wt i j = wt j i := by simp [wt, abs_sub_comm]

lemma wt_triangle (i j k : Fin n) {r : ℝ} (hr : 0 ≤ r) :
    wt i k ^ r ≤ (2:ℝ)^r * (wt i j ^ r + wt j k ^ r) := by
  have ht : wt i k ≤ wt i j + wt j k := by
    unfold wt
    linarith [abs_sub_le ((i.val : ℝ)) (j.val : ℝ) (k.val : ℝ)]
  have hm : wt i k ≤ 2 * max (wt i j) (wt j k) := by
    linarith [le_max_left (wt i j) (wt j k), le_max_right (wt i j) (wt j k)]
  calc
    _ ≤ (2 * max (wt i j) (wt j k)) ^ r := Real.rpow_le_rpow (wt_pos ..).le hm hr
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (le_trans (wt_pos i j).le (le_max_left ..))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total (wt i j) (wt j k) with hh | hh
      · rw [max_eq_right hh]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (wt_pos ..).le _)
      · rw [max_eq_left hh]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (wt_pos ..).le _)

def sigma (q : ℝ) := ∑' z : ℤ, (1 + |(z:ℝ)|) ^ (-q)

lemma sigma_nn (q : ℝ) : 0 ≤ sigma q := tsum_nonneg fun z => by positivity

lemma weight_sum {q : ℝ} (hq : 1 < q) (l : Fin n) :
    ∑ j : Fin n, wt j l ^ (-q) ≤ sigma q := by
  let f : ℤ → ℝ := fun z => (1 + |(z:ℝ)|) ^ (-q)
  have hn : Summable (fun k : ℕ => ((k:ℝ)+1) ^ (-q)) := by
    have hh := (summable_nat_add_iff 1).2 ((Real.summable_nat_rpow (p := -q)).2 (by linarith))
    simpa using hh
  have hf : Summable f := by
    apply Summable.of_nat_of_neg
    · simpa [f, abs_of_nonneg, add_comm] using hn
    · simpa [f, abs_of_nonneg, add_comm] using hn
  let e : Fin n ↪ ℤ := ⟨fun j => (j.val : ℤ) - l.val, by
    intro x y he
    apply Fin.ext
    dsimp at he
    omega⟩
  calc
    _ = ∑ z ∈ Finset.univ.map e, f z := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j _
      change (1 + |(j.val : ℝ) - l.val|) ^ (-q) = (1 + |(((j.val : ℤ) - l.val : ℤ) : ℝ)|) ^ (-q)
      norm_cast
    _ ≤ _ := hf.sum_le_tsum _ (fun z _ => by dsimp [f]; positivity)

lemma entry_norm (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖A i j‖ ≤ ‖A‖ := by
  let x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Pi.single j (1 : ℂ) : Fin n → ℂ)
  have hh := A.l2_opNorm_mulVec x
  have h := PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin n) ℂ).symm (A.mulVec x.ofLp)) i
  exact (by simpa [x, Matrix.mulVec_single_one] using h.trans hh : ‖A i j‖ ≤ ‖A‖)

lemma decay_mul_sums {r a c u v : ℝ} (hr : 0 ≤ r)
    {X Y : Matrix (Fin n) (Fin n) ℂ} (hx : Decay r X a) (hy : Decay r Y c)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu : ∀ i, ∑ j, ‖X i j‖ ≤ u) (hv : ∀ l, ∑ j, ‖Y j l‖ ≤ v) :
    Decay r (X * Y) ((2:ℝ)^r * (a*v+c*u)) := by
  intro i l
  have hw := (wt_pos i l).le
  calc
    _ ≤ (∑ j, ‖X i j * Y j l‖) * wt i l ^ r := by
      rw [Matrix.mul_apply]
      gcongr
      exact norm_sum_le _ _
    _ = ∑ j, (‖X i j‖ * ‖Y j l‖) * wt i l ^ r := by simp [Finset.sum_mul]
    _ ≤ ∑ j, (2:ℝ)^r * (a * ‖Y j l‖ + c * ‖X i j‖) := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ (‖X i j‖ * ‖Y j l‖) * ((2:ℝ)^r * (wt i j^r + wt j l^r)) := by
          exact mul_le_mul_of_nonneg_left (wt_triangle i j l hr) (by positivity)
        _ = (2:ℝ)^r * ((‖X i j‖ * wt i j^r) * ‖Y j l‖ + (‖Y j l‖ * wt j l^r) * ‖X i j‖) := by ring
        _ ≤ _ := by gcongr <;> first | exact hx i j | exact hy j l
    _ = (2:ℝ)^r * (a * ∑ j, ‖Y j l‖ + c * ∑ j, ‖X i j‖) := by
      simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    _ ≤ _ := by gcongr <;> first | exact hu i | exact hv l

lemma entry_unweight {r a : ℝ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : Decay r X a)
    (i j : Fin n) : ‖X i j‖ ≤ a * wt i j ^ (-r) := by
  rw [Real.rpow_neg (wt_pos ..).le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (wt_pos ..) _)).2 (hx i j)

lemma sum_bounds {q a : ℝ} (hq : 1 < q) (ha : 0 ≤ a)
    {X : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i j, ‖X i j‖ ≤ a * wt i j ^ (-q)) :
    (∀ i, ∑ j, ‖X i j‖ ≤ a * sigma q) ∧ (∀ j, ∑ i, ‖X i j‖ ≤ a * sigma q) := by
  constructor
  · intro i
    calc
      _ ≤ ∑ j, a * wt j i ^ (-q) := Finset.sum_le_sum fun j _ => (wt_swap i j) ▸ h i j
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (weight_sum hq i) ha
  · intro j
    calc
      _ ≤ ∑ i, a * wt i j ^ (-q) := Finset.sum_le_sum fun i _ => h i j
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (weight_sum hq j) ha

def prodConst (r : ℝ) : ℝ := max 1 (2 * (2:ℝ)^r * sigma r)

lemma coarse {r a c : ℝ} (hr : 1 < r) {X Y : Matrix (Fin n) (Fin n) ℂ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hx : Decay r X a) (hy : Decay r Y c) :
    Decay r (X * Y) (prodConst r * a * c) := by
  have hh := decay_mul_sums (by linarith : 0 ≤ r) hx hy ha hc
    (sum_bounds hr ha (entry_unweight hx)).1 (sum_bounds hr hc (entry_unweight hy)).2
  intro i j
  refine (hh i j).trans ?_
  calc
    _ = (2 * (2:ℝ)^r * sigma r) * a * c := by ring
    _ ≤ _ := by gcongr; exact le_max_right ..

lemma interp {r t a s : ℝ} {P : Matrix (Fin n) (Fin n) ℂ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hP : Decay r P a) (hN : ‖P‖ ≤ s) (i j : Fin n) :
    ‖P i j‖ ≤ (a ^ t * s ^ (1-t)) * wt i j ^ (-(r*t)) := by
  by_cases hz : ‖P i j‖ = 0
  · rw [hz]; exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hs _))
      (Real.rpow_nonneg (wt_pos ..).le _)
  have hp := lt_of_le_of_ne (norm_nonneg (P i j)) (Ne.symm hz)
  calc
    _ = ‖P i j‖ ^ t * ‖P i j‖ ^ (1-t) := by rw [← Real.rpow_add hp]; simp
    _ ≤ (a * wt i j ^ (-r)) ^ t * s ^ (1-t) := by
      apply mul_le_mul
      · exact Real.rpow_le_rpow hp.le (entry_unweight hP ..) ht
      · exact Real.rpow_le_rpow hp.le ((entry_norm P i j).trans hN) (by linarith)
      · positivity
      · exact Real.rpow_nonneg (mul_nonneg ha (Real.rpow_nonneg (wt_pos ..).le _)) _
    _ = _ := by
      rw [Real.mul_rpow ha (Real.rpow_nonneg (wt_pos ..).le _), ← Real.rpow_mul (wt_pos ..).le, neg_mul]
      ring

lemma square_bound {r t a s : ℝ} (hr : 1 < r) (ht : 0 < t) (ht' : t < 1)
    (hq : 1 < r*t) (ha : 0 < a) (hs : 0 < s) {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : Decay r P a) (hN : ‖P‖ ≤ s) :
    Decay r (P * P) ((2 * (2:ℝ)^r * sigma (r*t)) * a^(1+t) * s^(1-t)) := by
  have hn := sum_bounds hq (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hs.le _))
    (interp ht.le ht'.le ha.le hs.le hP hN)
  have hh := decay_mul_sums (by linarith : 0 ≤ r) hP hP ha.le ha.le hn.1 hn.2
  intro i j
  refine (hh i j).trans_eq ?_
  rw [Real.rpow_add ha, Real.rpow_one]
  ring

private theorem tail_weight_nonneg {n : ℕ} (r : ℝ) (i j : Fin n) : 0 ≤ wt i j ^ r :=
  Real.rpow_nonneg (by unfold wt; positivity) _

theorem decay_one {n : ℕ} (r : ℝ) : Decay r (1 : Matrix (Fin n) (Fin n) ℂ) 1 := by
  intro i j
  by_cases h : i = j
  · subst j
    simp [wt]
  · simp [h]

private theorem tail_add {n : ℕ} {r a c : ℝ} {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hX : Decay r X a) (hY : Decay r Y c) : Decay r (X + Y) (a + c) := by
  intro i j
  calc
    ‖(X + Y) i j‖ * wt i j ^ r ≤ (‖X i j‖ + ‖Y i j‖) * wt i j ^ r :=
      mul_le_mul_of_nonneg_right (norm_add_le _ _) (tail_weight_nonneg _ _ _)
    _ = ‖X i j‖ * wt i j ^ r + ‖Y i j‖ * wt i j ^ r := add_mul _ _ _
    _ ≤ _ := add_le_add (hX i j) (hY i j)

private theorem tail_geometric_identity {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (hn : ‖B‖ < 1) (m : ℕ) :
    (1 - B)⁻¹ = (∑ j ∈ Finset.range m, B ^ j) + B ^ m * (1 - B)⁻¹ := by
  have hu : IsUnit (1 - B) := (Units.oneSub B hn).isUnit
  have hi := Matrix.mul_nonsing_inv (1 - B) ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  rw [sub_mul, one_mul] at hi
  have hstep : (1 - B)⁻¹ = 1 + B * (1 - B)⁻¹ := sub_eq_iff_eq_add.mp hi
  induction m with
  | zero => simp
  | succ k ih =>
    have he := congrArg (fun Z => B ^ k * Z) hstep
    simp only [mul_add, mul_one, ← mul_assoc, ← pow_succ] at he
    rw [Finset.sum_range_succ, add_assoc, ← he]
    exact ih

theorem tail {n : ℕ} {r K d₀ a : ℝ} {B : Matrix (Fin n) (Fin n) ℂ} {m : ℕ}
    (hmul : ∀ {X Y : Matrix (Fin n) (Fin n) ℂ} {u v : ℝ},
      0 ≤ u → 0 ≤ v → Decay r X u → Decay r Y v → Decay r (X * Y) (K * u * v))
    (hB : Decay r B d₀) (hK : 1 ≤ K) (hd : 1 ≤ d₀) (hn : ‖B‖ < 1)
    (hQ : Decay r (B ^ m) a) (ha : 0 ≤ a) (hsmall : K * a ≤ 1 / 2) :
    Decay r (1 - B)⁻¹ (2 * ∑ j ∈ Finset.range m, (K * d₀) ^ j) := by
  classical
  have hd0 : 0 ≤ d₀ := le_trans zero_le_one hd
  have hD : 0 ≤ K * d₀ := mul_nonneg (le_trans zero_le_one hK) hd0
  have hp (j : ℕ) : Decay r (B ^ j) ((K * d₀) ^ j) := by
    induction j with
    | zero => simpa only [pow_zero] using decay_one (n := n) r
    | succ k ih =>
      have hnext := hmul (pow_nonneg hD k) hd0 ih hB
      rw [pow_succ, pow_succ]
      convert hnext using 1; ring
  have hs (j : ℕ) : Decay r (∑ t ∈ Finset.range j, B ^ t)
      (∑ t ∈ Finset.range j, (K * d₀) ^ t) := by
    induction j with
    | zero => intro i l; simp
    | succ k ih => simpa only [Finset.sum_range_succ] using tail_add ih (hp k)
  intro i l
  let R := (1 - B)⁻¹
  let f (z : Fin n × Fin n) : ℝ := ‖R z.1 z.2‖ * wt z.1 z.2 ^ r
  have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(i, l), Finset.mem_univ _⟩
  obtain ⟨z, _, hmax⟩ := Finset.exists_max_image Finset.univ f hne
  have hR : Decay r R (f z) := fun j k => hmax (j, k) (Finset.mem_univ _)
  have hM : 0 ≤ f z := mul_nonneg (norm_nonneg _) (tail_weight_nonneg _ _ _)
  have hbound := tail_add (hs m) (hmul ha hM hQ hR)
  change Decay r ((∑ t ∈ Finset.range m, B ^ t) + B ^ m * (1 - B)⁻¹) _ at hbound
  rw [← tail_geometric_identity B hn m] at hbound
  have hf : f z ≤ (∑ t ∈ Finset.range m, (K * d₀) ^ t) + K * a * f z :=
    hbound z.1 z.2
  have hh := mul_le_mul_of_nonneg_right hsmall hM
  apply (hR i l).trans
  linarith

open Filter Topology

theorem scalar_dyadic {t H K b d : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hH : 1 ≤ H) (hK : 1 ≤ K) (hb : 0 < b) (hb1 : b < 1) (hd : 0 < d) :
    ∃ (k : ℕ) (u : ℕ → ℝ), u 0 = d ∧ (∀ j, 0 < u j) ∧
      (∀ j, H * (u j) ^ (1 + t) * (b ^ (2 ^ j : ℕ)) ^ (1 - t) ≤ u (j + 1)) ∧
      K * u k ≤ 1 / 2 := by
  let β := -Real.log b
  let L := Real.log H / t
  let X := Real.log d + L + β
  let w (j : ℕ) := X * (1 + t) ^ j - L - β * (2 : ℝ) ^ j
  have hβ : 0 < β := neg_pos.mpr (Real.log_neg hb hb1)
  have hL : 0 ≤ L := div_nonneg (Real.log_nonneg hH) ht.le
  have hHpos := lt_of_lt_of_le zero_lt_one hH
  have hKpos := lt_of_lt_of_le zero_lt_one hK
  have hLmul : L * t = Real.log H := div_mul_cancel₀ _ ht.ne'
  have hHexp : H = Real.exp (L * t) := by rw [hLmul, Real.exp_log hHpos]
  have hbpow (j : ℕ) : b ^ (2 ^ j : ℕ) = Real.exp (-(β * (2 : ℝ) ^ j)) := by
    calc
      _ = Real.exp (Real.log b) ^ (2 ^ j : ℕ) := by rw [Real.exp_log hb]
      _ = Real.exp (((2 ^ j : ℕ) : ℝ) * Real.log b) := (Real.exp_nat_mul _ _).symm
      _ = _ := by congr 1; push_cast; dsimp [β]; ring
  have hrec (j : ℕ) : H * (Real.exp (w j)) ^ (1 + t) * (b ^ (2 ^ j : ℕ)) ^ (1 - t) =
      Real.exp (w (j + 1)) := by
    calc
      _ = Real.exp (L * t) * Real.exp (w j * (1 + t)) *
          Real.exp ((-(β * (2 : ℝ) ^ j)) * (1 - t)) := by
        rw [← hHexp, Real.exp_mul (w j), Real.exp_mul (-(β * (2 : ℝ) ^ j)), ← hbpow]
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        simp only [w, pow_succ]
        ring
  have hratio : Tendsto (fun j : ℕ => X * ((1 + t) / 2) ^ j) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 + t) / 2 by linarith)
      (show (1 + t) / 2 < 1 by linarith)
    simpa only [mul_zero] using h.const_mul X
  have hevent : ∀ᶠ j : ℕ in atTop, X * ((1 + t) / 2) ^ j < β / 2 :=
    hratio.eventually_lt_const (by linarith)
  have hlarge : ∀ᶠ j : ℕ in atTop, 2 * Real.log (2 * K) / β ≤ (2 : ℝ) ^ j :=
    (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))) _
  obtain ⟨k, hk, hk'⟩ := (hevent.and hlarge).exists
  have hk2 : X * (1 + t) ^ k ≤ (β / 2) * (2 : ℝ) ^ k := by
    calc
      _ = (X * ((1 + t) / 2) ^ k) * (2 : ℝ) ^ k := by rw [div_pow]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hk.le (by positivity)
  have hk3 := (div_le_iff₀ hβ).mp hk'
  have hw : w k ≤ -Real.log (2 * K) := by dsimp [w]; linarith
  refine ⟨k, fun j => Real.exp (w j), ?_, fun _ => Real.exp_pos _, fun j => (hrec j).le, ?_⟩
  · have h0 : w 0 = Real.log d := by simp [w, X]; ring
    exact (congrArg Real.exp h0).trans (Real.exp_log hd)
  · calc
      _ ≤ K * Real.exp (-Real.log (2 * K)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw) hKpos.le
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

lemma of_entry_bound {r C : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i j, ‖A i j‖ ≤ C * wt i j ^ (-r)) : Decay r A C := by
  intro i j
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (wt_pos i j) r)).mp
  simpa only [Real.rpow_neg (wt_pos i j).le, div_eq_mul_inv] using h i j

lemma decay_sub_one {r C : ℝ} {A : Matrix (Fin n) (Fin n) ℂ} (h : Decay r A C) :
    Decay r (1 - A) (1 + C) := by
  intro i j
  calc
    _ ≤ (‖(1 : Matrix (Fin n) (Fin n) ℂ) i j‖ + ‖A i j‖) * wt i j ^ r :=
      mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.rpow_nonneg (wt_pos ..).le _)
    _ ≤ _ := by rw [add_mul]; exact add_le_add (decay_one r i j) (h i j)

theorem uniform_inverse (r C b : ℝ) (hr : 1 < r) (hC : 0 < C) (hb : b < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      Decay r A C → ‖1 - A‖ ≤ b → Decay r A⁻¹ c := by
  let t := (r+1)/(2*r)
  have hr0 : 0 < r := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t < 1 := by dsimp [t]; apply (div_lt_iff₀ (by positivity)).2; linarith
  have hq : 1 < r*t := by
    have he : r*t = (r+1)/2 := by dsimp [t]; field_simp
    rw [he]; linarith
  let H := max 1 (2 * (2:ℝ)^r * sigma (r*t))
  let v := max b (1/2 : ℝ)
  let d := 1 + C
  have hv : 0 < v := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_right ..)
  have hv' : v < 1 := max_lt hb (by norm_num)
  have hK : 1 ≤ prodConst r := le_max_left ..
  have hd : 1 ≤ d := by dsimp [d]; linarith
  obtain ⟨k, u, hu, hpos, hstep, hsmall⟩ :=
    scalar_dyadic (t := t) (H := H) (K := prodConst r) (b := v) (d := d)
      ht ht' (le_max_left ..) hK hv hv' (zero_lt_one.trans_le hd)
  let S : ℝ := ∑ j ∈ Finset.range (2^k), (prodConst r * d)^j
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ =>
    pow_nonneg (mul_nonneg (zero_le_one.trans hK) (zero_le_one.trans hd)) _
  refine ⟨1 + 2*S, by linarith, ?_⟩
  intro n A hA hn
  let B := 1 - A
  have hB : Decay r B d := decay_sub_one hA
  have hN : ‖B‖ ≤ v := hn.trans (le_max_left ..)
  have hpow (j : ℕ) : Decay r (B^(2^j : ℕ)) (u j) := by
    induction j with
    | zero => simpa [hu] using hB
    | succ j ih =>
      have hn' : ‖B^(2^j : ℕ)‖ ≤ v^(2^j : ℕ) :=
        (norm_pow_le' B (pow_pos (by decide : 0 < (2:ℕ)) j)).trans
          (pow_le_pow_left₀ (norm_nonneg _) hN _)
      have hh := square_bound hr ht ht' hq (hpos j) (pow_pos hv (2^j : ℕ)) ih hn'
      rw [pow_succ (2 : ℕ), pow_mul, pow_two]
      intro i l
      refine (hh i l).trans (le_trans ?_ (hstep j))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (hpos j).le _))
        (Real.rpow_nonneg (pow_pos hv _).le _)
  have hi := tail (fun ha hc hx hy => coarse hr ha hc hx hy) hB hK hd
    (hN.trans_lt hv') (hpow k) (hpos k).le hsmall
  have hid : 1 - B = A := by dsimp [B]; abel
  rw [hid] at hi
  intro i j
  exact (hi i j).trans (by change 2*S ≤ 1+2*S; linarith)

end
end MO282720

theorem OMA.solution : type_of% @OMA.S_mo_282720.main := by
  intro r C b hr hC hb
  obtain ⟨c, hc, h⟩ := MO282720.uniform_inverse r C b hr hC hb
  refine ⟨c, hc, ?_⟩
  intro n A hA hn
  exact MO282720.entry_unweight (h n A (MO282720.of_entry_bound hA) hn)
