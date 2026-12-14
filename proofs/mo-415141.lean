import OMAStatements.S_mo_415141
open OMA.S_mo_415141
open Filter PowerSeries
open scoped BigOperators Topology

namespace OMA415141

private noncomputable def q (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ k

private noncomputable def mass (n k : ℕ) (x : ℝ) : ℝ :=
  (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)

private lemma term_eq (n k : ℕ) : term n k = mass n k (q k) := rfl

private lemma coeff_eq (n k : ℕ) (h : k ≤ n) : coeff n (summand k) = term n k := by
  unfold summand term
  rw [coeff_C_mul, coeff_X_pow_mul', if_pos h, coeff_rescale]
  change ((2 : ℝ)⁻¹ ^ k) ^ k *
    ((1 - (2 : ℝ)⁻¹ ^ k) ^ (n - k) *
      coeff (n - k) (PowerSeries.mk fun j => ((k + j).choose k : ℝ))) = _
  rw [coeff_mk, Nat.add_sub_of_le h]
  ring

private lemma coefficient_eq (n : ℕ) :
    coefficient n = ∑ k ∈ Finset.Icc 1 n, term n k := by
  unfold coefficient
  exact Finset.sum_congr rfl fun k hk => coeff_eq n k (Finset.mem_Icc.mp hk).2

private lemma q_pos (k : ℕ) : 0 < q k := by unfold q; positivity

private lemma q_succ (k : ℕ) : q (k + 1) = q k / 2 := by
  simp [q, pow_succ, div_eq_mul_inv]

private lemma q_antitone {i j : ℕ} (h : i ≤ j) : q j ≤ q i := by
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private lemma q_half {k : ℕ} (h : 1 ≤ k) : q k ≤ 1 / 2 := by
  have H := q_antitone h
  norm_num [q] at H ⊢
  exact H

private lemma q_mul_pow (k : ℕ) : q k * (2 : ℝ) ^ k = 1 := by
  rw [q, ← mul_pow]
  norm_num

private lemma mass_nonneg (n k : ℕ) {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    0 ≤ mass n k x := by
  unfold mass
  have : 0 ≤ 1 - x := sub_nonneg.mpr h₁
  positivity

private lemma term_nonneg (n k : ℕ) (h : 1 ≤ k) : 0 ≤ term n k := by
  rw [term_eq]
  exact mass_nonneg n k (q_pos k).le (by linarith [q_half h])

private lemma term_pos (n k : ℕ) (h : 1 ≤ k) (hn : k ≤ n) : 0 < term n k := by
  rw [term_eq]
  unfold mass
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hn
  have hq := q_pos k
  have hx : 0 < 1 - q k := by linarith [q_half h]
  positivity

private lemma mass_succ (n k : ℕ) (x : ℝ) (h : k < n) :
    mass n (k + 1) x * ((k : ℝ) + 1) * (1 - x) =
      mass n k x * ((n : ℝ) - k) * x := by
  have hc := congrArg (fun z : ℕ => (z : ℝ)) (Nat.choose_succ_right_eq n k)
  push_cast at hc
  rw [Nat.cast_sub h.le] at hc
  have hs : n - k = (n - (k + 1)) + 1 := by omega
  unfold mass
  rw [hs, pow_succ x, pow_succ (1 - x)]
  calc
    _ = ((n.choose (k + 1) : ℝ) * ((k : ℝ) + 1)) *
        (x ^ k * (1 - x) ^ (n - (k + 1)) * (1 - x) * x) := by
      ring
    _ = _ := by rw [hc]; ring

private lemma cutoff_spec (n : ℕ) : cutoff n * 2 ^ cutoff n ≤ n := by
  exact Nat.findGreatest_spec (P := fun k => k * 2 ^ k ≤ n) (Nat.zero_le n) (by simp)

private lemma cutoff_upper (n : ℕ) : n < (cutoff n + 1) * 2 ^ (cutoff n + 1) := by
  by_cases h : cutoff n + 1 ≤ n
  · exact Nat.lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun k => k * 2 ^ k ≤ n)
      (Nat.lt_succ_self (cutoff n)) h)
  · have hh := Nat.mul_le_mul_left (cutoff n + 1) (Nat.one_le_two_pow (n := cutoff n + 1))
    simp only [Nat.mul_one] at hh
    omega

private lemma cutoff_tendsto : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b * 2 ^ b)] with n hn
  have hb := Nat.mul_le_mul_left b (Nat.one_le_two_pow (n := b))
  simp only [Nat.mul_one] at hb
  exact Nat.le_findGreatest (hb.trans hn) hn

private lemma cutoff_bounds (n : ℕ) :
    (cutoff n : ℝ) ≤ (n : ℝ) * q (cutoff n) ∧
      (n : ℝ) * q (cutoff n + 1) < (cutoff n : ℝ) + 1 := by
  have h₁ : (cutoff n : ℝ) * (2 : ℝ) ^ cutoff n ≤ n := by
    exact_mod_cast cutoff_spec n
  have h₂ : (n : ℝ) < ((cutoff n : ℝ) + 1) * (2 : ℝ) ^ (cutoff n + 1) := by
    exact_mod_cast cutoff_upper n
  constructor
  · simpa [mul_assoc, mul_comm ((2 : ℝ) ^ cutoff n), q_mul_pow] using
      mul_le_mul_of_nonneg_right h₁ (q_pos (cutoff n)).le
  · simpa [mul_assoc, mul_comm ((2 : ℝ) ^ (cutoff n + 1)), q_mul_pow] using
      mul_lt_mul_of_pos_right h₂ (q_pos (cutoff n + 1))

private noncomputable def δ (t : ℕ) : ℝ := 2 * Real.exp (-(t : ℝ) / 20)

private lemma delta_nonneg (t : ℕ) : 0 ≤ δ t := by unfold δ; positivity

private lemma delta_tendsto : Tendsto δ atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℕ => Real.exp (-(1 : ℝ) / 20) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))
  have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul h
  simp only [mul_zero] at hh
  convert hh using 1
  funext t
  unfold δ
  rw [← Real.exp_nat_mul]
  congr 2
  ring

private lemma mass_le_exp (n k : ℕ) {x y a b : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (h₁ : x ≤ Real.exp a * y) (h₂ : 1 - x ≤ Real.exp b * (1 - y)) :
    mass n k x ≤ Real.exp ((k : ℝ) * a + ((n - k : ℕ) : ℝ) * b) * mass n k y := by
  have hp := pow_le_pow_left₀ hx h₁ k
  have hr := pow_le_pow_left₀ (sub_nonneg.mpr hx₁) h₂ (n - k)
  unfold mass
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  rw [mul_pow] at hp hr
  have hc : (0 : ℝ) ≤ n.choose k := by positivity
  calc
    _ ≤ ((n.choose k : ℝ) * (Real.exp a ^ k * y ^ k)) *
        (Real.exp b ^ (n - k) * (1 - y) ^ (n - k)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp hc) hr
        (pow_nonneg (sub_nonneg.mpr hx₁) _) (mul_nonneg hc ((pow_nonneg hx k).trans hp))
    _ = _ := by ring

private lemma left_adjacent (n k : ℕ) (hk : 1 ≤ k) (hkt : k < cutoff n) :
    term n k ≤ δ (cutoff n) * term n (k + 1) := by
  let t := cutoff n
  let x := q (k + 1)
  have hn : k < n := hkt.trans_le (Nat.findGreatest_le n)
  have he : q k = 2 * x := by dsimp [x]; rw [q_succ]; ring
  have hx : 0 < x := q_pos _
  have hx₄ : x ≤ 1 / 4 := by
    change q (k + 1) ≤ 1 / 4
    rw [q_succ]
    linarith [q_half hk]
  have hnx : (t : ℝ) ≤ (n : ℝ) * x :=
    (cutoff_bounds n).1.trans (mul_le_mul_of_nonneg_left
      (q_antitone (show k + 1 ≤ t by omega)) (by positivity))
  have hk₁ : (k : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hkt
  have hkx : (k : ℝ) * x ≤ (t : ℝ) / 4 := by
    calc
      _ ≤ (k : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left hx₄ (by positivity)
      _ ≤ _ := by linarith
  have hd : (3 / 4 : ℝ) * t ≤ ((n : ℝ) - k) * x := by linarith
  have ha : q k ≤ Real.exp (7 / 10) * x := by
    rw [he]
    apply mul_le_mul_of_nonneg_right _ hx.le
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by linarith [Real.log_two_lt_d9])
  have hb : 1 - q k ≤ Real.exp (-x) * (1 - x) := by
    rw [he]
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x))
      (show 0 ≤ 1 - x by linarith)
    nlinarith [sq_nonneg x]
  have hp := mass_le_exp n k (q_pos k).le (show q k ≤ 1 by linarith [q_half hk]) ha hb
  have hm : 0 ≤ mass n k x := mass_nonneg _ _ hx.le (by linarith)
  have hm' : 0 ≤ mass n (k + 1) x := mass_nonneg _ _ hx.le (by linarith)
  have hrate : (k : ℝ) * (7 / 10) + ((n - k : ℕ) : ℝ) * (-x) ≤ -(t : ℝ) / 20 := by
    rw [Nat.cast_sub hn.le]
    linarith
  have ha' : ((k : ℝ) + 1) * (1 - x) ≤ 2 * (((n : ℝ) - k) * x) := by
    have := mul_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity) hx.le
    nlinarith
  have hD : 0 < ((n : ℝ) - k) * x := by
    have ht : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    linarith
  have hstep : mass n k x ≤ 2 * mass n (k + 1) x := by
    refine le_of_mul_le_mul_right ?_ hD
    calc
      _ = mass n (k + 1) x * (((k : ℝ) + 1) * (1 - x)) := by
        simpa only [mul_assoc] using (mass_succ n k x hn).symm
      _ ≤ mass n (k + 1) x * (2 * (((n : ℝ) - k) * x)) :=
        mul_le_mul_of_nonneg_left ha' hm'
      _ = _ := by ring
  rw [term_eq, term_eq]
  change mass n k (q k) ≤ δ t * mass n (k + 1) x
  calc
    _ ≤ _ := hp
    _ ≤ Real.exp (-(t : ℝ) / 20) * mass n k x :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hrate) hm
    _ ≤ Real.exp (-(t : ℝ) / 20) * (2 * mass n (k + 1) x) :=
      mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
    _ = _ := by unfold δ; ring

private lemma right_adjacent (n k : ℕ) (ht : 2 ≤ cutoff n) (hk : cutoff n + 1 ≤ k)
    (hn : k < n) : term n (k + 1) ≤ δ (cutoff n) * term n k := by
  let t := cutoff n
  let x := q k
  have hx : 0 < x := q_pos _
  have hx₈ : x ≤ 1 / 8 := by
    have hh := q_antitone (show 3 ≤ k by omega)
    norm_num [q] at hh
    simpa [x, q] using hh
  have hk₁ : (t : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hnx : (n : ℝ) * x ≤ (k : ℝ) :=
    ((mul_le_mul_of_nonneg_left (q_antitone hk) (show (0 : ℝ) ≤ n by positivity)).trans
      (cutoff_bounds n).2.le).trans hk₁
  have he : q (k + 1) = x / 2 := q_succ k
  have hlog : (1 / 2 : ℝ) ≤ Real.exp (-(13 / 20)) := by
    have h := Real.exp_le_exp.mpr
      (show -Real.log 2 ≤ -(13 / 20) by linarith [Real.log_two_gt_d9])
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    simpa [one_div] using h
  have ha : q (k + 1) ≤ Real.exp (-(13 / 20)) * x := by
    rw [he]
    have hh := mul_le_mul_of_nonneg_right hlog hx.le
    linarith
  have hb : 1 - q (k + 1) ≤ Real.exp (3 * x / 5) * (1 - x) := by
    rw [he]
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (3 * x / 5))
      (show 0 ≤ 1 - x by linarith)
    have hxx := mul_nonneg hx.le (show 0 ≤ 1 / 8 - x by linarith)
    nlinarith
  have hp := mass_le_exp n (k + 1) (q_pos _).le
    (show q (k + 1) ≤ 1 by rw [he]; linarith) ha hb
  have hm : 0 ≤ mass n k x := mass_nonneg _ _ hx.le (by linarith)
  have hm' : 0 ≤ mass n (k + 1) x := mass_nonneg _ _ hx.le (by linarith)
  have hnt : ((n - (k + 1) : ℕ) : ℝ) * x ≤ (k : ℝ) := by
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n (k + 1)) hx.le).trans hnx
  have hrate : ((k + 1 : ℕ) : ℝ) * (-(13 / 20)) +
      ((n - (k + 1) : ℕ) : ℝ) * (3 * x / 5) ≤ -(t : ℝ) / 20 := by
    push_cast
    linarith
  have ha' : ((n : ℝ) - k) * x ≤ 2 * (((k : ℝ) + 1) * (1 - x)) := by
    have h₁ := mul_nonneg (show (0 : ℝ) ≤ k by positivity) hx.le
    have h₂ := mul_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity) (show 0 ≤ 1 / 8 - x by linarith)
    nlinarith
  have hD : 0 < ((k : ℝ) + 1) * (1 - x) := by
    apply mul_pos (by positivity)
    linarith
  have hstep : mass n (k + 1) x ≤ 2 * mass n k x := by
    refine le_of_mul_le_mul_right ?_ hD
    calc
      _ = mass n k x * (((n : ℝ) - k) * x) := by
        simpa only [mul_assoc] using mass_succ n k x hn
      _ ≤ mass n k x * (2 * (((k : ℝ) + 1) * (1 - x))) :=
        mul_le_mul_of_nonneg_left ha' hm
      _ = _ := by ring
  rw [term_eq, term_eq]
  change mass n (k + 1) (q (k + 1)) ≤ δ t * mass n k x
  calc
    _ ≤ _ := hp
    _ ≤ Real.exp (-(t : ℝ) / 20) * mass n (k + 1) x :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hrate) hm'
    _ ≤ Real.exp (-(t : ℝ) / 20) * (2 * mass n k x) :=
      mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
    _ = _ := by unfold δ; ring

private noncomputable def pairMass (n : ℕ) : ℝ :=
  term n (cutoff n) + term n (cutoff n + 1)

private lemma coefficient_bounds (n : ℕ) (ht : 2 ≤ cutoff n) :
    0 < pairMass n ∧ pairMass n ≤ coefficient n ∧
      (1 - δ (cutoff n)) * coefficient n ≤ pairMass n := by
  let t := cutoff n
  let s := Finset.Icc 1 n
  let r := (s.erase t).erase (t + 1)
  let f := fun k : ℕ => if k < t then k + 1 else k - 1
  have hp : 2 ≤ 2 ^ t := by
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ t by omega)
  have hn : t + 1 ≤ n := by
    have hh := (Nat.mul_le_mul_left t hp).trans (cutoff_spec n)
    omega
  have hts : t ∈ s := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hts' : t + 1 ∈ s.erase t :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hn⟩⟩
  have har {k : ℕ} (hk : k ∈ r) : 1 ≤ k ∧ k ≤ n ∧ k ≠ t ∧ k ≠ t + 1 := by
    have hh := Finset.mem_erase.mp hk
    have hh' := Finset.mem_erase.mp hh.2
    exact ⟨(Finset.mem_Icc.mp hh'.2).1, (Finset.mem_Icc.mp hh'.2).2, hh'.1, hh.1⟩
  have hinj : Set.InjOn f (↑r : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨_, _, _, _⟩ := har ha
    obtain ⟨_, _, _, _⟩ := har hb
    dsimp [f] at hab
    split at hab <;> split at hab <;> omega
  have hsubset : r.image f ⊆ s := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨_, _, _, _⟩ := har hj
    apply Finset.mem_Icc.mpr
    dsimp [f]
    split <;> omega
  have hstep {k : ℕ} (hk : k ∈ r) : term n k ≤ δ t * term n (f k) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := har hk
    dsimp [f]
    split
    · exact left_adjacent n k h₁ ‹k < t›
    · have he : k - 1 + 1 = k := by omega
      have hh := right_adjacent n (k - 1) ht (by omega) (by omega)
      rwa [he] at hh
  have hnonneg : 0 ≤ ∑ k ∈ r, term n k :=
    Finset.sum_nonneg fun k hk => term_nonneg n k (har hk).1
  have hsum : ∑ k ∈ r, term n k ≤ δ t * coefficient n := by
    calc
      _ ≤ ∑ k ∈ r, δ t * term n (f k) := Finset.sum_le_sum fun k hk => hstep hk
      _ = δ t * ∑ k ∈ r.image f, term n k := by rw [Finset.mul_sum, Finset.sum_image hinj]
      _ ≤ δ t * coefficient n := by
        rw [coefficient_eq]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsubset
          (fun k hk _ => term_nonneg n k (Finset.mem_Icc.mp hk).1)) (delta_nonneg t)
  have hdecomp : (∑ k ∈ r, term n k) + pairMass n = coefficient n := by
    rw [coefficient_eq, ← Finset.sum_erase_add s (term n) hts,
      ← Finset.sum_erase_add (s.erase t) (term n) hts']
    unfold pairMass
    change _ + (term n t + term n (t + 1)) = (_ + term n (t + 1)) + term n t
    ring
  refine ⟨add_pos (term_pos n t (by omega) (by omega))
    (term_pos n (t + 1) (by omega) hn), ?_, ?_⟩
  · linarith
  · dsimp [t] at hsum
    linarith

end OMA415141

open OMA415141

theorem OMA.solution : type_of% @OMA.S_mo_415141.main := by
  change Tendsto (fun n => coefficient n / pairMass n) atTop (𝓝 1)
  have hd : Tendsto (fun n => δ (cutoff n)) atTop (𝓝 0) :=
    delta_tendsto.comp cutoff_tendsto
  have h₂ : ∀ᶠ n in atTop, 2 ≤ cutoff n := tendsto_atTop.mp cutoff_tendsto 2
  have h₁ : ∀ᶠ n in atTop, δ (cutoff n) < 1 :=
    hd.eventually_lt tendsto_const_nhds zero_lt_one
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hden := hconst.sub hd
  rw [sub_zero] at hden
  have hup := hconst.div hden one_ne_zero
  rw [div_one] at hup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hconst hup
  · filter_upwards [h₂] with n hn
    obtain ⟨hpos, hlo, _⟩ := coefficient_bounds n hn
    exact (one_le_div hpos).mpr hlo
  · filter_upwards [h₂, h₁] with n hn hd'
    obtain ⟨hp, _, hh⟩ := coefficient_bounds n hn
    exact (div_le_div_iff₀ hp (sub_pos.mpr hd')).mpr (by linarith)
