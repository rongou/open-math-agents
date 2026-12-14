import OMAStatements.S_wpc_smale_7_log_energy
import Mathlib

namespace OMA.WpcSmale7Proof

open scoped BigOperators
open OMA.S_wpc_smale_7_log_energy

noncomputable def stereo (u v : ℝ) : Space :=
  let d := 1 + u ^ 2 + v ^ 2
  !₂[(1 - u ^ 2 - v ^ 2) / d, (2 * u) / d, (2 * v) / d]

lemma stereo_norm (u v : ℝ) : ‖stereo u v‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hd : 0 < 1 + u ^ 2 + v ^ 2 := by positivity
  have hsum : (∑ i : Fin 3, ‖stereo u v i‖ ^ 2) = 1 := by
    simp [stereo, Fin.sum_univ_three]
    field_simp
    ring
  rw [hsum, Real.sqrt_one]

lemma stereo_dist_sq (u₁ v₁ u₂ v₂ : ℝ) :
    dist (stereo u₁ v₁) (stereo u₂ v₂) ^ 2 =
      4 * ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2) /
        ((1 + u₁ ^ 2 + v₁ ^ 2) * (1 + u₂ ^ 2 + v₂ ^ 2)) := by
  rw [EuclideanSpace.dist_sq_eq]
  have h1 : 0 < 1 + u₁ ^ 2 + v₁ ^ 2 := by positivity
  have h2 : 0 < 1 + u₂ ^ 2 + v₂ ^ 2 := by positivity
  simp [stereo, Fin.sum_univ_three, Real.dist_eq, sq_abs]
  field_simp
  ring

lemma stereo_injective {u₁ v₁ u₂ v₂ : ℝ} (h : (u₁, v₁) ≠ (u₂, v₂)) :
    stereo u₁ v₁ ≠ stereo u₂ v₂ := by
  intro heq
  have h0 : dist (stereo u₁ v₁) (stereo u₂ v₂) ^ 2 = 0 := by simp [heq]
  rw [stereo_dist_sq] at h0
  have h1 : 0 < 1 + u₁ ^ 2 + v₁ ^ 2 := by positivity
  have h2 : 0 < 1 + u₂ ^ 2 + v₂ ^ 2 := by positivity
  have hden_pos : 0 < (1 + u₁ ^ 2 + v₁ ^ 2) * (1 + u₂ ^ 2 + v₂ ^ 2) := mul_pos h1 h2
  have hnum : (u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2 = 0 := by
    rcases div_eq_zero_iff.mp h0 with hzero | hden
    · linarith
    · linarith
  have hu : u₁ = u₂ := by nlinarith
  have hv : v₁ = v₂ := by nlinarith
  exact h (Prod.ext hu hv)

noncomputable def rot (t : ℝ) (p : Space) : Space :=
  let c := (1 - t ^ 2) / (1 + t ^ 2)
  let s := (2 * t) / (1 + t ^ 2)
  !₂[c * p 0 - s * p 1, s * p 0 + c * p 1, p 2]

lemma rot_norm (t : ℝ) (p : Space) : ‖rot t p‖ = ‖p‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have ht : 0 < 1 + t ^ 2 := by positivity
  simp [rot, Fin.sum_univ_three]
  field_simp
  ring

lemma rot_dist (t : ℝ) (p q : Space) : dist (rot t p) (rot t q) = dist p q := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  have ht : 0 < 1 + t ^ 2 := by positivity
  simp [rot, Fin.sum_univ_three, Real.dist_eq, sq_abs]
  field_simp
  ring

lemma rot_diff_sq (t₁ t₂ : ℝ) (p : Space) :
    dist (rot t₁ p) (rot t₂ p) ^ 2 =
      ((p 0) ^ 2 + (p 1) ^ 2) *
        (4 * (t₁ - t₂) ^ 2 / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2))) := by
  rw [EuclideanSpace.dist_sq_eq]
  have h1 : 0 < 1 + t₁ ^ 2 := by positivity
  have h2 : 0 < 1 + t₂ ^ 2 := by positivity
  simp [rot, Fin.sum_univ_three, Real.dist_eq, sq_abs]
  field_simp
  ring

lemma stereo_inv (p : Space) (hp : ‖p‖ = 1) (h0 : 0 < 1 + p 0) :
    stereo (p 1 / (1 + p 0)) (p 2 / (1 + p 0)) = p := by
  have hnorm2 : (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 = 1 := by
    have := congrArg (· ^ 2) hp
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
    simpa [Fin.sum_univ_three] using this
  ext i
  fin_cases i <;> simp [stereo] <;> field_simp
  · nlinarith
  · rw [show (1 + p.ofLp 0) ^ 2 + p.ofLp 1 ^ 2 + p.ofLp 2 ^ 2 = 2 * (1 + p.ofLp 0) by linarith]
    ring
  · rw [show (1 + p.ofLp 0) ^ 2 + p.ofLp 1 ^ 2 + p.ofLp 2 ^ 2 = 2 * (1 + p.ofLp 0) by linarith]
    ring

lemma norm_eq_one_dist_le_two {p q : Space} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    dist p q ≤ 2 := by
  calc dist p q ≤ ‖p‖ + ‖q‖ := dist_le_norm_add_norm p q
    _ = 2 := by rw [hp, hq]; norm_num

lemma two_mul_logarithmicEnergy {N : ℕ} (c : Fin N → Space) :
    2 * logarithmicEnergy c =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, -Real.log (dist (c i) (c j)) := by
  unfold logarithmicEnergy
  have hsplit : ∀ i : Fin N,
      (∑ j ∈ Finset.univ.erase i, -Real.log (dist (c i) (c j))) =
      (∑ j ∈ Finset.univ.filter (fun j => i < j), -Real.log (dist (c i) (c j))) +
      (∑ j ∈ Finset.univ.filter (fun j => j < i), -Real.log (dist (c i) (c j))) := by
    intro i
    rw [← Finset.sum_union]
    · congr 1; ext j; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, and_true]; exact (ne_iff_lt_or_gt (a := j) (b := i)).trans or_comm
    · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact lt_asymm h1 h2
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => j < i), -Real.log (dist (c i) (c j))) =
      ∑ j : Fin N, ∑ i ∈ Finset.univ.filter (fun i => j < i), -Real.log (dist (c j) (c i)) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [dist_comm]
  rw [hswap]; ring

lemma logarithmicEnergy_update {N : ℕ} (c : Fin N → Space) (i : Fin N) (q : Space) :
    logarithmicEnergy (Function.update c i q) - logarithmicEnergy c =
      ∑ k ∈ Finset.univ.erase i, (-Real.log (dist q (c k)) - (-Real.log (dist (c i) (c k)))) := by
  have h2 := two_mul_logarithmicEnergy (Function.update c i q)
  have h1 := two_mul_logarithmicEnergy c
  have hdiff : 2 * (logarithmicEnergy (Function.update c i q) - logarithmicEnergy c) =
      2 * ∑ k ∈ Finset.univ.erase i, (-Real.log (dist q (c k)) - (-Real.log (dist (c i) (c k)))) := by
    rw [mul_sub, h2, h1, ← Finset.sum_sub_distrib]
    have hsplit : ∀ x : Fin N,
        (∑ y ∈ Finset.univ.erase x, -Real.log (dist (Function.update c i q x) (Function.update c i q y))) -
        (∑ y ∈ Finset.univ.erase x, -Real.log (dist (c x) (c y))) =
        if x = i then
          ∑ k ∈ Finset.univ.erase i, (-Real.log (dist q (c k)) - (-Real.log (dist (c i) (c k))))
        else
          (-Real.log (dist q (c x)) - (-Real.log (dist (c i) (c x)))) := by
      intro x
      by_cases hx : x = i
      · subst hx
        simp only [↓reduceIte, Function.update_self]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hki : k ≠ x := (Finset.mem_erase.mp hk).1
        simp [Function.update_of_ne hki]
      · simp only [hx, ↓reduceIte, Function.update_of_ne hx]
        have hi_mem : i ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨Ne.symm hx, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hi_mem]
        have hrest :
            (∑ y ∈ (Finset.univ.erase x).erase i, -Real.log (dist (c x) (Function.update c i q y))) =
            ∑ y ∈ (Finset.univ.erase x).erase i, -Real.log (dist (c x) (c y)) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hyi : y ≠ i := (Finset.mem_erase.mp hy).1
          simp [Function.update_of_ne hyi]
        rw [hrest]
        simp only [Function.update_self, dist_comm (c x) q, dist_comm (c x) (c i)]
        ring
    simp_rw [hsplit]
    rw [Finset.sum_ite, Finset.filter_eq', if_pos (Finset.mem_univ i), Finset.sum_singleton]
    have hfilt : Finset.univ.filter (fun x : Fin N => x ≠ i) = Finset.univ.erase i := by
      ext x; simp
    rw [hfilt]
    ring
  linarith

noncomputable def eqPt (N : ℕ) (m : Fin (2 * N)) : Space :=
  stereo ((m : ℝ) / (2 * N : ℝ)) 0

lemma eqPt_dist {N : ℕ} (hN : 0 < N) {m₁ m₂ : Fin (2 * N)} (hm : m₁ ≠ m₂) :
    (1 : ℝ) / (2 * N : ℝ) ≤ dist (eqPt N m₁) (eqPt N m₂) := by
  have hNpos : (0 : ℝ) < 2 * N := by positivity
  rw [← sq_le_sq₀ (by positivity) dist_nonneg, eqPt, eqPt, stereo_dist_sq]
  have ht1 : (0 : ℝ) ≤ (m₁ : ℝ) / (2 * N) := by positivity
  have ht1' : (m₁ : ℝ) / (2 * N) ≤ 1 := by
    rw [div_le_one hNpos]; exact_mod_cast (le_of_lt m₁.isLt)
  have ht2 : (0 : ℝ) ≤ (m₂ : ℝ) / (2 * N) := by positivity
  have ht2' : (m₂ : ℝ) / (2 * N) ≤ 1 := by
    rw [div_le_one hNpos]; exact_mod_cast (le_of_lt m₂.isLt)
  have hden_le : (1 + ((m₁ : ℝ) / (2 * N)) ^ 2 + 0 ^ 2) * (1 + ((m₂ : ℝ) / (2 * N)) ^ 2 + 0 ^ 2) ≤ 4 := by
    have a1 : 1 + ((m₁ : ℝ) / (2 * N)) ^ 2 + 0 ^ 2 ≤ 2 := by nlinarith
    have a2 : 1 + ((m₂ : ℝ) / (2 * N)) ^ 2 + 0 ^ 2 ≤ 2 := by nlinarith
    nlinarith
  have hdiff_ge : (1 : ℝ) / (2 * N) ≤ |(m₁ : ℝ) / (2 * N) - (m₂ : ℝ) / (2 * N)| := by
    rw [← sub_div, abs_div, abs_of_pos hNpos]
    gcongr
    have hne : (m₁ : ℤ) ≠ (m₂ : ℤ) := by
      intro h; exact hm (Fin.ext (by exact_mod_cast h))
    have hge1 : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
      have : (1 : ℤ) ≤ |(m₁ : ℤ) - (m₂ : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
      exact_mod_cast this
    exact hge1
  have hnum_ge : (1 / (2 * N : ℝ)) ^ 2 ≤ ((m₁ : ℝ) / (2 * N) - (m₂ : ℝ) / (2 * N)) ^ 2 + (0 - 0) ^ 2 := by
    have hsq : (1 / (2 * N : ℝ)) ^ 2 ≤ |(m₁ : ℝ) / (2 * N) - (m₂ : ℝ) / (2 * N)| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiff_ge 2
    rw [sq_abs] at hsq
    linarith
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
  calc (1 : ℝ) / (2 * N : ℝ) ^ 2 * ((1 + ((m₁ : ℝ) / (2 * N)) ^ 2 + 0 ^ 2) * (1 + ((m₂ : ℝ) / (2 * N)) ^ 2 + 0 ^ 2))
      ≤ (1 : ℝ) / (2 * N : ℝ) ^ 2 * 4 := by gcongr
    _ = 4 * (1 / (2 * N : ℝ)) ^ 2 := by ring
    _ ≤ 4 * (((m₁ : ℝ) / (2 * N) - (m₂ : ℝ) / (2 * N)) ^ 2 + (0 - 0) ^ 2) := by gcongr

lemma pow_two_ge_bound (N : ℕ) (hN : 2 ≤ N) :
    (256 : ℝ) * (N : ℝ) ^ 3 * (8 * (N : ℝ)) ^ N ≤ (2 : ℝ) ^ (8 * N ^ 2) := by
  have hnat : 256 * N ^ 3 * (8 * N) ^ N ≤ 2 ^ (8 * N ^ 2) := by
    have hN1 : N ≤ 2 ^ N := Nat.lt_pow_self (by norm_num) |>.le
    calc 256 * N ^ 3 * (8 * N) ^ N
        = 2 ^ 8 * N ^ 3 * (2 ^ 3 * N) ^ N := by norm_num
      _ ≤ 2 ^ 8 * (2 ^ N) ^ 3 * (2 ^ 3 * 2 ^ N) ^ N := by gcongr
      _ = 2 ^ (8 + 3 * N + (3 + N) * N) := by
          rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ (8 * N ^ 2) := by
          apply Nat.pow_le_pow_right (by norm_num)
          nlinarith
  exact_mod_cast hnat

lemma pow_two_coord_bound (N : ℕ) (hN : 2 ≤ N) :
    (128 : ℝ) * (N : ℝ) ^ 2 * (2 : ℝ) ^ (8 * N ^ 2) + 1 < (2 : ℝ) ^ (12 * N ^ 2) := by
  have hnat : 128 * N ^ 2 * 2 ^ (8 * N ^ 2) + 1 < 2 ^ (12 * N ^ 2) := by
    have h1 : 128 * N ^ 2 < 2 ^ (4 * N ^ 2) := by
      have hN1 : N ≤ 2 ^ N := Nat.lt_pow_self (by norm_num) |>.le
      calc 128 * N ^ 2 < 2 ^ 7 * (2 ^ N) ^ 2 + 2 ^ 7 := by nlinarith
        _ = 2 ^ 7 * 2 ^ (2 * N) + 2 ^ 7 := by rw [← pow_mul]; ring_nf
        _ ≤ 2 ^ 7 * 2 ^ (2 * N) + 2 ^ 7 * 2 ^ (2 * N) := by
            have : 1 ≤ 2 ^ (2 * N) := Nat.one_le_pow _ _ (by norm_num)
            nlinarith
        _ = 2 ^ (2 * N + 8) := by ring
        _ ≤ 2 ^ (4 * N ^ 2) := by
            apply Nat.pow_le_pow_right (by norm_num)
            nlinarith
    have hpow : 1 ≤ 2 ^ (8 * N ^ 2) := Nat.one_le_pow _ _ (by norm_num)
    calc 128 * N ^ 2 * 2 ^ (8 * N ^ 2) + 1
        ≤ (2 ^ (4 * N ^ 2) - 1) * 2 ^ (8 * N ^ 2) + 1 := by gcongr; omega
      _ = 2 ^ (4 * N ^ 2) * 2 ^ (8 * N ^ 2) - 2 ^ (8 * N ^ 2) + 1 := by
          rw [Nat.sub_mul, one_mul]
      _ < 2 ^ (4 * N ^ 2) * 2 ^ (8 * N ^ 2) := by
          have : 2 ≤ 2 ^ (8 * N ^ 2) := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ (8 * N ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
          have : 2 ^ (8 * N ^ 2) ≤ 2 ^ (4 * N ^ 2) * 2 ^ (8 * N ^ 2) :=
            Nat.le_mul_of_pos_left _ (Nat.pow_pos (by norm_num))
          omega
      _ = 2 ^ (12 * N ^ 2) := by rw [← pow_add]; ring_nf
  exact_mod_cast hnat

set_option maxHeartbeats 800000 in
lemma exists_good_coords (N : ℕ) (hN : 0 < N) :
    ∃ a b : Fin N → ℤ,
      (∀ i, |a i| < (2 : ℤ) ^ (12 * N ^ 2) ∧ |b i| < (2 : ℤ) ^ (12 * N ^ 2)) ∧
      let u : Fin N → ℝ := fun i => (a i : ℝ) / (2 : ℝ) ^ (8 * N ^ 2)
      let v : Fin N → ℝ := fun i => (b i : ℝ) / (2 : ℝ) ^ (8 * N ^ 2)
      let q : Fin N → Space := fun i => stereo (u i) (v i)
      IsConfiguration q ∧
      ∀ comparison : Fin N → Space, IsConfiguration comparison →
        logarithmicEnergy q ≤ logarithmicEnergy comparison + 2 * Real.log (N : ℝ) := by
  by_cases hN1 : N = 1
  · subst hN1
    refine ⟨fun _ => 0, fun _ => 0, fun _ => by norm_num, ?_, ?_⟩
    · refine ⟨fun i j _ => Fin.ext (by omega), fun i => stereo_norm _ _⟩
    · intro comp _
      have h0 : ∀ x : Fin 1 → Space, logarithmicEnergy x = 0 := by
        intro x; unfold logarithmicEnergy
        simp [Fin.eq_zero]
      simp [h0]
  · have hN2 : 2 ≤ N := by omega
    let S : Set ℝ := { E | ∃ c : Fin N → Space, IsConfiguration c ∧ logarithmicEnergy c = E }
    have hSne : S.Nonempty := by
      refine ⟨logarithmicEnergy (fun i : Fin N => stereo (i : ℝ) 0),
        fun i : Fin N => stereo (i : ℝ) 0, ⟨?_, fun i => stereo_norm _ _⟩, rfl⟩
      intro i j hij
      by_contra hne
      apply stereo_injective (u₁ := (i : ℝ)) (v₁ := 0) (u₂ := (j : ℝ)) (v₂ := 0) ?_ hij
      intro hpair
      have h1 : (i : ℝ) = (j : ℝ) := (Prod.ext_iff.mp hpair).1
      exact hne (Fin.ext (by exact_mod_cast h1))
    have hSbdd : BddBelow S := by
      refine ⟨- ((N : ℝ) ^ 2 * Real.log 2), ?_⟩
      rintro E ⟨c, hc, rfl⟩
      unfold logarithmicEnergy
      have hterm : ∀ i j : Fin N, i < j → -Real.log 2 ≤ -Real.log (dist (c i) (c j)) := by
        intro i j hij
        rw [neg_le_neg_iff]
        apply Real.log_le_log
        · exact dist_pos.mpr (fun h => absurd (hc.1 h) (ne_of_lt hij))
        · exact norm_eq_one_dist_le_two (hc.2 i) (hc.2 j)
      calc -((N : ℝ) ^ 2 * Real.log 2)
          ≤ ∑ _i : Fin N, ∑ _j ∈ Finset.univ.filter (fun j : Fin N => _i < j), (-Real.log 2) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            rw [← Finset.sum_mul]
            have hle : ∑ i : Fin N, ((Finset.univ.filter (fun j : Fin N => i < j)).card : ℝ) ≤ (N : ℝ) ^ 2 := by
              calc ∑ i : Fin N, ((Finset.univ.filter (fun j : Fin N => i < j)).card : ℝ)
                  ≤ ∑ _i : Fin N, (N : ℝ) := by
                    gcongr with i
                    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
                _ = (N : ℝ) ^ 2 := by simp [sq]
            have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            nlinarith
        _ ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), -Real.log (dist (c i) (c j)) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
            exact hterm i j (Finset.mem_filter.mp hj).2
    obtain ⟨E₀, ⟨c, hc, rfl⟩, hE₀⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right (sInf S) (by norm_num : (0 : ℝ) < 1 / 4))
    have hmin_dist : ∀ i j : Fin N, i ≠ j → 1 / (8 * (N : ℝ)) ^ N ≤ dist (c i) (c j) := by
      intro i j hij
      by_contra hlt
      push Not at hlt
      let B : Fin N → Finset (Fin (2 * N)) := fun k =>
        Finset.univ.filter (fun m => dist (eqPt N m) (c k) < 1 / (4 * (N : ℝ)))
      have hB_card : ∀ k : Fin N, (B k).card ≤ 1 := by
        intro k
        rw [Finset.card_le_one]
        intro m₁ hm₁ m₂ hm₂
        by_contra hne
        have d1 := (Finset.mem_filter.mp hm₁).2
        have d2 := (Finset.mem_filter.mp hm₂).2
        have d12 := eqPt_dist hN hne
        have tri : dist (eqPt N m₁) (eqPt N m₂) ≤ dist (eqPt N m₁) (c k) + dist (eqPt N m₂) (c k) :=
          dist_triangle_right _ _ _
        have hhalf : (1 : ℝ) / (4 * (N : ℝ)) + 1 / (4 * (N : ℝ)) = 1 / (2 * (N : ℝ)) := by ring
        linarith
      have hU_card : ((Finset.univ.erase i).biUnion B).card < (Finset.univ : Finset (Fin (2 * N))).card := by
        calc ((Finset.univ.erase i).biUnion B).card
            ≤ ∑ k ∈ Finset.univ.erase i, (B k).card := Finset.card_biUnion_le
          _ ≤ ∑ _k ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun k _ => hB_card k
          _ = (Finset.univ.erase i).card := by simp
          _ = N - 1 := by simp [Finset.card_erase_of_mem]
          _ < 2 * N := by omega
          _ = (Finset.univ : Finset (Fin (2 * N))).card := by simp
      obtain ⟨m, _, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hU_card
      have hm_dist : ∀ k : Fin N, k ≠ i → 1 / (4 * (N : ℝ)) ≤ dist (eqPt N m) (c k) := by
        intro k hki
        by_contra hbad
        push Not at hbad
        exact hm_not (Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩)
      let c' := Function.update c i (eqPt N m)
      have hc' : IsConfiguration c' := by
        refine ⟨?_, ?_⟩
        · intro x y hxy
          by_cases hx : x = i <;> by_cases hy : y = i
          · exact hx.trans hy.symm
          · subst hx
            have h1 : 1 / (4 * (N : ℝ)) ≤ dist (eqPt N m) (c y) := hm_dist y hy
            simp [c', Function.update_of_ne hy] at hxy
            rw [hxy, dist_self] at h1
            have : (0 : ℝ) < 1 / (4 * (N : ℝ)) := by positivity
            linarith
          · subst hy
            have h1 : 1 / (4 * (N : ℝ)) ≤ dist (eqPt N m) (c x) := hm_dist x hx
            simp [c', Function.update_of_ne hx] at hxy
            rw [← hxy, dist_self] at h1
            have : (0 : ℝ) < 1 / (4 * (N : ℝ)) := by positivity
            linarith
          · simp [c', Function.update_of_ne hx, Function.update_of_ne hy] at hxy
            exact hc.1 hxy
        · intro x
          by_cases hx : x = i
          · subst hx; simp [c', eqPt, stereo_norm]
          · simp [c', Function.update_of_ne hx, hc.2 x]
      have hdiff_lt : logarithmicEnergy c' - logarithmicEnergy c < -1 := by
        rw [logarithmicEnergy_update]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hj_mem]
        have hj_term : -Real.log (dist (eqPt N m) (c j)) - (-Real.log (dist (c i) (c j))) <
            Real.log (4 * (N : ℝ) / (8 * (N : ℝ)) ^ N) := by
          have hd1 : 0 < dist (c i) (c j) := dist_pos.mpr (fun h => hij (hc.1 h))
          have hd2 : 1 / (4 * (N : ℝ)) ≤ dist (eqPt N m) (c j) := hm_dist j hij.symm
          have hlog1 : Real.log (dist (c i) (c j)) < Real.log (1 / (8 * (N : ℝ)) ^ N) :=
            Real.log_lt_log hd1 hlt
          have hlog2 : Real.log (1 / (4 * (N : ℝ))) ≤ Real.log (dist (eqPt N m) (c j)) :=
            Real.log_le_log (by positivity) hd2
          have hlogeq : Real.log (1 / (8 * (N : ℝ)) ^ N) - Real.log (1 / (4 * (N : ℝ))) =
              Real.log (4 * (N : ℝ) / (8 * (N : ℝ)) ^ N) := by
            rw [← Real.log_div (by positivity) (by positivity)]
            congr 1; field_simp
          linarith
        have hk_term : ∀ k ∈ (Finset.univ.erase i).erase j,
            -Real.log (dist (eqPt N m) (c k)) - (-Real.log (dist (c i) (c k))) ≤ Real.log (8 * (N : ℝ)) := by
          intro k hk
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hd1 : 0 < dist (c i) (c k) := dist_pos.mpr (fun h => hki.symm (hc.1 h))
          have hd1_le : dist (c i) (c k) ≤ 2 := norm_eq_one_dist_le_two (hc.2 i) (hc.2 k)
          have hd2 : 1 / (4 * (N : ℝ)) ≤ dist (eqPt N m) (c k) := hm_dist k hki
          have hlog1 : Real.log (dist (c i) (c k)) ≤ Real.log 2 := Real.log_le_log hd1 hd1_le
          have hlog2 : Real.log (1 / (4 * (N : ℝ))) ≤ Real.log (dist (eqPt N m) (c k)) :=
            Real.log_le_log (by positivity) hd2
          have hlogeq : Real.log 2 - Real.log (1 / (4 * (N : ℝ))) = Real.log (8 * (N : ℝ)) := by
            rw [← Real.log_div (by norm_num) (by positivity)]
            congr 1; field_simp; ring
          linarith
        have hsum_k : ∑ k ∈ (Finset.univ.erase i).erase j,
            (-Real.log (dist (eqPt N m) (c k)) - (-Real.log (dist (c i) (c k)))) ≤
            ((N - 2 : ℕ) : ℝ) * Real.log (8 * (N : ℝ)) := by
          calc ∑ k ∈ (Finset.univ.erase i).erase j,
                (-Real.log (dist (eqPt N m) (c k)) - (-Real.log (dist (c i) (c k))))
              ≤ ∑ _k ∈ (Finset.univ.erase i).erase j, Real.log (8 * (N : ℝ)) :=
                Finset.sum_le_sum hk_term
            _ = (((Finset.univ.erase i).erase j).card : ℝ) * Real.log (8 * (N : ℝ)) := by simp
            _ = ((N - 2 : ℕ) : ℝ) * Real.log (8 * (N : ℝ)) := by
                congr 2
                rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
                  Finset.card_fin]
                omega
        have hN_cast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
          rw [Nat.cast_sub hN2]; norm_num
        have hcomb : Real.log (4 * (N : ℝ) / (8 * (N : ℝ)) ^ N) +
            ((N - 2 : ℕ) : ℝ) * Real.log (8 * (N : ℝ)) < -1 := by
          rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
          have hpow_eq : (4 * (N : ℝ) / (8 * (N : ℝ)) ^ N) * (8 * (N : ℝ)) ^ (N - 2) =
              1 / (16 * (N : ℝ)) := by
            have hNpos : (0 : ℝ) < N := by positivity
            have hpow_split : (8 * (N : ℝ)) ^ N = (8 * (N : ℝ)) ^ (N - 2) * (8 * (N : ℝ)) ^ 2 := by
              rw [← pow_add, Nat.sub_add_cancel hN2]
            rw [hpow_split]
            field_simp
            ring
          rw [hpow_eq, Real.log_div (by norm_num) (by positivity), Real.log_one, zero_sub]
          have hexp : Real.exp 1 < 16 * (N : ℝ) := by
            have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
            have h2 : (3 : ℝ) ≤ 16 * (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ 16 * N)
            linarith
          have hlog_gt : 1 < Real.log (16 * (N : ℝ)) := by
            rw [← Real.log_exp 1]
            exact Real.log_lt_log (Real.exp_pos 1) hexp
          linarith
        linarith
      have hinf_le : sInf S ≤ logarithmicEnergy c' := csInf_le hSbdd ⟨c', hc', rfl⟩
      linarith
    -- Now rotate c away from !₂[-1, 0, 0]
    have hex_rot : ∃ m : Fin (2 * N), ∀ i : Fin N,
        1 / (128 * (N : ℝ) ^ 2) ≤ 1 + (rot ((m : ℝ) / (2 * N : ℝ)) (c i)) 0 := by
      let bad : Fin N → Finset (Fin (2 * N)) := fun i =>
        Finset.univ.filter (fun m => 1 + (rot ((m : ℝ) / (2 * N : ℝ)) (c i)) 0 < 1 / (128 * (N : ℝ) ^ 2))
      have hbad_card : ∀ i : Fin N, (bad i).card ≤ 1 := by
        intro i
        rw [Finset.card_le_one]
        intro m₁ hm₁ m₂ hm₂
        by_contra hne
        have hb1 := (Finset.mem_filter.mp hm₁).2
        have hb2 := (Finset.mem_filter.mp hm₂).2
        have hr2 : (1 : ℝ) / 2 ≤ (c i 0) ^ 2 + (c i 1) ^ 2 := by
          by_contra hr2_lt
          push Not at hr2_lt
          have h0_bound : |(rot ((m₁ : ℝ) / (2 * N : ℝ)) (c i)) 0| ^ 2 ≤ (c i 0) ^ 2 + (c i 1) ^ 2 := by
            have ht : (0 : ℝ) < 1 + ((m₁ : ℝ) / (2 * N : ℝ)) ^ 2 := by positivity
            have hsq : ((rot ((m₁ : ℝ) / (2 * N : ℝ)) (c i)) 0) ^ 2 +
                ((rot ((m₁ : ℝ) / (2 * N : ℝ)) (c i)) 1) ^ 2 = (c i 0) ^ 2 + (c i 1) ^ 2 := by
              simp [rot]
              field_simp
              ring
            rw [sq_abs]
            nlinarith [sq_nonneg ((rot ((m₁ : ℝ) / (2 * N : ℝ)) (c i)) 1)]
          have h0_lt : |(rot ((m₁ : ℝ) / (2 * N : ℝ)) (c i)) 0| < 3 / 4 := by
            nlinarith [abs_nonneg ((rot ((m₁ : ℝ) / (2 * N : ℝ)) (c i)) 0)]
          have h1_ge : 1 / 4 < 1 + (rot ((m₁ : ℝ) / (2 * N : ℝ)) (c i)) 0 := by
            linarith [neg_abs_le ((rot ((m₁ : ℝ) / (2 * N : ℝ)) (c i)) 0)]
          have hsmall : 1 / (128 * (N : ℝ) ^ 2) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (4 : ℝ) ≤ 128 * (N : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 4 ≤ 128 * N ^ 2)
            linarith
          linarith
        have hdist_south : ∀ m : Fin (2 * N),
            1 + (rot ((m : ℝ) / (2 * N : ℝ)) (c i)) 0 < 1 / (128 * (N : ℝ) ^ 2) →
            dist (rot ((m : ℝ) / (2 * N : ℝ)) (c i)) !₂[-1, 0, 0] < 1 / (8 * (N : ℝ)) := by
          intro m hm
          let q := rot ((m : ℝ) / (2 * N : ℝ)) (c i)
          have hq_norm : ‖q‖ = 1 := by rw [rot_norm, hc.2 i]
          have hq2 : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 = 1 := by
            have := congrArg (· ^ 2) hq_norm
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
            simpa [Fin.sum_univ_three] using this
          have hdsq : dist q !₂[-1, 0, 0] ^ 2 = 2 * (1 + q 0) := by
            rw [EuclideanSpace.dist_sq_eq]
            simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]
            linarith
          rw [← sq_lt_sq₀ dist_nonneg (by positivity), hdsq, div_pow, one_pow]
          have h2eq : (1 : ℝ) / (8 * (N : ℝ)) ^ 2 = 2 * (1 / (128 * (N : ℝ) ^ 2)) := by ring
          linarith
        have hd1 := hdist_south m₁ hb1
        have hd2 := hdist_south m₂ hb2
        have htri : dist (rot ((m₁ : ℝ) / (2 * N : ℝ)) (c i)) (rot ((m₂ : ℝ) / (2 * N : ℝ)) (c i)) <
            1 / (4 * (N : ℝ)) := by
          calc dist (rot ((m₁ : ℝ) / (2 * N : ℝ)) (c i)) (rot ((m₂ : ℝ) / (2 * N : ℝ)) (c i))
              ≤ dist (rot ((m₁ : ℝ) / (2 * N : ℝ)) (c i)) !₂[-1, 0, 0] +
                dist (rot ((m₂ : ℝ) / (2 * N : ℝ)) (c i)) !₂[-1, 0, 0] := dist_triangle_right _ _ _
            _ < 1 / (8 * (N : ℝ)) + 1 / (8 * (N : ℝ)) := add_lt_add hd1 hd2
            _ = 1 / (4 * (N : ℝ)) := by ring
        have hrot_ge : (1 / (4 * (N : ℝ))) ^ 2 ≤
            dist (rot ((m₁ : ℝ) / (2 * N : ℝ)) (c i)) (rot ((m₂ : ℝ) / (2 * N : ℝ)) (c i)) ^ 2 := by
          rw [rot_diff_sq]
          have hNpos : (0 : ℝ) < 2 * N := by positivity
          have ht1' : ((m₁ : ℝ) / (2 * N)) ^ 2 ≤ 1 := by
            have : (m₁ : ℝ) / (2 * N) ≤ 1 := by rw [div_le_one hNpos]; exact_mod_cast (le_of_lt m₁.isLt)
            nlinarith [show 0 ≤ (m₁ : ℝ) / (2 * N) by positivity]
          have ht2' : ((m₂ : ℝ) / (2 * N)) ^ 2 ≤ 1 := by
            have : (m₂ : ℝ) / (2 * N) ≤ 1 := by rw [div_le_one hNpos]; exact_mod_cast (le_of_lt m₂.isLt)
            nlinarith [show 0 ≤ (m₂ : ℝ) / (2 * N) by positivity]
          have hdiff_ge : (1 : ℝ) / (2 * N) ^ 2 ≤ ((m₁ : ℝ) / (2 * N) - (m₂ : ℝ) / (2 * N)) ^ 2 := by
            have hne' : (m₁ : ℤ) ≠ (m₂ : ℤ) := fun h => hne (Fin.ext (by exact_mod_cast h))
            have hge1 : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
              exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne')
            have hsq1 : (1 : ℝ) ≤ ((m₁ : ℝ) - (m₂ : ℝ)) ^ 2 := by
              have := pow_le_pow_left₀ (by norm_num) hge1 2; rwa [sq_abs, one_pow] at this
            rw [← sub_div, div_pow]
            exact div_le_div_of_nonneg_right hsq1 (by positivity)
          have hden_le : (1 + ((m₁ : ℝ) / (2 * N)) ^ 2) * (1 + ((m₂ : ℝ) / (2 * N)) ^ 2) ≤ 4 := by
            nlinarith
          have hfrac_ge : (1 : ℝ) / (2 * N) ^ 2 ≤
              4 * ((m₁ : ℝ) / (2 * N) - (m₂ : ℝ) / (2 * N)) ^ 2 /
                ((1 + ((m₁ : ℝ) / (2 * N)) ^ 2) * (1 + ((m₂ : ℝ) / (2 * N)) ^ 2)) := by
            rw [le_div_iff₀ (by positivity)]
            calc (1 : ℝ) / (2 * N) ^ 2 * ((1 + ((m₁ : ℝ) / (2 * N)) ^ 2) * (1 + ((m₂ : ℝ) / (2 * N)) ^ 2))
                ≤ (1 : ℝ) / (2 * N) ^ 2 * 4 := by gcongr
              _ ≤ 4 * ((m₁ : ℝ) / (2 * N) - (m₂ : ℝ) / (2 * N)) ^ 2 := by linarith
          calc (1 / (4 * (N : ℝ))) ^ 2
              = (1 / 2) * ((1 : ℝ) / (2 * N) ^ 2 / 2) := by ring
            _ ≤ (1 / 2) * ((1 : ℝ) / (2 * N) ^ 2) := by
                have : (0 : ℝ) ≤ 1 / (2 * N) ^ 2 := by positivity
                linarith
            _ ≤ (1 / 2) * (4 * ((m₁ : ℝ) / (2 * N) - (m₂ : ℝ) / (2 * N)) ^ 2 /
                ((1 + ((m₁ : ℝ) / (2 * N)) ^ 2) * (1 + ((m₂ : ℝ) / (2 * N)) ^ 2))) := by gcongr
            _ ≤ ((c i 0) ^ 2 + (c i 1) ^ 2) *
                (4 * ((m₁ : ℝ) / (2 * N) - (m₂ : ℝ) / (2 * N)) ^ 2 /
                ((1 + ((m₁ : ℝ) / (2 * N)) ^ 2) * (1 + ((m₂ : ℝ) / (2 * N)) ^ 2))) := by gcongr
        have hlt_sq : dist (rot ((m₁ : ℝ) / (2 * N : ℝ)) (c i)) (rot ((m₂ : ℝ) / (2 * N : ℝ)) (c i)) ^ 2 <
            (1 / (4 * (N : ℝ))) ^ 2 := by
          exact pow_lt_pow_left₀ htri dist_nonneg (by norm_num)
        linarith
      have hU_card : (Finset.univ.biUnion bad).card < (Finset.univ : Finset (Fin (2 * N))).card := by
        calc (Finset.univ.biUnion bad).card
            ≤ ∑ i : Fin N, (bad i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin N, 1 := Finset.sum_le_sum fun i _ => hbad_card i
          _ = N := by simp
          _ < 2 * N := by omega
          _ = (Finset.univ : Finset (Fin (2 * N))).card := by simp
      obtain ⟨m, _, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hU_card
      refine ⟨m, fun i => ?_⟩
      by_contra hbad
      push Not at hbad
      exact hm_not (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩)
    obtain ⟨m_rot, hm_rot⟩ := hex_rot
    let t_rot : ℝ := (m_rot : ℝ) / (2 * N : ℝ)
    let p : Fin N → Space := fun i => rot t_rot (c i)
    have hp_norm : ∀ i, ‖p i‖ = 1 := fun i => by dsimp [p]; rw [rot_norm, hc.2 i]
    have hp_dist : ∀ i j, i ≠ j → 1 / (8 * (N : ℝ)) ^ N ≤ dist (p i) (p j) := fun i j hij => by
      dsimp [p]; rw [rot_dist]; exact hmin_dist i j hij
    have hp_energy : logarithmicEnergy p = logarithmicEnergy c := by
      unfold logarithmicEnergy
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp [p]; rw [rot_dist]
    let u₀ : Fin N → ℝ := fun i => p i 1 / (1 + p i 0)
    let v₀ : Fin N → ℝ := fun i => p i 2 / (1 + p i 0)
    have hp_stereo : ∀ i, stereo (u₀ i) (v₀ i) = p i := fun i =>
      stereo_inv (p i) (hp_norm i) (lt_of_lt_of_le (by positivity) (hm_rot i))
    let K : ℕ := 8 * N ^ 2
    let a : Fin N → ℤ := fun i => ⌊u₀ i * (2 : ℝ) ^ K⌋
    let b : Fin N → ℤ := fun i => ⌊v₀ i * (2 : ℝ) ^ K⌋
    have hu_bound : ∀ i, |u₀ i| ≤ 128 * (N : ℝ) ^ 2 := by
      intro i
      have h1 : |p i 1| ≤ 1 := by
        calc |p i 1| = ‖p i 1‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖p i‖ := PiLp.norm_apply_le (p i) 1
          _ = 1 := hp_norm i
      have hden : 1 / (128 * (N : ℝ) ^ 2) ≤ 1 + p i 0 := hm_rot i
      dsimp [u₀]
      rw [abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) hden)]
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hden)]
      calc |p i 1| ≤ 1 := h1
        _ = (128 * (N : ℝ) ^ 2) * (1 / (128 * (N : ℝ) ^ 2)) := by field_simp
        _ ≤ (128 * (N : ℝ) ^ 2) * (1 + p i 0) := by gcongr
    have hv_bound : ∀ i, |v₀ i| ≤ 128 * (N : ℝ) ^ 2 := by
      intro i
      have h1 : |p i 2| ≤ 1 := by
        calc |p i 2| = ‖p i 2‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖p i‖ := PiLp.norm_apply_le (p i) 2
          _ = 1 := hp_norm i
      have hden : 1 / (128 * (N : ℝ) ^ 2) ≤ 1 + p i 0 := hm_rot i
      dsimp [v₀]
      rw [abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) hden)]
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hden)]
      calc |p i 2| ≤ 1 := h1
        _ = (128 * (N : ℝ) ^ 2) * (1 / (128 * (N : ℝ) ^ 2)) := by field_simp
        _ ≤ (128 * (N : ℝ) ^ 2) * (1 + p i 0) := by gcongr
    have hab_bound : ∀ i, |a i| < (2 : ℤ) ^ (12 * N ^ 2) ∧ |b i| < (2 : ℤ) ^ (12 * N ^ 2) := by
      intro i
      have hbd := pow_two_coord_bound N hN2
      have ha_real : (|a i| : ℝ) < (2 : ℝ) ^ (12 * N ^ 2) := by
        have hfl1 : (a i : ℝ) ≤ u₀ i * (2 : ℝ) ^ K := Int.floor_le _
        have hfl2 : u₀ i * (2 : ℝ) ^ K - 1 < (a i : ℝ) := Int.sub_one_lt_floor _
        have habs : |(a i : ℝ)| ≤ |u₀ i| * (2 : ℝ) ^ K + 1 := by
          rw [abs_le]
          constructor
          · have := neg_abs_le (u₀ i)
            nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ K by positivity]
          · have := le_abs_self (u₀ i)
            nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ K by positivity]
        calc (|(a i : ℝ)| : ℝ) ≤ |u₀ i| * (2 : ℝ) ^ K + 1 := habs
          _ ≤ (128 * (N : ℝ) ^ 2) * (2 : ℝ) ^ K + 1 := by gcongr; exact hu_bound i
          _ < (2 : ℝ) ^ (12 * N ^ 2) := hbd
      have hb_real : (|b i| : ℝ) < (2 : ℝ) ^ (12 * N ^ 2) := by
        have hfl1 : (b i : ℝ) ≤ v₀ i * (2 : ℝ) ^ K := Int.floor_le _
        have hfl2 : v₀ i * (2 : ℝ) ^ K - 1 < (b i : ℝ) := Int.sub_one_lt_floor _
        have habs : |(b i : ℝ)| ≤ |v₀ i| * (2 : ℝ) ^ K + 1 := by
          rw [abs_le]
          constructor
          · have := neg_abs_le (v₀ i)
            nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ K by positivity]
          · have := le_abs_self (v₀ i)
            nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ K by positivity]
        calc (|(b i : ℝ)| : ℝ) ≤ |v₀ i| * (2 : ℝ) ^ K + 1 := habs
          _ ≤ (128 * (N : ℝ) ^ 2) * (2 : ℝ) ^ K + 1 := by gcongr; exact hv_bound i
          _ < (2 : ℝ) ^ (12 * N ^ 2) := hbd
      exact ⟨by exact_mod_cast ha_real, by exact_mod_cast hb_real⟩
    refine ⟨a, b, hab_bound, ?_⟩
    intro u v q
    have hqp_dist : ∀ i, dist (q i) (p i) ≤ 4 / (2 : ℝ) ^ K := by
      intro i
      rw [← hp_stereo i]
      dsimp [q]
      rw [← sq_le_sq₀ dist_nonneg (by positivity), stereo_dist_sq]
      have hden1 : (1 : ℝ) ≤ 1 + (u i) ^ 2 + (v i) ^ 2 := by nlinarith [sq_nonneg (u i), sq_nonneg (v i)]
      have hden2 : (1 : ℝ) ≤ 1 + (u₀ i) ^ 2 + (v₀ i) ^ 2 := by nlinarith [sq_nonneg (u₀ i), sq_nonneg (v₀ i)]
      have hu_err : |u i - u₀ i| ≤ 1 / (2 : ℝ) ^ K := by
        have hfl1 : (a i : ℝ) ≤ u₀ i * (2 : ℝ) ^ K := Int.floor_le _
        have hfl2 : u₀ i * (2 : ℝ) ^ K - 1 < (a i : ℝ) := Int.sub_one_lt_floor _
        have hKpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
        dsimp [u]
        rw [show (a i : ℝ) / (2 : ℝ) ^ K - u₀ i = ((a i : ℝ) - u₀ i * (2 : ℝ) ^ K) / (2 : ℝ) ^ K by field_simp,
          abs_div, abs_of_pos hKpos]
        gcongr
        rw [abs_le]; constructor <;> linarith
      have hv_err : |v i - v₀ i| ≤ 1 / (2 : ℝ) ^ K := by
        have hfl1 : (b i : ℝ) ≤ v₀ i * (2 : ℝ) ^ K := Int.floor_le _
        have hfl2 : v₀ i * (2 : ℝ) ^ K - 1 < (b i : ℝ) := Int.sub_one_lt_floor _
        have hKpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
        dsimp [v]
        rw [show (b i : ℝ) / (2 : ℝ) ^ K - v₀ i = ((b i : ℝ) - v₀ i * (2 : ℝ) ^ K) / (2 : ℝ) ^ K by field_simp,
          abs_div, abs_of_pos hKpos]
        gcongr
        rw [abs_le]; constructor <;> linarith
      have hu_sq : (u i - u₀ i) ^ 2 ≤ (1 / (2 : ℝ) ^ K) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hu_err 2; rwa [sq_abs] at this
      have hv_sq : (v i - v₀ i) ^ 2 ≤ (1 / (2 : ℝ) ^ K) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hv_err 2; rwa [sq_abs] at this
      calc 4 * ((u i - u₀ i) ^ 2 + (v i - v₀ i) ^ 2) /
            ((1 + (u i) ^ 2 + (v i) ^ 2) * (1 + (u₀ i) ^ 2 + (v₀ i) ^ 2))
          ≤ 4 * ((1 / (2 : ℝ) ^ K) ^ 2 + (1 / (2 : ℝ) ^ K) ^ 2) / (1 * 1) := by
            gcongr
        _ = 8 / ((2 : ℝ) ^ K) ^ 2 := by ring
        _ ≤ 16 / ((2 : ℝ) ^ K) ^ 2 := by gcongr; norm_num
        _ = (4 / (2 : ℝ) ^ K) ^ 2 := by ring
    have hqq_dist : ∀ i j, i ≠ j → dist (p i) (p j) * (1 - 1 / (4 * (N : ℝ) ^ 2)) ≤ dist (q i) (q j) := by
      intro i j hij
      have htri : dist (p i) (p j) ≤ dist (p i) (q i) + dist (q i) (q j) + dist (q j) (p j) := by
        calc dist (p i) (p j) ≤ dist (p i) (q j) + dist (q j) (p j) := dist_triangle _ _ _
          _ ≤ dist (p i) (q i) + dist (q i) (q j) + dist (q j) (p j) := by linarith [dist_triangle (p i) (q i) (q j)]
      have h8 : 8 / (2 : ℝ) ^ K ≤ dist (p i) (p j) / (4 * (N : ℝ) ^ 2) := by
        have hK := pow_two_ge_bound N hN2
        have hp_ij := hp_dist i j hij
        calc 8 / (2 : ℝ) ^ K ≤ 8 / (256 * (N : ℝ) ^ 3 * (8 * (N : ℝ)) ^ N) := by gcongr
          _ = (1 / (8 * (N : ℝ)) ^ N) / (32 * (N : ℝ) ^ 3) := by ring
          _ ≤ dist (p i) (p j) / (4 * (N : ℝ) ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
              calc (1 / (8 * (N : ℝ)) ^ N) * (4 * (N : ℝ) ^ 2)
                  ≤ dist (p i) (p j) * (4 * (N : ℝ) ^ 2) := by gcongr
                _ ≤ dist (p i) (p j) * (32 * (N : ℝ) ^ 3) := by gcongr; norm_num; nlinarith
      have h1 := hqp_dist i
      have h2 := hqp_dist j
      rw [dist_comm (p i) (q i)] at htri
      have hsum8 : (8 : ℝ) / (2 : ℝ) ^ K = 4 / (2 : ℝ) ^ K + 4 / (2 : ℝ) ^ K := by ring
      have hmul : dist (p i) (p j) * (1 - 1 / (4 * (N : ℝ) ^ 2)) =
          dist (p i) (p j) - dist (p i) (p j) / (4 * (N : ℝ) ^ 2) := by ring
      linarith
    have hq_cfg : IsConfiguration q := by
      refine ⟨?_, fun i => stereo_norm (u i) (v i)⟩
      intro i j hij
      by_contra hne
      have hpos : 0 < dist (p i) (p j) := lt_of_lt_of_le (by positivity) (hp_dist i j hne)
      have h1 : 0 < 1 - 1 / (4 * (N : ℝ) ^ 2) := by
        have : (1 : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 1 ≤ 2 * N ^ 2)
        linarith [show 1 / (4 * (N : ℝ) ^ 2) ≤ 1 / 2 by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith]
      have hle := hqq_dist i j hne
      rw [hij, dist_self] at hle
      nlinarith
    refine ⟨hq_cfg, ?_⟩
    intro comp hcomp
    have hcomp_ge : logarithmicEnergy p ≤ logarithmicEnergy comp + 1 / 4 := by
      rw [hp_energy]
      have hle : sInf S ≤ logarithmicEnergy comp := csInf_le hSbdd ⟨comp, hcomp, rfl⟩
      linarith
    have hq_le : logarithmicEnergy q ≤ logarithmicEnergy p + 1 / 2 := by
      unfold logarithmicEnergy
      rw [← sub_le_iff_le_add']
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i j : Fin N, i < j →
          -Real.log (dist (q i) (q j)) - (-Real.log (dist (p i) (p j))) ≤ 1 / (2 * (N : ℝ) ^ 2) := by
        intro i j hij
        have hpos_p : 0 < dist (p i) (p j) := lt_of_lt_of_le (by positivity) (hp_dist i j (ne_of_lt hij))
        have h1m_pos : 0 < 1 - 1 / (4 * (N : ℝ) ^ 2) := by
          have : (4 : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 4 ≤ 4 * N ^ 2)
          rw [sub_pos, div_lt_one (by positivity)]; linarith
        have hle := hqq_dist i j (ne_of_lt hij)
        have hlog_le : Real.log (dist (p i) (p j) * (1 - 1 / (4 * (N : ℝ) ^ 2))) ≤ Real.log (dist (q i) (q j)) :=
          Real.log_le_log (mul_pos hpos_p h1m_pos) hle
        rw [Real.log_mul (ne_of_gt hpos_p) (ne_of_gt h1m_pos)] at hlog_le
        have hlog_inv : -Real.log (1 - 1 / (4 * (N : ℝ) ^ 2)) ≤ 1 / (2 * (N : ℝ) ^ 2) := by
          rw [← Real.log_inv]
          have h1 : Real.log (1 - 1 / (4 * (N : ℝ) ^ 2))⁻¹ ≤ (1 - 1 / (4 * (N : ℝ) ^ 2))⁻¹ - 1 :=
            Real.log_le_sub_one_of_pos (inv_pos.mpr h1m_pos)
          have h2 : (1 - 1 / (4 * (N : ℝ) ^ 2))⁻¹ - 1 ≤ 1 / (2 * (N : ℝ) ^ 2) := by
            rw [inv_eq_one_div, div_sub_one (ne_of_gt h1m_pos), div_le_div_iff₀ (by positivity) (by positivity)]
            have : (4 : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 4 ≤ 4 * N ^ 2)
            have hsimp : (1 - (1 - 1 / (4 * (N : ℝ) ^ 2))) * (2 * (N : ℝ) ^ 2) = 1 / 2 := by
              field_simp; ring
            have hge : 1 / 2 ≤ 1 * (1 - 1 / (4 * (N : ℝ) ^ 2)) := by
              have : 1 / (4 * (N : ℝ) ^ 2) ≤ 1 / 2 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
              linarith
            linarith
          linarith
        linarith
      calc ∑ i : Fin N, ((∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), -Real.log (dist (q i) (q j))) -
            (∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), -Real.log (dist (p i) (p j))))
          = ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
              (-Real.log (dist (q i) (q j)) - (-Real.log (dist (p i) (p j)))) := by
            refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_sub_distrib]
        _ ≤ ∑ _i : Fin N, ∑ _j ∈ Finset.univ.filter (fun j : Fin N => _i < j), (1 / (2 * (N : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
            exact hterm i j (Finset.mem_filter.mp hj).2
        _ ≤ (N : ℝ) ^ 2 * (1 / (2 * (N : ℝ) ^ 2)) := by
            simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
            gcongr
            calc ∑ i : Fin N, ((Finset.univ.filter (fun j : Fin N => i < j)).card : ℝ)
                ≤ ∑ _i : Fin N, (N : ℝ) := by
                  gcongr with i; exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
              _ = (N : ℝ) ^ 2 := by simp [sq]
        _ = 1 / 2 := by field_simp
    have hlogN : 1 < 2 * Real.log (N : ℝ) := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      have hlog2 : 1 / 2 < Real.log 2 := by
        have hexp : Real.exp (1 / 2) < 2 := by
          have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          nlinarith [Real.exp_pos (1 / 2)]
        rw [← Real.log_exp (1 / 2)]
        exact Real.log_lt_log (Real.exp_pos _) hexp
      have hlog_le : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h2
      linarith
    linarith

/-!
Part 2: Base-4 digit encoding and stream constant `C`.
-/

noncomputable def goodA (N : ℕ) : Fin N → ℤ :=
  if h : 0 < N then (exists_good_coords N h).choose else fun _ => 0

noncomputable def goodB (N : ℕ) : Fin N → ℤ :=
  if h : 0 < N then (exists_good_coords N h).choose_spec.choose else fun _ => 0

lemma gbo {N : ℕ} (hN : 0 < N) (i : Fin N) :
    |goodA N i| < (2 : ℤ) ^ (12 * N ^ 2) ∧ |goodB N i| < (2 : ℤ) ^ (12 * N ^ 2) := by
  simp only [goodA, goodB, dif_pos hN]
  exact (exists_good_coords N hN).choose_spec.choose_spec.1 i

lemma gsp {N : ℕ} (hN : 0 < N) :
    let u : Fin N → ℝ := fun i => (goodA N i : ℝ) / (2 : ℝ) ^ (8 * N ^ 2)
    let v : Fin N → ℝ := fun i => (goodB N i : ℝ) / (2 : ℝ) ^ (8 * N ^ 2)
    let q : Fin N → Space := fun i => stereo (u i) (v i)
    IsConfiguration q ∧
    ∀ comparison : Fin N → Space, IsConfiguration comparison →
      logarithmicEnergy q ≤ logarithmicEnergy comparison + 2 * Real.log (N : ℝ) := by
  simp only [goodA, goodB, dif_pos hN]
  exact (exists_good_coords N hN).choose_spec.choose_spec.2

def encodeNat : ℕ → ℕ → List ℕ
  | 0, _ => []
  | w + 1, m => (if m / 2 ^ w = 0 then 1 else 2) :: encodeNat w (m % 2 ^ w)

lemma enl (w m : ℕ) : (encodeNat w m).length = w := by
  induction w generalizing m with
  | zero => simp [encodeNat]
  | succ w ih => simp [encodeNat, ih]

lemma encodeNat_digits (w m : ℕ) : ∀ d ∈ encodeNat w m, d = 1 ∨ d = 2 := by
  induction w generalizing m with
  | zero => simp [encodeNat]
  | succ w ih =>
    intro d hd
    simp only [encodeNat, List.mem_cons] at hd
    rcases hd with rfl | h
    · split_ifs <;> simp
    · exact ih _ d h

def encodeInt (w : ℕ) (z : ℤ) : List ℕ :=
  (if 0 ≤ z then 1 else 2) :: encodeNat w z.natAbs

lemma eil (w : ℕ) (z : ℤ) : (encodeInt w z).length = 1 + w := by
  simp [encodeInt, enl, add_comm]

lemma encodeInt_digits (w : ℕ) (z : ℤ) : ∀ d ∈ encodeInt w z, d = 1 ∨ d = 2 := by
  intro d hd
  simp only [encodeInt, List.mem_cons] at hd
  rcases hd with rfl | h
  · split_ifs <;> simp
  · exact encodeNat_digits w z.natAbs d h

noncomputable def blockDigits (N : ℕ) : List ℕ :=
  (List.finRange N).reverse.flatMap fun i =>
    encodeInt (12 * N ^ 2) (goodA N i) ++ encodeInt (12 * N ^ 2) (goodB N i)

def bl (N : ℕ) : ℕ := 2 * N * (1 + 12 * N ^ 2)

lemma bdl (N : ℕ) : (blockDigits N).length = bl N := by
  unfold blockDigits bl
  rw [List.length_flatMap]
  have hmap : ((List.finRange N).reverse.map fun i =>
      (encodeInt (12 * N ^ 2) (goodA N i) ++ encodeInt (12 * N ^ 2) (goodB N i)).length) =
      List.replicate N (2 * (1 + 12 * N ^ 2)) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp [eil, two_mul]
  rw [hmap, List.sum_replicate, smul_eq_mul]
  ring

lemma blockDigits_digits (N : ℕ) : ∀ d ∈ blockDigits N, d = 1 ∨ d = 2 := by
  intro d hd
  unfold blockDigits at hd
  rw [List.mem_flatMap] at hd
  obtain ⟨i, _, hi⟩ := hd
  rw [List.mem_append] at hi
  rcases hi with hA | hB
  · exact encodeInt_digits _ _ d hA
  · exact encodeInt_digits _ _ d hB

def bs (N : ℕ) : ℕ := ∑ m ∈ Finset.Ico 1 N, bl m

lemma blockStart_succ (N : ℕ) (hN : 1 ≤ N) :
    bs (N + 1) = bs N + bl N := by
  unfold bs
  rw [Finset.sum_Ico_succ_top hN]

lemma blockStart_mono {m n : ℕ} (h : m ≤ n) : bs m ≤ bs n := by
  unfold bs
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right h)

lemma blockStart_pos_of_two {N : ℕ} (hN : 2 ≤ N) : 0 < bs N := by
  have h1 : bs 2 ≤ bs N := blockStart_mono hN
  have h2 : bs 2 = bl 1 := by
    unfold bs
    simp
  have h3 : 0 < bl 1 := by unfold bl; norm_num
  omega

lemma blockStart_gt (k : ℕ) : ∃ N, k < bs N := by
  induction k with
  | zero => exact ⟨2, blockStart_pos_of_two (by norm_num)⟩
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max N 1 + 1, ?_⟩
    have h1 : bs (max N 1) + bl (max N 1) = bs (max N 1 + 1) :=
      (blockStart_succ (max N 1) (le_max_right N 1)).symm
    have h2 : bs N ≤ bs (max N 1) := blockStart_mono (le_max_left N 1)
    have h3 : 0 < bl (max N 1) := by
      unfold bl
      have : 1 ≤ max N 1 := le_max_right N 1
      positivity
    omega

noncomputable def sd (k : ℕ) : ℕ :=
  let N := Nat.find (blockStart_gt k) - 1
  (blockDigits N).getD (k - bs N) 1

lemma streamDigit_eq {N j : ℕ} (hN : 1 ≤ N) (hj : j < bl N) :
    sd (bs N + j) = (blockDigits N)[j]'(by rw [bdl]; exact hj) := by
  unfold sd
  have hfind : Nat.find (blockStart_gt (bs N + j)) = N + 1 := by
    apply le_antisymm
    · apply Nat.find_le
      rw [blockStart_succ N hN]
      omega
    · by_contra hlt
      push Not at hlt
      have hspec := Nat.find_spec (blockStart_gt (bs N + j))
      have hle : Nat.find (blockStart_gt (bs N + j)) ≤ N := by omega
      have hmono := blockStart_mono hle
      omega
  rw [hfind]
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [bdl]; exact hj)]
  rfl

lemma streamDigit_bounds (k : ℕ) : sd k = 1 ∨ sd k = 2 := by
  unfold sd
  set M := Nat.find (blockStart_gt k)
  set N := M - 1
  rw [List.getD_eq_getElem?_getD]
  cases h : (blockDigits N)[k - bs N]? with
  | none => simp
  | some d =>
    simp only [Option.getD_some]
    exact blockDigits_digits N d (List.mem_of_getElem? h)

noncomputable def svv (m : ℕ) : ℝ :=
  ∑' k : ℕ, (sd (m + k) : ℝ) / (4 : ℝ) ^ (k + 1)

lemma streamVal_summable (m : ℕ) :
    Summable (fun k : ℕ => (sd (m + k) : ℝ) / (4 : ℝ) ^ (k + 1)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_geometric_of_lt_one (by positivity) (by norm_num : (1 : ℝ) / 4 < 1)).mul_left 2)
  have hd : sd (m + k) = 1 ∨ sd (m + k) = 2 := streamDigit_bounds _
  have hle : (sd (m + k) : ℝ) ≤ 2 := by rcases hd with h | h <;> rw [h] <;> norm_num
  calc (sd (m + k) : ℝ) / (4 : ℝ) ^ (k + 1)
      ≤ 2 / (4 : ℝ) ^ (k + 1) := by gcongr
    _ = 2 * ((1 / 4 : ℝ) ^ k * (1 / 4 : ℝ)) := by rw [pow_succ, one_div, inv_pow]; ring
    _ ≤ 2 * (1 / 4 : ℝ) ^ k := by
        have : (1 / 4 : ℝ) ^ k * (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by
          have : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
          linarith
        linarith

lemma streamVal_bounds (m : ℕ) : 1 / 3 ≤ svv m ∧ svv m ≤ 2 / 3 := by
  have hs1 : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1)) := by
    have := (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 : ℝ) / 4 < 1)).mul_right (1 / 4 : ℝ)
    simpa [pow_succ] using this
  have hs2 : Summable (fun k : ℕ => 2 * (1 / 4 : ℝ) ^ (k + 1)) := hs1.mul_left 2
  have hsum1 : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) = 1 / 3 := by
    have hgeom : (∑' k : ℕ, (1 / 4 : ℝ) ^ k) = 4 / 3 := by
      rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
    have hmul : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) = (1 / 4 : ℝ) * ∑' k : ℕ, (1 / 4 : ℝ) ^ k := by
      rw [← tsum_mul_left]
      congr 1; ext k; rw [pow_succ']
    rw [hmul, hgeom]; norm_num
  have hsum2 : (∑' k : ℕ, 2 * (1 / 4 : ℝ) ^ (k + 1)) = 2 / 3 := by
    rw [tsum_mul_left, hsum1]; norm_num
  constructor
  · rw [← hsum1]
    exact Summable.tsum_le_tsum (fun k => by
      have hd := streamDigit_bounds (m + k)
      have hge : (1 : ℝ) ≤ sd (m + k) := by rcases hd with h | h <;> rw [h] <;> norm_num
      calc (1 / 4 : ℝ) ^ (k + 1) = 1 / (4 : ℝ) ^ (k + 1) := by rw [one_div, inv_pow, ← one_div]
        _ ≤ (sd (m + k) : ℝ) / (4 : ℝ) ^ (k + 1) := by gcongr)
      hs1 (streamVal_summable m)
  · rw [← hsum2]
    exact Summable.tsum_le_tsum (fun k => by
      have hd := streamDigit_bounds (m + k)
      have hle : (sd (m + k) : ℝ) ≤ 2 := by rcases hd with h | h <;> rw [h] <;> norm_num
      calc (sd (m + k) : ℝ) / (4 : ℝ) ^ (k + 1)
          ≤ 2 / (4 : ℝ) ^ (k + 1) := by gcongr
        _ = 2 * (1 / 4 : ℝ) ^ (k + 1) := by rw [one_div, inv_pow]; ring)
      (streamVal_summable m) hs2

lemma fms (m : ℕ) :
    4 * svv m = (sd m : ℝ) + svv (m + 1) := by
  unfold svv
  rw [← tsum_mul_left, Summable.tsum_eq_zero_add]
  · simp only [add_zero, zero_add, pow_one]
    have h0 : 4 * ((sd m : ℝ) / 4) = (sd m : ℝ) := by ring
    rw [h0]
    congr 1
    refine tsum_congr fun k => ?_
    rw [show m + (k + 1) = m + 1 + k by omega, pow_succ']
    field_simp
  · exact (streamVal_summable m).mul_left 4

/-!
Part 3: Execution framework and the finite `Program 179`.
-/

def Exec {q : ℕ} (prog : Program q) (steps : ℕ) (s₀ s₁ : State q) : Prop :=
  ∃ trace : Fin (steps + 1) → State q,
    trace 0 = s₀ ∧
    (∀ i : Fin steps, step prog (trace i.castSucc) = some (trace i.succ)) ∧
    trace (Fin.last steps) = s₁

lemma er {q : ℕ} (prog : Program q) (s : State q) : Exec prog 0 s s :=
  ⟨fun _ => s, rfl, fun i => Fin.elim0 i, rfl⟩

lemma so {q : ℕ} {prog : Program q} {s₀ s₁ : State q}
    (h : step prog s₀ = some s₁) : Exec prog 1 s₀ s₁ := by
  refine ⟨fun i => if i.val = 0 then s₀ else s₁, rfl, fun i => ?_, rfl⟩
  have hi : i.val = 0 := by omega
  simpa [hi] using h

lemma Exec.trans {q : ℕ} {prog : Program q} {k₁ k₂ : ℕ} {s₀ s₁ s₂ : State q}
    (h₁ : Exec prog k₁ s₀ s₁) (h₂ : Exec prog k₂ s₁ s₂) :
    Exec prog (k₁ + k₂) s₀ s₂ := by
  rcases h₁ with ⟨t₁, ht1_0, ht1_step, ht1_last⟩
  rcases h₂ with ⟨t₂, ht2_0, ht2_step, ht2_last⟩
  refine ⟨fun i => if h : i.val ≤ k₁ then t₁ ⟨i.val, Nat.lt_succ_of_le h⟩
    else t₂ ⟨i.val - k₁, by omega⟩, ?_, ?_, ?_⟩
  · simp [ht1_0]
  · intro i
    by_cases hi : i.val < k₁
    · have hi1 : i.val ≤ k₁ := Nat.le_of_lt hi
      have hi2 : i.val + 1 ≤ k₁ := hi
      simp only [Fin.val_castSucc, Fin.val_succ, hi1, hi2, ↓reduceDIte]
      exact ht1_step ⟨i.val, hi⟩
    · have hi1 : ¬ i.val + 1 ≤ k₁ := by omega
      by_cases heq : i.val = k₁
      · have hs := ht2_step ⟨0, by omega⟩
        have h2 : ¬ k₁ + 1 ≤ k₁ := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, heq, le_refl, ↓reduceDIte, h2, Nat.add_sub_cancel_left]
        have hlast : (⟨k₁, Nat.lt_succ_self k₁⟩ : Fin (k₁ + 1)) = Fin.last k₁ := rfl
        rw [hlast, ht1_last, ← ht2_0]
        have hcast0 : (0 : Fin (k₂ + 1)) = (⟨0, by omega⟩ : Fin k₂).castSucc := rfl
        have hsucc0 : (⟨1, by omega⟩ : Fin (k₂ + 1)) = (⟨0, by omega⟩ : Fin k₂).succ := rfl
        rw [hcast0, hsucc0]
        exact hs
      · have hi0 : ¬ i.val ≤ k₁ := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi1, ↓reduceDIte]
        have hsub : i.val + 1 - k₁ = (i.val - k₁) + 1 := by omega
        have hs := ht2_step ⟨i.val - k₁, by omega⟩
        have hfin : (⟨i.val + 1 - k₁, by omega⟩ : Fin (k₂ + 1)) = (⟨i.val - k₁, by omega⟩ : Fin k₂).succ :=
          Fin.ext hsub
        rw [hfin]
        exact hs
  · by_cases hk2 : k₂ = 0
    · subst hk2
      simp only [Fin.last, add_zero, le_refl, ↓reduceDIte]
      have hlast : (⟨k₁, Nat.lt_succ_self k₁⟩ : Fin (k₁ + 1)) = Fin.last k₁ := rfl
      have h0 : (0 : Fin (0 + 1)) = Fin.last 0 := rfl
      rw [hlast, ht1_last, ← ht2_0, h0, ht2_last]
    · have hk1 : ¬ k₁ + k₂ ≤ k₁ := by omega
      simp only [Fin.last, hk1, ↓reduceDIte, Nat.add_sub_cancel_left]
      exact ht2_last

lemma stx {q : ℕ} {prog : Program q} {k : ℕ} {s₀ s₁ s₂ : State q}
    (h1 : step prog s₀ = some s₁) (h2 : Exec prog k s₁ s₂) :
    Exec prog (k + 1) s₀ s₂ := by
  rw [Nat.add_comm]
  exact (so h1).trans h2

lemma Exec.toComputes {q N steps : ℕ} {prog : Program q} {s₁ : State q}
    {points : Fin N → Space}
    (hex : Exec prog steps (initialState q N) s₁)
    (hhalt : prog s₁.pc = .halt)
    (hout : ∀ (i : Fin N) (j : Fin 3),
      points i j = s₁.cells (Int.ofNat (1 + 3 * i.val + j.val))) :
    Computes prog steps points := by
  rcases hex with ⟨t, ht0, hstep, hlast⟩
  refine ⟨t, ht0, hstep, ?_, ?_⟩
  · simpa [hlast] using hhalt
  · intro i j; simpa [hlast] using hout i j

/-!
Part 4: The explicit `Program 179` and its verification.
-/

def dp (base : ℕ) (dest : ℤ) (next : Fin 180) (offset : ℕ) : Instruction 179 :=
  match offset with
  | 0 => .constant (-5) 4 ⟨(base + 1) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 1 => .mul (-2) (-2) (-5) ⟨(base + 2) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 2 => .constant (-5) 2 ⟨(base + 3) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 3 => .sub (-5) (-2) (-5) ⟨(base + 4) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 4 => .test (-5) ⟨(base + 5) % 180, Nat.mod_lt _ (by norm_num)⟩ ⟨(base + 8) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 5 => .constant (-5) 1 ⟨(base + 6) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 6 => .sub (-2) (-2) (-5) ⟨(base + 7) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 7 => .constant (-8) 1 ⟨(base + 10) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 8 => .copy (-2) (-5) ⟨(base + 9) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 9 => .constant (-8) (-1) ⟨(base + 10) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 10 => .constant (-9) 0 ⟨(base + 11) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 11 => .copy (-4) (-6) ⟨(base + 12) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 12 => .sub (-5) (-5) (-5) ⟨(base + 13) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 13 => .sub (-5) (-5) (-4) ⟨(base + 14) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 14 => .test (-5) ⟨(base + 15) % 180, Nat.mod_lt _ (by norm_num)⟩ ⟨(base + 28) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 15 => .add (-9) (-9) (-9) ⟨(base + 16) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 16 => .constant (-5) 4 ⟨(base + 17) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 17 => .mul (-2) (-2) (-5) ⟨(base + 18) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 18 => .constant (-5) 2 ⟨(base + 19) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 19 => .sub (-5) (-2) (-5) ⟨(base + 20) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 20 => .test (-5) ⟨(base + 21) % 180, Nat.mod_lt _ (by norm_num)⟩ ⟨(base + 23) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 21 => .constant (-5) 1 ⟨(base + 22) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 22 => .sub (-2) (-2) (-5) ⟨(base + 26) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 23 => .copy (-2) (-5) ⟨(base + 24) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 24 => .constant (-5) 1 ⟨(base + 25) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 25 => .add (-9) (-9) (-5) ⟨(base + 26) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 26 => .constant (-5) 1 ⟨(base + 27) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 27 => .sub (-4) (-4) (-5) ⟨(base + 12) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 28 => .mul dest (-8) (-9) ⟨(base + 29) % 180, Nat.mod_lt _ (by norm_num)⟩
  | _ => .mul dest dest (-7) next

def pp (base : ℕ) (src : ℤ) (next : Fin 180) (offset : ℕ) : Instruction 179 :=
  match offset with
  | 0 => .shift false ⟨(base + 1) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 1 => .copy 1 (src + 1) ⟨(base + 2) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 2 => .copy (-12) (-11) ⟨(base + 3) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 3 => .copy (-11) (-10) ⟨(base + 4) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 4 => .copy (-10) (-9) ⟨(base + 5) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 5 => .copy (-9) (-8) ⟨(base + 6) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 6 => .copy (-8) (-7) ⟨(base + 7) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 7 => .copy (-7) (-6) ⟨(base + 8) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 8 => .copy (-6) (-5) ⟨(base + 9) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 9 => .copy (-5) (-4) ⟨(base + 10) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 10 => .copy (-4) (-3) ⟨(base + 11) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 11 => .copy (-3) (-2) ⟨(base + 12) % 180, Nat.mod_lt _ (by norm_num)⟩
  | 12 => .copy (-2) (-1) ⟨(base + 13) % 180, Nat.mod_lt _ (by norm_num)⟩
  | _ => .copy (-1) 0 next

noncomputable def sp : Program 179 := fun pc =>
  if pc.val < 48 then
    match pc.val with
    | 0 => .copy (-1) 0 1
    | 1 => .constant (-2) (svv 0) 2
    | 2 => .constant (-3) 1 5
    | 5 => .sub (-5) (-3) (-1) 6
    | 6 => .test (-5) 7 30
    | 7 => .mul (-4) (-3) (-3) 8
    | 8 => .constant (-5) 12 9
    | 9 => .mul (-4) (-4) (-5) 10
    | 10 => .constant (-5) 1 11
    | 11 => .add (-4) (-4) (-5) 12
    | 12 => .mul (-4) (-4) (-3) 13
    | 13 => .add (-4) (-4) (-4) 14
    | 14 => .sub (-5) (-5) (-5) 15
    | 15 => .sub (-5) (-5) (-4) 16
    | 16 => .test (-5) 17 28
    | 17 => .constant (-5) 4 18
    | 18 => .mul (-2) (-2) (-5) 19
    | 19 => .constant (-5) 2 20
    | 20 => .sub (-5) (-2) (-5) 21
    | 21 => .test (-5) 22 24
    | 22 => .constant (-5) 1 23
    | 23 => .sub (-2) (-2) (-5) 25
    | 24 => .copy (-2) (-5) 25
    | 25 => .constant (-5) 1 26
    | 26 => .sub (-4) (-4) (-5) 14
    | 28 => .constant (-5) 1 29
    | 29 => .add (-3) (-3) (-5) 5
    | 30 => .mul (-6) (-1) (-1) 31
    | 31 => .constant (-5) 12 32
    | 32 => .mul (-6) (-6) (-5) 33
    | 33 => .mul (-4) (-1) (-1) 34
    | 34 => .constant (-5) 8 35
    | 35 => .mul (-4) (-4) (-5) 36
    | 36 => .constant (-7) 1 37
    | 37 => .sub (-5) (-5) (-5) 38
    | 38 => .sub (-5) (-5) (-4) 39
    | 39 => .test (-5) 40 44
    | 40 => .constant (-5) (1 / 2 : ℝ) 41
    | 41 => .mul (-7) (-7) (-5) 42
    | 42 => .constant (-5) 1 43
    | 43 => .sub (-4) (-4) (-5) 37
    | 44 => .copy (-3) (-1) 45
    | 45 => .sub (-5) (-5) (-5) 46
    | 46 => .sub (-5) (-5) (-3) 47
    | 47 => .test (-5) 48 179
    | _ => .halt
  else if pc.val < 78 then dp 48 (-10) 78 (pc.val - 48)
  else if pc.val < 108 then dp 78 (-11) 108 (pc.val - 78)
  else if pc.val < 121 then
    match pc.val with
    | 108 => .mul (-8) (-10) (-10) 109
    | 109 => .mul (-9) (-11) (-11) 110
    | 110 => .constant (-5) 1 111
    | 111 => .add (-13) (-5) (-8) 112
    | 112 => .add (-13) (-13) (-9) 113
    | 113 => .sub (-12) (-5) (-8) 114
    | 114 => .sub (-12) (-12) (-9) 115
    | 115 => .div (-5) (-12) (-13) 116
    | 116 => .add (-12) (-11) (-11) 117
    | 117 => .div (-12) (-12) (-13) 118
    | 118 => .add (-11) (-10) (-10) 119
    | 119 => .div (-11) (-11) (-13) 120
    | _ => .copy (-10) (-5) 121
  else if pc.val < 135 then pp 121 (-12) 135 (pc.val - 121)
  else if pc.val < 149 then pp 135 (-11) 149 (pc.val - 135)
  else if pc.val < 163 then pp 149 (-10) 163 (pc.val - 149)
  else match pc.val with
    | 163 => .constant (-5) 1 164
    | 164 => .sub (-3) (-3) (-5) 45
    | _ => .halt

lemma sc {q : ℕ} {prog : Program q} {s : State q} {d : ℤ} {v : ℝ} {nxt : Fin (q + 1)}
    (h : prog s.pc = .constant d v nxt) :
    step prog s = some ⟨nxt, Function.update s.cells d v⟩ := by
  simp [step, h]

lemma cp {q : ℕ} {prog : Program q} {s : State q} {d src : ℤ} {nxt : Fin (q + 1)}
    (h : prog s.pc = .copy d src nxt) :
    step prog s = some ⟨nxt, Function.update s.cells d (s.cells src)⟩ := by
  simp [step, h]

lemma sa {q : ℕ} {prog : Program q} {s : State q} {d l r : ℤ} {nxt : Fin (q + 1)}
    (h : prog s.pc = .add d l r nxt) :
    step prog s = some ⟨nxt, Function.update s.cells d (s.cells l + s.cells r)⟩ := by
  simp [step, h]

lemma suv {q : ℕ} {prog : Program q} {s : State q} {d l r : ℤ} {nxt : Fin (q + 1)}
    (h : prog s.pc = .sub d l r nxt) :
    step prog s = some ⟨nxt, Function.update s.cells d (s.cells l - s.cells r)⟩ := by
  simp [step, h]

lemma sm {q : ℕ} {prog : Program q} {s : State q} {d l r : ℤ} {nxt : Fin (q + 1)}
    (h : prog s.pc = .mul d l r nxt) :
    step prog s = some ⟨nxt, Function.update s.cells d (s.cells l * s.cells r)⟩ := by
  simp [step, h]

lemma dv {q : ℕ} {prog : Program q} {s : State q} {d num den : ℤ} {nxt : Fin (q + 1)}
    (h : prog s.pc = .div d num den nxt) (hne : s.cells den ≠ 0) :
    step prog s = some ⟨nxt, Function.update s.cells d (s.cells num / s.cells den)⟩ := by
  simp [step, h, hne]

lemma tn {q : ℕ} {prog : Program q} {s : State q} {src : ℤ} {ifN ifP : Fin (q + 1)}
    (h : prog s.pc = .test src ifN ifP) (hs : s.cells src < 0) :
    step prog s = some ⟨ifN, s.cells⟩ := by
  simp [step, h, hs]

lemma tp {q : ℕ} {prog : Program q} {s : State q} {src : ℤ} {ifN ifP : Fin (q + 1)}
    (h : prog s.pc = .test src ifN ifP) (hs : ¬ s.cells src < 0) :
    step prog s = some ⟨ifP, s.cells⟩ := by
  simp [step, h, hs]

lemma step_shift_false {q : ℕ} {prog : Program q} {s : State q} {nxt : Fin (q + 1)}
    (h : prog s.pc = .shift false nxt) :
    step prog s = some ⟨nxt, fun i => s.cells (i - 1)⟩ := by
  simp [step, h, sub_eq_add_neg]

lemma exec_skip_inner (cnt pos : ℕ) :
    ∀ s : State 179, s.pc = 14 → s.cells (-2) = svv pos → s.cells (-4) = (cnt : ℝ) →
      ∃ k ≤ 12 * cnt + 3, ∃ s' : State 179, Exec sp k s s' ∧
        s'.pc = 28 ∧ s'.cells (-2) = svv (pos + cnt) ∧
        s'.cells (-1) = s.cells (-1) ∧ s'.cells (-3) = s.cells (-3) := by
  induction cnt generalizing pos with
  | zero =>
    intro s hpc hC hcnt
    let s1 : State 179 := ⟨15, Function.update s.cells (-5) (s.cells (-5) - s.cells (-5))⟩
    let s2 : State 179 := ⟨16, Function.update s1.cells (-5) (s1.cells (-5) - s1.cells (-4))⟩
    let s3 : State 179 := ⟨28, s2.cells⟩
    have hs1 : step sp s = some s1 := suv (by simp [sp, hpc])
    have hs2 : step sp s1 = some s2 := suv (by simp [sp, s1])
    have hs2_val : s2.cells (-5) = 0 := by simp [s2, s1, hcnt]
    have hs3 : step sp s2 = some s3 :=
      tp (src := -5) (ifN := 17) (by simp [sp, s2]) (by linarith)
    refine ⟨3, by omega, s3, stx hs1 (stx hs2 (so hs3)),
      rfl, ?_, ?_, ?_⟩ <;> simp [s3, s2, s1, hC, Function.update_of_ne]
  | succ cnt ih =>
    intro s hpc hC hcnt
    have h4C : 4 * svv pos = (sd pos : ℝ) + svv (pos + 1) := fms pos
    have hbounds := streamVal_bounds (pos + 1)
    have hdigits := streamDigit_bounds pos
    let s1 : State 179 := ⟨15, Function.update s.cells (-5) (s.cells (-5) - s.cells (-5))⟩
    let s2 : State 179 := ⟨16, Function.update s1.cells (-5) (s1.cells (-5) - s1.cells (-4))⟩
    let s3 : State 179 := ⟨17, s2.cells⟩
    let s4 : State 179 := ⟨18, Function.update s3.cells (-5) 4⟩
    let s5 : State 179 := ⟨19, Function.update s4.cells (-2) (s4.cells (-2) * s4.cells (-5))⟩
    let s6 : State 179 := ⟨20, Function.update s5.cells (-5) 2⟩
    let s7 : State 179 := ⟨21, Function.update s6.cells (-5) (s6.cells (-2) - s6.cells (-5))⟩
    have hs1 : step sp s = some s1 := suv (by simp [sp, hpc])
    have hs2 : step sp s1 = some s2 := suv (by simp [sp, s1])
    have hs2_val : s2.cells (-5) = -((cnt + 1 : ℕ) : ℝ) := by simp [s2, s1, hcnt]
    have hs3 : step sp s2 = some s3 :=
      tn (src := -5) (ifP := 28) (by simp [sp, s2]) (by rw [hs2_val]; push_cast; linarith)
    have hs4 : step sp s3 = some s4 := sc (by simp [sp, s3])
    have hs5 : step sp s4 = some s5 := sm (by simp [sp, s4])
    have hs6 : step sp s5 = some s6 := sc (by simp [sp, s5])
    have hs7 : step sp s6 = some s7 := suv (by simp [sp, s6])
    have hs7_C : s7.cells (-2) = 4 * svv pos := by
      simp [s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne, hC]; ring
    have hs7_val : s7.cells (-5) = 4 * svv pos - 2 := by
      simp [s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne, hC]; ring
    have hs7_cnt : s7.cells (-4) = ((cnt + 1 : ℕ) : ℝ) := by
      simp [s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne, hcnt]
    have hpre : Exec sp 7 s s7 :=
      stx hs1 (stx hs2 (stx hs3
        (stx hs4 (stx hs5 (stx hs6 (so hs7))))))
    rcases hdigits with hd1 | hd2
    · have htest : s7.cells (-5) < 0 := by
        rw [hs7_val, h4C, hd1]; norm_num; linarith [hbounds.2]
      let s8 : State 179 := ⟨22, s7.cells⟩
      let s9 : State 179 := ⟨23, Function.update s8.cells (-5) 1⟩
      let s10 : State 179 := ⟨25, Function.update s9.cells (-2) (s9.cells (-2) - s9.cells (-5))⟩
      let s11 : State 179 := ⟨26, Function.update s10.cells (-5) 1⟩
      let s12 : State 179 := ⟨14, Function.update s11.cells (-4) (s11.cells (-4) - s11.cells (-5))⟩
      have hs8 : step sp s7 = some s8 :=
        tn (src := -5) (ifP := 24) (by simp [sp, s7]) htest
      have hs9 : step sp s8 = some s9 := sc (by simp [sp, s8])
      have hs10 : step sp s9 = some s10 := suv (by simp [sp, s9])
      have hs11 : step sp s10 = some s11 := sc (by simp [sp, s10])
      have hs12 : step sp s11 = some s12 := suv (by simp [sp, s11])
      have hmid : Exec sp 5 s7 s12 :=
        stx hs8 (stx hs9 (stx hs10 (stx hs11 (so hs12))))
      have h12_C : s12.cells (-2) = svv (pos + 1) := by
        simp [s12, s11, s10, s9, s8, Function.update_of_ne, hs7_C, h4C, hd1]
      have h12_cnt : s12.cells (-4) = (cnt : ℝ) := by
        simp [s12, s11, s10, s9, s8, Function.update_of_ne, hs7_cnt]
      obtain ⟨k, hk, s', htail, hpc', hC', h1', h3'⟩ := ih (pos + 1) s12 rfl h12_C h12_cnt
      refine ⟨12 + k, by omega, s', (hpre.trans hmid).trans htail, hpc', ?_, ?_, ?_⟩
      · rw [hC', show pos + 1 + cnt = pos + (cnt + 1) by omega]
      · simp [h1', s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne]
      · simp [h3', s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne]
    · have htest : ¬ s7.cells (-5) < 0 := by
        rw [hs7_val, h4C, hd2]; norm_num; linarith [hbounds.1]
      let s8 : State 179 := ⟨24, s7.cells⟩
      let s9 : State 179 := ⟨25, Function.update s8.cells (-2) (s8.cells (-5))⟩
      let s10 : State 179 := ⟨26, Function.update s9.cells (-5) 1⟩
      let s11 : State 179 := ⟨14, Function.update s10.cells (-4) (s10.cells (-4) - s10.cells (-5))⟩
      have hs8 : step sp s7 = some s8 :=
        tp (src := -5) (ifN := 22) (by simp [sp, s7]) htest
      have hs9 : step sp s8 = some s9 := cp (by simp [sp, s8])
      have hs10 : step sp s9 = some s10 := sc (by simp [sp, s9])
      have hs11 : step sp s10 = some s11 := suv (by simp [sp, s10])
      have hmid : Exec sp 4 s7 s11 :=
        stx hs8 (stx hs9 (stx hs10 (so hs11)))
      have h11_C : s11.cells (-2) = svv (pos + 1) := by
        simp [s11, s10, s9, s8, Function.update_of_ne, hs7_val, h4C, hd2]
      have h11_cnt : s11.cells (-4) = (cnt : ℝ) := by
        simp [s11, s10, s9, s8, Function.update_of_ne, hs7_cnt]
      obtain ⟨k, hk, s', htail, hpc', hC', h1', h3'⟩ := ih (pos + 1) s11 rfl h11_C h11_cnt
      refine ⟨11 + k, by omega, s', (hpre.trans hmid).trans htail, hpc', ?_, ?_, ?_⟩
      · rw [hC', show pos + 1 + cnt = pos + (cnt + 1) by omega]
      · simp [h1', s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne]
      · simp [h3', s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne]

lemma exec_skip_outer (N : ℕ) :
    ∀ (d m : ℕ), 1 ≤ m → m + d = N →
      ∀ s : State 179, s.pc = 5 → s.cells (-1) = (N : ℝ) → s.cells (-3) = (m : ℝ) →
        s.cells (-2) = svv (bs m) →
        ∃ k ≤ d * (12 * bl N + 15) + 2, ∃ s' : State 179, Exec sp k s s' ∧
          s'.pc = 30 ∧ s'.cells (-1) = (N : ℝ) ∧ s'.cells (-2) = svv (bs N) := by
  intro d
  induction d with
  | zero =>
    intro m hm hmn s hpc h1 h3 hC
    have hmN : m = N := by omega
    subst hmN
    let s1 : State 179 := ⟨6, Function.update s.cells (-5) (s.cells (-3) - s.cells (-1))⟩
    let s2 : State 179 := ⟨30, s1.cells⟩
    have hs1 : step sp s = some s1 := suv (by simp [sp, hpc])
    have hs1_val : s1.cells (-5) = 0 := by simp [s1, h3, h1]
    have hs2 : step sp s1 = some s2 :=
      tp (src := -5) (ifN := 7) (by simp [sp, s1]) (by linarith)
    refine ⟨2, by omega, s2, stx hs1 (so hs2), rfl, ?_, ?_⟩ <;>
      simp [s2, s1, h1, hC, Function.update_of_ne]
  | succ d ih =>
    intro m hm hmn s hpc h1 h3 hC
    let s1 : State 179 := ⟨6, Function.update s.cells (-5) (s.cells (-3) - s.cells (-1))⟩
    let s2 : State 179 := ⟨7, s1.cells⟩
    let s3 : State 179 := ⟨8, Function.update s2.cells (-4) (s2.cells (-3) * s2.cells (-3))⟩
    let s4 : State 179 := ⟨9, Function.update s3.cells (-5) 12⟩
    let s5 : State 179 := ⟨10, Function.update s4.cells (-4) (s4.cells (-4) * s4.cells (-5))⟩
    let s6 : State 179 := ⟨11, Function.update s5.cells (-5) 1⟩
    let s7 : State 179 := ⟨12, Function.update s6.cells (-4) (s6.cells (-4) + s6.cells (-5))⟩
    let s8 : State 179 := ⟨13, Function.update s7.cells (-4) (s7.cells (-4) * s7.cells (-3))⟩
    let s9 : State 179 := ⟨14, Function.update s8.cells (-4) (s8.cells (-4) + s8.cells (-4))⟩
    have hs1 : step sp s = some s1 := suv (by simp [sp, hpc])
    have hs1_val : s1.cells (-5) = (m : ℝ) - (N : ℝ) := by simp [s1, h3, h1]
    have hs2 : step sp s1 = some s2 :=
      tn (src := -5) (ifP := 30) (by simp [sp, s1])
        (by rw [hs1_val]; exact_mod_cast (by omega : (m : ℤ) - N < 0))
    have hs3 : step sp s2 = some s3 := sm (by simp [sp, s2])
    have hs4 : step sp s3 = some s4 := sc (by simp [sp, s3])
    have hs5 : step sp s4 = some s5 := sm (by simp [sp, s4])
    have hs6 : step sp s5 = some s6 := sc (by simp [sp, s5])
    have hs7 : step sp s6 = some s7 := sa (by simp [sp, s6])
    have hs8 : step sp s7 = some s8 := sm (by simp [sp, s7])
    have hs9 : step sp s8 = some s9 := sa (by simp [sp, s8])
    have hpre : Exec sp 9 s s9 :=
      stx hs1 (stx hs2 (stx hs3 (stx hs4
        (stx hs5 (stx hs6 (stx hs7 (stx hs8 (so hs9))))))))
    have h9_C : s9.cells (-2) = svv (bs m) := by
      simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne, hC]
    have h9_1 : s9.cells (-1) = (N : ℝ) := by
      simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne, h1]
    have h9_3 : s9.cells (-3) = (m : ℝ) := by
      simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne, h3]
    have h9_4 : s9.cells (-4) = (bl m : ℝ) := by
      simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne, h3, bl]
      ring
    obtain ⟨k1, hk1, s10, hmid, h10_pc, h10_C, h10_1, h10_3⟩ :=
      exec_skip_inner (bl m) (bs m) s9 rfl h9_C h9_4
    let s11 : State 179 := ⟨29, Function.update s10.cells (-5) 1⟩
    let s12 : State 179 := ⟨5, Function.update s11.cells (-3) (s11.cells (-3) + s11.cells (-5))⟩
    have hs11 : step sp s10 = some s11 := sc (by simp [sp, h10_pc])
    have hs12 : step sp s11 = some s12 := sa (by simp [sp, s11])
    have hpost : Exec sp 2 s10 s12 := stx hs11 (so hs12)
    have h12_1 : s12.cells (-1) = (N : ℝ) := by simp [s12, s11, h10_1, h9_1, Function.update_of_ne]
    have h12_3 : s12.cells (-3) = ((m + 1 : ℕ) : ℝ) := by
      simp [s12, s11, h10_3, h9_3, Function.update_of_ne]
    have h12_C : s12.cells (-2) = svv (bs (m + 1)) := by
      simp [s12, s11, h10_C, blockStart_succ m hm]
    obtain ⟨k2, hk2, s', htail, hpc', h1', hC'⟩ := ih (m + 1) (by omega) (by omega) s12 rfl h12_1 h12_3 h12_C
    have hbl_le : bl m ≤ bl N := by
      unfold bl
      have : m ≤ N := by omega
      gcongr
    refine ⟨9 + k1 + 2 + k2, ?_, s', ((hpre.trans hmid).trans hpost).trans htail, hpc', h1', hC'⟩
    calc 9 + k1 + 2 + k2 ≤ 9 + (12 * bl m + 3) + 2 + (d * (12 * bl N + 15) + 2) := by omega
      _ ≤ 12 * bl N + 14 + (d * (12 * bl N + 15) + 2) := by omega
      _ ≤ (d + 1) * (12 * bl N + 15) + 2 := by ring_nf; omega

lemma exec_scale (cnt : ℕ) (val : ℝ) :
    ∀ s : State 179, s.pc = 37 → s.cells (-4) = (cnt : ℝ) → s.cells (-7) = val →
      ∃ k ≤ 7 * cnt + 3, ∃ s' : State 179, Exec sp k s s' ∧
        s'.pc = 44 ∧ s'.cells (-7) = val * (1 / 2 : ℝ) ^ cnt ∧
        s'.cells (-1) = s.cells (-1) ∧ s'.cells (-2) = s.cells (-2) ∧
        s'.cells (-6) = s.cells (-6) := by
  induction cnt generalizing val with
  | zero =>
    intro s hpc hcnt hval
    let s1 : State 179 := ⟨38, Function.update s.cells (-5) (s.cells (-5) - s.cells (-5))⟩
    let s2 : State 179 := ⟨39, Function.update s1.cells (-5) (s1.cells (-5) - s1.cells (-4))⟩
    let s3 : State 179 := ⟨44, s2.cells⟩
    have hs1 : step sp s = some s1 := suv (by simp [sp, hpc])
    have hs2 : step sp s1 = some s2 := suv (by simp [sp, s1])
    have hs2_val : s2.cells (-5) = 0 := by simp [s2, s1, hcnt]
    have hs3 : step sp s2 = some s3 :=
      tp (src := -5) (ifN := 40) (by simp [sp, s2]) (by linarith)
    refine ⟨3, by omega, s3, stx hs1 (stx hs2 (so hs3)),
      rfl, by simp [s3, s2, s1, hval, Function.update_of_ne],
      by simp [s3, s2, s1, Function.update_of_ne],
      by simp [s3, s2, s1, Function.update_of_ne],
      by simp [s3, s2, s1, Function.update_of_ne]⟩
  | succ cnt ih =>
    intro s hpc hcnt hval
    let s1 : State 179 := ⟨38, Function.update s.cells (-5) (s.cells (-5) - s.cells (-5))⟩
    let s2 : State 179 := ⟨39, Function.update s1.cells (-5) (s1.cells (-5) - s1.cells (-4))⟩
    let s3 : State 179 := ⟨40, s2.cells⟩
    let s4 : State 179 := ⟨41, Function.update s3.cells (-5) (1 / 2 : ℝ)⟩
    let s5 : State 179 := ⟨42, Function.update s4.cells (-7) (s4.cells (-7) * s4.cells (-5))⟩
    let s6 : State 179 := ⟨43, Function.update s5.cells (-5) 1⟩
    let s7 : State 179 := ⟨37, Function.update s6.cells (-4) (s6.cells (-4) - s6.cells (-5))⟩
    have hs1 : step sp s = some s1 := suv (by simp [sp, hpc])
    have hs2 : step sp s1 = some s2 := suv (by simp [sp, s1])
    have hs2_val : s2.cells (-5) = -((cnt + 1 : ℕ) : ℝ) := by simp [s2, s1, hcnt]
    have hs3 : step sp s2 = some s3 :=
      tn (src := -5) (ifP := 44) (by simp [sp, s2]) (by rw [hs2_val]; push_cast; linarith)
    have hs4 : step sp s3 = some s4 := sc (by simp [sp, s3])
    have hs5 : step sp s4 = some s5 := sm (by simp [sp, s4])
    have hs6 : step sp s5 = some s6 := sc (by simp [sp, s5])
    have hs7 : step sp s6 = some s7 := suv (by simp [sp, s6])
    have hpre : Exec sp 7 s s7 :=
      stx hs1 (stx hs2 (stx hs3
        (stx hs4 (stx hs5 (stx hs6 (so hs7))))))
    have h7_cnt : s7.cells (-4) = (cnt : ℝ) := by simp [s7, s6, s5, s4, s3, s2, s1, hcnt, Function.update_of_ne]
    have h7_val : s7.cells (-7) = val * (1 / 2 : ℝ) := by simp [s7, s6, s5, s4, s3, s2, s1, hval, Function.update_of_ne]
    obtain ⟨k, hk, s', htail, hpc', h7', h1', h2', h6'⟩ := ih (val * (1 / 2 : ℝ)) s7 rfl h7_cnt h7_val
    refine ⟨7 + k, by omega, s', hpre.trans htail, hpc', ?_, ?_, ?_, ?_⟩
    · rw [h7', pow_succ']; ring
    · simp [h1', s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne]
    · simp [h2', s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne]
    · simp [h6', s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne]

lemma exec_decode_bits (base : ℕ) (dest : ℤ) (next : Fin 180)
    (hbase_lt : base + 30 ≤ 180)
    (hprog : ∀ j (hj : j < 30), sp ⟨base + j, by omega⟩ = dp base dest next j)
    (w : ℕ) :
    ∀ (m pos acc : ℕ), m < 2 ^ w →
      ∀ s : State 179, s.pc = ⟨base + 12, by omega⟩ →
        s.cells (-2) = svv pos →
        s.cells (-4) = (w : ℝ) →
        s.cells (-9) = (acc : ℝ) →
        (∀ j (hj : j < w), sd (pos + j) = (encodeNat w m)[j]'(by rw [enl]; exact hj)) →
        ∃ k ≤ 14 * w + 3, ∃ s' : State 179, Exec sp k s s' ∧
          s'.pc = ⟨base + 28, by omega⟩ ∧
          s'.cells (-2) = svv (pos + w) ∧
          s'.cells (-9) = ((acc * 2 ^ w + m : ℕ) : ℝ) ∧
          (∀ r : ℤ, r ≠ -2 → r ≠ -4 → r ≠ -5 → r ≠ -9 → s'.cells r = s.cells r) := by
  induction w with
  | zero =>
    intro m pos acc hm s hpc hC hw hacc _
    have hm0 : m = 0 := by omega
    subst hm0
    let s1 : State 179 := ⟨⟨base + 13, by omega⟩, Function.update s.cells (-5) (s.cells (-5) - s.cells (-5))⟩
    let s2 : State 179 := ⟨⟨base + 14, by omega⟩, Function.update s1.cells (-5) (s1.cells (-5) - s1.cells (-4))⟩
    let s3 : State 179 := ⟨⟨base + 28, by omega⟩, s2.cells⟩
    have hp12 : sp s.pc = dp base dest next 12 := by rw [hpc]; exact hprog 12 (by omega)
    have hp13 : sp s1.pc = dp base dest next 13 := hprog 13 (by omega)
    have hp14 : sp s2.pc = dp base dest next 14 := hprog 14 (by omega)
    have hs1 : step sp s = some s1 := suv (by
      rw [hp12]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 13 < 180)])
    have hs2 : step sp s1 = some s2 := suv (by
      rw [hp13]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 14 < 180)])
    have hs2_val : s2.cells (-5) = 0 := by simp [s2, s1, hw]
    have hs3 : step sp s2 = some s3 := tp (src := -5)
      (ifN := ⟨(base + 15) % 180, Nat.mod_lt _ (by norm_num)⟩)
      (by rw [hp14]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 28 < 180)])
      (by linarith)
    refine ⟨3, by omega, s3, stx hs1 (stx hs2 (so hs3)),
      rfl, by simp [s3, s2, s1, hC, Function.update_of_ne],
      by simp [s3, s2, s1, hacc, Function.update_of_ne],
      fun r _ _ h5 _ => by simp [s3, s2, s1, Function.update_of_ne h5]⟩
  | succ w ih =>
    intro m pos acc hm s hpc hC hw hacc hdig
    have hm_mod : m % 2 ^ w < 2 ^ w := Nat.mod_lt m (Nat.pow_pos (by norm_num))
    have hm_div : m / 2 ^ w = 0 ∨ m / 2 ^ w = 1 := by
      have hm' : m < 2 ^ w * 2 := by rw [← pow_succ]; exact hm
      have hlt2 : m / 2 ^ w < 2 := Nat.div_lt_of_lt_mul hm'
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt2) with hlt1 | heq1
      · left; exact Nat.lt_one_iff.mp hlt1
      · right; exact heq1
    have hdig_head : sd pos = if m / 2 ^ w = 0 then 1 else 2 := by
      have h0 := hdig 0 (by omega)
      simp only [add_zero, encodeNat, List.getElem_cons_zero] at h0
      exact h0
    have hdig_tail : ∀ j (hj : j < w), sd (pos + 1 + j) =
        (encodeNat w (m % 2 ^ w))[j]'(by rw [enl]; exact hj) := by
      intro j hj
      have hj1 := hdig (j + 1) (by omega)
      rw [show pos + (j + 1) = pos + 1 + j by omega] at hj1
      simpa [encodeNat] using hj1
    have h4C : 4 * svv pos = (sd pos : ℝ) + svv (pos + 1) := fms pos
    have hbounds := streamVal_bounds (pos + 1)
    let s1 : State 179 := ⟨⟨base + 13, by omega⟩, Function.update s.cells (-5) (s.cells (-5) - s.cells (-5))⟩
    let s2 : State 179 := ⟨⟨base + 14, by omega⟩, Function.update s1.cells (-5) (s1.cells (-5) - s1.cells (-4))⟩
    let s3 : State 179 := ⟨⟨base + 15, by omega⟩, s2.cells⟩
    let s4 : State 179 := ⟨⟨base + 16, by omega⟩, Function.update s3.cells (-9) (s3.cells (-9) + s3.cells (-9))⟩
    let s5 : State 179 := ⟨⟨base + 17, by omega⟩, Function.update s4.cells (-5) 4⟩
    let s6 : State 179 := ⟨⟨base + 18, by omega⟩, Function.update s5.cells (-2) (s5.cells (-2) * s5.cells (-5))⟩
    let s7 : State 179 := ⟨⟨base + 19, by omega⟩, Function.update s6.cells (-5) 2⟩
    let s8 : State 179 := ⟨⟨base + 20, by omega⟩, Function.update s7.cells (-5) (s7.cells (-2) - s7.cells (-5))⟩
    have hs1 : step sp s = some s1 := suv (by
      rw [hpc, hprog 12 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 13 < 180)])
    have hs2 : step sp s1 = some s2 := suv (by
      rw [hprog 13 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 14 < 180)])
    have hs2_val : s2.cells (-5) = -((w + 1 : ℕ) : ℝ) := by simp [s2, s1, hw]
    have hs3 : step sp s2 = some s3 := tn (src := -5)
      (ifP := ⟨(base + 28) % 180, Nat.mod_lt _ (by norm_num)⟩)
      (by rw [hprog 14 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 15 < 180)])
      (by rw [hs2_val]; push_cast; linarith)
    have hs4 : step sp s3 = some s4 := sa (by
      rw [hprog 15 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 16 < 180)])
    have hs5 : step sp s4 = some s5 := sc (by
      rw [hprog 16 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 17 < 180)])
    have hs6 : step sp s5 = some s6 := sm (by
      rw [hprog 17 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 18 < 180)])
    have hs7 : step sp s6 = some s7 := sc (by
      rw [hprog 18 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 19 < 180)])
    have hs8 : step sp s7 = some s8 := suv (by
      rw [hprog 19 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 20 < 180)])
    have hpre : Exec sp 8 s s8 :=
      stx hs1 (stx hs2 (stx hs3 (stx hs4
        (stx hs5 (stx hs6 (stx hs7 (so hs8)))))))
    have hs8_C : s8.cells (-2) = 4 * svv pos := by
      simp [s8, s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne, hC]; ring
    have hs8_val : s8.cells (-5) = 4 * svv pos - 2 := by
      simp [s8, s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne, hC]; ring
    have hs8_acc : s8.cells (-9) = ((2 * acc : ℕ) : ℝ) := by
      simp [s8, s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne, hacc]; ring
    have hs8_w : s8.cells (-4) = ((w + 1 : ℕ) : ℝ) := by
      simp [s8, s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne, hw]
    rcases hm_div with hdiv0 | hdiv1
    · have hd1 : sd pos = 1 := by simp [hdig_head, hdiv0]
      have htest : s8.cells (-5) < 0 := by rw [hs8_val, h4C, hd1]; norm_num; linarith [hbounds.2]
      let s9 : State 179 := ⟨⟨base + 21, by omega⟩, s8.cells⟩
      let s10 : State 179 := ⟨⟨base + 22, by omega⟩, Function.update s9.cells (-5) 1⟩
      let s11 : State 179 := ⟨⟨base + 26, by omega⟩, Function.update s10.cells (-2) (s10.cells (-2) - s10.cells (-5))⟩
      let s12 : State 179 := ⟨⟨base + 27, by omega⟩, Function.update s11.cells (-5) 1⟩
      let s13 : State 179 := ⟨⟨base + 12, by omega⟩, Function.update s12.cells (-4) (s12.cells (-4) - s12.cells (-5))⟩
      have hs9 : step sp s8 = some s9 := tn (src := -5)
        (ifP := ⟨(base + 23) % 180, Nat.mod_lt _ (by norm_num)⟩)
        (by rw [hprog 20 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 21 < 180)]) htest
      have hs10 : step sp s9 = some s10 := sc (by
        rw [hprog 21 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 22 < 180)])
      have hs11 : step sp s10 = some s11 := suv (by
        rw [hprog 22 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 26 < 180)])
      have hs12 : step sp s11 = some s12 := sc (by
        rw [hprog 26 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 27 < 180)])
      have hs13 : step sp s12 = some s13 := suv (by
        rw [hprog 27 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 12 < 180)])
      have hmid : Exec sp 5 s8 s13 :=
        stx hs9 (stx hs10 (stx hs11 (stx hs12 (so hs13))))
      have h13_C : s13.cells (-2) = svv (pos + 1) := by
        simp [s13, s12, s11, s10, s9, Function.update_of_ne, hs8_C, h4C, hd1]
      have h13_w : s13.cells (-4) = (w : ℝ) := by
        simp [s13, s12, s11, s10, s9, Function.update_of_ne, hs8_w]
      have h13_acc : s13.cells (-9) = ((2 * acc : ℕ) : ℝ) := by
        simp [s13, s12, s11, s10, s9, Function.update_of_ne, hs8_acc]
      obtain ⟨k, hk, s', htail, hpc', hC', hacc', hrest⟩ :=
        ih (m % 2 ^ w) (pos + 1) (2 * acc) hm_mod s13 rfl h13_C h13_w h13_acc hdig_tail
      refine ⟨13 + k, by omega, s', (hpre.trans hmid).trans htail, hpc', ?_, ?_, ?_⟩
      · rw [hC', show pos + 1 + w = pos + (w + 1) by omega]
      · rw [hacc']
        have heq : 2 * acc * 2 ^ w + m % 2 ^ w = acc * 2 ^ (w + 1) + m := by
          have h1 : m = 2 ^ w * (m / 2 ^ w) + m % 2 ^ w := (Nat.div_add_mod m (2 ^ w)).symm
          rw [hdiv0, mul_zero, zero_add] at h1
          rw [pow_succ']; ring_nf; omega
        rw [heq]
      · intro r hr2 hr4 hr5 hr9
        rw [hrest r hr2 hr4 hr5 hr9]
        simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          Function.update_of_ne hr2, Function.update_of_ne hr4,
          Function.update_of_ne hr5, Function.update_of_ne hr9]
    · have hd2 : sd pos = 2 := by simp [hdig_head, hdiv1]
      have htest : ¬ s8.cells (-5) < 0 := by rw [hs8_val, h4C, hd2]; norm_num; linarith [hbounds.1]
      let s9 : State 179 := ⟨⟨base + 23, by omega⟩, s8.cells⟩
      let s10 : State 179 := ⟨⟨base + 24, by omega⟩, Function.update s9.cells (-2) (s9.cells (-5))⟩
      let s11 : State 179 := ⟨⟨base + 25, by omega⟩, Function.update s10.cells (-5) 1⟩
      let s12 : State 179 := ⟨⟨base + 26, by omega⟩, Function.update s11.cells (-9) (s11.cells (-9) + s11.cells (-5))⟩
      let s13 : State 179 := ⟨⟨base + 27, by omega⟩, Function.update s12.cells (-5) 1⟩
      let s14 : State 179 := ⟨⟨base + 12, by omega⟩, Function.update s13.cells (-4) (s13.cells (-4) - s13.cells (-5))⟩
      have hs9 : step sp s8 = some s9 := tp (src := -5)
        (ifN := ⟨(base + 21) % 180, Nat.mod_lt _ (by norm_num)⟩)
        (by rw [hprog 20 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 23 < 180)]) htest
      have hs10 : step sp s9 = some s10 := cp (by
        rw [hprog 23 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 24 < 180)])
      have hs11 : step sp s10 = some s11 := sc (by
        rw [hprog 24 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 25 < 180)])
      have hs12 : step sp s11 = some s12 := sa (by
        rw [hprog 25 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 26 < 180)])
      have hs13 : step sp s12 = some s13 := sc (by
        rw [hprog 26 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 27 < 180)])
      have hs14 : step sp s13 = some s14 := suv (by
        rw [hprog 27 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 12 < 180)])
      have hmid : Exec sp 6 s8 s14 :=
        stx hs9 (stx hs10 (stx hs11
          (stx hs12 (stx hs13 (so hs14)))))
      have h14_C : s14.cells (-2) = svv (pos + 1) := by
        simp [s14, s13, s12, s11, s10, s9, Function.update_of_ne, hs8_val, h4C, hd2]
      have h14_w : s14.cells (-4) = (w : ℝ) := by
        simp [s14, s13, s12, s11, s10, s9, Function.update_of_ne, hs8_w]
      have h14_acc : s14.cells (-9) = ((2 * acc + 1 : ℕ) : ℝ) := by
        simp [s14, s13, s12, s11, s10, s9, Function.update_of_ne, hs8_acc]
      obtain ⟨k, hk, s', htail, hpc', hC', hacc', hrest⟩ :=
        ih (m % 2 ^ w) (pos + 1) (2 * acc + 1) hm_mod s14 rfl h14_C h14_w h14_acc hdig_tail
      refine ⟨14 + k, by omega, s', (hpre.trans hmid).trans htail, hpc', ?_, ?_, ?_⟩
      · rw [hC', show pos + 1 + w = pos + (w + 1) by omega]
      · rw [hacc']
        have heq : (2 * acc + 1) * 2 ^ w + m % 2 ^ w = acc * 2 ^ (w + 1) + m := by
          have h1 : m = 2 ^ w * 1 + m % 2 ^ w := by
            have := (Nat.div_add_mod m (2 ^ w)).symm
            rwa [hdiv1] at this
          calc (2 * acc + 1) * 2 ^ w + m % 2 ^ w
              = acc * (2 * 2 ^ w) + (2 ^ w * 1 + m % 2 ^ w) := by ring
            _ = acc * 2 ^ (w + 1) + m := by rw [← pow_succ', ← h1]
        rw [heq]
      · intro r hr2 hr4 hr5 hr9
        rw [hrest r hr2 hr4 hr5 hr9]
        simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          Function.update_of_ne hr2, Function.update_of_ne hr4,
          Function.update_of_ne hr5, Function.update_of_ne hr9]

lemma exec_decode (base : ℕ) (dest : ℤ) (next : Fin 180)
    (hdest : dest = -10 ∨ dest = -11)
    (hbase_lt : base + 30 ≤ 180)
    (hprog : ∀ j (hj : j < 30), sp ⟨base + j, by omega⟩ = dp base dest next j)
    (w pos : ℕ) (z : ℤ) (hz : |z| < (2 : ℤ) ^ w)
    (s : State 179) (hpc : s.pc = ⟨base, by omega⟩)
    (hC : s.cells (-2) = svv pos) (hw : s.cells (-6) = (w : ℝ))
    (hdig : ∀ j (hj : j < 1 + w), sd (pos + j) = (encodeInt w z)[j]'(by rw [eil]; exact hj)) :
    ∃ k ≤ 14 * w + 15, ∃ s' : State 179, Exec sp k s s' ∧
      s'.pc = next ∧
      s'.cells (-2) = svv (pos + (1 + w)) ∧
      s'.cells dest = (z : ℝ) * s.cells (-7) ∧
      (∀ r : ℤ, r ≠ dest → r ≠ -2 → r ≠ -4 → r ≠ -5 → r ≠ -8 → r ≠ -9 → s'.cells r = s.cells r) := by
  have hm : z.natAbs < 2 ^ w := by exact_mod_cast (by simpa [Int.natCast_natAbs] using hz : (z.natAbs : ℤ) < 2 ^ w)
  have h4C : 4 * svv pos = (sd pos : ℝ) + svv (pos + 1) := fms pos
  have hbounds := streamVal_bounds (pos + 1)
  have hdig0 : sd pos = if 0 ≤ z then 1 else 2 := by
    have h0 := hdig 0 (by omega)
    simpa [encodeInt] using h0
  have hdig_tail : ∀ j (hj : j < w), sd (pos + 1 + j) =
      (encodeNat w z.natAbs)[j]'(by rw [enl]; exact hj) := by
    intro j hj
    have hj1 := hdig (j + 1) (by omega)
    rw [show pos + (j + 1) = pos + 1 + j by omega] at hj1
    simpa [encodeInt] using hj1
  let s1 : State 179 := ⟨⟨base + 1, by omega⟩, Function.update s.cells (-5) 4⟩
  let s2 : State 179 := ⟨⟨base + 2, by omega⟩, Function.update s1.cells (-2) (s1.cells (-2) * s1.cells (-5))⟩
  let s3 : State 179 := ⟨⟨base + 3, by omega⟩, Function.update s2.cells (-5) 2⟩
  let s4 : State 179 := ⟨⟨base + 4, by omega⟩, Function.update s3.cells (-5) (s3.cells (-2) - s3.cells (-5))⟩
  have hpc0 : s.pc = ⟨base + 0, by omega⟩ := hpc
  have hs1 : step sp s = some s1 := sc (by
    rw [hpc0, hprog 0 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 1 < 180)])
  have hs2 : step sp s1 = some s2 := sm (by
    rw [hprog 1 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 2 < 180)])
  have hs3 : step sp s2 = some s3 := sc (by
    rw [hprog 2 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 3 < 180)])
  have hs4 : step sp s3 = some s4 := suv (by
    rw [hprog 3 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 4 < 180)])
  have hpre : Exec sp 4 s s4 :=
    stx hs1 (stx hs2 (stx hs3 (so hs4)))
  have hs4_C : s4.cells (-2) = 4 * svv pos := by
    simp [s4, s3, s2, s1, Function.update_of_ne, hC]; ring
  have hs4_val : s4.cells (-5) = 4 * svv pos - 2 := by
    simp [s4, s3, s2, s1, Function.update_of_ne, hC]; ring
  have hmid : ∃ k ≤ 6, ∃ s_mid : State 179, Exec sp k s4 s_mid ∧
      s_mid.pc = ⟨base + 12, by omega⟩ ∧
      s_mid.cells (-2) = svv (pos + 1) ∧
      s_mid.cells (-4) = (w : ℝ) ∧
      s_mid.cells (-9) = ((0 : ℕ) : ℝ) ∧
      s_mid.cells (-8) = (if 0 ≤ z then (1 : ℝ) else -1) ∧
      (∀ r : ℤ, r ≠ -2 → r ≠ -4 → r ≠ -5 → r ≠ -8 → r ≠ -9 → s_mid.cells r = s.cells r) := by
    by_cases hz_nonneg : 0 ≤ z
    · have hd1 : sd pos = 1 := by simp [hdig0, hz_nonneg]
      have htest : s4.cells (-5) < 0 := by rw [hs4_val, h4C, hd1]; norm_num; linarith [hbounds.2]
      let s5 : State 179 := ⟨⟨base + 5, by omega⟩, s4.cells⟩
      let s6 : State 179 := ⟨⟨base + 6, by omega⟩, Function.update s5.cells (-5) 1⟩
      let s7 : State 179 := ⟨⟨base + 7, by omega⟩, Function.update s6.cells (-2) (s6.cells (-2) - s6.cells (-5))⟩
      let s8 : State 179 := ⟨⟨base + 10, by omega⟩, Function.update s7.cells (-8) 1⟩
      let s9 : State 179 := ⟨⟨base + 11, by omega⟩, Function.update s8.cells (-9) 0⟩
      let s10 : State 179 := ⟨⟨base + 12, by omega⟩, Function.update s9.cells (-4) (s9.cells (-6))⟩
      have hs5 : step sp s4 = some s5 := tn (src := -5)
        (ifP := ⟨(base + 8) % 180, Nat.mod_lt _ (by norm_num)⟩)
        (by rw [hprog 4 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 5 < 180)]) htest
      have hs6 : step sp s5 = some s6 := sc (by
        rw [hprog 5 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 6 < 180)])
      have hs7 : step sp s6 = some s7 := suv (by
        rw [hprog 6 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 7 < 180)])
      have hs8 : step sp s7 = some s8 := sc (by
        rw [hprog 7 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 10 < 180)])
      have hs9 : step sp s8 = some s9 := sc (by
        rw [hprog 10 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 11 < 180)])
      have hs10 : step sp s9 = some s10 := cp (by
        rw [hprog 11 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 12 < 180)])
      refine ⟨6, by omega, s10,
        stx hs5 (stx hs6 (stx hs7
          (stx hs8 (stx hs9 (so hs10))))),
        rfl,
        by simp [s10, s9, s8, s7, s6, s5, Function.update_of_ne, hs4_C, h4C, hd1],
        by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne, hw],
        by simp [s10, s9, Function.update_of_ne],
        by simp [s10, s9, s8, hz_nonneg, Function.update_of_ne],
        fun r hr2 hr4 hr5 hr8 hr9 => by
          simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
            Function.update_of_ne hr2, Function.update_of_ne hr4,
            Function.update_of_ne hr5, Function.update_of_ne hr8, Function.update_of_ne hr9]⟩
    · have hd2 : sd pos = 2 := by simp [hdig0, hz_nonneg]
      have htest : ¬ s4.cells (-5) < 0 := by rw [hs4_val, h4C, hd2]; norm_num; linarith [hbounds.1]
      let s5 : State 179 := ⟨⟨base + 8, by omega⟩, s4.cells⟩
      let s6 : State 179 := ⟨⟨base + 9, by omega⟩, Function.update s5.cells (-2) (s5.cells (-5))⟩
      let s7 : State 179 := ⟨⟨base + 10, by omega⟩, Function.update s6.cells (-8) (-1)⟩
      let s8 : State 179 := ⟨⟨base + 11, by omega⟩, Function.update s7.cells (-9) 0⟩
      let s9 : State 179 := ⟨⟨base + 12, by omega⟩, Function.update s8.cells (-4) (s8.cells (-6))⟩
      have hs5 : step sp s4 = some s5 := tp (src := -5)
        (ifN := ⟨(base + 5) % 180, Nat.mod_lt _ (by norm_num)⟩)
        (by rw [hprog 4 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 8 < 180)]) htest
      have hs6 : step sp s5 = some s6 := cp (by
        rw [hprog 8 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 9 < 180)])
      have hs7 : step sp s6 = some s7 := sc (by
        rw [hprog 9 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 10 < 180)])
      have hs8 : step sp s7 = some s8 := sc (by
        rw [hprog 10 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 11 < 180)])
      have hs9 : step sp s8 = some s9 := cp (by
        rw [hprog 11 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 12 < 180)])
      refine ⟨5, by omega, s9,
        stx hs5 (stx hs6 (stx hs7 (stx hs8 (so hs9)))),
        rfl,
        by simp [s9, s8, s7, s6, s5, Function.update_of_ne, hs4_val, h4C, hd2],
        by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne, hw],
        by simp [s9, s8, Function.update_of_ne],
        by simp [s9, s8, s7, hz_nonneg, Function.update_of_ne],
        fun r hr2 hr4 hr5 hr8 hr9 => by
          simp [s9, s8, s7, s6, s5, s4, s3, s2, s1,
            Function.update_of_ne hr2, Function.update_of_ne hr4,
            Function.update_of_ne hr5, Function.update_of_ne hr8, Function.update_of_ne hr9]⟩
  obtain ⟨k1, hk1, s_mid, hex_mid, hmid_pc, hmid_C, hmid_w, hmid_acc, hmid_sign, hmid_rest⟩ := hmid
  obtain ⟨k2, hk2, s_bits, hex_bits, hbits_pc, hbits_C, hbits_acc, hbits_rest⟩ :=
    exec_decode_bits base dest next hbase_lt hprog w z.natAbs (pos + 1) 0 hm s_mid hmid_pc hmid_C hmid_w hmid_acc hdig_tail
  let s_f1 : State 179 := ⟨⟨base + 29, by omega⟩, Function.update s_bits.cells dest (s_bits.cells (-8) * s_bits.cells (-9))⟩
  let s_f2 : State 179 := ⟨next, Function.update s_f1.cells dest (s_f1.cells dest * s_f1.cells (-7))⟩
  have hsf1 : step sp s_bits = some s_f1 := sm (by
    rw [hbits_pc, hprog 28 (by omega)]; simp [dp, Nat.mod_eq_of_lt (by omega : base + 29 < 180)])
  have hsf2 : step sp s_f1 = some s_f2 := sm (by
    rw [hprog 29 (by omega)]; simp [dp])
  have hpost : Exec sp 2 s_bits s_f2 := stx hsf1 (so hsf2)
  refine ⟨4 + k1 + k2 + 2, by omega, s_f2, ((hpre.trans hex_mid).trans hex_bits).trans hpost,
    rfl, ?_, ?_, ?_⟩
  · have hnd : (-2 : ℤ) ≠ dest := by rcases hdest with rfl | rfl <;> decide
    simp [s_f2, s_f1, Function.update_of_ne hnd, hbits_C, add_assoc]
  · have hn7 : (-7 : ℤ) ≠ dest := by rcases hdest with rfl | rfl <;> decide
    have h7_bits : s_bits.cells (-7) = s.cells (-7) := by
      rw [hbits_rest (-7) (by decide) (by decide) (by decide) (by decide)]
      exact hmid_rest (-7) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h8_bits : s_bits.cells (-8) = if 0 ≤ z then (1 : ℝ) else -1 := by
      rw [hbits_rest (-8) (by decide) (by decide) (by decide) (by decide), hmid_sign]
    simp only [s_f2, s_f1, Function.update_self, Function.update_of_ne hn7, h7_bits, h8_bits, hbits_acc,
      zero_mul, zero_add]
    have hz_eq : (if 0 ≤ z then (1 : ℝ) else -1) * (z.natAbs : ℝ) = (z : ℝ) := by
      by_cases hz0 : 0 ≤ z
      · simp only [hz0, ↓reduceIte, one_mul]
        have hposZ : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz0
        rw [← Int.cast_natCast z.natAbs, hposZ]
      · simp only [hz0, ↓reduceIte, neg_one_mul]
        have hlt : z < 0 := by omega
        have hnegZ : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hlt.le
        have hnegR : (z.natAbs : ℝ) = -(z : ℝ) := by
          rw [← Int.cast_natCast z.natAbs, hnegZ]; push_cast; ring
        rw [hnegR]; ring
    rw [hz_eq]
  · intro r hrd hr2 hr4 hr5 hr8 hr9
    simp [s_f2, s_f1, Function.update_of_ne hrd, hbits_rest r hr2 hr4 hr5 hr9,
      hmid_rest r hr2 hr4 hr5 hr8 hr9]

lemma exec_push (base : ℕ) (src : ℤ) (next : Fin 180)
    (_hsrc : src = -12 ∨ src = -11 ∨ src = -10)
    (hbase_lt : base + 14 ≤ 180)
    (hprog : ∀ j (hj : j < 14), sp ⟨base + j, by omega⟩ = pp base src next j)
    (s : State 179) (hpc : s.pc = ⟨base, by omega⟩) :
    ∃ s' : State 179, Exec sp 14 s s' ∧
      s'.pc = next ∧ s'.cells 1 = s.cells src ∧
      (∀ j : ℤ, 1 ≤ j → s'.cells (j + 1) = s.cells j) ∧
      (∀ r : ℤ, -12 ≤ r → r ≤ -1 → s'.cells r = s.cells r) := by
  let s1 : State 179 := ⟨⟨base + 1, by omega⟩, fun i => s.cells (i - 1)⟩
  let s2 : State 179 := ⟨⟨base + 2, by omega⟩, Function.update s1.cells 1 (s1.cells (src + 1))⟩
  let s3 : State 179 := ⟨⟨base + 3, by omega⟩, Function.update s2.cells (-12) (s2.cells (-11))⟩
  let s4 : State 179 := ⟨⟨base + 4, by omega⟩, Function.update s3.cells (-11) (s3.cells (-10))⟩
  let s5 : State 179 := ⟨⟨base + 5, by omega⟩, Function.update s4.cells (-10) (s4.cells (-9))⟩
  let s6 : State 179 := ⟨⟨base + 6, by omega⟩, Function.update s5.cells (-9) (s5.cells (-8))⟩
  let s7 : State 179 := ⟨⟨base + 7, by omega⟩, Function.update s6.cells (-8) (s6.cells (-7))⟩
  let s8 : State 179 := ⟨⟨base + 8, by omega⟩, Function.update s7.cells (-7) (s7.cells (-6))⟩
  let s9 : State 179 := ⟨⟨base + 9, by omega⟩, Function.update s8.cells (-6) (s8.cells (-5))⟩
  let s10 : State 179 := ⟨⟨base + 10, by omega⟩, Function.update s9.cells (-5) (s9.cells (-4))⟩
  let s11 : State 179 := ⟨⟨base + 11, by omega⟩, Function.update s10.cells (-4) (s10.cells (-3))⟩
  let s12 : State 179 := ⟨⟨base + 12, by omega⟩, Function.update s11.cells (-3) (s11.cells (-2))⟩
  let s13 : State 179 := ⟨⟨base + 13, by omega⟩, Function.update s12.cells (-2) (s12.cells (-1))⟩
  let s14 : State 179 := ⟨next, Function.update s13.cells (-1) (s13.cells 0)⟩
  have hpc0 : s.pc = ⟨base + 0, by omega⟩ := hpc
  have hs1 : step sp s = some s1 := step_shift_false (by
    rw [hpc0, hprog 0 (by omega)]; simp [pp, Nat.mod_eq_of_lt (by omega : base + 1 < 180)])
  have hs2 : step sp s1 = some s2 := cp (by
    rw [hprog 1 (by omega)]; simp [pp, Nat.mod_eq_of_lt (by omega : base + 2 < 180)])
  have hs3 : step sp s2 = some s3 := cp (by
    rw [hprog 2 (by omega)]; simp [pp, Nat.mod_eq_of_lt (by omega : base + 3 < 180)])
  have hs4 : step sp s3 = some s4 := cp (by
    rw [hprog 3 (by omega)]; simp [pp, Nat.mod_eq_of_lt (by omega : base + 4 < 180)])
  have hs5 : step sp s4 = some s5 := cp (by
    rw [hprog 4 (by omega)]; simp [pp, Nat.mod_eq_of_lt (by omega : base + 5 < 180)])
  have hs6 : step sp s5 = some s6 := cp (by
    rw [hprog 5 (by omega)]; simp [pp, Nat.mod_eq_of_lt (by omega : base + 6 < 180)])
  have hs7 : step sp s6 = some s7 := cp (by
    rw [hprog 6 (by omega)]; simp [pp, Nat.mod_eq_of_lt (by omega : base + 7 < 180)])
  have hs8 : step sp s7 = some s8 := cp (by
    rw [hprog 7 (by omega)]; simp [pp, Nat.mod_eq_of_lt (by omega : base + 8 < 180)])
  have hs9 : step sp s8 = some s9 := cp (by
    rw [hprog 8 (by omega)]; simp [pp, Nat.mod_eq_of_lt (by omega : base + 9 < 180)])
  have hs10 : step sp s9 = some s10 := cp (by
    rw [hprog 9 (by omega)]; simp [pp, Nat.mod_eq_of_lt (by omega : base + 10 < 180)])
  have hs11 : step sp s10 = some s11 := cp (by
    rw [hprog 10 (by omega)]; simp [pp, Nat.mod_eq_of_lt (by omega : base + 11 < 180)])
  have hs12 : step sp s11 = some s12 := cp (by
    rw [hprog 11 (by omega)]; simp [pp, Nat.mod_eq_of_lt (by omega : base + 12 < 180)])
  have hs13 : step sp s12 = some s13 := cp (by
    rw [hprog 12 (by omega)]; simp [pp, Nat.mod_eq_of_lt (by omega : base + 13 < 180)])
  have hs14 : step sp s13 = some s14 := cp (by
    rw [hprog 13 (by omega)]; simp [pp])
  refine ⟨s14,
    stx hs1 (stx hs2 (stx hs3 (stx hs4
      (stx hs5 (stx hs6 (stx hs7 (stx hs8
        (stx hs9 (stx hs10 (stx hs11
          (stx hs12 (stx hs13 (so hs14))))))))))))),
    rfl, ?_, ?_, ?_⟩
  · simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne]
  · intro j hj
    dsimp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
    repeat rw [Function.update_of_ne (by omega)]
    simp
  · intro r hr1 hr2
    interval_cases r <;> simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne]

lemma flatMap_const_len_getElem {α β : Type*} (l : List α) (f : α → List β) (P : ℕ)
    (hf : ∀ x ∈ l, (f x).length = P) (i j : ℕ) (hi : i < l.length) (hj : j < P) :
    (l.flatMap f)[i * P + j]'(by
      have hlen : (l.flatMap f).length = l.length * P := by
        rw [List.length_flatMap]
        have : l.map (fun x => (f x).length) = List.replicate l.length P :=
          List.ext_getElem (by simp) (fun k hk1 hk2 => by simp [hf _ (List.getElem_mem _)])
        rw [this, List.sum_replicate, smul_eq_mul]
      rw [hlen]
      nlinarith) = (f (l[i]'hi))[j]'(by rw [hf _ (List.getElem_mem _)]; exact hj) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hfx : (f x).length = P := hf x (by simp)
    cases i with
    | zero =>
      simp only [Nat.zero_mul, zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [hfx]; exact hj)]
    | succ i =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hfx]; nlinarith)]
      have hsub : (i + 1) * P + j - (f x).length = i * P + j := by rw [hfx]; ring_nf; omega
      simp only [hsub]
      exact ih (fun y hy => hf y (by simp [hy])) i (by simp at hi; omega)

lemma blockDigits_getElem (N k j : ℕ) (hk : k < N) (hj : j < 2 * (1 + 12 * N ^ 2)) :
    (blockDigits N)[(N - 1 - k) * (2 * (1 + 12 * N ^ 2)) + j]'(by
      rw [bdl, bl]
      nlinarith [show N - 1 - k < N by omega]) =
    (encodeInt (12 * N ^ 2) (goodA N ⟨k, hk⟩) ++ encodeInt (12 * N ^ 2) (goodB N ⟨k, hk⟩))[j]'(by
      simp [eil]; omega) := by
  unfold blockDigits
  have hrev_len : (List.finRange N).reverse.length = N := by simp
  have hrev_get : (List.finRange N).reverse[N - 1 - k]'(by rw [hrev_len]; omega) = ⟨k, hk⟩ := by
    rw [List.getElem_reverse]
    simp [show N - 1 - (N - 1 - k) = k by omega]
  have h := flatMap_const_len_getElem (List.finRange N).reverse
    (fun i => encodeInt (12 * N ^ 2) (goodA N i) ++ encodeInt (12 * N ^ 2) (goodB N i))
    (2 * (1 + 12 * N ^ 2))
    (fun i _ => by simp [eil, two_mul])
    (N - 1 - k) j (by rw [hrev_len]; omega) hj
  simpa [hrev_get] using h

lemma decodeProg_48 : ∀ j (hj : j < 30), sp ⟨48 + j, by omega⟩ = dp 48 (-10) 78 j := by
  intro j hj
  simp only [sp]
  split_ifs <;> first | omega | simp

lemma decodeProg_78 : ∀ j (hj : j < 30), sp ⟨78 + j, by omega⟩ = dp 78 (-11) 108 j := by
  intro j hj
  simp only [sp]
  split_ifs <;> first | omega | simp

lemma pushProg_121 : ∀ j (hj : j < 14), sp ⟨121 + j, by omega⟩ = pp 121 (-12) 135 j := by
  intro j hj
  simp only [sp]
  split_ifs <;> first | omega | simp

lemma pushProg_135 : ∀ j (hj : j < 14), sp ⟨135 + j, by omega⟩ = pp 135 (-11) 149 j := by
  intro j hj
  simp only [sp]
  split_ifs <;> first | omega | simp

lemma pushProg_149 : ∀ j (hj : j < 14), sp ⟨149 + j, by omega⟩ = pp 149 (-10) 163 j := by
  intro j hj
  simp only [sp]
  split_ifs <;> first | omega | simp

set_option maxHeartbeats 800000 in
lemma exec_point_loop (N : ℕ) (hN : 0 < N) :
    ∀ k : ℕ, k ≤ N →
      let q : Fin N → Space := fun i =>
        stereo ((goodA N i : ℝ) / (2 : ℝ) ^ (8 * N ^ 2)) ((goodB N i : ℝ) / (2 : ℝ) ^ (8 * N ^ 2))
      ∀ s : State 179, s.pc = 45 →
        s.cells (-1) = (N : ℝ) →
        s.cells (-3) = (k : ℝ) →
        s.cells (-6) = ((12 * N ^ 2 : ℕ) : ℝ) →
        s.cells (-7) = (1 / 2 : ℝ) ^ (8 * N ^ 2) →
        s.cells (-2) = svv (bs N + (N - k) * (2 * (1 + 12 * N ^ 2))) →
        (∀ (r : ℕ) (hr : r < N - k), ∀ j : Fin 3,
          s.cells (Int.ofNat (1 + 3 * r + j.val)) = q ⟨k + r, by omega⟩ j) →
        ∃ steps ≤ k * (28 * (12 * N ^ 2) + 95) + 3, ∃ s' : State 179,
          Exec sp steps s s' ∧
          s'.pc = 179 ∧
          ∀ (i : Fin N) (j : Fin 3),
            q i j = s'.cells (Int.ofNat (1 + 3 * i.val + j.val)) := by
  intro k hk q
  induction k with
  | zero =>
    intro s hpc h1 h3 h6 h7 hC hout
    let s1 : State 179 := ⟨46, Function.update s.cells (-5) (s.cells (-5) - s.cells (-5))⟩
    let s2 : State 179 := ⟨47, Function.update s1.cells (-5) (s1.cells (-5) - s1.cells (-3))⟩
    let s3 : State 179 := ⟨179, s2.cells⟩
    have hs1 : step sp s = some s1 := suv (by simp [sp, hpc])
    have hs2 : step sp s1 = some s2 := suv (by simp [sp, s1])
    have hs2_val : s2.cells (-5) = 0 := by simp [s2, s1, h3]
    have hs3 : step sp s2 = some s3 :=
      tp (src := -5) (ifN := 48) (by simp [sp, s2]) (by linarith)
    refine ⟨3, by omega, s3, stx hs1 (stx hs2 (so hs3)), rfl, ?_⟩
    intro i j
    have hi := hout i.val (by omega) j
    have hfin : (⟨0 + i.val, by omega⟩ : Fin N) = i := Fin.ext (by simp)
    rw [hfin] at hi
    rw [← hi]
    simp [s3, s2, s1, Function.update_of_ne (by omega : (1 + 3 * ↑↑i + ↑↑j : ℤ) ≠ -5)]
  | succ k ih =>
    intro s hpc h1 h3 h6 h7 hC hout
    have h1_le_N : 1 ≤ N := hN
    let W := 12 * N ^ 2
    let P := 2 * (1 + W)
    let pos := bs N + (N - (k + 1)) * P
    have hk_lt : k < N := by omega
    have hbound := gbo hN ⟨k, hk_lt⟩
    have hdigA : ∀ j (hj : j < 1 + W), sd (pos + j) =
        (encodeInt W (goodA N ⟨k, hk_lt⟩))[j]'(by rw [eil]; exact hj) := by
      intro j hj
      have hj' : j < 1 + 12 * N ^ 2 := hj
      have hpos_eq : pos + j = bs N + ((N - 1 - k) * P + j) := by
        dsimp [pos]; rw [show N - (k + 1) = N - 1 - k by omega]; ring
      have hP : P = 2 * (1 + 12 * N ^ 2) := rfl
      rw [hpos_eq, streamDigit_eq h1_le_N (by unfold bl; rw [hP]; nlinarith [show N - 1 - k + 1 ≤ N by omega])]
      have hbg := blockDigits_getElem N k j hk_lt (by omega)
      rw [hbg, List.getElem_append_left (by rw [eil]; exact hj)]
    have hdigB : ∀ j (hj : j < 1 + W), sd (pos + (1 + W) + j) =
        (encodeInt W (goodB N ⟨k, hk_lt⟩))[j]'(by rw [eil]; exact hj) := by
      intro j hj
      have hj' : j < 1 + 12 * N ^ 2 := hj
      have hP : P = 2 * (1 + 12 * N ^ 2) := rfl
      have hpos_eq : pos + (1 + W) + j = bs N + ((N - 1 - k) * P + ((1 + W) + j)) := by
        dsimp [pos]; rw [show N - (k + 1) = N - 1 - k by omega]; ring
      rw [hpos_eq, streamDigit_eq h1_le_N (by unfold bl; rw [hP]; change (N - 1 - k) * (2 * (1 + 12 * N ^ 2)) + (1 + 12 * N ^ 2 + j) < 2 * N * (1 + 12 * N ^ 2); nlinarith [show N - 1 - k + 1 ≤ N by omega])]
      have hbg := blockDigits_getElem N k ((1 + W) + j) hk_lt (by dsimp [W]; omega)
      rw [hbg, List.getElem_append_right (by rw [eil]; dsimp [W]; omega)]
      congr 1
      rw [eil]; dsimp [W]; omega
    let s1 : State 179 := ⟨46, Function.update s.cells (-5) (s.cells (-5) - s.cells (-5))⟩
    let s2 : State 179 := ⟨47, Function.update s1.cells (-5) (s1.cells (-5) - s1.cells (-3))⟩
    let s3 : State 179 := ⟨48, s2.cells⟩
    have hs1 : step sp s = some s1 := suv (by simp [sp, hpc])
    have hs2 : step sp s1 = some s2 := suv (by simp [sp, s1])
    have hs2_val : s2.cells (-5) = -((k + 1 : ℕ) : ℝ) := by simp [s2, s1, h3]
    have hs3 : step sp s2 = some s3 :=
      tn (src := -5) (ifP := 179) (by simp [sp, s2]) (by rw [hs2_val]; push_cast; linarith)
    have hpre : Exec sp 3 s s3 := stx hs1 (stx hs2 (so hs3))
    have h3_C : s3.cells (-2) = svv pos := by
      dsimp [pos, P, W]; simp [s3, s2, s1, hC, Function.update_of_ne]
    have h3_6 : s3.cells (-6) = (W : ℝ) := by
      dsimp [W]; simp [s3, s2, s1, h6, Function.update_of_ne]
    have h3_7 : s3.cells (-7) = (1 / 2 : ℝ) ^ (8 * N ^ 2) := by simp [s3, s2, s1, h7, Function.update_of_ne]
    obtain ⟨ku, hku, su, hex_u, hu_pc, hu_C, hu_val, hu_rest⟩ :=
      exec_decode 48 (-10) 78 (Or.inl rfl) (by norm_num) decodeProg_48 W pos (goodA N ⟨k, hk_lt⟩) hbound.1 s3 rfl h3_C h3_6 hdigA
    have hu_6 : su.cells (-6) = (W : ℝ) := by
      rw [hu_rest (-6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h3_6]
    have hu_7 : su.cells (-7) = (1 / 2 : ℝ) ^ (8 * N ^ 2) := by
      rw [hu_rest (-7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h3_7]
    obtain ⟨kv, hkv, sv, hex_v, hv_pc, hv_C, hv_val, hv_rest⟩ :=
      exec_decode 78 (-11) 108 (Or.inr rfl) (by norm_num) decodeProg_78 W (pos + (1 + W)) (goodB N ⟨k, hk_lt⟩) hbound.2 su hu_pc hu_C hu_6 hdigB
    have hu_val' : sv.cells (-10) = (goodA N ⟨k, hk_lt⟩ : ℝ) / (2 : ℝ) ^ (8 * N ^ 2) := by
      rw [hv_rest (-10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hu_val, h3_7]
      rw [one_div, inv_pow, ← div_eq_mul_inv]
    have hv_val' : sv.cells (-11) = (goodB N ⟨k, hk_lt⟩ : ℝ) / (2 : ℝ) ^ (8 * N ^ 2) := by
      rw [hv_val, hu_7, one_div, inv_pow, ← div_eq_mul_inv]
    -- Stereo 108..121 (13 steps)
    let u_val := (goodA N ⟨k, hk_lt⟩ : ℝ) / (2 : ℝ) ^ (8 * N ^ 2)
    let v_val := (goodB N ⟨k, hk_lt⟩ : ℝ) / (2 : ℝ) ^ (8 * N ^ 2)
    let st1 : State 179 := ⟨109, Function.update sv.cells (-8) (sv.cells (-10) * sv.cells (-10))⟩
    let st2 : State 179 := ⟨110, Function.update st1.cells (-9) (st1.cells (-11) * st1.cells (-11))⟩
    let st3 : State 179 := ⟨111, Function.update st2.cells (-5) 1⟩
    let st4 : State 179 := ⟨112, Function.update st3.cells (-13) (st3.cells (-5) + st3.cells (-8))⟩
    let st5 : State 179 := ⟨113, Function.update st4.cells (-13) (st4.cells (-13) + st4.cells (-9))⟩
    let st6 : State 179 := ⟨114, Function.update st5.cells (-12) (st5.cells (-5) - st5.cells (-8))⟩
    let st7 : State 179 := ⟨115, Function.update st6.cells (-12) (st6.cells (-12) - st6.cells (-9))⟩
    let st8 : State 179 := ⟨116, Function.update st7.cells (-5) (st7.cells (-12) / st7.cells (-13))⟩
    let st9 : State 179 := ⟨117, Function.update st8.cells (-12) (st8.cells (-11) + st8.cells (-11))⟩
    let st10 : State 179 := ⟨118, Function.update st9.cells (-12) (st9.cells (-12) / st9.cells (-13))⟩
    let st11 : State 179 := ⟨119, Function.update st10.cells (-11) (st10.cells (-10) + st10.cells (-10))⟩
    let st12 : State 179 := ⟨120, Function.update st11.cells (-11) (st11.cells (-11) / st11.cells (-13))⟩
    let st13 : State 179 := ⟨121, Function.update st12.cells (-10) (st12.cells (-5))⟩
    have hden_ne : 1 + u_val ^ 2 + v_val ^ 2 ≠ 0 := by positivity
    have hst1 : step sp sv = some st1 := sm (by simp [sp, hv_pc])
    have hst2 : step sp st1 = some st2 := sm (by simp [sp, st1])
    have hst3 : step sp st2 = some st3 := sc (by simp [sp, st2])
    have hst4 : step sp st3 = some st4 := sa (by simp [sp, st3])
    have hst5 : step sp st4 = some st5 := sa (by simp [sp, st4])
    have hst6 : step sp st5 = some st6 := suv (by simp [sp, st5])
    have hst7 : step sp st6 = some st7 := suv (by simp [sp, st6])
    have hst7_den : st7.cells (-13) = 1 + u_val ^ 2 + v_val ^ 2 := by
      simp [st7, st6, st5, st4, st3, st2, st1, Function.update_of_ne, hu_val', hv_val']; ring
    have hst8 : step sp st7 = some st8 := dv (by simp [sp, st7]) (by rw [hst7_den]; exact hden_ne)
    have hst9 : step sp st8 = some st9 := sa (by simp [sp, st8])
    have hst9_den : st9.cells (-13) = 1 + u_val ^ 2 + v_val ^ 2 := by
      simp [st9, st8, Function.update_of_ne, hst7_den]
    have hst10 : step sp st9 = some st10 := dv (by simp [sp, st9]) (by rw [hst9_den]; exact hden_ne)
    have hst11 : step sp st10 = some st11 := sa (by simp [sp, st10])
    have hst11_den : st11.cells (-13) = 1 + u_val ^ 2 + v_val ^ 2 := by
      simp [st11, st10, Function.update_of_ne, hst9_den]
    have hst12 : step sp st11 = some st12 := dv (by simp [sp, st11]) (by rw [hst11_den]; exact hden_ne)
    have hst13 : step sp st12 = some st13 := cp (by simp [sp, st12])
    have hex_st : Exec sp 13 sv st13 :=
      stx hst1 (stx hst2 (stx hst3 (stx hst4
        (stx hst5 (stx hst6 (stx hst7 (stx hst8
          (stx hst9 (stx hst10 (stx hst11
            (stx hst12 (so hst13))))))))))))
    have hst13_x : st13.cells (-10) = q ⟨k, hk_lt⟩ 0 := by
      simp [st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, Function.update_of_ne,
        hu_val', hv_val', q, stereo]; ring
    have hst13_y : st13.cells (-11) = q ⟨k, hk_lt⟩ 1 := by
      simp [st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, Function.update_of_ne,
        hu_val', hv_val', q, stereo]; ring
    have hst13_z : st13.cells (-12) = q ⟨k, hk_lt⟩ 2 := by
      simp [st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, Function.update_of_ne,
        hu_val', hv_val', q, stereo]; ring
    have hst13_2 : st13.cells (-2) = sv.cells (-2) := by
      dsimp [st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1]
      repeat rw [Function.update_of_ne (by decide)]
    have hst13_pos : ∀ a : ℤ, 1 ≤ a → st13.cells a = sv.cells a := by
      intro a ha
      dsimp [st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1]
      rw [Function.update_of_ne (by omega : a ≠ -10),
        Function.update_of_ne (by omega : a ≠ -11),
        Function.update_of_ne (by omega : a ≠ -11),
        Function.update_of_ne (by omega : a ≠ -12),
        Function.update_of_ne (by omega : a ≠ -12),
        Function.update_of_ne (by omega : a ≠ -5),
        Function.update_of_ne (by omega : a ≠ -12),
        Function.update_of_ne (by omega : a ≠ -12),
        Function.update_of_ne (by omega : a ≠ -13),
        Function.update_of_ne (by omega : a ≠ -13),
        Function.update_of_ne (by omega : a ≠ -5),
        Function.update_of_ne (by omega : a ≠ -9),
        Function.update_of_ne (by omega : a ≠ -8)]
    obtain ⟨sp1, hex_p1, hp1_pc, hp1_1, hp1_shift, hp1_ws⟩ :=
      exec_push 121 (-12) 135 (Or.inl rfl) (by norm_num) pushProg_121 st13 rfl
    obtain ⟨sp2, hex_p2, hp2_pc, hp2_1, hp2_shift, hp2_ws⟩ :=
      exec_push 135 (-11) 149 (Or.inr (Or.inl rfl)) (by norm_num) pushProg_135 sp1 hp1_pc
    obtain ⟨sp3, hex_p3, hp3_pc, hp3_1, hp3_shift, hp3_ws⟩ :=
      exec_push 149 (-10) 163 (Or.inr (Or.inr rfl)) (by norm_num) pushProg_149 sp2 hp2_pc
    let sd1 : State 179 := ⟨164, Function.update sp3.cells (-5) 1⟩
    let sd2 : State 179 := ⟨45, Function.update sd1.cells (-3) (sd1.cells (-3) - sd1.cells (-5))⟩
    have hsd1 : step sp sp3 = some sd1 := sc (by simp [sp, hp3_pc])
    have hsd2 : step sp sd1 = some sd2 := suv (by simp [sp, sd1])
    have hex_dec : Exec sp 2 sp3 sd2 := stx hsd1 (so hsd2)
    have hsd2_1 : sd2.cells (-1) = (N : ℝ) := by
      simp [sd2, sd1, Function.update_of_ne, hp3_ws (-1) (by omega) (by omega),
        hp2_ws (-1) (by omega) (by omega), hp1_ws (-1) (by omega) (by omega),
        st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1,
        hv_rest (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hu_rest (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        s3, s2, s1, h1]
    have hsd2_3 : sd2.cells (-3) = (k : ℝ) := by
      simp only [sd2, sd1, Function.update_self, Function.update_of_ne (by decide : (-3 : ℤ) ≠ -5)]
      rw [hp3_ws (-3) (by omega) (by omega), hp2_ws (-3) (by omega) (by omega),
        hp1_ws (-3) (by omega) (by omega)]
      simp [st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, Function.update_of_ne,
        hv_rest (-3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hu_rest (-3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        s3, s2, s1, h3]
    have hsd2_6 : sd2.cells (-6) = (W : ℝ) := by
      simp only [sd2, sd1, Function.update_of_ne (by decide : (-6 : ℤ) ≠ -3),
        Function.update_of_ne (by decide : (-6 : ℤ) ≠ -5)]
      rw [hp3_ws (-6) (by omega) (by omega), hp2_ws (-6) (by omega) (by omega),
        hp1_ws (-6) (by omega) (by omega)]
      simp [st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, Function.update_of_ne,
        hv_rest (-6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hu_6]
    have hsd2_7 : sd2.cells (-7) = (1 / 2 : ℝ) ^ (8 * N ^ 2) := by
      simp only [sd2, sd1, Function.update_of_ne (by decide : (-7 : ℤ) ≠ -3),
        Function.update_of_ne (by decide : (-7 : ℤ) ≠ -5)]
      rw [hp3_ws (-7) (by omega) (by omega), hp2_ws (-7) (by omega) (by omega),
        hp1_ws (-7) (by omega) (by omega)]
      simp [st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, Function.update_of_ne,
        hv_rest (-7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hu_7]
    have hsd2_2 : sd2.cells (-2) = svv (bs N + (N - k) * P) := by
      simp only [sd2, sd1, Function.update_of_ne (by decide : (-2 : ℤ) ≠ -3),
        Function.update_of_ne (by decide : (-2 : ℤ) ≠ -5)]
      rw [hp3_ws (-2) (by omega) (by omega), hp2_ws (-2) (by omega) (by omega),
        hp1_ws (-2) (by omega) (by omega), hst13_2, hv_C]
      congr 1; dsimp [pos, P]; rw [show N - k = N - (k + 1) + 1 by omega]; ring
    have hsd2_out : ∀ (r : ℕ) (hr : r < N - k), ∀ j : Fin 3,
        sd2.cells (Int.ofNat (1 + 3 * r + j.val)) = q ⟨k + r, by omega⟩ j := by
      intro r hr j
      have hne3 : Int.ofNat (1 + 3 * r + j.val) ≠ -3 := by simp only [Int.ofNat_eq_natCast]; omega
      have hne5 : Int.ofNat (1 + 3 * r + j.val) ≠ -5 := by simp only [Int.ofNat_eq_natCast]; omega
      simp only [sd2, sd1, Function.update_of_ne hne3, Function.update_of_ne hne5]
      cases r with
      | zero =>
        fin_cases j <;> dsimp
        · simp only [hp3_1, hp2_ws (-10) (by omega) (by omega), hp1_ws (-10) (by omega) (by decide), hst13_x]
        · rw [show (2 : ℤ) = 1 + 1 by decide, hp3_shift 1 (by omega), hp2_1,
            hp1_ws (-11) (by omega) (by omega), hst13_y]
        · rw [show (3 : ℤ) = 2 + 1 by decide, hp3_shift 2 (by omega),
            show (2 : ℤ) = 1 + 1 by decide, hp2_shift 1 (by omega),
            hp1_1, hst13_z]
      | succ r' =>
        have hge : 1 ≤ Int.ofNat (1 + 3 * r' + j.val) := by simp only [Int.ofNat_eq_natCast]; omega
        have heq1 : Int.ofNat (1 + 3 * (r' + 1) + j.val) = Int.ofNat (1 + 3 * r' + j.val) + 3 := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [heq1]
        rw [show Int.ofNat (1 + 3 * r' + j.val) + 3 = (Int.ofNat (1 + 3 * r' + j.val) + 2) + 1 by omega,
          hp3_shift _ (by simp only [Int.ofNat_eq_natCast]; omega),
          show Int.ofNat (1 + 3 * r' + j.val) + 2 = (Int.ofNat (1 + 3 * r' + j.val) + 1) + 1 by omega,
          hp2_shift _ (by simp only [Int.ofNat_eq_natCast]; omega),
          hp1_shift _ hge,
          hst13_pos _ hge]
        have hpos_r : ∀ a : ℤ, a < 1 → Int.ofNat (1 + 3 * r' + j.val) ≠ a := fun a ha => by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [hv_rest _ (hpos_r (-11) (by decide)) (hpos_r (-2) (by decide)) (hpos_r (-4) (by decide))
            (hpos_r (-5) (by decide)) (hpos_r (-8) (by decide)) (hpos_r (-9) (by decide)),
          hu_rest _ (hpos_r (-10) (by decide)) (hpos_r (-2) (by decide)) (hpos_r (-4) (by decide))
            (hpos_r (-5) (by decide)) (hpos_r (-8) (by decide)) (hpos_r (-9) (by decide))]
        simp only [s3, s2, s1, Function.update_of_ne (hpos_r (-5) (by decide))]
        have hprev := hout r' (by omega) j
        have hfin : (⟨k + 1 + r', by omega⟩ : Fin N) = ⟨k + (r' + 1), by omega⟩ := Fin.ext (by ring)
        rw [hprev, hfin]
    obtain ⟨ktail, hktail, s', hex_tail, hpc', hout'⟩ :=
      ih (by omega) sd2 rfl hsd2_1 hsd2_3 hsd2_6 hsd2_7 hsd2_2 hsd2_out
    have hex_all := ((((((hpre.trans hex_u).trans hex_v).trans hex_st).trans hex_p1).trans hex_p2).trans hex_p3).trans hex_dec |>.trans hex_tail
    refine ⟨3 + ku + kv + 13 + 14 + 14 + 14 + 2 + ktail, ?_, s', hex_all, hpc', hout'⟩
    calc 3 + ku + kv + 13 + 14 + 14 + 14 + 2 + ktail
        ≤ 60 + (14 * W + 15) + (14 * W + 15) + (k * (28 * (12 * N ^ 2) + 95) + 3) := by omega
      _ = (28 * (12 * N ^ 2) + 90) + k * (28 * (12 * N ^ 2) + 95) + 3 := by dsimp [W]; ring
      _ ≤ (k + 1) * (28 * (12 * N ^ 2) + 95) + 3 := by ring_nf; omega

end OMA.WpcSmale7Proof

theorem OMA.solution : type_of% @OMA.S_wpc_smale_7_log_energy.main := by
  refine ⟨179, OMA.WpcSmale7Proof.sp, 5000, 4, 2, by norm_num, ?_⟩
  intro N hN
  open OMA.WpcSmale7Proof OMA.S_wpc_smale_7_log_energy in
  let q : Fin N → Space := fun i =>
    stereo ((goodA N i : ℝ) / (2 : ℝ) ^ (8 * N ^ 2)) ((goodB N i : ℝ) / (2 : ℝ) ^ (8 * N ^ 2))
  have hq := gsp hN
  dsimp only at hq
  -- Phase 0: init 0 -> 1 -> 2 -> 5 (3 steps)
  let s0 := initialState 179 N
  let s1 : State 179 := ⟨1, Function.update s0.cells (-1) (s0.cells 0)⟩
  let s2 : State 179 := ⟨2, Function.update s1.cells (-2) (svv 0)⟩
  let s3 : State 179 := ⟨5, Function.update s2.cells (-3) 1⟩
  have hs1 : step sp s0 = some s1 := cp (by simp [sp, s0, initialState])
  have hs2 : step sp s1 = some s2 := sc (by simp [sp, s1])
  have hs3 : step sp s2 = some s3 := sc (by simp [sp, s2])
  have hinit : Exec sp 3 s0 s3 := stx hs1 (stx hs2 (so hs3))
  have h3_1 : s3.cells (-1) = (N : ℝ) := by simp [s3, s2, s1, s0, initialState, Function.update_of_ne]
  have h3_3 : s3.cells (-3) = ((1 : ℕ) : ℝ) := by simp [s3]
  have h3_C : s3.cells (-2) = svv (bs 1) := by
    have : bs 1 = 0 := by unfold bs; simp
    rw [this]; simp [s3, s2, Function.update_of_ne]
  obtain ⟨k_skip, hk_skip, s4, hex_skip, h4_pc, h4_1, h4_C⟩ :=
    exec_skip_outer N (N - 1) 1 (by norm_num) (by omega) s3 rfl h3_1 h3_3 h3_C
  -- Phase 2 setup: 30 -> 37 (7 steps)
  let w1 : State 179 := ⟨31, Function.update s4.cells (-6) (s4.cells (-1) * s4.cells (-1))⟩
  let w2 : State 179 := ⟨32, Function.update w1.cells (-5) 12⟩
  let w3 : State 179 := ⟨33, Function.update w2.cells (-6) (w2.cells (-6) * w2.cells (-5))⟩
  let w4 : State 179 := ⟨34, Function.update w3.cells (-4) (w3.cells (-1) * w3.cells (-1))⟩
  let w5 : State 179 := ⟨35, Function.update w4.cells (-5) 8⟩
  let w6 : State 179 := ⟨36, Function.update w5.cells (-4) (w5.cells (-4) * w5.cells (-5))⟩
  let w7 : State 179 := ⟨37, Function.update w6.cells (-7) 1⟩
  have hw1 : step sp s4 = some w1 := sm (by simp [sp, h4_pc])
  have hw2 : step sp w1 = some w2 := sc (by simp [sp, w1])
  have hw3 : step sp w2 = some w3 := sm (by simp [sp, w2])
  have hw4 : step sp w3 = some w4 := sm (by simp [sp, w3])
  have hw5 : step sp w4 = some w5 := sc (by simp [sp, w4])
  have hw6 : step sp w5 = some w6 := sm (by simp [sp, w5])
  have hw7 : step sp w6 = some w7 := sc (by simp [sp, w6])
  have hsetup : Exec sp 7 s4 w7 :=
    stx hw1 (stx hw2 (stx hw3 (stx hw4
      (stx hw5 (stx hw6 (so hw7))))))
  have hw7_4 : w7.cells (-4) = ((8 * N ^ 2 : ℕ) : ℝ) := by
    simp [w7, w6, w5, w4, w3, w2, w1, Function.update_of_ne, h4_1]; ring
  have hw7_7 : w7.cells (-7) = 1 := by simp [w7]
  obtain ⟨k_sc, hk_sc, s5, hex_sc, h5_pc, h5_7, h5_1, h5_C, h5_6⟩ :=
    exec_scale (8 * N ^ 2) 1 w7 rfl hw7_4 hw7_7
  -- 44 -> 45 (1 step)
  let s6 : State 179 := ⟨45, Function.update s5.cells (-3) (s5.cells (-1))⟩
  have hs6 : step sp s5 = some s6 := cp (by simp [sp, h5_pc])
  have h6_1 : s6.cells (-1) = (N : ℝ) := by
    simp [s6, Function.update_of_ne, h5_1, w7, w6, w5, w4, w3, w2, w1, h4_1]
  have h6_3 : s6.cells (-3) = (N : ℝ) := by
    simp [s6, h5_1, w7, w6, w5, w4, w3, w2, w1, h4_1, Function.update_of_ne]
  have h6_6 : s6.cells (-6) = ((12 * N ^ 2 : ℕ) : ℝ) := by
    simp [s6, Function.update_of_ne, h5_6, w7, w6, w5, w4, w3, w2, w1, h4_1]; ring
  have h6_7 : s6.cells (-7) = (1 / 2 : ℝ) ^ (8 * N ^ 2) := by
    simp [s6, Function.update_of_ne, h5_7]
  have h6_C : s6.cells (-2) = svv (bs N + (N - N) * (2 * (1 + 12 * N ^ 2))) := by
    simp [s6, Function.update_of_ne, h5_C, w7, w6, w5, w4, w3, w2, w1, h4_C]
  obtain ⟨k_pt, hk_pt, sf, hex_pt, hf_pc, hf_out⟩ :=
    exec_point_loop N hN N le_rfl s6 rfl h6_1 h6_3 h6_6 h6_7 h6_C (fun r hr => by omega)
  have hex_full := ((((hinit.trans hex_skip).trans hsetup).trans hex_sc).trans (so hs6)).trans hex_pt
  have hsteps_le : 3 + k_skip + 7 + k_sc + 1 + k_pt ≤ 5000 * N ^ 4 := by
    have hbl : bl N ≤ 26 * N ^ 3 := by
      unfold bl
      have : 1 ≤ N ^ 2 := by nlinarith
      nlinarith
    have hk1 : k_skip ≤ N * (12 * (26 * N ^ 3) + 15) + 2 := by
      calc k_skip ≤ (N - 1) * (12 * bl N + 15) + 2 := hk_skip
        _ ≤ N * (12 * (26 * N ^ 3) + 15) + 2 := by gcongr; omega
    have hN1 : 1 ≤ N := hN
    have hN2 : N ≤ N ^ 4 := by nlinarith
    have hN3 : N ^ 2 ≤ N ^ 4 := by nlinarith
    have hN4 : N ^ 3 ≤ N ^ 4 := by nlinarith
    nlinarith
  refine ⟨3 + k_skip + 7 + k_sc + 1 + k_pt, q, hsteps_le,
    hex_full.toComputes (by simp [sp, hf_pc]) hf_out, hq.1, hq.2⟩
