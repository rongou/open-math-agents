import OMAStatements.S_mo_317717
import Mathlib
open MeasureTheory Set Finset OMA.S_mo_317717
open scoped BigOperators
private def cell {n k : ℕ} (a : I n → Fin k) : Set (X n) := Set.pi Set.univ (fun i => Ioc ((a i : ℝ)/k) (((a i : ℝ)+1)/k))
private lemma cms {n k} (a : I n → Fin k) : MeasurableSet (cell a) := MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioc
private lemma cb {n} : Continuous (@best n) := by
  unfold best
  simp_rw [← Finset.inf'_apply Finset.univ_nonempty (fun p x => cost x p)]
  apply Continuous.finset_inf'
  intro p hp
  unfold cost
  fun_prop
private lemma ce {n k} (hk : 0 < k) (a : I n → Fin k) (x : X n) (hx : x ∈ cell a) : |best x - best (center a)| ≤ Real.sqrt 2 * n / k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hc (i : I n) : |x i - center a i| ≤ 1/(2*k) := by
    have h := hx i (Set.mem_univ i)
    change (a i : ℝ)/k < x i ∧ x i ≤ ((a i : ℝ)+1)/k at h
    unfold OMA.S_mo_317717.center
    rw [abs_le]; constructor <;> field_simp at * <;> linarith
  have hcost (p : Equiv.Perm (Fin n)) : |cost x p - cost (center a) p| ≤ Real.sqrt 2 * n / k := by
    unfold cost
    rw [← sum_sub_distrib]
    calc
      _ ≤ _ := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, Real.sqrt 2 / k := by
        apply sum_le_sum; intro i _
        let u (z : X n) : EuclideanSpace ℝ (Fin 2) := !₂[z (true,p i,true)-z (false,i,true), z (true,p i,false)-z (false,i,false)]
        skip
        have he := abs_norm_sub_norm_le (u x) (u (center a))
        simp [u, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at he
        apply le_trans he
        apply Real.sqrt_le_iff.mpr
        constructor
        · positivity
        · have hb (b : Bool) : |(x (true,p i,b)-x (false,i,b))-(center a (true,p i,b)-center a (false,i,b))| ≤ 1/k := by
            have h₁ := abs_le.mp (hc (true,p i,b)); have h₂ := abs_le.mp (hc (false,i,b)); rw [abs_le]; constructor <;> linarith [show 1/(2*(k:ℝ)) + 1/(2*k) = 1/k by ring]
          have ht := sq_le_sq' (abs_le.mp (hb true)).1 (abs_le.mp (hb true)).2
          have hf := sq_le_sq' (abs_le.mp (hb false)).1 (abs_le.mp (hb false)).2
          nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), show (Real.sqrt 2 / (k:ℝ))^2 = 2*(1/(k:ℝ))^2 by rw [div_pow, Real.sq_sqrt (by norm_num)]; ring]
      _ = _ := by simp; ring
  rw [abs_le]
  constructor
  · obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (cost x)
    have hl := Finset.inf'_le (s := Finset.univ) (cost (center a)) hp
    unfold best; linarith [(abs_le.mp (hcost p)).1]
  · obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (cost (center a))
    have hl := Finset.inf'_le (s := Finset.univ) (cost x) hp
    unfold best; linarith [(abs_le.mp (hcost p)).2]
theorem OMA.solution : type_of% @OMA.S_mo_317717.main := by
  classical
  intro n k hn hk
  letI : NeZero k := ⟨hk.ne'⟩
  have hu : cube n = ⋃ a : I n → Fin k, cell a := by
    ext x; constructor
    · intro hx
      have h (i : I n) := hx i (Set.mem_univ i)
      let a (i : I n) : Fin k := ⟨⌈x i*k⌉₊-1, by have hi := h i; change 0 < x i ∧ x i ≤ 1 at hi; have hh : ⌈x i*k⌉₊ ≤ k := Nat.ceil_le.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k]); omega⟩
      refine mem_iUnion.mpr ⟨a, fun i _ => ?_⟩
      have hi := h i; change 0 < x i ∧ x i ≤ 1 at hi
      have hp : 0 < x i * k := mul_pos hi.1 (by positivity)
      have hh := Nat.ceil_pos.mpr hp
      change ((⌈x i*k⌉₊-1 : ℕ):ℝ)/k < x i ∧ x i ≤ (((⌈x i*k⌉₊-1 : ℕ):ℝ)+1)/k
      rw [Nat.cast_sub (by omega), Nat.cast_one, div_lt_iff₀ (by positivity), le_div_iff₀ (by positivity)]
      constructor <;> linarith [Nat.ceil_lt_add_one hp.le, Nat.le_ceil (x i*k)]
    · intro hx; obtain ⟨a,ha⟩ := mem_iUnion.mp hx; intro i _; have hi := ha i (Set.mem_univ i); change (a i : ℝ)/k < x i ∧ x i ≤ ((a i : ℝ)+1)/k at hi; constructor
      · exact lt_of_le_of_lt (by positivity) hi.1
      · apply hi.2.trans; rw [div_le_iff₀ (by positivity)]; simp only [one_mul]; exact_mod_cast (a i).isLt
  have hd : Pairwise (Function.onFun Disjoint (cell : (I n → Fin k) → _)) := by
    intro a b hab; obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := Function.ne_iff.mp hab
    apply Set.disjoint_left.mpr; intro x ha hb
    have h₁ := ha i (Set.mem_univ i); have h₂ := hb i (Set.mem_univ i)
    change _ / (k:ℝ) < x i ∧ x i ≤ _ / k at h₁ h₂
    rcases lt_or_gt_of_ne hi with h|h
    · have hh : (a i : ℝ)+1 ≤ b i := by exact_mod_cast h
      linarith [div_le_div_of_nonneg_right hh (Nat.cast_nonneg k)]
    · have hh : (b i : ℝ)+1 ≤ a i := by exact_mod_cast h
      linarith [div_le_div_of_nonneg_right hh (Nat.cast_nonneg k)]
  have hm (a : I n → Fin k) : volume.real (cell a) = (1/(k:ℝ))^Fintype.card (I n) := by
    rw [Measure.real, cell, volume_pi_pi, ENNReal.toReal_prod]; simp [Real.volume_Ioc, add_div, add_sub_cancel_left]
  let K : Set (X n) := Set.pi Set.univ (fun _ => Icc 0 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hsub (a : I n → Fin k) : cell a ⊆ K := by
    intro x hx
    have hh : x ∈ cube n := hu.symm ▸ mem_iUnion_of_mem a hx
    exact fun i hi => ⟨(hh i hi).1.le, (hh i hi).2⟩
  have hint (a : I n → Fin k) : IntegrableOn best (cell a) := (cb.continuousOn.integrableOn_compact hK).mono_set (hsub a)
  rw [hu, integral_iUnion_fintype cms hd hint, avg, ← sum_sub_distrib]
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : I n → Fin k, volume.real (cell a) * (Real.sqrt 2 * n / k) := by
      apply sum_le_sum; intro a _
      haveI : IsFiniteMeasure (volume.restrict (cell a)) := ⟨by simpa using (measure_mono (hsub a)).trans_lt hK.measure_lt_top⟩
      rw [← hm, ← smul_eq_mul, ← setIntegral_const, ← integral_sub (hint a) (integrable_const _)]
      rw [mul_comm]; simpa [Real.norm_eq_abs, Measure.real] using (norm_integral_le_of_norm_le_const (μ := volume.restrict (cell a)) (f := fun x => best x - best (center a)) (C := Real.sqrt 2 * n / k) (by filter_upwards [ae_restrict_mem (cms a)] with x hx using ce hk a x hx))
    _ = _ := by simp [hm, Fintype.card_fun]; field_simp
