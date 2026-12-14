import OMAStatements.S_mo_382503
import Mathlib

open Finset PowerSeries OMA.S_mo_382503

namespace OMA.P382503

theorem realize_mul (A B : Series ℂ) (x y : List (Laurent ℂ)) :
    realize (mulSlice A B) x y = realize A x y * realize B x y := by
  refine PowerSeries.ext fun d => PowerSeries.ext fun e => ?_
  simp only [realize, coeff_mk, coeff_mul, mulSlice, map_sum]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem realize_pow (A : Series ℂ) (x y : List (Laurent ℂ)) (r : ℕ) :
    realize (convolutionPower A r) x y = realize A x y ^ r := by
  induction r with
  | zero =>
    refine PowerSeries.ext fun d => PowerSeries.ext fun e => ?_
    simp only [realize, coeff_mk, convolutionPower, pow_zero, coeff_one]
    by_cases hd : d = 0
    · subst hd
      by_cases he : e = 0
      · subst he; simp
      · simp [he]
    · simp [hd]
  | succ r ih =>
    rw [convolutionPower, realize_mul, ih, pow_succ']

theorem conj2 (A : Series ℂ) (x y : List (Laurent ℂ)) (hA : ∀ e, A 0 e x y = 0) :
    realize (expSlices A) x y = (exponentialKernel (K := ℂ)).subst (realize A x y) := by
  have ha0 : constantCoeff (realize A x y) = 0 := by
    refine PowerSeries.ext fun e => ?_
    simp [realize, hA]
  have hsub : HasSubst (realize A x y) := HasSubst.of_constantCoeff_zero' ha0
  obtain ⟨b, hb⟩ := X_dvd_iff.mpr ha0
  refine PowerSeries.ext fun d => PowerSeries.ext fun e => ?_
  rw [coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (d + 1))]
  · rw [show (coeff e) ((coeff d) (realize (expSlices A) x y)) = expSlices A d e x y by
      simp [realize], map_sum]
    simp only [expSlices]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← realize_pow]
    simp only [exponentialKernel, coeff_map, coeff_exp, scalarHom, RingHom.comp_apply,
      smul_eq_mul, coeff_C_mul, realize, coeff_mk, embed]
    congr 2
    simp
  · intro r hr
    rw [Function.mem_support] at hr
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hr
    rw [hb, mul_pow, coeff_X_pow_mul', if_neg (by omega), smul_zero]

theorem pos_sum0 (t : Multiset ℕ) (hp : ∀ x ∈ t, 0 < x) (h : t.sum = 0) : t = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  have := Multiset.le_sum_of_mem hx
  have := hp x hx
  omega

theorem pos_sum1 (t : Multiset ℕ) (hp : ∀ x ∈ t, 0 < x) (h : t.sum = 1) : t = {1} := by
  induction t using Multiset.induction_on with
  | empty => simp at h
  | cons a t _ =>
    rw [Multiset.sum_cons] at h
    have ha := hp a (Multiset.mem_cons_self a t)
    have ht : t.sum = 0 := by omega
    have := pos_sum0 t (fun x hx => hp x (Multiset.mem_cons_of_mem hx)) ht
    subst this
    simp at h
    simp [h]

theorem parts1 (p : Nat.Partition 1) : p.parts = {1} :=
  pos_sum1 _ (fun x hx => p.parts_pos hx) p.parts_sum

theorem parts2 (p : Nat.Partition 2) : p.parts = {2} ∨ p.parts = {1, 1} := by
  have hp := fun x (hx : x ∈ p.parts) => p.parts_pos hx
  have hs := p.parts_sum
  generalize p.parts = t at hp hs
  induction t using Multiset.induction_on with
  | empty => simp at hs
  | cons a t _ =>
    rw [Multiset.sum_cons] at hs
    have ha := hp a (Multiset.mem_cons_self a t)
    have hp' : ∀ x ∈ t, 0 < x := fun x hx => hp x (Multiset.mem_cons_of_mem hx)
    by_cases h2 : a = 2
    · subst h2
      have := pos_sum0 t hp' (by omega)
      subst this
      left; rfl
    · have h1 : a = 1 := by omega
      subst h1
      have := pos_sum1 t hp' (by omega)
      subst this
      right; rfl

theorem complete_one (n : ℕ) : complete ([1] : List (Laurent ℂ)) n = 1 := by
  simp only [complete, one_pow, one_mul]
  rw [Finset.sum_range_succ, Nat.sub_self, if_pos rfl, Finset.sum_eq_zero, zero_add]
  intro j hj
  rw [if_neg]
  have := Finset.mem_range.mp hj
  omega

theorem schur1 : schur ([1] : List (Laurent ℂ)) [1] = 1 := by
  simp [schur, complete_one]

theorem schur2 : schur ([1] : List (Laurent ℂ)) [2] = 1 := by
  simp [schur, complete_one]

theorem schur11 : schur ([1] : List (Laurent ℂ)) [1, 1] = 0 := by
  simp [schur, complete_one, Matrix.det_fin_two]

theorem rows_of (n : ℕ) (p : Nat.Partition n) (l : List ℕ) (hl : p.parts = (l : Multiset ℕ))
    (hs : l = (l : Multiset ℕ).sort (· ≥ ·)) : rows p = l := by
  rw [rows, hl, ← hs]

theorem model11 (G : PowerSeries ℂ) :
    model G 1 1 [1] [1] = embed (C (constantCoeff G)) := by
  simp only [model, if_pos rfl]
  rw [Finset.sum_eq_single (Nat.Partition.indiscrete 1)]
  · have hr : rows (Nat.Partition.indiscrete 1) = [1] :=
      rows_of 1 _ [1] (by simp [Nat.Partition.indiscrete_parts])
        (by rw [Multiset.coe_singleton, Multiset.sort_singleton])
    rw [hr, schur1]
    simp [content, rescale_zero]
  · intro b _ hb
    exact absurd (Nat.Partition.ext (by rw [parts1, Nat.Partition.indiscrete_parts (by norm_num)])) hb
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem model22 (G : PowerSeries ℂ) :
    model G 2 2 [1] [1] = embed (C (constantCoeff G) * G) := by
  simp only [model, if_pos rfl]
  rw [Finset.sum_eq_single (Nat.Partition.indiscrete 2)]
  · have hr : rows (Nat.Partition.indiscrete 2) = [2] :=
      rows_of 2 _ [2] (by simp [Nat.Partition.indiscrete_parts])
        (by rw [Multiset.coe_singleton, Multiset.sort_singleton])
    rw [hr, schur2]
    simp [content, Finset.prod_range_succ, rescale_zero]
  · intro b _ hb
    rcases parts2 b with h | h
    · exact absurd (Nat.Partition.ext (by rw [h, Nat.Partition.indiscrete_parts (by norm_num)])) hb
    · rw [rows_of 2 b [1, 1] h (by
        rw [show (([1, 1] : List ℕ) : Multiset ℕ) = 1 ::ₘ {1} from rfl]
        have := Multiset.sort_cons (r := fun x1 x2 : ℕ => x1 ≥ x2) (a := 1) (s := {1}) (by simp)
        rw [this, Multiset.sort_singleton]), schur11]
      simp
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem content_zero (G : PowerSeries ℂ) (hG : constantCoeff G = 0) (k : ℕ) (ks : List ℕ)
    (hk : 1 ≤ k) : content G 0 (k :: ks) = 0 := by
  simp only [content]
  rw [Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr hk), zero_mul]
  simp [rescale_zero, hG]

theorem model_eq_zero (G : PowerSeries ℂ) (hG : constantCoeff G = 0) : model G = model 0 := by
  funext d e x y
  simp only [model]
  split_ifs
  · refine Finset.sum_congr rfl fun p _ => ?_
    congr 2
    rcases hr : rows p with _ | ⟨k, ks⟩
    · rfl
    · have hk : k ∈ p.parts := by
        have : k ∈ rows p := by rw [hr]; exact List.mem_cons_self
        simpa [rows] using this
      have hk1 : 1 ≤ k := p.parts_pos hk
      rw [content_zero G hG k ks hk1, content_zero 0 (by simp) k ks hk1]
  · rfl

theorem model_cand (G : PowerSeries ℂ) : model (candidate (model G)) = model G := by
  by_cases hG : constantCoeff G = 0
  · have hc : candidate (model G) = 0 := by
      refine PowerSeries.ext fun n => ?_
      simp [candidate, reconstruct, model11, embed, hG]
    rw [hc, model_eq_zero G hG]
  · have hc : candidate (model G) = G := by
      refine PowerSeries.ext fun n => ?_
      simp only [candidate, reconstruct, coeff_mk, model11, model22, embed]
      simp [HahnSeries.ofPowerSeries_apply_coeff, coeff_C_mul]
      field_simp
    rw [hc]

theorem conj5 : ¬ ∃ G : PowerSeries ℂ, expSlices (counterInput (K := ℂ)) = model G := by
  rintro ⟨G, hG⟩
  have h11 := congrFun (congrFun (congrFun (congrFun hG 1) 1) [1]) [1]
  have h22 := congrFun (congrFun (congrFun (congrFun hG 2) 2) [1]) [1]
  rw [model11] at h11
  rw [model22] at h22
  have l11 : expSlices (counterInput (K := ℂ)) 1 1 [1] [1] = 0 := by
    simp [expSlices, convolutionPower, mulSlice, counterInput, Finset.sum_range_succ]
  have l22 : expSlices (counterInput (K := ℂ)) 2 2 [1] [1] = parameter := by
    simp [expSlices, convolutionPower, mulSlice, counterInput, Finset.sum_range_succ, embed]
  rw [l11] at h11
  rw [l22] at h22
  have hC : C (constantCoeff G) = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
    rw [map_zero]
    exact h11.symm
  rw [hC, zero_mul] at h22
  have : (X : PowerSeries ℂ) = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
    rw [map_zero]
    simpa [parameter, embed] using h22
  exact X_ne_zero this

end OMA.P382503

open OMA.P382503 in
theorem OMA.solution : type_of% @OMA.S_mo_382503.main := by
  refine ⟨fun A => ⟨?_, fun h => ⟨_, h⟩⟩, conj2, fun g d q => ?_, fun g q => ?_, conj5⟩
  · rintro ⟨G, hG⟩
    rw [hG, model_cand]
  · rcases eq_or_ne g 0 with rfl | hg
    · simp only [numerator]
      rw [if_pos trivial, Polynomial.coeff_C_mul_X_pow]
      simp
    · simp [numerator, hg]
  · exact (numerator g q).differentiable
