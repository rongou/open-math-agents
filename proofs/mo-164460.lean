import OMAStatements.S_mo_164460
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_164460

namespace OMA_Helpers

private lemma mul_rat_eq_int_of_den_dvd (r : ℚ) (N : ℕ) (hdvd : r.den ∣ N) :
    ∃ z : ℤ, (N : ℚ) * r = (z : ℚ) := by
  rcases hdvd with ⟨k, hk⟩
  refine ⟨r.num * (k : ℤ), ?_⟩
  have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  calc (r.den : ℚ) * (k : ℚ) * r
      = ((r.den : ℚ) * ((r.num : ℚ) / (r.den : ℚ))) * (k : ℚ) := by
          rw [Rat.num_div_den]; ring
    _ = (r.num : ℚ) * (k : ℚ) := by rw [mul_div_cancel₀ _ hden]

private lemma sum_eq_int {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = (z : ℚ)) :
    ∃ z : ℤ, ∑ i ∈ s, f i = (z : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a t ha ih =>
      rcases hf a (Finset.mem_insert_self a t) with ⟨za, hza⟩
      rcases ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) with ⟨zt, hzt⟩
      refine ⟨za + zt, ?_⟩
      rw [Finset.sum_insert ha, hza, hzt, Int.cast_add]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_164460.main := by
  intro n br _ _ A hA D hD
  let e : Fin n → (Fin n → ℚ) := fun i => Pi.single i (1 : ℚ)
  let N : ℕ := ∏ i : Fin n, ∏ j : Fin n, ∏ k : Fin n, (br (e i) (e j) k).den
  have hN_pos : 0 < N := by
    apply Finset.prod_pos; intro i _
    apply Finset.prod_pos; intro j _
    apply Finset.prod_pos; intro k _
    exact Rat.den_pos _
  have hden_dvd : ∀ i j k : Fin n, (br (e i) (e j) k).den ∣ N := by
    intro i j k
    have h1 : (br (e i) (e j) k).den ∣ ∏ k' : Fin n, (br (e i) (e j) k').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    have h2 : (∏ k' : Fin n, (br (e i) (e j) k').den) ∣ ∏ j' : Fin n, ∏ k' : Fin n, (br (e i) (e j') k').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have h3 : (∏ j' : Fin n, ∏ k' : Fin n, (br (e i) (e j') k').den) ∣ N :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact dvd_trans h1 (dvd_trans h2 h3)
  have hN_bracket : ∀ u v : Fin n → ℚ,
      u ∈ scaledLattice n 1 → v ∈ scaledLattice n 1 →
      (N : ℚ) • br u v ∈ scaledLattice n 1 := by
    intro u v hu hv k
    have hu_sum : u = ∑ i : Fin n, u i • e i := by
      ext m
      simp [e, Finset.sum_apply, Pi.single_apply]
    have hv_sum : v = ∑ j : Fin n, v j • e j := by
      ext m
      simp [e, Finset.sum_apply, Pi.single_apply]
    have hbr : ((N : ℚ) • br u v) k =
        ∑ i : Fin n, ∑ j : Fin n, u i * v j * ((N : ℚ) * br (e i) (e j) k) := by
      have hlin : ∀ (s : Finset (Fin n)) (w : Fin n → ℚ),
          (∑ x ∈ s, u x • br (e x)) w = ∑ x ∈ s, u x • br (e x) w := by
        intro s w
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LinearMap.add_apply, ih]; rfl
      conv_lhs => rw [hu_sum, hv_sum]
      simp only [map_sum, hlin, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hbr]
    have hex : ∃ z : ℤ, ∑ i : Fin n, ∑ j : Fin n, u i * v j * ((N : ℚ) * br (e i) (e j) k) = (z : ℚ) := by
      apply OMA_Helpers.sum_eq_int
      intro i _
      apply OMA_Helpers.sum_eq_int
      intro j _
      rcases hu i with ⟨zu, hzu⟩
      rcases hv j with ⟨zv, hzv⟩
      rcases OMA_Helpers.mul_rat_eq_int_of_den_dvd (br (e i) (e j) k) N (hden_dvd i j k) with ⟨zc, hzc⟩
      refine ⟨zu * zv * zc, ?_⟩
      simp only [Nat.cast_one, one_mul] at hzu hzv
      rw [hzu, hzv, hzc]
      push_cast
      ring
    rcases hex with ⟨z, hz⟩
    exact ⟨z, by simpa using hz⟩
  let M : ℕ := D * N
  have hM_pos : 0 < M := Nat.mul_pos hD hN_pos
  have hscaled_iff : ∀ v : Fin n → ℚ,
      v ∈ scaledLattice n M ↔ ∃ u ∈ scaledLattice n 1, v = (M : ℚ) • u := by
    intro v
    constructor
    · intro hv
      choose z hz using hv
      refine ⟨fun i => (z i : ℚ), fun i => ⟨z i, by simp⟩, ?_⟩
      ext i
      simp [hz i]
    · rintro ⟨u, hu, rfl⟩ i
      rcases hu i with ⟨z, hz⟩
      simp only [Nat.cast_one, one_mul] at hz
      exact ⟨z, by simp [hz]⟩
  refine ⟨M, hM_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact ⟨0, by simp⟩
  · intro u hu v hv i
    rcases hu i with ⟨zu, hzu⟩
    rcases hv i with ⟨zv, hzv⟩
    exact ⟨zu + zv, by simp [hzu, hzv]; ring⟩
  · intro u hu i
    rcases hu i with ⟨zu, hzu⟩
    exact ⟨-zu, by simp [hzu]⟩
  · intro u hu v hv
    rcases (hscaled_iff u).mp hu with ⟨u₀, hu₀, rfl⟩
    rcases (hscaled_iff v).mp hv with ⟨v₀, hv₀, rfl⟩
    have h1 : br ((M : ℚ) • u₀) ((M : ℚ) • v₀) = (M : ℚ) • ((D : ℚ) • ((N : ℚ) • br u₀ v₀)) := by
      simp only [map_smul, LinearMap.smul_apply, smul_smul]
      congr 1
      simp only [M, Nat.cast_mul, mul_assoc]
    rw [h1, hscaled_iff]
    refine ⟨(D : ℚ) • ((N : ℚ) • br u₀ v₀), ?_, rfl⟩
    intro i
    rcases hN_bracket u₀ v₀ hu₀ hv₀ i with ⟨z, hz⟩
    simp only [Nat.cast_one, one_mul] at hz
    exact ⟨(D : ℤ) * z, by simp [hz]⟩
  · intro v
    rw [hscaled_iff, hscaled_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨A u, (hA u).mp hu, by simp⟩
    · rintro ⟨w, hw, hAv⟩
      refine ⟨A.symm w, ?_, ?_⟩
      · rw [hA]
        simpa using hw
      · apply A.injective
        simp [hAv]
  · intro u hu v hv p q hqD
    rcases hqD with ⟨r, hr⟩
    have hq_ne : (q : ℚ) ≠ 0 := by
      intro h0
      have hq0 : q = 0 := Nat.cast_eq_zero.mp h0
      rw [hq0, zero_mul] at hr
      omega
    rcases (hscaled_iff u).mp hu with ⟨u₀, hu₀, rfl⟩
    rcases (hscaled_iff v).mp hv with ⟨v₀, hv₀, rfl⟩
    have hcalc : ((p : ℚ) / (q : ℚ)) • br ((M : ℚ) • u₀) ((M : ℚ) • v₀) =
        (M : ℚ) • (((p : ℚ) * (r : ℚ)) • ((N : ℚ) • br u₀ v₀)) := by
      simp only [map_smul, LinearMap.smul_apply, smul_smul]
      congr 1
      have hM_eq : (M : ℚ) = (q : ℚ) * (r : ℚ) * (N : ℚ) := by
        simp only [M, hr, Nat.cast_mul]
      rw [hM_eq]
      field_simp [hq_ne]
    rw [hcalc, hscaled_iff]
    refine ⟨((p : ℚ) * (r : ℚ)) • ((N : ℚ) • br u₀ v₀), ?_, rfl⟩
    intro i
    rcases hN_bracket u₀ v₀ hu₀ hv₀ i with ⟨z, hz⟩
    simp only [Nat.cast_one, one_mul] at hz
    exact ⟨p * (r : ℤ) * z, by simp [hz]⟩
