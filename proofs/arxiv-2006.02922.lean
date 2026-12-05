import OMAStatements.S_arxiv_2006_02922
import Mathlib

namespace OMA.S_arxiv_2006_02922
open Polynomial

lemma three_plane : (3 : Plane) = 0 := by
  have h := CharP.cast_eq_zero Plane 3
  exact_mod_cast h

lemma three_coeff : (3 : Coeff) = 0 := by
  have h := CharP.cast_eq_zero Coeff 3
  exact_mod_cast h

lemma orbit_comp_shift : orbit.comp shift = orbit := by
  unfold orbit shift
  simp only [sub_comp, pow_comp, X_comp, mul_comp, C_comp, map_pow]
  linear_combination ((X : Plane) ^ 2 * C (X : Coeff) + X * C (X : Coeff) ^ 2) * three_plane

lemma orbit_deg_aux : degree (C ((X : Coeff) ^ 2) * X : Plane) < ((3 : ℕ) : WithBot ℕ) := by
  refine lt_of_le_of_lt (degree_C_mul_X_le _) ?_
  norm_num

lemma orbit_monic : orbit.Monic := by
  unfold orbit
  exact monic_X_pow_sub orbit_deg_aux

lemma orbit_natDegree : orbit.natDegree = 3 := by
  unfold orbit
  have h1 : (C ((X : Coeff) ^ 2) * X : Plane).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (le_of_eq natDegree_X)
  have h2 : (C ((X : Coeff) ^ 2) * X : Plane).natDegree < ((X : Plane) ^ 3).natDegree := by
    rw [natDegree_X_pow]; omega
  rw [natDegree_sub_eq_left_of_natDegree_lt h2, natDegree_X_pow]

lemma orbit_ne_one : orbit ≠ 1 := by
  intro h1
  have h := orbit_natDegree
  rw [h1, natDegree_one] at h
  omega

lemma small_aux (a b c : Coeff)
    (h : (C a + C b * X + C c * X ^ 2 : Plane).comp shift = C a + C b * X + C c * X ^ 2) :
    b = 0 ∧ c = 0 := by
  have e0 := congrArg (eval 0) h
  have e1 := congrArg (eval (X : Coeff)) h
  simp only [shift, eval_comp, eval_add, eval_mul, eval_pow, eval_C, eval_X] at e0 e1
  have hX : (X : Coeff) ≠ 0 := X_ne_zero
  have hc : c * (X : Coeff) ^ 2 = 0 := by
    linear_combination e0 - e1 + c * (X : Coeff) ^ 2 * three_coeff
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp hc with h1 | h1
    · exact h1
    · exact absurd (pow_eq_zero_iff (two_ne_zero)|>.mp h1) hX
  have hb : b * (X : Coeff) = 0 := by
    linear_combination e0 - hc
  have hb0 : b = 0 := by
    rcases mul_eq_zero.mp hb with h1 | h1
    · exact h1
    · exact absurd h1 hX
  exact ⟨hb0, hc0⟩

lemma small_inv (r : Plane) (hd : r.natDegree ≤ 2) (h : r.comp shift = r) :
    r = C (r.coeff 0) := by
  have hr : r = C (r.coeff 0) + C (r.coeff 1) * X + C (r.coeff 2) * X ^ 2 := by
    have := as_sum_range_C_mul_X_pow' r (n := 3) (by omega)
    simpa [Finset.sum_range_succ] using this
  have h' := h
  rw [hr] at h'
  obtain ⟨hb, hc⟩ := small_aux _ _ _ h'
  rw [hb, hc] at hr
  simpa using hr

lemma inv_imp : ∀ (n : ℕ) (p : Plane), p.natDegree ≤ n → p.comp shift = p →
    ∃ q : Plane, p = q.comp orbit := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp h
    by_cases hsmall : p.natDegree ≤ 2
    · refine ⟨C (p.coeff 0), ?_⟩
      rw [C_comp]
      exact small_inv p hsmall h
    · have hpe : p %ₘ orbit + orbit * (p /ₘ orbit) = p := modByMonic_add_div p orbit
      have hrdeg : (p %ₘ orbit).degree < orbit.degree := degree_modByMonic_lt p orbit_monic
      have hod : orbit.degree = ((3 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree orbit_monic.ne_zero, orbit_natDegree]
      have hrnat : (p %ₘ orbit).natDegree ≤ 2 := by
        have h4 := natDegree_modByMonic_lt p orbit_monic orbit_ne_one
        rw [orbit_natDegree] at h4
        omega
      have hsd : shift.natDegree = 1 := by
        unfold shift
        exact natDegree_X_add_C _
      have key : ((p %ₘ orbit).comp shift) + orbit * ((p /ₘ orbit).comp shift) = p := by
        conv_rhs => rw [← h, ← hpe]
        simp [orbit_comp_shift]
      have hdeg' : ((p %ₘ orbit).comp shift).degree < orbit.degree := by
        rw [hod]
        have h1 : ((p %ₘ orbit).comp shift).natDegree ≤ 2 := by
          rw [natDegree_comp, hsd]; omega
        refine lt_of_le_of_lt (natDegree_le_iff_degree_le.mp h1) ?_
        norm_num
      obtain ⟨hd', hr'⟩ := div_modByMonic_unique ((p /ₘ orbit).comp shift)
        ((p %ₘ orbit).comp shift) orbit_monic ⟨key, hdeg'⟩
      have hrc := small_inv (p %ₘ orbit) hrnat hr'.symm
      have hdn : (p /ₘ orbit).natDegree < n := by
        rw [natDegree_divByMonic p orbit_monic, orbit_natDegree]
        omega
      obtain ⟨q, hq⟩ := ih _ hdn (p /ₘ orbit) le_rfl hd'.symm
      refine ⟨C ((p %ₘ orbit).coeff 0) + X * q, ?_⟩
      conv_lhs => rw [← hpe, hrc, hq]
      simp

lemma inv_iff (p : Plane) : p.comp shift = p ↔ ∃ q : Plane, p = q.comp orbit := by
  constructor
  · intro h
    exact inv_imp p.natDegree p le_rfl h
  · rintro ⟨q, rfl⟩
    rw [comp_assoc, orbit_comp_shift]

end OMA.S_arxiv_2006_02922

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_02922.main := by
  refine ⟨OMA.S_arxiv_2006_02922.inv_iff, ?_⟩
  intro p
  constructor
  · intro h
    have h1 : p.fst.comp OMA.S_arxiv_2006_02922.shift = p.fst := congrArg TrivSqZeroExt.fst h
    have h2 : p.snd.comp OMA.S_arxiv_2006_02922.shift = p.snd := congrArg TrivSqZeroExt.snd h
    obtain ⟨q, hq⟩ := (OMA.S_arxiv_2006_02922.inv_iff _).mp h1
    obtain ⟨r, hr⟩ := (OMA.S_arxiv_2006_02922.inv_iff _).mp h2
    exact ⟨q, r, TrivSqZeroExt.ext hq hr⟩
  · rintro ⟨q, r, rfl⟩
    have h1 := (OMA.S_arxiv_2006_02922.inv_iff (q.comp OMA.S_arxiv_2006_02922.orbit)).mpr ⟨q, rfl⟩
    have h2 := (OMA.S_arxiv_2006_02922.inv_iff (r.comp OMA.S_arxiv_2006_02922.orbit)).mpr ⟨r, rfl⟩
    exact TrivSqZeroExt.ext h1 h2
