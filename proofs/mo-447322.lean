import OMAStatements.S_mo_447322
import Mathlib

namespace W223A
open scoped ContDiff

noncomputable def Q {m : ℕ} (H : Fin m → Fin m → ℝ) (w : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * H i j * w j

lemma key {m : ℕ} (H : Fin (m+1) → Fin (m+1) → ℝ) (hs : ∀ i j, H i j = H j i)
    (ha : H 0 0 ≠ 0) (w : Fin (m+1) → ℝ) :
    Q H w = H 0 0 * (w 0 + (∑ j : Fin m, H 0 j.succ * w j.succ) / H 0 0) ^ 2 +
      Q (fun i j => H i.succ j.succ - H 0 i.succ * H 0 j.succ / H 0 0) (fun i => w i.succ) := by
  unfold Q
  simp only [Fin.sum_univ_succ]
  have h1 : ∀ i : Fin m, H i.succ 0 = H 0 i.succ := fun i => hs _ _
  simp only [h1]
  have h2 : ∑ i : Fin m, ∑ j : Fin m, w i.succ * (H i.succ j.succ - H 0 i.succ * H 0 j.succ / H 0 0) * w j.succ
      = ∑ i : Fin m, ∑ j : Fin m, w i.succ * H i.succ j.succ * w j.succ
        - (∑ j : Fin m, H 0 j.succ * w j.succ) * (∑ j : Fin m, H 0 j.succ * w j.succ) / H 0 0 := by
    rw [Finset.sum_mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h2]
  have h3 : ∑ j : Fin m, w 0 * H 0 j.succ * w j.succ = w 0 * ∑ j : Fin m, H 0 j.succ * w j.succ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have h4 : ∑ i : Fin m, w i.succ * H 0 i.succ * w 0 = w 0 * ∑ j : Fin m, H 0 j.succ * w j.succ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_add_distrib, h3, h4]
  field_simp
  ring

theorem gen (n : ℕ) : ∀ (m : ℕ) (H : (Fin n → ℝ) → Fin m → Fin m → ℝ) (u : (Fin n → ℝ) → Fin m → ℝ),
    (∀ i j, ContDiff ℝ ω (fun z => H z i j)) → (∀ i, ContDiff ℝ ω (fun z => u z i)) →
    (∀ z i j, H z i j = H z j i) → (∀ z v, v ≠ 0 → 0 < Q (H z) v) →
    ∃ g : Fin m → (Fin n → ℝ) → ℝ, (∀ k, ContDiff ℝ ω (g k)) ∧
      ∀ z, Q (H z) (u z) = ∑ k, (g k z) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro H u _ _ _ _
    exact ⟨Fin.elim0, fun k => Fin.elim0 k, fun z => by simp [Q]⟩
  | succ m ih =>
    intro H u hH hu hs hp
    have ha : ∀ z, 0 < H z 0 0 := by
      intro z
      have := hp z (Pi.single 0 1) (by simp)
      simpa [Q, Pi.single_apply, Finset.sum_ite_eq'] using this
    set S : (Fin n → ℝ) → Fin m → Fin m → ℝ :=
      fun z i j => H z i.succ j.succ - H z 0 i.succ * H z 0 j.succ / H z 0 0 with hS
    have hSc : ∀ i j, ContDiff ℝ ω (fun z => S z i j) := by
      intro i j
      exact (hH _ _).sub (((hH _ _).mul (hH _ _)).div (hH _ _) (fun z => (ha z).ne'))
    have hSs : ∀ z i j, S z i j = S z j i := by
      intro z i j; simp only [hS, hs z i.succ j.succ]; ring
    have hSp : ∀ z v, v ≠ 0 → 0 < Q (S z) v := by
      intro z v hv
      set t := -(∑ j : Fin m, H z 0 j.succ * v j) / H z 0 0
      have hw : (Fin.cons t v : Fin (m+1) → ℝ) ≠ 0 := by
        intro h; apply hv; funext i
        have := congrFun h i.succ; simpa using this
      have := hp z _ hw
      rw [key (H z) (hs z) (ha z).ne'] at this
      have e : (Fin.cons t v : Fin (m+1) → ℝ) 0 + (∑ j : Fin m, H z 0 j.succ * (Fin.cons t v : Fin (m+1) → ℝ) j.succ) / H z 0 0 = 0 := by
        simp only [Fin.cons_zero, Fin.cons_succ, t]; ring
      rw [e] at this
      simpa using this
    obtain ⟨g', hg'c, hg'⟩ := ih S (fun z i => u z i.succ) hSc (fun i => hu _) hSs hSp
    refine ⟨Fin.cons (fun z => Real.sqrt (H z 0 0) * (u z 0 + (∑ j : Fin m, H z 0 j.succ * u z j.succ) / H z 0 0)) g', ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ (fun k => ?_) k
      · simp only [Fin.cons_zero]
        refine ((hH 0 0).sqrt (fun z => (ha z).ne')).mul ((hu 0).add ?_)
        exact (ContDiff.sum fun j _ => (hH _ _).mul (hu _)).div (hH _ _) (fun z => (ha z).ne')
      · simpa using hg'c k
    · intro z
      rw [key (H z) (hs z) (ha z).ne', Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hg' z, mul_pow, Real.sq_sqrt (ha z).le]

end W223A

open scoped ContDiff in
open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_447322.main := by
  intro n m u H hu hH hP
  obtain ⟨g, hgc, hg⟩ := W223A.gen n m (fun z i j => H z i j) u hH hu
    (fun z i j => by
      have := (hP z).isHermitian.apply i j
      simpa using this.symm)
    (fun z v hv => by
      have := (hP z).dotProduct_mulVec_pos hv
      simpa [W223A.Q, dotProduct, mulVec, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using this)
  refine ⟨g, hgc, fun z => ?_⟩
  rw [← hg z]
  simp [W223A.Q, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

