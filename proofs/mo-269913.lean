import OMAStatements.S_mo_269913
import Mathlib

namespace OMA.MO269913

open OMA.S_mo_269913

open OMA.S_mo_269913

open Filter Topology

structure Pt where
  x : ℝ
  d : ℕ

theorem Pt.ext' : ∀ (p q : Pt), p.x = q.x → p.d = q.d → p = q
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

noncomputable def dd (p q : Pt) : ℝ := max |p.x - q.x| (if p.d = q.d then 0 else 1)

theorem dd_self (p : Pt) : dd p p = 0 := by
  simp [dd]

theorem dd_comm (p q : Pt) : dd p q = dd q p := by
  unfold dd
  rw [abs_sub_comm p.x q.x]
  by_cases h : p.d = q.d
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

theorem dd_tri (p q r : Pt) : dd p r ≤ dd p q + dd q r := by
  unfold dd
  have h1 : |p.x - r.x| ≤ |p.x - q.x| + |q.x - r.x| := abs_sub_le _ _ _
  have a1 := le_max_left |p.x - q.x| (if p.d = q.d then (0:ℝ) else 1)
  have a2 := le_max_left |q.x - r.x| (if q.d = r.d then (0:ℝ) else 1)
  have b1 := le_max_right |p.x - q.x| (if p.d = q.d then (0:ℝ) else 1)
  have b2 := le_max_right |q.x - r.x| (if q.d = r.d then (0:ℝ) else 1)
  have n1 := abs_nonneg (p.x - q.x)
  have n2 := abs_nonneg (q.x - r.x)
  refine max_le (by linarith) ?_
  by_cases h : p.d = r.d
  · rw [if_pos h]
    linarith
  · rw [if_neg h]
    by_cases h' : p.d = q.d
    · have h'' : ¬ q.d = r.d := fun e => h (h'.trans e)
      rw [if_neg h''] at b2 ⊢
      linarith
    · rw [if_neg h'] at b1 ⊢
      linarith

theorem dd_eq (p q : Pt) (h : dd p q = 0) : p = q := by
  unfold dd at h
  have a1 := le_max_left |p.x - q.x| (if p.d = q.d then (0:ℝ) else 1)
  have b1 := le_max_right |p.x - q.x| (if p.d = q.d then (0:ℝ) else 1)
  rw [h] at a1 b1
  have hx : p.x = q.x := by
    have h2 := abs_nonpos_iff.mp a1
    linarith
  have hd : p.d = q.d := by
    by_contra hne
    rw [if_neg hne] at b1
    linarith
  exact Pt.ext' p q hx hd

noncomputable instance : MetricSpace Pt where
  dist := dd
  dist_self := dd_self
  dist_comm := dd_comm
  dist_triangle := dd_tri
  eq_of_dist_eq_zero := dd_eq _ _

theorem dist_def (p q : Pt) : dist p q = dd p q := rfl

def Vs (ρ : ℝ) : Set Pt := {p | (∃ j : ℤ, p.x = j * ρ) ∧ (1 < ρ → p.d = 0)}

theorem maxsep (ρ : ℝ) (hρ : 0 < ρ) : IsMaxSep ρ (Vs ρ) := by
  unfold IsMaxSep
  constructor
  · rintro p ⟨⟨j, hj⟩, hp⟩ q ⟨⟨j', hj'⟩, hq⟩ hne
    rw [dist_def]
    unfold dd
    by_cases hd : p.d = q.d
    · have hjj : j ≠ j' := by
        rintro rfl
        exact hne (Pt.ext' p q (hj.trans hj'.symm) hd)
      have h1 : (1:ℝ) ≤ |(j:ℝ) - j'| := by
        have h0 : (1:ℤ) ≤ |j - j'| := Int.one_le_abs (sub_ne_zero.mpr hjj)
        exact_mod_cast h0
      have h2 : |p.x - q.x| = |(j:ℝ) - j'| * ρ := by
        rw [hj, hj', ← sub_mul, abs_mul, abs_of_pos hρ]
      have h3 := mul_le_mul_of_nonneg_right h1 hρ.le
      refine le_trans ?_ (le_max_left _ _)
      rw [h2]
      linarith
    · by_cases hρ1 : 1 < ρ
      · exact absurd ((hp hρ1).trans (hq hρ1).symm) hd
      · refine le_trans ?_ (le_max_right _ _)
        rw [if_neg hd]
        exact not_lt.mp hρ1
  · intro W hVW hW
    refine Set.Subset.antisymm ?_ hVW
    intro w hw
    by_contra hwV
    have hf1 : (⌊w.x / ρ⌋ : ℝ) ≤ w.x / ρ := Int.floor_le _
    have hf2 : w.x / ρ < ⌊w.x / ρ⌋ + 1 := Int.lt_floor_add_one _
    have e : w.x / ρ * ρ = w.x := by
      rw [div_mul_eq_mul_div, mul_div_assoc, div_self hρ.ne', mul_one]
    have p1 := mul_nonneg (sub_nonneg.mpr hf1) hρ.le
    have p2 := mul_pos (sub_pos.mpr hf2) hρ
    have hvV : (⟨⌊w.x / ρ⌋ * ρ, if 1 < ρ then 0 else w.d⟩ : Pt) ∈ Vs ρ :=
      ⟨⟨⌊w.x / ρ⌋, rfl⟩, fun h => if_pos h⟩
    have hdist : dist w (⟨⌊w.x / ρ⌋ * ρ, if 1 < ρ then 0 else w.d⟩ : Pt) < ρ := by
      show max |w.x - ⌊w.x / ρ⌋ * ρ| (if w.d = (if 1 < ρ then 0 else w.d) then (0:ℝ) else 1) < ρ
      have h1 : |w.x - ⌊w.x / ρ⌋ * ρ| < ρ := by
        rw [abs_lt]
        constructor <;> linarith
      refine max_lt h1 ?_
      by_cases hρ1 : 1 < ρ
      · rw [if_pos hρ1]
        split_ifs <;> linarith
      · rw [if_neg hρ1, if_pos rfl]
        exact hρ
    have hne : w ≠ (⟨⌊w.x / ρ⌋ * ρ, if 1 < ρ then 0 else w.d⟩ : Pt) := by
      intro e'
      apply hwV
      rw [e']
      exact hvV
    have h4 := hW w hw _ (hVW hvV) hne
    linarith

def Vf (k : ℤ) : Set Pt := Vs ((1 / 6 : ℝ) ^ k)

theorem hmem (d : ℕ) : (⟨0, d⟩ : Pt) ∈ Vf 0 := by
  refine ⟨⟨0, ?_⟩, fun h => ?_⟩
  · simp
  · simp at h

noncomputable def q (d : ℕ) : Vert Vf := ⟨0, ⟨⟨0, d⟩, hmem d⟩⟩

theorem hq : Function.Injective q :=
  fun _ _ hab => congrArg (fun v : Vert Vf => (v.2 : Pt).d) hab

theorem hadj (d : ℕ) : (hypGraph (1 / 6) Vf).Adj (q 0) (q (d + 1)) := by
  refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun e => Nat.succ_ne_zero d (hq e).symm,
    Or.inl (Or.inl ⟨rfl, ⟨(⟨0, 0⟩ : Pt), ?_, ?_⟩⟩)⟩
  · show dist (⟨0, 0⟩ : Pt) ⟨0, 0⟩ ≤ 2 * (1 / 6 : ℝ) ^ (0 : ℤ)
    rw [dist_self]
    norm_num
  · show dd ⟨0, 0⟩ ⟨0, d + 1⟩ ≤ 2 * (1 / 6 : ℝ) ^ (0 : ℤ)
    unfold dd
    refine max_le ?_ ?_
    · norm_num
    · split_ifs <;> norm_num

theorem hvol (R : ℝ) (hR : 1 ≤ R) : vol (1 / 6) Vf (q 0) R = 0 := by
  unfold vol
  rw [Set.Infinite.ncard]
  · simp
  · refine Set.infinite_of_injective_forall_mem (f := fun d => q (d + 1))
      (fun a b hab => Nat.add_right_cancel (hq hab)) (fun d => ⟨(hadj d).reachable, ?_⟩)
    show (((hypGraph (1 / 6) Vf).dist (q 0) (q (d + 1)) : ℕ) : ℝ) ≤ R
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr (hadj d)]
    simpa using hR

theorem hdim : (1 : ENNReal) ≤ dimH (Set.univ : Set Pt) := by
  have hiso : Isometry (fun x : ℝ => (⟨x, 0⟩ : Pt)) := by
    refine Isometry.of_dist_eq (fun a b => ?_)
    rw [Real.dist_eq]
    show max |a - b| (if (0:ℕ) = 0 then (0:ℝ) else 1) = |a - b|
    rw [if_pos rfl]
    exact max_eq_left (abs_nonneg _)
  have h1 := hiso.dimH_image (Set.univ : Set ℝ)
  rw [Real.dimH_univ] at h1
  rw [← h1]
  exact dimH_mono (Set.subset_univ _)

theorem main' : ¬ (∀ (Z : Type) [MetricSpace Z] (r₀ : ℝ), 0 < r₀ → r₀ ≤ 1 / 6 →
      ∀ (V : ℤ → Set Z), (∀ k : ℤ, IsMaxSep (r₀ ^ k) (V k)) → ∀ x₀ : Vert V,
        Tendsto (fun R : ℝ => ENNReal.ofReal ((1 / R) * Real.logb (1 / r₀) (vol r₀ V x₀ R)))
          atTop (𝓝 (dimH (Set.univ : Set Z)))) := by
  intro H
  have h := H Pt (1 / 6) (by norm_num) le_rfl Vf
    (fun k => maxsep _ (zpow_pos (by norm_num) k)) (q 0)
  have h0 : dimH (Set.univ : Set Pt) = 0 := by
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    rw [hvol R hR]
    simp
  have h1 := hdim
  rw [h0] at h1
  exact absurd h1 (not_le.mpr zero_lt_one)

end OMA.MO269913

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269913.main) := by
  exact OMA.MO269913.main'
