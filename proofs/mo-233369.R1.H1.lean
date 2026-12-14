import OMAReductions.R_mo_233369_R1

-- Credit: @alan008
/-!
A zero-sum column has at least twice the absolute mass of its diagonal
entry. Summing this bound over the finite core costs at most the full
variation. For short times the diagonal retains 3/4 of the core mass,
so the full variation would have to be at least 9/8 of itself.
-/

namespace ShortTransition
open OMA.S_mo_233369 Filter Topology

variable {S : Type}

lemma twice_le_mass {x : S → ℝ} (hx : Summable x) (hz : ∑' k, x k = 0) (l : S) :
    2 * |x l| ≤ ∑' k, |x k| := by
  have ha := hx.abs
  rcases le_total 0 (x l) with h | h
  · have b : |x l| + x l ≤ ∑' k, (|x k| + x k) :=
      (ha.add hx).le_tsum l (fun k _ => by linarith [neg_le_abs (x k)])
    rw [ha.tsum_add hx, hz, add_zero, abs_of_nonneg h] at b
    rw [abs_of_nonneg h, two_mul]
    exact b
  · have b : |x l| - x l ≤ ∑' k, (|x k| - x k) :=
      (ha.sub hx).le_tsum l (fun k _ => sub_nonneg.mpr (le_abs_self _))
    rw [ha.tsum_sub hx, hz, sub_zero, abs_of_nonpos h] at b
    rw [abs_of_nonpos h, two_mul, ← sub_eq_add_neg]
    exact b

lemma column_summable {P : ℝ → S → S → ℝ} (hp : IsTransitionFunction P)
    {t : ℝ} (ht : 0 ≤ t) {u : S → ℝ} (hu : Summable u) (l : S) :
    Summable fun k => u k * P t k l := by
  apply Summable.of_norm_bounded hu.abs
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg t ht k l)]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact ((hp.summable t ht k).le_tsum l (fun j _ => hp.nonneg t ht k j)).trans_eq
    (hp.stochastic t ht k)

lemma core_bound {P : ℝ → S → S → ℝ} (hp : IsTransitionFunction P)
    {t : ℝ} (ht : 0 ≤ t) (K : Finset S) (diag : ∀ l ∈ K, 3 / 4 < P t l l)
    {w : S → ℝ} (hw : Summable w) (hz : ∀ l, ∑' k, w k * P t k l = 0) :
    3 / 2 * (∑ l ∈ K, |w l|) ≤ ∑' k, |w k| := by
  let f (l k : S) := |w k| * P t k l
  have hs : ∀ l ∈ K, Summable (f l) := fun l _ => column_summable hp ht hw.abs l
  calc
    _ ≤ ∑ l ∈ K, ∑' k, f l k := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro l hl
      have bound := twice_le_mass (column_summable hp ht hw l) (hz l) l
      simp only [abs_mul, abs_of_nonneg (hp.nonneg t ht _ _)] at bound
      change 3 / 2 * |w l| ≤ ∑' k, |w k| * P t k l
      exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left (diag l hl).le (abs_nonneg (w l))]) bound
    _ = ∑' k, ∑ l ∈ K, f l k := (Summable.tsum_finsetSum hs).symm
    _ ≤ _ := by
      refine (summable_sum hs).tsum_le_tsum (fun k => ?_) hw.abs
      unfold f
      rw [← Finset.mul_sum]
      apply mul_le_of_le_one_right (abs_nonneg _)
      exact ((hp.summable t ht k).sum_le_tsum K (fun j _ => hp.nonneg t ht k j)).trans_eq
        (hp.stochastic t ht k)

end ShortTransition

open ShortTransition Filter Topology in
theorem OMA.solution : OMA.R_mo_233369_R1.H1 := by
  intro S _ P hp K
  have close : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i ∈ K, 3 / 4 < P h i i := by
    refine (eventually_all_finset K).mpr (fun i _ => ?_)
    exact (hp.standard i).eventually (lt_mem_nhds (by norm_num : (3 : ℝ) / 4 < 1))
  obtain ⟨δ, hδ, hK⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp close
  refine ⟨δ, hδ, ?_⟩
  intro h hh hd u v hu hv core eq
  have hw : Summable (fun k => u k - v k) := hu.sub hv
  have ker (l : S) : ∑' k, (u k - v k) * P h k l = 0 := by
    simp only [sub_mul]
    rw [(column_summable hp hh.le hu l).tsum_sub (column_summable hp hh.le hv l), eq, sub_self]
  have bound := core_bound hp hh.le K (hK (show h ∈ Set.Ioc 0 δ from ⟨hh, hd⟩)) hw ker
  funext k
  have term : |u k - v k| ≤ ∑' i, |u i - v i| :=
    hw.abs.le_tsum k (fun i _ => abs_nonneg _)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))
