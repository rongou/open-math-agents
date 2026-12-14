import OMAReductions.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R1
import Mathlib

-- Step opg-extremal-4-neighbour-bootstrap-percolation-in-the-hypercube.R1.H1
-- Extracted rank_lower section from the merged root proof proofs/opg-extremal-4-neighbour-bootstrap-percolation-in-the-hypercube.lean.
-- All credit for the mathematics goes to the original proof author.

namespace OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
def PlatformStatement : Prop := 
    ∀ d : ℕ, 4 ≤ d → d ≠ 5 →
      m (hypercube d) 4 = (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1

end OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

section


namespace Hypercube.Rank
open Polynomial Finset
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
noncomputable section
variable {d : ℕ}
abbrev Vertex (d : ℕ) := Fin d → Bool
abbrev Params (d : ℕ) := (s : Finset (Fin d)) → (Fin (4 - s.card) → ℚ)
private def Rank_factor (s : Finset (Fin d)) : ℚ[X] := ∏ i ∈ s, (X - C (i.val : ℚ))
private def Rank_coeffP (c : Params d) (s : Finset (Fin d)) : ℚ[X] :=
  ((degreeLTEquiv ℚ (4 - s.card)).symm (c s)).val
private def Rank_term (c : Params d) (s : Finset (Fin d)) : ℚ[X] := Rank_factor s * Rank_coeffP c s
private def Rank_fieldP (c : Params d) (s : Finset (Fin d)) : ℚ[X] := ∑ t ∈ s.powerset, Rank_term c t
private def Rank_support (x : Vertex d) := univ.filter (fun i => x i = true)
private theorem Rank_term_low (c : Params d) (s : Finset (Fin d)) : Rank_term c s ∈ degreeLT ℚ 4 := by
  have h := mem_degreeLT.mp ((degreeLTEquiv ℚ (4-s.card)).symm (c s)).prop
  change (Rank_coeffP c s).degree < _ at h
  by_cases hz : Rank_coeffP c s = 0
  · simp [Rank_term,hz]
  rw [← natDegree_lt_iff_degree_lt hz] at h
  have ha : (Rank_factor s).natDegree ≤ s.card := by
    simpa only [Rank_factor, natDegree_X_sub_C, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using (natDegree_prod_le s (fun (i : Fin d) => (X : ℚ[X]) - C (i.val : ℚ)))
  have hb : (Rank_factor s * Rank_coeffP c s).natDegree ≤ (Rank_factor s).natDegree + (Rank_coeffP c s).natDegree := natDegree_mul_le
  by_cases ht : Rank_term c s = 0
  · simp [ht]
  rw [mem_degreeLT]
  rw [← natDegree_lt_iff_degree_lt ht]
  unfold Rank_term
  omega
private theorem Rank_field_low (c : Params d) (s : Finset (Fin d)) : Rank_fieldP c s ∈ degreeLT ℚ 4 :=
  (degreeLT ℚ 4).sum_mem fun t _ => Rank_term_low c t

private theorem Rank_recover (c : Params d) (h : ∀ s, Rank_fieldP c s = 0) : c = 0 := by
  classical
  funext s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have he : Rank_term c s = 0 := by
      have hh := h s
      unfold Rank_fieldP at hh
      rw [Finset.sum_eq_single s] at hh
      · exact hh
      · intro t hts ht
        have hi := ih t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hts,ht⟩)
        simp [Rank_term,Rank_coeffP,hi]
      · simp
    have hf : Rank_factor s ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero _)
    have hz := (mul_eq_zero.mp he).resolve_left hf
    have hh : (degreeLTEquiv ℚ (4 - s.card)).symm (c s) = 0 := Subtype.ext hz
    exact (degreeLTEquiv ℚ (4 - s.card)).symm.injective (by simpa using hh)
private theorem Rank_eval_insert (c : Params d) (s : Finset (Fin d)) (i : Fin d) (hi : i ∉ s) :
    (Rank_fieldP c (insert i s)).eval (i.val : ℚ) = (Rank_fieldP c s).eval (i.val : ℚ) := by
  rw [Rank_fieldP, sum_powerset_insert hi, eval_add, eval_finsetSum]
  suffices hh : ∀ t ∈ s.powerset, (Rank_term c (insert i t)).eval (i.val : ℚ) = 0 by
    simp [Finset.sum_eq_zero hh, Rank_fieldP, eval_finsetSum]
  intro t ht
  have hnot : i ∉ t := fun hit => hi (mem_powerset.mp ht hit)
  simp [Rank_term, Rank_factor, Finset.prod_insert hnot]

private theorem Rank_eval_erase (c : Params d) (s : Finset (Fin d)) (i : Fin d) :
    (Rank_fieldP c s).eval (i.val : ℚ) = (Rank_fieldP c (s.erase i)).eval (i.val : ℚ) := by
  by_cases hi : i ∈ s
  · simpa [hi] using Rank_eval_insert c (s.erase i) i (Finset.notMem_erase i s)
  · simp [hi]

private theorem Rank_direction {x y : Vertex d} (h : (hypercube d).Adj x y) : DiffOne x y := by
  obtain ⟨_, hxy | hyx⟩ := h
  · exact hxy
  · obtain ⟨i,hi,hj⟩ := hyx
    exact ⟨i,Ne.symm hi,fun j hj' => (hj j hj').symm⟩

private theorem Rank_propagate (c : Params d) {x : Vertex d} {A : Set (Vertex d)}
    (ha : ∀ y ∈ A, Rank_fieldP c (Rank_support y) = 0)
    (hx : 4 ≤ ((hypercube d).neighborSet x ∩ A).ncard) : Rank_fieldP c (Rank_support x) = 0 := by
  classical
  let N := (hypercube d).neighborSet x ∩ A
  have spec (y : N) := Rank_direction y.property.1
  let dir (y : N) : Fin d := (spec y).choose
  have hd (y : N) : x (dir y) ≠ y.val (dir y) ∧ ∀ j, j ≠ dir y → x j = y.val j :=
    (spec y).choose_spec
  have inj : Function.Injective dir := by
    intro a b hab
    apply Subtype.ext
    funext j
    by_cases hj : j = dir a
    · have h1 := (hd a).1
      have h2 := (hd b).1
      rw [←hab] at h2
      subst j
      have hb (u v w : Bool) (hv : u ≠ v) (hw : u ≠ w) : v = w := by
        cases u <;> cases v <;> cases w <;> simp_all
      exact hb _ _ _ h1 h2
    · exact ((hd a).2 j hj).symm.trans ((hd b).2 j (hab ▸ hj))
  by_contra hn
  apply hn
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun y : N => ((dir y).val : ℚ))
  · intro a b h
    apply inj
    apply Fin.ext
    change ((dir a).val : ℚ) = ((dir b).val : ℚ) at h
    exact_mod_cast h
  · intro y
    have he : (Rank_support x).erase (dir y) = (Rank_support y.val).erase (dir y) := by
      ext j
      by_cases hj : j = dir y
      · simp [hj]
      · simp [Rank_support,hj,(hd y).2 j hj]
    rw [Rank_eval_erase c (Rank_support x) (dir y), he, ← Rank_eval_erase, ha y.val y.property.2, eval_zero]
  · have hl := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp (Rank_field_low c (Rank_support x)))
    apply hl.trans_le
    simpa only [N,Set.fintypeCard_eq_ncard] using hx
private def Rank_sample (A : Set (Vertex d)) : Params d →ₗ[ℚ] (A → Fin 4 → ℚ) where
  toFun c x := degreeLTEquiv ℚ 4 ⟨_,Rank_field_low c (Rank_support x.val)⟩
  map_add' c b := by
    funext x
    change degreeLTEquiv ℚ 4 _ = degreeLTEquiv ℚ 4 _ + degreeLTEquiv ℚ 4 _
    rw [← map_add]; congr 1; apply Subtype.ext
    simp [Rank_fieldP,Rank_term,Rank_coeffP,Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' k c := by
    funext x
    change degreeLTEquiv ℚ 4 _ = k • degreeLTEquiv ℚ 4 _
    rw [← map_smul]; congr 1; apply Subtype.ext
    simp [Rank_fieldP,Rank_term,Rank_coeffP,Pi.smul_apply, Finset.smul_sum]

private theorem Rank_sample_inj {A : Set (Vertex d)} (hA : Percolates (hypercube d) 4 A) :
    Function.Injective (Rank_sample A) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro c hc
  change Rank_sample A c = 0 at hc
  have hz : ∀ n, ∀ x ∈ infectIter (hypercube d) 4 A n, Rank_fieldP c (Rank_support x) = 0 := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hh := congrFun hc (⟨x,hx⟩ : A)
      change degreeLTEquiv ℚ 4 ⟨_,Rank_field_low c (Rank_support x)⟩ = 0 at hh
      exact congrArg Subtype.val ((degreeLTEquiv ℚ 4).map_eq_zero_iff.mp hh)
    | succ n ih =>
      intro x hx
      rcases hx with old | new
      · exact ih x old
      · exact Rank_propagate c ih new
  apply Rank_recover c
  intro s
  let x : Vertex d := fun i => decide (i ∈ s)
  obtain ⟨n,hn⟩ := hA x
  simpa [Rank_support,x] using hz n x hn


theorem parameter_bound {A : Set (Vertex d)} (hA : Percolates (hypercube d) 4 A) :
    (∑ s : Finset (Fin d), (4 - s.card)) ≤ 4 * A.ncard := by
  classical
  have h := LinearMap.finrank_le_finrank_of_injective (Rank_sample_inj hA)
  change Module.finrank ℚ ((s : Finset (Fin d)) → Fin (4-s.card) → ℚ) ≤
    Module.finrank ℚ (A → Fin 4 → ℚ) at h
  rw [Module.finrank_pi_fintype,Module.finrank_pi_fintype] at h
  simpa only [Module.finrank_pi, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id, Set.fintypeCard_eq_ncard, Nat.mul_comm] using h

private theorem Rank_count (d : ℕ) : (∑ s : Finset (Fin d), (4 - s.card)) =
    4 + 3*d + 2*d.choose 2 + d.choose 3 := by
  classical
  have hh := Finset.sum_powerset_apply_card (fun m => 4-m) (x := (univ : Finset (Fin d)))
  simp only [powerset_univ,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hh
  rw [hh]
  have he : (∑ m ∈ range (d+1), d.choose m * (4-m)) = ∑ m ∈ range 4, d.choose m * (4-m) := by
    rcases le_total (d+1) 4 with h | h
    · apply Finset.sum_subset (Finset.range_mono h)
      intro m _ hm
      have hm' : d < m := by simp only [mem_range] at hm; omega
      simp [Nat.choose_eq_zero_of_lt hm']
    · symm
      apply Finset.sum_subset (Finset.range_mono h)
      intro m _ hm
      have hm' : 4 ≤ m := by simp only [mem_range] at hm; omega
      simp [Nat.sub_eq_zero_of_le hm']
  rw [he]
  simp [sum_range_succ]; ring


private theorem Rank_six_count (d : ℕ) :
    6 * (4 + 3*d + 2*d.choose 2 + d.choose 3) = d*(d^2 + 3*d + 14) + 24 := by
  have h2 (n : ℕ) : 2 * n.choose 2 + n = n^2 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.choose_succ_succ]; simp; nlinarith
  induction d with
  | zero => decide
  | succ d ih =>
    simp only [show (3:ℕ) = 2+1 from rfl, Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith [h2 d]

theorem seed_lower {A : Set (Vertex d)} (hA : Percolates (hypercube d) 4 A) :
    (d*(d^2+3*d+14)+23)/24+1 ≤ A.ncard := by
  have hh := parameter_bound hA
  rw [Rank_count] at hh
  have he := Rank_six_count d
  omega

end
end Hypercube.Rank

namespace Hypercube
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

theorem rank_lower (d : ℕ) : (d*(d^2+3*d+14)+23)/24+1 ≤ m (hypercube d) 4 := by
  apply le_csInf
  · exact ⟨(Set.univ : Set (Rank.Vertex d)).ncard, Set.univ,rfl,fun x => ⟨0,Set.mem_univ x⟩⟩
  · rintro k ⟨A,rfl,hA⟩
    exact Rank.seed_lower hA
end Hypercube

theorem OMA.solution : OMA.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R1.H1 :=
  fun d _ => Hypercube.rank_lower d
