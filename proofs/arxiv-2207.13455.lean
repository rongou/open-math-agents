import OMAStatements.S_arxiv_2207_13455
import Mathlib

open OMA.S_arxiv_2207_13455 Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_13455.main := by
  classical
  intro X _ _ ⟨le, hlin, hF⟩ U hU hcov
  have := hlin
  by_contra hno
  have hpick (k) : ∃ p, ∀ j ≤ k, p ∉ U j := by
    obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).1 fun e => hno ⟨k + 1, e⟩
    exact ⟨p, fun j hj hpj => hp (mem_iUnion₂.2 ⟨j, by omega, hpj⟩)⟩
  choose x hx using hpick
  have hcv (y) : ∃ j, y ∈ U j := mem_iUnion.1 (by simp [hcov])
  obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq le x
  have hTc : IsClosed (range (x ∘ g)) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨j, hj⟩ := hcv y
    let F : Set X := (Finset.range j).image x \ {y}
    refine ⟨U j \ F, fun z ⟨hzU, hzF⟩ ⟨n, hzn⟩ => ?_,
      (hU j).sdiff (((Finset.range j).image x).finite_toSet.diff).isClosed, hj, by simp [F]⟩
    dsimp only [Function.comp_apply] at hzn; subst hzn
    have hk : g n < j := by by_contra hge; exact hx _ _ (by omega) hzU
    by_cases hny : x (g n) = y
    · exact hy ⟨n, hny⟩
    · exact hzF ⟨Finset.mem_coe.2 (Finset.mem_image_of_mem x (Finset.mem_range.2 hk)), hny⟩
  obtain ⟨⟨_, ⟨k0, rfl⟩, ha⟩, _, ⟨k, rfl⟩, hb⟩ := hF _ hTc ⟨_, 0, rfl⟩
  rcases hg with hinc | hdec
  · obtain ⟨j, hj⟩ := hcv (x (g k))
    have heq : x (g (k + j + 1)) = x (g k) :=
      antisymm (hb _ ⟨k + j + 1, rfl⟩) (hinc k (k + j + 1) (by omega))
    have hge : j ≤ g (k + j + 1) := by have := g.strictMono.le_apply (x := k + j + 1); omega
    exact hx _ j hge (heq ▸ hj)
  · exact hdec k0 (k0 + 1) (by omega) (ha _ ⟨k0 + 1, rfl⟩)
