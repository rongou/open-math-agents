import OMAStatements.S_arxiv_2003_11739
import Mathlib

/-!
Write `t = s - a` and note `c > 0`. Each region `Λ_u` lies in the left set (a sum over `J` is at
least `t_u ≥ -c` if `u ∈ J`, and at least `0` otherwise), and the left set is convex, so it contains
the hull. Conversely split `t = h - g` into positive and negative parts; the set `J = {t_i < 0}`
gives `∑ g ≤ c`, and `s = (1 - ∑ g / c) • (a + h) + ∑_u (g_u / c) • (a + h - c e_u)`, a convex
combination of points of the regions.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_11739.main := by
  intro n m hn hm r hr1 _ _ _ a c
  have hc : 0 < c := by
    show 0 < (n : ℝ) * (1 - r⁻¹)
    have h1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
    have h2 : (0 : ℝ) < n := by exact_mod_cast hn
    exact mul_pos h2 (by linarith)
  clear_value a c
  apply Set.Subset.antisymm
  · intro s hs
    obtain ⟨g, hg⟩ : ∃ g : Fin m → ℝ, ∀ i, g i = if s i - a i < 0 then -(s i - a i) else 0 :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨h, hh⟩ : ∃ h : Fin m → ℝ, ∀ i, h i = if s i - a i < 0 then 0 else s i - a i :=
      ⟨_, fun _ => rfl⟩
    have hg0 : ∀ i, 0 ≤ g i := fun i => by
      rw [hg]
      split_ifs with h1 <;> linarith
    have hh0 : ∀ i, 0 ≤ h i := fun i => by
      rw [hh]
      split_ifs with h1 <;> linarith
    have hdec : ∀ i, s i = a i + h i - g i := fun i => by
      rw [hg, hh]
      split_ifs <;> ring
    have hsumg : ∑ i, g i ≤ c := by
      have hJ := hs (Finset.univ.filter (fun i => s i - a i < 0))
      rw [Finset.sum_filter] at hJ
      have e : ∑ i, g i = - ∑ i, (if s i - a i < 0 then s i - a i else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hg]
        split_ifs <;> ring
      linarith
    obtain ⟨w, hw0, hws⟩ : ∃ w : Option (Fin m) → ℝ,
        w none = 1 - (∑ i, g i) / c ∧ ∀ u, w (some u) = g u / c :=
      ⟨fun o => Option.elim o (1 - (∑ i, g i) / c) (fun u => g u / c), rfl, fun _ => rfl⟩
    obtain ⟨z, hz0, hzs⟩ : ∃ z : Option (Fin m) → (Fin m → ℝ),
        (∀ i, z none i = a i + h i) ∧
          ∀ u i, z (some u) i = a i + h i - if i = u then c else 0 :=
      ⟨fun o i => Option.elim o (a i + h i) (fun u => a i + h i - if i = u then c else 0),
        fun _ => rfl, fun _ _ => rfl⟩
    have hmem : ∑ o, w o • z o ∈ convexHull ℝ {s : Fin m → ℝ | ∃ u : Fin m,
        a u - c ≤ s u ∧ ∀ i, i ≠ u → a i ≤ s i} := by
      refine (convex_convexHull ℝ _).sum_mem (fun o _ => ?_) ?_ (fun o _ => subset_convexHull ℝ _ ?_)
      · rcases o with _ | u
        · rw [hw0]
          have : (∑ i, g i) / c ≤ 1 := (div_le_one hc).mpr hsumg
          linarith
        · rw [hws]
          exact div_nonneg (hg0 u) hc.le
      · rw [Fintype.sum_option, hw0, Finset.sum_congr rfl (fun u _ => hws u), ← Finset.sum_div]
        ring
      · rcases o with _ | u
        · refine ⟨⟨0, by omega⟩, ?_, fun i _ => ?_⟩
          · rw [hz0]
            linarith [hh0 ⟨0, by omega⟩]
          · rw [hz0]
            linarith [hh0 i]
        · refine ⟨u, ?_, fun i hi => ?_⟩
          · rw [hzs, if_pos rfl]
            linarith [hh0 u]
          · rw [hzs, if_neg hi]
            linarith [hh0 i]
    have hseq : s = ∑ o, w o • z o := by
      funext i
      rw [Finset.sum_apply, Fintype.sum_option]
      simp only [Pi.smul_apply, smul_eq_mul, hw0, hws, hz0, hzs]
      have hterm : ∀ u, g u / c * (a i + h i - if i = u then c else 0) =
          g u / c * (a i + h i) - (if i = u then g u else 0) := by
        intro u
        split_ifs
        · rw [mul_sub, div_mul_cancel₀ _ hc.ne']
        · rw [sub_zero, sub_zero]
      rw [Finset.sum_congr rfl (fun u _ => hterm u), Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.sum_div, Finset.sum_ite_eq, if_pos (Finset.mem_univ i), hdec i]
      ring
    rw [hseq]
    exact hmem
  · apply convexHull_min
    · rintro s ⟨u, hu, hi⟩ J
      calc -c ≤ ∑ i ∈ J, (if u = i then -c else 0) := by
            rw [Finset.sum_ite_eq]
            split_ifs <;> linarith
        _ ≤ ∑ i ∈ J, (s i - a i) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            split_ifs with h
            · subst h
              linarith
            · linarith [hi i (fun e => h e.symm)]
    · intro x hx y hy α β hα hβ hαβ J
      have e : ∑ i ∈ J, ((α • x + β • y) i - a i) =
          α * ∑ i ∈ J, (x i - a i) + β * ∑ i ∈ J, (y i - a i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (a i) * hαβ
      rw [e]
      have h1 := hx J
      have h2 := hy J
      nlinarith
