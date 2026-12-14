-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_195557

namespace OMA.P_mo_195557

open Filter OMA.S_mo_195557

private lemma energy_nonneg {G : Type} (f : Current G) : 0 ≤ energy f := by
  unfold energy
  apply div_nonneg
  · exact Finsupp.sum_nonneg fun _ _ => sq_nonneg _
  · norm_num

private lemma fits_mono {G : Type} {f : Current G} {B₁ B₂ : Finset G} (h : B₁ ⊆ B₂) (hf : fits f B₁) :
    fits f B₂ := fun e he => ⟨h (hf e he).1, h (hf e he).2⟩

section BasicBall

open scoped Classical

variable {G : Type} [Group G]

private lemma ball_zero (S : Finset G) : ball S 0 = {1} := by
  simp [ball]

private lemma ball_succ (S : Finset G) (n : ℕ) :
    ball S (n + 1) = ball S n ∪ (ball S n).biUnion fun x => S.image (x * ·) := by
  simp [ball]

private lemma mem_ball_succ (S : Finset G) (n : ℕ) (x : G) :
    x ∈ ball S (n + 1) ↔ x ∈ ball S n ∨ ∃ y ∈ ball S n, ∃ s ∈ S, y * s = x := by
  rw [ball_succ, Finset.mem_union, Finset.mem_biUnion]
  simp only [Finset.mem_image]

private lemma ball_mono (S : Finset G) : Monotone (ball S) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [ball_succ]
  exact Finset.subset_union_left

private lemma one_mem_ball (S : Finset G) (n : ℕ) : (1 : G) ∈ ball S n := by
  have h0 : (1 : G) ∈ ball S 0 := by rw [ball_zero]; simp
  exact ball_mono S (Nat.zero_le n) h0

private lemma mul_mem_ball_succ (S : Finset G) {x s : G} {n : ℕ}
    (hx : x ∈ ball S n) (hs : s ∈ S) : x * s ∈ ball S (n + 1) := by
  rw [ball_succ]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩)

private lemma mem_ball_one (S : Finset G) {s : G} (hs : s ∈ S) : s ∈ ball S 1 := by
  simpa using mul_mem_ball_succ S (one_mem_ball S 0) hs

private lemma mul_left_mem_ball_succ (S : Finset G) {s x : G} {n : ℕ}
    (hs : s ∈ S) (hx : x ∈ ball S n) : s * x ∈ ball S (n + 1) := by
  induction n generalizing x with
  | zero =>
    rw [ball_zero, Finset.mem_singleton] at hx
    subst hx
    simpa using mem_ball_one S hs
  | succ n ih =>
    rw [ball_succ, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact ball_mono S (Nat.le_succ _) (ih hx)
    · rw [Finset.mem_biUnion] at hx
      rcases hx with ⟨y, hy, hyt⟩
      rw [Finset.mem_image] at hyt
      rcases hyt with ⟨t, ht, rfl⟩
      rw [← mul_assoc]
      exact mul_mem_ball_succ S (ih hy) ht

private lemma mul_mem_ball_add (S : Finset G) {x y : G} {m n : ℕ}
    (hx : x ∈ ball S m) (hy : y ∈ ball S n) : x * y ∈ ball S (m + n) := by
  induction n generalizing y with
  | zero =>
    rw [ball_zero, Finset.mem_singleton] at hy
    subst hy
    simpa using hx
  | succ n ih =>
    rw [ball_succ, Finset.mem_union] at hy
    rcases hy with hy | hy
    · exact ball_mono S (Nat.le_succ _) (ih hy)
    · rw [Finset.mem_biUnion] at hy
      rcases hy with ⟨z, hz, hzt⟩
      rw [Finset.mem_image] at hzt
      rcases hzt with ⟨t, ht, rfl⟩
      rw [← mul_assoc]
      exact mul_mem_ball_succ S (ih hz) ht

private lemma inv_mem_ball (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {x : G} {n : ℕ}
    (hx : x ∈ ball S n) : x⁻¹ ∈ ball S n := by
  induction n generalizing x with
  | zero =>
    rw [ball_zero, Finset.mem_singleton] at hx
    subst hx
    simpa using one_mem_ball S 0
  | succ n ih =>
    rw [ball_succ, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact ball_mono S (Nat.le_succ _) (ih hx)
    · rw [Finset.mem_biUnion] at hx
      rcases hx with ⟨y, hy, hyt⟩
      rw [Finset.mem_image] at hyt
      rcases hyt with ⟨t, ht, rfl⟩
      rw [mul_inv_rev]
      exact mul_left_mem_ball_succ S (hsym t ht) (ih hy)

private lemma bddBelow_energies (S : Finset G) (x y : G) (allow : Current G → Prop) :
    BddBelow (energies S x y allow) := by
  refine ⟨0, ?_⟩
  rintro t ⟨f, -, -, rfl⟩
  exact energy_nonneg f

private lemma exists_ball_fits (S : Finset G) (hgen : ∀ z : G, ∃ r, z ∈ ball S r) (f : Current G) :
    ∃ R, fits f (ball S R) := by
  choose rad hrad using hgen
  refine ⟨f.support.sup fun e => max (rad e.1) (rad e.2), ?_⟩
  intro e he
  have hle : max (rad e.1) (rad e.2) ≤ f.support.sup fun e => max (rad e.1) (rad e.2) :=
    Finset.le_sup (f := fun e : G × G => max (rad e.1) (rad e.2)) he
  exact ⟨ball_mono S (le_trans (le_max_left _ _) hle) (hrad e.1),
    ball_mono S (le_trans (le_max_right _ _) hle) (hrad e.2)⟩

end BasicBall

private lemma part1 (G : Type) [Group G] (S : Finset G) (x y : G)
    (hS : marking S) (hflow : ∃ f, unitFlow S x y f) :
    Tendsto (finiteR S x y) atTop (nhds (freeR S x y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hE_ne : (energies S x y (fun _ => True)).Nonempty := by
    rcases hflow with ⟨f, hf⟩
    exact ⟨energy f, f, hf, trivial, rfl⟩
  have hlt : freeR S x y < freeR S x y + ε := by linarith
  rcases exists_lt_of_csInf_lt hE_ne hlt with ⟨t, ⟨f, hf, -, rfl⟩, hft⟩
  rcases exists_ball_fits S hS.2.2 f with ⟨R, hR⟩
  refine ⟨R, fun n hn => ?_⟩
  have hfn : fits f (ball S n) := fits_mono (ball_mono S hn) hR
  have hmem : energy f ∈ energies S x y (fun g => fits g (ball S n)) := ⟨f, hf, hfn, rfl⟩
  have hsub : energies S x y (fun g => fits g (ball S n)) ⊆ energies S x y (fun _ => True) := by
    rintro u ⟨g, hg, -, rfl⟩
    exact ⟨g, hg, trivial, rfl⟩
  have hle1 : freeR S x y ≤ finiteR S x y n :=
    csInf_le_csInf (bddBelow_energies S x y _) ⟨energy f, hmem⟩ hsub
  have hle2 : finiteR S x y n ≤ energy f :=
    csInf_le (bddBelow_energies S x y _) hmem
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
  linarith

section FlowTools

open scoped Classical

variable {G : Type}

private lemma net_eq (f : Current G) (v : G) :
    net f v = f.sum fun e i => if e.1 = v then i else 0 := rfl

private lemma net_zero (v : G) : net (0 : Current G) v = 0 := by
  rw [net_eq]
  simp

private lemma net_add (f g : Current G) (v : G) :
    net (f + g) v = net f v + net g v := by
  rw [net_eq, net_eq, net_eq]
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => ?_)
  split_ifs <;> simp

private lemma net_sum {ι : Type*} (s : Finset ι) (f : ι → Current G) (v : G) :
    net (∑ i ∈ s, f i) v = ∑ i ∈ s, net (f i) v := by
  induction s using Finset.induction_on with
  | empty => simp [net_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, net_add, ih, Finset.sum_insert ha]

private lemma net_single (e : G × G) (c : ℝ) (v : G) :
    net (Finsupp.single e c) v = if e.1 = v then c else 0 := by
  rw [net_eq]
  exact Finsupp.sum_single_index (by simp)

private noncomputable def singleEdgeFlow (a b : G) (c : ℝ) : Current G :=
  Finsupp.single (a, b) c + Finsupp.single (b, a) (-c)

private lemma singleEdgeFlow_skew (a b : G) (c : ℝ) (x y : G) :
    singleEdgeFlow a b c (x, y) = -singleEdgeFlow a b c (y, x) := by
  simp only [singleEdgeFlow, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq]
  by_cases h1 : a = x ∧ b = y <;> by_cases h2 : b = x ∧ a = y
  · have h3 : a = y ∧ b = x := ⟨h2.2, h2.1⟩
    have h4 : b = y ∧ a = x := ⟨h1.2, h1.1⟩
    rw [if_pos h1, if_pos h2, if_pos h3, if_pos h4]; ring
  · have h3 : ¬ (a = y ∧ b = x) := fun h => h2 ⟨h.2, h.1⟩
    have h4 : b = y ∧ a = x := ⟨h1.2, h1.1⟩
    rw [if_pos h1, if_neg h2, if_neg h3, if_pos h4]; ring
  · have h3 : a = y ∧ b = x := ⟨h2.2, h2.1⟩
    have h4 : ¬ (b = y ∧ a = x) := fun h => h1 ⟨h.2, h.1⟩
    rw [if_neg h1, if_pos h2, if_pos h3, if_neg h4]; ring
  · have h3 : ¬ (a = y ∧ b = x) := fun h => h2 ⟨h.2, h.1⟩
    have h4 : ¬ (b = y ∧ a = x) := fun h => h1 ⟨h.2, h.1⟩
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]; ring

private lemma singleEdgeFlow_net (a b : G) (c : ℝ) (v : G) :
    net (singleEdgeFlow a b c) v = (if v = a then c else 0) - (if v = b then c else 0) := by
  rw [singleEdgeFlow, net_add, net_single, net_single]
  by_cases ha : v = a <;> by_cases hb : v = b
  · rw [if_pos ha.symm, if_pos hb.symm, if_pos ha, if_pos hb]; ring
  · rw [if_pos ha.symm, if_neg (Ne.symm hb), if_pos ha, if_neg hb]; ring
  · rw [if_neg (Ne.symm ha), if_pos hb.symm, if_neg ha, if_pos hb]; ring
  · rw [if_neg (Ne.symm ha), if_neg (Ne.symm hb), if_neg ha, if_neg hb]; ring

variable [Group G]

private lemma singleEdgeFlow_unitFlow {S : Finset G} (hS : marking S) {s : G} (hs : s ∈ S) :
    unitFlow S 1 s (singleEdgeFlow 1 s 1) := by
  classical
  refine ⟨singleEdgeFlow_skew 1 s 1, ?_, fun v => singleEdgeFlow_net 1 s 1 v⟩
  intro e he
  have hsub : (singleEdgeFlow 1 s 1).support ⊆ {(1, s), (s, 1)} := by
    intro p hp
    simp only [singleEdgeFlow, Finsupp.mem_support_iff, Finsupp.add_apply] at hp
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have h1 : Finsupp.single ((1 : G), s) (1 : ℝ) p = 0 :=
      Finsupp.single_eq_of_ne hnot.1
    have h2 : Finsupp.single (s, (1 : G)) (-1 : ℝ) p = 0 :=
      Finsupp.single_eq_of_ne hnot.2
    rw [h1, h2, add_zero] at hp
    exact hp rfl
  have he' := hsub he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he'
  rcases he' with rfl | rfl
  · simpa using hs
  · simpa using hS.2.1 s hs

private lemma singleEdgeFlow_energy {s : G} (hne : (1 : G) ≠ s) :
    energy (singleEdgeFlow 1 s 1) = 1 := by
  classical
  have hpair : ((1 : G), s) ≠ (s, 1) := fun h => hne (congrArg Prod.fst h)
  have hsupp : (singleEdgeFlow 1 s 1).support = {(1, s), (s, 1)} := by
    ext p
    simp only [singleEdgeFlow, Finsupp.mem_support_iff, Finsupp.add_apply,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp
      by_contra hnot
      push Not at hnot
      rw [Finsupp.single_eq_of_ne hnot.1,
        Finsupp.single_eq_of_ne hnot.2, add_zero] at hp
      exact hp rfl
    · rintro (rfl | rfl)
      · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpair]
        norm_num
      · rw [Finsupp.single_eq_of_ne hpair.symm, Finsupp.single_eq_same]
        norm_num
  have hv1 : singleEdgeFlow 1 s 1 (1, s) = 1 := by
    rw [singleEdgeFlow, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hpair, add_zero]
  have hv2 : singleEdgeFlow 1 s 1 (s, 1) = -1 := by
    rw [singleEdgeFlow, Finsupp.add_apply, Finsupp.single_eq_of_ne hpair.symm,
      Finsupp.single_eq_same, zero_add]
  unfold energy
  rw [Finsupp.sum, hsupp, Finset.sum_pair hpair, hv1, hv2]
  norm_num

private lemma singleEdgeFlow_fits {S : Finset G} {s : G} (hs : s ∈ S) {r : ℕ} (hr : 0 < r) :
    fits (singleEdgeFlow 1 s 1) (ball S r) := by
  classical
  intro e he
  have h1 : (1 : G) ∈ ball S r := one_mem_ball S r
  have hs' : s ∈ ball S r := ball_mono S hr (mem_ball_one S hs)
  simp only [singleEdgeFlow, Finsupp.mem_support_iff, Finsupp.add_apply] at he
  by_cases h1e : e = (1, s)
  · rw [h1e]; exact ⟨h1, hs'⟩
  · by_cases h2e : e = (s, 1)
    · rw [h2e]; exact ⟨hs', h1⟩
    · exfalso
      rw [Finsupp.single_eq_of_ne h1e, Finsupp.single_eq_of_ne h2e, add_zero] at he
      exact he rfl

private lemma freeR_le_one {S : Finset G} (hS : marking S) {s : G} (hs : s ∈ S) :
    freeR S 1 s ≤ 1 := by
  have hne : (1 : G) ≠ s := fun h => hS.1 (h ▸ hs)
  have hmem : (1 : ℝ) ∈ energies S 1 s (fun _ => True) :=
    ⟨singleEdgeFlow 1 s 1, singleEdgeFlow_unitFlow hS hs, trivial, singleEdgeFlow_energy hne⟩
  exact csInf_le (bddBelow_energies S 1 s _) hmem

private lemma finiteR_eq_one_of_bridge {S : Finset G} (hS : marking S) {s : G} (hs : s ∈ S)
    {r : ℕ} (hr : 0 < r) (P : G → Prop) (hP1 : P 1) (hPs : ¬ P s)
    (hbridge : ∀ u ∈ ball S r, ∀ v ∈ ball S r, u⁻¹ * v ∈ S → P u → ¬ P v → u = 1 ∧ v = s) :
    finiteR S 1 s r = 1 := by
  classical
  have hne : (1 : G) ≠ s := fun h => hS.1 (h ▸ hs)
  have hmem1 : (1 : ℝ) ∈ energies S 1 s (fun f => fits f (ball S r)) :=
    ⟨singleEdgeFlow 1 s 1, singleEdgeFlow_unitFlow hS hs,
      singleEdgeFlow_fits hs hr, singleEdgeFlow_energy hne⟩
  apply le_antisymm
  · exact csInf_le (bddBelow_energies S 1 s _) hmem1
  · apply le_csInf ⟨1, hmem1⟩
    rintro t ⟨f, ⟨hskew, hsuppS, hnet⟩, hfits, rfl⟩
    let A : Finset G := (ball S r).filter P
    have h1A : (1 : G) ∈ A := Finset.mem_filter.mpr ⟨one_mem_ball S r, hP1⟩
    have hsA : s ∉ A := fun h => hPs (Finset.mem_filter.mp h).2
    have hsum_net : ∑ v ∈ A, net f v = 1 := by
      calc ∑ v ∈ A, net f v
          = ∑ v ∈ A, ((if v = 1 then (1 : ℝ) else 0) - (if v = s then 1 else 0)) := by
            refine Finset.sum_congr rfl fun v _ => hnet v
        _ = (∑ v ∈ A, if v = 1 then (1 : ℝ) else 0) - ∑ v ∈ A, if v = s then (1 : ℝ) else 0 :=
            Finset.sum_sub_distrib _ _
        _ = 1 - 0 := by simp [h1A, hsA]
        _ = 1 := by ring
    have hsum_edges : ∑ v ∈ A, net f v = ∑ e ∈ f.support.filter (fun e => e.1 ∈ A), f e := by
      calc ∑ v ∈ A, net f v
          = ∑ v ∈ A, ∑ e ∈ f.support, (if e.1 = v then f e else 0) := by
            refine Finset.sum_congr rfl fun v _ => by rw [net_eq, Finsupp.sum]
        _ = ∑ e ∈ f.support, ∑ v ∈ A, (if e.1 = v then f e else 0) := Finset.sum_comm
        _ = ∑ e ∈ f.support, (if e.1 ∈ A then f e else 0) := by
            refine Finset.sum_congr rfl fun e _ => by simp
        _ = ∑ e ∈ f.support.filter (fun e => e.1 ∈ A), f e := by
            rw [Finset.sum_filter]
    let E1 := f.support.filter (fun e => e.1 ∈ A)
    let I := E1.filter (fun e => e.2 ∈ A)
    let C := E1.filter (fun e => e.2 ∉ A)
    have hsplit : ∑ e ∈ E1, f e = (∑ e ∈ I, f e) + ∑ e ∈ C, f e := by
      simpa [I, C] using (Finset.sum_filter_add_sum_filter_not E1 (fun e => e.2 ∈ A) (fun e => f e)).symm
    have hI_zero : ∑ e ∈ I, f e = 0 := by
      have hswap_mem : ∀ e ∈ I, e.swap ∈ I := by
        rintro ⟨u, v⟩ he
        simp only [I, E1, Finset.mem_filter, Finsupp.mem_support_iff, Prod.swap_prod_mk] at he ⊢
        refine ⟨⟨?_, he.2⟩, he.1.2⟩
        intro hzero
        have h1 := hskew u v
        rw [hzero, neg_zero] at h1
        exact he.1.1 h1
      have hswap : ∑ e ∈ I, f e = ∑ e ∈ I, f e.swap := by
        refine Finset.sum_nbij Prod.swap hswap_mem ?_ ?_ ?_
        · intro a _ b _ hab
          simpa using congrArg Prod.swap hab
        · intro e he
          exact ⟨e.swap, hswap_mem e he, Prod.swap_swap e⟩
        · intro _ _; rfl
      have hneg : ∑ e ∈ I, f e.swap = -(∑ e ∈ I, f e) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        rcases e with ⟨u, v⟩
        exact hskew v u
      linarith
    have hC_sub : C ⊆ {(1, s)} := by
      intro e he
      simp only [C, E1, Finset.mem_filter] at he
      have he_supp : e ∈ f.support := he.1.1
      have h1_mem : e.1 ∈ ball S r := (Finset.mem_filter.mp he.1.2).1
      have h1_P : P e.1 := (Finset.mem_filter.mp he.1.2).2
      have h2_mem : e.2 ∈ ball S r := (hfits e he_supp).2
      have h2_nP : ¬ P e.2 := fun hP2 => he.2 (Finset.mem_filter.mpr ⟨h2_mem, hP2⟩)
      have hbr := hbridge e.1 h1_mem e.2 h2_mem (hsuppS e he_supp) h1_P h2_nP
      rw [Finset.mem_singleton]
      exact Prod.ext hbr.1 hbr.2
    have hf1s : f (1, s) = 1 := by
      have hsumC : ∑ e ∈ C, f e = 1 := by linarith
      have hmemC : (1, s) ∈ C := by
        by_contra hnot
        have hC_empty : C = ∅ := by
          apply Finset.subset_empty.mp
          intro e he
          have : e = (1, s) := Finset.mem_singleton.mp (hC_sub he)
          exact (hnot (this ▸ he)).elim
        rw [hC_empty, Finset.sum_empty] at hsumC
        norm_num at hsumC
      have hC_eq : C = {(1, s)} :=
        Finset.Subset.antisymm hC_sub (Finset.singleton_subset_iff.mpr hmemC)
      rw [hC_eq, Finset.sum_singleton] at hsumC
      exact hsumC
    have hfs1 : f (s, 1) = -1 := by
      rw [hskew s 1, hf1s]
    have hpair : ((1 : G), s) ≠ (s, 1) := fun h => hne (congrArg Prod.fst h)
    have hsub_supp : ({(1, s), (s, 1)} : Finset (G × G)) ⊆ f.support := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · rw [Finsupp.mem_support_iff, hf1s]; norm_num
      · rw [Finsupp.mem_support_iff, hfs1]; norm_num
    have hsum_sq : (2 : ℝ) ≤ f.sum (fun _ i => i ^ 2) := by
      rw [Finsupp.sum]
      calc (2 : ℝ) = (f (1, s)) ^ 2 + (f (s, 1)) ^ 2 := by rw [hf1s, hfs1]; norm_num
        _ = ∑ e ∈ ({(1, s), (s, 1)} : Finset (G × G)), (f e) ^ 2 := by
            rw [Finset.sum_pair hpair]
        _ ≤ ∑ e ∈ f.support, (f e) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_supp fun _ _ _ => sq_nonneg _
    unfold energy
    linarith

private lemma freeR_le_of_unitFlow {S : Finset G} {x y : G} {f : Current G}
    (hf : unitFlow S x y f) : freeR S 1 (x⁻¹ * y) ≤ energy f := by
  classical
  let e : G × G ≃ G × G :=
    { toFun := fun p => (x⁻¹ * p.1, x⁻¹ * p.2)
      invFun := fun p => (x * p.1, x * p.2)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  let g : Current G := Finsupp.equivMapDomain e f
  have hg_apply : ∀ a b : G, g (a, b) = f (x * a, x * b) := fun a b => by
    change Finsupp.equivMapDomain e f (a, b) = f (e.symm (a, b))
    exact Finsupp.equivMapDomain_apply e f (a, b)
  have hg_flow : unitFlow S 1 (x⁻¹ * y) g := by
    rcases hf with ⟨hskew, hsuppS, hnet⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a b
      rw [hg_apply, hg_apply]
      exact hskew (x * a) (x * b)
    · intro p hp
      rw [Finsupp.mem_support_iff] at hp
      have hp' : (x * p.1, x * p.2) ∈ f.support := by
        rw [Finsupp.mem_support_iff]
        simpa [hg_apply p.1 p.2] using hp
      have hs := hsuppS (x * p.1, x * p.2) hp'
      simpa [mul_assoc] using hs
    · intro v
      have hnet_eq : net g v = net f (x * v) := by
        rw [net_eq, net_eq]
        change (Finsupp.equivMapDomain e f).sum (fun p i => if p.1 = v then i else 0) =
          f.sum (fun p i => if p.1 = x * v then i else 0)
        rw [Finsupp.sum_equivMapDomain]
        refine Finsupp.sum_congr fun p _ => ?_
        have hiff : x⁻¹ * p.1 = v ↔ p.1 = x * v := inv_mul_eq_iff_eq_mul
        simp [e, hiff]
      rw [hnet_eq, hnet (x * v)]
      have h1 : x * v = x ↔ v = 1 := by
        constructor
        · intro h; simpa using congrArg (x⁻¹ * ·) h
        · intro h; simp [h]
      have h2 : x * v = y ↔ v = x⁻¹ * y := by
        constructor
        · intro h; simpa using congrArg (x⁻¹ * ·) h
        · intro h; simp [h]
      simp [h1, h2]
  have hg_energy : energy g = energy f := by
    unfold energy
    congr 1
    exact Finsupp.sum_equivMapDomain e f (fun _ i => i ^ 2)
  have hmem : energy f ∈ energies S 1 (x⁻¹ * y) (fun _ => True) :=
    ⟨g, hg_flow, trivial, hg_energy⟩
  exact csInf_le (bddBelow_energies S 1 (x⁻¹ * y) _) hmem

end FlowTools

section FreeGroupGirth

private def letter (c : Bool × Bool) : FreeGroup Bool :=
  if c.2 then FreeGroup.of c.1 else (FreeGroup.of c.1)⁻¹

private def S0 : Finset (FreeGroup Bool) := by
  classical
  exact {FreeGroup.of false, (FreeGroup.of false)⁻¹, FreeGroup.of true, (FreeGroup.of true)⁻¹}

private lemma S0_symm : ∀ s ∈ S0, s⁻¹ ∈ S0 := by
  classical
  intro s hs
  simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl <;> simp

private lemma letter_mem_S0 (c : Bool × Bool) : letter c ∈ S0 := by
  classical
  rcases c with ⟨g, b⟩
  cases g <;> cases b <;> simp [letter, S0]

private lemma mk_cons_eq (c : Bool × Bool) (L : List (Bool × Bool)) :
    FreeGroup.mk (c :: L) = letter c * FreeGroup.mk L := by
  rcases c with ⟨g, b⟩
  cases b
  · change FreeGroup.mk ([(g, false)] ++ L) = (FreeGroup.of g)⁻¹ * FreeGroup.mk L
    rw [← FreeGroup.mul_mk]
    rfl
  · change FreeGroup.mk ([(g, true)] ++ L) = FreeGroup.of g * FreeGroup.mk L
    rw [← FreeGroup.mul_mk]
    rfl

private lemma mk_mem_ball_S0 : ∀ (L : List (Bool × Bool)) {k : ℕ},
    L.length ≤ k → FreeGroup.mk L ∈ ball S0 k
  | [], k, _ => by
    simpa [FreeGroup.one_eq_mk] using one_mem_ball S0 k
  | c :: rest, 0, h => by simp at h
  | c :: rest, k + 1, h => by
    rw [mk_cons_eq]
    exact mul_left_mem_ball_succ S0 (letter_mem_S0 c)
      (mk_mem_ball_S0 rest (Nat.le_of_succ_le_succ h))

private lemma exists_mk_of_mem_ball_S0 {n : ℕ} {w : FreeGroup Bool} (hw : w ∈ ball S0 n) :
    ∃ L : List (Bool × Bool), L.length ≤ n ∧ FreeGroup.mk L = w := by
  classical
  induction n generalizing w with
  | zero =>
    rw [ball_zero, Finset.mem_singleton] at hw
    subst hw
    exact ⟨[], le_rfl, rfl⟩
  | succ n ih =>
    rw [mem_ball_succ] at hw
    rcases hw with hw | ⟨x, hx, t, ht, rfl⟩
    · rcases ih hw with ⟨L, hL, rfl⟩
      exact ⟨L, Nat.le_succ_of_le hL, rfl⟩
    · rcases ih hx with ⟨L, hL, rfl⟩
      have ht_mk : ∃ c : Bool × Bool, FreeGroup.mk [c] = t := by
        simp only [S0, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact ⟨(false, true), rfl⟩
        · exact ⟨(false, false), rfl⟩
        · exact ⟨(true, true), rfl⟩
        · exact ⟨(true, false), rfl⟩
      rcases ht_mk with ⟨c, rfl⟩
      refine ⟨L ++ [c], ?_, ?_⟩
      · simp; omega
      · rw [← FreeGroup.mul_mk]

private lemma reduce_cons (x : Bool × Bool) (xs : List (Bool × Bool)) :
    FreeGroup.reduce (x :: xs) =
      match FreeGroup.reduce xs with
      | [] => [x]
      | y :: ys => if x.1 = y.1 ∧ x.2 = !y.2 then ys else x :: y :: ys := by
  have h : ∀ L : List (Bool × Bool),
      List.rec (motive := fun _ => List (Bool × Bool)) [x]
        (fun y ys _ => if x.1 = y.1 ∧ x.2 = !y.2 then ys else x :: y :: ys) L =
        match L with
        | [] => [x]
        | y :: ys => if x.1 = y.1 ∧ x.2 = !y.2 then ys else x :: y :: ys := by
    intro L
    cases L <;> rfl
  exact h (FreeGroup.reduce xs)

private lemma reduce_length_le : ∀ L : List (Bool × Bool), (FreeGroup.reduce L).length ≤ L.length
  | [] => by simp [FreeGroup.reduce]
  | x :: xs => by
    have ih := reduce_length_le xs
    rw [reduce_cons]
    cases h : FreeGroup.reduce xs with
    | nil => simp
    | cons y ys =>
      rw [h] at ih
      simp only [List.length_cons] at ih
      dsimp only
      split_ifs <;> simp only [List.length_cons] <;> omega

private lemma reduce_append_singleton (L : List (Bool × Bool)) (c : Bool × Bool)
    (hred : FreeGroup.reduce L = L) :
    match L with
    | [] => FreeGroup.reduce (L ++ [c]) = [c]
    | a :: _ => FreeGroup.reduce (L ++ [c]) = [] ∨ (FreeGroup.reduce (L ++ [c])).head? = some a := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      change FreeGroup.reduce [a, c] = [] ∨ (FreeGroup.reduce [a, c]).head? = some a
      rw [reduce_cons, reduce_cons]
      change (if a.1 = c.1 ∧ a.2 = !c.2 then [] else [a, c]) = [] ∨
        (if a.1 = c.1 ∧ a.2 = !c.2 then [] else [a, c]).head? = some a
      split_ifs
      · left; rfl
      · right; rfl
    | cons b rest' =>
      have hlen := reduce_length_le (b :: rest')
      have hred' := hred
      rw [reduce_cons] at hred'
      cases hm : FreeGroup.reduce (b :: rest') with
      | nil =>
        rw [hm] at hred'
        simp at hred'
      | cons y ys =>
        rw [hm] at hred' hlen
        dsimp only at hred'
        split_ifs at hred' with hab
        · have hlen' := congrArg List.length hred'
          simp at hlen' hlen
          omega
        · have hcons : y :: ys = b :: rest' := (List.cons.inj hred').2
          rcases List.cons.inj hcons with ⟨rfl, rfl⟩
          have hih := ih hm
          right
          rw [List.cons_append, reduce_cons]
          rcases hih with hnil | hhead
          · rw [hnil]; rfl
          · cases hr : FreeGroup.reduce ((y :: ys) ++ [c]) with
            | nil =>
              rw [hr] at hhead
              simp at hhead
            | cons z zs =>
              rw [hr] at hhead
              have hzy : z = y := Option.some.inj hhead
              subst hzy
              dsimp only
              rw [if_neg hab]
              rfl

private lemma toWord_mul_letter_head_ne (w : FreeGroup Bool) (c c0 : Bool × Bool)
    (hw : w.toWord.head? ≠ some c0)
    (hmul : (w * FreeGroup.mk [c]).toWord.head? = some c0) :
    w = 1 ∧ c = c0 := by
  have hmul_eq : (w * FreeGroup.mk [c]).toWord = FreeGroup.reduce (w.toWord ++ [c]) := by
    have h1 : w * FreeGroup.mk [c] = FreeGroup.mk (w.toWord ++ [c]) := by
      rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord]
    rw [h1, FreeGroup.toWord_mk]
  rw [hmul_eq] at hmul
  have hred : FreeGroup.reduce w.toWord = w.toWord := by
    rw [← FreeGroup.toWord_mk, FreeGroup.mk_toWord]
  cases hL : w.toWord with
  | nil =>
    rw [hL] at hmul
    simp only [List.nil_append, FreeGroup.reduce, List.head?_cons, Option.some.injEq] at hmul
    refine ⟨?_, hmul⟩
    rw [← FreeGroup.mk_toWord (x := w), hL]
    rfl
  | cons a rest =>
    rw [hL] at hred hmul hw
    have hcase := reduce_append_singleton (a :: rest) c hred
    exfalso
    rcases hcase with hnil | hhead
    · rw [hnil] at hmul
      simp at hmul
    · rw [hhead] at hmul
      exact hw (by simpa using hmul)

private noncomputable def extendLeftMul (V : Finset (FreeGroup Bool)) (g : Bool) :
    Equiv.Perm ↥V := by
  classical
  let dom : Finset (FreeGroup Bool) := V.filter (fun w => FreeGroup.of g * w ∈ V)
  let img : Finset (FreeGroup Bool) := dom.image (FreeGroup.of g * ·)
  have hdom_sub : dom ⊆ V := Finset.filter_subset _ _
  have himg_sub : img ⊆ V := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
    exact (Finset.mem_filter.mp hw).2
  have hcard_eq : dom.card = img.card :=
    (Finset.card_image_of_injective dom (fun _ _ h => mul_left_cancel h)).symm
  have hcard_sdiff : Fintype.card ↥(V \ dom) = Fintype.card ↥(V \ img) := by
    simp only [Fintype.card_coe]
    have hcard_add : ∀ A ⊆ V, (V \ A).card + A.card = V.card := fun A hA => by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hA]
    have h1 := hcard_add dom hdom_sub
    have h2 := hcard_add img himg_sub
    omega
  let erest : ↥(V \ dom) ≃ ↥(V \ img) := Fintype.equivOfCardEq hcard_sdiff
  refine
    { toFun := fun x =>
        if h : x.1 ∈ dom then ⟨FreeGroup.of g * x.1, (Finset.mem_filter.mp h).2⟩
        else ⟨(erest ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, h⟩⟩).1,
          (Finset.mem_sdiff.mp (erest ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, h⟩⟩).2).1⟩
      invFun := fun y =>
        if h : y.1 ∈ img then
          ⟨(FreeGroup.of g)⁻¹ * y.1, by
            rcases Finset.mem_image.mp h with ⟨w, hw, hwy⟩
            have hww : (FreeGroup.of g)⁻¹ * y.1 = w := by
              rw [← hwy, inv_mul_cancel_left]
            rw [hww]
            exact hdom_sub hw⟩
        else ⟨(erest.symm ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, h⟩⟩).1,
          (Finset.mem_sdiff.mp (erest.symm ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, h⟩⟩).2).1⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    by_cases h : x.1 ∈ dom
    · have himg : FreeGroup.of g * x.1 ∈ img := Finset.mem_image.mpr ⟨x.1, h, rfl⟩
      ext
      simp [h, himg]
    · have hnot : (erest ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, h⟩⟩).1 ∉ img :=
        (Finset.mem_sdiff.mp (erest ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, h⟩⟩).2).2
      ext
      simp only [dif_neg h, dif_neg hnot]
      exact congrArg Subtype.val (erest.symm_apply_apply ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, h⟩⟩)
  · intro y
    by_cases h : y.1 ∈ img
    · have hdom : (FreeGroup.of g)⁻¹ * y.1 ∈ dom := by
        rcases Finset.mem_image.mp h with ⟨w, hw, hwy⟩
        simpa [← hwy] using hw
      ext
      simp [h, hdom]
    · have hnot : (erest.symm ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, h⟩⟩).1 ∉ dom :=
        (Finset.mem_sdiff.mp (erest.symm ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, h⟩⟩).2).2
      ext
      simp only [dif_neg h, dif_neg hnot]
      exact congrArg Subtype.val (erest.apply_symm_apply ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, h⟩⟩)

private lemma extendLeftMul_apply (V : Finset (FreeGroup Bool)) (g : Bool)
    {w : FreeGroup Bool} (hw : w ∈ V) (hgw : FreeGroup.of g * w ∈ V) :
    extendLeftMul V g ⟨w, hw⟩ = ⟨FreeGroup.of g * w, hgw⟩ := by
  classical
  ext
  simp [extendLeftMul, hgw]

private lemma extendLeftMul_inv_apply (V : Finset (FreeGroup Bool)) (g : Bool)
    {w : FreeGroup Bool} (hw : w ∈ V) (hgw : (FreeGroup.of g)⁻¹ * w ∈ V) :
    (extendLeftMul V g)⁻¹ ⟨w, hw⟩ = ⟨(FreeGroup.of g)⁻¹ * w, hgw⟩ := by
  apply (extendLeftMul V g).injective
  have h1 : FreeGroup.of g * ((FreeGroup.of g)⁻¹ * w) = w := mul_inv_cancel_left _ _
  have h2 := extendLeftMul_apply V g hgw (by simpa [h1] using hw)
  have hact : extendLeftMul V g ((extendLeftMul V g)⁻¹ ⟨w, hw⟩) = ⟨w, hw⟩ := by
    change (extendLeftMul V g * (extendLeftMul V g)⁻¹) ⟨w, hw⟩ = ⟨w, hw⟩
    rw [mul_inv_cancel]
    rfl
  rw [hact]
  ext
  simpa [h1] using (congrArg Subtype.val h2).symm

private noncomputable def phiH (N : ℕ) : FreeGroup Bool →* Equiv.Perm ↥(ball S0 N) :=
  FreeGroup.lift (extendLeftMul (ball S0 N))

private lemma phiH_mk_one (N : ℕ) : ∀ (L : List (Bool × Bool)) (hL : L.length ≤ N),
    phiH N (FreeGroup.mk L) ⟨1, one_mem_ball S0 N⟩ = ⟨FreeGroup.mk L, mk_mem_ball_S0 L hL⟩
  | [], _ => by
    change phiH N 1 ⟨1, one_mem_ball S0 N⟩ = ⟨1, one_mem_ball S0 N⟩
    simp
  | (g, b) :: rest, hL => by
    have hrest : rest.length ≤ N := Nat.le_trans (Nat.le_succ _) hL
    have ih := phiH_mk_one N rest hrest
    apply Subtype.ext
    dsimp only
    rw [mk_cons_eq, map_mul]
    change (phiH N (letter (g, b)) (phiH N (FreeGroup.mk rest) ⟨1, one_mem_ball S0 N⟩)).1 = _
    rw [ih]
    cases b
    · have hinv : phiH N (letter (g, false)) = (extendLeftMul (ball S0 N) g)⁻¹ := by
        simp [letter, phiH]
      rw [hinv]
      have hmem : (FreeGroup.of g)⁻¹ * FreeGroup.mk rest ∈ ball S0 N := by
        simpa [mk_cons_eq, letter] using mk_mem_ball_S0 ((g, false) :: rest) hL
      have hstep := extendLeftMul_inv_apply (ball S0 N) g (mk_mem_ball_S0 rest hrest) hmem
      simpa [letter] using congrArg Subtype.val hstep
    · have hpos : phiH N (letter (g, true)) = extendLeftMul (ball S0 N) g := by
        simp [letter, phiH]
      rw [hpos]
      have hmem : FreeGroup.of g * FreeGroup.mk rest ∈ ball S0 N := by
        simpa [mk_cons_eq, letter] using mk_mem_ball_S0 ((g, true) :: rest) hL
      have hstep := extendLeftMul_apply (ball S0 N) g (mk_mem_ball_S0 rest hrest) hmem
      simpa [letter] using congrArg Subtype.val hstep

private lemma phiH_eq_one_imp {N : ℕ} {w : FreeGroup Bool} (hw : w ∈ ball S0 N)
    (h1 : phiH N w = 1) : w = 1 := by
  rcases exists_mk_of_mem_ball_S0 hw with ⟨L, hL, rfl⟩
  have hact := phiH_mk_one N L hL
  rw [h1, Equiv.Perm.one_apply] at hact
  exact (congrArg Subtype.val hact).symm

end FreeGroupGirth

section FosterConstruction

private lemma my_sum_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} (s : Finset ι) (f : ι → F) (y : F) :
    inner ℝ (∑ i ∈ s, f i) y = ∑ i ∈ s, inner ℝ (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inner_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, inner_add_left, ih, Finset.sum_insert ha]

private lemma my_inner_sum {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} (s : Finset ι) (x : F) (f : ι → F) :
    inner ℝ x (∑ i ∈ s, f i) = ∑ i ∈ s, inner ℝ x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inner_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, inner_add_right, ih, Finset.sum_insert ha]

private lemma foster_box_bound {G : Type} [Group G] {S : Finset G}
    (hS : marking S) {aG bG : G}
    (haS : aG ∈ S) (hbS : bG ∈ S)
    (h12 : aG ≠ aG⁻¹) (h13 : aG ≠ bG) (h14 : aG ≠ bG⁻¹)
    (h23 : aG⁻¹ ≠ bG) (h24 : aG⁻¹ ≠ bG⁻¹) (h34 : bG ≠ bG⁻¹)
    (projZ : G →* Multiplicative ℤ) (haZ : projZ aG = 1)
    (hbZ : projZ bG = Multiplicative.ofAdd 1)
    (hker_fin : Set.Finite (projZ.ker : Set G)) :
    freeR S 1 aG + freeR S 1 bG ≤ 1 := by
  classical
  have hainvS : aG⁻¹ ∈ S := hS.2.1 aG haS
  have hbinvS : bG⁻¹ ∈ S := hS.2.1 bG hbS
  have hfoster_N : ∀ N : ℕ,
      ((2 * N + 1 : ℕ) : ℝ) * freeR S 1 aG + ((2 * N : ℕ) : ℝ) * freeR S 1 bG ≤
      ((2 * N + 1 : ℕ) : ℝ) := by
    intro N
    let K : Type := projZ.ker
    have : Finite K := hker_fin.to_subtype
    let : Fintype K := Fintype.ofFinite K
    let U : Type := K × Fin (2 * N + 1)
    let E : Type := (K × Fin (2 * N + 1)) ⊕ (K × Fin (2 * N))
    let ι : U → G := fun p => (p.1 : G) * bG ^ ((p.2.1 : ℤ) - (N : ℤ))
    have hι_projZ : ∀ p : U, projZ (ι p) = Multiplicative.ofAdd ((p.2.1 : ℤ) - (N : ℤ)) := by
      intro p
      simp only [ι, map_mul, map_zpow]
      have hp1 : projZ (p.1 : G) = 1 := p.1.2
      rw [hp1, one_mul, hbZ, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    have hι_inj : Function.Injective ι := by
      intro p q hpq
      have hz := congrArg (fun g => Multiplicative.toAdd (projZ g)) hpq
      rw [hι_projZ, hι_projZ] at hz
      simp only [toAdd_ofAdd] at hz
      have hi : p.2 = q.2 := Fin.ext (by omega)
      have hk : (p.1 : G) = (q.1 : G) := by
        have hpq' : (p.1 : G) * bG ^ ((p.2.1 : ℤ) - (N : ℤ)) =
            (q.1 : G) * bG ^ ((p.2.1 : ℤ) - (N : ℤ)) := by
          simpa [ι, hi] using hpq
        exact mul_right_cancel hpq'
      exact Prod.ext (Subtype.ext hk) hi
    let nextA : U → U := fun p =>
      let g' : G := (p.1 : G) * bG ^ ((p.2.1 : ℤ) - (N : ℤ)) * aG * bG ^ (-((p.2.1 : ℤ) - (N : ℤ)))
      have hg' : g' ∈ projZ.ker := by
        show projZ g' = 1
        simp only [g', map_mul, map_zpow]
        have hp1 : projZ (p.1 : G) = 1 := p.1.2
        rw [hp1, haZ, one_mul, mul_one, zpow_neg, mul_inv_cancel]
      (⟨g', hg'⟩, p.2)
    have hι_nextA : ∀ p : U, ι (nextA p) = ι p * aG := by
      intro p
      simp only [ι, nextA]
      rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    let uE : E → U := fun e => match e with
      | Sum.inl p => p
      | Sum.inr q => (q.1, q.2.castSucc)
    let vE : E → U := fun e => match e with
      | Sum.inl p => nextA p
      | Sum.inr q => (q.1, q.2.succ)
    have hratio : ∀ e : E, (ι (uE e))⁻¹ * ι (vE e) =
        match e with | Sum.inl _ => aG | Sum.inr _ => bG := by
      intro e
      cases e with
      | inl p =>
        simp only [uE, vE, hι_nextA, inv_mul_cancel_left]
      | inr q =>
        simp only [uE, vE, ι, Fin.val_castSucc, Fin.val_succ]
        have hexp : ((q.2.1 + 1 : ℕ) : ℤ) - (N : ℤ) = ((q.2.1 : ℤ) - (N : ℤ)) + 1 := by
          push_cast; ring
        rw [hexp, zpow_add_one, ← mul_assoc (q.1 : G), inv_mul_cancel_left]
    have hedge_inj : Function.Injective (fun eb : E × Bool =>
        if eb.2 then (ι (uE eb.1), ι (vE eb.1)) else (ι (vE eb.1), ι (uE eb.1))) := by
      rintro ⟨e1, b1⟩ ⟨e2, b2⟩ h
      have hr_eq : (if b1 then (ι (uE e1))⁻¹ * ι (vE e1) else (ι (vE e1))⁻¹ * ι (uE e1)) =
          (if b2 then (ι (uE e2))⁻¹ * ι (vE e2) else (ι (vE e2))⁻¹ * ι (uE e2)) := by
        cases b1 <;> cases b2
        · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          rcases Prod.mk.inj h with ⟨h1, h2⟩; rw [h1, h2]
        · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          rcases Prod.mk.inj h with ⟨h1, h2⟩; rw [h1, h2]
        · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          rcases Prod.mk.inj h with ⟨h1, h2⟩; rw [h1, h2]
        · simp only [↓reduceIte] at h ⊢
          rcases Prod.mk.inj h with ⟨h1, h2⟩; rw [h1, h2]
      have hinv_ratio : ∀ e : E, (ι (vE e))⁻¹ * ι (uE e) =
          match e with | Sum.inl _ => aG⁻¹ | Sum.inr _ => bG⁻¹ := by
        intro e
        have h1 := congrArg Inv.inv (hratio e)
        rw [mul_inv_rev, inv_inv] at h1
        cases e <;> simpa using h1
      cases e1 with
      | inl p1 =>
        cases e2 with
        | inl p2 =>
          cases b1 <;> cases b2
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            have hu : uE (Sum.inl p1) = uE (Sum.inl p2) := hι_inj (Prod.mk.inj h).2
            exact Prod.ext (congrArg Sum.inl hu) rfl
          · exfalso; simp only [Bool.false_eq_true, ↓reduceIte, hinv_ratio, hratio] at hr_eq
            exact h12 hr_eq.symm
          · exfalso; simp only [Bool.false_eq_true, ↓reduceIte, hinv_ratio, hratio] at hr_eq
            exact h12 hr_eq
          · simp only [↓reduceIte] at h
            have hu : uE (Sum.inl p1) = uE (Sum.inl p2) := hι_inj (Prod.mk.inj h).1
            exact Prod.ext (congrArg Sum.inl hu) rfl
        | inr q2 =>
          exfalso
          cases b1 <;> cases b2
          · simp only [Bool.false_eq_true, ↓reduceIte, hinv_ratio] at hr_eq
            exact h24 hr_eq
          · simp only [Bool.false_eq_true, ↓reduceIte, hinv_ratio, hratio] at hr_eq
            exact h23 hr_eq
          · simp only [Bool.false_eq_true, ↓reduceIte, hinv_ratio, hratio] at hr_eq
            exact h14 hr_eq
          · simp only [↓reduceIte, hratio] at hr_eq
            exact h13 hr_eq
      | inr q1 =>
        cases e2 with
        | inl p2 =>
          exfalso
          cases b1 <;> cases b2
          · simp only [Bool.false_eq_true, ↓reduceIte, hinv_ratio] at hr_eq
            exact h24 hr_eq.symm
          · simp only [Bool.false_eq_true, ↓reduceIte, hinv_ratio, hratio] at hr_eq
            exact h14 hr_eq.symm
          · simp only [Bool.false_eq_true, ↓reduceIte, hinv_ratio, hratio] at hr_eq
            exact h23 hr_eq.symm
          · simp only [↓reduceIte, hratio] at hr_eq
            exact h13 hr_eq.symm
        | inr q2 =>
          cases b1 <;> cases b2
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            have hu : (q1.1, q1.2.castSucc) = (q2.1, q2.2.castSucc) := hι_inj (Prod.mk.inj h).2
            rcases Prod.mk.inj hu with ⟨h1, h2⟩
            exact Prod.ext (congrArg Sum.inr (Prod.ext h1 (Fin.castSucc_injective _ h2))) rfl
          · exfalso; simp only [Bool.false_eq_true, ↓reduceIte, hinv_ratio, hratio] at hr_eq
            exact h34 hr_eq.symm
          · exfalso; simp only [Bool.false_eq_true, ↓reduceIte, hinv_ratio, hratio] at hr_eq
            exact h34 hr_eq
          · simp only [↓reduceIte] at h
            have hu : (q1.1, q1.2.castSucc) = (q2.1, q2.2.castSucc) := hι_inj (Prod.mk.inj h).1
            rcases Prod.mk.inj hu with ⟨h1, h2⟩
            exact Prod.ext (congrArg Sum.inr (Prod.ext h1 (Fin.castSucc_injective _ h2))) rfl
    let toCurrent : EuclideanSpace ℝ E → Current G := fun φ =>
      ∑ e : E, singleEdgeFlow (ι (uE e)) (ι (vE e)) (φ e)
    have htoCurrent_skew : ∀ φ a b, toCurrent φ (a, b) = -toCurrent φ (b, a) := by
      intro φ a b
      simp only [toCurrent, Finsupp.finsetSum_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => singleEdgeFlow_skew _ _ _ a b
    have htoCurrent_supp : ∀ φ, ∀ p ∈ (toCurrent φ).support, p.1⁻¹ * p.2 ∈ S := by
      intro φ p hp
      rw [Finsupp.mem_support_iff] at hp
      simp only [toCurrent, Finsupp.finsetSum_apply] at hp
      obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      simp only [singleEdgeFlow, Finsupp.add_apply] at he
      by_cases h1 : p = (ι (uE e), ι (vE e))
      · rw [h1, hratio e]
        cases e
        · exact haS
        · exact hbS
      · by_cases h2 : p = (ι (vE e), ι (uE e))
        · rw [h2]
          have hinv : (ι (vE e))⁻¹ * ι (uE e) = ((ι (uE e))⁻¹ * ι (vE e))⁻¹ := by
            symm
            rw [mul_inv_rev, inv_inv]
          rw [hinv, hratio e]
          cases e
          · exact hainvS
          · exact hbinvS
        · exfalso
          rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, add_zero] at he
          exact he rfl
    have htoCurrent_eval_fwd : ∀ φ (e0 : E), toCurrent φ (ι (uE e0), ι (vE e0)) = φ e0 := by
      intro φ e0
      simp only [toCurrent, Finsupp.finsetSum_apply, singleEdgeFlow, Finsupp.add_apply]
      rw [Finset.sum_eq_single e0]
      · have hne : (ι (vE e0), ι (uE e0)) ≠ (ι (uE e0), ι (vE e0)) := fun h => by
          have := hedge_inj (a₁ := (e0, false)) (a₂ := (e0, true)) (by simpa using h)
          simp at this
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, add_zero]
      · intro e _ hne
        have h1 : (ι (uE e), ι (vE e)) ≠ (ι (uE e0), ι (vE e0)) := fun h => by
          have := hedge_inj (a₁ := (e, true)) (a₂ := (e0, true)) (by simpa using h)
          exact hne (congrArg Prod.fst this)
        have h2 : (ι (vE e), ι (uE e)) ≠ (ι (uE e0), ι (vE e0)) := fun h => by
          have := hedge_inj (a₁ := (e, false)) (a₂ := (e0, true)) (by simpa using h)
          simp at this
        rw [Finsupp.single_eq_of_ne h1.symm, Finsupp.single_eq_of_ne h2.symm, add_zero]
      · intro h; exact (h (Finset.mem_univ e0)).elim
    have htoCurrent_eval_bwd : ∀ φ (e0 : E), toCurrent φ (ι (vE e0), ι (uE e0)) = -φ e0 := by
      intro φ e0
      rw [htoCurrent_skew, htoCurrent_eval_fwd]
    have htoCurrent_energy : ∀ φ : EuclideanSpace ℝ E,
        energy (toCurrent φ) = ∑ e : E, (φ e) ^ 2 := by
      intro φ
      let edgeMap : E × Bool → G × G := fun eb =>
        if eb.2 then (ι (uE eb.1), ι (vE eb.1)) else (ι (vE eb.1), ι (uE eb.1))
      have hsupp_sub : (toCurrent φ).support ⊆ Finset.univ.image edgeMap := by
        intro p hp
        rw [Finsupp.mem_support_iff] at hp
        simp only [toCurrent, Finsupp.finsetSum_apply] at hp
        obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
        simp only [singleEdgeFlow, Finsupp.add_apply] at he
        by_cases h1 : p = (ι (uE e), ι (vE e))
        · exact Finset.mem_image.mpr ⟨(e, true), Finset.mem_univ _, by simp [edgeMap, h1]⟩
        · by_cases h2 : p = (ι (vE e), ι (uE e))
          · exact Finset.mem_image.mpr ⟨(e, false), Finset.mem_univ _, by simp [edgeMap, h2]⟩
          · exfalso
            rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, add_zero] at he
            exact he rfl
      have hsum_eq : (toCurrent φ).sum (fun _ i => i ^ 2) =
          ∑ eb : E × Bool, (toCurrent φ (edgeMap eb)) ^ 2 := by
        rw [Finsupp.sum]
        rw [Finset.sum_subset hsupp_sub]
        · rw [Finset.sum_image (fun a _ b _ hab => hedge_inj hab)]
        · intro p _ hp
          rw [Finsupp.notMem_support_iff.mp hp]
          ring
      unfold energy
      rw [hsum_eq, Fintype.sum_prod_type]
      have hinner : ∀ e : E, ∑ b : Bool, (toCurrent φ (edgeMap (e, b))) ^ 2 = 2 * (φ e) ^ 2 := by
        intro e
        rw [Fintype.sum_bool]
        simp only [edgeMap, ↓reduceIte, Bool.false_eq_true,
          htoCurrent_eval_fwd, htoCurrent_eval_bwd]
        ring
      simp_rw [hinner, ← Finset.mul_sum]
      ring
    let d : (U → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E :=
      { toFun := fun p => WithLp.toLp 2 (fun e : E => p (uE e) - p (vE e))
        map_add' := fun p q => by
          ext e
          simp only [Pi.add_apply, PiLp.add_apply]
          ring
        map_smul' := fun c p => by
          ext e
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, PiLp.smul_apply]
          ring }
    let W : Submodule ℝ (EuclideanSpace ℝ E) := LinearMap.range d
    let bW : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
    let projW : EuclideanSpace ℝ E → EuclideanSpace ℝ E := fun x =>
      ∑ i : Fin (Module.finrank ℝ W),
        (inner ℝ (bW i : EuclideanSpace ℝ E) x) • (bW i : EuclideanSpace ℝ E)
    have horth : ∀ j i : Fin (Module.finrank ℝ W),
        inner ℝ (bW j : EuclideanSpace ℝ E) (bW i : EuclideanSpace ℝ E) =
          if j = i then 1 else 0 := fun j i => orthonormal_iff_ite.mp bW.orthonormal j i
    have hprojW_orth : ∀ (x : EuclideanSpace ℝ E) (y : W),
        inner ℝ (y : EuclideanSpace ℝ E) (projW x) = inner ℝ (y : EuclideanSpace ℝ E) x := by
      intro x y
      have hy : y = ∑ j, (inner ℝ (bW j) y) • bW j := (bW.sum_repr' y).symm
      have hy_coe : (y : EuclideanSpace ℝ E) =
          ∑ j, (inner ℝ (bW j) y) • (bW j : EuclideanSpace ℝ E) := by
        conv_lhs => rw [hy]
        simp
      rw [hy_coe, my_sum_inner, my_sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real]
      congr 1
      dsimp only [projW]
      rw [my_inner_sum]
      simp_rw [inner_smul_right, horth j, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ j)]
    have hnet_eq_inner : ∀ (φ : EuclideanSpace ℝ E) (w : U),
        net (toCurrent φ) (ι w) = inner ℝ (d (Pi.single w 1)) φ := by
      intro φ w
      dsimp only [toCurrent]
      rw [net_sum]
      simp_rw [singleEdgeFlow_net, hι_inj.eq_iff]
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [RCLike.inner_apply, RCLike.conj_to_real, d, LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp, Pi.single_apply]
      by_cases hu : uE e = w <;> by_cases hv : vE e = w
      · simp [hu, hv]
      · have hv' : w ≠ vE e := Ne.symm hv
        simp [hu, hv, hv']
      · have hu' : w ≠ uE e := Ne.symm hu
        simp [hu, hu', hv]
      · have hu' : w ≠ uE e := Ne.symm hu
        have hv' : w ≠ vE e := Ne.symm hv
        simp [hu, hu', hv, hv']
    have hnet_outside : ∀ (φ : EuclideanSpace ℝ E) (x : G),
        (∀ w : U, ι w ≠ x) → net (toCurrent φ) x = 0 := by
      intro φ x hx
      dsimp only [toCurrent]
      rw [net_sum]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [singleEdgeFlow_net]
      have h1 : x ≠ ι (uE e) := (hx (uE e)).symm
      have h2 : x ≠ ι (vE e) := (hx (vE e)).symm
      rw [if_neg h1, if_neg h2, sub_self]
    have hflow_edge : ∀ e0 : E,
        unitFlow S (ι (uE e0)) (ι (vE e0)) (toCurrent (projW (PiLp.single 2 e0 (1 : ℝ)))) := by
      intro e0
      refine ⟨htoCurrent_skew _, htoCurrent_supp _, fun x => ?_⟩
      by_cases hx : ∃ w : U, ι w = x
      · rcases hx with ⟨w, rfl⟩
        rw [hnet_eq_inner]
        have hmemW : d (Pi.single w 1) ∈ W := LinearMap.mem_range_self d (Pi.single w 1)
        rw [hprojW_orth (PiLp.single 2 e0 (1 : ℝ)) ⟨d (Pi.single w 1), hmemW⟩]
        rw [PiLp.inner_apply, Finset.sum_eq_single e0]
        · simp only [RCLike.inner_apply, RCLike.conj_to_real, PiLp.single_apply,
            Pi.single_apply, d, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, hι_inj.eq_iff]
          by_cases hu : uE e0 = w <;> by_cases hv : vE e0 = w
          · simp [hu, hv]
          · have hv' : w ≠ vE e0 := Ne.symm hv
            simp [hu, hv, hv']
          · have hu' : w ≠ uE e0 := Ne.symm hu
            simp [hu, hu', hv]
          · have hu' : w ≠ uE e0 := Ne.symm hu
            have hv' : w ≠ vE e0 := Ne.symm hv
            simp [hu, hu', hv, hv']
        · intro e _ hne
          simp [hne]
        · intro h; exact (h (Finset.mem_univ e0)).elim
      · push Not at hx
        rw [hnet_outside _ x hx]
        have h1 : x ≠ ι (uE e0) := (hx (uE e0)).symm
        have h2 : x ≠ ι (vE e0) := (hx (vE e0)).symm
        rw [if_neg h1, if_neg h2, sub_self]
    have henergy_edge : ∀ e0 : E,
        energy (toCurrent (projW (PiLp.single 2 e0 (1 : ℝ)))) =
          ∑ i : Fin (Module.finrank ℝ W), ((bW i : EuclideanSpace ℝ E) e0) ^ 2 := by
      intro e0
      rw [htoCurrent_energy]
      have hnorm : ∑ e : E, (projW (PiLp.single 2 e0 (1 : ℝ)) e) ^ 2 =
          inner ℝ (projW (PiLp.single 2 e0 (1 : ℝ))) (projW (PiLp.single 2 e0 (1 : ℝ))) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [RCLike.inner_apply, RCLike.conj_to_real]
        ring
      rw [hnorm]
      have hcoord : ∀ i : Fin (Module.finrank ℝ W),
          inner ℝ (bW i : EuclideanSpace ℝ E) (PiLp.single 2 e0 (1 : ℝ)) =
            (bW i : EuclideanSpace ℝ E) e0 := by
        intro i
        rw [PiLp.inner_apply, Finset.sum_eq_single e0]
        · simp
        · intro e _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ e0)).elim
      dsimp only [projW]
      simp_rw [hcoord]
      rw [my_sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, RCLike.conj_to_real, my_inner_sum]
      simp_rw [inner_smul_right, horth i, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
      ring
    have hbound_edge : ∀ e0 : E,
        freeR S 1 ((ι (uE e0))⁻¹ * ι (vE e0)) ≤
          ∑ i : Fin (Module.finrank ℝ W), ((bW i : EuclideanSpace ℝ E) e0) ^ 2 := by
      intro e0
      rw [← henergy_edge e0]
      exact freeR_le_of_unitFlow (hflow_edge e0)
    have hsum_le : ∑ e0 : E, freeR S 1 ((ι (uE e0))⁻¹ * ι (vE e0)) ≤
        (Module.finrank ℝ W : ℝ) := by
      calc ∑ e0 : E, freeR S 1 ((ι (uE e0))⁻¹ * ι (vE e0))
          ≤ ∑ e0 : E, ∑ i : Fin (Module.finrank ℝ W), ((bW i : EuclideanSpace ℝ E) e0) ^ 2 :=
            Finset.sum_le_sum fun e0 _ => hbound_edge e0
        _ = ∑ i : Fin (Module.finrank ℝ W), ∑ e0 : E, ((bW i : EuclideanSpace ℝ E) e0) ^ 2 :=
            Finset.sum_comm
        _ = ∑ i : Fin (Module.finrank ℝ W), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1 : inner ℝ (bW i : EuclideanSpace ℝ E) (bW i : EuclideanSpace ℝ E) = 1 := by
              simpa using horth i i
            rw [PiLp.inner_apply] at h1
            rw [← h1]
            refine Finset.sum_congr rfl fun e0 _ => ?_
            simp only [RCLike.inner_apply, RCLike.conj_to_real]
            ring
        _ = (Module.finrank ℝ W : ℝ) := by simp
    have hrank_le : Module.finrank ℝ W ≤ Fintype.card U := by
      calc Module.finrank ℝ W = Module.finrank ℝ (LinearMap.range d) := rfl
        _ ≤ Module.finrank ℝ (U → ℝ) := LinearMap.finrank_range_le d
        _ = Fintype.card U := Module.finrank_pi ℝ
    have hlhs : ∑ e0 : E, freeR S 1 ((ι (uE e0))⁻¹ * ι (vE e0)) =
        (Fintype.card K : ℝ) * (((2 * N + 1 : ℕ) : ℝ) * freeR S 1 aG +
          ((2 * N : ℕ) : ℝ) * freeR S 1 bG) := by
      rw [Fintype.sum_sum_type]
      simp_rw [hratio]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
        Fintype.card_fin, Nat.cast_mul]
      ring
    have hrhs : (Fintype.card U : ℝ) = (Fintype.card K : ℝ) * ((2 * N + 1 : ℕ) : ℝ) := by
      simp [U, Fintype.card_prod, Fintype.card_fin]
    have hK_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by
      have : Nonempty K := ⟨⟨1, projZ.ker.one_mem⟩⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    have hcomb : (Fintype.card K : ℝ) * (((2 * N + 1 : ℕ) : ℝ) * freeR S 1 aG +
        ((2 * N : ℕ) : ℝ) * freeR S 1 bG) ≤
        (Fintype.card K : ℝ) * ((2 * N + 1 : ℕ) : ℝ) := by
      calc _ = ∑ e0 : E, freeR S 1 ((ι (uE e0))⁻¹ * ι (vE e0)) := hlhs.symm
        _ ≤ (Module.finrank ℝ W : ℝ) := hsum_le
        _ ≤ (Fintype.card U : ℝ) := Nat.cast_le.mpr hrank_le
        _ = (Fintype.card K : ℝ) * ((2 * N + 1 : ℕ) : ℝ) := hrhs
    exact le_of_mul_le_mul_left hcomb hK_pos
  by_contra hgt
  push Not at hgt
  set δ : ℝ := freeR S 1 aG + freeR S 1 bG - 1
  have hδ : 0 < δ := sub_pos.mpr hgt
  have hb_le : freeR S 1 bG ≤ 1 := freeR_le_one hS hbS
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN' : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  have hfos := hfoster_N N
  push_cast at hfos
  have h1 : (2 * (N : ℝ) + 1) * δ ≤ freeR S 1 bG := by
    dsimp only [δ]
    linarith
  have h2 : 1 < (2 * (N : ℝ) + 1) * δ := by nlinarith
  linarith

private lemma part2_for_r (r : ℕ) (hr : 0 < r) :
    ∃ (G : Type) (_ : Group G) (S : Finset G),
      marking S ∧ S.card = 4 ∧ finiteByZ G ∧
      ∃ s ∈ S, finiteR S 1 s r = 1 ∧ freeR S 1 s ≤ 1 / 2 := by
  classical
  let N0 : ℕ := 2 * r + 1
  let V : Finset (FreeGroup Bool) := ball S0 N0
  let H : Type := Equiv.Perm ↥V
  let a0 : H × Multiplicative ℤ := (extendLeftMul V false, 1)
  let b0 : H × Multiplicative ℤ := (extendLeftMul V true, Multiplicative.ofAdd 1)
  let Ksub : Subgroup (H × Multiplicative ℤ) := Subgroup.closure {a0, b0}
  let G : Type := ↥Ksub
  let aG : G := ⟨a0, Subgroup.subset_closure (by simp)⟩
  let bG : G := ⟨b0, Subgroup.subset_closure (by simp)⟩
  let S : Finset G := {aG, aG⁻¹, bG, bG⁻¹}
  have hphiH_of_false : phiH N0 (FreeGroup.of false) = extendLeftMul V false := by
    simp [phiH]; rfl
  have ha_ne_one : aG ≠ 1 := by
    intro h
    have h1 : extendLeftMul V false = 1 := congrArg (fun x : G => x.1.1) h
    have hmem : FreeGroup.of false ∈ ball S0 N0 :=
      ball_mono S0 (by omega : 1 ≤ N0) (mem_ball_one S0 (by simp [S0]))
    have hfg : FreeGroup.of false = (1 : FreeGroup Bool) :=
      phiH_eq_one_imp hmem (by rw [hphiH_of_false]; exact h1)
    have htw := congrArg FreeGroup.toWord hfg
    simp at htw
  have ha_sq_ne_one : aG * aG ≠ 1 := by
    intro h
    have h1 : extendLeftMul V false * extendLeftMul V false = 1 :=
      congrArg (fun x : G => x.1.1) h
    have hmem : FreeGroup.of false * FreeGroup.of false ∈ ball S0 N0 := by
      have h1m : FreeGroup.of false ∈ ball S0 1 := mem_ball_one S0 (by simp [S0])
      exact ball_mono S0 (by omega : 1 + 1 ≤ N0) (mul_mem_ball_add S0 h1m h1m)
    have hfg : FreeGroup.of false * FreeGroup.of false = (1 : FreeGroup Bool) :=
      phiH_eq_one_imp hmem (by rw [map_mul, hphiH_of_false]; exact h1)
    have hmk : FreeGroup.of false * FreeGroup.of false =
        FreeGroup.mk [(false, true), (false, true)] := by
      rw [mk_cons_eq, mk_cons_eq]
      simp [letter, FreeGroup.one_eq_mk]
    have htw := congrArg FreeGroup.toWord hfg
    rw [hmk, FreeGroup.toWord_mk, FreeGroup.toWord_one] at htw
    simp [FreeGroup.reduce] at htw
  have ha_ne_ainv : aG ≠ aG⁻¹ := fun h =>
    ha_sq_ne_one (by
      calc aG * aG = aG * aG⁻¹ := congrArg (aG * ·) h
        _ = 1 := mul_inv_cancel aG)
  have ha_snd : aG.1.2 = 1 := rfl
  have hainv_snd : (aG⁻¹).1.2 = 1 := by
    change (aG.1.2)⁻¹ = 1
    simp [ha_snd]
  have hb_snd : bG.1.2 = Multiplicative.ofAdd 1 := rfl
  have hbinv_snd : (bG⁻¹).1.2 = Multiplicative.ofAdd (-1) := by
    change (bG.1.2)⁻¹ = Multiplicative.ofAdd (-1)
    simp [hb_snd]
  have h12 : aG ≠ aG⁻¹ := ha_ne_ainv
  have h13 : aG ≠ bG := fun h => by
    have := congrArg (fun x : G => Multiplicative.toAdd x.1.2) h; simp [ha_snd, hb_snd] at this
  have h14 : aG ≠ bG⁻¹ := fun h => by
    have := congrArg (fun x : G => Multiplicative.toAdd x.1.2) h; simp [ha_snd, hbinv_snd] at this
  have h23 : aG⁻¹ ≠ bG := fun h => by
    have := congrArg (fun x : G => Multiplicative.toAdd x.1.2) h; simp [hainv_snd, hb_snd] at this
  have h24 : aG⁻¹ ≠ bG⁻¹ := fun h => by
    have := congrArg (fun x : G => Multiplicative.toAdd x.1.2) h; simp [hainv_snd, hbinv_snd] at this
  have h34 : bG ≠ bG⁻¹ := fun h => by
    have := congrArg (fun x : G => Multiplicative.toAdd x.1.2) h; simp [hb_snd, hbinv_snd] at this
  have h1_not_mem : (1 : G) ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨ha_ne_one.symm, ?_, ?_, ?_⟩
    · intro h; exact ha_ne_one (inv_eq_one.mp h.symm)
    · intro h; have := congrArg (fun x : G => Multiplicative.toAdd x.1.2) h; simp [hb_snd] at this
    · intro h; have := congrArg (fun x : G => Multiplicative.toAdd x.1.2) h; simp [hbinv_snd] at this
  have hS_symm : ∀ s ∈ S, s⁻¹ ∈ S := by
    intro s hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl
    · right; left; rfl
    · left; exact inv_inv aG
    · right; right; right; rfl
    · right; right; left; exact inv_inv bG
  have hS_card : S.card = 4 := by
    simp [S, h12, h13, h14, h23, h24, h34]
  have hS_gen : ∀ x : G, ∃ k, x ∈ ball S k := by
    let Psub : Subgroup (H × Multiplicative ℤ) :=
      { carrier := {y | ∃ h : y ∈ Ksub, ∃ k, (⟨y, h⟩ : G) ∈ ball S k}
        one_mem' := ⟨Ksub.one_mem, 0, one_mem_ball S 0⟩
        mul_mem' := by
          rintro x y ⟨hx, m, hm⟩ ⟨hy, n, hn⟩
          exact ⟨Ksub.mul_mem hx hy, m + n, mul_mem_ball_add S hm hn⟩
        inv_mem' := by
          rintro x ⟨hx, m, hm⟩
          exact ⟨Ksub.inv_mem hx, m, inv_mem_ball S hS_symm hm⟩ }
    have hK_le : Ksub ≤ Psub := by
      rw [Subgroup.closure_le]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ⟨aG.2, 1, mem_ball_one S (by change aG ∈ S; simp [S])⟩
      · exact ⟨bG.2, 1, mem_ball_one S (by change bG ∈ S; simp [S])⟩
    intro x
    rcases hK_le x.2 with ⟨_, k, hk⟩
    exact ⟨k, hk⟩
  have hmarking : marking S := ⟨h1_not_mem, hS_symm, hS_gen⟩
  let projZ : G →* Multiplicative ℤ := (MonoidHom.snd H (Multiplicative ℤ)).comp Ksub.subtype
  have hprojZ_surj : Function.Surjective projZ := by
    intro z
    refine ⟨bG ^ (Multiplicative.toAdd z), ?_⟩
    rw [map_zpow]
    change (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd z) = z
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  have hprojZ_ker_fin : Set.Finite (projZ.ker : Set G) := by
    have hinj : Function.Injective (fun x : projZ.ker => x.1.1.1) := by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · exact hxy
      · have hx : x.1.1.2 = 1 := x.2
        have hy : y.1.1.2 = 1 := y.2
        rw [hx, hy]
    have : Finite projZ.ker := Finite.of_injective _ hinj
    exact Set.toFinite _
  have hfinByZ : finiteByZ G := ⟨projZ, hprojZ_surj, hprojZ_ker_fin⟩
  let phi : FreeGroup Bool →* G := FreeGroup.lift fun g => if g then bG else aG
  have hphi_fst : ((MonoidHom.fst H (Multiplicative ℤ)).comp Ksub.subtype).comp phi = phiH N0 := by
    apply FreeGroup.ext_hom
    intro g
    cases g <;> (simp [phi, phiH]; rfl)
  have hphi_eq_one_imp : ∀ {w : FreeGroup Bool}, w ∈ ball S0 N0 → phi w = 1 → w = 1 := by
    intro w hw h1
    apply phiH_eq_one_imp hw
    have hcomp := congrArg (fun f => f w) hphi_fst
    simp only [MonoidHom.comp_apply, h1, map_one] at hcomp
    exact hcomp.symm
  have hphi_ball : ∀ n, ∀ x ∈ ball S n, ∃ w ∈ ball S0 n, phi w = x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [ball_zero, Finset.mem_singleton] at hx
      subst hx
      exact ⟨1, one_mem_ball S0 0, map_one phi⟩
    | succ n ih =>
      intro x hx
      rw [mem_ball_succ] at hx
      rcases hx with hx | ⟨y, hy, t, ht, rfl⟩
      · rcases ih x hx with ⟨w, hw, rfl⟩
        exact ⟨w, ball_mono S0 (Nat.le_succ n) hw, rfl⟩
      · rcases ih y hy with ⟨w, hw, rfl⟩
        have ht_lift : ∃ s0 ∈ S0, phi s0 = t := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact ⟨FreeGroup.of false, by simp [S0], by simp [phi]⟩
          · exact ⟨(FreeGroup.of false)⁻¹, by simp [S0], by simp [phi]⟩
          · exact ⟨FreeGroup.of true, by simp [S0], by simp [phi]⟩
          · exact ⟨(FreeGroup.of true)⁻¹, by simp [S0], by simp [phi]⟩
        rcases ht_lift with ⟨s0, hs0, rfl⟩
        exact ⟨w * s0, mul_mem_ball_succ S0 hw hs0, map_mul phi w s0⟩
  have hphi_inj_ball : ∀ {w1 w2 : FreeGroup Bool},
      w1 ∈ ball S0 r → w2 ∈ ball S0 r → phi w1 = phi w2 → w1 = w2 := by
    intro w1 w2 hw1 hw2 heq
    have hmul : w1 * w2⁻¹ ∈ ball S0 N0 := by
      have h1 : w1 * w2⁻¹ ∈ ball S0 (r + r) :=
        mul_mem_ball_add S0 hw1 (inv_mem_ball S0 S0_symm hw2)
      exact ball_mono S0 (by omega : r + r ≤ N0) h1
    have h1 : phi (w1 * w2⁻¹) = 1 := by rw [map_mul, map_inv, heq, mul_inv_cancel]
    exact mul_inv_eq_one.mp (hphi_eq_one_imp hmul h1)
  have hfiniteR_eq_one : ∀ c0 : Bool × Bool,
      phi (FreeGroup.mk [c0]) ∈ S → finiteR S 1 (phi (FreeGroup.mk [c0])) r = 1 := by
    intro c0 hs_mem
    let P : G → Prop := fun x => ∃ w ∈ ball S0 r, phi w = x ∧ w.toWord.head? ≠ some c0
    refine finiteR_eq_one_of_bridge hmarking hs_mem hr P ?_ ?_ ?_
    · refine ⟨1, one_mem_ball S0 r, map_one phi, ?_⟩
      simp
    · rintro ⟨w, hw, hws, hhead⟩
      have hc0_ball : FreeGroup.mk [c0] ∈ ball S0 r :=
        ball_mono S0 hr (mk_mem_ball_S0 [c0] (by simp))
      have hweq : w = FreeGroup.mk [c0] := hphi_inj_ball hw hc0_ball hws
      rw [hweq, FreeGroup.toWord_mk] at hhead
      exact hhead (by simp [FreeGroup.reduce])
    · intro u hu v hv huv hPu hnv
      rcases hPu with ⟨wu, hwu, rfl, hwu_head⟩
      rcases hphi_ball r v hv with ⟨wv, hwv, rfl⟩
      have hwv_head : wv.toWord.head? = some c0 := by
        by_contra hne
        exact hnv ⟨wv, hwv, rfl, hne⟩
      have hc_exists : ∃ c : Bool × Bool, phi (FreeGroup.mk [c]) = (phi wu)⁻¹ * phi wv := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at huv
        rcases huv with h | h | h | h
        · exact ⟨(false, true), by rw [h]; simp [phi]⟩
        · exact ⟨(false, false), by
            rw [h]
            have : FreeGroup.mk [(false, false)] = (FreeGroup.of false)⁻¹ := rfl
            rw [this, map_inv]; simp [phi]⟩
        · exact ⟨(true, true), by rw [h]; simp [phi]⟩
        · exact ⟨(true, false), by
            rw [h]
            have : FreeGroup.mk [(true, false)] = (FreeGroup.of true)⁻¹ := rfl
            rw [this, map_inv]; simp [phi]⟩
      rcases hc_exists with ⟨c, hc⟩
      have hw_rel : wu * FreeGroup.mk [c] * wv⁻¹ ∈ ball S0 N0 := by
        have h1 : wu * FreeGroup.mk [c] ∈ ball S0 (r + 1) :=
          mul_mem_ball_add S0 hwu (mk_mem_ball_S0 [c] (by simp))
        have h2 : wu * FreeGroup.mk [c] * wv⁻¹ ∈ ball S0 (r + 1 + r) :=
          mul_mem_ball_add S0 h1 (inv_mem_ball S0 S0_symm hwv)
        exact ball_mono S0 (by omega : r + 1 + r ≤ N0) h2
      have hphi_rel : phi (wu * FreeGroup.mk [c] * wv⁻¹) = 1 := by
        rw [map_mul, map_mul, map_inv, hc, ← mul_assoc (phi wu), mul_inv_cancel, one_mul,
          mul_inv_cancel]
      have hw_eq : wu * FreeGroup.mk [c] = wv :=
        mul_inv_eq_one.mp (hphi_eq_one_imp hw_rel hphi_rel)
      rw [← hw_eq] at hwv_head
      rcases toWord_mul_letter_head_ne wu c c0 hwu_head hwv_head with ⟨rfl, rfl⟩
      refine ⟨map_one phi, ?_⟩
      rw [← hw_eq, one_mul]
  have hfin_a : finiteR S 1 aG r = 1 := by
    have ha_mk : phi (FreeGroup.mk [(false, true)]) = aG := by simp [phi]
    rw [← ha_mk]
    exact hfiniteR_eq_one (false, true) (by rw [ha_mk]; simp [S])
  have hfin_b : finiteR S 1 bG r = 1 := by
    have hb_mk : phi (FreeGroup.mk [(true, true)]) = bG := by simp [phi]
    rw [← hb_mk]
    exact hfiniteR_eq_one (true, true) (by rw [hb_mk]; simp [S])
  have hsum_freeR : freeR S 1 aG + freeR S 1 bG ≤ 1 :=
    foster_box_bound hmarking (by simp [S]) (by simp [S])
      h12 h13 h14 h23 h24 h34 projZ rfl rfl hprojZ_ker_fin
  refine ⟨G, inferInstance, S, hmarking, hS_card, hfinByZ, ?_⟩
  by_cases ha : freeR S 1 aG ≤ 1 / 2
  · exact ⟨aG, by simp [S], hfin_a, ha⟩
  · refine ⟨bG, by simp [S], hfin_b, ?_⟩
    linarith

end FosterConstruction

end OMA.P_mo_195557

theorem OMA.solution : type_of% @OMA.S_mo_195557.main :=
  ⟨OMA.P_mo_195557.part1, OMA.P_mo_195557.part2_for_r⟩
