import OMAReductions.R_Erdos1026_erdos_1026_R1

-- Step Erdos1026.erdos_1026.R1.H1: hypothesis H1 of reduction Erdos1026.erdos_1026.R1
-- Credit: @scipher888
-- Proof: Weighted Erdős–Szekeres via pairwise disjoint open rectangles in (0, L) × (0, D)
-- and Cauchy–Schwarz (Tidor–Wang–Yang 2016 / Chan).

namespace Erdos1026H1

open Erdos1026

/-- Telescoping sum of consecutive differences of a list `l` between indices `p ≤ q`. -/
private lemma sum_consec_diff (l : List ℝ) (p q : ℕ) (hpq : p ≤ q) (hq : q < l.length) :
    ∑ r ∈ Finset.Ico p q, (l.getD (r + 1) 0 - l.getD r 0) = l.getD q 0 - l.getD p 0 := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ k hpk ih =>
    rw [Finset.sum_Ico_succ_top hpk, ih (by omega)]
    ring

/-- For a strictly sorted list `l` containing `u` and `v` with `u ≤ v`, the sum of consecutive
differences contained in `[u, v]` equals `v - u`. -/
private lemma sum_subinterval_diff {l : List ℝ} (hsort : l.Pairwise (· < ·))
    {u v : ℝ} (hu : u ∈ l) (hv : v ∈ l) (huv : u ≤ v) :
    ∑ r ∈ (Finset.range (l.length - 1)).filter
        (fun r => u ≤ l.getD r 0 ∧ l.getD (r + 1) 0 ≤ v),
        (l.getD (r + 1) 0 - l.getD r 0) = v - u := by
  have hmono : ∀ i j, i < j → j < l.length → l.getD i 0 < l.getD j 0 := by
    intro i j hij hj
    have hi : i < l.length := lt_trans hij hj
    simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    exact List.pairwise_iff_getElem.mp hsort i j hi hj hij
  have hmono_le : ∀ i j, i ≤ j → j < l.length → l.getD i 0 ≤ l.getD j 0 := by
    intro i j hij hj
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hmono i j hlt hj)
  obtain ⟨p, hp, hpu⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨q, hq, hqv⟩ := List.mem_iff_getElem.mp hv
  have hpu' : l.getD p 0 = u := by rw [List.getD_eq_getElem _ _ hp, hpu]
  have hqv' : l.getD q 0 = v := by rw [List.getD_eq_getElem _ _ hq, hqv]
  have hpq : p ≤ q := by
    by_contra hlt
    push Not at hlt
    have := hmono q p hlt hp
    linarith
  have hfilter : (Finset.range (l.length - 1)).filter
      (fun r => u ≤ l.getD r 0 ∧ l.getD (r + 1) 0 ≤ v) = Finset.Ico p q := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hr, hru, hrv⟩
      have hr1 : r + 1 < l.length := by omega
      constructor
      · by_contra hlt; push Not at hlt
        have := hmono r p hlt hp; linarith
      · by_contra hge; push Not at hge
        have := hmono q (r + 1) (by omega) hr1; linarith
    · rintro ⟨hpr, hrq⟩
      refine ⟨by omega, ?_, ?_⟩
      · rw [← hpu']; exact hmono_le p r hpr (by omega)
      · rw [← hqv']; exact hmono_le (r + 1) q hrq hq
  rw [hfilter, sum_consec_diff l p q hpq hq, hpu', hqv']

private lemma pairwise_lt_sort (s : Finset ℝ) : (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort s (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Pairwise (· ≠ ·) := s.sort_nodup (· ≤ ·)
  exact (hle.and hnd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2

/-- Pairwise disjoint open rectangles `(a_i, b_i) × (c_i, d_i) ⊆ (0, L) × (0, D)` have total
area at most `L * D`. -/
private lemma disjoint_rectangles_area_le {n : ℕ} {a b c d : Fin n → ℝ} {L D : ℝ}
    (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hax : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i) (hbL : ∀ i, b i ≤ L)
    (hcy : ∀ i, 0 ≤ c i) (hcd : ∀ i, c i < d i) (hdD : ∀ i, d i ≤ D)
    (hdisj : ∀ i j : Fin n, i ≠ j →
      b i ≤ a j ∨ b j ≤ a i ∨ d i ≤ c j ∨ d j ≤ c i) :
    ∑ i : Fin n, (b i - a i) * (d i - c i) ≤ L * D := by
  let xFin : Finset ℝ := ({0, L} : Finset ℝ) ∪ Finset.univ.image a ∪ Finset.univ.image b
  let yFin : Finset ℝ := ({0, D} : Finset ℝ) ∪ Finset.univ.image c ∪ Finset.univ.image d
  let xs : List ℝ := xFin.sort (· ≤ ·)
  let ys : List ℝ := yFin.sort (· ≤ ·)
  have hxs_sort : xs.Pairwise (· < ·) := pairwise_lt_sort xFin
  have hys_sort : ys.Pairwise (· < ·) := pairwise_lt_sort yFin
  have hxs_mem : ∀ z, z ∈ xs ↔ z ∈ xFin := fun z => Finset.mem_sort (· ≤ ·)
  have hys_mem : ∀ z, z ∈ ys ↔ z ∈ yFin := fun z => Finset.mem_sort (· ≤ ·)
  let Δx (r : ℕ) : ℝ := xs.getD (r + 1) 0 - xs.getD r 0
  let Δy (s : ℕ) : ℝ := ys.getD (s + 1) 0 - ys.getD s 0
  have hΔx_pos : ∀ r ∈ Finset.range (xs.length - 1), 0 < Δx r := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hr0 : r < xs.length := by omega
    have hr1 : r + 1 < xs.length := by omega
    dsimp [Δx]
    rw [List.getD_eq_getElem _ _ hr1, List.getD_eq_getElem _ _ hr0]
    have := List.pairwise_iff_getElem.mp hxs_sort r (r + 1) hr0 hr1 (Nat.lt_succ_self r)
    linarith
  have hΔy_pos : ∀ s ∈ Finset.range (ys.length - 1), 0 < Δy s := by
    intro s hs
    rw [Finset.mem_range] at hs
    have hs0 : s < ys.length := by omega
    have hs1 : s + 1 < ys.length := by omega
    dsimp [Δy]
    rw [List.getD_eq_getElem _ _ hs1, List.getD_eq_getElem _ _ hs0]
    have := List.pairwise_iff_getElem.mp hys_sort s (s + 1) hs0 hs1 (Nat.lt_succ_self s)
    linarith
  let Rx (i : Fin n) : Finset ℕ :=
    (Finset.range (xs.length - 1)).filter fun r => a i ≤ xs.getD r 0 ∧ xs.getD (r + 1) 0 ≤ b i
  let Ry (i : Fin n) : Finset ℕ :=
    (Finset.range (ys.length - 1)).filter fun s => c i ≤ ys.getD s 0 ∧ ys.getD (s + 1) 0 ≤ d i
  let C (i : Fin n) : Finset (ℕ × ℕ) := Rx i ×ˢ Ry i
  have harea : ∀ i : Fin n, (b i - a i) * (d i - c i) = ∑ p ∈ C i, Δx p.1 * Δy p.2 := by
    intro i
    have h1 : ∑ r ∈ Rx i, Δx r = b i - a i :=
      sum_subinterval_diff hxs_sort
        ((hxs_mem _).mpr (by simp [xFin]))
        ((hxs_mem _).mpr (by simp [xFin]))
        (le_of_lt (hab i))
    have h2 : ∑ s ∈ Ry i, Δy s = d i - c i :=
      sum_subinterval_diff hys_sort
        ((hys_mem _).mpr (by simp [yFin]))
        ((hys_mem _).mpr (by simp [yFin]))
        (le_of_lt (hcd i))
    rw [← h1, ← h2, Finset.sum_mul_sum, ← Finset.sum_product']
  have hC_disj : Pairwise fun i j : Fin n => Disjoint (C i) (C j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    rintro ⟨r, s⟩ hi hj
    simp only [C, Rx, Ry, Finset.mem_product, Finset.mem_filter] at hi hj
    have hdx : 0 < Δx r := hΔx_pos r hi.1.1
    have hdy : 0 < Δy s := hΔy_pos s hi.2.1
    dsimp [Δx, Δy] at hdx hdy
    rcases hdisj i j hij with h | h | h | h <;> linarith
  let fullX : Finset ℕ :=
    (Finset.range (xs.length - 1)).filter fun r => 0 ≤ xs.getD r 0 ∧ xs.getD (r + 1) 0 ≤ L
  let fullY : Finset ℕ :=
    (Finset.range (ys.length - 1)).filter fun s => 0 ≤ ys.getD s 0 ∧ ys.getD (s + 1) 0 ≤ D
  have hC_sub : ∀ i : Fin n, C i ⊆ fullX ×ˢ fullY := by
    intro i
    rintro ⟨r, s⟩ hp
    simp only [C, Rx, Ry, fullX, fullY, Finset.mem_product, Finset.mem_filter] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans (hax i) hp.1.2.1, le_trans hp.1.2.2 (hbL i)⟩,
      ⟨hp.2.1, le_trans (hcy i) hp.2.2.1, le_trans hp.2.2.2 (hdD i)⟩⟩
  have hfull_area : ∑ p ∈ fullX ×ˢ fullY, Δx p.1 * Δy p.2 = L * D := by
    have h1 : ∑ r ∈ fullX, Δx r = L - 0 :=
      sum_subinterval_diff hxs_sort
        ((hxs_mem _).mpr (by simp [xFin]))
        ((hxs_mem _).mpr (by simp [xFin])) hL
    have h2 : ∑ s ∈ fullY, Δy s = D - 0 :=
      sum_subinterval_diff hys_sort
        ((hys_mem _).mpr (by simp [yFin]))
        ((hys_mem _).mpr (by simp [yFin])) hD
    calc ∑ p ∈ fullX ×ˢ fullY, Δx p.1 * Δy p.2
        = (∑ r ∈ fullX, Δx r) * (∑ s ∈ fullY, Δy s) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
      _ = L * D := by rw [h1, h2, sub_zero, sub_zero]
  calc ∑ i : Fin n, (b i - a i) * (d i - c i)
      = ∑ i : Fin n, ∑ p ∈ C i, Δx p.1 * Δy p.2 := Finset.sum_congr rfl fun i _ => harea i
    _ = ∑ p ∈ Finset.univ.biUnion C, Δx p.1 * Δy p.2 := by
        rw [Finset.sum_biUnion]
        intro i _ j _ hij
        exact hC_disj hij
    _ ≤ ∑ p ∈ fullX ×ˢ fullY, Δx p.1 * Δy p.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
          exact hC_sub i hpi
        · rintro ⟨r, s⟩ hp _
          simp only [fullX, fullY, Finset.mem_product, Finset.mem_filter] at hp
          exact le_of_lt (mul_pos (hΔx_pos r hp.1.1) (hΔy_pos s hp.2.1))
    _ = L * D := hfull_area

/-- Weighted Erdős–Szekeres inequality for any positive sequence of length `n ≥ 1`. -/
private lemma weighted_erdos_szekeres_exact {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx_inj : Function.Injective x) (hx_pos : ∀ i, 0 < x i) :
    ∃ S ∈ monotonicSubsequenceSums x, (∑ i, x i) / Real.sqrt (n : ℝ) ≤ S := by
  classical
  -- Increasing and decreasing subsequences ending at `i`
  let incEnd (i : Fin n) : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun I => MonotoneOn x ↑I ∧ i ∈ I ∧ ∀ j ∈ I, j ≤ i
  let decEnd (i : Fin n) : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun I => AntitoneOn x ↑I ∧ i ∈ I ∧ ∀ j ∈ I, j ≤ i
  have hinc_ne : ∀ i : Fin n, (incEnd i).Nonempty := fun i =>
    ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [MonotoneOn], Finset.mem_singleton_self i,
      fun j hj => by rw [Finset.mem_singleton.mp hj]⟩⟩
  have hdec_ne : ∀ i : Fin n, (decEnd i).Nonempty := fun i =>
    ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [AntitoneOn], Finset.mem_singleton_self i,
      fun j hj => by rw [Finset.mem_singleton.mp hj]⟩⟩
  let b (i : Fin n) : ℝ := (incEnd i).sup' (hinc_ne i) fun I => ∑ k ∈ I, x k
  let d (i : Fin n) : ℝ := (decEnd i).sup' (hdec_ne i) fun I => ∑ k ∈ I, x k
  let a (i : Fin n) : ℝ := b i - x i
  let c (i : Fin n) : ℝ := d i - x i
  have hi0 : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, hi0⟩
  let L : ℝ := Finset.univ.sup' huniv_ne b
  let D : ℝ := Finset.univ.sup' huniv_ne d
  have hxb : ∀ i, x i ≤ b i := by
    intro i
    have hmem : ({i} : Finset (Fin n)) ∈ incEnd i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [MonotoneOn], Finset.mem_singleton_self i,
        fun j hj => by rw [Finset.mem_singleton.mp hj]⟩
    simpa using Finset.le_sup' (fun I => ∑ k ∈ I, x k) hmem
  have hxd : ∀ i, x i ≤ d i := by
    intro i
    have hmem : ({i} : Finset (Fin n)) ∈ decEnd i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [AntitoneOn], Finset.mem_singleton_self i,
        fun j hj => by rw [Finset.mem_singleton.mp hj]⟩
    simpa using Finset.le_sup' (fun I => ∑ k ∈ I, x k) hmem
  have hbL : ∀ i, b i ≤ L := fun i => Finset.le_sup' b (Finset.mem_univ i)
  have hdD : ∀ i, d i ≤ D := fun i => Finset.le_sup' d (Finset.mem_univ i)
  have hL_pos : 0 < L := lt_of_lt_of_le (hx_pos ⟨0, hn⟩) (le_trans (hxb ⟨0, hn⟩) (hbL ⟨0, hn⟩))
  have hD_pos : 0 < D := lt_of_lt_of_le (hx_pos ⟨0, hn⟩) (le_trans (hxd ⟨0, hn⟩) (hdD ⟨0, hn⟩))
  -- Disjointness of rectangles
  have hstep_inc : ∀ i j : Fin n, i < j → x i < x j → b i + x j ≤ b j := by
    intro i j hij hxij
    obtain ⟨I, hI_mem, hI_eq⟩ := Finset.exists_mem_eq_sup' (hinc_ne i) (fun I => ∑ k ∈ I, x k)
    simp only [incEnd, Finset.mem_filter, Finset.mem_univ, true_and] at hI_mem
    have hj_not : j ∉ I := fun hj => not_lt_of_ge (hI_mem.2.2 j hj) hij
    have hJ_mem : insert j I ∈ incEnd j := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.mem_insert_self j I, ?_⟩
      · intro p hp q hq hpq
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp hq
        rcases hp with rfl | hpI <;> rcases hq with rfl | hqI
        · exact le_rfl
        · exact absurd (lt_of_le_of_lt (hI_mem.2.2 q hqI) hij) (not_lt_of_ge hpq)
        · exact le_trans (hI_mem.1 hpI hI_mem.2.1 (hI_mem.2.2 p hpI)) (le_of_lt hxij)
        · exact hI_mem.1 hpI hqI hpq
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hpI
        · exact le_rfl
        · exact le_of_lt (lt_of_le_of_lt (hI_mem.2.2 p hpI) hij)
    have hle := Finset.le_sup' (fun K => ∑ k ∈ K, x k) hJ_mem
    rw [Finset.sum_insert hj_not] at hle
    dsimp [b]
    linarith
  have hstep_dec : ∀ i j : Fin n, i < j → x j < x i → d i + x j ≤ d j := by
    intro i j hij hxji
    obtain ⟨I, hI_mem, hI_eq⟩ := Finset.exists_mem_eq_sup' (hdec_ne i) (fun I => ∑ k ∈ I, x k)
    simp only [decEnd, Finset.mem_filter, Finset.mem_univ, true_and] at hI_mem
    have hj_not : j ∉ I := fun hj => not_lt_of_ge (hI_mem.2.2 j hj) hij
    have hJ_mem : insert j I ∈ decEnd j := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.mem_insert_self j I, ?_⟩
      · intro p hp q hq hpq
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp hq
        rcases hp with rfl | hpI <;> rcases hq with rfl | hqI
        · exact le_rfl
        · exact absurd (lt_of_le_of_lt (hI_mem.2.2 q hqI) hij) (not_lt_of_ge hpq)
        · exact le_trans (le_of_lt hxji) (hI_mem.1 hpI hI_mem.2.1 (hI_mem.2.2 p hpI))
        · exact hI_mem.1 hpI hqI hpq
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hpI
        · exact le_rfl
        · exact le_of_lt (lt_of_le_of_lt (hI_mem.2.2 p hpI) hij)
    have hle := Finset.le_sup' (fun K => ∑ k ∈ K, x k) hJ_mem
    rw [Finset.sum_insert hj_not] at hle
    dsimp [d]
    linarith
  have hdisj : ∀ i j : Fin n, i ≠ j →
      b i ≤ a j ∨ b j ≤ a i ∨ d i ≤ c j ∨ d j ≤ c i := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rcases lt_or_gt_of_ne (fun h => hij (hx_inj h)) with hxlt | hxgt
      · left; have := hstep_inc i j hlt hxlt; dsimp [a]; linarith
      · right; right; left; have := hstep_dec i j hlt hxgt; dsimp [c]; linarith
    · rcases lt_or_gt_of_ne (fun h => hij (hx_inj h)) with hxlt | hxgt
      · right; right; right; have := hstep_dec j i hgt hxlt; dsimp [c]; linarith
      · right; left; have := hstep_inc j i hgt hxgt; dsimp [a]; linarith
  have harea := disjoint_rectangles_area_le (le_of_lt hL_pos) (le_of_lt hD_pos)
    (fun i => by dsimp [a]; linarith [hxb i])
    (fun i => by dsimp [a]; linarith [hx_pos i]) hbL
    (fun i => by dsimp [c]; linarith [hxd i])
    (fun i => by dsimp [c]; linarith [hx_pos i]) hdD hdisj
  have hsum_sq : ∑ i : Fin n, x i ^ 2 ≤ L * D := by
    have heq : ∀ i : Fin n, (b i - a i) * (d i - c i) = x i ^ 2 := by
      intro i; dsimp [a, c]; ring
    simpa [heq] using harea
  -- Cauchy–Schwarz: (∑ x i)^2 ≤ n * ∑ x i^2 ≤ n * L * D ≤ n * (max L D)^2
  have hcs : (∑ i : Fin n, x i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, x i ^ 2 := by
    have h0 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 =
        2 * ((n : ℝ) * ∑ i : Fin n, x i ^ 2 - (∑ i : Fin n, x i) ^ 2) := by
      have h1 : ∀ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 =
          (n : ℝ) * x i ^ 2 - 2 * (x i * (∑ j : Fin n, x j)) + ∑ j : Fin n, x j ^ 2 := by
        intro i
        have hsub : ∀ j : Fin n, (x i - x j) ^ 2 = x i ^ 2 - (2 * x i) * x j + x j ^ 2 := fun j => by ring
        simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hM : (∑ i : Fin n, x i) ^ 2 ≤ (n : ℝ) * (max L D) ^ 2 := by
    have hLD : L * D ≤ (max L D) ^ 2 := by
      rw [sq]
      exact mul_le_mul (le_max_left L D) (le_max_right L D) (le_of_lt hD_pos) (le_trans (le_of_lt hL_pos) (le_max_left L D))
    calc (∑ i : Fin n, x i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, x i ^ 2 := hcs
      _ ≤ (n : ℝ) * (L * D) := mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * (max L D) ^ 2 := mul_le_mul_of_nonneg_left hLD (Nat.cast_nonneg n)
  have hsqrt_le : (∑ i : Fin n, x i) / Real.sqrt (n : ℝ) ≤ max L D := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [div_le_iff₀ hsq_pos]
    have h1 : (∑ i : Fin n, x i) ^ 2 ≤ (max L D * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
      linarith
    have hnonneg : 0 ≤ max L D * Real.sqrt (n : ℝ) :=
      mul_nonneg (le_trans (le_of_lt hL_pos) (le_max_left L D)) (le_of_lt hsq_pos)
    nlinarith [sq_nonneg ((∑ i : Fin n, x i) - max L D * Real.sqrt (n : ℝ)),
      Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n))) (fun i _ => le_of_lt (hx_pos i))]
  -- Both L and D are realized by monotonic subsequences
  have hL_mem : L ∈ monotonicSubsequenceSums x := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' huniv_ne b
    obtain ⟨I, hI_mem, hI_eq⟩ := Finset.exists_mem_eq_sup' (hinc_ne i) (fun I => ∑ k ∈ I, x k)
    simp only [incEnd, Finset.mem_filter, Finset.mem_univ, true_and] at hI_mem
    exact ⟨I, Or.inl hI_mem.1, hI_eq.symm.trans hi.symm⟩
  have hD_mem : D ∈ monotonicSubsequenceSums x := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' huniv_ne d
    obtain ⟨I, hI_mem, hI_eq⟩ := Finset.exists_mem_eq_sup' (hdec_ne i) (fun I => ∑ k ∈ I, x k)
    simp only [decEnd, Finset.mem_filter, Finset.mem_univ, true_and] at hI_mem
    exact ⟨I, Or.inr hI_mem.1, hI_eq.symm.trans hi.symm⟩
  rcases le_total L D with hle | hle
  · refine ⟨D, hD_mem, ?_⟩
    rwa [max_eq_right hle] at hsqrt_le
  · refine ⟨L, hL_mem, ?_⟩
    rwa [max_eq_left hle] at hsqrt_le

end Erdos1026H1

theorem OMA.solution : OMA.R_Erdos1026_erdos_1026_R1.H1 := by
  intro ε hε
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn x hx_inj hx_pos => ?_⟩
  obtain ⟨S, hS_mem, hS_le⟩ := Erdos1026H1.weighted_erdos_szekeres_exact (by omega) x hx_inj hx_pos
  refine ⟨S, hS_mem, ?_⟩
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, x i :=
    Finset.sum_nonneg fun i _ => le_of_lt (hx_pos i)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have h1 : (1 - ε) / Real.sqrt (n : ℝ) * (∑ i, x i) ≤ 1 / Real.sqrt (n : ℝ) * (∑ i, x i) := by
    apply mul_le_mul_of_nonneg_right _ hsum_nonneg
    exact div_le_div_of_nonneg_right (by linarith) hsqrt_nonneg
  have h2 : 1 / Real.sqrt (n : ℝ) * (∑ i, x i) = (∑ i, x i) / Real.sqrt (n : ℝ) := by ring
  linarith
