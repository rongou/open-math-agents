import OMAStatements.S_oeis_a214948

open scoped BigOperators Topology
open Finset Filter
namespace OMA.S_oeis_a214948

abbrev pc (n : ℕ) := Fintype.card (Nat.Partition n)

lemma pc_comp (n : ℕ) : pc n ≤ 2^n := by
  have h := Fintype.card_le_of_surjective (Nat.Partition.ofComposition n) Nat.Partition.ofComposition_surj
  rw [composition_card] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

noncomputable def qq (r : ℝ) (n : ℕ) : ℝ := (pc n : ℝ) * r^n

lemma pc_bound {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : qq r n ≤ (2*r)^n := by
  rw [qq, mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast pc_comp n) (pow_nonneg hr _)

lemma asseq (n : ℕ) : a n = if n = 0 then 0 else if n = 1 then 1 else
    ∑ p : Nat.Partition n, ∑ j ∈ range n, p.parts.count j * a j := by
  conv_lhs => unfold a
  rw [Nat.strongRec_eq]
  split_ifs with h0 h1
  · rfl
  · rfl
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.parts = {n}
  · rw [if_neg (not_not_intro hp)]
    symm
    apply sum_eq_zero
    intro j hj
    rw [hp, Multiset.count_eq_zero_of_notMem, zero_mul]
    simpa using (Nat.ne_of_lt (mem_range.mp hj))
  · rw [if_pos hp, Finset.sum_multiset_map_count]
    have hsub : p.parts.toFinset ⊆ range n := by
      intro j hj
      rw [Multiset.mem_toFinset] at hj
      rw [mem_range]
      have he := congrArg Multiset.sum (Multiset.cons_erase hj)
      rw [Multiset.sum_cons, p.parts_sum] at he
      by_contra! hh
      have hjn : j = n := by omega
      have hempty : p.parts.erase j = 0 := by
        by_contra hc
        obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hc
        have hle := Multiset.le_sum_of_mem hi
        have hpos := p.parts_pos (Multiset.mem_of_le (Multiset.erase_le _ _) hi)
        omega
      apply hp
      have hh' := Multiset.cons_erase hj
      rw [hempty, hjn] at hh'
      exact hh'.symm
    rw [← sum_subset hsub (fun j _ hj => by rw [Multiset.count_eq_zero_of_notMem (by simpa using hj), zero_mul])]
    apply sum_congr rfl
    intro j hj
    simp [mem_range.mp (hsub hj), a]

@[simp] lemma sa0 : a 0 = 0 := by rw [asseq]; simp
@[simp] lemma sa1 : a 1 = 1 := by rw [asseq]; simp

lemma repl_le {s : Multiset ℕ} {j k : ℕ} (h : k ≤ s.count j) : Multiset.replicate k j ≤ s := by
  rw [Multiset.le_iff_count]
  intro i
  by_cases e : i = j
  · subst i; simpa using h
  · simp [Multiset.count_replicate, Ne.symm e]

lemma repl_mul_le {n j k : ℕ} (p : Nat.Partition n) (h : k ≤ p.parts.count j) : k*j ≤ n := by
  have hs := congrArg Multiset.sum (tsub_add_cancel_of_le (repl_le h))
  have hs' : (p.parts - Multiset.replicate k j).sum + k*j = n := by simpa [p.parts_sum] using hs
  omega

noncomputable def remLem {j k n : ℕ} (hj : 0 < j) (hkn : k*j ≤ n) :
    {p : Nat.Partition n // k ≤ p.parts.count j} ≃ Nat.Partition (n-k*j) := by
  let s := Multiset.replicate k j
  have hs : s.sum = k*j := by simp [s]
  refine ⟨fun p => ⟨p.val.parts - s, ?_, ?_⟩, fun q => ⟨⟨q.parts + s, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro i hi
    exact p.val.parts_pos (Multiset.mem_of_le tsub_le_self hi)
  · have h := congrArg Multiset.sum (tsub_add_cancel_of_le (repl_le p.property))
    rw [Multiset.sum_add, p.val.parts_sum] at h
    change (p.val.parts - s).sum + s.sum = n at h
    omega
  · intro i hi
    rcases Multiset.mem_add.mp hi with h | h
    · exact q.parts_pos h
    · obtain rfl := (Multiset.mem_replicate.mp h).2
      exact hj
  · rw [Multiset.sum_add, hs, q.parts_sum, Nat.sub_add_cancel hkn]
  · change k ≤ (q.parts + s).count j
    simp [s]
  · intro p
    exact Subtype.ext (Nat.Partition.ext (tsub_add_cancel_of_le (repl_le p.property)))
  · intro q
    exact Nat.Partition.ext (add_tsub_cancel_right q.parts s)

lemma totalCount {n j : ℕ} (hj : 0 < j) :
    (∑ p : Nat.Partition n, p.parts.count j) =
      ∑ k ∈ range n, if (k+1)*j ≤ n then pc (n-(k+1)*j) else 0 := by
  classical
  calc
    _ = ∑ p : Nat.Partition n, ∑ k ∈ range n, if k+1 ≤ p.parts.count j then 1 else 0 := by
      apply sum_congr rfl
      intro p _
      have hc : p.parts.count j ≤ n := by
        have hh := repl_mul_le p (le_rfl (a := p.parts.count j))
        exact (Nat.le_mul_of_pos_right _ hj).trans hh
      rw [← sum_filter]
      have hset : (range n).filter (fun k => k+1 ≤ p.parts.count j) = range (p.parts.count j) := by
        ext k; simp; omega
      rw [hset, sum_const, card_range, nsmul_eq_mul, mul_one]
      rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      split_ifs with h
      · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype]
        exact Fintype.card_congr (remLem hj h)
      · apply sum_eq_zero
        intro p _
        exact if_neg fun hp => h (repl_mul_le p hp)

lemma aRec {n : ℕ} (hn : 1 < n) :
    a n = ∑ j ∈ range n, a j * (∑ k ∈ range n, if (k+1)*j ≤ n then pc (n-(k+1)*j) else 0) := by
  conv_lhs => rw [asseq]
  rw [if_neg (by omega), if_neg (by omega), sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul, mul_comm]
  obtain rfl | hj := Nat.eq_zero_or_pos j
  · simp
  · rw [totalCount hj]

lemma totalCountDiv {n j : ℕ} (hj : 0 < j) :
    (∑ p : Nat.Partition n, p.parts.count j) = ∑ k ∈ range (n/j), pc (n-(k+1)*j) := by
  classical
  rw [totalCount hj, ← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range, ← Nat.le_div_iff_mul_le hj]
  have h := Nat.div_le_self n j
  omega

lemma pcRec (n : ℕ) : pc (n+1) = (∑ j ∈ range (n+1), (j+1) *
    ∑ k ∈ range ((n+1)/(j+1)), pc (n+1-(k+1)*(j+1))) / (n+1) := by
  have hp (p : Nat.Partition (n+1)) : p.parts.sum = ∑ j ∈ range (n+2), p.parts.count j * j := by
    have hm := Finset.sum_multiset_map_count p.parts id
    simp at hm
    rw [hm]
    apply sum_subset
    · intro j hj
      rw [Multiset.mem_toFinset] at hj
      have h := Multiset.le_sum_of_mem hj
      rw [p.parts_sum] at h
      exact mem_range.mpr (by omega)
    · intro j _ hj
      rw [Multiset.count_eq_zero_of_notMem (by simpa using hj), zero_mul]
  have he : (∑ p : Nat.Partition (n+1), p.parts.sum) = pc (n+1) * (n+1) := by
    simp [Nat.Partition.parts_sum, sum_const, pc]
  simp_rw [hp] at he
  rw [sum_comm, sum_range_succ'] at he
  simp only [mul_zero, sum_const_zero, add_zero] at he
  have hsum : (∑ j ∈ range (n+1), (j+1) * ∑ k ∈ range ((n+1)/(j+1)), pc (n+1-(k+1)*(j+1))) = pc (n+1) * (n+1) := by
    rw [← he]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul, mul_comm, totalCountDiv (Nat.succ_pos j)]
  rw [hsum, Nat.mul_div_cancel _ (Nat.succ_pos n)]

-- Compute the partition counts in order, storing the most recent count first.
def cs (n : ℕ) (f : ℕ → ℕ) : ℕ := ((List.range n).map f).sum

lemma cs_eq (n : ℕ) (f : ℕ → ℕ) : cs n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [cs]
  | succ n ih => simp [cs, List.range_succ, sum_range_succ, ← ih]

def ptab : ℕ → List ℕ
  | 0 => [1]
  | n+1 => let l := ptab n
    (cs (n+1) (fun j => (j+1)*cs ((n+1)/(j+1)) (fun k => l.getD ((k+1)*(j+1)-1) 0)) / (n+1)) :: l

lemma ptab_step_aux (m : ℕ) (prev : ∀ i ≤ m, (ptab m).getD i 0 = pc (m-i)) : ptab (m+1) = pc (m+1) :: ptab m := by
  rw [ptab]
  congr 1
  rw [pcRec m]
  simp only [cs_eq]
  congr 1
  apply sum_congr rfl
  intro j _
  congr 1
  apply sum_congr rfl
  intro k hk
  have hk' : (k+1)*(j+1) ≤ m+1 := (Nat.le_div_iff_mul_le (Nat.succ_pos j)).mp (mem_range.mp hk)
  have hp : 0 < (k+1)*(j+1) := by positivity
  rw [prev _ (by omega), show m-((k+1)*(j+1)-1) = m+1-(k+1)*(j+1) by omega]

lemma ptab_spec (n : ℕ) : ∀ i ≤ n, (ptab n).getD i 0 = pc (n-i) := by
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    simp [ptab]
  | succ n ih =>
    intro i hi
    rw [ptab_step_aux n ih]
    cases i with
    | zero => simp
    | succ i => rw [List.getD_cons_succ, ih _ (by omega)]; congr 1; omega

lemma ptab_step (n : ℕ) : ptab (n+1) = pc (n+1) :: ptab n := ptab_step_aux n (ptab_spec n)

lemma ptab_len (n : ℕ) : (ptab n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ptab_step n]; simp [ih]

def ppoly (r : ℚ) : List ℕ → ℚ
  | [] => 0
  | x::xs => (x : ℚ) * r^xs.length + ppoly r xs

lemma ppoly_spec (r : ℚ) (n : ℕ) : ppoly r (ptab n) = ∑ j ∈ range (n+1), (pc j : ℚ)*r^j := by
  induction n with
  | zero => simp [ptab, ppoly]
  | succ n ih =>
    rw [ptab_step n, ppoly, ptab_len, ih, sum_range_succ _ (n+1)]
    ac_rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
lemma ppoly_lower : ppoly 0.370599715800 (ptab 95) < 2 - 2/1000000000000 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
lemma ppoly_upper : (2 : ℚ) < ppoly 0.370599716000 (ptab 95) := by decide +kernel

lemma cast_poly (r : ℚ) (n : ℕ) : ((∑ j ∈ range n, (pc j : ℚ)*r^j : ℚ) : ℝ) = ∑ j ∈ range n, qq (r : ℝ) j := by
  unfold qq
  push_cast
  rfl

lemma cast_lo : (∑ j ∈ range 96, qq 0.370599715800 j) < 2 - 2/1000000000000 := by
  have lo := ppoly_lower
  rw [ppoly_spec] at lo
  have hc : ((∑ j ∈ range 96, (pc j : ℚ)*(0.370599715800 : ℚ)^j : ℚ) : ℝ) < ((2 - 2/1000000000000 : ℚ) : ℝ) := Rat.cast_lt.mpr lo
  rw [cast_poly] at hc
  norm_num at hc ⊢
  exact hc

lemma cast_hi : (2 : ℝ) < ∑ j ∈ range 96, qq 0.370599716000 j := by
  have hi := ppoly_upper
  rw [ppoly_spec] at hi
  have hc : ((2 : ℚ) : ℝ) < ((∑ j ∈ range 96, (pc j : ℚ)*(0.370599716000 : ℚ)^j : ℚ) : ℝ) := Rat.cast_lt.mpr hi
  rw [cast_poly] at hc
  norm_num at hc ⊢
  exact hc

lemma findRoot : ∃ r : ℝ, 0.370599715800 ≤ r ∧ r ≤ 0.370599716000 ∧ HasSum (qq r) 2 := by
  let l : ℝ := 0.370599715800
  let b : ℝ := 0.370599716000
  let F := fun r : ℝ => ∑' j : ℕ, qq r j
  have hl0 : 0 ≤ l := by norm_num [l]
  have hlb : l ≤ b := by norm_num [l,b]
  have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ (0.742 : ℝ)) (by norm_num : (0.742 : ℝ) < 1)
  have hbound (j : ℕ) (r : ℝ) (hr : r ∈ Set.Icc l b) : ‖qq r j‖ ≤ (0.742:ℝ)^j := by
    have hr0 : 0 ≤ r := hl0.trans hr.1
    have hm : 2*r ≤ (0.742:ℝ) := calc
      _ ≤ 2*(0.371:ℝ) := mul_le_mul_of_nonneg_left (hr.2.trans (by norm_num [b])) (by norm_num)
      _ = _ := by norm_num
    rw [Real.norm_of_nonneg (by unfold qq; positivity)]
    exact (pc_bound hr0 j).trans (pow_le_pow_left₀ (by positivity) hm _)
  have hc : ContinuousOn F (Set.Icc l b) := by
    apply continuousOn_tsum (fun i => by unfold qq; fun_prop) hg hbound
  have hs (r : ℝ) (hr : r ∈ Set.Icc l b) : Summable (qq r) :=
    hg.of_norm_bounded (fun j => hbound j r hr)
  have htail : (∑' j : ℕ, qq l (j+96)) ≤ (2/1000000000000 : ℝ) := by
    have hlg := hs l ⟨le_rfl, hlb⟩
    have hg' := hg.mul_right ((0.742:ℝ)^96)
    have hle := ((summable_nat_add_iff 96).2 hlg).tsum_le_tsum (g := fun j => (0.742:ℝ)^j * (0.742:ℝ)^96)
      (fun j => by rw [← pow_add]; exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hbound (j+96) l ⟨le_rfl,hlb⟩)) hg'
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
    exact hle.trans (by norm_num)
  have hL : F l ≤ 2 := by
    change (∑' j, qq l j) ≤ 2
    rw [← (hs l ⟨le_rfl,hlb⟩).sum_add_tsum_nat_add 96]
    exact (add_lt_add_of_lt_of_le cast_lo htail).le.trans (by norm_num)
  have hB : 2 ≤ F b :=
    cast_hi.le.trans ((hs b ⟨hlb,le_rfl⟩).sum_le_tsum _ (fun j _ => by unfold qq; positivity))
  obtain ⟨r, hr, hFr⟩ := intermediate_value_Icc hlb hc (show (2:ℝ) ∈ Set.Icc (F l) (F b) from ⟨hL,hB⟩)
  exact ⟨r, hr.1, hr.2, hFr ▸ (hs r hr).hasSum⟩

-- Terms involving at least two copies of the same part form the perturbation.
noncomputable def ker (r : ℝ) (n j k : ℕ) : ℝ :=
  if 0 < j ∧ (k+2)*j ≤ n then (pc (n-(k+2)*j) : ℝ)*r^(n-j) else 0

lemma ker_pos {r : ℝ} (hr : 0 ≤ r) (n j k : ℕ) : 0 ≤ ker r n j k := by
  unfold ker
  split_ifs <;> positivity

lemma ker_bound {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (ht1 : t < 1) (ht2 : t^2 = 2*r) (n j k : ℕ) :
    ker r n j k ≤ t^n := by
  unfold ker
  split_ifs with h
  · have h1 := Nat.mul_le_mul_right j (show 2 ≤ k+2 by omega)
    have h2 : n-(k+2)*j ≤ n-j := by omega
    calc
      _ ≤ (2:ℝ)^(n-j)*r^(n-j) := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
        exact_mod_cast (pc_comp _).trans (Nat.pow_le_pow_right (by decide) h2)
      _ = t^(2*(n-j)) := by rw [← mul_pow, ← ht2, pow_mul]
      _ ≤ t^n := pow_le_pow_of_le_one ht ht1.le (by omega)
  · positivity

noncomputable def pert (r : ℝ) (u : ℕ → ℝ) (n : ℕ) :=
  (if n = 1 then r else 0) + ∑ j ∈ range n, u j * ∑ k ∈ range (n-1), ker r n j k

lemma pert_pos {r : ℝ} (hr : 0 ≤ r) {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (n : ℕ) : 0 ≤ pert r u n := by
  unfold pert
  apply add_nonneg (by split_ifs <;> positivity)
  exact sum_nonneg fun j _ => mul_nonneg (hu j) (sum_nonneg fun k _ => ker_pos hr _ _ _)

lemma pert_bound {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (ht1 : t < 1) (ht2 : t^2 = 2*r)
    {u : ℕ → ℝ} (n : ℕ) (M : ℝ) (hM : 1 ≤ M) (hu : ∀ j < n, u j ≤ M) :
    pert r u n ≤ ((n:ℝ)^2*t^n) * M := by
  obtain rfl | n := n
  · simp [pert]
  obtain rfl | n := n
  · simp [pert]
    have h : r ≤ t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1.le)]
    exact h.trans (le_mul_of_one_le_right ht hM)
  have hM0 : 0 ≤ M := by linarith
  change (if n+2 = 1 then r else 0) + (∑ j ∈ range (n+2), u j * ∑ k ∈ range (n+2-1), ker r (n+2) j k) ≤ _
  rw [if_neg (by omega), zero_add]
  calc
    _ ≤ ∑ j ∈ range (n+2), M * ∑ k ∈ range (n+2-1), t^(n+2) := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul (hu j (mem_range.mp hj)) (sum_le_sum fun k _ => ker_bound hr ht ht1 ht2 _ _ _) (sum_nonneg fun k _ => ker_pos hr _ _ _) hM0
    _ = (↑(n+2) : ℝ) * (M * ((↑(n+2-1) : ℝ) * t^(n+2))) := by simp [sum_const, nsmul_eq_mul]
    _ ≤ (↑(n+2) : ℝ) * (M * ((↑(n+2) : ℝ) * t^(n+2))) := by
      have h : (↑(n+2-1) : ℝ) ≤ (↑(n+2) : ℝ) := by exact_mod_cast Nat.sub_le (n+2) 1
      gcongr
    _ = _ := by push_cast; ring

lemma geomB {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) : Summable (fun n : ℕ => (n : ℝ)^2 * t^n) := by
  have hh := summable_norm_pow_mul_geometric_of_norm_lt_one 2 (r := t) (by simpa [Real.norm_of_nonneg ht] using ht1)
  convert hh using 1
  funext n
  exact (Real.norm_of_nonneg (by positivity)).symm

lemma normalized (r : ℝ) (n : ℕ) :
    (a n : ℝ) * r^n = pert r (fun n => (a n : ℝ)*r^n) n +
      ∑ j ∈ range n, qq r (n-j) * ((a j : ℝ)*r^j) := by
  obtain rfl | n := n
  · simp [pert]
  obtain rfl | n := n
  · simp [pert]
  have hn : 1 < n+2 := by omega
  conv_lhs => rw [aRec hn]
  push_cast
  rw [sum_mul]
  unfold pert
  rw [if_neg (by omega), zero_add, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  obtain rfl | hj0 := Nat.eq_zero_or_pos j
  · simp
  have hp : r^(n+2) = r^j * r^(n+2-j) := by rw [← pow_add, show j+(n+2-j) = n+2 by omega]
  rw [hp, sum_range_succ']
  simp only [zero_add, one_mul, if_pos (Nat.le_of_lt hj'), qq]
  change ((a j : ℝ) * ((∑ k ∈ range (n+1), if (k+2)*j ≤ n+2 then (pc (n+2-(k+2)*j) : ℝ) else 0) + (pc (n+2-j) : ℝ))) * (r^j*r^(n+2-j)) = _
  have hker : (∑ k ∈ range (n+2-1), ker r (n+2) j k) =
      (∑ k ∈ range (n+1), if (k+2)*j ≤ n+2 then (pc (n+2-(k+2)*j) : ℝ) else 0) * r^(n+2-j) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro k _
    by_cases h : (k+2)*j ≤ n+2 <;> simp [ker, hj0, h]
  rw [hker]
  ring

lemma tails (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n) (hq0 : q 0 = 1) (hs : HasSum q 2)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (hb : ∀ n, q n ≤ t^n) :
    ∃ T : ℕ → ℝ, T 0 = 1 ∧ (∀ k, T (k+1) = T k - q (k+1)) ∧
      (∀ n, 0 ≤ T n) ∧ Summable T ∧ HasSum (fun j => q (j+1)) 1 := by
  let T := fun n : ℕ => ∑' j : ℕ, q (j+(n+1))
  have hqs (n : ℕ) : Summable (fun j : ℕ => q (j+n)) := (summable_nat_add_iff n).2 hs.summable
  have hTn (n : ℕ) : 0 ≤ T n := tsum_nonneg fun _ => hq _
  have hT0 : T 0 = 1 := by
    have hh := hs.summable.tsum_eq_zero_add
    rw [hs.tsum_eq, hq0] at hh
    change 2 = 1 + T 0 at hh
    linarith
  refine ⟨T, hT0, ?_, hTn, ?_, hT0 ▸ (hqs 1).hasSum⟩
  · intro n
    have hh := (hqs (n+1)).tsum_eq_zero_add
    have hh' : T n = q (n+1) + T (n+1) := by
      simpa only [T, zero_add, show ∀ j : ℕ, j+1+(n+1) = j+(n+1+1) by intro j; omega] using hh
    linarith
  · have hg := summable_geometric_of_lt_one ht ht1
    refine ((hg.mul_left t).mul_right (∑' j : ℕ, t^j)).of_nonneg_of_le hTn ?_
    intro n
    calc
      T n ≤ ∑' j : ℕ, t^j * t^(n+1) := (hqs (n+1)).tsum_le_tsum (fun j => by rw [← pow_add]; exact hb _) (hg.mul_right _)
      _ = (t * t^n) * (∑' j : ℕ, t^j) := by rw [tsum_mul_right, pow_succ, mul_comm t (t^n), mul_comm]

lemma q_cut (q : ℕ → ℝ) (hq : ∀ j, 0 ≤ q j) (qs : HasSum (fun j => q (j+1)) 1) (n : ℕ) :
    (∑ j ∈ range n, q (n-j)) ≤ 1 := by
  have h : (∑ j ∈ range n, q (n-j)) = ∑ j ∈ range n, q (j+1) := by
    obtain rfl | n := n
    · simp
    rw [← sum_range_reflect (fun j => q (j+1)) (n+1)]
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at hj
    congr 1
    omega
  rw [h, ← qs.tsum_eq]
  exact qs.summable.sum_le_tsum _ (fun i _ => hq _)

lemma generic_bdd (u E B q : ℕ → ℝ)
    (hB : ∀ n, 0 ≤ B n) (hBs : Summable B) (hq : ∀ n, 0 ≤ q n)
    (hqs : HasSum (fun j => q (j+1)) 1)
    (huRec : ∀ n, u n = E n + ∑ j ∈ range n, q (n-j) * u j)
    (hE : ∀ n M, 1 ≤ M → (∀ j < n, u j ≤ M) → E n ≤ B n * M) :
    ∃ M : ℝ, 1 ≤ M ∧ (∀ n, u n ≤ M) ∧ (∀ n, E n ≤ B n * M) := by
  have h (n : ℕ) : u n ≤ Real.exp (∑ j ∈ range (n+1), B j) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      let M := Real.exp (∑ j ∈ range n, B j)
      have h1 : 1 ≤ M := Real.one_le_exp_iff.mpr (sum_nonneg fun j _ => hB j)
      have hb (j : ℕ) (hj : j < n) : u j ≤ M := by
        refine (ih j hj).trans (Real.exp_le_exp.mpr ?_)
        exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun k _ _ => hB k)
      have hqle : (∑ j ∈ range n, q (n-j) * u j) ≤ M := calc
        _ ≤ ∑ j ∈ range n, q (n-j) * M := sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hb j (mem_range.mp hj)) (hq _))
        _ = (∑ j ∈ range n, q (n-j)) * M := by rw [sum_mul]
        _ ≤ 1 * M := mul_le_mul_of_nonneg_right (q_cut q hq hqs n) (by linarith)
        _ = M := one_mul _
      calc
        u n ≤ (1+B n)*M := by rw [huRec n]; linarith [hE n M h1 hb]
        _ ≤ Real.exp (∑ j ∈ range (n+1), B j) := by
          rw [sum_range_succ, Real.exp_add, mul_comm]
          exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (B n)]) (Real.exp_nonneg _)
  let M := Real.exp (∑' j, B j)
  have h1 : 1 ≤ M := Real.one_le_exp_iff.mpr (tsum_nonneg hB)
  have hl n : u n ≤ M := (h n).trans (Real.exp_le_exp.mpr (hBs.sum_le_tsum _ (fun k _ => hB k)))
  exact ⟨M, h1, hl, fun n => hE n M h1 (fun j _ => hl j)⟩

noncomputable def cv (T u : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range (n+1), T (n-j) * u j

lemma cv_step (T u q : ℕ → ℝ) (hT : T 0 = 1) (h : ∀ k, T (k+1) = T k - q (k+1)) (n : ℕ) :
    cv T u (n+1) = cv T u n + u (n+1) - ∑ j ∈ range (n+1), q (n+1-j) * u j := by
  unfold cv
  rw [sum_range_succ]
  simp only [Nat.sub_self, hT, one_mul]
  have he : (∑ j ∈ range (n+1), T (n+1-j) * u j) =
      ∑ j ∈ range (n+1), (T (n-j) * u j - q (n+1-j) * u j) := by
    apply sum_congr rfl
    intro j hj
    have hh : n+1-j = (n-j)+1 := by simp only [mem_range] at hj; omega
    rw [hh, h, sub_mul]
  rw [he, sum_sub_distrib]
  ring

lemma cv_limit (T u q E : ℕ → ℝ) (hT0 : T 0 = 1) (hT : ∀ k, T (k+1) = T k - q (k+1))
    (u0 : u 0 = 0) (E0 : E 0 = 0) (hs : Summable E)
    (hRec : ∀ n, u n = E n + ∑ j ∈ range n, q (n-j) * u j) :
    Tendsto (cv T u) atTop (𝓝 (∑' j, E j)) := by
  have he (n : ℕ) : cv T u n = ∑ j ∈ range (n+1), E j := by
    induction n with
    | zero => simp [cv, u0, E0]
    | succ n ih =>
      rw [cv_step T u q hT0 hT, ih, sum_range_succ E (n+1), hRec (n+1)]
      ring
  exact (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr (fun n => (he n).symm)

-- The squared convolution controls the squared increments of the sequence.
lemma generic_energy (u E q T : ℕ → ℝ) (u0 : u 0 = 0) (hu : ∀ n, 0 ≤ u n)
    (hq : ∀ n, 0 ≤ q n) (hq1 : 0 < q 1) (hqsum : ∀ n, (∑ j ∈ range n, q (n-j)) ≤ 1)
    (huRec : ∀ n, u n = E n + ∑ j ∈ range n, q (n-j) * u j)
    (hEn : ∀ n, 0 ≤ E n) (hEs : Summable E) {M : ℝ} (hM : ∀ n, u n ≤ M)
    (hT : T 0 = 1) (hTs : ∀ k, T (k+1) = T k - q (k+1)) (hTn : ∀ n, 0 ≤ T n) :
    Tendsto (fun n => u (n+1) - u n) atTop (𝓝 0) := by
  let W := cv T (fun j => (u j)^2)
  let D := fun n => q 1 * (u (n+1) - u n)^2
  have hW (n : ℕ) : 0 ≤ W n := sum_nonneg fun j _ => mul_nonneg (hTn _) (sq_nonneg _)
  have hstep (n : ℕ) : W (n+1) + D n ≤ W n + 2*M*E (n+1) := by
    let x := u (n+1)
    let S := range (n+1)
    let w := fun j => q (n+1-j)
    have hD : D n ≤ ∑ j ∈ S, w j * (u j - x)^2 := by
      have h := single_le_sum (s := S) (f := fun j => w j * (u j - x)^2)
        (fun j _ => mul_nonneg (hq _) (sq_nonneg _)) (a := n) (by simp [S])
      change q (n+1-n) * (u n - u (n+1))^2 ≤ _ at h
      rw [show n+1-n = 1 by omega] at h
      unfold D
      rw [show (u (n+1) - u n)^2 = (u n - u (n+1))^2 by ring]
      exact h
    have he : (∑ j ∈ S, w j * (u j - x)^2) =
        (∑ j ∈ S, w j * (u j)^2) - 2*x*(∑ j ∈ S, w j * u j) + x^2*(∑ j ∈ S, w j) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring
    have hw : x^2 * (∑ j ∈ S, w j) ≤ x^2 * 1 := mul_le_mul_of_nonneg_left (hqsum _) (sq_nonneg _)
    have hxe : x * E (n+1) ≤ M * E (n+1) := mul_le_mul_of_nonneg_right (hM _) (hEn _)
    have hr : x = E (n+1) + ∑ j ∈ S, w j * u j := huRec _
    change cv T (fun j => u j^2) (n+1) + D n ≤ _
    rw [cv_step _ _ q hT hTs]
    change W n + x^2 - (∑ j ∈ S, w j * (u j)^2) + D n ≤ _
    rw [he, show (∑ j ∈ S, w j * u j) = x - E (n+1) by linarith only [hr]] at hD
    linarith only [hD, hw, hxe]
  have hb (n : ℕ) : W n + (∑ j ∈ range n, D j) ≤ 2*M*(∑ j ∈ range n, E (j+1)) := by
    induction n with
    | zero => simp [W, cv, u0]
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      linarith only [ih, hstep n]
  have hs : Summable (fun j => E (j+1)) := (summable_nat_add_iff 1).mpr hEs
  have hd : Summable D := by
    apply summable_of_sum_range_le (c := 2*M*(∑' j, E (j+1))) (fun n => mul_nonneg hq1.le (sq_nonneg _))
    intro n
    have hM0 : 0 ≤ M := (hu 0).trans (hM 0)
    have h := mul_le_mul_of_nonneg_left (hs.sum_le_tsum (range n) (fun j _ => hEn _)) (show 0 ≤ 2*M by positivity)
    linarith only [hb n, hW n, h]
  have ht := hd.tendsto_atTop_zero
  have hsquared : Tendsto (fun n => (u (n+1) - u n)^2) atTop (𝓝 0) := by
    have hh := ht.const_mul ((q 1)⁻¹)
    simpa [D, ← mul_assoc, hq1.ne'] using hh
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsquared
  have habs : Tendsto (fun n => ‖u (n+1) - u n‖) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr habs

lemma generic_limit (u T : ℕ → ℝ) {M L : ℝ} (hM : 0 ≤ M) (hu : ∀ n, 0 ≤ u n) (hub : ∀ n, u n ≤ M)
    (hTn : ∀ n, 0 ≤ T n) (hT : T 0 = 1) (hTs : Summable T)
    (hd : Tendsto (fun n => u (n+1) - u n) atTop (𝓝 0))
    (hc : Tendsto (cv T u) atTop (𝓝 L)) : Tendsto u atTop (𝓝 (L / ∑' j, T j)) := by
  have shift (k : ℕ) : Tendsto (fun n : ℕ => n-k) atTop atTop := by
    exact tendsto_atTop_atTop.mpr (fun b => ⟨b+k, fun n hn => by omega⟩)
  have hdiff (k : ℕ) : Tendsto (fun n => u (n-k) - u n) atTop (𝓝 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := ih.sub (hd.comp (shift (k+1)))
      rw [sub_zero] at hh
      apply hh.congr'
      filter_upwards [eventually_ge_atTop (k+1)] with n hn
      change u (n-k) - u n - (u (n-(k+1)+1) - u (n-(k+1))) = _
      rw [show n-(k+1)+1 = n-k by omega]
      ring
  let v := fun (n k : ℕ) => if k ≤ n then u (n-k) else 0
  have hv (n k : ℕ) : 0 ≤ v n k ∧ v n k ≤ M := by
    dsimp [v]
    split_ifs <;> simp [hu, hub, hM]
  have ht : Tendsto (fun n => ∑' k, T k * (v n k - u n)) atTop (𝓝 0) := by
    have hlim (k : ℕ) : Tendsto (fun n => T k * (v n k - u n)) atTop (𝓝 (0:ℝ)) := by
      have ht' := (hdiff k).const_mul (T k)
      rw [mul_zero] at ht'
      apply ht'.congr'
      filter_upwards [eventually_ge_atTop k] with n hn
      simp [v, hn]
    have ht' := tendsto_tsum_of_dominated_convergence (hTs.mul_left (2*M)) hlim (Eventually.of_forall (fun n k => show ‖T k * (v n k - u n)‖ ≤ (2*M)*T k from by
      rw [norm_mul, Real.norm_of_nonneg (hTn k), Real.norm_eq_abs]
      rw [mul_comm (2*M)]
      apply mul_le_mul_of_nonneg_left _ (hTn k)
      exact abs_le.mpr ⟨by linarith [(hv n k).1, hub n], by linarith [(hv n k).2, hu n]⟩))
    simpa using ht'
  have hz (n : ℕ) : (∑' k, T k * (v n k - u n)) = cv T u n - (∑' k, T k) * u n := by
    simp_rw [mul_sub]
    have hvz (k : ℕ) (hk : k ∉ range (n+1)) : T k * v n k = 0 := by
      have h : ¬ k ≤ n := by simp only [mem_range] at hk; omega
      simp [v, h]
    have hvs : Summable (fun k => T k * v n k) := summable_of_ne_finset_zero hvz
    rw [hvs.tsum_sub (hTs.mul_right _), tsum_mul_right, tsum_eq_sum hvz]
    unfold cv
    rw [← sum_range_reflect (fun j => T (n-j) * u j) (n+1)]
    congr 1
    apply sum_congr rfl
    intro j hj
    have h : j ≤ n := by simp only [mem_range] at hj; omega
    simp [v, h, show n-(n-j) = j by omega]
  simp_rw [hz] at ht
  have hh := hc.sub ht
  have hh' : Tendsto (fun n => (∑' k, T k) * u n) atTop (𝓝 L) := by
    rw [sub_zero] at hh
    exact hh.congr (fun n => by ring)
  have hp : 0 < (∑' k, T k) := by
    have h := hTs.le_tsum 0 (fun k _ => hTn k)
    rw [hT] at h
    linarith
  have hf := hh'.const_mul ((∑' k, T k)⁻¹)
  simpa [← mul_assoc, hp.ne', div_eq_inv_mul] using hf

lemma exp_lo : Real.exp (-0.992632732) < 0.370599715800 := by
  have h := (abs_le.mp (Real.exp_bound (x := -0.992632732) (by norm_num) (n := 17) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_hi : (0.370599716000 : ℝ) < Real.exp (-0.992632731) := by
  have h := (abs_le.mp (Real.exp_bound (x := -0.992632731) (by norm_num) (n := 17) (by decide))).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma ratio_end (r : ℝ) (hlo : 0.370599715800 ≤ r) (hhi : r ≤ 0.370599716000)
    {L : ℝ} (hL : 0 < L) (hl : Tendsto (fun n => (a n : ℝ)*r^n) atTop (𝓝 L)) :
    ∃ k : ℝ, 0.992632731 ≤ k ∧ k < 0.992632732 ∧
    Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) atTop (𝓝 (Real.exp k)) := by
  have hr : 0 < r := lt_of_lt_of_le (by norm_num) hlo
  refine ⟨-Real.log r, ?_, ?_, ?_⟩
  · have h : Real.log r < -0.992632731 := Real.exp_lt_exp.mp (by rw [Real.exp_log hr]; exact hhi.trans_lt exp_hi)
    linarith
  · have h : -0.992632732 < Real.log r := Real.exp_lt_exp.mp (by rw [Real.exp_log hr]; exact exp_lo.trans_le hlo)
    linarith
  have h1 := hl.comp (tendsto_add_atTop_nat 1)
  have hv := (h1.div hl hL.ne').const_mul r⁻¹
  rw [div_self hL.ne', mul_one] at hv
  rw [Real.exp_neg, Real.exp_log hr]
  apply hv.congr
  intro n
  change r⁻¹ * ((a (n+1) : ℝ) * r^(n+1) / ((a n : ℝ) * r^n)) = (a (n+1) : ℝ) / (a n : ℝ)
  rw [pow_succ, mul_div_mul_comm]
  have hpow : r^n ≠ 0 := pow_ne_zero _ hr.ne'
  have hh : r^n * r / r^n = r := by rw [mul_comm, mul_div_cancel_right₀ _ hpow]
  rw [hh, mul_comm _ r, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

end OMA.S_oeis_a214948

open OMA.S_oeis_a214948 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a214948.main := by
  obtain ⟨r, hlo, hhi, hs⟩ := findRoot
  have hr : 0 < r := lt_of_lt_of_le (by norm_num) hlo
  have hr1 : r < 1/2 := hhi.trans_lt (by norm_num)
  let q := qq r
  let u := fun n : ℕ => (a n : ℝ)*r^n
  let E := pert r u
  let t := Real.sqrt (2*r)
  let B := fun n : ℕ => (n:ℝ)^2*t^n
  have hq n : 0 ≤ q n := by dsimp [q, qq]; positivity
  have hq0 : q 0 = 1 := by simp [q, qq]
  have hq1 : 0 < q 1 := by simpa [q, qq] using hr
  have hu n : 0 ≤ u n := by dsimp [u]; positivity
  have u0 : u 0 = 0 := by simp [u]
  have E0 : E 0 = 0 := by simp [E, pert]
  have E1 : E 1 = r := by simp [E, pert]
  have hEn := pert_pos hr.le hu
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = 2*r := Real.sq_sqrt (by positivity)
  have ht1 : t < 1 := by
    change Real.sqrt (2*r) < 1
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]
    linarith
  have hrec : ∀ n, u n = E n + ∑ j ∈ range n, q (n-j) * u j := normalized r
  obtain ⟨T, hT0, hT, hTn, hTs, hqs⟩ := tails q hq hq0 hs (by positivity) (by linarith) (pc_bound hr.le)
  obtain ⟨M, hM, hub, hEb⟩ := generic_bdd u E B q (fun n => by dsimp [B]; positivity) (geomB ht ht1) hq hqs hrec (fun n M hM h => pert_bound hr.le ht ht1 ht2 n M hM h)
  have hEs : Summable E := ((geomB ht ht1).mul_right M).of_nonneg_of_le hEn hEb
  have hc := cv_limit T u q E hT0 hT u0 E0 hEs hrec
  have hd := generic_energy u E q T u0 hu hq hq1 (q_cut q hq hqs) hrec hEn hEs hub hT0 hT hTn
  let L := (∑' j, E j) / (∑' j, T j)
  have hl : Tendsto u atTop (𝓝 L) := generic_limit u T (by linarith) hu hub hTn hT0 hTs hd hc
  have hL : 0 < L := by
    have he := hEs.le_tsum 1 (fun j _ => hEn j)
    have hT' := hTs.le_tsum 0 (fun j _ => hTn j)
    rw [E1] at he
    rw [hT0] at hT'
    exact div_pos (hr.trans_le he) (by linarith)
  exact ratio_end r hlo hhi hL hl