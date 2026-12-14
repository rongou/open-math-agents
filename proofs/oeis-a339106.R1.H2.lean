import OMAReductions.R_oeis_a339106_R1
import Mathlib
import Mathlib.Order.Interval.Finset.Nat

-- The row sum of T(n, k) = sigma(n - k + 1) * p(k - 1) equals the sum of all
-- parts of all partitions of n. Both sides are sum_m sigma(m) * p(n - m).
-- Credit: @Deldor14

open Nat.Partition

lemma filter_add_replicate (s : Multiset ℕ) (a : ℕ) :
    s = s.filter (· ≠ a) + Multiset.replicate (s.count a) a := by
  refine Multiset.ext.mpr ?_
  intro b
  rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
  by_cases h : b = a
  · subst h
    simp
  · simp [h, Ne.symm h]

lemma replicate_sum (j a : ℕ) : (Multiset.replicate j a).sum = j * a := by
  rw [show Multiset.replicate j a = (List.replicate j a : Multiset ℕ) from
    (Multiset.coe_replicate j a).symm, Multiset.sum_coe, List.sum_replicate, Nat.nsmul_eq_mul]

lemma count_mul_le {n : ℕ} (P : n.Partition) (a : ℕ) :
    P.parts.count a * a ≤ n := by
  have hdec := filter_add_replicate P.parts a
  have hsum := congrArg Multiset.sum hdec
  rw [P.parts_sum, Multiset.sum_add, replicate_sum] at hsum
  have : P.parts.count a * a ≤
      (P.parts.filter (· ≠ a)).sum + P.parts.count a * a := Nat.le_add_left _ _
  rwa [← hsum] at this

def droppedParts {n a j : ℕ} (P : {P : n.Partition // j ≤ P.parts.count a}) : Multiset ℕ :=
  let s := P.1.parts
  s.filter (· ≠ a) + Multiset.replicate (s.count a - j) a

def addedParts {n a j : ℕ} (Q : (n - j * a).Partition) : Multiset ℕ :=
  Q.parts + Multiset.replicate j a

def dropCopies {n a j : ℕ} (ha : 0 < a) (hja : j * a ≤ n) :
    {P : n.Partition // j ≤ P.parts.count a} ≃ (n - j * a).Partition where
  toFun P :=
    let s := P.1.parts
    let rest := droppedParts P
    { parts := rest
      parts_pos := by
        intro i hi
        rcases Multiset.mem_add.mp hi with hi | hi
        · exact P.1.parts_pos (Multiset.mem_of_mem_filter hi)
        · rw [Multiset.eq_of_mem_replicate hi]
          exact ha
      parts_sum := by
        have hdec := filter_add_replicate s a
        have hsplit := congrArg Multiset.sum hdec
        rw [P.1.parts_sum, Multiset.sum_add, replicate_sum] at hsplit
        dsimp only [rest]
        unfold droppedParts
        rw [Multiset.sum_add, replicate_sum]
        have hsplit' : n = (s.filter (· ≠ a)).sum + s.count a * a := hsplit
        have hcount : j ≤ s.count a := P.2
        have hclosed :
            (s.filter (· ≠ a)).sum + (s.count a - j) * a + j * a = n := by
          calc
            (s.filter (· ≠ a)).sum + (s.count a - j) * a + j * a
                = (s.filter (· ≠ a)).sum + ((s.count a - j) + j) * a := by
                  rw [Nat.add_assoc, Nat.add_mul]
            _ = (s.filter (· ≠ a)).sum + s.count a * a := by
                  rw [Nat.sub_add_cancel hcount]
            _ = n := hsplit'.symm
        calc
          (s.filter (· ≠ a)).sum + (s.count a - j) * a
              = ((s.filter (· ≠ a)).sum + (s.count a - j) * a + j * a) - j * a := by
                exact (Nat.add_sub_cancel _ _).symm
          _ = n - j * a := by rw [hclosed] }
  invFun Q :=
    ⟨{ parts := addedParts Q
       parts_pos := by
         intro i hi
         rcases Multiset.mem_add.mp hi with hi | hi
         · exact Q.parts_pos hi
         · rw [Multiset.eq_of_mem_replicate hi]
           exact ha
       parts_sum := by
         unfold addedParts
         rw [Multiset.sum_add, Q.parts_sum, replicate_sum]
         omega },
     by
      change j ≤ (addedParts Q).count a
      unfold addedParts
      rw [Multiset.count_add, Multiset.count_replicate]
      simp⟩
  left_inv P := by
    apply Subtype.ext
    apply Nat.Partition.ext
    let s := P.1.parts
    have hcount : j ≤ s.count a := P.2
    have hadd : Multiset.replicate (s.count a - j) a + Multiset.replicate j a =
        Multiset.replicate (s.count a) a := by
      rw [← Multiset.replicate_add]
      congr 1
      omega
    change droppedParts P + Multiset.replicate j a = s
    change (s.filter (· ≠ a) + Multiset.replicate (s.count a - j) a) + Multiset.replicate j a = s
    rw [Multiset.add_assoc, hadd]
    exact (filter_add_replicate s a).symm
  right_inv Q := by
    apply Nat.Partition.ext
    change droppedParts ⟨⟨addedParts Q, _, _⟩, _⟩ = Q.parts
    change (addedParts Q).filter (· ≠ a) + Multiset.replicate ((addedParts Q).count a - j) a = Q.parts
    have hparts : addedParts Q = Q.parts + Multiset.replicate j a := rfl
    rw [hparts]
    have hfilter : (Q.parts + Multiset.replicate j a).filter (· ≠ a) = Q.parts.filter (· ≠ a) := by
      rw [Multiset.filter_add]
      have : (Multiset.replicate j a).filter (· ≠ a) = 0 := by
        refine Multiset.ext.mpr ?_
        intro b
        rw [Multiset.count_filter, Multiset.count_replicate, Multiset.count_zero]
        by_cases h : b = a
        · subst h
          simp
        · simp [h, Ne.symm h]
      rw [this, add_zero]
    have hcount : (Q.parts + Multiset.replicate j a).count a = Q.parts.count a + j := by
      rw [Multiset.count_add, Multiset.count_replicate]
      simp
    rw [hfilter, hcount]
    have : Multiset.replicate (Q.parts.count a + j - j) a = Multiset.replicate (Q.parts.count a) a := by
      congr 1
      omega
    rw [this]
    exact (filter_add_replicate Q.parts a).symm

lemma indicator_count {c M : ℕ} (h : c ≤ M) :
    c = ∑ j ∈ Finset.Icc 1 M, if j ≤ c then (1 : ℕ) else 0 := by
  have hsub : Finset.Icc 1 c ⊆ Finset.Icc 1 M := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨h1, h2.trans h⟩
  have hzero : ∀ j ∈ Finset.Icc 1 M, j ∉ Finset.Icc 1 c →
      (if j ≤ c then (1 : ℕ) else 0) = 0 := by
    intro j hj hnot
    have hgt : c < j := by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      have : ¬ j ≤ c := by
        intro hjc
        exact hnot (Finset.mem_Icc.mpr ⟨h1, hjc⟩)
      omega
    simp [show ¬ j ≤ c from hgt.not_ge]
  rw [← Finset.sum_subset hsub hzero]
  have hone : ∑ x ∈ Finset.Icc 1 c, (if x ≤ c then (1 : ℕ) else 0) = ∑ _ ∈ Finset.Icc 1 c, 1 := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    simp [Finset.mem_Icc.mp hx]
  rw [hone, Finset.sum_const]
  have hcard : (Finset.Icc 1 c).card = c := by
    simpa using (_root_.card_Icc 1 c)
  rw [hcard, Nat.nsmul_eq_mul]
  simp

lemma sum_count {n a : ℕ} (ha : 0 < a) :
    (∑ P : n.Partition, P.parts.count a) =
      ∑ j ∈ Finset.Icc 1 (n / a), Fintype.card ((n - j * a).Partition) := by
  have hbound : ∀ P : n.Partition, P.parts.count a ≤ n / a := by
    intro P
    exact (Nat.le_div_iff_mul_le ha).mpr (by simpa [Nat.mul_comm] using count_mul_le P a)
  conv_lhs =>
    arg 2
    ext P
    rw [indicator_count (hbound P)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hj' := Finset.mem_Icc.mp hj
  have hja : j * a ≤ n := by
    have hmul : j * a ≤ (n / a) * a := Nat.mul_le_mul_right _ hj'.2
    rw [Nat.mul_comm (n / a) a] at hmul
    exact hmul.trans (Nat.mul_div_le n a)
  classical
  have hcard : (∑ P : n.Partition, if j ≤ P.parts.count a then (1 : ℕ) else 0) =
      (Finset.univ.filter fun P : n.Partition => j ≤ P.parts.count a).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hcard, ← Fintype.card_subtype]
  exact Fintype.card_congr (dropCopies ha hja)

lemma parts_sum_eq_count {n : ℕ} (P : n.Partition) :
    P.parts.sum = ∑ a ∈ Finset.Icc 1 n, P.parts.count a * a := by
  classical
  have hsub : P.parts.toFinset ⊆ Finset.Icc 1 n := by
    intro a ha
    have hmem : a ∈ P.parts := Multiset.mem_toFinset.mp ha
    exact Finset.mem_Icc.mpr ⟨P.parts_pos hmem, le_of_mem_parts hmem⟩
  simpa [Nat.mul_comm] using (Finset.sum_multiset_count_of_subset P.parts (Finset.Icc 1 n) hsub)

lemma weighted (n : ℕ) :
    n * Fintype.card (n.Partition) =
      ∑ m ∈ Finset.Icc 1 n, (∑ d ∈ m.divisors, d) * Fintype.card ((n - m).Partition) := by
  classical
  have hparts : (∑ P : n.Partition, P.parts.sum) =
      ∑ a ∈ Finset.Icc 1 n, a * ∑ P : n.Partition, P.parts.count a := by
    simp_rw [parts_sum_eq_count]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro P _
    exact Nat.mul_comm _ _
  have hleft : (∑ P : n.Partition, P.parts.sum) = n * Fintype.card (n.Partition) := by
    simp_rw [Nat.Partition.parts_sum]
    rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm, Finset.card_univ]
  rw [← hleft, hparts]
  have hcount : ∀ a ∈ Finset.Icc 1 n,
      (∑ P : n.Partition, P.parts.count a) =
        ∑ j ∈ Finset.Icc 1 (n / a), Fintype.card ((n - j * a).Partition) := by
    intro a ha
    exact sum_count (Finset.mem_Icc.mp ha).1
  have hscaled : (∑ a ∈ Finset.Icc 1 n, a * ∑ P : n.Partition, P.parts.count a) =
      ∑ a ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (n / a),
        a * Fintype.card ((n - j * a).Partition) := by
    refine Finset.sum_congr rfl ?_
    intro a ha
    rw [hcount a ha, Finset.mul_sum]
  rw [hscaled]
  -- Reindex (a, j) with m = j * a and divisor a.
  let source := (Finset.Icc 1 n).sigma fun a => Finset.Icc 1 (n / a)
  let target := (Finset.Icc 1 n).sigma fun m => m.divisors
  have hsource : (∑ a ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (n / a),
      a * Fintype.card ((n - j * a).Partition)) = ∑ p ∈ source, p.1 * Fintype.card ((n - p.2 * p.1).Partition) := by
    simp [source, Finset.sum_sigma]
  rw [hsource]
  have htarget : (∑ m ∈ Finset.Icc 1 n, (∑ d ∈ m.divisors, d) * Fintype.card ((n - m).Partition)) =
      ∑ q ∈ target, q.2 * Fintype.card ((n - q.1).Partition) := by
    simp [target, Finset.sum_sigma, Finset.sum_mul]
  rw [htarget]
  refine Finset.sum_bij (fun p _ => ⟨p.2 * p.1, p.1⟩) ?_ ?_ ?_ ?_
  · intro ⟨a, j⟩ hp
    simp only [source, Finset.mem_sigma, Finset.mem_Icc] at hp
    have hja : j * a ≤ n := by
      have hmul : j * a ≤ (n / a) * a := Nat.mul_le_mul_right _ hp.2.2
      rw [Nat.mul_comm (n / a) a] at hmul
      exact hmul.trans (Nat.mul_div_le n a)
    have hm : j * a ∈ Finset.Icc 1 n := by
      refine Finset.mem_Icc.mpr ⟨?_, hja⟩
      have : 0 < j * a := Nat.mul_pos hp.2.1 hp.1.1
      omega
    have hd : a ∈ (j * a).divisors := by
      rw [Nat.mem_divisors]
      refine ⟨⟨j, by rw [Nat.mul_comm]⟩, Nat.mul_ne_zero (by omega) (by omega)⟩
    simp [target, Finset.mem_sigma, hm, hd]
  · intro p1 hp1 p2 hp2 h
    cases p1 with
    | mk a j =>
    cases p2 with
    | mk a' j' =>
    simp only [Sigma.mk.injEq] at h
    have ha : a = a' := eq_of_heq h.2
    subst ha
    have hj : j = j' := by
      have ha0 : 0 < a := by
        simp only [source, Finset.mem_sigma, Finset.mem_Icc] at hp1
        exact hp1.1.1
      exact Nat.mul_left_cancel ha0 (by simpa [Nat.mul_comm] using h.1)
    simp [hj]
  · intro ⟨m, d⟩ hq
    simp only [target, Finset.mem_sigma] at hq
    obtain ⟨hm, hd⟩ := hq
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hdiv : d ∣ m := hdvd
    refine ⟨⟨d, m / d⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hmq : m / d ∈ Finset.Icc 1 (n / d) := by
        refine Finset.mem_Icc.mpr ⟨Nat.one_le_div_iff hdpos |>.mpr ?_, ?_⟩
        · exact Nat.le_of_dvd (by omega) hdiv
        · exact Nat.div_le_div_right hmn
      have hdI : d ∈ Finset.Icc 1 n := by
        refine Finset.mem_Icc.mpr ⟨hdpos, ?_⟩
        exact (Nat.divisor_le hd).trans hmn
      exact ⟨hdI, hmq⟩
    · have hm' : (m / d) * d = m := Nat.div_mul_cancel hdiv
      simp [hm']
  · intro p _hp
    cases p with
    | mk a j =>
      rfl

lemma row_sum (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n,
        (∑ d ∈ (n - k + 1).divisors, d) * Fintype.card ((k - 1).Partition)) =
      ∑ P : n.Partition, P.parts.sum := by
  have hre : (∑ k ∈ Finset.Icc 1 n,
      (∑ d ∈ (n - k + 1).divisors, d) * Fintype.card ((k - 1).Partition)) =
      ∑ m ∈ Finset.Icc 1 n, (∑ d ∈ m.divisors, d) * Fintype.card ((n - m).Partition) := by
    refine Finset.sum_bij (fun k _ => n - k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · omega
      · omega
    · intro k1 hk1 k2 hk2 h
      obtain ⟨hk11, hk12⟩ := Finset.mem_Icc.mp hk1
      obtain ⟨hk21, hk22⟩ := Finset.mem_Icc.mp hk2
      omega
    · intro m hm
      obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
      refine ⟨n - m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      have hm : n - (n - k + 1) = k - 1 := by omega
      simp [hm]
  rw [hre, ← weighted]
  simp_rw [Nat.Partition.parts_sum]
  rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm, Finset.card_univ]

theorem OMA.solution : OMA.R_oeis_a339106_R1.H2 := by
  intro n hn
  simpa [OMA.S_oeis_a339106.T, OMA.S_oeis_a339106.p, OMA.S_oeis_a339106.sigma,
    OMA.S_oeis_a339106.a066186] using row_sum n hn
