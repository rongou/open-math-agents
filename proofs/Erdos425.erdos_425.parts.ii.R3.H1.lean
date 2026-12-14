import OMAReductions.R_Erdos425_erdos_425_parts_ii_R3

namespace OMA.Erdos425R3H1

private theorem prime_mul_ne {p q x y b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpb : b < p) (hy1 : 1 ≤ y) (hyb : y ≤ b) : p * x ≠ q * y := by
  intro h
  have hdvd : p ∣ q * y := ⟨x, h.symm⟩
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hd | hd
  · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  · have := Nat.le_of_dvd (by omega) hd
    omega

private theorem no_square {A : Finset ℕ} (hA : Erdos425.RProductsDistinct 2 A)
    {p q x y b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpb : b < p)
    (hx1 : 1 ≤ x) (hxb : x ≤ b) (hy1 : 1 ≤ y) (hyb : y ≤ b) (hxy : x ≠ y)
    (hpx : p * x ∈ A) (hpy : p * y ∈ A) (hqx : q * x ∈ A) (hqy : q * y ∈ A) : False := by
  classical
  have h1 : p * x ≠ q * y := prime_mul_ne hp hq hpq hpb hy1 hyb
  have h2 : p * y ≠ q * x := prime_mul_ne hp hq hpq hpb hx1 hxb
  have hS : ({p * x, q * y} : Finset ℕ) ⊆ A := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hpx
    · rw [Finset.mem_singleton.mp hz]
      exact hqy
  have hT : ({p * y, q * x} : Finset ℕ) ⊆ A := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hpy
    · rw [Finset.mem_singleton.mp hz]
      exact hqx
  have hprod : ({p * x, q * y} : Finset ℕ).prod id = ({p * y, q * x} : Finset ℕ).prod id := by
    rw [Finset.prod_pair h1, Finset.prod_pair h2]
    simp only [id]
    ring
  have heq := hA hS hT (Finset.card_pair h1) (Finset.card_pair h2) hprod
  have hmem : p * x ∈ ({p * y, q * x} : Finset ℕ) := by
    rw [← heq]
    exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hmem with h | h
  · exact hxy (Nat.eq_of_mul_eq_mul_left hp.pos h)
  · exact hpq (Nat.eq_of_mul_eq_mul_right (by omega) (Finset.mem_singleton.mp h))

private theorem le_one_add_choose (d : ℕ) : d ≤ 1 + d.choose 2 := by
  rcases Nat.lt_or_ge d 2 with h | h
  · omega
  · have h1 : d - 1 ≤ d.choose 2 := by
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
      calc (d - 1) * 2 ≤ (d - 1) * d := Nat.mul_le_mul_left _ h
        _ = d * (d - 1) := Nat.mul_comm _ _
    omega

end OMA.Erdos425R3H1

open OMA.Erdos425R3H1 in
theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_ii_R3.H1 := by
  classical
  intro A P b hP hA
  let N : ℕ → Finset ℕ := fun p => (Finset.Icc 1 b).filter (fun x => p * x ∈ A)
  have hmemN {p x : ℕ} (h : x ∈ N p) : 1 ≤ x ∧ x ≤ b ∧ p * x ∈ A := by
    have h' := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_Icc.mp h'.1).1, (Finset.mem_Icc.mp h'.1).2, h'.2⟩
  have hdisj : (P : Set ℕ).PairwiseDisjoint (fun p => (N p).powersetCard 2) := by
    intro p hp q hq hpq
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSp hSq
    obtain ⟨hSp, hcard⟩ := Finset.mem_powersetCard.mp hSp
    obtain ⟨hSq, -⟩ := Finset.mem_powersetCard.mp hSq
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    have hxS : x ∈ ({x, y} : Finset ℕ) := Finset.mem_insert_self _ _
    have hyS : y ∈ ({x, y} : Finset ℕ) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    obtain ⟨hx1, hxb, hpx⟩ := hmemN (hSp hxS)
    obtain ⟨-, -, hqx⟩ := hmemN (hSq hxS)
    obtain ⟨hy1, hyb, hpy⟩ := hmemN (hSp hyS)
    obtain ⟨-, -, hqy⟩ := hmemN (hSq hyS)
    exact no_square hA (hP p hp).1 (hP q hq).1 hpq (hP p hp).2
      hx1 hxb hy1 hyb hxy hpx hpy hqx hqy
  have hpairs : ∑ p ∈ P, (N p).card.choose 2 ≤ b.choose 2 := by
    calc ∑ p ∈ P, (N p).card.choose 2
        = ∑ p ∈ P, ((N p).powersetCard 2).card := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_powersetCard]
      _ = (P.biUnion fun p => (N p).powersetCard 2).card := (Finset.card_biUnion hdisj).symm
      _ ≤ ((Finset.Icc 1 b).powersetCard 2).card := by
          refine Finset.card_le_card ?_
          refine Finset.biUnion_subset.mpr fun p _ => ?_
          exact Finset.powersetCard_mono (Finset.filter_subset _ _)
      _ = b.choose 2 := by
          rw [Finset.card_powersetCard, Nat.card_Icc]
          simp
  calc (P.biUnion fun p => ((N p).image fun x => p * x)).card
      ≤ ∑ p ∈ P, ((N p).image fun x => p * x).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ P, (N p).card := Finset.sum_le_sum fun p _ => Finset.card_image_le
    _ ≤ ∑ p ∈ P, (1 + (N p).card.choose 2) :=
        Finset.sum_le_sum fun p _ => le_one_add_choose _
    _ = P.card + ∑ p ∈ P, (N p).card.choose 2 := by
        rw [Finset.sum_add_distrib]
        simp
    _ ≤ P.card + b.choose 2 := Nat.add_le_add_left hpairs _
