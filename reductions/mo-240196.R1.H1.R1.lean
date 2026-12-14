import OMAReductions.R_mo_240196_R1

-- Credit: @Deldor14
namespace OMA.R_mo_240196_R1_H1_R1
open OMA.S_mo_240196
open Classical

private abbrev stage (t : ℕ) : Finset ℕ := step^[t] {1,2}
private abbrev fresh (t : ℕ) : Finset ℕ := stage (t+1) \ stage t
private abbrev pairs (s : Finset ℕ) (m : ℕ) := (s ×ˢ s).filter fun z => z.1 < z.2 ∧ z.1+z.2=m

private theorem next_stage (t : ℕ) : stage (t+1) = step (stage t) :=
  Function.iterate_succ_apply' _ _ _

private theorem grows (t : ℕ) : stage t ⊆ stage (t+1) := by
  rw [next_stage]
  exact Finset.subset_union_left

/-- At the next update, a newly entering sum has a single ordered pair of distinct summands. -/
private theorem unique_pair {t m : ℕ} (hm : m ∈ fresh (t+1)) :
    ∃ z, pairs (stage (t+1)) m = {z} := by
  obtain ⟨here,prior⟩ := Finset.mem_sdiff.mp hm
  rw [next_stage (t+1)] at here
  obtain h | h := Finset.mem_union.mp here
  · exact (prior h).elim
  · exact Finset.card_eq_one.mp (Finset.mem_filter.mp h).2.2

private theorem different_ages {t m a b : ℕ} (h : m ∈ fresh (t+1))
    (p : (a,b) ∈ pairs (stage (t+1)) m) :
    (a ∈ stage t ∧ b ∈ fresh t) ∨ (a ∈ fresh t ∧ b ∈ stage t) ∨
    (a ∈ fresh t ∧ b ∈ fresh t) := by
  obtain ⟨prod,lt,eq⟩ := Finset.mem_filter.mp p
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp prod
  change a < b at lt
  change a+b=m at eq
  by_cases oa : a ∈ stage t
  · by_cases ob : b ∈ stage t
    · have ever : m ∈ U := Set.mem_iUnion.mpr ⟨t+1+1,(Finset.mem_sdiff.mp h).1⟩
      have decided := (OMA.R_mo_240196_R1.decided_of_represented ⟨a,oa,b,ob,lt,eq⟩).mp ever
      exact ((Finset.mem_sdiff.mp h).2 decided).elim
    · exact Or.inl ⟨oa,Finset.mem_sdiff.mpr ⟨hb,ob⟩⟩
  · have na := Finset.mem_sdiff.mpr ⟨ha,oa⟩
    by_cases ob : b ∈ stage t
    · exact Or.inr (Or.inl ⟨na,ob⟩)
    · exact Or.inr (Or.inr ⟨na,Finset.mem_sdiff.mpr ⟨hb,ob⟩⟩)

private def mixed (t : ℕ) := (fresh (t+1)).filter fun m =>
  0 < ((pairs (stage (t+1)) m).filter fun z =>
    (z.1 ∈ stage t ∧ z.2 ∈ fresh t) ∨ (z.1 ∈ fresh t ∧ z.2 ∈ stage t)).card

private def same (t : ℕ) := (fresh (t+1)).filter fun m =>
  0 < ((pairs (stage (t+1)) m).filter fun z => z.1 ∈ fresh t ∧ z.2 ∈ fresh t).card

private theorem mixed_mem {m t : ℕ} : m ∈ mixed t ↔ m ∈ fresh (t+1) ∧
    ∃ z ∈ pairs (stage (t+1)) m,
      (z.1 ∈ stage t ∧ z.2 ∈ fresh t) ∨ (z.1 ∈ fresh t ∧ z.2 ∈ stage t) := by
  unfold mixed
  rw [Finset.mem_filter, Finset.card_pos, Finset.filter_nonempty_iff]

private theorem same_mem {m t : ℕ} : m ∈ same t ↔ m ∈ fresh (t+1) ∧
    ∃ z ∈ pairs (stage (t+1)) m, z.1 ∈ fresh t ∧ z.2 ∈ fresh t := by
  unfold same
  rw [Finset.mem_filter, Finset.card_pos, Finset.filter_nonempty_iff]

theorem partition (t : ℕ) : fresh (t+1) = mixed t ∪ same t := by
  ext m
  rw [Finset.mem_union]
  constructor
  · intro hm
    obtain ⟨⟨a,b⟩,hp⟩ := unique_pair hm
    have mem : (a,b) ∈ pairs (stage (t+1)) m := hp ▸ Finset.mem_singleton_self _
    rcases different_ages hm mem with h | h | h
    · exact Or.inl (mixed_mem.mpr ⟨hm,(a,b),mem,Or.inl h⟩)
    · exact Or.inl (mixed_mem.mpr ⟨hm,(a,b),mem,Or.inr h⟩)
    · exact Or.inr (same_mem.mpr ⟨hm,(a,b),mem,h⟩)
  · rintro (mixedMem | sameMem)
    · exact (mixed_mem.mp mixedMem).1
    · exact (same_mem.mp sameMem).1

theorem disjoint (t : ℕ) : Disjoint (mixed t) (same t) := by
  apply Finset.disjoint_left.mpr
  intro m hm hs
  obtain ⟨new,⟨z,hz,hz'⟩⟩ := mixed_mem.mp hm
  obtain ⟨_,⟨w,hw,wa,wb⟩⟩ := same_mem.mp hs
  obtain ⟨key,hkey⟩ := unique_pair new
  rw [hkey,Finset.mem_singleton] at hz hw
  subst z
  subst w
  rcases hz' with h|h
  · exact (Finset.mem_sdiff.mp wa).2 h.1
  · exact (Finset.mem_sdiff.mp wb).2 h.2

theorem population_step (t : ℕ) : (stage (t+1+1)).card =
    (stage (t+1)).card + (mixed t).card + (same t).card := by
  have split := Finset.card_sdiff_of_subset (grows (t+1))
  have small := Finset.card_le_card (grows (t+1))
  change (fresh (t+1)).card = _ at split
  rw [partition,Finset.card_union_of_disjoint (disjoint t)] at split
  omega

/-- Contribution of representations with summands from different generations. -/
def H1 : Prop := ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ t ≥ K, ((mixed t).card : ℝ) ≤ δ*2^t

/-- Contribution of pairs whose two summands first appeared together. -/
def H2 : Prop := ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ t ≥ K, ((same t).card : ℝ) ≤ δ*2^t

theorem main : H1 → H2 → OMA.R_mo_240196_R1.H1 := by
  intro cross twins δ pos
  obtain ⟨A,hA⟩ := cross (δ/4) (by positivity)
  obtain ⟨B,hB⟩ := twins (δ/4) (by positivity)
  let K := max A B
  let base : ℝ := (stage (K+1)).card
  have est (t : ℕ) (ht : K ≤ t) : ((stage (t+1)).card : ℝ) ≤ base + (δ/2)*2^(t+1) := by
    induction t,ht using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ t ht ih =>
      have u := hA t (le_trans (le_max_left _ _) ht)
      have v := hB t (le_trans (le_max_right _ _) ht)
      have s : ((stage (t+1+1)).card : ℝ) =
          ((stage (t+1)).card : ℝ) + (mixed t).card + (same t).card := by
        exact_mod_cast population_step t
      rw [s,pow_succ (2:ℝ) (t+1),pow_succ (2:ℝ) t]
      rw [pow_succ (2:ℝ) t] at ih
      have positive : 0 ≤ δ*(2:ℝ)^t := by positivity
      linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (base/(δ/2))
  refine ⟨max (K+1) N,fun n hn => ?_⟩
  have hnK : K+1 ≤ n := (le_max_left _ _).trans hn
  have hnN : N ≤ n := (le_max_right _ _).trans hn
  obtain ⟨t,rfl⟩ : ∃ t, n=t+1 := ⟨n-1,by omega⟩
  have height : t+1 < 2^(t+1) := Nat.lt_pow_self (by decide)
  have size : (N:ℝ) ≤ (2:ℝ)^(t+1) := by exact_mod_cast hnN.trans height.le
  have absorb := (div_lt_iff₀ (show 0<δ/2 by positivity)).mp hN
  have paid := mul_le_mul_of_nonneg_right size (show 0≤δ/2 by positivity)
  have done := est t (by omega)
  change ((stage (t+1)).card : ℝ) ≤ δ*2^(t+1)
  linarith

theorem converse (h : OMA.R_mo_240196_R1.H1) : H1 ∧ H2 := by
  have each (f : ℕ → Finset ℕ) (sub : ∀ t, f t ⊆ fresh (t+1)) (δ : ℝ) (pos : 0 < δ) :
      ∃ K : ℕ, ∀ t ≥ K, ((f t).card : ℝ) ≤ δ*2^t := by
    obtain ⟨K,bound⟩ := h (δ/4) (by positivity)
    refine ⟨K,fun t ht => ?_⟩
    have le : (f t).card ≤ (stage (t+1+1)).card :=
      Finset.card_le_card ((sub t).trans Finset.sdiff_subset)
    have upper := bound (t+1+1) (by omega)
    change ((stage (t+1+1)).card : ℝ) ≤ _ at upper
    calc
      ((f t).card : ℝ) ≤ (stage (t+1+1)).card := by exact_mod_cast le
      _ ≤ _ := upper
      _ = δ*2^t := by rw [pow_succ (2:ℝ) (t+1),pow_succ (2:ℝ) t]; ring
  exact ⟨each mixed (fun _ => Finset.filter_subset _ _),each same (fun _ => Finset.filter_subset _ _)⟩

end OMA.R_mo_240196_R1_H1_R1
