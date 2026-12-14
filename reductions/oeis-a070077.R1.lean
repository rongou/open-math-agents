import OMAStatements.S_oeis_a070077

namespace OMA.R_oeis_a070077_R1

open Finset OMA.S_oeis_a070077
open scoped Classical

/-- Local correlation of squarefree and cubefree multiples at equal rank.
The count runs over squarefree values x, with rank computed by counting below x. -/
def H1 : Prop :=
  let S := fun n : ℕ => 1≤n ∧ Squarefree n
  let E := fun d N : ℕ => ((range (Nat.nth S N)).filter
    (fun x => S x ∧ d∣x ∧ d∣Nat.nth IsCubefree (Nat.count S x))).card
  ∀ k : ℕ, 1≤k → Squarefree k → ∀ z M : ℕ, ∃ N ≥ M, 0<E k N ∧
    ∀ p : ℕ, p.Prime → p≤z → p^2 * E (k*p) N ≤ E k N

/-- Uniform large-prime tail at equal ranks. Among ranks where both values
are multiples of k, at most an eighth acquire any further common prime above z. -/
def H2 : Prop :=
  let X := Nat.nth (fun n : ℕ => 1≤n ∧ Squarefree n)
  let Y := Nat.nth IsCubefree
  ∀ k : ℕ, 1≤k → Squarefree k → ∃ z M : ℕ, ∀ N ≥ M,
    let F := (range N).filter (fun i => k∣X i ∧ k∣Y i)
    8 * (F.filter (fun i => ∃ p : ℕ, p.Prime ∧ z<p ∧ k*p∣X i ∧ k*p∣Y i)).card ≤ F.card

lemma equal_rank_count (S : ℕ → Prop) [DecidablePred S] (hs : (Set.ofPred S).Infinite)
    (Y : ℕ → ℕ) (d N : ℕ) :
    ((range (Nat.nth S N)).filter (fun x => S x ∧ d∣x ∧ d∣Y (Nat.count S x))).card =
    ((range N).filter (fun i => d∣Nat.nth S i ∧ d∣Y i)).card := by
  classical
  let T := (range N).filter (fun i => d∣Nat.nth S i ∧ d∣Y i)
  have eq : (range (Nat.nth S N)).filter (fun x => S x ∧ d∣x ∧ d∣Y (Nat.count S x)) =
      T.image (Nat.nth S) := by
    ext x
    constructor
    · intro hx
      obtain ⟨lt,s,dx,dy⟩ := mem_filter.mp hx
      have ex := Nat.nth_count s
      apply mem_image.mpr
      refine ⟨Nat.count S x,mem_filter.mpr ⟨mem_range.mpr ?_,by simpa [ex] using dx,dy⟩,ex⟩
      apply (Nat.nth_lt_nth hs).mp
      simpa [ex] using mem_range.mp lt
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨lt,dx,dy⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.nth_strictMono hs (mem_range.mp lt)),
        Nat.nth_mem_of_infinite hs i,dx,by simpa [Nat.count_nth_of_infinite hs] using dy⟩
  rw [eq,card_image_of_injective _ (Nat.nth_injective hs)]

/-- Keep the saving of 1/4 in the first term of the telescoping majorant
1/n² ≤ 1/(n-1) - 1/n. -/
lemma reciprocal_sum (m : ℕ) :
    ∑ i ∈ range (m+1), 1/((i:ℚ)+2)^2 ≤ 3/4-1/((m:ℚ)+2) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ]
    push_cast
    have step : 1/((m:ℚ)+1+2)^2 ≤ 1/((m:ℚ)+2)-1/((m:ℚ)+1+2) := by
      field_simp
      nlinarith [show (0:ℚ) ≤ (m:ℚ) from Nat.cast_nonneg m]
    linarith

lemma small_budget (z B : ℕ) (f : ℕ → ℕ)
    (bounds : ∀ p : ℕ, p.Prime → p≤z → p^2*f p ≤ B) :
    4 * ∑ p ∈ (range (z+1)).filter Nat.Prime, f p ≤ 3*B := by
  let P := (range (z+1)).filter Nat.Prime
  have subset : P ⊆ (range (z+1)).image (fun i : ℕ => i+2) := by
    intro p hp
    obtain ⟨lt,pp⟩ := mem_filter.mp hp
    have := pp.two_le
    have := mem_range.mp lt
    exact mem_image.mpr ⟨p-2,mem_range.mpr (by omega),by omega⟩
  have mass : ∑ p ∈ P, 1/(p:ℚ)^2 ≤ 3/4 := by
    calc
      _ ≤ ∑ p ∈ (range (z+1)).image (fun i : ℕ => i+2), 1/(p:ℚ)^2 :=
        sum_le_sum_of_subset_of_nonneg subset (by intros; positivity)
      _ = ∑ i ∈ range (z+1), 1/((i:ℚ)+2)^2 := by
        rw [sum_image (by intro i _ j _ h; exact Nat.add_right_cancel h)]
        push_cast
        rfl
      _ ≤ _ := by linarith [reciprocal_sum z,show 0 ≤ 1/((z:ℚ)+2) by positivity]
  have total : (∑ p ∈ P, (f p:ℚ)) ≤ (B:ℚ)*(3/4) := calc
    _ ≤ ∑ p ∈ P, (B:ℚ)*(1/(p:ℚ)^2) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨lt,pp⟩ := mem_filter.mp hp
      have h := bounds p pp (by have := mem_range.mp lt; omega)
      have hq : (p:ℚ)^2*(f p:ℚ) ≤ B := by exact_mod_cast h
      have pos : (0:ℚ) < p := by exact_mod_cast pp.pos
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
      linarith
    _ = (B:ℚ)*(∑ p ∈ P, 1/(p:ℚ)^2) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left mass (by positivity)
  have rat : 4*(∑ p ∈ P, (f p:ℚ)) ≤ 3*(B:ℚ) := by linarith
  exact_mod_cast rat

/-- A quantitative finite sieve, valid for any two sequences. -/
lemma exact_gcd_count (X Y : ℕ → ℕ) (k z N : ℕ)
    (localBound : ∀ p : ℕ, p.Prime → p≤z →
      p^2*((range N).filter (fun i => k*p∣X i ∧ k*p∣Y i)).card ≤
      ((range N).filter (fun i => k∣X i ∧ k∣Y i)).card)
    (tailBound : let F := (range N).filter (fun i => k∣X i ∧ k∣Y i)
      8*(F.filter (fun i => ∃ p : ℕ, p.Prime ∧ z<p ∧ k*p∣X i ∧ k*p∣Y i)).card ≤ F.card) :
    ((range N).filter (fun i => k∣X i ∧ k∣Y i)).card ≤
      8*((range N).filter (fun i => Nat.gcd (X i) (Y i)=k)).card := by
  classical
  let F := fun d : ℕ => (range N).filter (fun i => d∣X i ∧ d∣Y i)
  let W := (range N).filter (fun i => Nat.gcd (X i) (Y i)=k)
  let P := (range (z+1)).filter Nat.Prime
  let L := (F k).filter (fun i => ∃ p : ℕ, p.Prime ∧ z<p ∧ k*p∣X i ∧ k*p∣Y i)
  have cover : F k ⊆ (W ∪ L) ∪ P.biUnion (fun p => F (k*p)) := by
    intro i hi
    obtain ⟨lt,dx,dy⟩ := mem_filter.mp hi
    by_cases heq : Nat.gcd (X i) (Y i)=k
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨lt,heq⟩))
    obtain ⟨u,hu⟩ := Nat.dvd_gcd dx dy
    have hne : u≠1 := by rintro rfl; simp_all
    obtain ⟨p,pp,dp⟩ := Nat.exists_prime_and_dvd hne
    have common : k*p ∣ Nat.gcd (X i) (Y i) := hu ▸ Nat.mul_dvd_mul_left k dp
    have px := common.trans (Nat.gcd_dvd_left _ _)
    have py := common.trans (Nat.gcd_dvd_right _ _)
    by_cases sp : p≤z
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),pp⟩,
        mem_filter.mpr ⟨lt,px,py⟩⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,p,pp,by omega,px,py⟩))
  have count : (F k).card ≤ W.card + L.card + ∑ p ∈ P, (F (k*p)).card := calc
    _ ≤ _ := card_le_card cover
    _ ≤ (W ∪ L).card + (P.biUnion (fun p => F (k*p))).card := card_union_le ..
    _ ≤ _ := Nat.add_le_add (card_union_le ..) card_biUnion_le
  have small := small_budget z (F k).card (fun p => (F (k*p)).card) localBound
  change 4*(∑ p ∈ P, (F (k*p)).card) ≤ 3*(F k).card at small
  change 8*L.card ≤ (F k).card at tailBound
  change (F k).card ≤ 8*W.card
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a070077.main := by
  classical
  intro corr tight k hk sf
  let S := fun n : ℕ => 1≤n ∧ Squarefree n
  let X := Nat.nth S
  let Y := Nat.nth IsCubefree
  have inf : (Set.ofPred S).Infinite := Nat.infinite_setOfPred_prime.mono (by
    intro p hp
    exact ⟨Nat.Prime.pos hp,(Nat.prime_iff.mp hp).squarefree⟩)
  obtain ⟨z,M,tail⟩ := tight k hk sf
  obtain ⟨N,hN,pos,est⟩ := corr k hk sf z M
  have eq := equal_rank_count S inf Y
  change 0 < ((range (Nat.nth S N)).filter (fun x => S x ∧ k∣x ∧ k∣Y (Nat.count S x))).card at pos
  rw [eq] at pos
  have localBound (p : ℕ) (pp : p.Prime) (hp : p≤z) :
      p^2*((range N).filter (fun i => k*p∣X i ∧ k*p∣Y i)).card ≤
      ((range N).filter (fun i => k∣X i ∧ k∣Y i)).card := by
    rw [← eq (k*p) N,← eq k N]
    exact est p pp hp
  have h := exact_gcd_count X Y k z N localBound (tail N hN)
  change 0 < ((range N).filter (fun i => k∣X i ∧ k∣Y i)).card at pos
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < ((range N).filter (fun i => Nat.gcd (X i) (Y i)=k)).card by omega)
  exact ⟨i+1,by omega,by simpa [a,X,Y,S] using (mem_filter.mp hi).2⟩

end OMA.R_oeis_a070077_R1
