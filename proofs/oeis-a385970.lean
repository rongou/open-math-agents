import OMAStatements.S_oeis_a385970

namespace OMA.S_oeis_a385970

open Finset

private def selfSum (s : Finset ℕ) := ∑ i ∈ s, (i+2)^(i+2)

private theorem selfBound {s : Finset ℕ} {m : ℕ} (hs : s ⊆ range m) :
    selfSum s ≤ m*(m+1)^(m+1) := by
  calc
    _ ≤ ∑ _i ∈ s, (m+1)^(m+1) := by
      refine sum_le_sum fun i hi => ?_
      have := mem_range.mp (hs hi)
      exact (Nat.pow_le_pow_left (by omega : i+2 ≤ m+1) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ _ := by simpa using Nat.mul_le_mul_right ((m+1)^(m+1)) (card_le_card hs)

/-- Each self-power exceeds the sum of all smaller self-powers, so all
their finite subset sums are distinct. -/
private theorem selfInj : Function.Injective selfSum := by
  suffices hmono : StrictMono (fun s : Colex (Finset ℕ) => selfSum (ofColex s)) from
    hmono.injective
  intro s t hst
  obtain ⟨i, hit, his, hmax⟩ := Finset.Colex.lt_iff_exists_forall_lt.mp hst
  unfold selfSum
  rw [← sum_sdiff_lt_sum_sdiff]
  calc
    _ ≤ i*(i+1)^(i+1) := selfBound fun j hj =>
      mem_range.mpr (hmax j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2)
    _ < (i+2)^(i+2) := by
      rw [pow_succ' (i+2) (i+1)]
      gcongr <;> omega
    _ ≤ _ := single_le_sum (f := fun j : ℕ => (j+2)^(j+2))
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hit,his⟩)

private theorem selfRep {s : Finset ℕ} (hs : s.Nonempty) : ∃ xs, Represents (selfSum s) xs := by
  classical
  let xs := s.toList.map (fun i => (i+2,i+2))
  refine ⟨xs, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [xs] using hs.ne_empty
  · simp only [xs, List.map_map]
    exact s.nodup_toList.map (by intro a b h; change a+2=b+2 at h; omega)
  · intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    simp
  · simp [xs, List.map_map, Function.comp_def]
  · simp [xs, powerSum, List.map_map, Function.comp_def, selfSum]

private def shortSums (B : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k+1 => insert 0 ((range B ×ˢ range B ×ˢ shortSums B k).image
      (fun p => p.1 ^ p.2.1 + p.2.2))

private theorem shortBound (B k : ℕ) : (shortSums B k).card ≤ (B^2+1)^k := by
  induction k with
  | zero => simp [shortSums]
  | succ k ih =>
    rw [shortSums]
    apply (card_insert_le _ _).trans
    refine (Nat.add_le_add_right card_image_le _).trans ?_
    simp only [card_product, card_range]
    rw [pow_succ', add_mul, one_mul, sq, ← mul_assoc]
    simp only [sq] at ih
    have hp : 0 < (B*B+1)^k := by positivity
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) hp

private theorem zeroShort (B k : ℕ) : 0 ∈ shortSums B k := by
  cases k <;> simp [shortSums]

private theorem listShort {B k : ℕ} {xs : List (ℕ × ℕ)} (hk : xs.length ≤ k)
    (hb : ∀ p ∈ xs, p.1 < B ∧ p.2 < B) : powerSum xs ∈ shortSums B k := by
  induction xs generalizing k with
  | nil => exact zeroShort B k
  | cons p xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hp := hb p (by simp)
      have ht := ih (by simpa using hk) (fun q hq => hb q (by simp [hq]))
      exact mem_insert_of_mem (mem_image.mpr ⟨(p.1, p.2, powerSum xs),
        by simp [hp.1, hp.2, ht], rfl⟩)

/-- Every base occurs somewhere as an exponent. A representation of a
number below `2^B` therefore uses only pairs of numbers below `B`. -/
private theorem repShort {N B k : ℕ} {xs : List (ℕ × ℕ)} (hN : N < 2^B)
    (hr : Represents N xs) (hk : xs.length ≤ k) : N ∈ shortSums B k := by
  have he (p : ℕ × ℕ) (hp : p ∈ xs) : p.2 < B := by
    have hterm : p.1^p.2 ≤ powerSum xs := List.le_sum_of_mem (List.mem_map_of_mem hp)
    rw [hr.total] at hterm
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left (hr.bases p hp) _).trans_lt (hterm.trans_lt hN))
  rw [← hr.total]
  apply listShort hk
  intro p hp
  have hm : p.1 ∈ xs.map Prod.snd := hr.exponents.mem_iff.mp (List.mem_map_of_mem hp)
  obtain ⟨q,hq,hqp⟩ := List.mem_map.mp hm
  exact ⟨hqp ▸ he q hq, he p hp⟩

private theorem selfSize {m : ℕ} {s : Finset ℕ} (hm : 3 ≤ m) (hs : s ⊆ range m) :
    selfSum s < 2^(m^3) := by
  calc
    _ ≤ m*(m+1)^(m+1) := selfBound hs
    _ ≤ 2^m*(2^(m+1))^(m+1) := Nat.mul_le_mul (Nat.lt_pow_self (by decide)).le
      (Nat.pow_le_pow_left (Nat.lt_pow_self (by decide)).le _)
    _ = 2^(m+(m+1)*(m+1)) := by rw [← pow_mul, ← pow_add]
    _ < _ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by
      nlinarith [Nat.mul_le_mul_left (m*m) hm, Nat.mul_le_mul_left m hm])

private theorem enoughSubsets (k : ℕ) : ∃ m : ℕ, 3 ≤ m ∧ ((m^3)^2+1)^k < 2^m := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (7*k) (by norm_num : (1:ℝ) < 2)
  have hev : ∀ᶠ m : ℕ in Filter.atTop, (m:ℝ)^(7*k)/2^m < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨m, h, hm⟩ := (hev.and (Filter.eventually_ge_atTop 3)).exists
  have hR : (m:ℝ)^(7*k) < 2^m := (div_lt_one (by positivity)).mp h
  refine ⟨m, hm, lt_of_le_of_lt ?_ (by exact_mod_cast hR)⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [← pow_mul, show 3*2 = 6 by rfl, show m^7 = m^6*m from pow_succ m 6]
  have hp : 0 < m^6 := by positivity
  have := Nat.mul_le_mul_left (m^6) hm
  omega

end OMA.S_oeis_a385970

open OMA.S_oeis_a385970 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a385970.main := by
  classical
  intro k
  by_contra! h
  obtain ⟨m, hm, hcount⟩ := enoughSubsets k
  have cover : (range m).powerset.image selfSum ⊆ shortSums (m^3) k := by
    intro N hN
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hN
    by_cases hse : s.Nonempty
    · obtain ⟨xs,hr,hk⟩ := h (selfSum s) (selfRep hse)
      exact repShort (selfSize hm (mem_powerset.mp hs)) hr hk
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hse, selfSum] using zeroShort (m^3) k
  have hc := card_le_card cover
  rw [card_image_of_injective _ selfInj, card_powerset, card_range] at hc
  exact hcount.not_ge (hc.trans (shortBound _ _))
