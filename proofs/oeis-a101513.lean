import OMAStatements.S_oeis_a101513

open OMA.S_oeis_a101513

private noncomputable def U (k : ℕ) := (st k).2
private def E (k m : ℕ) : Prop :=
  0 < m ∧ m ∉ U (k+1) ∧ ∃ x ∈ row (k+1), 1 < Nat.gcd m x

private theorem nextRow (k : ℕ) :
    row (k+2) = (Finset.range (k+3)).image (Nat.nth (E k)) := rfl

private theorem nextUsed (k : ℕ) : U (k+2) = U (k+1) ∪ row (k+2) := rfl

private theorem used_iff (k m : ℕ) : m ∈ U k ↔ ∃ i ≤ k, m ∈ row i := by
  induction k using Nat.twoStepInduction with
  | zero => simp [U, row, st]
  | one =>
    simp only [U, st, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, by simp [row, st]⟩
      · exact ⟨1, by omega, by simp [row, st]⟩
      · exact ⟨1, by omega, by simp [row, st]⟩
    · rintro ⟨i, hi, hm⟩
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl <;> simp [row, st] at hm <;> omega
  | more k _ ih =>
    rw [nextUsed, Finset.mem_union, ih]
    constructor
    · rintro (⟨i, hi, hm⟩ | hm)
      · exact ⟨i, by omega, hm⟩
      · exact ⟨k+2, le_rfl, hm⟩
    · rintro ⟨i, hi, hm⟩
      by_cases h : i = k+2
      · exact Or.inr (h ▸ hm)
      · exact Or.inl ⟨i, by omega, hm⟩

private theorem gcd_large {d a b : ℕ} (hd : 1 < d) (ha : d ∣ a) (hb : d ∣ b)
    (h : 0 < a) : 1 < Nat.gcd a b :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b h) (Nat.dvd_gcd ha hb))

private theorem infiniteE (k : ℕ) (hx : ∃ x ∈ row (k+1), 1 < x) :
    (Set.ofPred (E k)).Infinite := by
  obtain ⟨x, hx, hx'⟩ := hx
  apply Set.infinite_of_forall_exists_gt
  intro a
  let b := a + (U (k+1)).sup id + 1
  have hb : b > 0 := by dsimp [b]; omega
  have hxb : b ≤ x*b := by nlinarith
  refine ⟨x*b, ⟨by omega, ?_, x, hx, gcd_large hx' ⟨b, rfl⟩ dvd_rfl (by omega)⟩, ?_⟩
  · intro h
    have := Finset.le_sup (f := id) h
    dsimp [id, b] at *
    omega
  · dsimp [b] at *
    omega

private theorem rowspec (k : ℕ) :
    (row (k+1)).card = k+2 ∧ ∀ x ∈ row (k+1), 1 < x := by
  induction k with
  | zero => simp [row, st]
  | succ k ih =>
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (row (k+1)).card by omega)
    have h := infiniteE k ⟨x, hx, ih.2 x hx⟩
    rw [show k.succ+1 = k+2 by omega, nextRow]
    refine ⟨by rw [Finset.card_image_of_injective _ (Nat.nth_injective h), Finset.card_range], ?_⟩
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have he := Nat.nth_mem_of_infinite h j
    obtain ⟨hp, _, x, _, hg⟩ := he
    exact lt_of_lt_of_le hg (Nat.gcd_le_left _ hp)

private theorem eInf (k : ℕ) : (Set.ofPred (E k)).Infinite := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (row (k+1)).card by have := (rowspec k).1; omega)
  exact infiniteE k ⟨x, hx, (rowspec k).2 x hx⟩

private theorem rowE (k y : ℕ) (hy : y ∈ row (k+2)) : E k y := by
  rw [nextRow] at hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  exact Nat.nth_mem_of_infinite (eInf k) i

private theorem cardRow (k : ℕ) : (row k).card = k+1 := by
  cases k with
  | zero => simp [row, st]
  | succ k => exact (rowspec k).1

private theorem omitted (k z y : ℕ) (hz : E k z) (hn : z ∉ row (k+2))
    (hy : y ∈ row (k+2)) : y < z := by
  have hmem : z ∈ Set.ofPred (E k) := hz
  rw [← Nat.range_nth_of_infinite (eInf k)] at hmem
  obtain ⟨j, rfl⟩ := hmem
  rw [nextRow] at hy hn
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  apply Nat.nth_strictMono (eInf k)
  have hj : ¬ j < k+3 := fun hj => hn (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))
  have := Finset.mem_range.mp hi
  omega

private theorem omitted_bound (k z : ℕ) (hz : E k z) (hn : z ∉ row (k+2)) : k+3 ≤ z := by
  have h := Finset.card_le_card (show row (k+2) ⊆ Finset.range z from
    fun y hy => Finset.mem_range.mpr (omitted k z y hz hn hy))
  rwa [cardRow, Finset.card_range] at h

theorem OMA.solution : type_of% @OMA.S_oeis_a101513.main := by
  refine ⟨?_, cardRow, ?_, ?_⟩
  · intro k m hm
    cases k with
    | zero => simp [row, st] at hm; omega
    | succ k => exact Nat.zero_lt_of_lt ((rowspec k).2 m hm)
  · intro k l h
    suffices hs : ∀ a b, a < b → Disjoint (row a) (row b) by
      rcases lt_or_gt_of_ne h with h | h
      · exact hs _ _ h
      · exact (hs _ _ h).symm
    intro a b hab
    apply Finset.disjoint_left.mpr
    intro m ha hb
    cases b with
    | zero => omega
    | succ b =>
      cases b with
      | zero =>
        have : a = 0 := by omega
        subst a
        simp [row, st] at ha hb
        omega
      | succ b =>
        exact (rowE b m hb).2.1 ((used_iff _ _).mpr ⟨a, by omega, ha⟩)
  · intro m hm
    by_contra h
    have hm' : 1 < m := by
      by_contra hh
      have : m = 1 := by omega
      exact h ⟨0, by simp [this, row, st]⟩
    have noM : ∀ k ≥ m, ∀ x ∈ row (k+1), ¬ m ∣ x := by
      intro k hk x hx hd
      have he : E k m := ⟨hm, fun hu => h (by obtain ⟨i, _, hi⟩ := (used_iff _ _).mp hu; exact ⟨i, hi⟩),
        x, hx, gcd_large hm' dvd_rfl hd hm⟩
      have := omitted_bound k m he (fun hr => h ⟨_, hr⟩)
      omega
    let q := m * ((U (m+1)).sup id + 1)
    have hq : 1 < q := by dsimp [q]; nlinarith
    have avoid : ∀ i d, 0 < d → q*d ∉ row i := by
      intro i d hd hi
      by_cases hb : i ≤ m+1
      · have hu := (used_iff (m+1) (q*d)).mpr ⟨i, hb, hi⟩
        have hs := Finset.le_sup (f := id) hu
        dsimp [id, q] at *
        nlinarith
      · obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
        exact noM k (by omega) _ hi (by exact ⟨((U (m+1)).sup id + 1)*d, by simp [q, Nat.mul_assoc]⟩)
    have candidate : ∀ k d, 1 < d → (∃ x ∈ row (k+1), d ∣ x) → E k (q*d) := by
      intro k d hd ⟨x, hx, hx'⟩
      have hp : 0 < q*d := Nat.mul_pos (by omega) (by omega)
      exact ⟨hp, fun hu => by obtain ⟨i, _, hi⟩ := (used_iff _ _).mp hu; exact avoid i d (by omega) hi,
        x, hx, gcd_large hd (dvd_mul_left d q) hx' hp⟩
    have noSmall : ∀ k ≥ q*q, ∀ x ∈ row (k+1), ∀ d, 1 < d → d ∣ x → q < d := by
      intro k hk x hx d hd hdvd
      by_contra hh
      have hb := omitted_bound k (q*d) (candidate k d hd ⟨x, hx, hdvd⟩) (avoid _ d (by omega))
      have := Nat.mul_le_mul_left q (show d ≤ q by omega)
      omega
    have primeTail : ∀ k ≥ q*q+1, ∀ y ∈ row (k+2), Nat.Prime y := by
      intro k hk y hy
      obtain ⟨_, _, x, hx, hg⟩ := rowE k y hy
      obtain ⟨d, hp, hd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd y x ≠ 1 by omega)
      have hdy := hd.trans (Nat.gcd_dvd_left y x)
      have hdx := hd.trans (Nat.gcd_dvd_right y x)
      have hlt := omitted k (q*d) y (candidate k d hp.one_lt ⟨x, hx, hdx⟩) (avoid _ d hp.pos) hy
      obtain ⟨t, ht⟩ := hdy
      have htd : t ∣ y := ⟨d, by rw [ht, Nat.mul_comm]⟩
      have htl : t < q := by nlinarith [hp.pos]
      have htp : 0 < t := by
        have := (rowE k y hy).1
        by_contra hh
        have : t = 0 := by omega
        simp [this] at ht
        omega
      have ht1 : t = 1 := by
        by_contra hh
        have := noSmall (k+1) (by omega) y hy t (by omega) htd
        omega
      simpa [ht, ht1] using hp
    let k := q*q+1
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (row (k+3)).card by rw [cardRow]; omega)
    obtain ⟨_, hn, x, hx, hg⟩ := rowE (k+1) y hy
    have hxP := primeTail k (by omega) x hx
    have hyP := primeTail (k+1) (by omega) y hy
    have hxg := (Nat.dvd_prime_two_le hxP (by omega)).mp (Nat.gcd_dvd_right y x)
    have hyg := (Nat.dvd_prime_two_le hyP (by omega)).mp (Nat.gcd_dvd_left y x)
    exact hn ((used_iff _ _).mpr ⟨k+2, le_rfl, by rwa [← hyg, hxg]⟩)
