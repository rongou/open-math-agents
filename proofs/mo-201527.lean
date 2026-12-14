import OMAStatements.S_mo_201527

namespace OMA_Helpers
open OMA.S_mo_201527
open scoped BigOperators

-- A set can inherit its rank bound when both parents are in the set.

abbrev Labels (n : ℕ) := Finset (Fin n)

def step {n : ℕ} (p : Move n) (A : Labels n) : Labels n :=
  if p.val.2.1 ∈ A ∧ p.val.2.2 ∈ A then insert p.val.1 A else A.erase p.val.1

abbrev up {n : ℕ} (A : Labels n) (p : Move n) : Prop :=
  p.val.1 ∉ A ∧ p.val.2.1 ∈ A ∧ p.val.2.2 ∈ A

abbrev down {n : ℕ} (A : Labels n) (p : Move n) : Prop :=
  p.val.1 ∈ A ∧ ¬ (p.val.2.1 ∈ A ∧ p.val.2.2 ∈ A)

lemma step_card {n : ℕ} (A : Labels n) (p : Move n) :
    (step p A).card = if up A p then A.card + 1 else if down A p then A.card - 1 else A.card := by
  classical
  by_cases hz : p.val.1 ∈ A <;>
    by_cases hp : p.val.2.1 ∈ A ∧ p.val.2.2 ∈ A <;>
    simp [step, up, down, hz, hp, Finset.card_insert_of_notMem, Finset.card_erase_of_mem]

def Good {n : ℕ} (R : RankState n) : Prop :=
  ∀ A, min 2 A.card ≤ R A ∧ R A ≤ A.card

lemma good_uniform {m n : ℕ} (hm : 2 ≤ m) : Good (uniform m n) := by
  intro A
  exact ⟨le_min (le_trans (min_le_left _ _) hm) (min_le_right _ _), min_le_right _ _⟩

lemma good_update {n : ℕ} {R : RankState n} (h : Good R) (p : Move n) :
    Good (update R p) := by
  intro A
  by_cases hz : p.val.1 ∈ A
  · rw [update, if_pos hz]
    have hc : (A.erase p.val.1).card + 1 = A.card := Finset.card_erase_add_one hz
    refine ⟨le_min ?_ ?_, min_le_of_left_le (by rw [← hc]; exact Nat.add_le_add_right (h _).2 _)⟩
    · have := (h (A.erase p.val.1)).1
      omega
    · have hxy : ({p.val.2.1, p.val.2.2} : Labels n).card = 2 := by
        simp [Finset.card_insert_of_notMem, p.property.2.2]
      have hsub : ({p.val.2.1, p.val.2.2} : Labels n) ⊆
          insert p.val.2.1 (insert p.val.2.2 (A.erase p.val.1)) := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> simp
      have hh := Finset.card_le_card hsub
      have := (h (insert p.val.2.1 (insert p.val.2.2 (A.erase p.val.1)))).1
      omega
  · simpa [update, hz] using h A

lemma step_rank {n r : ℕ} {R : RankState n} (p : Move n) (A : Labels n)
    (h : ∀ B ⊆ A, R B ≤ r) : ∀ B ⊆ step p A, update R p B ≤ r := by
  intro B hB
  have hs : B.erase p.val.1 ⊆ A := by
    intro a ha
    have hh := hB (Finset.erase_subset _ _ ha)
    by_cases hp : p.val.2.1 ∈ A ∧ p.val.2.2 ∈ A
    · exact (Finset.mem_insert.mp (by simpa [step, hp] using hh)).resolve_left
        (Finset.ne_of_mem_erase ha)
    · exact Finset.erase_subset _ _ (by simpa [step, hp] using hh)
  by_cases hz : p.val.1 ∈ B
  · have hp : p.val.2.1 ∈ A ∧ p.val.2.2 ∈ A := by
      by_contra hn
      simpa [step, hn] using hB hz
    rw [update, if_pos hz]
    refine le_trans (min_le_right _ _) (h _ ?_)
    exact Finset.insert_subset_iff.mpr ⟨hp.1, Finset.insert_subset_iff.mpr ⟨hp.2, hs⟩⟩
  · rw [update, if_neg hz]
    exact h _ (by simpa [Finset.erase_eq_of_notMem hz] using hs)

lemma add_rank {n r : ℕ} {R : RankState n} (p : Move n) (A : Labels n)
    (h : ∀ B ⊆ A, R B ≤ r) : ∀ B ⊆ insert p.val.1 A, update R p B ≤ r + 1 := by
  intro B hB
  have hs : B.erase p.val.1 ⊆ A := by
    intro a ha
    exact (Finset.mem_insert.mp (hB (Finset.erase_subset _ _ ha))).resolve_left
      (Finset.ne_of_mem_erase ha)
  by_cases hz : p.val.1 ∈ B
  · rw [update, if_pos hz]
    exact le_trans (min_le_left _ _) (Nat.add_le_add_right (h _ hs) _)
  · rw [update, if_neg hz]
    exact le_trans (h _ (by simpa [Finset.erase_eq_of_notMem hz] using hs)) (by omega)

noncomputable def av {n : ℕ} (f : Move n → ℝ) : ℝ := average f

lemma av_mono {n : ℕ} {f g : Move n → ℝ} (h : ∀ p, f p ≤ g p) : av f ≤ av g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => h p) (by positivity)

lemma av_add {n : ℕ} (f g : Move n → ℝ) : av (fun p => f p + g p) = av f + av g := by
  simp [av, average, Finset.sum_add_distrib, add_div]

lemma av_sub {n : ℕ} (f g : Move n → ℝ) : av (fun p => f p - g p) = av f - av g := by
  simp [av, average, Finset.sum_sub_distrib, sub_div]

lemma av_mul {n : ℕ} (a : ℝ) (f : Move n → ℝ) : av (fun p => a * f p) = a * av f := by
  unfold av average
  rw [← Finset.mul_sum, mul_div_assoc]

abbrev Tri {n : ℕ} (Z B : Labels n) :=
  {p : Move n // p.val.1 ∈ Z ∧ p.val.2.1 ∈ B ∧ p.val.2.2 ∈ B}

lemma card_tri {n : ℕ} (Z B : Labels n) (k : ℕ)
    (h : ∀ z ∈ Z, (B.erase z).card = k) :
    Fintype.card (Tri Z B) = Z.card * (k * (k - 1)) := by
  classical
  let e : Tri Z B ≃ (Σ z : Z, Σ x : B.erase z.val, ↥((B.erase z.val).erase x.val)) :=
    { toFun := fun ⟨⟨⟨z,x,y⟩, hzx, hzy, hxy⟩, hz,hx,hy⟩ =>
        ⟨⟨z,hz⟩, ⟨x,Finset.mem_erase.mpr ⟨hzx.symm,hx⟩⟩,
          ⟨y,Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_erase.mpr ⟨hzy.symm,hy⟩⟩⟩⟩
      invFun := fun ⟨z,x,y⟩ =>
        ⟨⟨(z.val,x.val,y.val), (Finset.ne_of_mem_erase x.property).symm,
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase y.property)).symm,
          (Finset.ne_of_mem_erase y.property).symm⟩, z.property,
          Finset.mem_of_mem_erase x.property,
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase y.property)⟩
      left_inv := by rintro ⟨⟨⟨z,x,y⟩,hzx,hzy,hxy⟩,hz,hx,hy⟩; rfl
      right_inv := by rintro ⟨z,x,y⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_sigma]
  calc
    _ = ∑ z : Z, k * (k - 1) := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [Fintype.card_coe, Finset.card_erase_of_mem (Subtype.property _), h _ z.property,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.cast_id]
    _ = _ := by simp

lemma card_tri_sub {n : ℕ} {Z B : Labels n} (h : Z ⊆ B) :
    Fintype.card (Tri Z B) = Z.card * ((B.card - 1) * (B.card - 2)) := by
  rw [card_tri Z B (B.card - 1) (fun z hz => Finset.card_erase_of_mem (h hz))]
  rw [show B.card - 1 - 1 = B.card - 2 by omega]

lemma card_moves {n : ℕ} :
    Fintype.card (Move n) = n * ((n - 1) * (n - 2)) := by
  let e : Move n ≃ Tri Finset.univ Finset.univ :=
    { toFun := fun p => ⟨p, by simp⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, card_tri_sub (Finset.Subset.rfl)]
  simp

lemma av_const {n : ℕ} (hn : 3 ≤ n) (a : ℝ) : av (fun _ : Move n => a) = a := by
  have hc : Fintype.card (Move n) ≠ 0 := by
    rw [card_moves]
    exact mul_ne_zero (by omega) (mul_ne_zero (by omega) (by omega))
  simp [av, average, hc]

lemma count_up {n : ℕ} (A : Labels n) :
    (Finset.univ.filter (up A)).card = (n - A.card) * (A.card * (A.card - 1)) := by
  classical
  have he : (Finset.univ.filter (up A) : Finset (Move n)) =
      Finset.univ.filter (fun p : Move n => p.val.1 ∈ Aᶜ ∧ p.val.2.1 ∈ A ∧ p.val.2.2 ∈ A) := by
    ext p
    simp [up]
  have h := card_tri Aᶜ A A.card (fun z hz => by rw [Finset.erase_eq_of_notMem (Finset.mem_compl.mp hz)])
  rw [Fintype.card_of_subtype (Finset.univ.filter (fun p : Move n =>
    p.val.1 ∈ Aᶜ ∧ p.val.2.1 ∈ A ∧ p.val.2.2 ∈ A)) (fun p => by simp)] at h
  simpa [he, Finset.card_compl] using h

lemma count_down {n : ℕ} (A : Labels n) :
    (Finset.univ.filter (down A)).card + A.card * ((A.card - 1) * (A.card - 2)) =
      A.card * ((n - 1) * (n - 2)) := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun p : Move n => p.val.1 ∈ A))
    (fun p => p.val.2.1 ∈ A ∧ p.val.2.2 ∈ A)
  simp only [Finset.filter_filter] at h
  have h₁ : (Finset.univ.filter (fun p : Move n =>
      p.val.1 ∈ A ∧ (p.val.2.1 ∈ A ∧ p.val.2.2 ∈ A))).card =
      A.card * ((A.card - 1) * (A.card - 2)) := by
    have hh := card_tri_sub (Z := A) (B := A) Finset.Subset.rfl
    rw [Fintype.card_of_subtype (Finset.univ.filter (fun p : Move n =>
      p.val.1 ∈ A ∧ p.val.2.1 ∈ A ∧ p.val.2.2 ∈ A)) (fun p => by simp)] at hh
    exact hh
  have h₂ : (Finset.univ.filter (fun p : Move n => p.val.1 ∈ A)).card =
      A.card * ((n - 1) * (n - 2)) := by
    have hh := card_tri_sub (B := Finset.univ) (Finset.subset_univ A)
    rw [Fintype.card_of_subtype (Finset.univ.filter (fun p : Move n => p.val.1 ∈ A))
      (fun p => by simp)] at hh
    simpa using hh
  rw [h₁, h₂] at h
  simpa [down, add_comm] using h

noncomputable def den (n : ℕ) : ℝ := n * ((n : ℝ) - 1) * ((n : ℝ) - 2)
noncomputable def rise (n k : ℕ) : ℝ := ((n : ℝ) - k) * k * ((k : ℝ) - 1) / den n
noncomputable def fall (n k : ℕ) : ℝ := (k : ℝ) * ((n : ℝ) - k) * ((n : ℝ) + k - 3) / den n

lemma den_pos {n : ℕ} (hn : 3 ≤ n) : 0 < den n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

lemma drift {n : ℕ} (hn : 3 ≤ n) (A : Labels n) (hk : 2 ≤ A.card)
    (f : ℕ → ℝ) :
    av (fun p => f ((step p A).card)) =
      f A.card + rise n A.card * (f (A.card + 1) - f A.card) +
        fall n A.card * (f (A.card - 1) - f A.card) := by
  classical
  have he (p : Move n) : f ((step p A).card) =
      f A.card + (if up A p then f (A.card + 1) - f A.card else 0) +
        (if down A p then f (A.card - 1) - f A.card else 0) := by
    rw [step_card]
    split_ifs with hu hd <;> first | exact (hu.1 hd.1).elim | ring
  simp_rw [he, av_add, av_const hn]
  have hcount (q : Move n → Prop) [DecidablePred q] (a : ℝ) :
      av (fun p => if q p then a else 0) = ((Finset.univ.filter q).card : ℝ) * a / den n := by
    unfold av average
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_moves]
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega)]
    unfold den
    ring
  rw [hcount, hcount, count_up]
  have hk' : A.card ≤ n := by simpa using Finset.card_le_univ A
  push_cast [Nat.cast_sub hk', Nat.cast_sub (show 1 ≤ A.card by omega)]
  have hd := congrArg (fun x : ℕ => (x : ℝ)) (count_down A)
  push_cast [Nat.cast_sub hk, Nat.cast_sub (show 1 ≤ A.card by omega),
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega)] at hd
  have hdf : ((Finset.univ.filter (down A)).card : ℝ) =
      (A.card : ℝ) * ((n : ℝ) - A.card) * ((n : ℝ) + A.card - 3) := by
    linarith only [hd]
  rw [hdf]
  unfold rise fall
  ring

-- Binomial weights for the cardinality process.
noncomputable def W (n k : ℕ) : ℝ :=
  if 2 ≤ k then (Nat.choose (n + k - 4) (k - 2) : ℝ) else 0

noncomputable def H (n k : ℕ) : ℝ := Nat.choose (n + k - 3) (k - 2)

lemma W_nonneg (n k : ℕ) : 0 ≤ W n k := by unfold W; split <;> positivity

lemma W_pos {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) : 0 < W n k := by
  rw [W, if_pos hk]
  exact_mod_cast Nat.choose_pos (show k - 2 ≤ n + k - 4 by omega)

lemma W_two (n : ℕ) : W n 2 = 1 := by simp [W]

lemma W_next {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    W n (k + 1) * ((k : ℝ) - 1) = ((n : ℝ) + k - 3) * W n k := by
  have h := Nat.add_one_mul_choose_eq (n+k-4) (k-2)
  rw [show n + k - 4 + 1 = n + k - 3 by omega, show k - 2 + 1 = k - 1 by omega] at h
  simp only [W, if_pos hk, if_pos (show 2 ≤ k + 1 by omega)]
  rw [show n + (k + 1) - 4 = n + k - 3 by omega, show k + 1 - 2 = k - 1 by omega]
  have hh := congrArg (fun x : ℕ => (x : ℝ)) h
  push_cast [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 3 ≤ n + k by omega)] at hh
  exact hh.symm

lemma W_prev {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    W n (k - 1) * ((n : ℝ) + k - 4) = ((k : ℝ) - 2) * W n k := by
  by_cases h : k = 2
  · subst k
    simp [W]
  · have hh := W_next (n := n) (k := k - 1) hn (by omega)
    rw [show k - 1 + 1 = k by omega, Nat.cast_sub (show 1 ≤ k by omega)] at hh
    linear_combination -hh

lemma H_next {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    H n (k+1) = H n k + W n (k+1) := by
  have h := Nat.choose_succ_succ' (n + k - 3) (k - 2)
  rw [show n + k - 3 + 1 = n + (k + 1) - 3 by omega,
    show k - 2 + 1 = k + 1 - 2 by omega] at h
  simp only [H, W, if_pos (show 2 ≤ k + 1 by omega)]
  rw [show n + (k + 1) - 4 = n + k - 3 by omega, ← Nat.cast_add]
  exact_mod_cast h

lemma W_grow {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    W n k ≤ W n (k+1) := by
  have h := W_next hn hk
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp := W_nonneg n k
  apply le_of_mul_le_mul_right ?_ (show 0 < (k : ℝ) - 1 by linarith)
  nlinarith only [h, mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) hp]

lemma W_small {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    W n k ≤ (2 * (n : ℝ))^(k-2) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction i with
  | zero => simp [W_two]
  | succ i ih =>
    have hki : 2 + i ≤ n := by omega
    let j := 2 + i
    have hj : 2 ≤ j := by dsimp [j]; omega
    have hh := W_next hn hj
    have hnj : (j : ℝ) ≤ n := by exact_mod_cast hki
    have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hW : W n (j+1) ≤ (2 * (n : ℝ)) * W n j := by
      apply le_of_mul_le_mul_right ?_ (show 0 < (j : ℝ) - 1 by linarith)
      have hA := mul_nonneg (show 0 ≤ (2 * (n : ℝ)) * ((j : ℝ)-2) by exact mul_nonneg (by positivity) (by linarith)) (W_nonneg n j)
      have hB := mul_nonneg (show 0 ≤ (n : ℝ) - j + 3 by linarith) (W_nonneg n j)
      nlinarith only [hh, hA, hB]
    change W n (j+1) ≤ _
    rw [show 2 + (i+1) - 2 = (2+i-2)+1 by omega, pow_succ']
    exact hW.trans (mul_le_mul_of_nonneg_left (ih (by omega) hki) (by positivity))

lemma rise_lower {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k < n) :
    2 ≤ rise n k * ((n : ℝ) * ((n : ℝ)-1)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hmul : (n : ℝ) - 2 ≤ ((n : ℝ)-k)*((k : ℝ)-1) := by
    nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ)-k-1 by linarith)
      (show 0 ≤ (k : ℝ)-2 by linarith)]
  have he : rise n k * ((n : ℝ) * ((n : ℝ)-1)) =
      (k : ℝ) * (((n : ℝ)-k)*((k : ℝ)-1)) / ((n : ℝ)-2) := by
    unfold rise den
    field_simp [show (n : ℝ) - 1 ≠ 0 by linarith, show (n : ℝ) - 2 ≠ 0 by linarith]
  rw [he, le_div_iff₀ (by linarith)]
  calc
    _ ≤ (k : ℝ) * ((n : ℝ)-2) :=
      mul_le_mul_of_nonneg_right hk' (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by positivity)

lemma rise_fall {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    rise n k * W n (k+1) = fall n k * W n k := by
  have h := W_next hn hk
  unfold rise fall
  linear_combination ((k : ℝ) * ((n : ℝ)-k) / den n) * h

lemma fall_large {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k < n) :
    2 * rise n k ≤ fall n k := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have h := mul_nonneg (show 0 ≤ (k : ℝ)*((n : ℝ)-k) / den n by
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (den_pos hn).le)
    (show 0 ≤ (n : ℝ)-k-1 by linarith)
  unfold rise fall
  linarith only [show (k : ℝ)*((n : ℝ)-k) / den n * ((n : ℝ)-k-1) =
    (k : ℝ)*((n : ℝ)-k)*((n : ℝ)+k-3)/den n -
      2 * (((n : ℝ)-k)*k*((k : ℝ)-1)/den n) by ring, h]

noncomputable def L (n : ℕ) : ℝ := 2 * (n : ℝ)^4

lemma lower_drift {n : ℕ} (hn : 3 ≤ n) (A : Labels n)
    (hk : 2 ≤ A.card) (hkn : A.card < n) :
    av (fun p => W n ((step p A).card)) + W n (A.card+1) / L n ≤ W n A.card := by
  rw [drift hn A hk]
  generalize he : A.card = k at *
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have h₁ : 0 < (n : ℝ) + k - 3 := by linarith
  have h₂ : 0 < (n : ℝ) + k - 4 := by linarith
  have hb := W_prev hn hk
  have hc := W_next hn hk
  have heq : rise n k * (W n (k+1) - W n k) +
      fall n k * (W n (k-1) - W n k) =
        -(k * ((k : ℝ)-1) * ((n : ℝ)-k) /
          ((n : ℝ)*((n : ℝ)-1)*((n : ℝ)+k-3)*((n : ℝ)+k-4))) * W n (k+1) := by
    have hB : W n (k-1) = ((k : ℝ)-2)*W n k/((n : ℝ)+k-4) :=
      (eq_div_iff h₂.ne').mpr hb
    have hC : W n k = W n (k+1)*((k : ℝ)-1)/((n : ℝ)+k-3) :=
      (eq_div_iff h₁.ne').mpr (by linarith only [hc])
    rw [hB, hC]
    unfold rise fall den
    field_simp [h₁.ne', h₂.ne', show (n : ℝ)-1 ≠ 0 by linarith, show (n : ℝ)-2 ≠ 0 by linarith]
    ring
  have hprod : (n : ℝ)*((n : ℝ)-1)*((n : ℝ)+k-3)*((n : ℝ)+k-4) ≤ 4*(n : ℝ)^4 := by
    calc
      _ ≤ (n : ℝ)*n*(2*n)*(2*n) := by gcongr <;> linarith
      _ = _ := by ring
  have hnum : 2 ≤ (k : ℝ)*((k : ℝ)-1)*((n : ℝ)-k) := by
    calc
      (2 : ℝ) = 2*1*1 := by norm_num
      _ ≤ _ := mul_le_mul
        (mul_le_mul hk' (show (1 : ℝ) ≤ (k : ℝ)-1 by linarith) (by norm_num) (by positivity))
        (show (1 : ℝ) ≤ (n : ℝ)-k by linarith) (by norm_num)
        (mul_nonneg (by positivity) (by linarith))
  have hf : 1 / L n ≤ (k : ℝ)*((k : ℝ)-1)*((n : ℝ)-k) /
      ((n : ℝ)*((n : ℝ)-1)*((n : ℝ)+k-3)*((n : ℝ)+k-4)) := by
    apply (div_le_div_iff₀ (by unfold L; positivity)
      (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) h₁) h₂)).mpr
    simp only [one_mul]
    refine hprod.trans ?_
    unfold L
    nlinarith only [mul_le_mul_of_nonneg_right hnum (show 0 ≤ 2*(n : ℝ)^4 by positivity)]
  have := mul_le_mul_of_nonneg_right hf (W_nonneg n (k+1))
  linarith only [heq, this, show W n (k+1) / L n = (1/L n)*W n (k+1) by ring]

-- The upper bound follows one set, restoring its size from below at s.
noncomputable def scale (n s : ℕ) : ℝ := (n : ℝ)*((n : ℝ)-1) / W n (s+1)
noncomputable def half (n : ℕ) : ℝ := (n : ℝ)*((n : ℝ)-1)/2
noncomputable def U (n s k : ℕ) : ℝ :=
  scale n s * (H n n - H n k) - half n * ((n : ℝ)-k)

lemma U_diff {n s k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    U n s k - U n s (k+1) = scale n s * W n (k+1) - half n := by
  unfold U
  rw [H_next hn hk, Nat.cast_add, Nat.cast_one]
  ring

lemma scale_mul {n s : ℕ} (hn : 3 ≤ n) (hs : 2 ≤ s) :
    scale n s * W n (s+1) = 2 * half n := by
  unfold scale half
  rw [div_mul_cancel₀ _ (W_pos hn (by omega)).ne']
  ring

lemma half_nonneg {n : ℕ} (hn : 3 ≤ n) : 0 ≤ half n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold half
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)

lemma U_nonneg {n s k : ℕ} (hn : 3 ≤ n) (hs : 2 ≤ s) (hsk : s ≤ k) (hkn : k ≤ n) :
    0 ≤ U n s k := by
  have hanti : AntitoneOn (U n s) (Set.Ici s) := by
    apply antitoneOn_nat_Ici_of_succ_le
    intro j hj
    have hW : MonotoneOn (W n) (Set.Ici 2) :=
      monotoneOn_nat_Ici_of_le_succ (fun i hi => W_grow hn hi)
    have hg := hW (show s+1 ∈ Set.Ici 2 by simp; omega) (show j+1 ∈ Set.Ici 2 by simp; omega)
      (show s+1 ≤ j+1 by omega)
    have hscale : 0 ≤ scale n s := by
      unfold scale
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (W_pos hn (by omega)).le
    have hh := mul_le_mul_of_nonneg_left hg hscale
    linarith only [U_diff (s := s) hn (show 2 ≤ j by omega), scale_mul hn hs, hh, half_nonneg hn]
  have h := hanti (show k ∈ Set.Ici s from hsk) (show n ∈ Set.Ici s from hsk.trans hkn) hkn
  simpa [U] using h

lemma upper_drift {n s : ℕ} (hn : 3 ≤ n) (hs : 2 ≤ s)
    (A : Labels n) (hsk : s ≤ A.card) (hkn : A.card < n) :
    1 + av (fun p => U n s (max s (step p A).card)) ≤ U n s A.card := by
  rw [drift hn A (by omega) (fun k => U n s (max s k))]
  generalize he : A.card = k at *
  rw [max_eq_right hsk, max_eq_right (show s ≤ k+1 by omega)]
  have hlow : 1 ≤ half n * rise n k := by
    unfold half
    linarith only [rise_lower hn (show 2 ≤ k by omega) hkn,
      show (n : ℝ)*((n : ℝ)-1)/2 * rise n k =
        rise n k * ((n : ℝ)*((n : ℝ)-1))/2 by ring]
  have hup : U n s (k+1) - U n s k = half n - scale n s * W n (k+1) := by
    linarith only [U_diff (s := s) hn (show 2 ≤ k by omega)]
  rw [hup]
  by_cases heq : s = k
  · rw [← heq] at hlow ⊢
    rw [max_eq_left (by omega), sub_self]
    have h := congrArg (fun x : ℝ => rise n s * x) (scale_mul hn hs)
    linarith only [hlow, h]
  · have hh : U n s (k-1) - U n s k = scale n s * W n k - half n := by
      have hd := U_diff (s := s) hn (show 2 ≤ k-1 by omega)
      rw [show k-1+1 = k by omega] at hd
      exact hd
    rw [max_eq_right (by omega), hh]
    have h := congrArg (fun x : ℝ => scale n s * x) (rise_fall hn (show 2 ≤ k by omega))
    have hf := mul_le_mul_of_nonneg_left (fall_large hn (show 2 ≤ k by omega) hkn) (half_nonneg hn)
    linarith only [hlow, h, hf]

lemma upper_cap {m n : ℕ} (hm : 3 ≤ m) (hmn : m < n)
    (t : ℕ) (R : RankState n) (hR : Good R) (A : Labels n)
    (hA : ∀ B ⊆ A, R B < m) (hc : m-1 ≤ A.card) :
    cappedMean m t R ≤ U n (m-1) A.card := by
  have hn : 3 ≤ n := by omega
  have hs : 2 ≤ m-1 := by omega
  have hc' : A.card ≤ n := by simpa using Finset.card_le_univ A
  induction t generalizing R A with
  | zero => exact U_nonneg hn hs hc hc'
  | succ t ih =>
    rw [cappedMean]
    split_ifs with h
    · exact U_nonneg hn hs hc hc'
    · have hlt : A.card < n := by
        by_contra hh
        have ha : A = Finset.univ := Finset.eq_of_subset_of_card_le
          (Finset.subset_univ _) (by simpa using (show n ≤ A.card by omega))
        subst A
        exact h (hA _ (Finset.Subset.rfl))
      trans 1 + av (fun p => U n (m-1) (max (m-1) (step p A).card))
      · apply add_le_add_right
        apply av_mono
        intro p
        have hg := good_update hR p
        by_cases hp : m-1 ≤ (step p A).card
        · rw [max_eq_right hp]
          refine ih _ hg _ ?_ hp (by simpa using Finset.card_le_univ (step p A))
          intro B hB
          have hh := step_rank (R := R) p A (r := m-1) (fun C hC => by have := hA C hC; omega) B hB
          omega
        · rw [max_eq_left (by omega)]
          obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (s := A) (show m-1 ≤ A.card from hc)
          suffices hh : cappedMean m t (update R p) ≤ U n (m-1) S.card by simpa only [hS] using hh
          refine ih _ hg S (fun B hB => ?_) (by omega) (by simpa using Finset.card_le_univ S)
          have hh := (hg B).2
          have := Finset.card_le_card hB
          omega
      · exact upper_drift hn hs A hc hlt

lemma upper_bound {m n : ℕ} (hm : 3 ≤ m) (hmn : m < n) (t : ℕ) :
    cappedMean m t (uniform m n) ≤ upperEstimate m n := by
  have hn : 3 ≤ n := by omega
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Labels n)) (by simp; omega : m-1 ≤ Finset.univ.card)
  refine (upper_cap hm hmn t _ (good_uniform (by omega)) A (fun B hB => ?_) hA.ge).trans ?_
  · have := Finset.card_le_card hB
    unfold uniform
    omega
  · rw [hA]
    have hscale : 0 ≤ scale n (m-1) := by
      unfold scale
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (W_pos hn (by omega)).le
    have hH : 0 ≤ H n (m-1) := by unfold H; positivity
    have hhalf := half_nonneg hn
    have hcast : ((m-1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show m-1 ≤ n by omega)
    unfold U
    calc
      _ ≤ scale n (m-1) * H n n := by
        nlinarith only [mul_nonneg hscale hH, mul_nonneg hhalf (sub_nonneg.mpr hcast)]
      _ = upperEstimate m n := by
        have hrel : (W n (m-1+1)) * ((m-2 : ℕ) : ℝ) =
            ((n : ℝ)-1) * (Nat.choose (n+m-4) (m-3) : ℝ) := by
          have hNat : Nat.choose (n+m-4) (m-2) * (m-2) =
              (n-1) * Nat.choose (n+m-4) (m-3) := by
            have h₁ := Nat.add_one_mul_choose_eq (n+m-5) (m-3)
            have h₂ := Nat.choose_mul_succ_eq (n+m-5) (m-3)
            rw [show n+m-5+1=n+m-4 by omega, show m-3+1=m-2 by omega] at h₁
            rw [show n+m-5+1=n+m-4 by omega, show n+m-4-(m-3)=n-1 by omega] at h₂
            linarith only [h₁, h₂]
          simp only [W, if_pos (show 2 ≤ m-1+1 by omega)]
          rw [show n+(m-1+1)-4=n+m-4 by omega, show m-1+1-2=m-2 by omega]
          have hh := congrArg (fun x : ℕ => (x : ℝ)) hNat
          push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hh
          exact hh
        have hw : 0 < W n (m-1+1) := W_pos hn (by omega)
        have hc : 0 < (Nat.choose (n+m-4) (m-3) : ℝ) := by
          exact_mod_cast Nat.choose_pos (show m-3 ≤ n+m-4 by omega)
        unfold upperEstimate scale H
        rw [show n+n-3=2*n-3 by omega]
        field_simp [hw.ne', hc.ne']
        linear_combination -(Nat.choose (2*n-3) (n-2) : ℝ) * hrel

-- A family covers every low-rank set larger than its rank bound.
abbrev Tag (n : ℕ) := ℕ × Labels n
abbrev Family (n : ℕ) := List (Tag n)

def Valid {n : ℕ} (m : ℕ) (R : RankState n) (S : Family n) : Prop :=
  ∀ q ∈ S, 2 ≤ q.1 ∧ q.1 < m ∧ q.1 < q.2.card ∧ ∀ B ⊆ q.2, R B ≤ q.1

def Cover {n : ℕ} (m : ℕ) (R : RankState n) (S : Family n) : Prop :=
  ∀ r, 2 ≤ r → r < m → ∀ B : Labels n, r < B.card → R B ≤ r →
    ∃ A, (r,A) ∈ S ∧ B ⊆ A

noncomputable def seeds (n m : ℕ) : Family n :=
  ((Finset.Ico 2 m).sigma fun r => (Finset.univ : Labels n).powersetCard r).toList.map
    (fun q => (q.1,q.2))

lemma mem_seeds {n m : ℕ} {q : Tag n} :
    q ∈ seeds n m ↔ 2 ≤ q.1 ∧ q.1 < m ∧ q.2.card = q.1 := by
  rcases q with ⟨r,A⟩
  simp [seeds, Finset.mem_powersetCard, and_assoc]
  omega

def keep {n : ℕ} (m : ℕ) (q : Tag n) : Family n :=
  if q.1 < m ∧ q.1 < q.2.card then [q] else []

lemma mem_keep {m n : ℕ} {q u : Tag n} :
    u ∈ keep m q ↔ u = q ∧ q.1 < m ∧ q.1 < q.2.card := by
  by_cases h : q.1 < m ∧ q.1 < q.2.card
  · simp [keep,h]
  · simp only [keep,if_neg h,List.not_mem_nil,false_iff]
    exact fun hh => h hh.2

def child {n : ℕ} (p : Move n) (q : Tag n) : Tag n := (q.1,step p q.2)
def promoted {n : ℕ} (p : Move n) (q : Tag n) : Tag n := (q.1+1,insert p.val.1 q.2)

noncomputable def next {n : ℕ} (m : ℕ) (p : Move n) (S : Family n) : Family n :=
  S.flatMap (fun q => keep m (child p q) ++ keep m (promoted p q)) ++
    (seeds n m).flatMap (fun q => keep m (child p q))

lemma next_valid {n m : ℕ} {R : RankState n} {S : Family n}
    (hR : Good R) (hS : Valid m R S) (p : Move n) : Valid m (update R p) (next m p S) := by
  intro u hu
  simp only [next, List.mem_append, List.mem_flatMap, mem_keep] at hu
  rcases hu with ⟨q,hq,⟨rfl,hm,hc⟩ | ⟨rfl,hm,hc⟩⟩ | ⟨q,hq,rfl,hm,hc⟩
  · obtain ⟨h₂,_,_,h⟩ := hS q hq
    exact ⟨h₂,hm,hc,step_rank p q.2 h⟩
  · obtain ⟨h₂,_,_,h⟩ := hS q hq
    exact ⟨by dsimp [promoted]; omega,hm,hc,add_rank p q.2 h⟩
  · obtain ⟨h₂,_,hr⟩ := mem_seeds.mp hq
    exact ⟨h₂,hm,hc,step_rank p q.2 (fun B hB => (hR B).2.trans ((Finset.card_le_card hB).trans_eq hr))⟩

lemma next_cover {n m : ℕ} {R : RankState n} {S : Family n}
    (hR : Good R) (hS : Cover m R S) (p : Move n) : Cover m (update R p) (next m p S) := by
  intro r hr hm B hcard hB
  let z := p.val.1
  let x := p.val.2.1
  let y := p.val.2.2
  have hnatur (C : Labels n) (hc : r ≤ C.card) (hC : R C ≤ r)
      (hs : B.erase z ⊆ C) (hp : z ∈ B → x ∈ C ∧ y ∈ C) :
      ∃ A, (r,A) ∈ next m p S ∧ B ⊆ A := by
    obtain ⟨A,hA,hCA⟩ : ∃ A, ((r,A) ∈ S ∨ (r,A) ∈ seeds n m) ∧ C ⊆ A := by
      by_cases he : C.card = r
      · exact ⟨C,Or.inr (mem_seeds.mpr ⟨hr,hm,he⟩),Finset.Subset.rfl⟩
      · obtain ⟨A,hA,hs⟩ := hS r hr hm C (by omega) hC
        exact ⟨A,Or.inl hA,hs⟩
    have hsub : B ⊆ step p A := by
      intro b hb
      by_cases hxy : x ∈ A ∧ y ∈ A
      · change b ∈ if x ∈ A ∧ y ∈ A then insert z A else A.erase z
        rw [if_pos hxy]
        by_cases hbz : b = z
        · simp [hbz]
        · exact Finset.mem_insert_of_mem (hCA (hs (Finset.mem_erase.mpr ⟨hbz,hb⟩)))
      · have hbz : b ≠ z := by
          intro e
          have hh := hp (e ▸ hb)
          exact hxy ⟨hCA hh.1,hCA hh.2⟩
        change b ∈ if x ∈ A ∧ y ∈ A then insert z A else A.erase z
        rw [if_neg hxy]
        exact Finset.mem_erase.mpr ⟨hbz,hCA (hs (Finset.mem_erase.mpr ⟨hbz,hb⟩))⟩
    have hk : (r,step p A) ∈ keep m (child p (r,A)) :=
      mem_keep.mpr ⟨rfl,hm,hcard.trans_le (Finset.card_le_card hsub)⟩
    refine ⟨step p A, ?_, hsub⟩
    rcases hA with hA | hA
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨(r,A),hA,List.mem_append_left _ hk⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(r,A),hA,hk⟩)
  by_cases hz : z ∈ B
  · rw [update,if_pos (show p.val.1 ∈ B from hz)] at hB
    change min (R (B.erase z)+1) (R (insert x (insert y (B.erase z)))) ≤ r at hB
    have he := Finset.card_erase_add_one hz
    rcases min_le_iff.mp hB with hb | hb
    · have h₂ := (hR (B.erase z)).1
      have h₂' : 2 ≤ r-1 := by omega
      obtain ⟨A,hA,hBA⟩ := hS (r-1) h₂' (by omega) (B.erase z) (by omega) (by omega)
      have hsub : B ⊆ insert z A := by
        intro b hb'
        by_cases hh : b = z
        · simp [hh]
        · exact Finset.mem_insert_of_mem (hBA (Finset.mem_erase.mpr ⟨hh,hb'⟩))
      have ht : r-1+1 = r := by omega
      refine ⟨insert z A, List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨(r-1,A),hA,List.mem_append_right _ (mem_keep.mpr ?_)⟩),hsub⟩
      exact ⟨by simp [promoted,z,ht],by simpa [promoted,ht] using hm,
        by simpa [promoted,z,ht] using hcard.trans_le (Finset.card_le_card hsub)⟩
    · have hsub : B.erase z ⊆ insert x (insert y (B.erase z)) :=
        (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
      apply hnatur _ ((show r ≤ (B.erase z).card by omega).trans (Finset.card_le_card hsub)) hb hsub
      intro _
      exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  · have hh : R B ≤ r := by simpa [update,z,hz] using hB
    exact hnatur B hcard.le hh (Finset.erase_subset _ _) (fun h => (hz h).elim)

-- The drift of each set pays for its promotion to the next rank bound.
noncomputable def wt {n : ℕ} (m : ℕ) (q : Tag n) : ℝ :=
  L n ^ (m-1-q.1) * W n q.2.card

noncomputable def mass {n : ℕ} (m : ℕ) (S : Family n) : ℝ := (S.map (wt m)).sum

lemma L_pos {n : ℕ} (hn : 3 ≤ n) : 0 < L n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold L
  positivity

lemma wt_nonneg {n m : ℕ} (q : Tag n) : 0 ≤ wt m q :=
  mul_nonneg (pow_nonneg (by unfold L; positivity) _) (W_nonneg _ _)

lemma list_sum_le {α : Type*} (s : List α) (f g : α → ℝ)
    (h : ∀ a ∈ s, f a ≤ g a) : (s.map f).sum ≤ (s.map g).sum := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h _ (by simp)) (ih fun b hb => h _ (by simp [hb]))

lemma list_single_le {α : Type*} (s : List α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) {a : α} (ha : a ∈ s) : f a ≤ (s.map f).sum := by
  induction s with
  | nil => simp at ha
  | cons b s ih =>
    simp only [List.mem_cons] at ha
    simp only [List.map_cons, List.sum_cons]
    rcases ha with rfl | ha
    · have h := list_sum_le s (fun _ => 0) f (fun a _ => hf a)
      simpa using add_le_add_left h (f a)
    · linarith [ih ha, hf b]

lemma mass_append {n m : ℕ} (S T : Family n) :
    mass m (S ++ T) = mass m S + mass m T := by simp [mass, List.sum_append]

lemma mass_flatMap {n m : ℕ} (S : Family n) (f : Tag n → Family n) :
    mass m (S.flatMap f) = (S.map fun q => mass m (f q)).sum := by
  induction S with
  | nil => rfl
  | cons a S ih => simp [List.flatMap_cons, mass_append, ih]

lemma mass_keep {n m : ℕ} (q : Tag n) : mass m (keep m q) ≤ wt m q := by
  by_cases h : q.1 < m ∧ q.1 < q.2.card
  · simp [keep, h, mass]
  · simpa [keep, h, mass] using wt_nonneg (m := m) q

lemma av_list {n : ℕ} {α : Type*} (s : List α) (f : α → Move n → ℝ) :
    av (fun p => (s.map fun q => f q p).sum) = (s.map fun q => av (f q)).sum := by
  induction s with
  | nil => simp [av, average]
  | cons q s ih => simp only [List.map_cons, List.sum_cons, av_add, ih]

lemma W_mono {n a b : ℕ} (hn : 3 ≤ n) (ha : 2 ≤ a) (hab : a ≤ b) : W n a ≤ W n b :=
  (monotoneOn_nat_Ici_of_le_succ (f := W n) (fun _ hi => W_grow hn hi)) ha (ha.trans hab) hab

lemma mass_child {n m : ℕ} (p : Move n) (q : Tag n) :
    mass m (keep m (child p q)) ≤ L n^(m-1-q.1) * W n (step p q.2).card :=
  mass_keep (child p q)

lemma mass_promoted {n m : ℕ} (hn : 3 ≤ n) (p : Move n) (q : Tag n)
    (hk : 2 ≤ q.2.card) :
    mass m (keep m (promoted p q)) ≤ L n^(m-1-q.1) * (W n (q.2.card+1) / L n) := by
  by_cases hr : q.1+1 < m
  · refine (mass_keep _).trans ?_
    have hW : W n (insert p.val.1 q.2).card ≤ W n (q.2.card+1) :=
      W_mono hn (hk.trans (Finset.card_le_card (Finset.subset_insert _ _))) (Finset.card_insert_le _ _)
    have hL := L_pos hn
    have he : m-1-q.1 = (m-1-(q.1+1))+1 := by omega
    unfold wt promoted
    dsimp only
    rw [he, pow_succ]
    calc
      _ ≤ L n^(m-1-(q.1+1)) * W n (q.2.card+1) :=
        mul_le_mul_of_nonneg_left hW (pow_nonneg hL.le _)
      _ = _ := by field_simp [hL.ne']
  · have h : ¬((promoted p q).1 < m ∧ (promoted p q).1 < (promoted p q).2.card) :=
      fun h => hr h.1
    simp only [keep, if_neg h, mass, List.map_nil, List.sum_nil]
    exact mul_nonneg (pow_nonneg (L_pos hn).le _) (div_nonneg (W_nonneg _ _) (L_pos hn).le)

lemma per_tag {n m : ℕ} (hn : 3 ≤ n) (q : Tag n) (hk : 2 ≤ q.2.card)
    (hkn : q.2.card < n) :
    av (fun p => mass m (keep m (child p q) ++ keep m (promoted p q))) ≤ wt m q := by
  calc
    _ ≤ av (fun p => L n^(m-1-q.1) *
        (W n (step p q.2).card + W n (q.2.card+1) / L n)) := by
      apply av_mono
      intro p
      rw [mass_append, mul_add]
      exact add_le_add (mass_child p q) (mass_promoted hn p q hk)
    _ ≤ _ := by
      rw [av_mul, av_add, av_const hn]
      exact mul_le_mul_of_nonneg_left (lower_drift hn q.2 hk hkn) (pow_nonneg (L_pos hn).le _)

noncomputable def J (n m : ℕ) : ℝ := L n ^ (m-1) * (2*(n : ℝ))^(m-3)

lemma J_pos {n m : ℕ} (hn : 3 ≤ n) : 0 < J n m := by
  have h := L_pos hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold J
  positivity

lemma seed_one {n m r : ℕ} (hmn : m < n) (hr : 2 ≤ r) (hrm : r < m) :
    (Nat.choose n r : ℝ) * (L n^(m-1-r) * W n (r+1)) ≤ J n m / n := by
  have hn : 3 ≤ n := by omega
  have hL := L_pos hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hp' : (1 : ℝ) ≤ 2*n := by linarith
  have hw := W_small hn (show 2 ≤ r+1 by omega) (show r+1 ≤ n by omega)
  have hc : (Nat.choose n r : ℝ) ≤ (n : ℝ)^r := by exact_mod_cast Nat.choose_le_pow n r
  have he : (r+1)-2 = (r-2)+1 := by omega
  rw [he, pow_succ] at hw
  have hW : W n (r+1) ≤ (2*(n : ℝ))^(m-3) * (2*n) :=
    hw.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp' (by omega)) (by positivity))
  have hlarge : (n : ℝ)^r * (2*n) * n ≤ L n^r := by
    have h₃ : (1 : ℝ) ≤ (n : ℝ)^3 := one_le_pow₀ (by linarith)
    have hpow : 2*(n : ℝ)^2 ≤ (2*(n : ℝ)^3)^r := by
      calc
        _ ≤ (2*(n : ℝ)^3)^1 := by
          rw [pow_one]
          nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ)-1 by linarith) (sq_nonneg (n : ℝ))]
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
    have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (n : ℝ)^r by positivity)
    rw [← mul_pow, show (n : ℝ)*(2*n^3)=L n by unfold L; ring] at h
    linarith only [h, show (n : ℝ)^r * (2*n) * n = (n : ℝ)^r*(2*n^2) by ring]
  apply (le_div_iff₀ hp).mpr
  calc
    _ ≤ ((n : ℝ)^r * (L n^(m-1-r) * ((2*(n : ℝ))^(m-3) * (2*n)))) * n := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hc (mul_le_mul_of_nonneg_left hW (pow_nonneg hL.le _))
          (mul_nonneg (pow_nonneg hL.le _) (W_nonneg _ _)) (by positivity)) hp.le
    _ = ((n : ℝ)^r * (2*n) * n) * (L n^(m-1-r) * (2*(n : ℝ))^(m-3)) := by ring
    _ ≤ L n^r * (L n^(m-1-r) * (2*(n : ℝ))^(m-3)) :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = J n m := by rw [J, ← mul_assoc, ← pow_add, show r+(m-1-r)=m-1 by omega]

lemma seed_bound {n m : ℕ} (hm : 3 ≤ m) (hmn : m < n) (p : Move n) :
    mass m ((seeds n m).flatMap (fun q => keep m (child p q))) ≤ J n m := by
  have hn : 3 ≤ n := by omega
  have hL := L_pos hn
  rw [mass_flatMap]
  calc
    _ ≤ ((seeds n m).map fun q => L n^(m-1-q.1) * W n (q.1+1)).sum := by
      apply list_sum_le
      intro q hq
      obtain ⟨hr,hm,hc⟩ := mem_seeds.mp hq
      refine (mass_child p q).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hL.le _))
      by_cases hh : 2 ≤ (step p q.2).card
      · apply W_mono hn hh
        rw [step_card, hc]
        split_ifs <;> omega
      · simpa [W, hh] using W_nonneg n (q.1+1)
    _ = ∑ r ∈ Finset.Ico 2 m, (Nat.choose n r : ℝ) * (L n^(m-1-r) * W n (r+1)) := by
      simp only [seeds, List.map_map, Function.comp_def, Finset.sum_map_toList, Finset.sum_sigma]
      simp [Finset.card_powersetCard]
    _ ≤ (Finset.Ico 2 m).card • (J n m / (n : ℝ)) := by
      exact Finset.sum_le_card_nsmul _ _ _ (fun r hr =>
        seed_one hmn (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2)
    _ ≤ _ := by
      have hh : (Finset.Ico 2 m).card ≤ n := by
        have ht := Finset.card_le_card (show Finset.Ico 2 m ⊆ Finset.range n from
          fun r hr => Finset.mem_range.mpr ((Finset.mem_Ico.mp hr).2.trans hmn))
        simpa using ht
      have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [nsmul_eq_mul]
      calc
        _ ≤ (n : ℝ) * (J n m / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (div_nonneg (J_pos hn).le hp.le)
        _ = _ := by field_simp [hp.ne']

lemma mass_next {n m : ℕ} (hm : 3 ≤ m) (hmn : m < n) {R : RankState n} {S : Family n}
    (hS : Valid m R S) (hR : m ≤ R Finset.univ) :
    av (fun p => mass m (next m p S)) ≤ mass m S + J n m := by
  have hn : 3 ≤ n := by omega
  simp only [next, mass_append, av_add, mass_flatMap, av_list]
  apply add_le_add
  · apply list_sum_le
    intro q hq
    obtain ⟨h₂,hr,hq',hqR⟩ := hS q hq
    have hc : q.2.card ≤ n := by simpa using Finset.card_le_univ q.2
    have hlt : q.2.card < n := by
      by_contra hh
      have he : q.2 = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by simpa using (show n ≤ q.2.card by omega))
      have ht := hqR Finset.univ (by rw [he])
      omega
    simpa only [mass_append, av_add] using per_tag (m := m) hn q (by omega) hlt
  · have hh := (av_mono (fun p => seed_bound hm hmn p)).trans_eq (av_const hn _)
    simpa only [mass_flatMap, av_list] using hh

lemma lower_cap {n m : ℕ} (hm : 3 ≤ m) (hmn : m < n)
    (t : ℕ) (R : RankState n) (S : Family n)
    (hR : Good R) (hV : Valid m R S) (hC : Cover m R S) :
    (t : ℝ) * (1 - mass m S / W n n) - (t : ℝ)^2 * (J n m / W n n) ≤ cappedMean m t R := by
  have hn : 3 ≤ n := by omega
  have hw : 0 < W n n := W_pos hn (by omega)
  have hj : 0 ≤ J n m / W n n := div_nonneg (J_pos hn).le hw.le
  induction t generalizing R S with
  | zero => simp [cappedMean]
  | succ t ih =>
    rw [cappedMean, Nat.cast_succ]
    by_cases h : R Finset.univ < m
    · rw [if_pos h]
      obtain ⟨A,hA,hsub⟩ := hC (m-1) (by omega) (by omega) Finset.univ (by simp; omega) (by omega)
      have he : A = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) hsub
      subst A
      have hv := list_single_le S (wt m) wt_nonneg hA
      have hv' : W n n ≤ mass m S := by simpa [wt,mass] using hv
      have hbad : 1 - mass m S / W n n ≤ 0 := by
        have := (le_div_iff₀ hw).mpr (show 1 * W n n ≤ mass m S by simpa using hv')
        linarith
      exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hbad).trans
        (mul_nonneg (sq_nonneg _) hj))
    · rw [if_neg h]
      have hmass := mass_next hm hmn hV (by omega : m ≤ R Finset.univ)
      have hmass' := div_le_div_of_nonneg_right hmass hw.le
      have hn' : 0 ≤ (t : ℝ) := by positivity
      have ht := mul_le_mul_of_nonneg_left hmass' hn'
      have hnon : 0 ≤ mass m S / W n n := by
        apply div_nonneg _ hw.le
        have hh := list_sum_le S (fun _ => 0) (wt m) (fun a _ => wt_nonneg a)
        simpa [mass] using hh
      have hnon' := mul_nonneg hn' hj
      have hmid :
          (av fun p => (t : ℝ) * (1-mass m (next m p S)/W n n) - (t : ℝ)^2*(J n m/W n n)) ≤
            av (fun p => cappedMean m t (update R p)) := by
        apply av_mono
        intro p
        exact ih _ _ (good_update hR p) (next_valid hR hV p) (next_cover hR hC p)
      change _ ≤ 1 + av (fun p => cappedMean m t (update R p))
      refine le_trans ?_ (add_le_add_right hmid 1)
      have hdiv : av (fun p => mass m (next m p S) / W n n) =
          av (fun p => mass m (next m p S)) / W n n := by
        simpa only [div_eq_mul_inv, mul_comm] using
          av_mul (W n n)⁻¹ (fun p => mass m (next m p S))
      rw [av_sub, av_mul, av_sub, av_const hn, hdiv, av_const hn]
      rw [add_div] at ht
      nlinarith only [ht, hnon, hnon', hj]

lemma lower_bound {m n : ℕ} (hm : 3 ≤ m) (hmn : m < n) {μ : ℝ}
    (hμ : IsLUB (Set.range (fun t => cappedMean m t (uniform m n))) μ) :
    lowerEstimate m n ≤ μ := by
  have hn : 3 ≤ n := by omega
  have hw : 0 < W n n := W_pos hn (by omega)
  have hj : 0 < J n m := J_pos hn
  have hL : lowerEstimate m n = W n n / (32 * J n m) := by
    unfold lowerEstimate W J L
    rw [if_pos (show 2 ≤ n by omega), show n+n-4=2*n-4 by omega]
    ring
  rw [hL]
  have hcap (t : ℕ) : (t : ℝ) - (t : ℝ)^2*(J n m / W n n) ≤ μ := by
    have hh := lower_cap hm hmn t (uniform m n) [] (good_uniform (by omega))
      (by simp [Valid]) (by
        intro r _ hr B hB hR
        unfold uniform at hR
        omega)
    simp only [mass,List.map_nil,List.sum_nil,zero_div,sub_zero,mul_one] at hh
    exact hh.trans (hμ.1 (Set.mem_range_self t))
  have hone : 1 ≤ μ := by
    have hh := hμ.1 (Set.mem_range_self (f := fun t => cappedMean m t (uniform m n)) 1)
    have h0 : ¬ uniform m n Finset.univ < m := by simp [uniform, min_eq_left hmn.le]
    simpa [cappedMean, h0, average] using hh
  let x := W n n / (2 * J n m)
  have hx : 0 ≤ x := div_nonneg hw.le (by positivity)
  have he : W n n / (32 * J n m) = x / 16 := by
    dsimp [x]
    ring
  rw [he]
  by_cases hs : x ≤ 2
  · linarith
  · let t := ⌊x⌋₊
    have ht : (t : ℝ) ≤ x := Nat.floor_le hx
    have ht' : x < (t : ℝ) + 1 := Nat.lt_floor_add_one x
    have hr : (t : ℝ) * (J n m / W n n) ≤ 1/2 := by
      refine (mul_le_mul_of_nonneg_right ht (div_nonneg hj.le hw.le)).trans_eq ?_
      dsimp [x]
      field_simp [hw.ne',hj.ne']
    have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ (t : ℝ) by positivity)
    nlinarith only [hh, hcap t, ht', hs]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_201527.main := by
  open OMA.S_mo_201527 OMA_Helpers in
  intro m n hm hmn
  let S := Set.range (fun t => cappedMean m t (uniform m n))
  have hu : upperEstimate m n ∈ upperBounds S := by
    rintro _ ⟨t,rfl⟩
    exact upper_bound hm hmn t
  have hS : IsLUB S (sSup S) := isLUB_csSup ⟨_,Set.mem_range_self 0⟩ ⟨_,hu⟩
  exact ⟨sSup S,hS,lower_bound hm hmn hS,hS.2 hu⟩
