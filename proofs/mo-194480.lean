import OMAStatements.S_mo_194480
import Mathlib
-- Credit: @pankajarm
open Finset OMA.S_mo_194480

namespace OMA.P194480

/-- prefix sums of the Mellin transform -/
def Cf {K : Type*} [Field K] (r : K) (k : ℤ) : K :=
  if 1 ≤ k then r ^ (k.toNat - 1) / 2 else -(r ^ (-k).toNat) / 2

section
variable {K : Type*} [Field K] [CharZero K]

lemma Cf_pos (r : K) (k : ℕ) : Cf r ((k : ℤ) + 1) = r ^ k / 2 := by
  unfold Cf
  rw [if_pos (by omega), show ((k : ℤ) + 1).toNat - 1 = k by omega]

lemma Cf_neg (r : K) (k : ℕ) : Cf r (-(k : ℤ)) = -(r ^ k) / 2 := by
  unfold Cf
  rw [if_neg (by omega)]
  try (congr 3; omega)

lemma mellin_pos (r : K) (k : ℕ) : plancherelMellin r ((k : ℤ) + 1) = -(1 - r) / 2 * r ^ k := by
  unfold plancherelMellin
  rw [if_neg (by omega), show ((k : ℤ) + 1).natAbs - 1 = k by omega]

lemma mellin_neg (r : K) (k : ℕ) :
    plancherelMellin r (-((k : ℤ) + 1)) = -(1 - r) / 2 * r ^ k := by
  unfold plancherelMellin
  rw [if_neg (by omega), show (-((k : ℤ) + 1)).natAbs - 1 = k by omega]

lemma mellin_zero (r : K) : plancherelMellin r 0 = 1 := by
  simp [plancherelMellin]

lemma step (r : K) (k : ℤ) : plancherelMellin r k = Cf r (k + 1) - Cf r k := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · cases n with
    | zero =>
      have h1 := Cf_pos r 0
      have h2 := Cf_neg r 0
      simp only [Nat.cast_zero, zero_add, neg_zero, pow_zero] at h1 h2 ⊢
      rw [h1, h2, mellin_zero]; ring
    | succ n =>
      have h1 := Cf_pos r (n + 1)
      have h2 := Cf_pos r n
      push_cast at h1 ⊢
      rw [h1, h2, mellin_pos]; ring
  · cases n with
    | zero =>
      have h1 := Cf_pos r 0
      have h2 := Cf_neg r 0
      simp only [Nat.cast_zero, zero_add, neg_zero, pow_zero] at h1 h2 ⊢
      rw [h1, h2, mellin_zero]; ring
    | succ n =>
      have h1 := Cf_neg r n
      have h2 := Cf_neg r (n + 1)
      push_cast at h2 ⊢
      rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring, h1, h2, mellin_neg]; ring

lemma sum_shift (r : K) (t : ℕ) (a j : ℤ) :
    ∑ i ∈ Icc a (a + t), plancherelMellin r (i + j) = Cf r (a + t + j + 1) - Cf r (a + j) := by
  induction t with
  | zero =>
    simp [step]
  | succ t ih =>
    rw [show a + ((t + 1 : ℕ) : ℤ) = (a + t) + 1 by push_cast; ring,
      ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), ih,
      step]
    ring_nf

/-- auxiliary T -/
def Tf (r : K) (k : ℤ) : K := Cf r (k + 1) - r * Cf r k
/-- auxiliary U -/
def Uf (r : K) (k : ℤ) : K := r * Cf r (k + 1) - Cf r k

lemma Tf_pos (r : K) (k : ℤ) (hk : 1 ≤ k) : Tf r k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
  unfold Tf
  rw [show (m : ℤ) + 1 + 1 = ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring, Cf_pos, Cf_pos]
  ring

lemma Uf_neg (r : K) (k : ℤ) (hk : k ≤ -1) : Uf r k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -((m : ℤ) + 1) := ⟨(-k - 1).toNat, by omega⟩
  unfold Uf
  rw [show -((m : ℤ) + 1) + 1 = -(m : ℤ) by ring,
    show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, Cf_neg, Cf_neg]
  ring

lemma Tf_zero (r : K) : Tf r 0 = (1 + r) / 2 := by
  have h1 := Cf_pos r 0
  have h2 := Cf_neg r 0
  simp only [Nat.cast_zero, zero_add, neg_zero, pow_zero] at h1 h2
  unfold Tf; rw [zero_add, h1, h2]; ring

lemma Uf_zero (r : K) : Uf r 0 = (1 + r) / 2 := by
  have h1 := Cf_pos r 0
  have h2 := Cf_neg r 0
  simp only [Nat.cast_zero, zero_add, neg_zero, pow_zero] at h1 h2
  unfold Uf; rw [zero_add, h1, h2]; ring

lemma coeff_out (r : K) (n : ℕ) (k : ℤ) (hk : k ∉ Icc (-(n : ℤ)) n) :
    macdonaldCoeff r n k = 0 := by
  rw [Finset.mem_Icc] at hk
  unfold macdonaldCoeff
  split_ifs <;> first | rfl | omega

lemma coeff_in (r : K) (n : ℕ) (hn : 1 ≤ n) (k : ℤ) (hk : k ∈ Icc (-(n : ℤ)) n) :
    macdonaldCoeff r n k =
      (1 - r) + ((if k = n then r else 0) + (if k = -(n : ℤ) then r else 0)) := by
  rw [Finset.mem_Icc] at hk
  unfold macdonaldCoeff
  split_ifs <;> first | omega | ring

/-- the convolution of μ̂ with Φ_n -/
noncomputable def Sf (r : K) (n : ℕ) (j : ℤ) : K :=
  ∑ i ∈ Icc (-(n : ℤ)) n, macdonaldCoeff r n i * plancherelMellin r (i + j)

lemma Sf_eq (r : K) (n : ℕ) (hn : 1 ≤ n) (j : ℤ) :
    Sf r n j = Tf r (j + n) + Uf r (j - n) := by
  unfold Sf
  rw [Finset.sum_congr rfl (fun k hk => by rw [coeff_in r n hn k hk])]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    ← Finset.mul_sum]
  have hmem1 : (n : ℤ) ∈ Icc (-(n : ℤ)) n := by simp
  have hmem2 : -(n : ℤ) ∈ Icc (-(n : ℤ)) n := by simp
  rw [if_pos hmem1, if_pos hmem2]
  have hs := sum_shift r (2 * n) (-(n : ℤ)) j
  rw [show -(n : ℤ) + ((2 * n : ℕ) : ℤ) = n by push_cast; ring] at hs
  rw [hs, step r (n + j), step r (-n + j)]
  unfold Tf Uf
  ring_nf

lemma Sf_zero_n (r : K) (j : ℤ) : Sf r 0 j = (1 + r) * plancherelMellin r j := by
  unfold Sf
  simp [macdonaldCoeff]

lemma Sf_vanish (r : K) (n : ℕ) (hn : 1 ≤ n) (j : ℤ) (hj1 : -(n : ℤ) < j) (hj2 : j < n) :
    Sf r n j = 0 := by
  rw [Sf_eq r n hn, Tf_pos r _ (by omega), Uf_neg r _ (by omega)]
  ring

lemma pair_eq (r : K) (m : ℕ) : plancherelPair r m (macdonaldCoeff r m) = Sf r m 0 := by
  unfold plancherelPair Sf
  simp

lemma part4a (r : K) (m : ℕ) :
    plancherelPair r m (macdonaldCoeff r m) = (if m = 0 then 1 + r else 0) := by
  rw [pair_eq]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Sf_zero_n, mellin_zero]; simp
  · rw [Sf_eq r m hm, Tf_pos r _ (by omega), Uf_neg r _ (by omega), if_neg (by omega)]
    ring

/-- bilinear form -/
noncomputable def Bf (r : K) (m n : ℕ) : K :=
  ∑ j ∈ Icc (-(m : ℤ)) m, macdonaldCoeff r m j * Sf r n j

lemma Bf_symm (r : K) (m n : ℕ) : Bf r m n = Bf r n m := by
  unfold Bf Sf
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [add_comm j i]; ring

lemma inner_shift (r : K) (m n : ℕ) (j : ℤ) (hj : j ∈ Icc (-(m : ℤ)) m) :
    ∑ k ∈ Icc (-((m + n : ℕ) : ℤ)) ((m + n : ℕ) : ℤ),
        macdonaldCoeff r n (k - j) * plancherelMellin r k = Sf r n j := by
  unfold Sf
  rw [Finset.mem_Icc] at hj
  have hmap : ∑ i ∈ Icc (-(n : ℤ)) n, macdonaldCoeff r n i * plancherelMellin r (i + j) =
      ∑ k ∈ (Icc (-(n : ℤ)) n).map (addRightEmbedding j),
        macdonaldCoeff r n (k - j) * plancherelMellin r k := by
    rw [Finset.sum_map]
    simp
  rw [hmap, Finset.map_add_right_Icc]
  symm
  apply Finset.sum_subset
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    push_cast
    omega
  · intro k _ hk
    rw [coeff_out r n (k - j) (by simp only [Finset.mem_Icc] at hk ⊢; omega), zero_mul]

lemma part4b_B (r : K) (m n : ℕ) :
    plancherelPair r (m + n) (laurentMul (macdonaldCoeff r m) (macdonaldCoeff r n) m) =
      Bf r m n := by
  unfold plancherelPair laurentMul Bf
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [← inner_shift r m n j hj, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

lemma Bf_n0 (r : K) (m : ℕ) : Bf r m 0 = (1 + r) * (if m = 0 then 1 + r else 0) := by
  rw [← part4a, pair_eq, Sf]
  unfold Bf
  simp only [Sf_zero_n, Finset.mul_sum, add_zero]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

lemma Bf_lt (r : K) (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) : Bf r m n = 0 := by
  unfold Bf
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [Sf_vanish r n (by omega) j (by omega) (by omega), mul_zero]

lemma Bf_eq (r : K) (n : ℕ) (hn : 1 ≤ n) : Bf r n n = 1 + r := by
  unfold Bf
  rw [Finset.sum_eq_add_of_mem (n : ℤ) (-(n : ℤ)) (by simp) (by simp) (by omega)]
  · rw [Sf_eq r n hn, Sf_eq r n hn]
    rw [show (n : ℤ) - n = 0 by ring, show -(n : ℤ) + n = 0 by ring, Tf_zero, Uf_zero,
      Tf_pos r _ (by omega), Uf_neg r _ (by omega)]
    unfold macdonaldCoeff
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    ring
  · intro c hc hc2
    rw [Finset.mem_Icc] at hc
    rw [Sf_vanish r n hn c (by omega) (by omega), mul_zero]

lemma part4b (r : K) (m n : ℕ) :
    plancherelPair r (m + n) (laurentMul (macdonaldCoeff r m) (macdonaldCoeff r n) m) =
      if m = n then (if m = 0 then (1 + r) ^ 2 else 1 + r) else 0 := by
  rw [part4b_B]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Bf_n0]
    by_cases hm : m = 0
    · subst hm; simp; ring
    · simp [hm]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Bf_symm, Bf_n0, if_neg (by omega), if_neg (by omega)]; ring
  rcases lt_trichotomy m n with h | rfl | h
  · rw [Bf_lt r m n hm h, if_neg (by omega)]
  · rw [Bf_eq r m hm, if_pos rfl, if_neg (by omega)]
  · rw [Bf_symm, Bf_lt r n m hn h, if_neg (by omega)]

lemma part3 (r : K) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), plancherelMellin r n = r ^ N := by
  have hs := sum_shift r (2 * N) (-(N : ℤ)) 0
  rw [show -(N : ℤ) + ((2 * N : ℕ) : ℤ) = N by push_cast; ring] at hs
  simp only [add_zero] at hs
  rw [hs, Cf_pos, Cf_neg]
  ring

lemma part1 (r : K) (n : ℤ) :
    (1 + r ^ 2) * plancherelMellin r n -
        r * (plancherelMellin r (n - 1) + plancherelMellin r (n + 1)) =
      if n = 0 then 1 + r else if n.natAbs = 1 then -(1 + r) / 2 else 0 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rcases m with _ | _ | m
    · have h1 := mellin_neg r 0
      have h2 := mellin_pos r 0
      simp only [Nat.cast_zero, zero_add, pow_zero] at h1 h2 ⊢
      rw [show (0 : ℤ) - 1 = -1 by ring, h1, h2, mellin_zero, if_pos trivial]; ring
    · have h2 := mellin_pos r 1
      have h1 := mellin_pos r 0
      simp only [Nat.cast_zero, zero_add, pow_zero, Nat.cast_one] at h1 h2 ⊢
      rw [show (1 : ℤ) - 1 = 0 by norm_num, h1, h2, mellin_zero, if_neg (by norm_num),
        if_pos (by norm_num)]
      ring
    · rw [show ((m + 1 + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
        show ((m + 1 : ℕ) : ℤ) + 1 - 1 = (m : ℤ) + 1 by push_cast; ring,
        show ((m + 1 : ℕ) : ℤ) + 1 + 1 = ((m + 2 : ℕ) : ℤ) + 1 by push_cast; ring,
        mellin_pos, mellin_pos, mellin_pos, if_neg (by omega), if_neg (by omega)]
      ring
  · rcases m with _ | _ | m
    · have h1 := mellin_neg r 0
      have h2 := mellin_pos r 0
      simp only [Nat.cast_zero, zero_add, pow_zero, neg_zero] at h1 h2 ⊢
      rw [show (0 : ℤ) - 1 = -1 by ring, h1, h2, mellin_zero, if_pos trivial]; ring
    · have h2 := mellin_neg r 1
      have h1 := mellin_neg r 0
      simp only [Nat.cast_zero, zero_add, pow_zero, Nat.cast_one] at h1 h2 ⊢
      rw [show (-1 : ℤ) - 1 = -(1 + 1) by norm_num, show (-1 : ℤ) + 1 = 0 by norm_num, h1, h2, mellin_zero, if_neg (by norm_num),
        if_pos (by norm_num)]
      ring
    · rw [show -((m + 1 + 1 : ℕ) : ℤ) = -(((m + 1 : ℕ) : ℤ) + 1) by push_cast; ring,
        show -(((m + 1 : ℕ) : ℤ) + 1) + 1 = -((m : ℤ) + 1) by push_cast; ring,
        show -(((m + 1 : ℕ) : ℤ) + 1) - 1 = -(((m + 2 : ℕ) : ℤ) + 1) by push_cast; ring,
        mellin_neg, mellin_neg, mellin_neg, if_neg (by omega), if_neg (by omega)]
      ring

end

lemma uniq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (hr : |r| ≤ 1)
    (D : ℤ → K) (hD : ∀ n, (1 + r ^ 2) * D n - r * (D (n - 1) + D (n + 1)) = 0)
    (hlim : ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → |D n| < ε) : ∀ n, D n = 0 := by
  set E : ℤ → K := fun n => D (n + 1) - r * D n with hE
  have hrec : ∀ n, E n = r * E (n + 1) := by
    intro n
    have := hD (n + 1)
    simp only [hE, add_sub_cancel_right] at this ⊢
    linear_combination this
  have hmono : ∀ n (k : ℕ), |E n| ≤ |E (n + k)| := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans ?_
      rw [hrec (n + k), abs_mul, show n + ((k + 1 : ℕ) : ℤ) = n + k + 1 by push_cast; ring]
      exact mul_le_of_le_one_left (abs_nonneg _) hr
  have hE0 : ∀ n, E n = 0 := by
    intro n
    by_contra hne
    have hpos : 0 < |E n| / 2 := by positivity
    obtain ⟨N, hN⟩ := hlim _ hpos
    have h1 := hmono n (N + n.natAbs)
    have h2 := hN (n + (N + n.natAbs : ℕ)) (by omega)
    have h3 := hN (n + (N + n.natAbs : ℕ) + 1) (by omega)
    have h4 : |E (n + (N + n.natAbs : ℕ))| ≤
        |D (n + (N + n.natAbs : ℕ) + 1)| + |D (n + (N + n.natAbs : ℕ))| := by
      simp only [hE]
      refine (abs_sub _ _).trans (add_le_add (le_refl _) ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hr
    linarith
  have hD1 : ∀ n, D n = r * D (n - 1) := by
    intro n
    have := hE0 (n - 1)
    simp only [hE, sub_add_cancel] at this
    linear_combination this
  have hmono2 : ∀ n (k : ℕ), |D n| ≤ |D (n - k)| := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans ?_
      rw [hD1 (n - k), abs_mul, show n - ((k + 1 : ℕ) : ℤ) = n - k - 1 by push_cast; ring]
      exact mul_le_of_le_one_left (abs_nonneg _) hr
  intro n
  by_contra hne
  have hpos : 0 < |D n| := by positivity
  obtain ⟨N, hN⟩ := hlim _ hpos
  have h1 := hmono2 n (N + n.natAbs)
  have h2 := hN (n - (N + n.natAbs : ℕ)) (by omega)
  linarith

lemma mellin_lim {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
    (r : K) (hr : |r| < 1) :
    ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → |plancherelMellin r n| < ε := by
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one hε hr
  refine ⟨N0 + 1, fun n hn => ?_⟩
  unfold plancherelMellin
  rw [if_neg (by omega), abs_mul, abs_pow]
  have hr0 : 0 ≤ |r| := abs_nonneg r
  have hp : |r| ^ (n.natAbs - 1) ≤ |r| ^ N0 :=
    pow_le_pow_of_le_one hr0 hr.le (by omega)
  have hc : |-(1 - r) / 2| ≤ 1 := by
    rw [abs_div, abs_neg, abs_two, div_le_one (by norm_num)]
    have := abs_lt.mp hr
    rw [abs_le]; constructor <;> linarith
  calc |-(1 - r) / 2| * |r| ^ (n.natAbs - 1) ≤ 1 * |r| ^ N0 :=
        mul_le_mul hc hp (by positivity) (by norm_num)
    _ < ε := by rw [one_mul]; exact hN0

lemma part2 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
    (r : K) (hr : |r| < 1) (M : ℤ → K)
    (hM : ∀ n : ℤ, (1 + r ^ 2) * M n - r * (M (n - 1) + M (n + 1)) =
      if n = 0 then 1 + r else if n.natAbs = 1 then -(1 + r) / 2 else 0)
    (hlim : ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → |M n| < ε) :
    ∀ n : ℤ, M n = plancherelMellin r n := by
  have key := uniq r hr.le (fun n => M n - plancherelMellin r n) (by
    intro n
    have h1 := hM n
    have h2 := part1 r n
    linear_combination h1 - h2) (by
    intro ε hε
    obtain ⟨N1, h1⟩ := hlim (ε / 2) (by positivity)
    obtain ⟨N2, h2⟩ := mellin_lim r hr (ε / 2) (by positivity)
    refine ⟨N1 + N2, fun n hn => ?_⟩
    have a1 := h1 n (by omega)
    have a2 := h2 n (by omega)
    calc |M n - plancherelMellin r n| ≤ |M n| + |plancherelMellin r n| := abs_sub _ _
      _ < ε := by linarith)
  intro n
  have := key n
  linear_combination this

theorem full : type_of% @OMA.S_mo_194480.main := by
  refine ⟨fun r n => part1 r n, fun r hr M hM hlim => part2 r hr M hM hlim,
    fun r N => part3 r N, fun r m n => ⟨part4a r m, part4b r m n⟩⟩

end OMA.P194480

theorem OMA.solution : type_of% @OMA.S_mo_194480.main := OMA.P194480.full
