import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H2_R1_H1_R2
open Finset Filter Real

namespace E142R41R1Cover

lemma shift_free {B A : Set ℕ} {l : ℕ∞} (u c : ℕ) (hB : B.IsAPOfLengthFree l)
    (hA : ∀ x ∈ A, c ≤ x + u ∧ x + u - c ∈ B) : A.IsAPOfLengthFree l := by
  intro t ht hAP
  obtain ⟨a, d, hcard, rfl⟩ := hAP
  by_cases h0 : l = 0
  · simp [h0]
  have ha : a ∈ A := ht ⟨0, pos_iff_ne_zero.mpr h0, by simp⟩
  have hca := (hA a ha).1
  apply hB ((fun x => x + u - c) '' {x | ∃ n : ℕ, ∃ _ : (n : ℕ∞) < l, a + n • d = x})
  · rintro _ ⟨x, hx, rfl⟩
    exact (hA x (ht hx)).2
  · refine ⟨a + u - c, d, ?_, ?_⟩
    · refine Eq.trans ?_ hcard
      show Set.encard _ = Set.encard _
      apply Set.InjOn.encard_image
      intro x hx y hy hxy
      have h1 := (hA x (ht hx)).1
      have h2 := (hA y (ht hy)).1
      simp at hxy
      omega
    · ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, smul_eq_mul]
      constructor
      · rintro ⟨x, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by omega⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨a + n * d, ⟨n, hn, rfl⟩, by omega⟩

lemma cover_exists (N m r : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 N) (hm : S.card = m)
    (hineq : N * (2 * N - m) ^ r < (2 * N) ^ r) :
    ∃ f : Fin r → ℕ, ∀ x ∈ Icc 1 N, ∃ i, N ≤ x + f i ∧ x + f i - N ∈ S := by
  classical
  set T := range (2 * N) with hT
  set P := Fintype.piFinset (fun _ : Fin r => T) with hPdef
  by_contra hcon
  push_neg at hcon
  have hbad : ∀ x ∈ Icc 1 N,
      (T.filter (fun u => ¬ (N ≤ x + u ∧ x + u - N ∈ S))).card ≤ 2 * N - m := by
    intro x hx
    rw [mem_Icc] at hx
    have hsub : S.image (fun s => s + N - x) ⊆ T.filter (fun u => N ≤ x + u ∧ x + u - N ∈ S) := by
      intro u hu
      rw [mem_image] at hu
      obtain ⟨s, hs, rfl⟩ := hu
      have := mem_Icc.mp (hS hs)
      rw [mem_filter, hT, mem_range]
      refine ⟨by omega, by omega, ?_⟩
      have e : x + (s + N - x) - N = s := by omega
      rw [e]; exact hs
    have hinj : (S.image (fun s => s + N - x)).card = m := by
      rw [card_image_of_injOn, hm]
      intro a ha b hb hab
      have := mem_Icc.mp (hS ha)
      have := mem_Icc.mp (hS hb)
      simp only at hab
      omega
    have h1 := card_le_card hsub
    have h2 := card_filter_add_card_filter_not
      (s := T) (fun u => N ≤ x + u ∧ x + u - N ∈ S)
    have h3 : T.card = 2 * N := by simp [hT]
    omega
  have h1 : ∀ f ∈ P, 1 ≤ ((Icc 1 N).filter
      (fun x => ∀ i, ¬ (N ≤ x + f i ∧ x + f i - N ∈ S))).card := by
    intro f _
    obtain ⟨x, hx, hx'⟩ := hcon f
    apply card_pos.mpr
    refine ⟨x, mem_filter.mpr ⟨hx, fun i h => hx' i h.1 h.2⟩⟩
  have hP : ∀ x, P.filter (fun f => ∀ i, ¬ (N ≤ x + f i ∧ x + f i - N ∈ S)) =
      Fintype.piFinset (fun _ : Fin r => T.filter (fun u => ¬ (N ≤ x + u ∧ x + u - N ∈ S))) := by
    intro x
    ext f
    simp only [hPdef, mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact ⟨h1 i, h2 i⟩
    · intro h
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  have hPc : P.card = (2 * N) ^ r := by simp [hPdef, hT, Fintype.card_piFinset]
  have key : P.card ≤ N * (2 * N - m) ^ r := by
    calc P.card = ∑ f ∈ P, 1 := by simp
    _ ≤ ∑ f ∈ P, ((Icc 1 N).filter
          (fun x => ∀ i, ¬ (N ≤ x + f i ∧ x + f i - N ∈ S))).card := sum_le_sum h1
    _ = ∑ x ∈ Icc 1 N, (P.filter
          (fun f => ∀ i, ¬ (N ≤ x + f i ∧ x + f i - N ∈ S))).card := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ ∑ x ∈ Icc 1 N, (2 * N - m) ^ r := by
        apply sum_le_sum
        intro x hx
        rw [hP, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
        exact Nat.pow_le_pow_left (hbad x hx) r
    _ = N * (2 * N - m) ^ r := by simp
  rw [hPc] at key
  exact absurd key (not_le.mpr hineq)

lemma ineq (N m r : ℕ) (hm : 0 < m) (hmN : m ≤ N)
    (hr : 2 * N * log N < r * m) : N * (2 * N - m) ^ r < (2 * N) ^ r := by
  have hN' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set y : ℝ := m / (2 * N) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one (by positivity)]
    have : (m:ℝ) ≤ N := by exact_mod_cast hmN
    linarith
  have h2N : ((2 * N - m : ℕ) : ℝ) = 2 * N * (1 - y) := by
    rw [Nat.cast_sub (by omega), hy]
    push_cast
    field_simp
  rw [← Nat.cast_lt (α := ℝ)]
  have e1 : ((N * (2 * N - m) ^ r : ℕ) : ℝ) = N * (2 * N) ^ r * (1 - y) ^ r := by
    rw [Nat.cast_mul, Nat.cast_pow, h2N, mul_pow]; ring
  have e2 : (((2 * N) ^ r : ℕ) : ℝ) = (2 * N) ^ r := by push_cast; ring
  rw [e1, e2]
  have hexp : (1 - y) ^ r ≤ exp (-(r * y)) := by
    calc (1 - y) ^ r ≤ (exp (-y)) ^ r :=
          pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-y)]) r
    _ = exp (-(r * y)) := by rw [← exp_nat_mul]; ring_nf
  have hlog : log N < r * y := by
    rw [hy, mul_div_assoc', lt_div_iff₀ (by positivity)]
    linarith
  have hlt : (N:ℝ) * exp (-(r * y)) < 1 := by
    calc (N:ℝ) * exp (-(r * y)) < N * exp (-log N) := by
          gcongr
    _ = 1 := by rw [exp_neg, exp_log hN']; field_simp
  have hpow : (0:ℝ) < (2 * N) ^ r := by positivity
  calc (N:ℝ) * (2 * N) ^ r * (1 - y) ^ r ≤ N * (2 * N) ^ r * exp (-(r * y)) := by gcongr
  _ = (2 * N) ^ r * (N * exp (-(r * y))) := by ring
  _ < (2 * N) ^ r * 1 := by gcongr
  _ = (2 * N) ^ r := by ring

end E142R41R1Cover

open E142R41R1Cover in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H2_R1_H1_R2.H2 := by
  filter_upwards [eventually_ge_atTop 3] with N hN
  intro k S hne hS hfree
  have hm : 0 < S.card := hne.card_pos
  have hmN : S.card ≤ N := by simpa using card_le_card hS
  have hN' : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hlog1 : 1 ≤ log (N : ℝ) := by
    rw [le_log_iff_exp_le (by linarith)]
    linarith [exp_one_lt_d9]
  have hmR : (0:ℝ) < S.card := by exact_mod_cast hm
  have hmNR : (S.card : ℝ) ≤ N := by exact_mod_cast hmN
  set r := ⌊2 * N * log N / S.card⌋₊ + 1 with hrdef
  have hr1 : 2 * N * log N < r * S.card := by
    have := Nat.lt_floor_add_one (2 * N * log N / S.card)
    rw [div_lt_iff₀ hmR] at this
    rw [hrdef]; push_cast; linarith
  have hr2 : (r:ℝ) * S.card ≤ 2 * N * log N + S.card := by
    have := Nat.floor_le (a := 2 * N * log N / S.card) (by positivity)
    rw [le_div_iff₀ hmR] at this
    rw [hrdef]; push_cast; linarith
  obtain ⟨f, hf⟩ := cover_exists N S.card r S hS rfl (ineq N S.card r hm hmN hr1)
  classical
  refine ⟨r, fun n => if h : ∃ i, N ≤ n + f i ∧ n + f i - N ∈ S then h.choose
    else ⟨0, by omega⟩, ?_, ?_⟩
  · nlinarith
  · intro i
    apply shift_free (f i) N hfree
    intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at hx
    obtain ⟨⟨h1, h2⟩, hc⟩ := hx
    have hex : ∃ j, N ≤ x + f j ∧ x + f j - N ∈ S := hf x (mem_Icc.mpr ⟨h1, h2⟩)
    rw [dif_pos hex] at hc
    have := hex.choose_spec
    rw [hc] at this
    exact ⟨this.1, by exact_mod_cast this.2⟩
