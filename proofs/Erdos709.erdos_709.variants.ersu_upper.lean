import FormalConjectures.ErdosProblems.«709»

/-!
Erdős–Surányi upper bound `f n = O(√n)` via maximum matchings in consecutive windows of length `2 M`.
-/

open Filter Asymptotics Finset Erdos709

private lemma iter (M : ℕ) : ∀ n, ∀ A : Finset ℕ, #A = n → (∀ a ∈ A, 0 < a ∧ a ≤ M) →
    ∀ t start, 4 * n ≤ t * t → HasDistinctMultiples A start (2 * M * t) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hAn hA t start ht
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl : A = ∅ := card_eq_zero.mp hAn
      exact ⟨id, by simp, by simp⟩
    let W := window start (2 * M)
    let Good (B : Finset ℕ) := HasDistinctMultiples B start (2 * M)
    let P := A.powerset.filter Good
    have hPne : P.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), id, by simp, by simp⟩⟩
    obtain ⟨B, hBP, hBmax⟩ := exists_max_image P card hPne
    obtain ⟨hBA, c, hcinj, hcB⟩ := by simpa [P, Good] using hBP
    have hcard : #A ≤ #B * #B := by
      have hhit : ∀ a ∈ A, ∃ x ∈ B.image c, a ∣ x := fun a ha => by
        by_cases haB : a ∈ B
        · exact ⟨c a, mem_image_of_mem c haB, (hcB a haB).2⟩
        · obtain ⟨x, hxW, hax⟩ := exists_multiple_in_window a (2 * M) start (hA a ha).1 (by have := (hA a ha).2; omega)
          by_contra! hnot
          have hgood : insert a B ∈ P := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha hBA),
            fun u => if u = a then x else c u, fun u hu v hv huv => by
              simp only [mem_coe, mem_insert] at hu hv
              rcases hu with rfl | hu <;> rcases hv with rfl | hv
              · rfl
              · simp only [if_true, if_neg (show v ≠ u from fun h => haB (h ▸ hv))] at huv
                exact absurd (huv ▸ hax) (hnot (c v) (mem_image_of_mem c hv))
              · simp only [if_true, if_neg (show u ≠ v from fun h => haB (h ▸ hu))] at huv
                exact absurd (huv.symm ▸ hax) (hnot (c u) (mem_image_of_mem c hu))
              · simp only [if_neg (show u ≠ a from fun h => haB (h ▸ hu)),
                  if_neg (show v ≠ a from fun h => haB (h ▸ hv))] at huv
                exact hcinj hu hv huv,
            fun u hu => by
              rcases mem_insert.mp hu with rfl | hu
              · simp [hxW, hax]
              · simp [show u ≠ a from fun h => haB (h ▸ hu), hcB u hu]⟩
          have := hBmax _ hgood
          rw [card_insert_of_notMem haB] at this; omega
      rcases B.eq_empty_or_nonempty with rfl | hBne
      · obtain ⟨a, ha⟩ : A.Nonempty := card_pos.mp (by omega)
        obtain ⟨x, hx, _⟩ := hhit a ha; simp at hx
      · choose! m hmX hmdvd using hhit
        obtain ⟨x, hxX, hxmax⟩ := exists_max_image (B.image c) (fun y => #(A.filter (m · = y))) (hBne.image c)
        set F := A.filter (m · = x)
        have hAle : #A ≤ #(B.image c) * #F := by
          rw [card_eq_sum_card_fiberwise (f := m) (t := B.image c) hmX]
          exact (sum_le_sum hxmax).trans_eq (by rw [sum_const, smul_eq_mul])
        obtain ⟨b0, hb0, rfl⟩ := mem_image.mp hxX
        have hxw : c b0 ∈ W := (hcB b0 hb0).1
        simp only [W, window, mem_Icc] at hxw
        have hFgood : F ∈ P := mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
          fun a => if c b0 ≤ start + M then c b0 + a else c b0 - a,
          fun a ha b hb hab => by
            have := (hA a (mem_filter.mp ha).1).2; have := (hA b (mem_filter.mp hb).1).2
            dsimp at hab; split_ifs at hab <;> omega,
          fun a ha => by
            obtain ⟨haA, hma⟩ := mem_filter.mp ha
            have := hA a haA; have hdx : a ∣ c b0 := hma ▸ hmdvd a haA
            simp only [window, mem_Icc]; split_ifs
            · exact ⟨⟨by omega, by omega⟩, Nat.dvd_add hdx dvd_rfl⟩
            · exact ⟨⟨by omega, by omega⟩, Nat.dvd_sub hdx dvd_rfl⟩⟩
        exact hAle.trans (Nat.mul_le_mul card_image_le (hBmax F hFgood))
    have hBpos : 0 < #B := Nat.pos_of_ne_zero fun h => by rw [h] at hcard; omega
    have hBn : #B ≤ n := hAn ▸ card_le_card hBA
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by
      have : 0 < t := Nat.pos_of_ne_zero fun h => by subst h; omega
      omega⟩
    have ht' : 4 * (n - #B) ≤ s * s := by
      rcases le_or_gt (s + 1) (2 * #B) with h | h
      · have e : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
        rw [e] at ht; generalize s * s = q at ht ⊢; omega
      · have h2 : 2 * #B ≤ s := by omega
        calc 4 * (n - #B) ≤ 4 * n := by omega
          _ ≤ (2 * #B) * (2 * #B) := by nlinarith
          _ ≤ s * s := Nat.mul_le_mul h2 h2
    obtain ⟨c', hc'inj, hc'⟩ := ih (n - #B) (by omega) (A \ B) (by rw [card_sdiff_of_subset hBA, hAn])
      (fun a ha => hA a (mem_sdiff.mp ha).1) s (start + 2 * M) ht'
    refine ⟨fun a => if a ∈ B then c a else c' a, fun a ha b hb hab => ?_, fun a ha => ?_⟩
    · by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B <;> simp only [haB, hbB, if_true, if_false] at hab
      · exact hcinj haB hbB hab
      · have h1 := (hcB a haB).1; have h2 := (hc' b (mem_sdiff.mpr ⟨hb, hbB⟩)).1
        simp only [window, mem_Icc] at h1 h2; omega
      · have h1 := (hcB b hbB).1; have h2 := (hc' a (mem_sdiff.mpr ⟨ha, haB⟩)).1
        simp only [window, mem_Icc] at h1 h2; omega
      · exact hc'inj (mem_sdiff.mpr ⟨ha, haB⟩) (mem_sdiff.mpr ⟨hb, hbB⟩) hab
    · by_cases haB : a ∈ B
      · obtain ⟨h1, h2⟩ := hcB a haB; simp only [haB, if_true, window, mem_Icc] at h1 ⊢
        exact ⟨⟨h1.1, by nlinarith⟩, h2⟩
      · obtain ⟨h1, h2⟩ := hc' a (mem_sdiff.mpr ⟨ha, haB⟩); simp only [haB, if_false, window, mem_Icc] at h1 ⊢
        exact ⟨⟨by omega, by nlinarith⟩, h2⟩

theorem OMA.solution : type_of% @Erdos709.erdos_709.variants.ersu_upper := by
  refine IsBigO.of_bound 6 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsq : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hnn : ∀ c : ℝ, IsAdmissible n c → 0 ≤ c := fun c hc => by
    by_contra! hneg
    obtain ⟨_, _, hch⟩ := hc (Icc 2 (n + 1)) (by simp) (fun _ h => (mem_Icc.mp h).1) 0 0
      (by simpa using mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg _))
    have := (hch 2 (mem_Icc.mpr ⟨le_rfl, by omega⟩)).1; simp [window] at this
  have hadm : IsAdmissible n (6 * √(n : ℝ)) := fun A hAc hA2 start length hlen => by
    have ht : 4 * n ≤ ⌈2 * √(n : ℝ)⌉₊ * ⌈2 * √(n : ℝ)⌉₊ := by
      have h1 : 2 * √(n : ℝ) ≤ ⌈2 * √(n : ℝ)⌉₊ := Nat.le_ceil _
      have : (4 * n : ℝ) ≤ (⌈2 * √(n : ℝ)⌉₊ : ℝ) * ⌈2 * √(n : ℝ)⌉₊ := by
        nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n : ℝ)]
      exact_mod_cast this
    have hlen' : 2 * A.sup id * ⌈2 * √(n : ℝ)⌉₊ ≤ length := by
      have h1 : (⌈2 * √(n : ℝ)⌉₊ : ℝ) < 2 * √(n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hM : (0 : ℝ) ≤ (A.sup id : ℕ) := Nat.cast_nonneg _
      have : ((2 * A.sup id * ⌈2 * √(n : ℝ)⌉₊ : ℕ) : ℝ) ≤ length := by
        push_cast; nlinarith [mul_le_mul_of_nonneg_left h1.le hM, mul_le_mul_of_nonneg_left hsq hM]
      exact_mod_cast this
    exact matching_mono_length A start _ _ hlen' (iter (A.sup id) n A hAc
      (fun a ha => ⟨by have := hA2 a ha; omega, le_sup (f := id) ha⟩) _ start ht)
  have hle : Erdos709.f n ≤ 6 * √(n : ℝ) := csInf_le ⟨0, hnn⟩ hadm
  have hge : 0 ≤ Erdos709.f n := le_csInf ⟨_, hadm⟩ hnn
  rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg hge]
  exact hle
