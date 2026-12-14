import OMAStatements.S_mo_447306

open OMA.S_mo_447306

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447306.main) := by
  rintro ⟨n, _hn, C, hC, hB⟩
  classical
  let p : IntVector (Fin n) → BinaryWord (Fin n) := fun x i => decide (x i % 2 = 1)
  have par : ∀ u v : IntVector (Fin n), ∀ i, (p u i ≠ p v i ↔ (u i - v i) % 2 = 1) := by
    intro u v i
    rcases Int.emod_two_eq_zero_or_one (u i) with h1 | h1 <;>
      rcases Int.emod_two_eq_zero_or_one (v i) with h2 | h2 <;>
      simp [p, h1, h2] <;> omega
  have key1 : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (∀ i, (x i - y i) % 2 = 0) →
      (∑ i, (x i - y i)) % 4 = 2 := by
    intro x hx y hy hxy hev
    have h2 : (2:ℤ) ∣ ∑ i, (x i - y i) :=
      Finset.dvd_sum (fun i _ => Int.dvd_of_emod_eq_zero (hev i))
    obtain ⟨k, hk⟩ := h2
    by_contra hne
    apply hC x hx y hy hxy
    refine ⟨0, ⟨fun i => ?_, ?_⟩, ?_⟩
    · simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]
      exact Int.dvd_of_emod_eq_zero (hev i)
    · simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]
      rw [hk]; omega
    · simp
  have key2 : ∀ x ∈ C, ∀ y ∈ C, p x ≠ p y → 4 ≤ hammingDist (p x) (p y) := by
    intro x hx y hy hne
    by_contra hlt
    push_neg at hlt
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    have hjodd : (x j - y j) % 2 = 1 := (par x y j).1 hj
    have hhd : hammingDist (p x) (p y) =
        (Finset.univ.filter fun i => (x i - y i) % 2 = 1).card := by
      unfold hammingDist
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact par x y i
    let z0 : IntVector (Fin n) := fun i => if (x i - y i) % 2 = 1 then 1 else 0
    let t : ℤ := ∑ i, (x i - y i - z0 i)
    let c : ℤ := if t % 4 = 0 then 1 else -1
    let z : IntVector (Fin n) := fun i =>
      if (x i - y i) % 2 = 1 then (if i = j then c else 1) else 0
    have hteven : ∀ i, (x i - y i - z0 i) % 2 = 0 := by
      intro i
      simp only [z0]
      split_ifs with h <;> omega
    have ht2 : (2:ℤ) ∣ t := Finset.dvd_sum (fun i _ => Int.dvd_of_emod_eq_zero (hteven i))
    have hsum : ∑ i, (x i - y i - z i) = t + (1 - c) := by
      have e1 : ∑ i, (x i - y i - z i) = ∑ i, (x i - y i - z0 i) + ∑ i, (z0 i - z i) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [e1]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp [z0, z, hjodd]
      · intro b _ hb
        simp only [z0, z, if_neg hb]
        split_ifs <;> ring
      · simp
    apply hC x hx y hy (fun h => hne (by rw [h]))
    refine ⟨z, ⟨fun i => ?_, ?_⟩, ?_⟩
    · simp only [Pi.sub_apply]
      apply Int.dvd_of_emod_eq_zero
      simp only [z]
      split_ifs with h1 h2
      · simp only [c]; split_ifs <;> omega
      · omega
      · omega
    · simp only [Pi.sub_apply]
      rw [hsum]
      obtain ⟨k, hk⟩ := ht2
      simp only [c]
      split_ifs with h
      · omega
      · rw [hk] at h ⊢; omega
    · have hz2 : ∀ i, z i ^ 2 = if (x i - y i) % 2 = 1 then 1 else 0 := by
        intro i
        simp only [z, c]
        split_ifs <;> norm_num
      simp only [hz2]
      rw [Finset.sum_boole]
      rw [← hhd]
      exact_mod_cast hlt
  have hBcode : IsBinaryCode (C.image p) := by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    exact key2 x hx y hy hab
  have evens : ∀ u v : IntVector (Fin n), p u = p v → ∀ i, (u i - v i) % 2 = 0 := by
    intro u v h i
    have := (par u v i).not.1 (by rw [h]; simp)
    omega
  have hle : C.card ≤ 2 * (C.image p).card := by
    apply Finset.card_le_mul_card_image C 2
    intro a _
    by_contra h
    push_neg at h
    obtain ⟨x, hx, y, hy, w, hw, hxy, hxw, hyw⟩ := Finset.two_lt_card.1 h
    simp only [Finset.mem_filter] at hx hy hw
    have h1 := key1 x hx.1 y hy.1 hxy (evens x y (hx.2.trans hy.2.symm))
    have h2 := key1 y hy.1 w hw.1 hyw (evens y w (hy.2.trans hw.2.symm))
    have h3 := key1 x hx.1 w hw.1 hxw (evens x w (hx.2.trans hw.2.symm))
    have e : ∑ i, (x i - w i) = ∑ i, (x i - y i) + ∑ i, (y i - w i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    omega
  have := hB _ hBcode
  omega
