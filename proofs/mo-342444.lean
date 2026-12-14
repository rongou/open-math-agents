import OMAStatements.S_mo_342444

open OMA.S_mo_342444

theorem OMA.solution : type_of% @OMA.S_mo_342444.main := by
  intro S h0 hsym htri
  classical
  by_cases hpos : ∃ x ∈ S, 0 < x
  · let M := S.max' ⟨0, h0⟩
    have hM : M ∈ S := S.max'_mem _
    have hmax : ∀ x ∈ S, x ≤ M := fun x hx => S.le_max' x hx
    let P := S.filter (fun x => 0 < x)
    have hP : P.Nonempty := by
      obtain ⟨x, hx, hxp⟩ := hpos
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxp⟩⟩
    let g := P.min' hP
    have hgall := Finset.mem_filter.mp (P.min'_mem hP)
    have hgS : g ∈ S := hgall.1
    have hg : 0 < g := hgall.2
    have hmin : ∀ x ∈ S, 0 < x → g ≤ x := by
      intro x hx hxp
      exact P.min'_le x (Finset.mem_filter.mpr ⟨hx, hxp⟩)
    have hdiff : ∀ a ∈ S, ∀ b ∈ S, 0 < a → 0 < b → b - a ∈ S := by
      intro a ha b hb hap hbp
      rcases htri a ha b hb (-M) (hsym M hM) with h | h | h
      · exact h
      · have hbad := hmax _ (hsym _ h)
        omega
      · have hbad := hmax _ h
        omega
    have hind : ∀ t : ℕ, ∀ x : ℤ, x.toNat = t → 0 ≤ x → x ∈ S →
        ∃ k : ℤ, 0 ≤ k ∧ x = k * g ∧ ∀ j : ℤ, 0 ≤ j → j ≤ k → j * g ∈ S := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro x ht hx hxS
        by_cases hz : x = 0
        · refine ⟨0, le_rfl, by simp [hz], ?_⟩
          intro j hj hj'
          have : j = 0 := by omega
          simpa [this] using h0
        · have hxp : 0 < x := by omega
          have hge := hmin x hxS hxp
          have hs : x - g ∈ S := hdiff g hgS x hxS hg hxp
          have hsn : 0 ≤ x - g := by omega
          have hlt : (x - g).toNat < t := by omega
          obtain ⟨k, hk, he, hall⟩ := ih _ hlt _ rfl hsn hs
          have he' : x = (k + 1) * g := by nlinarith
          refine ⟨k + 1, by omega, he', ?_⟩
          intro j hj hj'
          by_cases hje : j = k + 1
          · rw [hje, ← he']
            exact hxS
          · exact hall j hj (by omega)
    have hrep : ∀ x ∈ S, 0 ≤ x →
        ∃ k : ℤ, 0 ≤ k ∧ x = k * g ∧ ∀ j : ℤ, 0 ≤ j → j ≤ k → j * g ∈ S :=
      fun x hxs hx => hind x.toNat x rfl hx hxs
    obtain ⟨n, hn, hMg, hall⟩ := hrep M hM (hmax 0 h0)
    have hbound : ∀ x ∈ S, 0 ≤ x → ∃ k : ℤ, 0 ≤ k ∧ k ≤ n ∧ x = k * g := by
      intro x hxs hx
      obtain ⟨k, hk, he, _⟩ := hrep x hxs hx
      have hb := hmax x hxs
      rw [he, hMg] at hb
      exact ⟨k, hk, (mul_le_mul_iff_of_pos_right hg).mp hb, he⟩
    refine ⟨g, n, ?_⟩
    intro x
    constructor
    · intro hx
      by_cases hx0 : 0 ≤ x
      · obtain ⟨k, hk, hkn, he⟩ := hbound x hx hx0
        exact ⟨k, by rwa [abs_of_nonneg hk], he⟩
      · obtain ⟨k, hk, hkn, he⟩ := hbound (-x) (hsym x hx) (by omega)
        refine ⟨-k, ?_, ?_⟩
        · simpa [abs_neg, abs_of_nonneg hk] using hkn
        · rw [neg_mul]
          omega
    · rintro ⟨k, hk, rfl⟩
      by_cases hk0 : 0 ≤ k
      · exact hall k hk0 (by simpa [abs_of_nonneg hk0] using hk)
      · have hkn : 0 ≤ -k := by omega
        have hm := hall (-k) hkn (by simpa [abs_of_nonpos (le_of_lt (lt_of_not_ge hk0))] using hk)
        simpa [neg_mul] using hsym _ hm
  · refine ⟨0, 0, fun x => ?_⟩
    constructor
    · intro hx
      have h1 : ¬ 0 < x := fun h => hpos ⟨x, hx, h⟩
      have h2 : ¬ 0 < -x := fun h => hpos ⟨-x, hsym x hx, h⟩
      exact ⟨0, by simp, by omega⟩
    · rintro ⟨k, _, rfl⟩
      simpa using h0
