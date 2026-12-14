import OMAReductions.R_oeis_a395909_R1
import Mathlib

-- Wichmann ruler W(r,s): marks 0..r, then steps of 2r+1, 4r+3, 2r+2 and 1.
-- Every distance d is located by dividing d+r by the step of its region.
theorem OMA.solution : OMA.R_oeis_a395909_R1.H1 := by
  intro r s hr
  obtain ⟨P, hP⟩ : ∃ P, P = (2*r+1)*(r+1) + (4*r+3)*s := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P + (2*r+2)*(r+1) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Finset ℕ, M = Finset.range (r+1)
      ∪ (Finset.range (r+1)).image (fun k => (2*r+1)*(k+1))
      ∪ (Finset.range s).image (fun t => (2*r+1)*(r+1) + (4*r+3)*(t+1))
      ∪ (Finset.range (r+1)).image (fun u => P + (2*r+2)*(u+1))
      ∪ (Finset.range r).image (fun v => Q + (v+1)) := ⟨_, rfl⟩
  have mem : ∀ x, x ∈ M ↔ ((((x < r+1 ∨ ∃ k, k < r+1 ∧ (2*r+1)*(k+1) = x)
      ∨ ∃ t, t < s ∧ (2*r+1)*(r+1) + (4*r+3)*(t+1) = x)
      ∨ ∃ u, u < r+1 ∧ P + (2*r+2)*(u+1) = x) ∨ ∃ v, v < r ∧ Q + (v+1) = x) := by
    intro x; rw [hM]; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  have hA : ∀ i, i ≤ r → i ∈ M := fun i hi =>
    (mem i).2 (Or.inl (Or.inl (Or.inl (Or.inl (by omega)))))
  have hB : ∀ k, k ≤ r+1 → (2*r+1)*k ∈ M := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [Nat.mul_zero]; exact hA 0 (Nat.zero_le _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
      exact (mem _).2 (Or.inl (Or.inl (Or.inl (Or.inr ⟨k', by omega, rfl⟩))))
  have hC : ∀ t, t ≤ s → (2*r+1)*(r+1) + (4*r+3)*t ∈ M := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · rw [Nat.mul_zero, Nat.add_zero]; exact hB (r+1) le_rfl
    · obtain ⟨t', rfl⟩ : ∃ t', t = t'+1 := ⟨t-1, by omega⟩
      exact (mem _).2 (Or.inl (Or.inl (Or.inr ⟨t', by omega, rfl⟩)))
  have hD : ∀ u, u ≤ r+1 → P + (2*r+2)*u ∈ M := by
    intro u hu
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · rw [Nat.mul_zero, Nat.add_zero, hP]; exact hC s le_rfl
    · obtain ⟨u', rfl⟩ : ∃ u', u = u'+1 := ⟨u-1, by omega⟩
      exact (mem _).2 (Or.inl (Or.inr ⟨u', by omega, rfl⟩))
  have hE : ∀ v, v ≤ r → Q + v ∈ M := by
    intro v hv
    rcases Nat.eq_zero_or_pos v with rfl | hv0
    · rw [Nat.add_zero, hQ]; exact hD (r+1) le_rfl
    · obtain ⟨v', rfl⟩ : ∃ v', v = v'+1 := ⟨v-1, by omega⟩
      exact (mem _).2 (Or.inr ⟨v', by omega, rfl⟩)
  have hL : (4*r+3)*(r+s+1)+r = Q + r := by rw [hQ, hP]; ring
  have hle : ∀ x ∈ M, x ≤ Q + r := by
    intro x hx
    rcases (mem x).1 hx with (((h | ⟨k, hk, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨v, hv, rfl⟩
    · omega
    · have := Nat.mul_le_mul_left (2*r+1) (show k+1 ≤ r+1 by omega); omega
    · have := Nat.mul_le_mul_left (4*r+3) (show t+1 ≤ s by omega); omega
    · have := Nat.mul_le_mul_left (2*r+2) (show u+1 ≤ r+1 by omega); omega
    · omega
  have hcard : M.card ≤ 4*r+s+3 := by
    have key : ∀ (A B C D E : Finset ℕ),
        (A ∪ B ∪ C ∪ D ∪ E).card ≤ A.card + B.card + C.card + D.card + E.card := by
      intro A B C D E
      have h1 := Finset.card_union_le (A ∪ B ∪ C ∪ D) E
      have h2 := Finset.card_union_le (A ∪ B ∪ C) D
      have h3 := Finset.card_union_le (A ∪ B) C
      have h4 := Finset.card_union_le A B
      omega
    rw [hM]
    refine (key _ _ _ _ _).trans ?_
    have e1 := Finset.card_image_le (s := Finset.range (r+1)) (f := fun k => (2*r+1)*(k+1))
    have e2 := Finset.card_image_le (s := Finset.range s)
      (f := fun t => (2*r+1)*(r+1) + (4*r+3)*(t+1))
    have e3 := Finset.card_image_le (s := Finset.range (r+1)) (f := fun u => P + (2*r+2)*(u+1))
    have e4 := Finset.card_image_le (s := Finset.range r) (f := fun v => Q + (v+1))
    simp only [Finset.card_range] at e1 e2 e3 e4 ⊢
    omega
  -- the middle of a row: d = (2r+1) n + τ
  have inner : ∀ d n τ : ℕ, d = (2*r+1)*n + τ → τ ≤ n → n ≤ 2*τ + r + 1 → 2*τ ≤ n + r + 1 →
      τ ≤ s + r + 1 → n ≤ τ + s + r + 1 → ∃ x ∈ M, ∃ y ∈ M, x + d = y := by
    intro d n τ hd h1 h2 h3 h4 h5
    by_cases c1 : 2*τ ≤ n ∧ τ ≤ s
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 2*τ := ⟨n - 2*τ, by omega⟩
      obtain ⟨k, hk⟩ : ∃ k, r + 1 = k + j := ⟨r + 1 - j, by omega⟩
      refine ⟨(2*r+1)*k, hB k (by omega), (2*r+1)*(r+1) + (4*r+3)*τ, hC τ c1.2, ?_⟩
      rw [hd, hk]; ring
    · by_cases c2 : n ≤ 2*τ ∧ n ≤ τ + s
      · obtain ⟨t, rfl⟩ : ∃ t, n = τ + t := ⟨n - τ, by omega⟩
        obtain ⟨u, rfl⟩ : ∃ u, τ = t + u := ⟨τ - t, by omega⟩
        obtain ⟨t', ht'⟩ : ∃ t', s = t + t' := ⟨s - t, by omega⟩
        refine ⟨(2*r+1)*(r+1) + (4*r+3)*t', hC t' (by omega), P + (2*r+2)*u, hD u (by omega), ?_⟩
        rw [hd, hP, ht']; ring
      · have hs1 : s < τ := by omega
        have hs2 : τ + s < n := by omega
        obtain ⟨u, rfl⟩ : ∃ u, τ = s + u := ⟨τ - s, by omega⟩
        obtain ⟨j, rfl⟩ : ∃ j, n = j + (s + u) + s := ⟨n - (s + u) - s, by omega⟩
        obtain ⟨k, hk⟩ : ∃ k, r + 1 = k + j := ⟨r + 1 - j, by omega⟩
        refine ⟨(2*r+1)*k, hB k (by omega), P + (2*r+2)*u, hD u (by omega), ?_⟩
        rw [hd, hP, hk]; ring
  have cover : ∀ d, 1 ≤ d → d ≤ Q + r → ∃ x ∈ M, ∃ y ∈ M, x + d = y := by
    intro d hd1 hd2
    by_cases k1 : d + r < (2*r+1)*(r+1)
    · obtain ⟨n, m, hdm, hm⟩ : ∃ n m, (2*r+1)*n + m = d + r ∧ m < 2*r+1 :=
        ⟨_, _, Nat.div_add_mod _ _, Nat.mod_lt _ (by omega)⟩
      have hnr : n ≤ r := by
        by_contra hcon
        have := Nat.mul_le_mul_left (2*r+1) (show r + 1 ≤ n by omega)
        omega
      by_cases k2 : m ≤ r
      · exact ⟨r - m, hA _ (by omega), (2*r+1)*n, hB n (by omega), by omega⟩
      · by_cases k3 : n + r ≤ m
        · obtain ⟨k, hk⟩ : ∃ k, r + 1 = k + n := ⟨r + 1 - n, by omega⟩
          refine ⟨P + (2*r+2)*k, hD k (by omega), Q + (m - r - n), hE _ (by omega), ?_⟩
          have e1 : (2*r+2)*(r+1) = (2*r+2)*k + (2*r+2)*n := by rw [hk]; ring
          have e2 : (2*r+2)*n = (2*r+1)*n + n := by ring
          omega
        · exact inner d n (m - r) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)
    · by_cases k4 : d + r < (2*r+1)*(r+1) + (4*r+3)*s
      · obtain ⟨w, hw⟩ : ∃ w, d + r = (2*r+1)*(r+1) + w :=
          ⟨d + r - (2*r+1)*(r+1), by omega⟩
        obtain ⟨t, ρ, hdm, hm⟩ : ∃ t ρ, (4*r+3)*t + ρ = w ∧ ρ < 4*r+3 :=
          ⟨_, _, Nat.div_add_mod _ _, Nat.mod_lt _ (by omega)⟩
        have hts : t < s := by
          by_contra hcon
          have := Nat.mul_le_mul_left (4*r+3) (show s ≤ t by omega)
          omega
        by_cases q1 : ρ ≤ r
        · exact ⟨r - ρ, hA _ (by omega), (2*r+1)*(r+1) + (4*r+3)*t, hC t (by omega), by omega⟩
        · by_cases q2 : ρ ≤ 2*r
          · have e1 : (2*r+1)*(r+1+2*t) + t = (2*r+1)*(r+1) + (4*r+3)*t := by ring
            exact inner d (r+1+2*t) (t + ρ - r) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)
          · by_cases q3 : ρ ≤ 3*r+1
            · obtain ⟨t', ht'⟩ : ∃ t', s = t + t' := ⟨s - t, by omega⟩
              refine ⟨(2*r+1)*(r+1) + (4*r+3)*t', hC t' (by omega), Q + (ρ - 2*r - 1),
                hE _ (by omega), ?_⟩
              have e1 : (4*r+3)*s = (4*r+3)*t + (4*r+3)*t' := by rw [ht']; ring
              have e2 : (2*r+2)*(r+1) = (2*r+1)*(r+1) + r + 1 := by ring
              omega
            · have e1 : (2*r+1)*(r+2+2*t) + t = (2*r+1)*(r+1) + (4*r+3)*t + (2*r+1) := by
                ring
              exact inner d (r+2+2*t) (t + ρ - 3*r - 1) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega)
      · obtain ⟨e, he⟩ : ∃ e, d + r = (2*r+1)*(r+1) + (4*r+3)*s + e :=
          ⟨d + r - ((2*r+1)*(r+1) + (4*r+3)*s), by omega⟩
        by_cases g1 : (2*r+2)*(r+1) ≤ e
        · obtain ⟨g, hg⟩ : ∃ g, e = (2*r+2)*(r+1) + g := ⟨e - (2*r+2)*(r+1), by omega⟩
          by_cases g2 : g ≤ r
          · exact ⟨r - g, hA _ (by omega), Q + 0, hE 0 (by omega), by omega⟩
          · exact ⟨0, hA 0 (by omega), Q + (g - r), hE _ (by omega), by omega⟩
        · obtain ⟨u, g, hdm, hm⟩ : ∃ u g, (2*r+2)*u + g = e ∧ g < 2*r+2 :=
            ⟨_, _, Nat.div_add_mod _ _, Nat.mod_lt _ (by omega)⟩
          have hur : u ≤ r := by
            by_contra hcon
            have := Nat.mul_le_mul_left (2*r+2) (show r + 1 ≤ u by omega)
            omega
          by_cases g2 : g ≤ r
          · exact ⟨r - g, hA _ (by omega), P + (2*r+2)*u, hD u (by omega), by omega⟩
          · by_cases g3 : u + g ≤ 2*r + 1
            · refine ⟨(2*r+1)*(g - r), hB _ (by omega), P + (2*r+2)*(u + (g - r)),
                hD _ (by omega), ?_⟩
              have e1 : (2*r+2)*(u + (g - r)) = (2*r+2)*u + (2*r+1)*(g - r) + (g - r) := by
                ring
              omega
            · obtain ⟨k, hk⟩ : ∃ k, r + 1 = k + u := ⟨r + 1 - u, by omega⟩
              refine ⟨(2*r+1)*k, hB k (by omega), Q + (u + g - 2*r - 1), hE _ (by omega), ?_⟩
              have e1 : (2*r+1)*(r+1) = (2*r+1)*k + (2*r+1)*u := by rw [hk]; ring
              have e2 : (2*r+2)*(r+1) = (2*r+1)*(r+1) + r + 1 := by ring
              have e3 : (2*r+2)*u = (2*r+1)*u + u := by ring
              omega
  refine ⟨M, ?_, hcard⟩
  rw [hL]
  exact And.intro (hA 0 (Nat.zero_le _)) (And.intro (hE r le_rfl) (And.intro hle
    (fun d hd => cover d (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2)))
