import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R3
private lemma free_iff {A : Set ℕ} {k : ℕ} (hk : 2 ≤ k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show 1 < k by omega)
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

private lemma scale_gap {i j : ℕ} (h : i < j) : 4 * 4 ^ i ≤ (4 : ℕ) ^ j := by
  simpa [pow_succ, Nat.mul_comm] using
    (pow_le_pow_right₀ (by decide : 1 ≤ (4 : ℕ)) (show i + 1 ≤ j from h))

private lemma band_pair {x y i j : ℕ}
    (hx : 4 * 4 ^ i < x) (hx' : x ≤ 5 * 4 ^ i)
    (hy : 4 * 4 ^ j < y) (hy' : y ≤ 5 * 4 ^ j)
    (hxy : x ≤ y) (hyx : y ≤ 2 * x) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have := scale_gap h
    omega
  · exact h
  · have := scale_gap h
    omega

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R3.H1 := by
  classical
  intro k hk b S hb hw hf
  let f : ℕ → ℕ := Nat.rec 0 (fun _ prev => 2 * b prev + 1)
  have hs (i : ℕ) : f (i+1) = 2 * b (f i) + 1 := rfl
  have hm : StrictMono f := strictMono_nat_of_lt_succ fun i => by
    rw [hs]
    have := hb (f i)
    omega
  have sep {i j : ℕ} (h : i < j) : 2 * b (f i) ≤ b (f j) := by
    have hh := hm.monotone (show i+1 ≤ j from h)
    rw [hs] at hh
    exact (by omega : 2 * b (f i) ≤ f j) |>.trans (hb _)
  let A : Set ℕ := {x | ∃ i, x ∈ S (f i)}
  refine ⟨A, (free_iff (by omega)).mpr ?_, frequently_atTop.mpr ?_⟩
  · rintro ⟨a,d,hd,ht⟩
    let t (i : ℕ) := a + i*d
    have cover (i : ℕ) : ∃ n e, t (min i (k-1)) ∈ S (f n) ∧
        e ∈ Finset.Ico (b (f n)) (2*b (f n)) ∧
        4*4^e < t (min i (k-1)) ∧ t (min i (k-1)) ≤ 5*4^e := by
      obtain ⟨n,hn⟩ := ht (min i (k-1)) (by omega)
      obtain ⟨e,he,hl,hu⟩ := hw _ _ hn
      exact ⟨n,e,hn,he,hl,hu⟩
    choose n e mem bounds lo hi using cover
    have band (i : ℕ) (h : i < k) : 4*4^(e i) < t i ∧ t i ≤ 5*4^(e i) := by
      simpa [min_eq_left (by omega : i ≤ k-1)] using And.intro (lo i) (hi i)
    have step (i : ℕ) (h : i+1 < k) (pos : 0 < i) : e i = e (i+1) := by
      have h₁ := band i (by omega)
      have h₂ := band (i+1) h
      apply band_pair h₁.1 h₁.2 h₂.1 h₂.2
      · simp [t, Nat.add_mul]
      · dsimp [t]
        rw [Nat.add_mul, one_mul]
        have := Nat.mul_le_mul_right d (show 1 ≤ i from pos)
        simp only [one_mul] at this
        omega
    have first : e 0 = e 1 := by
      have h₀ := band 0 (by omega)
      have h₁ := band 1 (by omega)
      have h₂ := band 2 (by omega)
      have eqn := step 1 (by omega) (by decide)
      change e 1 = e 2 at eqn
      rw [← eqn] at h₂
      simp [t] at h₀ h₁ h₂
      rcases lt_trichotomy (e 0) (e 1) with h | h | h
      · have := scale_gap h
        omega
      · exact h
      · have := scale_gap h
        omega
    have same (i : ℕ) (h : i < k) : e i = e 0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        by_cases hz : i = 0
        · subst i
          exact first.symm
        · exact (step i h (by omega)).symm.trans (ih (by omega))
    apply (free_iff (by omega)).mp (hf (f (n 0)))
    refine ⟨a,d,hd,fun i hi => ?_⟩
    have h₀ := Finset.mem_Ico.mp (bounds 0)
    have h₁ := Finset.mem_Ico.mp (bounds i)
    rw [same i hi] at h₁
    have eqn : n i = n 0 := by
      rcases lt_trichotomy (n i) (n 0) with h | h | h
      · have := sep h
        omega
      · exact h
      · have := sep h
        omega
    simpa [eqn, min_eq_left (by omega : i ≤ k-1), t] using mem i
  · intro N
    exact ⟨f N, hm.id_le N, fun _ hx => ⟨N,hx⟩⟩
