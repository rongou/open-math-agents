import OMAStatements.S_mo_270436
import Mathlib

open Filter OMA.S_mo_270436 in
theorem OMA.solution : type_of% @OMA.S_mo_270436.main := by
  intro G _ _ w hw
  have hrej : ∀ n, rejects w n = true ↔ ¬ ∃ r, Good w n r := fun n => by simp [rejects]
  constructor
  · intro hLO
    by_contra hno
    apply hLO
    have hgood : ∀ n, ∃ r, Good w n r := by
      intro n
      by_contra h
      exact hno ⟨n, (hrej n).2 h⟩
    classical
    choose r hr using hgood
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℕ → ℕ → Bool, ∀ n i j (hi : i < n) (hj : j < n),
        ρ n i j = r n ⟨i, hi⟩ ⟨j, hj⟩ :=
      ⟨fun n i j => if h : i < n ∧ j < n then r n ⟨i, h.1⟩ ⟨j, h.2⟩ else false,
        fun n i j hi hj => dif_pos ⟨hi, hj⟩⟩
    have G1 : ∀ n i j, i < n → j < n → ((ρ n i j = true ∧ ρ n j i = true) ↔ w i = w j) := by
      intro n i j hi hj
      rw [hρ n i j hi hj, hρ n j i hj hi]
      exact (hr n).1 ⟨i, hi⟩ ⟨j, hj⟩
    have G2 : ∀ n i j, i < n → j < n → (ρ n i j = true ∨ ρ n j i = true) := by
      intro n i j hi hj
      rw [hρ n i j hi hj, hρ n j i hj hi]
      exact (hr n).2.1 ⟨i, hi⟩ ⟨j, hj⟩
    have G3 : ∀ n i j k, i < n → j < n → k < n → ρ n i j = true → ρ n j k = true →
        ρ n i k = true := by
      intro n i j k hi hj hk
      rw [hρ n i j hi hj, hρ n j k hj hk, hρ n i k hi hk]
      exact (hr n).2.2.1 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
    have G4 : ∀ n i j k l, i < n → j < n → k < n → l < n →
        (w i)⁻¹ * w j = (w k)⁻¹ * w l → ρ n i j = ρ n k l := by
      intro n i j k l hi hj hk hl h
      rw [hρ n i j hi hj, hρ n k l hk hl]
      exact (hr n).2.2.2 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩ h
    have hbig : ∀ N : ℕ, ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), N < n := by
      intro N
      have h1 : ∀ᶠ n in (Filter.cofinite : Filter ℕ), N < n := by
        rw [Nat.cofinite_eq_atTop]
        exact Filter.eventually_gt_atTop N
      exact h1.filter_mono Filter.hyperfilter_le_cofinite
    choose s hs using hw
    refine ⟨{ le := fun g h => ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ρ n (s g) (s h) = true
              le_refl := ?_, le_trans := ?_, le_antisymm := ?_, le_total := ?_
              toDecidableLE := Classical.decRel _ }, ?_⟩
    · intro g
      filter_upwards [hbig (s g)] with n hn
      exact ((G1 n (s g) (s g) hn hn).2 rfl).1
    · intro a b c hab hbc
      filter_upwards [hab, hbc, hbig (s a), hbig (s b), hbig (s c)] with n h1 h2 ha hb hc
      exact G3 n _ _ _ ha hb hc h1 h2
    · intro a b hab hba
      obtain ⟨n, h1, h2, ha, hb⟩ := (hab.and (hba.and ((hbig (s a)).and (hbig (s b))))).exists
      have h3 := (G1 n (s a) (s b) ha hb).1 ⟨h1, h2⟩
      rwa [hs, hs] at h3
    · intro a b
      by_cases h : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ρ n (s a) (s b) = true
      · exact Or.inl h
      · right
        have h' : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ¬ ρ n (s a) (s b) = true :=
          Ultrafilter.eventually_not.2 h
        filter_upwards [h', hbig (s a), hbig (s b)] with n h1 ha hb
        exact (G2 n _ _ ha hb).resolve_left h1
    · intro a b c hbc
      have hbc' : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ρ n (s b) (s c) = true := hbc
      show ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ρ n (s (a * b)) (s (a * c)) = true
      filter_upwards [hbc', hbig (s b), hbig (s c), hbig (s (a * b)), hbig (s (a * c))]
        with n h1 hb hc hab hac
      rw [← G4 n (s b) (s c) (s (a * b)) (s (a * c)) hb hc hab hac
        (by rw [hs, hs, hs, hs]; group)]
      exact h1
  · rintro ⟨n, hn⟩ ⟨o, ho⟩
    apply (hrej n).1 hn
    classical
    letI := o
    have key : ∀ a b : G, a ≤ b ↔ 1 ≤ a⁻¹ * b := by
      intro a b
      constructor
      · intro hab
        have h1 := ho a⁻¹ a b hab
        rwa [inv_mul_cancel] at h1
      · intro hab
        have h1 := ho a 1 (a⁻¹ * b) hab
        rwa [mul_one, mul_inv_cancel_left] at h1
    refine ⟨fun i j => decide (w i ≤ w j), ?_, ?_, ?_, ?_⟩
    · intro i j
      simp only [decide_eq_true_eq]
      exact ⟨fun h => le_antisymm h.1 h.2, fun h => by rw [h]; exact ⟨le_refl _, le_refl _⟩⟩
    · intro i j
      simp only [decide_eq_true_eq]
      exact le_total _ _
    · intro i j k
      simp only [decide_eq_true_eq]
      exact le_trans
    · intro i j k l h
      simp only [decide_eq_decide]
      rw [key (w i) (w j), key (w k) (w l), h]
