import OMAStatements.S_mo_20161
import Mathlib

open Polynomial

open OMA.S_mo_20161

namespace MO20161Proof

/-! ### Section 1: Pure Group Theory for S_n^m -/

/-- Any two transpositions in `S_n` are conjugate. -/
lemma swap_isConj_swap {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ g : Equiv.Perm (Fin n), g * Equiv.swap a b * g⁻¹ = Equiv.swap c d := by
  let g₁ : Equiv.Perm (Fin n) := Equiv.swap a c
  let g₂ : Equiv.Perm (Fin n) := Equiv.swap (g₁ b) d
  let g : Equiv.Perm (Fin n) := g₂ * g₁
  have hg₁a : g₁ a = c := Equiv.swap_apply_left a c
  have hg₁b_ne_c : g₁ b ≠ c := by
    rw [← hg₁a]
    exact g₁.injective.ne hab.symm
  have hga : g a = c := by
    simp only [g, Equiv.Perm.coe_mul, Function.comp_apply, hg₁a, g₂]
    exact Equiv.swap_apply_of_ne_of_ne hg₁b_ne_c.symm hcd
  have hgb : g b = d := by
    simp only [g, Equiv.Perm.coe_mul, Function.comp_apply, g₂, Equiv.swap_apply_left]
  refine ⟨g, ?_⟩
  apply Equiv.ext
  intro x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def]
  by_cases hx1 : x = c
  · subst hx1
    rw [Equiv.swap_apply_left, ← hga, Equiv.symm_apply_apply, Equiv.swap_apply_left, hgb]
  · by_cases hx2 : x = d
    · subst hx2
      rw [Equiv.swap_apply_right, ← hgb, Equiv.symm_apply_apply, Equiv.swap_apply_right, hga]
    · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      have hne_a : g.symm x ≠ a := fun h => hx1 (by rw [← hga, ← h, Equiv.apply_symm_apply])
      have hne_b : g.symm x ≠ b := fun h => hx2 (by rw [← hgb, ← h, Equiv.apply_symm_apply])
      rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b, Equiv.apply_symm_apply]

/-- Any homomorphism from `S_n` to `ℤˣ` is either trivial or `Equiv.Perm.sign`. -/
lemma hom_to_units_int_eq_one_or_sign {n : ℕ} (φ : Equiv.Perm (Fin n) →* ℤˣ) :
    (∀ σ, φ σ = 1) ∨ (∀ σ, φ σ = Equiv.Perm.sign σ) := by
  by_cases hswap : ∀ (a b : Fin n), a ≠ b → φ (Equiv.swap a b) = 1
  · left
    intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul f x y hxy ih =>
      rw [map_mul, hswap x y hxy, ih, one_mul]
  · right
    push Not at hswap
    obtain ⟨a₀, b₀, hab₀, hne⟩ := hswap
    have hval : φ (Equiv.swap a₀ b₀) = -1 := by
      rcases Int.units_eq_one_or (φ (Equiv.swap a₀ b₀)) with h | h
      · exact absurd h hne
      · exact h
    have hall : ∀ (a b : Fin n), a ≠ b → φ (Equiv.swap a b) = -1 := by
      intro a b hab
      obtain ⟨g, hg⟩ := swap_isConj_swap hab₀ hab
      have := congrArg φ hg
      simp only [map_mul, map_inv] at this
      rw [mul_comm (φ g), mul_inv_cancel_right] at this
      rw [← this, hval]
    intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul f x y hxy ih =>
      rw [map_mul, hall x y hxy, ih, map_mul, Equiv.Perm.sign_swap hxy]

/-- Any two 3-cycles in `S_4` are conjugate. -/
lemma three_cycle_isConj_fin4 {a b c a' b' c' : Fin 4}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hab' : a' ≠ b') (hbc' : b' ≠ c') (hac' : a' ≠ c') :
    ∃ g : Equiv.Perm (Fin 4),
      g * (Equiv.swap a b * Equiv.swap b c) * g⁻¹ = Equiv.swap a' b' * Equiv.swap b' c' := by
  let g₁ : Equiv.Perm (Fin 4) := Equiv.swap a a'
  let g₂ : Equiv.Perm (Fin 4) := Equiv.swap (g₁ b) b'
  let g₁₂ : Equiv.Perm (Fin 4) := g₂ * g₁
  have hg₁a : g₁ a = a' := Equiv.swap_apply_left a a'
  have hg₁b_ne_a' : g₁ b ≠ a' := by rw [← hg₁a]; exact g₁.injective.ne hab.symm
  have hg₁₂a : g₁₂ a = a' := by
    simp only [g₁₂, Equiv.Perm.coe_mul, Function.comp_apply, hg₁a, g₂]
    exact Equiv.swap_apply_of_ne_of_ne hg₁b_ne_a'.symm hab'
  have hg₁₂b : g₁₂ b = b' := by
    simp only [g₁₂, Equiv.Perm.coe_mul, Function.comp_apply, g₂, Equiv.swap_apply_left]
  let g₃ : Equiv.Perm (Fin 4) := Equiv.swap (g₁₂ c) c'
  let g : Equiv.Perm (Fin 4) := g₃ * g₁₂
  have hg₁₂c_ne_a' : g₁₂ c ≠ a' := by rw [← hg₁₂a]; exact g₁₂.injective.ne hac.symm
  have hg₁₂c_ne_b' : g₁₂ c ≠ b' := by rw [← hg₁₂b]; exact g₁₂.injective.ne hbc.symm
  have hga : g a = a' := by
    simp only [g, Equiv.Perm.coe_mul, Function.comp_apply, hg₁₂a, g₃]
    exact Equiv.swap_apply_of_ne_of_ne hg₁₂c_ne_a'.symm hac'
  have hgb : g b = b' := by
    simp only [g, Equiv.Perm.coe_mul, Function.comp_apply, hg₁₂b, g₃]
    exact Equiv.swap_apply_of_ne_of_ne hg₁₂c_ne_b'.symm hbc'
  have hgc : g c = c' := by
    simp only [g, Equiv.Perm.coe_mul, Function.comp_apply, g₃, Equiv.swap_apply_left]
  refine ⟨g, ?_⟩
  apply Equiv.ext
  intro x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def]
  by_cases hx1 : x = a'
  · subst hx1
    rw [← hga, Equiv.symm_apply_apply, Equiv.swap_apply_of_ne_of_ne hab hac,
        Equiv.swap_apply_left, hgb, hga, Equiv.swap_apply_of_ne_of_ne hab' hac', Equiv.swap_apply_left]
  · by_cases hx2 : x = b'
    · subst hx2
      rw [← hgb, Equiv.symm_apply_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, hgc, hgb,
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac'.symm hbc'.symm]
    · by_cases hx3 : x = c'
      · subst hx3
        rw [← hgc, Equiv.symm_apply_apply, Equiv.swap_apply_right, Equiv.swap_apply_right, hga,
            Equiv.swap_apply_right, Equiv.swap_apply_right]
      · have hne_a : g.symm x ≠ a := fun h => hx1 (by rw [← hga, ← h, Equiv.apply_symm_apply])
        have hne_b : g.symm x ≠ b := fun h => hx2 (by rw [← hgb, ← h, Equiv.apply_symm_apply])
        have hne_c : g.symm x ≠ c := fun h => hx3 (by rw [← hgc, ← h, Equiv.apply_symm_apply])
        rw [Equiv.swap_apply_of_ne_of_ne hne_b hne_c, Equiv.swap_apply_of_ne_of_ne hne_a hne_b,
            Equiv.apply_symm_apply, Equiv.swap_apply_of_ne_of_ne hx2 hx3,
            Equiv.swap_apply_of_ne_of_ne hx1 hx2]

/-- Every normal subgroup of `S_n` (`n ≥ 2`) not contained in `A_n` equals `⊤`. -/
lemma normal_le_alternating_or_eq_top {n : ℕ} (hn : 2 ≤ n)
    (N : Subgroup (Equiv.Perm (Fin n))) [N.Normal] :
    N ≤ alternatingGroup (Fin n) ∨ N = ⊤ := by
  by_cases hle : N ≤ alternatingGroup (Fin n)
  · exact Or.inl hle
  · right
    have hex : ∃ σ ∈ N, Equiv.Perm.sign σ = -1 := by
      rw [SetLike.not_le_iff_exists] at hle
      obtain ⟨σ, hσN, hσA⟩ := hle
      refine ⟨σ, hσN, ?_⟩
      rw [Equiv.Perm.mem_alternatingGroup] at hσA
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · exact absurd h hσA
      · exact h
    obtain ⟨σ, hσN, hσsign⟩ := hex
    have of_alt_le : alternatingGroup (Fin n) ≤ N → N = ⊤ := by
      intro hAN
      rw [eq_top_iff]
      intro g _
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg
      · exact hAN (Equiv.Perm.mem_alternatingGroup.mpr hg)
      · have hprod : g * σ⁻¹ ∈ alternatingGroup (Fin n) := by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hg, hσsign]
          simp
        have := N.mul_mem (hAN hprod) hσN
        simpa using this
    have of_swap_mem : ∀ a b : Fin n, a ≠ b → Equiv.swap a b ∈ N → N = ⊤ := by
      intro a b hab hmem
      rw [eq_top_iff]
      intro g _
      induction g using Equiv.Perm.swap_induction_on with
      | one => exact N.one_mem
      | swap_mul f x y hxy ih =>
        apply N.mul_mem _ (ih trivial)
        obtain ⟨k, hk⟩ := swap_isConj_swap hab hxy
        rw [← hk]
        exact Subgroup.Normal.conj_mem ‹N.Normal› _ hmem k
    by_cases h5 : 5 ≤ n
    · have : IsSimpleGroup (alternatingGroup (Fin n)) :=
        alternatingGroup.isSimpleGroup (by simpa using h5)
      let K : Subgroup (alternatingGroup (Fin n)) := N.subgroupOf (alternatingGroup (Fin n))
      have : K.Normal := Subgroup.normal_subgroupOf
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K ‹K.Normal› with hbot | htop
      · exfalso
        have hcomm : ∀ τ ∈ alternatingGroup (Fin n), σ * τ = τ * σ := by
          intro τ hτ
          have hmem : σ * τ * σ⁻¹ * τ⁻¹ ∈ N := by
            rw [mul_assoc, mul_assoc]
            exact N.mul_mem hσN (Subgroup.Normal.conj_mem ‹N.Normal› σ⁻¹ (N.inv_mem hσN) τ)
          have hmemA : σ * τ * σ⁻¹ * τ⁻¹ ∈ alternatingGroup (Fin n) := by
            rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_mul, map_inv, map_inv,
              hσsign, Equiv.Perm.mem_alternatingGroup.mp hτ]
            simp
          have hK : (⟨σ * τ * σ⁻¹ * τ⁻¹, hmemA⟩ : alternatingGroup (Fin n)) ∈ K := hmem
          rw [hbot, Subgroup.mem_bot] at hK
          have h1 : σ * τ * σ⁻¹ * τ⁻¹ = 1 := congrArg Subtype.val hK
          calc σ * τ = (σ * τ * σ⁻¹ * τ⁻¹) * (τ * σ) := by group
            _ = 1 * (τ * σ) := by rw [h1]
            _ = τ * σ := one_mul _
        have hne1 : σ ≠ 1 := by
          intro h; rw [h, map_one] at hσsign; exact absurd hσsign (by decide)
        obtain ⟨a, ha⟩ : ∃ a : Fin n, σ a ≠ a := by
          by_contra h; push Not at h; exact hne1 (Equiv.ext h)
        have hcard1 : ({a, σ a} : Finset (Fin n)).card < Fintype.card (Fin n) := by
          calc ({a, σ a} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
            _ < n := by omega
            _ = Fintype.card (Fin n) := (Fintype.card_fin n).symm
        obtain ⟨b, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard1
        have hba : b ≠ a := fun h => hb.2 (by simp [h])
        have hbσa : b ≠ σ a := fun h => hb.2 (by simp [h])
        have hcard2 : ({a, σ a, b} : Finset (Fin n)).card < Fintype.card (Fin n) := by
          calc ({a, σ a, b} : Finset (Fin n)).card ≤ 3 :=
                (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
            _ < n := by omega
            _ = Fintype.card (Fin n) := (Fintype.card_fin n).symm
        obtain ⟨c, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard2
        have hca : c ≠ a := fun h => hc.2 (by simp [h])
        have hcσa : c ≠ σ a := fun h => hc.2 (by simp [h])
        have hcb : c ≠ b := fun h => hc.2 (by simp [h])
        let τ : Equiv.Perm (Fin n) := Equiv.swap a b * Equiv.swap b c
        have hτA : τ ∈ alternatingGroup (Fin n) := by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul,
            Equiv.Perm.sign_swap hba.symm, Equiv.Perm.sign_swap hcb.symm]
          simp
        have hce := congrArg (fun p : Equiv.Perm (Fin n) => p a) (hcomm τ hτA)
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, τ] at hce
        rw [Equiv.swap_apply_of_ne_of_ne hba.symm hca.symm, Equiv.swap_apply_left] at hce
        rw [Equiv.swap_apply_of_ne_of_ne hbσa.symm hcσa.symm,
            Equiv.swap_apply_of_ne_of_ne ha hbσa.symm] at hce
        exact hba (σ.injective hce)
      · apply of_alt_le
        intro x hx
        have : (⟨x, hx⟩ : alternatingGroup (Fin n)) ∈ K := by rw [htop]; trivial
        exact this
    · interval_cases n
      · -- n = 2
        have hswap : σ = Equiv.swap (0 : Fin 2) 1 := by
          have hne1 : σ ≠ 1 := by
            intro h; rw [h, map_one] at hσsign; exact absurd hσsign (by decide)
          have h0 : σ 0 = 1 := by
            by_contra h
            have h00 : σ 0 = 0 := by omega
            have h11 : σ 1 = 1 := by
              have := σ.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
              omega
            exact hne1 (Equiv.ext fun i => by fin_cases i <;> simp [h00, h11])
          have h1 : σ 1 = 0 := by
            have := σ.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
            omega
          exact Equiv.ext fun i => by fin_cases i <;> simp [h0, h1]
        rw [hswap] at hσN
        exact of_swap_mem 0 1 (by decide) hσN
      · -- n = 3
        have hne1 : σ ≠ 1 := by
          intro h; rw [h, map_one] at hσsign; exact absurd hσsign (by decide)
        obtain ⟨a, ha⟩ : ∃ a : Fin 3, σ a ≠ a := by
          by_contra h; push Not at h; exact hne1 (Equiv.ext h)
        have hba : σ a ≠ a := ha
        have hinv : σ (σ a) = a := by
          by_contra hne
          have h3' : σ (σ a) ≠ σ a := fun h => hba (σ.injective h)
          have h3 : σ (σ (σ a)) = a := by
            have h1 : σ (σ (σ a)) ≠ σ a := fun h => hne (σ.injective h)
            have h2 : σ (σ (σ a)) ≠ σ (σ a) := fun h => h3' (σ.injective h)
            omega
          have hcyc : σ = Equiv.swap a (σ a) * Equiv.swap (σ a) (σ (σ a)) := by
            apply Equiv.ext
            intro i
            have hi : i = a ∨ i = σ a ∨ i = σ (σ a) := by omega
            rcases hi with rfl | rfl | rfl
            · simp [Equiv.swap_apply_of_ne_of_ne hba.symm (Ne.symm hne)]
            · simp [Equiv.swap_apply_of_ne_of_ne hne h3']
            · simp [h3, Equiv.swap_apply_right]
          rw [hcyc, map_mul, Equiv.Perm.sign_swap hba.symm,
              Equiv.Perm.sign_swap h3'.symm] at hσsign
          simp at hσsign
        have hswap : σ = Equiv.swap a (σ a) := by
          apply Equiv.ext
          intro i
          by_cases h1 : i = a
          · subst h1; simp
          · by_cases h2 : i = σ a
            · subst h2; simp [hinv]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
              have hne_a : σ i ≠ a := fun h => h2 (σ.injective (h.trans hinv.symm))
              have hne_sa : σ i ≠ σ a := fun h => h1 (σ.injective h)
              omega
        rw [hswap] at hσN
        exact of_swap_mem a (σ a) hba.symm hσN
      · -- n = 4
        have hne1 : σ ≠ 1 := by
          intro h; rw [h, map_one] at hσsign; exact absurd hσsign (by decide)
        obtain ⟨a, ha⟩ : ∃ a : Fin 4, σ a ≠ a := by
          by_contra h; push Not at h; exact hne1 (Equiv.ext h)
        by_cases hinv : σ (σ a) = a
        · have hcard : ({a, σ a} : Finset (Fin 4)).card < Fintype.card (Fin 4) := by
            calc ({a, σ a} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
              _ < 4 := by omega
              _ = Fintype.card (Fin 4) := (Fintype.card_fin 4).symm
          obtain ⟨c, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
          have hca : c ≠ a := fun h => hc.2 (by simp [h])
          have hcsa : c ≠ σ a := fun h => hc.2 (by simp [h])
          by_cases hfixc : σ c = c
          · have hswap : σ = Equiv.swap a (σ a) := by
              apply Equiv.ext
              intro i
              by_cases h1 : i = a
              · subst h1; simp
              · by_cases h2 : i = σ a
                · subst h2; simp [hinv]
                · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
                  by_cases h3 : i = c
                  · subst h3; exact hfixc
                  · have hne_a : σ i ≠ a := fun h => h2 (σ.injective (h.trans hinv.symm))
                    have hne_sa : σ i ≠ σ a := fun h => h1 (σ.injective h)
                    have hne_c : σ i ≠ c := fun h => h3 (σ.injective (h.trans hfixc.symm))
                    omega
            rw [hswap] at hσN
            exact of_swap_mem a (σ a) ha.symm hσN
          · exfalso
            have hne_a : σ c ≠ a := fun h => hcsa (σ.injective (h.trans hinv.symm))
            have hne_sa : σ c ≠ σ a := fun h => hca (σ.injective h)
            have hinvc : σ (σ c) = c := by
              have h1 : σ (σ c) ≠ a := fun h => hne_sa (σ.injective (h.trans hinv.symm))
              have h2 : σ (σ c) ≠ σ a := fun h => hne_a (σ.injective h)
              have h3 : σ (σ c) ≠ σ c := fun h => hfixc (σ.injective h)
              omega
            have heven : σ = Equiv.swap a (σ a) * Equiv.swap c (σ c) := by
              apply Equiv.ext
              intro i
              have hi : i = a ∨ i = σ a ∨ i = c ∨ i = σ c := by omega
              rcases hi with rfl | rfl | rfl | rfl
              · simp [Equiv.swap_apply_of_ne_of_ne hca.symm hne_a.symm]
              · simp [Equiv.swap_apply_of_ne_of_ne hcsa.symm hne_sa.symm, hinv]
              · simp [Equiv.swap_apply_of_ne_of_ne hne_a hne_sa]
              · simp [Equiv.swap_apply_of_ne_of_ne hca hcsa, hinvc]
            rw [heven, map_mul, Equiv.Perm.sign_swap ha.symm,
                Equiv.Perm.sign_swap (Ne.symm hfixc)] at hσsign
            simp at hσsign
        · let b := σ a
          let c := σ b
          let d := σ c
          have hab : a ≠ b := ha.symm
          have hac : a ≠ c := Ne.symm hinv
          have hbc : b ≠ c := fun h => hab (σ.injective h)
          have hcd : c ≠ d := fun h => hbc (σ.injective h)
          have hbd : b ≠ d := fun h => hac (σ.injective h)
          have had : a ≠ d := by
            intro h
            have h3cyc : σ = Equiv.swap a b * Equiv.swap b c := by
              apply Equiv.ext
              intro i
              by_cases h1 : i = a
              · subst h1; simp [b, c, Equiv.swap_apply_of_ne_of_ne hab hac]
              · by_cases h2 : i = b
                · subst h2; simp [b, c, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
                · by_cases h3 : i = c
                  · subst h3; simp [b, c, ← h, d]
                  · rw [Equiv.Perm.coe_mul, Function.comp_apply,
                        Equiv.swap_apply_of_ne_of_ne h2 h3,
                        Equiv.swap_apply_of_ne_of_ne h1 h2]
                    have hne_b : σ i ≠ b := fun he => h1 (σ.injective he)
                    have hne_c : σ i ≠ c := fun he => h2 (σ.injective he)
                    have hne_a : σ i ≠ a := fun he => h3 (σ.injective (he.trans h))
                    omega
            rw [h3cyc, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc] at hσsign
            simp at hσsign
          have hda : σ d = a := by
            have h1 : σ d ≠ b := fun h => had.symm (σ.injective h)
            have h2 : σ d ≠ c := fun h => hbd.symm (σ.injective h)
            have h3 : σ d ≠ d := fun h => hcd.symm (σ.injective h)
            omega
          let g := Equiv.swap c d
          have hmem3 : σ * (g * σ⁻¹ * g⁻¹) ∈ N :=
            N.mul_mem hσN (Subgroup.Normal.conj_mem ‹N.Normal› σ⁻¹ (N.inv_mem hσN) g)
          have h3eq : σ * (g * σ⁻¹ * g⁻¹) = Equiv.swap a d * Equiv.swap d c := by
            apply Equiv.ext
            intro i
            have hi : i = a ∨ i = b ∨ i = c ∨ i = d := by omega
            have hσinv_a : σ.symm a = d := σ.symm_apply_eq.mpr hda.symm
            have hσinv_b : σ.symm b = a := σ.symm_apply_eq.mpr rfl
            have hσinv_c : σ.symm c = b := σ.symm_apply_eq.mpr rfl
            have hσinv_d : σ.symm d = c := σ.symm_apply_eq.mpr rfl
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def, g, Equiv.symm_swap]
            rcases hi with rfl | rfl | rfl | rfl
            · rw [Equiv.swap_apply_of_ne_of_ne hac had, hσinv_a, Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne had hac, Equiv.swap_apply_left]
            · rw [Equiv.swap_apply_of_ne_of_ne hbc hbd, hσinv_b,
                  Equiv.swap_apply_of_ne_of_ne hac had,
                  Equiv.swap_apply_of_ne_of_ne hbd hbc,
                  Equiv.swap_apply_of_ne_of_ne hab.symm hbd]
            · rw [Equiv.swap_apply_left, hσinv_d, Equiv.swap_apply_left, hda,
                  Equiv.swap_apply_right, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_right, hσinv_c, Equiv.swap_apply_of_ne_of_ne hbc hbd,
                  Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hcd]
          rw [h3eq] at hmem3
          apply of_alt_le
          rw [← Equiv.Perm.closure_three_cycles_eq_alternating (α := Fin 4), Subgroup.closure_le]
          intro τ hτ
          obtain ⟨x, hx⟩ : ∃ x : Fin 4, τ x ≠ x := by
            by_contra h; push Not at h
            have h1 : τ = 1 := Equiv.ext h
            rw [h1] at hτ
            exact absurd hτ.card_support (by simp)
          have hτ2 : τ (τ x) ≠ x := by
            intro h
            have hcard := hτ.card_support
            have hmem1 : x ∈ τ.support := Equiv.Perm.mem_support.mpr hx
            have hmem2 : τ x ∈ τ.support := Equiv.Perm.mem_support.mpr (fun he => hx (τ.injective he))
            have hsub : {x, τ x} ⊆ τ.support := by
              intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption
            have hlt : ({x, τ x} : Finset (Fin 4)).card < τ.support.card := by
              rw [hcard, Finset.card_pair hx.symm]; omega
            obtain ⟨y, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
            have hyx : y ≠ x := fun he => hy.2 (by simp [he])
            have hyτx : y ≠ τ x := fun he => hy.2 (by simp [he])
            have hτy_ne_x : τ y ≠ x := fun he => hyτx (τ.injective (he.trans h.symm))
            have hτy_ne_τx : τ y ≠ τ x := fun he => hyx (τ.injective he)
            have hτy_ne_y : τ y ≠ y := Equiv.Perm.mem_support.mp hy.1
            have hmem3' : τ y ∈ τ.support := Equiv.Perm.mem_support.mpr (fun he => hτy_ne_y (τ.injective he))
            have h4 : ({x, τ x, y, τ y} : Finset (Fin 4)) ⊆ τ.support := by
              intro u hu; simp at hu
              rcases hu with rfl | rfl | rfl | rfl
              · exact hmem1
              · exact hmem2
              · exact hy.1
              · exact hmem3'
            have h4card : ({x, τ x, y, τ y} : Finset (Fin 4)).card = 4 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_pair hτy_ne_y.symm] <;>
                simp [hx.symm, hyx.symm, hτy_ne_x.symm, hyτx.symm, hτy_ne_τx.symm]
            have := Finset.card_le_card h4
            omega
          have hτ3 : τ (τ (τ x)) = x := by
            have h3 := hτ.orderOf
            have hpow : (τ ^ 3) x = x := by
              rw [← h3, pow_orderOf_eq_one]; rfl
            simpa [pow_succ, Equiv.Perm.coe_mul] using hpow
          have hxy : x ≠ τ x := hx.symm
          have hyz : τ x ≠ τ (τ x) := fun h => hxy (τ.injective h)
          have hxz : x ≠ τ (τ x) := Ne.symm hτ2
          have hτeq : τ = Equiv.swap x (τ x) * Equiv.swap (τ x) (τ (τ x)) := by
            apply Equiv.ext
            intro u
            by_cases h1 : u = x
            · subst h1; simp [Equiv.swap_apply_of_ne_of_ne hxy hxz]
            · by_cases h2 : u = τ x
              · subst h2; simp [Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
              · by_cases h3 : u = τ (τ x)
                · subst h3; simp [hτ3]
                · rw [Equiv.Perm.coe_mul, Function.comp_apply,
                      Equiv.swap_apply_of_ne_of_ne h2 h3,
                      Equiv.swap_apply_of_ne_of_ne h1 h2]
                  have hsub : ({x, τ x, τ (τ x)} : Finset (Fin 4)) ⊆ τ.support := by
                    intro v hv; simp at hv
                    rcases hv with rfl | rfl | rfl
                    · exact Equiv.Perm.mem_support.mpr hx
                    · exact Equiv.Perm.mem_support.mpr hyz.symm
                    · exact Equiv.Perm.mem_support.mpr (by rw [hτ3]; exact hxz)
                  have heq_supp : ({x, τ x, τ (τ x)} : Finset (Fin 4)) = τ.support := by
                    apply Finset.eq_of_subset_of_card_le hsub
                    rw [hτ.card_support, Finset.card_insert_of_notMem, Finset.card_pair hyz]
                    simp [hxy, hxz]
                  have hu_not : u ∉ τ.support := by
                    rw [← heq_supp]; simp [h1, h2, h3]
                  exact not_not.mp (mt Equiv.Perm.mem_support.mpr hu_not)
          obtain ⟨k, hk⟩ := three_cycle_isConj_fin4 had hcd.symm hac hxy hyz hxz
          rw [hτeq, ← hk]
          exact Subgroup.Normal.conj_mem ‹N.Normal› _ hmem3 k

/-- Subdirect product of `S_n^m` (`n ≥ 2`) with surjective sign map is all of `S_n^m`. -/
lemma subdirect_perm_eq_top {n m : ℕ} (hn : 2 ≤ n)
    (G : Subgroup (Fin m → Equiv.Perm (Fin n)))
    (hproj : ∀ i : Fin m, Function.Surjective (fun g : G => g.1 i))
    (hsign : Function.Surjective (fun g : G => fun i : Fin m => Equiv.Perm.sign (g.1 i))) :
    G = ⊤ := by
  induction m with
  | zero =>
    rw [eq_top_iff]
    intro g _
    have : g = 1 := funext fun i => Fin.elim0 i
    rw [this]; exact G.one_mem
  | succ m ih =>
    let π : (Fin (m + 1) → Equiv.Perm (Fin n)) →* (Fin m → Equiv.Perm (Fin n)) :=
      { toFun := fun f j => f j.succ
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let G' : Subgroup (Fin m → Equiv.Perm (Fin n)) := G.map π
    have hproj' : ∀ j : Fin m, Function.Surjective (fun g : G' => g.1 j) := by
      intro j σ
      obtain ⟨⟨g, hg⟩, hgj⟩ := hproj j.succ σ
      exact ⟨⟨π g, Subgroup.mem_map_of_mem π hg⟩, hgj⟩
    have hsign' : Function.Surjective (fun g : G' => fun j : Fin m => Equiv.Perm.sign (g.1 j)) := by
      intro ε
      let ε' : Fin (m + 1) → ℤˣ := Fin.cons 1 ε
      obtain ⟨⟨g, hg⟩, hgε⟩ := hsign ε'
      refine ⟨⟨π g, Subgroup.mem_map_of_mem π hg⟩, funext fun j => ?_⟩
      simpa [π, ε'] using congrFun hgε j.succ
    have hG' : G' = ⊤ := ih G' hproj' hsign'
    let ι₀ : Equiv.Perm (Fin n) →* (Fin (m + 1) → Equiv.Perm (Fin n)) :=
      { toFun := fun x => Fin.cons x 1
        map_one' := by ext i; cases i using Fin.cases <;> rfl
        map_mul' := fun x y => by ext i; cases i using Fin.cases <;> rfl }
    let N₁ : Subgroup (Equiv.Perm (Fin n)) := G.comap ι₀
    have : N₁.Normal := by
      constructor
      intro x hx y
      obtain ⟨⟨g, hg⟩, hgy⟩ := hproj 0 y
      have hgy' : g 0 = y := hgy
      have hmem : g * ι₀ x * g⁻¹ ∈ G := G.mul_mem (G.mul_mem hg hx) (G.inv_mem hg)
      have heq : ι₀ (y * x * y⁻¹) = g * ι₀ x * g⁻¹ := by
        funext i
        cases i using Fin.cases with
        | zero => simp [ι₀, hgy']
        | succ j => simp [ι₀]
      rw [Subgroup.mem_comap, heq]
      exact hmem
    rcases normal_le_alternating_or_eq_top hn N₁ with hle | htop
    · exfalso
      have hex_lift : ∀ y : Fin m → Equiv.Perm (Fin n), ∃ g ∈ G, π g = y := by
        intro y
        have : y ∈ G' := by rw [hG']; trivial
        simpa [G', Subgroup.mem_map] using this
      have hwelldef : ∀ g₁ ∈ G, ∀ g₂ ∈ G, π g₁ = π g₂ →
          Equiv.Perm.sign (g₁ 0) = Equiv.Perm.sign (g₂ 0) := by
        intro g₁ hg₁ g₂ hg₂ hπ
        have hmem : g₁ 0 * (g₂ 0)⁻¹ ∈ N₁ := by
          rw [Subgroup.mem_comap]
          have : ι₀ (g₁ 0 * (g₂ 0)⁻¹) = g₁ * g₂⁻¹ := by
            funext i
            cases i using Fin.cases with
            | zero => simp [ι₀]
            | succ j =>
              have hj : g₁ j.succ = g₂ j.succ := congrFun hπ j
              simp [ι₀, hj]
          rw [this]
          exact G.mul_mem hg₁ (G.inv_mem hg₂)
        have hA := Equiv.Perm.mem_alternatingGroup.mp (hle hmem)
        rw [map_mul, map_inv, mul_inv_eq_one] at hA
        exact hA
      let ψ : (Fin m → Equiv.Perm (Fin n)) →* ℤˣ :=
        { toFun := fun y => Equiv.Perm.sign ((hex_lift y).choose 0)
          map_one' := by
            have := hwelldef (hex_lift 1).choose (hex_lift 1).choose_spec.1 1 G.one_mem
              (by rw [(hex_lift 1).choose_spec.2]; rfl)
            simpa using this
          map_mul' := fun y₁ y₂ => by
            have h1 := (hex_lift y₁).choose_spec
            have h2 := (hex_lift y₂).choose_spec
            have h12 := (hex_lift (y₁ * y₂)).choose_spec
            have := hwelldef (hex_lift (y₁ * y₂)).choose h12.1
              ((hex_lift y₁).choose * (hex_lift y₂).choose) (G.mul_mem h1.1 h2.1)
              (by rw [h12.2, map_mul, h1.2, h2.2])
            simpa [map_mul] using this }
      have hGψ : ∀ g ∈ G, Equiv.Perm.sign (g 0) = ψ (π g) := by
        intro g hg
        exact hwelldef g hg (hex_lift (π g)).choose (hex_lift (π g)).choose_spec.1
          (hex_lift (π g)).choose_spec.2.symm
      have hψ_one : ∀ y : Fin m → Equiv.Perm (Fin n),
          (∀ j, Equiv.Perm.sign (y j) = 1) → ψ y = 1 := by
        intro y hy
        have hlist : ∀ (l : List (Fin m)) (z : Fin m → Equiv.Perm (Fin n)), l.Nodup →
            (∀ j, j ∉ l → z j = 1) →
            ψ z = (l.map (fun j => ψ (Pi.mulSingle j (z j)))).prod := by
          intro l
          induction l with
          | nil =>
            intro z _ hsupp
            have hz1 : z = 1 := funext fun j => hsupp j (by simp)
            simp [hz1]
          | cons j₀ tl ih =>
            intro z hnodup hsupp
            rw [List.nodup_cons] at hnodup
            let z' : Fin m → Equiv.Perm (Fin n) := Function.update z j₀ 1
            have hz_eq : z = Pi.mulSingle j₀ (z j₀) * z' := by
              funext j
              by_cases hj : j = j₀
              · subst hj; simp [z']
              · simp [z', hj]
            have hsupp' : ∀ j, j ∉ tl → z' j = 1 := by
              intro j hj
              by_cases hjj : j = j₀
              · subst hjj; simp [z']
              · simp [z', hjj, hsupp j (by simp [hjj, hj])]
            have heq_map : tl.map (fun j => ψ (Pi.mulSingle j (z' j))) =
                tl.map (fun j => ψ (Pi.mulSingle j (z j))) := by
              apply List.map_congr_left
              intro j hj
              have hne : j ≠ j₀ := fun h => hnodup.1 (h ▸ hj)
              simp [z', hne]
            have hstep : ψ z = ψ (Pi.mulSingle j₀ (z j₀)) * ψ z' := by
              conv_lhs => rw [hz_eq]
              exact map_mul ψ _ _
            rw [hstep, ih z' hnodup.2 hsupp', heq_map, List.map_cons, List.prod_cons]
        rw [hlist (List.finRange m) y (List.nodup_finRange m) (fun j hj => (hj (List.mem_finRange j)).elim)]
        apply List.prod_eq_one
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨j, -, rfl⟩ := hx
        let φj : Equiv.Perm (Fin n) →* ℤˣ :=
          ψ.comp (MonoidHom.mulSingle (fun _ : Fin m => Equiv.Perm (Fin n)) j)
        rcases hom_to_units_int_eq_one_or_sign φj with h1 | hs
        · exact h1 (y j)
        · exact (hs (y j)).trans (hy j)
      obtain ⟨⟨g, hg⟩, hgε⟩ := hsign (Fin.cons (-1) 1)
      have h0 : Equiv.Perm.sign (g 0) = -1 := by simpa using congrFun hgε 0
      have htail : ∀ j : Fin m, Equiv.Perm.sign (π g j) = 1 := fun j => by
        simpa [π] using congrFun hgε j.succ
      have hcontr : (-1 : ℤˣ) = 1 := by
        rw [← h0, hGψ g hg, hψ_one (π g) htail]
      exact absurd hcontr (by decide)
    · rw [eq_top_iff]
      intro f _
      have hmem' : π f ∈ G' := by rw [hG']; trivial
      obtain ⟨g, hgG, hgπ⟩ := Subgroup.mem_map.mp hmem'
      have h0 : f 0 * (g 0)⁻¹ ∈ N₁ := by rw [htop]; trivial
      have hprod : ι₀ (f 0 * (g 0)⁻¹) * g = f := by
        funext i
        cases i using Fin.cases with
        | zero => simp [ι₀]
        | succ j =>
          have hj : g j.succ = f j.succ := congrFun hgπ j
          simp [ι₀, hj]
      rw [← hprod]
      exact G.mul_mem h0 hgG

/-! ### Section 2: Vieta Isomorphism, Generic Galois Group, and Berlekamp Invariants -/

section Char2Helpers

lemma add_self_eq_zero_char2 {R : Type*} [Ring R] [CharP R 2] (x : R) : x + x = 0 := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  rw [← two_mul, h2, zero_mul]

lemma sub_eq_add_char2 {R : Type*} [Ring R] [CharP R 2] (x y : R) : x - y = x + y := by
  rw [sub_eq_add_neg, CharTwo.neg_eq]

lemma add_sq_char2 {R : Type*} [CommRing R] [CharP R 2] (x y : R) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  rw [add_sq, h2, zero_mul, zero_mul, add_zero]

lemma sum_sq_char2 {R ι : Type*} [CommRing R] [CharP R 2] (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_sq_char2, ih, Finset.sum_insert ha]

end Char2Helpers

section Vieta

variable (K : Type) [Field K] (n : ℕ)

/-- Shifted generic polynomial `genericPolynomial K n - C ω`. -/
noncomputable def shiftedPoly (ω : K) : (CoefficientField K n)[X] :=
  genericPolynomial K n -
    C (algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) (MvPolynomial.C ω))

/-- The Vieta algebra equivalence sending `X i ↦ esymm (n - i)`. -/
noncomputable def vietaEquiv :
    MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial.symmetricSubalgebra (Fin n) K :=
  (MvPolynomial.renameEquiv K Fin.revPerm).trans
    (MvPolynomial.esymmAlgEquiv (Fin n) K (Fintype.card_fin n))

/-- The Vieta algebra hom `K[X_0,...,X_{n-1}] → K[t_0,...,t_{n-1}]`. -/
noncomputable def vietaHom : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  (Subalgebra.val _).comp (vietaEquiv K n).toAlgHom

lemma vietaHom_injective : Function.Injective (vietaHom K n) :=
  Subtype.val_injective.comp (vietaEquiv K n).injective

lemma vietaHom_X (i : Fin n) :
    vietaHom K n (MvPolynomial.X i) = MvPolynomial.esymm (Fin n) K (n - i.val) := by
  change (MvPolynomial.esymmAlgEquiv (Fin n) K (Fintype.card_fin n)
    (MvPolynomial.rename Fin.revPerm (MvPolynomial.X i))).1 = _
  rw [MvPolynomial.rename_X, MvPolynomial.esymmAlgEquiv_apply]
  simp only [MvPolynomial.esymmAlgHom, MvPolynomial.aeval_X, Fin.revPerm_apply, Fin.val_rev]
  congr 1
  omega

/-- Shift automorphism of `K[X_0,...,X_{n-1}]` sending `X 0 ↦ X 0 + C ω` and fixing `X i` (`i ≠ 0`). -/
noncomputable def shiftMvEquiv (ω : K) :
    MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i : Fin n =>
      if i.val = 0 then MvPolynomial.X i + MvPolynomial.C ω else MvPolynomial.X i)
    (MvPolynomial.aeval fun i : Fin n =>
      if i.val = 0 then MvPolynomial.X i - MvPolynomial.C ω else MvPolynomial.X i)
    (by
      ext i
      by_cases hi : i.val = 0 <;> simp [hi])
    (by
      ext i
      by_cases hi : i.val = 0 <;> simp [hi])

lemma shiftMvEquiv_X (ω : K) (i : Fin n) :
    shiftMvEquiv K n ω (MvPolynomial.X i) =
      if i.val = 0 then MvPolynomial.X i + MvPolynomial.C ω else MvPolynomial.X i := by
  simp [shiftMvEquiv]

/-- Combined ring hom `K[X_0,...,X_{n-1}] → K[t_0,...,t_{n-1}]` for shift `ω`. -/
noncomputable def shiftedVietaHom (ω : K) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  (vietaHom K n).comp (shiftMvEquiv K n ω).toAlgHom

lemma shiftedVietaHom_injective (ω : K) :
    Function.Injective (shiftedVietaHom K n ω) :=
  (vietaHom_injective K n).comp (shiftMvEquiv K n ω).injective

/-- Lift `shiftedVietaHom` to an injective field hom `CoefficientField K n →+* CoefficientField K n`. -/
noncomputable def shiftedVietaFieldHom (ω : K) :
    CoefficientField K n →+* CoefficientField K n :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n)).comp
      (shiftedVietaHom K n ω).toRingHom)
    ((IsFractionRing.injective (MvPolynomial (Fin n) K) (CoefficientField K n)).comp
      (shiftedVietaHom_injective K n ω))

/-- Type synonym for `CoefficientField K n` carrying the `CoefficientField K n`-algebra structure
induced by `shiftedVietaFieldHom`. -/
def RootField (K : Type) [Field K] (n : ℕ) (_ω : K) :=
  CoefficientField K n

noncomputable instance (ω : K) : Field (RootField K n ω) :=
  inferInstanceAs (Field (CoefficientField K n))

instance [CharP K 2] : CharP (CoefficientField K n) 2 := by
  have hinj : Function.Injective
      ((algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n)).comp
        (MvPolynomial.C : K →+* MvPolynomial (Fin n) K)) :=
    (IsFractionRing.injective (MvPolynomial (Fin n) K) (CoefficientField K n)).comp
      (MvPolynomial.C_injective (Fin n) K)
  exact charP_of_injective_ringHom hinj 2

instance [CharP K 2] (ω : K) : CharP (RootField K n ω) 2 :=
  inferInstanceAs (CharP (CoefficientField K n) 2)

noncomputable instance (ω : K) : Algebra (CoefficientField K n) (RootField K n ω) :=
  (shiftedVietaFieldHom K n ω).toAlgebra

/-- Canonical embedding `MvPolynomial (Fin n) K →+* RootField K n ω`. -/
noncomputable def toRootField (ω : K) : MvPolynomial (Fin n) K →+* RootField K n ω :=
  algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n)

lemma toRootField_injective (ω : K) : Function.Injective (toRootField K n ω) :=
  IsFractionRing.injective (MvPolynomial (Fin n) K) (CoefficientField K n)

/-- Every element of `RootField K n ω` is a quotient `toRootField a / toRootField b` (`b ≠ 0`). -/
lemma exists_div_rootField (ω : K) (x : RootField K n ω) :
    ∃ a b : MvPolynomial (Fin n) K, b ≠ 0 ∧ x = toRootField K n ω a / toRootField K n ω b := by
  let x' : CoefficientField K n := x
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin n) K)) x'
  refine ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, ?_⟩
  have hb' : toRootField K n ω b ≠ 0 :=
    (injective_iff_map_eq_zero _).mp (toRootField_injective K n ω) b |>.mt
      (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  exact (eq_div_iff hb').mpr hx

lemma algebraMap_toRootField (ω : K) (p : MvPolynomial (Fin n) K) :
    algebraMap (CoefficientField K n) (RootField K n ω)
      (algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) p) =
    toRootField K n ω (shiftedVietaHom K n ω p) := by
  change shiftedVietaFieldHom K n ω
    (algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) p) = _
  exact IsFractionRing.lift_algebraMap _ p

/-- The `j`-th generic root `t_j` inside `RootField K n ω`. -/
noncomputable def rootVar (ω : K) (j : Fin n) : RootField K n ω :=
  toRootField K n ω (MvPolynomial.X j)

/-- Key Vieta identity: `shiftedPoly K n ω` mapped into `(RootField K n ω)[X]`
equals `∏ j : Fin n, (X - C (rootVar K n ω j))`. -/
lemma map_shiftedPoly_eq_prod [CharP K 2] (hn : 0 < n) (ω : K) :
    (shiftedPoly K n ω).map (algebraMap (CoefficientField K n) (RootField K n ω)) =
      ∏ j : Fin n, (X - C (rootVar K n ω j)) := by
  have hlhs :
      (shiftedPoly K n ω).map (algebraMap (CoefficientField K n) (RootField K n ω)) =
      X ^ n + ∑ i : Fin n,
        C (toRootField K n ω (MvPolynomial.esymm (Fin n) K (n - i.val))) * X ^ i.val := by
    simp only [shiftedPoly, genericPolynomial, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, algebraMap_toRootField]
    let z0 : Fin n := ⟨0, hn⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hz0 : shiftedVietaHom K n ω (MvPolynomial.X z0) =
        MvPolynomial.esymm (Fin n) K n + MvPolynomial.C ω := by
      change vietaHom K n (shiftMvEquiv K n ω (MvPolynomial.X z0)) = _
      rw [shiftMvEquiv_X]
      simp only [z0, ↓reduceIte, map_add, vietaHom_X, Nat.sub_zero]
      congr 1
      exact AlgHom.commutes (vietaHom K n) ω
    have hz0c : shiftedVietaHom K n ω (MvPolynomial.C ω) = MvPolynomial.C ω :=
      AlgHom.commutes _ ω
    have hother : ∀ i ∈ Finset.univ.erase z0,
        shiftedVietaHom K n ω (MvPolynomial.X i) = MvPolynomial.esymm (Fin n) K (n - i.val) := by
      intro i hi
      have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      change vietaHom K n (shiftMvEquiv K n ω (MvPolynomial.X i)) = _
      rw [shiftMvEquiv_X]
      simp only [hne, ↓reduceIte, vietaHom_X]
    rw [Finset.sum_congr rfl fun i hi => by rw [hother i hi]]
    rw [hz0, hz0c]
    simp only [z0, pow_zero, mul_one, map_add]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    simp only [z0, Nat.sub_zero, pow_zero, mul_one]
    ring
  rw [hlhs]
  have hvieta : ∏ j : Fin n, (X + C (MvPolynomial.X j : MvPolynomial (Fin n) K)) =
      ∑ k ∈ Finset.range (n + 1), C (MvPolynomial.esymm (Fin n) K (n - k)) * X ^ k := by
    have h := Multiset.prod_X_add_C_eq_sum_esymm
      (Finset.univ.val.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K))
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at h
    have hl : (Multiset.map (fun r => X + C r) (Finset.univ.val.map MvPolynomial.X)).prod =
        ∏ j : Fin n, (X + C (MvPolynomial.X j : MvPolynomial (Fin n) K)) := by
      rw [Multiset.map_map]; rfl
    rw [← hl, h]
    rw [← Finset.sum_range_reflect (fun k => C (MvPolynomial.esymm (Fin n) K (n - k)) * X ^ k) (n + 1)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hk' : n + 1 - 1 - k = n - k := by omega
    have hk'' : n - (n - k) = k := by omega
    rw [hk', hk'', ← MvPolynomial.esymm_eq_multiset_esymm]
  have hvieta_map := congrArg (Polynomial.map (toRootField K n ω)) hvieta
  simp only [Polynomial.map_prod, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow] at hvieta_map
  have hsub : ∏ j : Fin n, (X - C (rootVar K n ω j)) =
      ∏ j : Fin n, (X + C (toRootField K n ω (MvPolynomial.X j))) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [sub_eq_add_char2]
    rfl
  rw [hsub, hvieta_map, Finset.sum_range_succ, Nat.sub_self, MvPolynomial.esymm_zero,
      map_one, map_one, one_mul, add_comm]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k => C (toRootField K n ω (MvPolynomial.esymm (Fin n) K (n - k))) * X ^ k) n]

/-- `S_n` acts on `RootField K n ω` by `CoefficientField K n`-algebra automorphisms! -/
noncomputable def permAut (ω : K) (σ : Equiv.Perm (Fin n)) :
    RootField K n ω ≃ₐ[CoefficientField K n] RootField K n ω :=
  let eR : MvPolynomial (Fin n) K ≃+* MvPolynomial (Fin n) K :=
    (MvPolynomial.renameEquiv K σ).toRingEquiv
  let eF : CoefficientField K n ≃+* CoefficientField K n :=
    IsFractionRing.ringEquivOfRingEquiv eR
  { toRingEquiv := eF
    commutes' := fun x => by
      obtain ⟨⟨a, ⟨b, hb⟩⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin n) K)) x
      have hb0 : algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) b ≠ 0 :=
        (injective_iff_map_eq_zero _).mp
          (IsFractionRing.injective (MvPolynomial (Fin n) K) (CoefficientField K n)) b |>.mt
          (mem_nonZeroDivisors_iff_ne_zero.mp hb)
      have hxdiv : x = algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) a /
          algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) b := (eq_div_iff hb0).mpr hx
      have hfix : ∀ u : MvPolynomial (Fin n) K,
          eR (shiftedVietaHom K n ω u) = shiftedVietaHom K n ω u := by
        intro u
        change MvPolynomial.rename σ (vietaHom K n (shiftMvEquiv K n ω u)) =
          vietaHom K n (shiftMvEquiv K n ω u)
        exact ((vietaEquiv K n) (shiftMvEquiv K n ω u)).2 σ
      have hmk : ∀ u : MvPolynomial (Fin n) K,
          eF (shiftedVietaFieldHom K n ω (algebraMap _ _ u)) =
          shiftedVietaFieldHom K n ω (algebraMap _ _ u) := by
        intro u
        change eF (IsFractionRing.lift _ (algebraMap _ _ u)) = IsFractionRing.lift _ (algebraMap _ _ u)
        rw [IsFractionRing.lift_algebraMap]
        change eF (algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) _) = _
        rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
        exact congrArg (algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n)) (hfix u)
      change eF (shiftedVietaFieldHom K n ω x) = shiftedVietaFieldHom K n ω x
      rw [hxdiv, map_div₀, map_div₀, hmk a, hmk b] }

lemma permAut_toRootField (ω : K) (σ : Equiv.Perm (Fin n)) (u : MvPolynomial (Fin n) K) :
    permAut K n ω σ (toRootField K n ω u) = toRootField K n ω (MvPolynomial.rename σ u) := by
  change IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.renameEquiv K σ).toRingEquiv
    (algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) u) =
    algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) (MvPolynomial.rename σ u)
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap _ u

lemma permAut_rootVar (ω : K) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    permAut K n ω σ (rootVar K n ω j) = rootVar K n ω (σ j) := by
  rw [rootVar, permAut_toRootField, MvPolynomial.rename_X, rootVar]

/-- `permAut` as a group homomorphism `S_n →* Gal(RootField / CoefficientField)`. -/
noncomputable def permAutHom (ω : K) :
    Equiv.Perm (Fin n) →* (RootField K n ω ≃ₐ[CoefficientField K n] RootField K n ω) where
  toFun := permAut K n ω
  map_one' := by
    ext x
    obtain ⟨a, b, -, rfl⟩ := exists_div_rootField K n ω x
    rw [map_div₀, permAut_toRootField, permAut_toRootField]
    simp
  map_mul' := fun σ τ => by
    ext x
    obtain ⟨a, b, -, rfl⟩ := exists_div_rootField K n ω x
    simp only [AlgEquiv.mul_apply, map_div₀, permAut_toRootField]
    congr 1 <;> rw [MvPolynomial.rename_rename] <;> rfl

lemma permAutHom_injective (ω : K) : Function.Injective (permAutHom K n ω) := by
  intro σ τ h
  apply Equiv.ext
  intro j
  have hj := congrArg (fun f => f (rootVar K n ω j)) h
  simp only [permAutHom, MonoidHom.coe_mk, OneHom.coe_mk, permAut_rootVar] at hj
  have hX : (MvPolynomial.X (σ j) : MvPolynomial (Fin n) K) = MvPolynomial.X (τ j) :=
    toRootField_injective K n ω hj
  have hval := congrArg (MvPolynomial.eval (fun k : Fin n => if k = σ j then (1 : K) else 0)) hX
  simp only [MvPolynomial.eval_X, ↓reduceIte] at hval
  by_contra hne
  rw [if_neg (Ne.symm hne)] at hval
  exact one_ne_zero hval

/-- `RootField K n ω` is a splitting field of `shiftedPoly K n ω` over `CoefficientField K n`. -/
lemma isSplittingField_rootField [CharP K 2] (hn : 0 < n) (ω : K) :
    Polynomial.IsSplittingField (CoefficientField K n) (RootField K n ω) (shiftedPoly K n ω) where
  splits' := by
    rw [map_shiftedPoly_eq_prod K n hn ω]
    exact Polynomial.Splits.prod fun j _ => Polynomial.Splits.X_sub_C _
  adjoin_rootSet' := by
    rw [eq_top_iff]
    intro x _
    have hmem_var : ∀ j : Fin n,
        rootVar K n ω j ∈ Algebra.adjoin (CoefficientField K n)
          ((shiftedPoly K n ω).rootSet (RootField K n ω)) := by
      intro j
      apply Algebra.subset_adjoin
      rw [Polynomial.mem_rootSet_of_ne]
      · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, map_shiftedPoly_eq_prod K n hn ω,
            Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      · intro h0
        have := congrArg (Polynomial.map (algebraMap (CoefficientField K n) (RootField K n ω))) h0
        rw [Polynomial.map_zero, map_shiftedPoly_eq_prod K n hn ω] at this
        have hmon : (∏ j : Fin n, (X - C (rootVar K n ω j))).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
        exact hmon.ne_zero this
    have hmem_mv : ∀ p : MvPolynomial (Fin n) K,
        toRootField K n ω p ∈
          Algebra.adjoin (CoefficientField K n) ((shiftedPoly K n ω).rootSet (RootField K n ω)) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hc : toRootField K n ω (MvPolynomial.C c) =
            algebraMap (CoefficientField K n) (RootField K n ω)
              (algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) (MvPolynomial.C c)) := by
          rw [algebraMap_toRootField]
          congr 1
          exact (AlgHom.commutes (shiftedVietaHom K n ω) c).symm
        rw [hc]
        exact Subalgebra.algebraMap_mem _ _
      | add p q hp hq =>
        rw [map_add]
        exact Subalgebra.add_mem _ hp hq
      | mul_X p j hp =>
        rw [map_mul]
        exact Subalgebra.mul_mem _ hp (hmem_var j)
    obtain ⟨a, b, hb0, rfl⟩ := exists_div_rootField K n ω x
    let rest : MvPolynomial (Fin n) K :=
      ∏ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)), MvPolynomial.rename σ b
    let symB : MvPolynomial (Fin n) K :=
      ∏ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ b
    have hsymB_eq : symB = b * rest := by
      simp only [symB, rest]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
      simp
    have hsymB_sym : symB ∈ MvPolynomial.symmetricSubalgebra (Fin n) K := by
      intro τ
      simp only [symB, map_prod]
      refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
      rw [MvPolynomial.rename_rename]
      rfl
    have hsymB_ne : symB ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro σ _ h0
      have : MvPolynomial.rename σ.symm (MvPolynomial.rename σ b) = 0 := by rw [h0, map_zero]
      rw [MvPolynomial.rename_rename] at this
      have h1 : σ.symm ∘ σ = id := by ext j; simp
      rw [h1, MvPolynomial.rename_id] at this
      exact hb0 this
    let preB : MvPolynomial (Fin n) K :=
      (shiftMvEquiv K n ω).symm ((vietaEquiv K n).symm ⟨symB, hsymB_sym⟩)
    have hpreB : shiftedVietaHom K n ω preB = symB := by
      change vietaHom K n (shiftMvEquiv K n ω preB) = symB
      simp [preB, vietaHom]
    have hsymB_alg :
        toRootField K n ω symB =
        algebraMap (CoefficientField K n) (RootField K n ω)
          (algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) preB) := by
      rw [algebraMap_toRootField, hpreB]
    have hb_ne : toRootField K n ω b ≠ 0 :=
      (injective_iff_map_eq_zero _).mp (toRootField_injective K n ω) b |>.mt hb0
    have hrest_ne : toRootField K n ω rest ≠ 0 := by
      intro h0
      have h1 : rest = 0 :=
        (injective_iff_map_eq_zero _).mp (toRootField_injective K n ω) rest h0
      rw [h1, mul_zero] at hsymB_eq
      exact hsymB_ne hsymB_eq
    have hrew :
        toRootField K n ω a / toRootField K n ω b =
        toRootField K n ω (a * rest) *
        algebraMap (CoefficientField K n) (RootField K n ω)
          ((algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) preB)⁻¹) := by
      rw [map_inv₀, ← hsymB_alg, hsymB_eq, map_mul, map_mul]
      field_simp [hb_ne, hrest_ne]
    rw [hrew]
    exact Subalgebra.mul_mem _ (hmem_mv (a * rest)) (Subalgebra.algebraMap_mem _ _)

/-- `shiftedPoly K n ω` is separable over `CoefficientField K n`. -/
lemma separable_shiftedPoly [CharP K 2] (hn : 0 < n) (ω : K) :
    (shiftedPoly K n ω).Separable := by
  rw [← Polynomial.separable_map (algebraMap (CoefficientField K n) (RootField K n ω)),
      map_shiftedPoly_eq_prod K n hn ω]
  rw [Polynomial.separable_prod_X_sub_C_iff']
  intro i _ j _ hij
  have hX : (MvPolynomial.X i : MvPolynomial (Fin n) K) = MvPolynomial.X j :=
    toRootField_injective K n ω hij
  have hval := congrArg (MvPolynomial.eval (fun k : Fin n => if k = i then (1 : K) else 0)) hX
  simp only [MvPolynomial.eval_X, ↓reduceIte] at hval
  by_contra hne
  rw [if_neg (Ne.symm hne)] at hval
  exact one_ne_zero hval

/-- `RootField K n ω` is Galois over `CoefficientField K n`. -/
lemma isGalois_rootField [CharP K 2] (hn : 0 < n) (ω : K) :
    IsGalois (CoefficientField K n) (RootField K n ω) := by
  have : Polynomial.IsSplittingField (CoefficientField K n) (RootField K n ω) (shiftedPoly K n ω) :=
    isSplittingField_rootField K n hn ω
  exact IsGalois.of_separable_splitting_field (separable_shiftedPoly K n hn ω)

/-- Every element of `RootField K n ω` fixed by all `permAut σ` is in `CoefficientField K n`. -/
lemma mem_range_of_permAut_fixed (ω : K) (x : RootField K n ω)
    (hfix : ∀ σ : Equiv.Perm (Fin n), permAut K n ω σ x = x) :
    ∃ c : CoefficientField K n, algebraMap (CoefficientField K n) (RootField K n ω) c = x := by
  obtain ⟨a, b, hb0, rfl⟩ := exists_div_rootField K n ω x
  let rest : MvPolynomial (Fin n) K :=
    ∏ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)), MvPolynomial.rename σ b
  let symB : MvPolynomial (Fin n) K :=
    ∏ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ b
  have hsymB_eq : symB = b * rest := by
    simp only [symB, rest]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
    simp
  have hsymB_sym : symB ∈ MvPolynomial.symmetricSubalgebra (Fin n) K := by
    intro τ
    simp only [symB, map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    rw [MvPolynomial.rename_rename]; rfl
  have hsymB_ne : symB ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro σ _ h0
    have : MvPolynomial.rename σ.symm (MvPolynomial.rename σ b) = 0 := by rw [h0, map_zero]
    rw [MvPolynomial.rename_rename] at this
    have h1 : σ.symm ∘ σ = id := by ext j; simp
    rw [h1, MvPolynomial.rename_id] at this
    exact hb0 this
  have hrest_ne : toRootField K n ω rest ≠ 0 := by
    intro h0
    have h1 : rest = 0 := (injective_iff_map_eq_zero _).mp (toRootField_injective K n ω) rest h0
    rw [h1, mul_zero] at hsymB_eq
    exact hsymB_ne hsymB_eq
  have hsymA_sym : a * rest ∈ MvPolynomial.symmetricSubalgebra (Fin n) K := by
    intro τ
    have hτ := hfix τ
    have hdiv_eq : toRootField K n ω a / toRootField K n ω b =
        toRootField K n ω (a * rest) / toRootField K n ω symB := by
      rw [hsymB_eq, map_mul, map_mul, mul_div_mul_right _ _ hrest_ne]
    rw [hdiv_eq, map_div₀, permAut_toRootField, permAut_toRootField, hsymB_sym τ] at hτ
    have hsymB_ne' : toRootField K n ω symB ≠ 0 :=
      (injective_iff_map_eq_zero _).mp (toRootField_injective K n ω) symB |>.mt hsymB_ne
    have hnum := (div_left_inj' hsymB_ne').mp hτ
    exact toRootField_injective K n ω hnum
  let preA := (shiftMvEquiv K n ω).symm ((vietaEquiv K n).symm ⟨a * rest, hsymA_sym⟩)
  let preB := (shiftMvEquiv K n ω).symm ((vietaEquiv K n).symm ⟨symB, hsymB_sym⟩)
  have hpreA : shiftedVietaHom K n ω preA = a * rest := by
    change vietaHom K n (shiftMvEquiv K n ω preA) = a * rest; simp [preA, vietaHom]
  have hpreB : shiftedVietaHom K n ω preB = symB := by
    change vietaHom K n (shiftMvEquiv K n ω preB) = symB; simp [preB, vietaHom]
  refine ⟨algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) preA /
          algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) preB, ?_⟩
  rw [map_div₀, algebraMap_toRootField, algebraMap_toRootField, hpreA, hpreB,
      hsymB_eq, map_mul, map_mul, mul_div_mul_right _ _ hrest_ne]

/-- `permAutHom` is an isomorphism `Equiv.Perm (Fin n) ≃* Gal(RootField / CoefficientField)`. -/
noncomputable def permAutEquiv [CharP K 2] (hn : 0 < n) (ω : K) :
    Equiv.Perm (Fin n) ≃* (RootField K n ω ≃ₐ[CoefficientField K n] RootField K n ω) := by
  have : Polynomial.IsSplittingField (CoefficientField K n) (RootField K n ω) (shiftedPoly K n ω) :=
    isSplittingField_rootField K n hn ω
  have : FiniteDimensional (CoefficientField K n) (RootField K n ω) :=
    Polynomial.IsSplittingField.finiteDimensional (RootField K n ω) (shiftedPoly K n ω)
  have : IsGalois (CoefficientField K n) (RootField K n ω) := isGalois_rootField K n hn ω
  refine MulEquiv.ofBijective (permAutHom K n ω) ⟨permAutHom_injective K n ω, ?_⟩
  -- Surjectivity: the fixed field of range(permAutHom) is ⊥, so range(permAutHom) = ⊤!
  intro φ
  have hfix : IntermediateField.fixedField (permAutHom K n ω).range = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_bot]
    apply mem_range_of_permAut_fixed K n ω x
    intro σ
    exact hx ⟨permAutHom K n ω σ, ⟨σ, rfl⟩⟩
  have htop : (permAutHom K n ω).range = ⊤ := by
    have h1 := IntermediateField.fixingSubgroup_fixedField (permAutHom K n ω).range
    rw [hfix, IntermediateField.fixingSubgroup_bot] at h1
    exact h1.symm
  have : φ ∈ (permAutHom K n ω).range := by rw [htop]; trivial
  exact this


/-- `shiftField K n ω` is a splitting field of `shiftedPoly K n ω` over `CoefficientField K n`. -/
lemma isSplittingField_shiftField (ω : K) :
    Polynomial.IsSplittingField (CoefficientField K n) (shiftField K n ω) (shiftedPoly K n ω) :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

/-- `RootField K n ω ≃ₐ[CoefficientField K n] shiftField K n ω`. -/
noncomputable def shiftFieldEquiv [CharP K 2] (hn : 0 < n) (ω : K) :
    RootField K n ω ≃ₐ[CoefficientField K n] shiftField K n ω := by
  have : Polynomial.IsSplittingField (CoefficientField K n) (RootField K n ω) (shiftedPoly K n ω) :=
    isSplittingField_rootField K n hn ω
  have : Polynomial.IsSplittingField (CoefficientField K n) (shiftField K n ω) (shiftedPoly K n ω) :=
    isSplittingField_shiftField K n ω
  exact (Polynomial.IsSplittingField.algEquiv (RootField K n ω) (shiftedPoly K n ω)).trans
    (Polynomial.IsSplittingField.algEquiv (shiftField K n ω) (shiftedPoly K n ω)).symm

/-! ### Section 2b: Universal Berlekamp Discriminant `δ, ξ, β` -/

/-- Ordered pairs `(r, s)` with `r < s` in `Fin n`. -/
def ltPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2

/-- Symmetric polynomial `δ_symm = ∏_{r < s} (t_r + t_s)` in characteristic 2. -/
noncomputable def deltaSymm : MvPolynomial (Fin n) K :=
  ∏ p ∈ ltPairs n, (MvPolynomial.X p.1 + MvPolynomial.X p.2)

/-- Symmetric polynomial `ξ_symm = ∑_{r < s} t_r t_s ∏_{q ≠ (r,s)} (t_{q.1} + t_{q.2})^2`. -/
noncomputable def xiSymm : MvPolynomial (Fin n) K :=
  ∑ p ∈ ltPairs n,
    MvPolynomial.X p.1 * MvPolynomial.X p.2 *
      ∏ q ∈ (ltPairs n).erase p, (MvPolynomial.X q.1 + MvPolynomial.X q.2) ^ 2

/-- Action of a permutation `σ` on ordered pairs `ltPairs n` (reordering `(σ r, σ s)` to be `<`). -/
def permOnLtPairs (σ : Equiv.Perm (Fin n)) : Equiv.Perm {p : Fin n × Fin n // p ∈ ltPairs n} :=
  let toF : {p : Fin n × Fin n // p ∈ ltPairs n} → {p : Fin n × Fin n // p ∈ ltPairs n} :=
    fun ⟨⟨r, s⟩, h⟩ =>
      have hne : σ r ≠ σ s := σ.injective.ne (ne_of_lt (Finset.mem_filter.mp h).2)
      if hlt : σ r < σ s then
        ⟨(σ r, σ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      else
        ⟨(σ s, σ r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩⟩
  let invF : {p : Fin n × Fin n // p ∈ ltPairs n} → {p : Fin n × Fin n // p ∈ ltPairs n} :=
    fun ⟨⟨r, s⟩, h⟩ =>
      have hne : σ.symm r ≠ σ.symm s := σ.symm.injective.ne (ne_of_lt (Finset.mem_filter.mp h).2)
      if hlt : σ.symm r < σ.symm s then
        ⟨(σ.symm r, σ.symm s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      else
        ⟨(σ.symm s, σ.symm r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩⟩
  { toFun := toF
    invFun := invF
    left_inv := fun ⟨⟨r, s⟩, h⟩ => by
      have hrs : r < s := (Finset.mem_filter.mp h).2
      simp only [toF, invF]
      split_ifs with h1 h2 h3
      · ext <;> simp
      · exfalso; apply h2; simpa using hrs
      · exfalso; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h3; exact absurd hrs (not_lt.mpr h3.le)
      · ext <;> simp
    right_inv := fun ⟨⟨r, s⟩, h⟩ => by
      have hrs : r < s := (Finset.mem_filter.mp h).2
      simp only [toF, invF]
      split_ifs with h1 h2 h3
      · ext <;> simp
      · exfalso; apply h2; simpa using hrs
      · exfalso; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h3; exact absurd hrs (not_lt.mpr h3.le)
      · ext <;> simp }

lemma rename_add_pair (σ : Equiv.Perm (Fin n)) (p : {p : Fin n × Fin n // p ∈ ltPairs n}) :
    MvPolynomial.rename σ (MvPolynomial.X p.1.1 + MvPolynomial.X p.1.2 : MvPolynomial (Fin n) K) =
      MvPolynomial.X (permOnLtPairs n σ p).1.1 + MvPolynomial.X (permOnLtPairs n σ p).1.2 := by
  rcases p with ⟨⟨r, s⟩, h⟩
  simp only [map_add, MvPolynomial.rename_X, permOnLtPairs, Equiv.coe_fn_mk]
  split_ifs
  · rfl
  · exact add_comm _ _

lemma rename_mul_pair (σ : Equiv.Perm (Fin n)) (p : {p : Fin n × Fin n // p ∈ ltPairs n}) :
    MvPolynomial.rename σ (MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2 : MvPolynomial (Fin n) K) =
      MvPolynomial.X (permOnLtPairs n σ p).1.1 * MvPolynomial.X (permOnLtPairs n σ p).1.2 := by
  rcases p with ⟨⟨r, s⟩, h⟩
  simp only [map_mul, MvPolynomial.rename_X, permOnLtPairs, Equiv.coe_fn_mk]
  split_ifs
  · rfl
  · exact mul_comm _ _

lemma deltaSymm_mem_symmetric : deltaSymm K n ∈ MvPolynomial.symmetricSubalgebra (Fin n) K := by
  intro σ
  simp only [deltaSymm, map_prod]
  rw [← Finset.prod_attach (ltPairs n), ← Finset.prod_attach (ltPairs n)]
  refine Fintype.prod_equiv (permOnLtPairs n σ) _ _ fun p => ?_
  exact rename_add_pair K n σ p

lemma xiSymm_mem_symmetric : xiSymm K n ∈ MvPolynomial.symmetricSubalgebra (Fin n) K := by
  intro σ
  simp only [xiSymm, map_sum, map_mul, map_prod, map_pow]
  rw [← Finset.sum_attach (ltPairs n), ← Finset.sum_attach (ltPairs n)]
  refine Fintype.sum_equiv (permOnLtPairs n σ) _ _ fun p => ?_
  have hmul : MvPolynomial.rename σ (MvPolynomial.X p.1.1 : MvPolynomial (Fin n) K) *
      MvPolynomial.rename σ (MvPolynomial.X p.1.2) =
      MvPolynomial.X (permOnLtPairs n σ p).1.1 * MvPolynomial.X (permOnLtPairs n σ p).1.2 := by
    rw [← map_mul, rename_mul_pair K n σ p]
  rw [hmul]
  congr 1
  refine Finset.prod_bij (fun q hq => (permOnLtPairs n σ ⟨q, Finset.mem_of_mem_erase hq⟩).1)
    ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_erase]
    refine ⟨?_, (permOnLtPairs n σ ⟨q, Finset.mem_of_mem_erase hq⟩).2⟩
    intro heq
    have hsub : permOnLtPairs n σ ⟨q, Finset.mem_of_mem_erase hq⟩ = permOnLtPairs n σ p :=
      Subtype.ext heq
    have hqp : q = p.1 := congrArg Subtype.val ((permOnLtPairs n σ).injective hsub)
    exact (Finset.mem_erase.mp hq).1 hqp
  · intro q₁ hq₁ q₂ hq₂ heq
    have hsub : permOnLtPairs n σ ⟨q₁, Finset.mem_of_mem_erase hq₁⟩ =
        permOnLtPairs n σ ⟨q₂, Finset.mem_of_mem_erase hq₂⟩ := Subtype.ext heq
    exact congrArg Subtype.val ((permOnLtPairs n σ).injective hsub)
  · intro q hq
    let q' := (permOnLtPairs n σ).symm ⟨q, Finset.mem_of_mem_erase hq⟩
    refine ⟨q'.1, ?_, ?_⟩
    · rw [Finset.mem_erase]
      refine ⟨?_, q'.2⟩
      intro heq
      have h1 : q' = p := Subtype.ext heq
      have h2 := congrArg (permOnLtPairs n σ) h1
      simp only [q', Equiv.apply_symm_apply] at h2
      exact (Finset.mem_erase.mp hq).1 (congrArg Subtype.val h2)
    · simp [q']
  · intro q hq
    rw [rename_add_pair K n σ ⟨q, Finset.mem_of_mem_erase hq⟩]

/-- Universal Berlekamp denominator `δ ∈ K[X_0,...,X_{n-1}]`. -/
noncomputable def berlDelta : MvPolynomial (Fin n) K :=
  (vietaEquiv K n).symm ⟨deltaSymm K n, deltaSymm_mem_symmetric K n⟩

/-- Universal Berlekamp numerator `ξ ∈ K[X_0,...,X_{n-1}]`. -/
noncomputable def berlXi : MvPolynomial (Fin n) K :=
  (vietaEquiv K n).symm ⟨xiSymm K n, xiSymm_mem_symmetric K n⟩

lemma vietaHom_berlDelta : vietaHom K n (berlDelta K n) = deltaSymm K n := by
  simp [vietaHom, berlDelta]

lemma vietaHom_berlXi : vietaHom K n (berlXi K n) = xiSymm K n := by
  simp [vietaHom, berlXi]

/-- The shifted Berlekamp value `B_ω = shift⁻¹(ξ) / shift⁻¹(δ)^2 ∈ CoefficientField K n`. -/
noncomputable def berlVal (ω : K) : CoefficientField K n :=
  algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) ((shiftMvEquiv K n ω).symm (berlXi K n)) /
  (algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) ((shiftMvEquiv K n ω).symm (berlDelta K n))) ^ 2

/-- The Berlekamp Artin-Schreier element `β = ∑_{r < s} t_r / (t_r + t_s)` in `RootField K n ω`. -/
noncomputable def berlBeta (ω : K) : RootField K n ω :=
  ∑ p ∈ ltPairs n, rootVar K n ω p.1 / (rootVar K n ω p.1 + rootVar K n ω p.2)

lemma rootVar_add_ne_zero [CharP K 2] (ω : K) {r s : Fin n} (hrs : r ≠ s) :
    rootVar K n ω r + rootVar K n ω s ≠ 0 := by
  intro h
  have hX : (MvPolynomial.X r + MvPolynomial.X s : MvPolynomial (Fin n) K) = 0 :=
    (injective_iff_map_eq_zero _).mp (toRootField_injective K n ω) _ (by simpa [rootVar] using h)
  have hval := congrArg (MvPolynomial.eval (fun k : Fin n => if k = r then (1 : K) else 0)) hX
  simp only [map_add, MvPolynomial.eval_X, ↓reduceIte, if_neg hrs.symm, add_zero, map_zero] at hval
  exact one_ne_zero hval

/-- `berlBeta ^ 2 + berlBeta = algebraMap (CoefficientField K n) (RootField K n ω) (berlVal K n ω)`. -/
lemma berlBeta_sq_add_self [CharP K 2] (ω : K) :
    (berlBeta K n ω) ^ 2 + berlBeta K n ω =
      algebraMap (CoefficientField K n) (RootField K n ω) (berlVal K n ω) := by
  -- First simplify LHS in char 2: ∑_{r < s} t_r * t_s / (t_r + t_s)^2
  have hlhs : (berlBeta K n ω) ^ 2 + berlBeta K n ω =
      ∑ p ∈ ltPairs n, rootVar K n ω p.1 * rootVar K n ω p.2 /
        (rootVar K n ω p.1 + rootVar K n ω p.2) ^ 2 := by
    simp only [berlBeta, sum_sq_char2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hne : rootVar K n ω p.1 + rootVar K n ω p.2 ≠ 0 :=
      rootVar_add_ne_zero K n ω (ne_of_lt (Finset.mem_filter.mp hp).2)
    rw [div_pow]
    field_simp [hne]
    rw [← add_assoc, add_self_eq_zero_char2, zero_add]
  rw [hlhs]
  -- Now simplify RHS: toRootField xiSymm / (toRootField deltaSymm)^2
  have hrhs : algebraMap (CoefficientField K n) (RootField K n ω) (berlVal K n ω) =
      toRootField K n ω (xiSymm K n) / (toRootField K n ω (deltaSymm K n)) ^ 2 := by
    simp only [berlVal, map_div₀, map_pow, algebraMap_toRootField]
    have hxi : shiftedVietaHom K n ω ((shiftMvEquiv K n ω).symm (berlXi K n)) = xiSymm K n := by
      change vietaHom K n (shiftMvEquiv K n ω ((shiftMvEquiv K n ω).symm (berlXi K n))) = _
      simp [vietaHom_berlXi]
    have hdel : shiftedVietaHom K n ω ((shiftMvEquiv K n ω).symm (berlDelta K n)) = deltaSymm K n := by
      change vietaHom K n (shiftMvEquiv K n ω ((shiftMvEquiv K n ω).symm (berlDelta K n))) = _
      simp [vietaHom_berlDelta]
    rw [hxi, hdel]
  rw [hrhs]
  have hdel_ne : toRootField K n ω (deltaSymm K n) ≠ 0 := by
    simp only [deltaSymm, map_prod, map_add]
    exact Finset.prod_ne_zero_iff.mpr fun p hp =>
      rootVar_add_ne_zero K n ω (ne_of_lt (Finset.mem_filter.mp hp).2)
  rw [eq_div_iff (pow_ne_zero 2 hdel_ne)]
  simp only [xiSymm, deltaSymm, map_sum, map_mul, map_prod, map_pow, map_add, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hne : rootVar K n ω p.1 + rootVar K n ω p.2 ≠ 0 :=
    rootVar_add_ne_zero K n ω (ne_of_lt (Finset.mem_filter.mp hp).2)
  rw [← Finset.prod_pow, ← Finset.mul_prod_erase _ _ hp]
  change (rootVar K n ω p.1 * rootVar K n ω p.2 / (rootVar K n ω p.1 + rootVar K n ω p.2) ^ 2) *
      ((rootVar K n ω p.1 + rootVar K n ω p.2) ^ 2 *
        ∏ q ∈ (ltPairs n).erase p, (rootVar K n ω q.1 + rootVar K n ω q.2) ^ 2) =
      rootVar K n ω p.1 * rootVar K n ω p.2 *
        ∏ q ∈ (ltPairs n).erase p, (rootVar K n ω q.1 + rootVar K n ω q.2) ^ 2
  rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hne)]

/-- Action of a transposition `Equiv.swap u v` on `berlBeta`: adds `1`! -/
lemma permAut_swap_berlBeta [CharP K 2] (ω : K) {u v : Fin n} (huv : u < v) :
    permAut K n ω (Equiv.swap u v) (berlBeta K n ω) = berlBeta K n ω + 1 := by
  -- Use `permOnLtPairs n (Equiv.swap u v)` to reindex the sum!
  -- Each term `p = (r, s)` with `r < s` maps to `t_{σ r} / (t_{σ r} + t_{σ s})`.
  -- If `σ r < σ s`, it matches the term at `permOnLtPairs σ p`.
  -- If `σ s < σ r`, it equals `term(permOnLtPairs σ p) + 1`!
  -- How many pairs `r < s` are inverted by `Equiv.swap u v`?
  -- Wait: `(u, v)` is inverted (1), and for each `w` with `u < w < v`, BOTH `(u, w)` and `(w, v)` are inverted (2 per `w`, which is 0 mod 2!)!
  -- Total number of inversions of `swap u v` is `1 + 2 * (v - u - 1)` = ODD!
  let σ := Equiv.swap u v
  have hsum : permAut K n ω σ (berlBeta K n ω) =
      berlBeta K n ω + ∑ p ∈ (ltPairs n).filter (fun p => σ p.2 < σ p.1), (1 : RootField K n ω) := by
    simp only [berlBeta, map_sum, map_div₀, map_add, permAut_rootVar]
    -- Split each term using permOnLtPairs
    rw [← Finset.sum_attach (ltPairs n)]
    have hsplit : ∀ p : {x // x ∈ ltPairs n},
        rootVar K n ω (σ p.1.1) / (rootVar K n ω (σ p.1.1) + rootVar K n ω (σ p.1.2)) =
        rootVar K n ω (permOnLtPairs n σ p).1.1 /
          (rootVar K n ω (permOnLtPairs n σ p).1.1 + rootVar K n ω (permOnLtPairs n σ p).1.2) +
        if σ p.1.2 < σ p.1.1 then 1 else 0 := by
      rintro ⟨⟨r, s⟩, h⟩
      have hrs : r < s := (Finset.mem_filter.mp h).2
      have hne : σ r ≠ σ s := σ.injective.ne (ne_of_lt hrs)
      simp only [permOnLtPairs, Equiv.coe_fn_mk]
      split_ifs with h1 h2 h3
      · exfalso; exact absurd h1 (not_lt.mpr h2.le)
      · rw [add_zero]
      · -- σ s < σ r: t_{σ r} / (t_{σ r} + t_{σ s}) = t_{σ s} / (t_{σ s} + t_{σ r}) + 1
        have hden : rootVar K n ω (σ s) + rootVar K n ω (σ r) ≠ 0 :=
          rootVar_add_ne_zero K n ω hne.symm
        rw [add_comm (rootVar K n ω (σ r)) (rootVar K n ω (σ s))]
        field_simp [hden]
        have h2' := add_self_eq_zero_char2 (rootVar K n ω (σ s))
        calc rootVar K n ω (σ r)
            = 0 + rootVar K n ω (σ r) := (zero_add _).symm
          _ = (rootVar K n ω (σ s) + rootVar K n ω (σ s)) + rootVar K n ω (σ r) := by rw [h2']
          _ = rootVar K n ω (σ s) + (rootVar K n ω (σ s) + rootVar K n ω (σ r)) := by ring
      · exfalso
        exact h3 (lt_of_le_of_ne (not_lt.mp h1) hne.symm)
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_attach (ltPairs n)]
      exact Fintype.sum_equiv (permOnLtPairs n σ) _ _ fun _ => rfl
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const]
      congr 1
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨p.2, (Finset.mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ h; exact Subtype.ext h
      · intro p hp
        exact ⟨⟨p, (Finset.mem_filter.mp hp).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
  rw [hsum]
  congr 1
  -- Show the inverted pairs of `σ = Equiv.swap u v` (`u < v`) have ODD cardinality!
  -- Specifically, `(u, v)` is inverted, and all other inverted pairs pair up as `(u, w) ↔ (w, v)` for `u < w < v`.
  let invSet := (ltPairs n).filter (fun p => σ p.2 < σ p.1)
  have huv_mem : (u, v) ∈ invSet := by
    simp only [invSet, ltPairs, Finset.mem_filter, Finset.mem_univ, true_and, σ,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact ⟨huv, huv⟩
  rw [← Finset.add_sum_erase _ _ huv_mem]
  suffices hrest : ∑ p ∈ invSet.erase (u, v), (1 : RootField K n ω) = 0 by rw [hrest, add_zero]
  -- Every element of `invSet.erase (u, v)` is either `(u, w)` or `(w, v)` with `u < w < v`!
  let mid : Finset (Fin n) := Finset.univ.filter fun w => u < w ∧ w < v
  have hcard_eq : (invSet.erase (u, v)).card = 2 * mid.card := by
    have heq : invSet.erase (u, v) = mid.image (fun w => (u, w)) ∪ mid.image (fun w => (w, v)) := by
      ext ⟨r, s⟩
      simp only [invSet, ltPairs, mid, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hne_uv, hrs, hinv⟩
        by_cases hru : r = u
        · have hsv : s ≠ v := fun h => hne_uv (Prod.ext hru h)
          have hsu : s ≠ u := ne_of_gt (hru ▸ hrs)
          rw [hru] at hrs hinv
          simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hsu hsv] at hinv
          exact Or.inl ⟨s, ⟨hrs, hinv⟩, hru.symm, rfl⟩
        · by_cases hrv : r = v
          · have hrs' : v < s := hrv ▸ hrs
            have hsu : s ≠ u := ne_of_gt (lt_trans huv hrs')
            have hsv : s ≠ v := ne_of_gt hrs'
            rw [hrv] at hinv
            simp only [σ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hsu hsv] at hinv
            exact absurd (lt_trans huv hrs') (not_lt.mpr hinv.le)
          · by_cases hsu : s = u
            · have hrs' : r < u := hsu ▸ hrs
              rw [hsu] at hinv
              simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hru hrv] at hinv
              exact absurd hrs' (not_lt.mpr (lt_trans huv hinv).le)
            · by_cases hsv : s = v
              · have hrs' : r < v := hsv ▸ hrs
                rw [hsv] at hinv
                simp only [σ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hru hrv] at hinv
                exact Or.inr ⟨r, ⟨hinv, hrs'⟩, rfl, hsv.symm⟩
              · simp only [σ, Equiv.swap_apply_of_ne_of_ne hru hrv,
                  Equiv.swap_apply_of_ne_of_ne hsu hsv] at hinv
                exact absurd hrs (not_lt.mpr hinv.le)
      · rintro (⟨w, ⟨huw, hwv⟩, rfl, rfl⟩ | ⟨w, ⟨huw, hwv⟩, rfl, rfl⟩)
        · refine ⟨fun h => ne_of_lt hwv (Prod.mk.inj h).2, huw, ?_⟩
          simp only [σ, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne (ne_of_gt huw) (ne_of_lt hwv)]
          exact hwv
        · refine ⟨fun h => ne_of_gt huw (Prod.mk.inj h).1, hwv, ?_⟩
          simp only [σ, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne (ne_of_gt huw) (ne_of_lt hwv)]
          exact huw
    rw [heq, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), two_mul]
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨w₂, hw₂, h2⟩ := Finset.mem_image.mp hp2
      have hw₂u : w₂ = u := (Prod.mk.inj h2).1
      exact ne_of_gt (Finset.mem_filter.mp hw₂).2.1 hw₂u
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_eq, Nat.cast_mul, Nat.cast_ofNat,
      CharTwo.two_eq_zero, zero_mul]

/-- For every `σ : Equiv.Perm (Fin n)`, `permAut σ berlBeta = berlBeta` if `sign σ = 1`
and `berlBeta + 1` if `sign σ = -1`. -/
lemma permAut_berlBeta [CharP K 2] (ω : K) (σ : Equiv.Perm (Fin n)) :
    permAut K n ω σ (berlBeta K n ω) =
      if Equiv.Perm.sign σ = 1 then berlBeta K n ω else berlBeta K n ω + 1 := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : permAut K n ω 1 = 1 := map_one (permAutHom K n ω)
    simp [h1]
  | swap_mul f x y hxy ih =>
    have hmul : permAut K n ω (Equiv.swap x y * f) =
        permAut K n ω (Equiv.swap x y) * permAut K n ω f :=
      map_mul (permAutHom K n ω) (Equiv.swap x y) f
    rw [hmul, AlgEquiv.mul_apply, ih]
    have hswap : permAut K n ω (Equiv.swap x y) (berlBeta K n ω) = berlBeta K n ω + 1 := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact permAut_swap_berlBeta K n ω hlt
      · rw [Equiv.swap_comm]; exact permAut_swap_berlBeta K n ω hgt
    rw [map_mul, Equiv.Perm.sign_swap hxy]
    rcases Int.units_eq_one_or (Equiv.Perm.sign f) with hf | hf
    · simp [hf, hswap]
    · simp only [hf, mul_neg_one, neg_neg, ↓reduceIte, show (-1 : ℤˣ) ≠ 1 by decide,
        map_add, map_one, hswap, add_assoc, add_self_eq_zero_char2, add_zero]

end Vieta


/-! ### Section 3: Compositum Galois Group & Artin-Schreier Reduction -/

section Compositum

variable (K : Type) [Field K] [CharP K 2] (n m : ℕ) (ω : Fin m → K)

/-- Compositum `⨆ i, shiftField K n (ω i)` as an `IntermediateField`. -/
noncomputable abbrev compField :
    IntermediateField (CoefficientField K n) (AlgebraicClosure (CoefficientField K n)) :=
  ⨆ i : Fin m, shiftField K n (ω i)

lemma shiftedPoly_ne_zero (hn0 : 0 < n) (c : K) : shiftedPoly K n c ≠ 0 := by
  intro h0
  have := congrArg (Polynomial.map (algebraMap (CoefficientField K n) (RootField K n c))) h0
  rw [Polynomial.map_zero, map_shiftedPoly_eq_prod K n hn0 c] at this
  have hmon : (∏ j : Fin n, (X - C (rootVar K n c j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  exact hmon.ne_zero this

lemma isGalois_shiftField (hn0 : 0 < n) (c : K) :
    IsGalois (CoefficientField K n) (shiftField K n c) := by
  have : Polynomial.IsSplittingField (CoefficientField K n) (shiftField K n c) (shiftedPoly K n c) :=
    isSplittingField_shiftField K n c
  exact IsGalois.of_separable_splitting_field (separable_shiftedPoly K n hn0 c)

lemma isSplittingField_compField (hn0 : 0 < n) :
    Polynomial.IsSplittingField (CoefficientField K n) (compField K n m ω)
      (∏ i : Fin m, shiftedPoly K n (ω i)) := by
  have h0 : ∏ i ∈ (Finset.univ : Finset (Fin m)), shiftedPoly K n (ω i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => shiftedPoly_ne_zero K n hn0 (ω i)
  have h := IntermediateField.isSplittingField_iSup (s := (Finset.univ : Finset (Fin m))) h0
    (fun i _ => isSplittingField_shiftField K n (ω i))
  have hsup : (⨆ i ∈ (Finset.univ : Finset (Fin m)), shiftField K n (ω i)) = compField K n m ω := by
    simp [compField]
  rwa [hsup] at h

lemma finiteDimensional_compField (hn0 : 0 < n) :
    FiniteDimensional (CoefficientField K n) (compField K n m ω) := by
  have : Polynomial.IsSplittingField (CoefficientField K n) (compField K n m ω)
      (∏ i : Fin m, shiftedPoly K n (ω i)) := isSplittingField_compField K n m ω hn0
  exact Polynomial.IsSplittingField.finiteDimensional (compField K n m ω)
    (∏ i : Fin m, shiftedPoly K n (ω i))

lemma isGalois_compField (hn0 : 0 < n) :
    IsGalois (CoefficientField K n) (compField K n m ω) := by
  have : Polynomial.IsSplittingField (CoefficientField K n) (compField K n m ω)
      (∏ i : Fin m, shiftedPoly K n (ω i)) := isSplittingField_compField K n m ω hn0
  have hnorm : Normal (CoefficientField K n) (compField K n m ω) :=
    Normal.of_isSplittingField (∏ i : Fin m, shiftedPoly K n (ω i))
  have hsep : Algebra.IsSeparable (CoefficientField K n) (compField K n m ω) := by
    have : ∀ i : Fin m, Algebra.IsSeparable (CoefficientField K n) (shiftField K n (ω i)) :=
      fun i => (isGalois_shiftField K n hn0 (ω i)).to_isSeparable
    exact IntermediateField.isSeparable_iSup (CoefficientField K n)
      (AlgebraicClosure (CoefficientField K n))
  exact { to_isSeparable := hsep, to_normal := hnorm }

/-- Canonical restriction of `φ ∈ Gal(compField / E)` to `shiftField (ω i)`. -/
noncomputable def restrictToShift (hn0 : 0 < n) (i : Fin m)
    (φ : compField K n m ω ≃ₐ[CoefficientField K n] compField K n m ω) :
    shiftField K n (ω i) ≃ₐ[CoefficientField K n] shiftField K n (ω i) :=
  have : Normal (CoefficientField K n) (shiftField K n (ω i)) :=
    (isGalois_shiftField K n hn0 (ω i)).to_normal
  letI : Algebra (shiftField K n (ω i)) (compField K n m ω) :=
    (IntermediateField.inclusion (le_iSup (fun j => shiftField K n (ω j)) i)).toRingHom.toAlgebra
  letI : IsScalarTower (CoefficientField K n) (shiftField K n (ω i)) (compField K n m ω) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  AlgEquiv.restrictNormal φ (shiftField K n (ω i))

lemma restrictToShift_commutes (hn0 : 0 < n) (i : Fin m)
    (φ : compField K n m ω ≃ₐ[CoefficientField K n] compField K n m ω)
    (x : shiftField K n (ω i)) :
    IntermediateField.inclusion (le_iSup (fun j => shiftField K n (ω j)) i)
      (restrictToShift K n m ω hn0 i φ x) =
    φ (IntermediateField.inclusion (le_iSup (fun j => shiftField K n (ω j)) i) x) := by
  have : Normal (CoefficientField K n) (shiftField K n (ω i)) :=
    (isGalois_shiftField K n hn0 (ω i)).to_normal
  let : Algebra (shiftField K n (ω i)) (compField K n m ω) :=
    (IntermediateField.inclusion (le_iSup (fun j => shiftField K n (ω j)) i)).toRingHom.toAlgebra
  let : IsScalarTower (CoefficientField K n) (shiftField K n (ω i)) (compField K n m ω) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact AlgEquiv.restrictNormal_commutes φ (shiftField K n (ω i)) x

/-- Restriction of an automorphism of `compField` to `shiftField (ω i)` as an element of `S_n`. -/
noncomputable def galToPerm (hn0 : 0 < n) :
    (compField K n m ω ≃ₐ[CoefficientField K n] compField K n m ω) →*
      (Fin m → Equiv.Perm (Fin n)) where
  toFun φ i :=
    (permAutEquiv K n hn0 (ω i)).symm
      ((shiftFieldEquiv K n hn0 (ω i)).trans
        ((restrictToShift K n m ω hn0 i φ).trans (shiftFieldEquiv K n hn0 (ω i)).symm))
  map_one' := by
    funext i
    simp only [Pi.one_apply]
    apply (permAutEquiv K n hn0 (ω i)).injective
    simp only [MulEquiv.apply_symm_apply, map_one]
    ext x
    apply (shiftFieldEquiv K n hn0 (ω i)).injective
    apply (IntermediateField.inclusion (le_iSup (fun j => shiftField K n (ω j)) i)).injective
    simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, AlgEquiv.one_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [restrictToShift_commutes]
    rfl
  map_mul' := fun φ₁ φ₂ => by
    funext i
    simp only [Pi.mul_apply]
    apply (permAutEquiv K n hn0 (ω i)).injective
    simp only [map_mul, MulEquiv.apply_symm_apply]
    ext x
    apply (shiftFieldEquiv K n hn0 (ω i)).injective
    apply (IntermediateField.inclusion (le_iSup (fun j => shiftField K n (ω j)) i)).injective
    simp only [AlgEquiv.trans_apply, AlgEquiv.mul_apply, AlgEquiv.apply_symm_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [restrictToShift_commutes, restrictToShift_commutes, restrictToShift_commutes]
    rfl

lemma galToPerm_injective (hn0 : 0 < n) : Function.Injective (galToPerm K n m ω hn0) := by
  rw [injective_iff_map_eq_one]
  intro φ hφ
  let fixSub : IntermediateField (CoefficientField K n) (AlgebraicClosure (CoefficientField K n)) :=
    { carrier := {x | ∃ hx : x ∈ compField K n m ω, (φ ⟨x, hx⟩).1 = x}
      mul_mem' := fun ⟨ha, hfa⟩ ⟨hb, hfb⟩ =>
        ⟨(compField K n m ω).mul_mem ha hb, by
          have := congrArg Subtype.val (map_mul φ ⟨_, ha⟩ ⟨_, hb⟩)
          simpa [hfa, hfb] using this⟩
      add_mem' := fun ⟨ha, hfa⟩ ⟨hb, hfb⟩ =>
        ⟨(compField K n m ω).add_mem ha hb, by
          have := congrArg Subtype.val (map_add φ ⟨_, ha⟩ ⟨_, hb⟩)
          simpa [hfa, hfb] using this⟩
      inv_mem' := fun {a} ⟨ha, hfa⟩ =>
        ⟨(compField K n m ω).inv_mem ha, by
          have h1 : (φ ⟨a, ha⟩⁻¹).1 = ((φ ⟨a, ha⟩).1)⁻¹ := congrArg Subtype.val (map_inv₀ φ ⟨a, ha⟩)
          rw [hfa] at h1; exact h1⟩
      algebraMap_mem' := fun c =>
        ⟨(compField K n m ω).algebraMap_mem c, by
          have := congrArg Subtype.val (φ.commutes c)
          exact this⟩ }
  have hle_fix : compField K n m ω ≤ fixSub := by
    rw [compField, iSup_le_iff]
    intro i x hx
    have hle : shiftField K n (ω i) ≤ compField K n m ω := le_iSup (fun j => shiftField K n (ω j)) i
    refine ⟨hle hx, ?_⟩
    have hi := congrFun hφ i
    simp only [galToPerm, MonoidHom.coe_mk, OneHom.coe_mk, Pi.one_apply] at hi
    have hconj : (shiftFieldEquiv K n hn0 (ω i)).trans
        ((restrictToShift K n m ω hn0 i φ).trans (shiftFieldEquiv K n hn0 (ω i)).symm) = 1 := by
      have := congrArg (permAutEquiv K n hn0 (ω i)) hi
      simpa using this
    have hrid : restrictToShift K n m ω hn0 i φ ⟨x, hx⟩ = ⟨x, hx⟩ := by
      have h1 := congrArg (fun f => f ((shiftFieldEquiv K n hn0 (ω i)).symm ⟨x, hx⟩)) hconj
      have h2 := congrArg (shiftFieldEquiv K n hn0 (ω i)) h1
      simpa using h2
    have hcomm := restrictToShift_commutes K n m ω hn0 i φ ⟨x, hx⟩
    rw [hrid] at hcomm
    exact congrArg Subtype.val hcomm.symm
  ext ⟨x, hx⟩
  obtain ⟨_, hfx⟩ := hle_fix hx
  exact hfx

lemma galToPerm_proj_surjective (hn0 : 0 < n) (i : Fin m) :
    Function.Surjective (fun φ => galToPerm K n m ω hn0 φ i) := by
  intro σ
  have hle : shiftField K n (ω i) ≤ compField K n m ω := le_iSup (fun j => shiftField K n (ω j)) i
  have : Normal (CoefficientField K n) (shiftField K n (ω i)) :=
    (isGalois_shiftField K n hn0 (ω i)).to_normal
  have : Normal (CoefficientField K n) (compField K n m ω) :=
    (isGalois_compField K n m ω hn0).to_normal
  let incl : shiftField K n (ω i) →ₐ[CoefficientField K n] compField K n m ω :=
    IntermediateField.inclusion hle
  let : Algebra (shiftField K n (ω i)) (compField K n m ω) := incl.toRingHom.toAlgebra
  let : IsScalarTower (CoefficientField K n) (shiftField K n (ω i)) (compField K n m ω) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let ψ : shiftField K n (ω i) ≃ₐ[CoefficientField K n] shiftField K n (ω i) :=
    (shiftFieldEquiv K n hn0 (ω i)).symm.trans
      ((permAutEquiv K n hn0 (ω i) σ).trans (shiftFieldEquiv K n hn0 (ω i)))
  let φ : compField K n m ω ≃ₐ[CoefficientField K n] compField K n m ω :=
    AlgEquiv.liftNormal ψ (compField K n m ω)
  refine ⟨φ, ?_⟩
  apply (permAutEquiv K n hn0 (ω i)).injective
  simp only [galToPerm, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.apply_symm_apply]
  ext x
  apply (shiftFieldEquiv K n hn0 (ω i)).injective
  apply incl.injective
  simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have h1 : incl (restrictToShift K n m ω hn0 i φ (shiftFieldEquiv K n hn0 (ω i) x)) =
      φ (incl (shiftFieldEquiv K n hn0 (ω i) x)) :=
    restrictToShift_commutes K n m ω hn0 i φ (shiftFieldEquiv K n hn0 (ω i) x)
  have h2 : φ (incl (shiftFieldEquiv K n hn0 (ω i) x)) =
      incl (ψ (shiftFieldEquiv K n hn0 (ω i) x)) :=
    AlgEquiv.liftNormal_commutes ψ (compField K n m ω) (shiftFieldEquiv K n hn0 (ω i) x)
  rw [h1, h2]
  simp [ψ]

/-- The image of `berlBeta K n (ω i)` inside `compField K n m ω`. -/
noncomputable def compBeta (hn0 : 0 < n) (i : Fin m) : compField K n m ω :=
  IntermediateField.inclusion (le_iSup (fun j => shiftField K n (ω j)) i)
    (shiftFieldEquiv K n hn0 (ω i) (berlBeta K n (ω i)))

lemma compBeta_sq_add_self (hn0 : 0 < n) (i : Fin m) :
    (compBeta K n m ω hn0 i) ^ 2 + compBeta K n m ω hn0 i =
      algebraMap (CoefficientField K n) (compField K n m ω) (berlVal K n (ω i)) := by
  simp only [compBeta, ← map_pow, ← map_add, berlBeta_sq_add_self, AlgEquiv.commutes,
    AlgHom.commutes]

lemma gal_compBeta (hn0 : 0 < n) (φ : compField K n m ω ≃ₐ[CoefficientField K n] compField K n m ω)
    (i : Fin m) :
    φ (compBeta K n m ω hn0 i) =
      if Equiv.Perm.sign (galToPerm K n m ω hn0 φ i) = 1
      then compBeta K n m ω hn0 i
      else compBeta K n m ω hn0 i + 1 := by
  let σ := galToPerm K n m ω hn0 φ i
  have hσ : permAut K n (ω i) σ =
      (shiftFieldEquiv K n hn0 (ω i)).trans
        ((restrictToShift K n m ω hn0 i φ).trans (shiftFieldEquiv K n hn0 (ω i)).symm) := by
    change permAutEquiv K n hn0 (ω i) (galToPerm K n m ω hn0 φ i) = _
    simp [galToPerm]
  have hstep : restrictToShift K n m ω hn0 i φ
      (shiftFieldEquiv K n hn0 (ω i) (berlBeta K n (ω i))) =
      shiftFieldEquiv K n hn0 (ω i) (permAut K n (ω i) σ (berlBeta K n (ω i))) := by
    rw [hσ]; simp
  rw [compBeta, ← restrictToShift_commutes K n m ω hn0 i φ, hstep, permAut_berlBeta]
  split_ifs <;> simp

/-- Equivalence between `finrank = (n!)^m` and Artin-Schreier linear independence of `berlVal`. -/
lemma finrank_eq_iff_artinSchreier (hn : 2 ≤ n) :
    Module.finrank (CoefficientField K n) (↥(compField K n m ω)) = (n.factorial) ^ m ↔
      ∀ S : Finset (Fin m), S.Nonempty →
        ¬ ∃ z : CoefficientField K n, z ^ 2 + z = ∑ i ∈ S, berlVal K n (ω i) := by
  have hn0 : 0 < n := by omega
  have : FiniteDimensional (CoefficientField K n) (compField K n m ω) :=
    finiteDimensional_compField K n m ω hn0
  have : IsGalois (CoefficientField K n) (compField K n m ω) :=
    isGalois_compField K n m ω hn0
  have hcard_gal : Nat.card (compField K n m ω ≃ₐ[CoefficientField K n] compField K n m ω) =
      Module.finrank (CoefficientField K n) (↥(compField K n m ω)) :=
    IsGalois.card_aut_eq_finrank (CoefficientField K n) (compField K n m ω)
  have hcard_target : Nat.card (Fin m → Equiv.Perm (Fin n)) = (n.factorial) ^ m := by
    simp [Nat.card_eq_fintype_card, Fintype.card_perm]
  have hfin_iff : Module.finrank (CoefficientField K n) (↥(compField K n m ω)) = (n.factorial) ^ m ↔
      Function.Surjective (galToPerm K n m ω hn0) := by
    rw [← hcard_gal, ← hcard_target]
    constructor
    · intro hcard
      have : Finite (compField K n m ω ≃ₐ[CoefficientField K n] compField K n m ω) :=
        Finite.of_injective (galToPerm K n m ω hn0) (galToPerm_injective K n m ω hn0)
      let := Fintype.ofFinite (compField K n m ω ≃ₐ[CoefficientField K n] compField K n m ω)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
      exact ((Fintype.bijective_iff_injective_and_card (galToPerm K n m ω hn0)).mpr
        ⟨galToPerm_injective K n m ω hn0, hcard⟩).2
    · intro hsurj
      exact Nat.card_congr (Equiv.ofBijective _ ⟨galToPerm_injective K n m ω hn0, hsurj⟩)
  rw [hfin_iff]
  constructor
  · intro hsurj S hS ⟨z, hz⟩
    obtain ⟨i₀, hi₀⟩ := hS
    let σ₀ : Fin m → Equiv.Perm (Fin n) :=
      fun j => if j = i₀ then Equiv.swap ⟨0, hn0⟩ ⟨1, by omega⟩ else 1
    obtain ⟨φ, hφ⟩ := hsurj σ₀
    let w : compField K n m ω := ∑ i ∈ S, compBeta K n m ω hn0 i
    let z' : compField K n m ω := algebraMap (CoefficientField K n) (compField K n m ω) z
    have hw_sq : w ^ 2 + w = z' ^ 2 + z' := by
      simp only [w, z', sum_sq_char2, ← Finset.sum_add_distrib, compBeta_sq_add_self,
        ← map_sum, ← hz, map_add, map_pow]
    have hdiff : (w + z') ^ 2 + (w + z') = 0 := by
      rw [add_sq_char2]
      calc w ^ 2 + z' ^ 2 + (w + z') = (w ^ 2 + w) + (z' ^ 2 + z') := by ring
        _ = (z' ^ 2 + z') + (z' ^ 2 + z') := by rw [hw_sq]
        _ = 0 := add_self_eq_zero_char2 _
    have hfac : (w + z') * (w + z' + 1) = 0 := by
      calc (w + z') * (w + z' + 1) = (w + z') ^ 2 + (w + z') := by ring
        _ = 0 := hdiff
    have hfix_w : φ w = w := by
      rcases mul_eq_zero.mp hfac with h0 | h1
      · have hwz : w = z' := by
          calc w = w + (z' + z') := by rw [add_self_eq_zero_char2, add_zero]
            _ = (w + z') + z' := by ring
            _ = z' := by rw [h0, zero_add]
        rw [hwz]; exact φ.commutes z
      · have hwz : w = z' + 1 := by
          calc w = w + (z' + z') + (1 + 1) := by
                rw [add_self_eq_zero_char2, add_self_eq_zero_char2, add_zero, add_zero]
            _ = (w + z' + 1) + (z' + 1) := by ring
            _ = z' + 1 := by rw [h1, zero_add]
        rw [hwz, map_add, map_one, φ.commutes z]
    have hact_w : φ w = w + 1 := by
      simp only [w, map_sum]
      rw [← Finset.add_sum_erase _ _ hi₀, ← Finset.add_sum_erase _ _ hi₀]
      have h01_ne : (⟨0, hn0⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp at this
      have h0 : φ (compBeta K n m ω hn0 i₀) = compBeta K n m ω hn0 i₀ + 1 := by
        rw [gal_compBeta, hφ]
        simp only [σ₀, ↓reduceIte, Equiv.Perm.sign_swap h01_ne]
        simp
      have hother : ∀ i ∈ S.erase i₀, φ (compBeta K n m ω hn0 i) = compBeta K n m ω hn0 i := by
        intro i hi
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        rw [gal_compBeta, hφ]
        simp [σ₀, hne]
      rw [h0, Finset.sum_congr rfl hother]
      ring
    have h01 : (1 : compField K n m ω) = 0 := by
      have := hfix_w.symm.trans hact_w
      simpa using congrArg (fun x => x - w) this
    exact one_ne_zero h01
  · intro hno
    suffices hrange : (galToPerm K n m ω hn0).range = ⊤ by
      intro σ
      have : σ ∈ (galToPerm K n m ω hn0).range := by rw [hrange]; trivial
      exact this
    apply subdirect_perm_eq_top hn (galToPerm K n m ω hn0).range
    · intro i σ
      obtain ⟨φ, hφ⟩ := galToPerm_proj_surjective K n m ω hn0 i σ
      exact ⟨⟨galToPerm K n m ω hn0 φ, ⟨φ, rfl⟩⟩, hφ⟩
    · let toZ2 : ℤˣ → ZMod 2 := fun u => if u = 1 then 0 else 1
      have htoZ2_mul : ∀ u v : ℤˣ, toZ2 (u * v) = toZ2 u + toZ2 v := by
        intro u v
        rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or v with rfl | rfl <;> decide
      have hZ2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      let W : Submodule (ZMod 2) (Fin m → ZMod 2) :=
        { carrier := {v | ∃ φ : compField K n m ω ≃ₐ[CoefficientField K n] compField K n m ω,
            ∀ i, toZ2 (Equiv.Perm.sign (galToPerm K n m ω hn0 φ i)) = v i}
          zero_mem' := ⟨1, fun i => by simp [toZ2]⟩
          add_mem' := fun ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ =>
            ⟨φ₁ * φ₂, fun i => by
              simp only [map_mul, Pi.mul_apply, htoZ2_mul, h₁ i, h₂ i, Pi.add_apply]⟩
          smul_mem' := fun c v ⟨φ, hφ⟩ => by
            rcases hZ2_cases c with rfl | rfl
            · exact ⟨1, fun i => by simp [toZ2]⟩
            · exact ⟨φ, fun i => by simpa using hφ i⟩ }
      have hW_top : W = ⊤ := by
        by_contra hne
        have hlt : W < ⊤ := lt_top_iff_ne_top.mpr hne
        obtain ⟨f, hf0, hWker⟩ := W.exists_le_ker_of_lt_top hlt
        let S : Finset (Fin m) := Finset.univ.filter fun i => f (Pi.single i 1) = 1
        have hS_ne : S.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply hf0
          apply LinearMap.ext
          intro v
          have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ZMod 2) := by
            ext j; simp [Pi.single_apply]
          rw [hv, map_sum]
          simp only [LinearMap.zero_apply]
          apply Finset.sum_eq_zero
          intro i _
          rw [map_smul]
          have hfi : f (Pi.single i 1) = 0 := by
            have hnot : i ∉ S := by rw [hempty]; exact Finset.notMem_empty i
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            rcases hZ2_cases (f (Pi.single i 1)) with h0 | h1
            · exact h0
            · exact absurd h1 hnot
          rw [hfi, smul_zero]
        let w : compField K n m ω := ∑ i ∈ S, compBeta K n m ω hn0 i
        have hw_fix : ∀ φ : compField K n m ω ≃ₐ[CoefficientField K n] compField K n m ω, φ w = w := by
          intro φ
          let v : Fin m → ZMod 2 := fun i => toZ2 (Equiv.Perm.sign (galToPerm K n m ω hn0 φ i))
          have hvW : v ∈ W := ⟨φ, fun _ => rfl⟩
          have hfv : f v = 0 := hWker hvW
          have hsum_v : ∑ i ∈ S, v i = 0 := by
            have hv_exp : v = ∑ i : Fin m, v i • Pi.single i (1 : ZMod 2) := by
              ext j; simp [Pi.single_apply]
            rw [hv_exp, map_sum] at hfv
            have hterm : ∀ i : Fin m, f (v i • Pi.single i 1) = if i ∈ S then v i else 0 := by
              intro i
              rw [map_smul]
              by_cases hi : i ∈ S
              · have h1 : f (Pi.single i 1) = 1 := (Finset.mem_filter.mp hi).2
                simp [hi, h1]
              · have h0 : f (Pi.single i 1) = 0 := by
                  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  rcases hZ2_cases (f (Pi.single i 1)) with h0 | h1
                  · exact h0
                  · exact absurd h1 hi
                simp [hi, h0]
            simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter] at hfv
            exact hfv
          have hφw : φ w = w + ∑ i ∈ S, (if Equiv.Perm.sign (galToPerm K n m ω hn0 φ i) = 1
              then (0 : compField K n m ω) else 1) := by
            simp only [w, map_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            rw [gal_compBeta]
            split_ifs <;> simp
          rw [hφw]
          suffices hzero : ∑ i ∈ S, (if Equiv.Perm.sign (galToPerm K n m ω hn0 φ i) = 1
              then (0 : compField K n m ω) else 1) = 0 by rw [hzero, add_zero]
          let castZ2 : ZMod 2 →+* compField K n m ω := ZMod.castHom (dvd_refl 2) (compField K n m ω)
          have hcast : ∀ i : Fin m,
              (if Equiv.Perm.sign (galToPerm K n m ω hn0 φ i) = 1
                then (0 : compField K n m ω) else 1) = castZ2 (v i) := by
            intro i
            simp only [v, toZ2]
            split_ifs <;> simp [castZ2]
          simp_rw [hcast, ← map_sum, hsum_v, map_zero]
        have hw_bot : w ∈ IntermediateField.fixedField
            (⊤ : Subgroup (compField K n m ω ≃ₐ[CoefficientField K n] compField K n m ω)) :=
          fun ⟨φ, _⟩ => hw_fix φ
        have htop_bot : IntermediateField.fixedField
            (⊤ : Subgroup (compField K n m ω ≃ₐ[CoefficientField K n] compField K n m ω)) = ⊥ :=
          (IsGalois.tfae.out 0 1).mp ‹IsGalois (CoefficientField K n) (compField K n m ω)›
        rw [htop_bot, IntermediateField.mem_bot] at hw_bot
        obtain ⟨z, hz⟩ := hw_bot
        apply hno S hS_ne
        refine ⟨z, ?_⟩
        apply (algebraMap (CoefficientField K n) (compField K n m ω)).injective
        rw [map_add, map_pow, hz, map_sum]
        simp only [w, sum_sq_char2, ← Finset.sum_add_distrib, compBeta_sq_add_self]
      intro ε
      have hmem : (fun i => toZ2 (ε i)) ∈ W := by rw [hW_top]; trivial
      obtain ⟨φ, hφ⟩ := hmem
      refine ⟨⟨galToPerm K n m ω hn0 φ, ⟨φ, rfl⟩⟩, funext fun i => ?_⟩
      have hi := hφ i
      rcases Int.units_eq_one_or (Equiv.Perm.sign (galToPerm K n m ω hn0 φ i)) with h1 | h1 <;>
      rcases Int.units_eq_one_or (ε i) with h2 | h2 <;>
      simp [toZ2, h1, h2] at hi ⊢

end Compositum

/-! ### Section 4: Artin-Schreier Linear Independence (`n = 2` and `n ≥ 4` even) -/

section ArtinSchreier

variable (K : Type) [Field K]

/-- In characteristic 2, `(f ^ 2).coeff 1 = 0` for every univariate polynomial `f`. -/
lemma coeff_one_sq_char2 [CharP K 2] (f : K[X]) : (f ^ 2).coeff 1 = 0 := by
  rw [sq, Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_succ]
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, zero_add]
  rw [mul_comm (f.coeff 1) (f.coeff 0), add_self_eq_zero_char2]

/-- Integral closure clearing lemma: if `z^2 + z = N / D^2` in `FractionRing (MvPolynomial (Fin n) K)`,
then `∃ P : MvPolynomial (Fin n) K, P^2 + D * P = N`. -/
lemma exists_poly_of_artinSchreier_eq_div_sq {n : ℕ}
    {N D : MvPolynomial (Fin n) K} (hD : D ≠ 0) {z : CoefficientField K n}
    (hz : z ^ 2 + z =
      algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) N /
      (algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) D) ^ 2) :
    ∃ P : MvPolynomial (Fin n) K, P ^ 2 + D * P = N := by
  let ι := algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n)
  have hD' : ι D ≠ 0 :=
    (injective_iff_map_eq_zero _).mp (IsFractionRing.injective (MvPolynomial (Fin n) K) _) D |>.mt hD
  let w : CoefficientField K n := ι D * z
  have hw_eq : w ^ 2 + ι D * w = ι N := by
    have h1 := congrArg (fun x => x * (ι D) ^ 2) hz
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hD')] at h1
    calc w ^ 2 + ι D * w = (z ^ 2 + z) * (ι D) ^ 2 := by simp only [w]; ring
      _ = ι N := h1
  have hint : IsIntegral (MvPolynomial (Fin n) K) w := by
    refine ⟨X ^ 2 + C D * X - C N, ?_, ?_⟩
    · rw [sub_eq_add_neg, add_assoc]
      apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2)
      have hd1 : (C D * X).degree ≤ 1 := by
        calc (C D * X).degree ≤ (C D).degree + X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ = 1 := by norm_num
      have hd2 : (-C N).degree ≤ 0 := by rw [Polynomial.degree_neg]; exact Polynomial.degree_C_le
      have hd3 : (C D * X + -C N).degree ≤ 1 :=
        (Polynomial.degree_add_le _ _).trans (max_le hd1 (hd2.trans (by decide)))
      exact lt_of_le_of_lt hd3 (by simp)
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_pow,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
      change w ^ 2 + ι D * w - ι N = 0
      rw [hw_eq, sub_self]
  obtain ⟨P, hP⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨P, ?_⟩
  apply IsFractionRing.injective (MvPolynomial (Fin n) K) (CoefficientField K n)
  change ι (P ^ 2 + D * P) = ι N
  rw [map_add, map_pow, map_mul, hP, hw_eq]

/-! #### Section 4b: The `n = 2` Case -/

lemma berlDelta_two : berlDelta K 2 = MvPolynomial.X 1 := by
  apply vietaHom_injective K 2
  rw [vietaHom_berlDelta, vietaHom_X]
  have hlt : ltPairs 2 = {(0, 1)} := by decide
  simp only [deltaSymm, hlt, Finset.prod_singleton, Fin.val_one, Nat.reduceSub,
    MvPolynomial.esymm_one, Fin.sum_univ_two]

lemma berlXi_two : berlXi K 2 = MvPolynomial.X 0 := by
  apply vietaHom_injective K 2
  rw [vietaHom_berlXi, vietaHom_X]
  have hlt : ltPairs 2 = {(0, 1)} := by decide
  simp only [xiSymm, hlt, Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty, mul_one,
    Fin.val_zero, Nat.sub_zero, MvPolynomial.esymm]
  have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by decide
  rw [hpc, Finset.sum_singleton, Fin.prod_univ_two]

lemma berlVal_two [CharP K 2] (c : K) :
    berlVal K 2 c =
      (algebraMap (MvPolynomial (Fin 2) K) (CoefficientField K 2) (MvPolynomial.X 0) +
       algebraMap (MvPolynomial (Fin 2) K) (CoefficientField K 2) (MvPolynomial.C c)) /
      (algebraMap (MvPolynomial (Fin 2) K) (CoefficientField K 2) (MvPolynomial.X 1)) ^ 2 := by
  simp only [berlVal, berlXi_two, berlDelta_two]
  have h0 : (shiftMvEquiv K 2 c).symm (MvPolynomial.X 0) = MvPolynomial.X 0 - MvPolynomial.C c := by
    simp [shiftMvEquiv]
  have h1 : (shiftMvEquiv K 2 c).symm (MvPolynomial.X 1) = MvPolynomial.X 1 := by
    simp [shiftMvEquiv]
  rw [h0, h1, sub_eq_add_char2, map_add]

lemma artinSchreier_two_iff [CharP K 2] [IsAlgClosed K] {m : ℕ} (ω : Fin m → K) :
    (∀ S : Finset (Fin m), S.Nonempty →
      ¬ ∃ z : CoefficientField K 2, z ^ 2 + z = ∑ i ∈ S, berlVal K 2 (ω i)) ↔
    (∀ S : Finset (Fin m), S.Nonempty → Even S.card → (∑ i ∈ S, ω i) ≠ 0) := by
  let ι := algebraMap (MvPolynomial (Fin 2) K) (CoefficientField K 2)
  have hsum_val : ∀ S : Finset (Fin m),
      ∑ i ∈ S, berlVal K 2 (ω i) =
        ι ((S.card : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 +
          MvPolynomial.C (∑ i ∈ S, ω i)) / (ι (MvPolynomial.X 1)) ^ 2 := by
    intro S
    simp_rw [berlVal_two]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [map_add, map_mul, map_natCast, map_sum, map_sum]
  constructor
  · intro hno S hS heven hsum0
    apply hno S hS
    refine ⟨0, ?_⟩
    rw [hsum_val, hsum0, map_zero, add_zero]
    obtain ⟨k, hk⟩ := heven
    have hcard0 : (S.card : MvPolynomial (Fin 2) K) = 0 := by
      rw [hk, Nat.cast_add, add_self_eq_zero_char2]
    rw [hcard0, zero_mul, add_zero, map_zero, zero_div]
    ring
  · intro hcond S hS ⟨z, hz⟩
    rw [hsum_val] at hz
    have hX1_ne : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 := MvPolynomial.X_ne_zero 1
    obtain ⟨P, hP⟩ := exists_poly_of_artinSchreier_eq_div_sq K hX1_ne hz
    rcases Nat.even_or_odd S.card with heven | hodd
    · have hsum_ne : (∑ i ∈ S, ω i) ≠ 0 := hcond S hS heven
      obtain ⟨k, hk⟩ := heven
      have hcard0 : (S.card : MvPolynomial (Fin 2) K) = 0 := by
        rw [hk, Nat.cast_add, add_self_eq_zero_char2]
      rw [hcard0, zero_mul, zero_add] at hP
      obtain ⟨d, hd⟩ : ∃ d : K, d ^ 2 = ∑ i ∈ S, ω i := by
        have hdeg : (X ^ 2 - C (∑ i ∈ S, ω i) : K[X]).degree ≠ 0 := by
          rw [Polynomial.degree_sub_eq_left_of_degree_lt]
          · simp
          · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp)
        obtain ⟨d, hd⟩ := IsAlgClosed.exists_root (X ^ 2 - C (∑ i ∈ S, ω i)) hdeg
        refine ⟨d, ?_⟩
        rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C, sub_eq_zero] at hd
        exact hd
      have hd_ne : d ≠ 0 := fun h => hsum_ne (by rw [← hd, h, zero_pow (by decide)])
      let ev : MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
        MvPolynomial.aeval fun i : Fin 2 => if i = 1 then X else 0
      have hQ := congrArg ev hP
      simp only [map_add, map_pow, map_mul, ev, MvPolynomial.aeval_X, ↓reduceIte,
        MvPolynomial.aeval_C] at hQ
      let Q : K[X] := MvPolynomial.aeval (fun i : Fin 2 => if i = 1 then X else 0) P
      have hQ' : Q ^ 2 + X * Q = C (d ^ 2) := by
        change Q ^ 2 + X * Q = C (∑ i ∈ S, ω i) at hQ
        rw [hd]; exact hQ
      have hc0 : (Q.coeff 0) ^ 2 = d ^ 2 := by
        have := congrArg (fun f : K[X] => f.coeff 0) hQ'
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, sq, Polynomial.mul_coeff_zero,
          Polynomial.coeff_X_zero, zero_mul, add_zero] at this
        simpa [sq] using this
      have hQ0 : Q.coeff 0 = d := by
        have hsq : (Q.coeff 0 + d) ^ 2 = 0 := by rw [add_sq_char2, hc0, add_self_eq_zero_char2]
        have h0 : Q.coeff 0 + d = 0 := eq_zero_of_pow_eq_zero hsq
        calc Q.coeff 0 = (Q.coeff 0 + d) + d := by rw [add_assoc, add_self_eq_zero_char2, add_zero]
          _ = d := by rw [h0, zero_add]
      have hc1 : Q.coeff 0 = 0 := by
        have := congrArg (fun f : K[X] => f.coeff 1) hQ'
        simp only [Polynomial.coeff_add, coeff_one_sq_char2, zero_add,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0)] at this
        exact this
      exact hd_ne (hQ0.symm.trans hc1)
    · obtain ⟨k, hk⟩ := hodd
      have h2zero : (2 : MvPolynomial (Fin 2) K) = 0 := CharTwo.two_eq_zero
      have hcard1 : (S.card : MvPolynomial (Fin 2) K) = 1 := by
        rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2zero, zero_mul, zero_add, Nat.cast_one]
      rw [hcard1, one_mul] at hP
      let ev : MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
        MvPolynomial.aeval fun i : Fin 2 => if i = 0 then X else 0
      have hQ := congrArg ev hP
      simp only [map_add, map_pow, map_mul, ev, MvPolynomial.aeval_X,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, zero_mul, add_zero, MvPolynomial.aeval_C] at hQ
      change (ev P) ^ 2 = X + C (∑ i ∈ S, ω i) at hQ
      have hdeg := congrArg Polynomial.natDegree hQ
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C] at hdeg
      omega

/-! #### Section 4c: Universal Splitting Evaluation & `n ≥ 4` Even Case -/

/-- Any monic polynomial of degree `n` over an algebraically closed field of char 2
factors as `∏ j : Fin n, (X + C (r j))`. -/
lemma exists_roots_fin_of_algClosed {M : Type*} [Field M] [CharP M 2] [IsAlgClosed M]
    {n : ℕ} {f : M[X]} (hmon : f.Monic) (hdeg : f.natDegree = n) :
    ∃ r : Fin n → M, ∏ j : Fin n, (X + C (r j)) = f := by
  have hcard : f.roots.card = n := by
    rw [← hdeg]
    exact (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits f)).symm
  let L := f.roots.toList
  have hlen : L.length = n := by simpa [L] using hcard
  let r : Fin n → M := fun j => L.get ⟨j.val, hlen ▸ j.2⟩
  refine ⟨r, ?_⟩
  have hmul : Finset.univ.val.map r = f.roots := by
    have hof : (List.ofFn r : Multiset M) = f.roots := by
      have hl : List.ofFn r = L := by
        apply List.ext_get (by simp [hlen])
        intro i hi1 hi2
        simp [r]
      rw [hl, Multiset.coe_toList]
    rw [← hof]
    have hfin : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := rfl
    rw [hfin, Multiset.map_coe, ← List.ofFn_eq_map]
  have heq := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by rw [hdeg, hcard])
  rw [← hmul] at heq
  have hl : (Multiset.map (fun a => X - C a) (Finset.univ.val.map r)).prod =
      ∏ j : Fin n, (X + C (r j)) := by
    rw [Multiset.map_map]
    change ∏ j : Fin n, (X - C (r j)) = ∏ j : Fin n, (X + C (r j))
    apply Finset.prod_congr rfl; intro j _; rw [sub_eq_add_char2]
  rw [← hl, heq]

/-- Universal evaluation of `berlDelta` and `berlXi` on a split monic polynomial in char 2. -/
lemma aeval_berl_of_splits {A : Type*} [CommRing A] [CharP A 2] [Algebra K A] {n : ℕ}
    (r : Fin n → A) (c : Fin n → A)
    (hprod : ∏ j : Fin n, (X + C (r j)) = X ^ n + ∑ i : Fin n, C (c i) * X ^ i.val) :
    MvPolynomial.aeval c (berlDelta K n) = ∏ p ∈ ltPairs n, (r p.1 + r p.2) ∧
    MvPolynomial.aeval c (berlXi K n) =
      ∑ p ∈ ltPairs n, r p.1 * r p.2 * ∏ q ∈ (ltPairs n).erase p, (r q.1 + r q.2) ^ 2 := by
  have hc : ∀ i : Fin n, c i = MvPolynomial.aeval r (MvPolynomial.esymm (Fin n) K (n - i.val)) := by
    intro i
    have hvieta : ∏ j : Fin n, (X + C (r j)) =
        ∑ k ∈ Finset.range (n + 1), C (MvPolynomial.aeval r (MvPolynomial.esymm (Fin n) K (n - k))) * X ^ k := by
      have h := Multiset.prod_X_add_C_eq_sum_esymm (Finset.univ.val.map r)
      rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at h
      have hl : (Multiset.map (fun x => X + C x) (Finset.univ.val.map r)).prod =
          ∏ j : Fin n, (X + C (r j)) := by rw [Multiset.map_map]; rfl
      rw [← hl, h]
      rw [← Finset.sum_range_reflect (fun k => C (MvPolynomial.aeval r (MvPolynomial.esymm (Fin n) K (n - k))) * X ^ k) (n + 1)]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have hk1 : n + 1 - 1 - k = n - k := by omega
      have hk2 : n - (n - k) = k := by omega
      rw [hk1, hk2, MvPolynomial.aeval_esymm_eq_multiset_esymm]
    have hcoeff := congrArg (fun p : A[X] => p.coeff i.val) (hprod.symm.trans hvieta)
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (ne_of_lt i.2), zero_add,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single i (fun j _ hj => if_neg (Fin.val_ne_of_ne hj.symm))
        (fun h => absurd (Finset.mem_univ i) h), if_pos rfl] at hcoeff
    rw [Finset.sum_eq_single i.val (fun k _ hk => if_neg (Ne.symm hk))
        (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_lt i.2)) h), if_pos rfl] at hcoeff
    exact hcoeff
  have hcomp : MvPolynomial.aeval c = (MvPolynomial.aeval r).comp (vietaHom K n) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X, vietaHom_X]
    exact hc i
  constructor
  · rw [hcomp, AlgHom.coe_comp, Function.comp_apply, vietaHom_berlDelta]
    simp [deltaSymm]
  · rw [hcomp, AlgHom.coe_comp, Function.comp_apply, vietaHom_berlXi]
    simp [xiSymm]

/-- Discriminant-derivative identity in characteristic 2:
`(∏_{r < s} (a_r + a_s))^2 = ∏_j f'(a_j)` for `f = ∏_j (X + C (a_j))`. -/
lemma prod_ltPairs_sq_eq_prod_derivative {A : Type*} [CommRing A] [CharP A 2] {n : ℕ}
    (a : Fin n → A) :
    (∏ p ∈ ltPairs n, (a p.1 + a p.2)) ^ 2 =
      ∏ j : Fin n, (Polynomial.derivative (∏ l : Fin n, (X + C (a l)))).eval (a j) := by
  have hderiv_gen : ∀ (s : Finset (Fin n)) (j : Fin n), j ∈ s →
      (Polynomial.derivative (∏ l ∈ s, (X + C (a l)))).eval (a j) =
      ∏ l ∈ s.erase j, (a j + a l) := by
    intro s j hj
    rw [← Finset.mul_prod_erase _ _ hj, Polynomial.derivative_mul]
    simp only [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
      add_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_prod,
      Polynomial.eval_X, Polynomial.eval_C, add_self_eq_zero_char2, zero_mul, add_zero]
  have hderiv : ∀ j : Fin n,
      (Polynomial.derivative (∏ l : Fin n, (X + C (a l)))).eval (a j) =
      ∏ l ∈ Finset.univ.erase j, (a j + a l) :=
    fun j => hderiv_gen Finset.univ j (Finset.mem_univ j)
  simp_rw [hderiv]
  have hsplit : ∀ j : Fin n,
      ∏ l ∈ Finset.univ.erase j, (a j + a l) =
      (∏ l ∈ Finset.univ.filter (fun l => j < l), (a j + a l)) *
      (∏ l ∈ Finset.univ.filter (fun l => l < j), (a l + a j)) := by
    intro j
    have hunion : Finset.univ.erase j =
        Finset.univ.filter (fun l => j < l) ∪ Finset.univ.filter (fun l => l < j) := by
      ext l; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt.trans or_comm
    have hdisj : Disjoint (Finset.univ.filter (fun l => j < l))
        (Finset.univ.filter (fun l => l < j)) := by
      rw [Finset.disjoint_left]
      intro l h1 h2
      exact absurd (Finset.mem_filter.mp h1).2 (not_lt.mpr (Finset.mem_filter.mp h2).2.le)
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    apply Finset.prod_congr rfl
    intro l _; exact add_comm _ _
  simp_rw [hsplit, Finset.prod_mul_distrib, sq]
  congr 1
  · rw [← Finset.prod_sigma (Finset.univ) (fun x : Fin n => Finset.univ.filter (fun l => x < l))
        (fun p => a p.1 + a p.2)]
    refine Finset.prod_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp; simp [(Finset.mem_filter.mp hp).2]
    · intro p₁ _ p₂ _ h
      have h' : p₁.1 = p₂.1 ∧ p₁.2 = p₂.2 := by simpa using h
      exact Prod.ext h'.1 h'.2
    · intro ⟨r, s⟩ h
      refine ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩, rfl⟩
    · intro _ _; rfl
  · rw [← Finset.prod_sigma (Finset.univ) (fun x : Fin n => Finset.univ.filter (fun l => l < x))
        (fun p => a p.2 + a p.1)]
    refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp; simp [(Finset.mem_filter.mp hp).2]
    · intro p₁ _ p₂ _ h
      have h' : p₁.2 = p₂.2 ∧ p₁.1 = p₂.1 := by simpa using h
      exact Prod.ext h'.2 h'.1
    · intro ⟨s, r⟩ h
      refine ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩, rfl⟩
    · intro _ _; rfl

/-- Specialization homomorphism `MvPolynomial (Fin n) K →ₐ[K] K[X]` for even `n = 2k ≥ 4`:
`X 0 ↦ t`, `X 1 ↦ 1`, `X 2 ↦ (if Odd k then 1 else 0)`, `X 3 ↦ 1`, others `↦ 0`. -/
noncomputable def specHom (n : ℕ) : MvPolynomial (Fin n) K →ₐ[K] K[X] :=
  MvPolynomial.aeval fun i : Fin n =>
    if i.val = 0 then X
    else if i.val = 1 then 1
    else if i.val = 2 then (if Even (n / 2) then 0 else 1)
    else if i.val = 3 then 1
    else 0

lemma specHom_shift [CharP K 2] (n : ℕ) (c : K) (p : MvPolynomial (Fin n) K) :
    specHom K n ((shiftMvEquiv K n c).symm p) = (specHom K n p).comp (X + C c) := by
  let f1 : MvPolynomial (Fin n) K →ₐ[K] K[X] := (specHom K n).comp (shiftMvEquiv K n c).symm.toAlgHom
  let f2 : MvPolynomial (Fin n) K →ₐ[K] K[X] := (Polynomial.aeval (X + C c)).comp (specHom K n)
  suffices h : f1 = f2 by
    have h1 := congrArg (fun g => g p) h
    simpa [f1, f2, Polynomial.comp_eq_aeval] using h1
  apply MvPolynomial.algHom_ext
  intro i
  change specHom K n ((shiftMvEquiv K n c).symm (MvPolynomial.X i)) =
    Polynomial.aeval (X + C c) (specHom K n (MvPolynomial.X i))
  have hsymm : (shiftMvEquiv K n c).symm (MvPolynomial.X i) =
      if i.val = 0 then MvPolynomial.X i - MvPolynomial.C c else MvPolynomial.X i := by
    simp [shiftMvEquiv]
  rw [hsymm]
  by_cases h0 : i.val = 0
  · simp [h0, specHom, sub_eq_add_char2]
  · simp only [h0, ↓reduceIte, specHom, MvPolynomial.aeval_X]
    split_ifs <;> simp

/-- Specialized polynomial `f_t(Y) = Y^n + Y^3 + (if Odd (n/2) then Y^2 else 0) + Y + t` in `K[t][Y]`. -/
noncomputable def specPoly (n : ℕ) : (K[X])[X] :=
  X ^ n + X ^ 3 + (if Even (n / 2) then 0 else X ^ 2) + X + C X

lemma specPoly_eq_sum {n : ℕ} (hn : 4 ≤ n) :
    specPoly K n = X ^ n + ∑ i : Fin n, C (specHom K n (MvPolynomial.X i)) * X ^ i.val := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  have h2 : 2 < n := by omega
  have h3 : 3 < n := by omega
  let i0 : Fin n := ⟨0, h0⟩
  let i1 : Fin n := ⟨1, h1⟩
  let i2 : Fin n := ⟨2, h2⟩
  let i3 : Fin n := ⟨3, h3⟩
  have hsum : ∑ i : Fin n, C (specHom K n (MvPolynomial.X i)) * X ^ i.val =
      C X + X + (if Even (n / 2) then 0 else X ^ 2) + X ^ 3 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i0, i1] at this, Finset.mem_univ i1⟩)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i1, i2] at this,
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i0, i2] at this, Finset.mem_univ i2⟩⟩)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i2, i3] at this,
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i1, i3] at this,
        Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i0, i3] at this, Finset.mem_univ i3⟩⟩⟩)]
    have hrest : ∀ i ∈ (((Finset.univ.erase i0).erase i1).erase i2).erase i3,
        C (specHom K n (MvPolynomial.X i)) * X ^ i.val = 0 := by
      intro i hi
      simp only [Finset.mem_erase] at hi
      have hv0 : i.val ≠ 0 := fun h => hi.2.2.2.1 (Fin.ext h)
      have hv1 : i.val ≠ 1 := fun h => hi.2.2.1 (Fin.ext h)
      have hv2 : i.val ≠ 2 := fun h => hi.2.1 (Fin.ext h)
      have hv3 : i.val ≠ 3 := fun h => hi.1 (Fin.ext h)
      simp [specHom, hv0, hv1, hv2, hv3]
    rw [Finset.sum_eq_zero hrest, add_zero]
    simp only [specHom, MvPolynomial.aeval_X, i0, i1, i2, i3, ↓reduceIte, pow_zero, mul_one,
      pow_one]
    by_cases hev : Even (n / 2)
    · simp only [hev, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, map_zero, map_one, zero_mul, one_mul]; ring
    · simp only [hev, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, map_one, one_mul]; ring
  rw [hsum, specPoly]; ring

lemma degree_sum_lt_of_forall_lt {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (N : ℕ)
    (h : ∀ i ∈ s, (f i).degree < (N : WithBot ℕ)) : (∑ i ∈ s, f i).degree < (N : WithBot ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Fact 1: `specHom K n (berlDelta K n) = X + C (if Even (n/2) then 1 else 0)` for even `n ≥ 4`. -/
lemma specHom_berlDelta [CharP K 2] {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    specHom K n (berlDelta K n) = X + C (if Even (n / 2) then (1 : K) else 0) := by
  let M := AlgebraicClosure (FractionRing K[X])
  let ι : K[X] →+* M := (algebraMap (FractionRing K[X]) M).comp (algebraMap K[X] (FractionRing K[X]))
  have hι_inj : Function.Injective ι :=
    (algebraMap (FractionRing K[X]) M).injective.comp (IsFractionRing.injective K[X] (FractionRing K[X]))
  have hιC : Function.Injective (ι.comp (Polynomial.C : K →+* K[X])) :=
    hι_inj.comp Polynomial.C_injective
  have : CharP M 2 := charP_of_injective_ringHom hιC 2
  let : Algebra K M := (ι.comp Polynomial.C).toAlgebra
  let fM : M[X] := (specPoly K n).map ι
  have hsum_deg_lt : (∑ i : Fin n, C (specHom K n (MvPolynomial.X i)) * X ^ i.val).degree <
      (X ^ n : (K[X])[X]).degree := by
    rw [Polynomial.degree_X_pow]
    apply degree_sum_lt_of_forall_lt
    intro i _
    calc (C (specHom K n (MvPolynomial.X i)) * X ^ i.val).degree
        ≤ (C (specHom K n (MvPolynomial.X i))).degree + (X ^ i.val).degree := Polynomial.degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + (i.val : WithBot ℕ) := add_le_add Polynomial.degree_C_le (by simp)
      _ = (i.val : WithBot ℕ) := zero_add _
      _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr i.2
  have hmon_spec : (specPoly K n).Monic := by
    rw [specPoly_eq_sum K hn]
    exact Polynomial.Monic.add_of_left (Polynomial.monic_X_pow n) hsum_deg_lt
  have hdeg_spec : (specPoly K n).natDegree = n := by
    rw [specPoly_eq_sum K hn, Polynomial.natDegree_add_eq_left_of_degree_lt hsum_deg_lt,
        Polynomial.natDegree_X_pow]
  have hfM_monic : fM.Monic := hmon_spec.map ι
  have hfM_deg : fM.natDegree = n := by rw [← hdeg_spec]; exact hmon_spec.natDegree_map ι
  obtain ⟨r, hfM_prod⟩ := exists_roots_fin_of_algClosed hfM_monic hfM_deg
  have hfM_sum : ∏ j : Fin n, (X + C (r j)) =
      X ^ n + ∑ i : Fin n, C (ι (specHom K n (MvPolynomial.X i))) * X ^ i.val := by
    rw [hfM_prod]
    simp only [fM, specPoly_eq_sum K hn, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
  have hberl := (aeval_berl_of_splits K r (fun i => ι (specHom K n (MvPolynomial.X i))) hfM_sum).1
  have hcomp_ι : MvPolynomial.aeval (fun i => ι (specHom K n (MvPolynomial.X i))) (berlDelta K n) =
      ι (specHom K n (berlDelta K n)) := by
    let g : MvPolynomial (Fin n) K →ₐ[K] M :=
      { toRingHom := ι.comp (specHom K n).toRingHom
        commutes' := fun c => by
          change ι (specHom K n (MvPolynomial.C c)) = (ι.comp Polynomial.C) c
          simp [specHom] }
    have h1 : MvPolynomial.aeval (fun i => ι (specHom K n (MvPolynomial.X i))) = g := by
      apply MvPolynomial.algHom_ext; intro i; simp [g]
    exact congrArg (fun f => f (berlDelta K n)) h1
  rw [hcomp_ι] at hberl
  have hderiv_fM : Polynomial.derivative fM = (X + 1) ^ 2 := by
    simp only [fM, specPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.derivative_add, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_C, mul_one, add_zero]
    obtain ⟨k, hk⟩ := heven
    have hn0 : (n : M) = 0 := by rw [hk, Nat.cast_add, add_self_eq_zero_char2]
    have h3 : (3 : M) = 1 := by
      have : (3 : M) = (2 : M) + 1 := by norm_num
      rw [this, CharTwo.two_eq_zero, zero_add]
    have h2' : Polynomial.derivative (if Even (n / 2) then (0 : M[X]) else X ^ 2) = 0 := by
      split_ifs
      · simp
      · rw [Polynomial.derivative_pow, Nat.cast_ofNat, CharTwo.two_eq_zero, map_zero, zero_mul, zero_mul]
    have hmap_ite : Polynomial.map ι (if Even (n / 2) then (0 : (K[X])[X]) else X ^ 2) =
        if Even (n / 2) then (0 : M[X]) else X ^ 2 := by
      split_ifs <;> simp
    rw [hmap_ite, h2', hn0, map_zero, zero_mul, zero_add, Nat.cast_ofNat, h3, map_one, one_mul,
        add_zero, add_sq_char2, one_pow]
  have hsq : (ι (specHom K n (berlDelta K n))) ^ 2 =
      (ι (X + C (if Even (n / 2) then (1 : K) else 0))) ^ 2 := by
    rw [hberl, prod_ltPairs_sq_eq_prod_derivative, hfM_prod, hderiv_fM]
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    rw [Finset.prod_pow]
    congr 1
    have h1 : ∏ j : Fin n, (r j + 1) = fM.eval 1 := by
      rw [← hfM_prod, Polynomial.eval_prod]
      apply Finset.prod_congr rfl; intro j _; simp [add_comm]
    rw [h1]
    simp only [fM, specPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, one_pow]
    split_ifs with hev
    · simp only [Polynomial.map_zero, Polynomial.eval_zero, add_zero, map_add, map_one]
      have h2 := add_self_eq_zero_char2 (1 : M)
      calc (1 : M) + 1 + 1 + ι X = 0 + 1 + ι X := by rw [h2]
        _ = ι X + 1 := by ring
    · simp only [Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, map_zero, add_zero]
      have h2 := add_self_eq_zero_char2 (1 : M)
      calc (1 : M) + 1 + 1 + 1 + ι X = (1 + 1) + (1 + 1) + ι X := by ring
        _ = ι X := by rw [h2, zero_add, zero_add]
  have hdiff : (ι (specHom K n (berlDelta K n) + (X + C (if Even (n / 2) then (1 : K) else 0)))) ^ 2 = 0 := by
    rw [map_add, add_sq_char2, hsq, add_self_eq_zero_char2]
  have h0 : specHom K n (berlDelta K n) + (X + C (if Even (n / 2) then (1 : K) else 0)) = 0 :=
    (injective_iff_map_eq_zero _).mp hι_inj _ (eq_zero_of_pow_eq_zero hdiff)
  calc specHom K n (berlDelta K n)
      = (specHom K n (berlDelta K n) + (X + C (if Even (n / 2) then (1 : K) else 0))) +
        (X + C (if Even (n / 2) then (1 : K) else 0)) := by
          rw [add_assoc, add_self_eq_zero_char2, add_zero]
    _ = X + C (if Even (n / 2) then (1 : K) else 0) := by rw [h0, zero_add]

/-- Fact 2: For even `n ≥ 4`, writing `ρ = if Even (n/2) then 1 else 0`,
`((specHom K n (berlXi K n)).comp (X + C ρ))` has `coeff 0 = 1` and `coeff 1 = 0`. -/
lemma specHom_berlXi_mod_sq [CharP K 2] {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    let ρ : K := if Even (n / 2) then 1 else 0
    ((specHom K n (berlXi K n)).comp (X + C ρ)).coeff 0 = 1 ∧
    ((specHom K n (berlXi K n)).comp (X + C ρ)).coeff 1 = 0 := by
  intro ρ
  let k := n / 2
  have hn_eq : n = 2 * k := by obtain ⟨j, hj⟩ := heven; omega
  have hk2 : 2 ≤ k := by omega
  -- Explicit polynomials over `K[X]` (where inner `X` is `u` and outer `X` is `Y`):
  -- `q(Y) = Y + ∑_{j = (if Even k then 0 else 1)}^{k-1} Y^(2j)`
  -- `b(Y) = 1 + Y * ∑_{j=1}^{k-1} ∑_{r=0}^{j-1} Y^(2r)`
  -- `g_u(Y) = Y^2 + C u * Y + 1`, `h_u(Y) = q(Y) + C u * b(Y)`
  let qY : K[X] :=
    X + ∑ j ∈ (if Even k then Finset.range k else (Finset.range k).erase 0), X ^ (2 * j)
  let bY : K[X] :=
    1 + X * ∑ j ∈ (Finset.range k).erase 0, ∑ r ∈ Finset.range j, X ^ (2 * r)
  -- Key polynomial identities for `qY` and `bY` in `K[X]`:
  have hq_mul : (X + 1) ^ 2 * qY =
      X ^ n + X ^ 3 + (if Even k then 0 else X ^ 2) + X + C ρ := by
    -- In char 2, (X + 1)^2 = X^2 + 1!
    have hsq1 : (X + 1 : K[X]) ^ 2 = X ^ 2 + 1 := by rw [add_sq_char2, one_pow]
    rw [hsq1]
    have hgeom : ∀ m : ℕ, (X ^ 2 + 1 : K[X]) * ∑ j ∈ Finset.range m, X ^ (2 * j) = X ^ (2 * m) + 1 := by
      intro m
      induction m with
      | zero => simp [add_self_eq_zero_char2]
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have h1 : (X ^ 2 + 1 : K[X]) * X ^ (2 * m) = X ^ (2 * (m + 1)) + X ^ (2 * m) := by
          have : 2 * (m + 1) = 2 * m + 2 := by omega
          rw [this, pow_add]; ring
        rw [h1]
        have h2 := add_self_eq_zero_char2 (X ^ (2 * m) : K[X])
        calc X ^ (2 * m) + 1 + (X ^ (2 * (m + 1)) + X ^ (2 * m))
            = (X ^ (2 * m) + X ^ (2 * m)) + (X ^ (2 * (m + 1)) + 1) := by ring
          _ = X ^ (2 * (m + 1)) + 1 := by rw [h2, zero_add]
    have hX3 : (X ^ 2 + 1 : K[X]) * X = X ^ 3 + X := by ring
    by_cases hev : Even k
    · simp only [qY, hev, ↓reduceIte, ρ, k, mul_add, hX3, hgeom, ← hn_eq, map_one]
      ring
    · have h0mem : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      have herase : ∑ j ∈ (Finset.range k).erase 0, (X : K[X]) ^ (2 * j) =
          (∑ j ∈ Finset.range k, X ^ (2 * j)) + 1 := by
        have h1 := Finset.add_sum_erase (Finset.range k) (fun j => (X : K[X]) ^ (2 * j)) h0mem
        simp only [mul_zero, pow_zero] at h1
        calc ∑ j ∈ (Finset.range k).erase 0, (X : K[X]) ^ (2 * j)
            = (1 + 1) + ∑ j ∈ (Finset.range k).erase 0, X ^ (2 * j) := by
                rw [add_self_eq_zero_char2, zero_add]
          _ = (1 + ∑ j ∈ (Finset.range k).erase 0, X ^ (2 * j)) + 1 := by ring
          _ = (∑ j ∈ Finset.range k, X ^ (2 * j)) + 1 := by rw [h1]
      simp only [qY, hev, ↓reduceIte, ρ, k, mul_add, hX3, herase, hgeom, ← hn_eq, map_zero,
        add_zero, mul_one]
      have h11 := add_self_eq_zero_char2 (1 : K[X])
      calc X ^ 3 + X + (X ^ n + 1 + (X ^ 2 + 1))
          = X ^ n + X ^ 3 + X ^ 2 + X + (1 + 1) := by ring
        _ = X ^ n + X ^ 3 + X ^ 2 + X := by rw [h11, add_zero]
  have hbezout : X * qY + bY * (X + 1) ^ 2 = 1 := by
    have hsq1 : (X + 1 : K[X]) ^ 2 = X ^ 2 + 1 := by rw [add_sq_char2, one_pow]
    rw [hsq1]
    have hgeom : ∀ j : ℕ, (∑ r ∈ Finset.range j, (X : K[X]) ^ (2 * r)) * (X ^ 2 + 1) = X ^ (2 * j) + 1 := by
      intro j
      rw [mul_comm]
      induction j with
      | zero => simp [add_self_eq_zero_char2]
      | succ j ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have h1 : (X ^ 2 + 1 : K[X]) * X ^ (2 * j) = X ^ (2 * (j + 1)) + X ^ (2 * j) := by
          have : 2 * (j + 1) = 2 * j + 2 := by omega
          rw [this, pow_add]; ring
        rw [h1]
        have h2 := add_self_eq_zero_char2 (X ^ (2 * j) : K[X])
        calc X ^ (2 * j) + 1 + (X ^ (2 * (j + 1)) + X ^ (2 * j))
            = (X ^ (2 * j) + X ^ (2 * j)) + (X ^ (2 * (j + 1)) + 1) := by ring
          _ = X ^ (2 * (j + 1)) + 1 := by rw [h2, zero_add]
    have hb_mul : bY * (X ^ 2 + 1) = (X ^ 2 + 1) + X * ∑ j ∈ (Finset.range k).erase 0, (X ^ (2 * j) + 1) := by
      simp only [bY, add_mul, one_mul, mul_assoc, Finset.sum_mul, hgeom]
    rw [hb_mul]
    have hsum_ones : ∀ (s : Finset ℕ), ∑ j ∈ s, ((X : K[X]) ^ (2 * j) + 1) =
        (∑ j ∈ s, X ^ (2 * j)) + (s.card : K[X]) := by
      intro s; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_ones]
    have h0mem : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hcard_er : ((Finset.range k).erase 0).card = k - 1 := by
      rw [Finset.card_erase_of_mem h0mem, Finset.card_range]
    rw [hcard_er]
    have hX2 : (X : K[X]) ^ 2 + X ^ 2 = 0 := add_self_eq_zero_char2 _
    by_cases hev : Even k
    · have hkm1 : ((k - 1 : ℕ) : K[X]) = 1 := by
        obtain ⟨j, hj⟩ := hev
        have hj1 : k - 1 = (j - 1) + (j - 1) + 1 := by omega
        rw [hj1, Nat.cast_add, Nat.cast_add, add_self_eq_zero_char2, zero_add, Nat.cast_one]
      have hq_split : ∑ j ∈ Finset.range k, (X : K[X]) ^ (2 * j) =
          1 + ∑ j ∈ (Finset.range k).erase 0, X ^ (2 * j) := by
        rw [← Finset.add_sum_erase _ _ h0mem]; simp
      simp only [qY, hev, ↓reduceIte, hkm1, hq_split]
      have hS := add_self_eq_zero_char2 (X * ∑ j ∈ (Finset.range k).erase 0, (X : K[X]) ^ (2 * j))
      have hXX := add_self_eq_zero_char2 (X : K[X])
      calc X * (X + (1 + ∑ j ∈ (Finset.range k).erase 0, X ^ (2 * j))) +
            (X ^ 2 + 1 + X * ((∑ j ∈ (Finset.range k).erase 0, X ^ (2 * j)) + 1))
          = (X ^ 2 + X ^ 2) + (X + X) +
            (X * ∑ j ∈ (Finset.range k).erase 0, X ^ (2 * j) +
             X * ∑ j ∈ (Finset.range k).erase 0, X ^ (2 * j)) + 1 := by ring
        _ = 1 := by rw [hX2, hXX, hS, zero_add, zero_add, zero_add]
    · have hkm1 : ((k - 1 : ℕ) : K[X]) = 0 := by
        rcases Nat.even_or_odd k with h | ⟨j, hj⟩
        · exact absurd h hev
        · have hj1 : k - 1 = j + j := by omega
          rw [hj1, Nat.cast_add, add_self_eq_zero_char2]
      simp only [qY, hev, ↓reduceIte, hkm1, add_zero]
      have hS := add_self_eq_zero_char2 (X * ∑ j ∈ (Finset.range k).erase 0, (X : K[X]) ^ (2 * j))
      calc X * (X + ∑ j ∈ (Finset.range k).erase 0, X ^ (2 * j)) +
            (X ^ 2 + 1 + X * ∑ j ∈ (Finset.range k).erase 0, X ^ (2 * j))
          = (X ^ 2 + X ^ 2) +
            (X * ∑ j ∈ (Finset.range k).erase 0, X ^ (2 * j) +
             X * ∑ j ∈ (Finset.range k).erase 0, X ^ (2 * j)) + 1 := by ring
        _ = 1 := by rw [hX2, hS, zero_add, zero_add]
  have hq_deriv : Polynomial.derivative qY = 1 := by
    simp only [qY, Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_sum]
    have hzero : ∀ j : ℕ, Polynomial.derivative ((X : K[X]) ^ (2 * j)) = 0 := by
      intro j
      rw [Polynomial.derivative_pow, Nat.cast_mul, Nat.cast_ofNat, CharTwo.two_eq_zero,
          zero_mul, map_zero, zero_mul, zero_mul]
    rw [Finset.sum_eq_zero (fun j _ => hzero j), add_zero]
  have hq_eval_one : qY.eval 1 = 1 := by
    simp only [qY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_finsetSum,
      Polynomial.eval_pow, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases hev : Even k
    · simp only [hev, ↓reduceIte, Finset.card_range]
      obtain ⟨j, hj⟩ := hev
      rw [hj, Nat.cast_add, add_self_eq_zero_char2, add_zero]
    · simp only [hev, ↓reduceIte]
      have h0mem : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      rw [Finset.card_erase_of_mem h0mem, Finset.card_range]
      rcases Nat.even_or_odd k with h | ⟨j, hj⟩
      · exact absurd h hev
      · have hj1 : k - 1 = j + j := by omega
        rw [hj1, Nat.cast_add, add_self_eq_zero_char2, add_zero]
  -- Degrees and monicity of `qY` (monic, natDegree = n - 2) and `bY` (natDegree < n - 2):
  have hq_monic_deg : qY.Monic ∧ qY.natDegree = n - 2 := by
    have hkm1_mem : k - 1 ∈ (if Even k then Finset.range k else (Finset.range k).erase 0) := by
      split_ifs <;> simp <;> omega
    have h2km1 : 2 * (k - 1) = n - 2 := by omega
    let S := if Even k then Finset.range k else (Finset.range k).erase 0
    have hq_eq : qY = X ^ (n - 2) + (X + ∑ j ∈ S.erase (k - 1), X ^ (2 * j)) := by
      simp only [qY, S]
      rw [← Finset.add_sum_erase _ _ hkm1_mem, h2km1]
      ring
    have hrest_deg : (X + ∑ j ∈ S.erase (k - 1), (X : K[X]) ^ (2 * j)).degree < ((n - 2 : ℕ) : WithBot ℕ) := by
      apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      rw [max_lt_iff]
      refine ⟨by rw [Polynomial.degree_X]; exact WithBot.coe_lt_coe.mpr (show 1 < n - 2 by omega), ?_⟩
      apply degree_sum_lt_of_forall_lt
      intro j hj
      have hjne : j ≠ k - 1 := (Finset.mem_erase.mp hj).1
      have hjlt : j < k := by
        have hmem := Finset.mem_of_mem_erase hj
        simp only [S] at hmem
        split_ifs at hmem
        · exact Finset.mem_range.mp hmem
        · exact Finset.mem_range.mp (Finset.mem_of_mem_erase hmem)
      rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (show 2 * j < n - 2 by omega)
    rw [hq_eq]
    refine ⟨Polynomial.Monic.add_of_left (Polynomial.monic_X_pow (n - 2)) (by simpa using hrest_deg), ?_⟩
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by simpa using hrest_deg),
        Polynomial.natDegree_X_pow]
  have hb_deg_lt : bY.degree < ((n - 2 : ℕ) : WithBot ℕ) := by
    simp only [bY]
    apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    rw [max_lt_iff]
    refine ⟨lt_of_le_of_lt Polynomial.degree_one_le (WithBot.coe_lt_coe.mpr (show 0 < n - 2 by omega)), ?_⟩
    have hlt : (∑ j ∈ (Finset.range k).erase 0, ∑ r ∈ Finset.range j, (X : K[X]) ^ (2 * r)).degree <
        ((n - 3 : ℕ) : WithBot ℕ) := by
      apply degree_sum_lt_of_forall_lt
      intro j hj
      have hjlt : j < k := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
      apply degree_sum_lt_of_forall_lt
      intro r hr
      have hrlt : r < j := Finset.mem_range.mp hr
      rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (show 2 * r < n - 3 by omega)
    calc (X * ∑ j ∈ (Finset.range k).erase 0, ∑ r ∈ Finset.range j, (X : K[X]) ^ (2 * r)).degree
        ≤ X.degree + (∑ j ∈ (Finset.range k).erase 0, ∑ r ∈ Finset.range j, (X : K[X]) ^ (2 * r)).degree :=
          Polynomial.degree_mul_le _ _
      _ < ((1 : ℕ) : WithBot ℕ) + ((n - 3 : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_X]
          exact WithBot.add_lt_add_left WithBot.coe_ne_bot hlt
      _ = ((n - 2 : ℕ) : WithBot ℕ) := by
          norm_cast; omega
  -- Now lift `qY, bY` into `(K[u])[Y]` via `Polynomial.map Polynomial.C`!
  let gu : (K[X])[X] := X ^ 2 + C X * X + 1
  let hu : (K[X])[X] := qY.map C + C X * bY.map C
  let fu : (K[X])[X] := (specPoly K n).map (Polynomial.aeval (X + C ρ)).toRingHom
  -- Check `fu + gu * hu = C (X^2) * (X * bY.map C)` (i.e. divisible by `C (X^2)`)!
  have hfu_eq : fu = (X + 1) ^ 2 * qY.map C + C X := by
    have hq_map := congrArg (Polynomial.map (C : K →+* K[X])) hq_mul
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_C] at hq_map
    have hmap_ite : Polynomial.map (C : K →+* K[X]) (if Even k then (0 : K[X]) else X ^ 2) =
        if Even k then 0 else X ^ 2 := by split_ifs <;> simp
    rw [hmap_ite] at hq_map
    rw [hq_map]
    simp only [fu, specPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
    have hmap_ite2 : Polynomial.map ((Polynomial.aeval (X + C ρ) : K[X] →ₐ[K] K[X]) : K[X] →+* K[X])
        (if Even (n / 2) then (0 : (K[X])[X]) else X ^ 2) =
        if Even k then 0 else X ^ 2 := by
      simp only [k]; split_ifs <;> simp
    rw [hmap_ite2, map_add]
    ring
  have hgu_hu : gu * hu = fu + C (X ^ 2) * (X * bY.map C) := by
    have hbez_map := congrArg (Polynomial.map (C : K →+* K[X])) hbezout
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one] at hbez_map
    have hgu_eq : gu = (X + 1) ^ 2 + C X * X := by
      simp only [gu]; rw [add_sq_char2, one_pow]; ring
    rw [hgu_eq, hfu_eq]
    calc ((X + 1) ^ 2 + C X * X) * (qY.map C + C X * bY.map C)
        = (X + 1) ^ 2 * qY.map C + C X * (X * qY.map C + bY.map C * (X + 1) ^ 2) +
          (C X) ^ 2 * (X * bY.map C) := by ring
      _ = (X + 1) ^ 2 * qY.map C + C X * 1 + C (X ^ 2) * (X * bY.map C) := by rw [hbez_map, map_pow]
      _ = (X + 1) ^ 2 * qY.map C + C X + C (X ^ 2) * (X * bY.map C) := by rw [mul_one]
  -- Now compare `MvPolynomial.aeval (fu.coeff i) (berlXi)` and `MvPolynomial.aeval ((gu * hu).coeff i) (berlXi)` mod `X^2`!
  -- Specifically, since `fu` and `gu * hu` agree mod `X^2` on every coefficient `i : Fin n`:
  let c_fu : Fin n → K[X] := fun i => fu.coeff i.val
  let c_gh : Fin n → K[X] := fun i => (gu * hu).coeff i.val
  have hcfu_eq : ∀ i : Fin n, c_fu i = (specHom K n (MvPolynomial.X i)).comp (X + C ρ) := by
    intro i
    simp only [c_fu, fu, specPoly_eq_sum K hn, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (ne_of_lt i.2), zero_add,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i (fun j _ hj => if_neg (Fin.val_ne_of_ne hj.symm))
        (fun h => absurd (Finset.mem_univ i) h), if_pos rfl]
    simp [Polynomial.comp_eq_aeval]
  have haeval_fu : MvPolynomial.aeval c_fu (berlXi K n) = (specHom K n (berlXi K n)).comp (X + C ρ) := by
    let g : MvPolynomial (Fin n) K →ₐ[K] K[X] := (Polynomial.aeval (X + C ρ)).comp (specHom K n)
    have h1 : MvPolynomial.aeval c_fu = g := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [MvPolynomial.aeval_X, g, AlgHom.coe_comp, Function.comp_apply,
        ← Polynomial.comp_eq_aeval, hcfu_eq i]
    simpa [g, Polynomial.comp_eq_aeval] using congrArg (fun f => f (berlXi K n)) h1
  have hmod_X2 : X ^ 2 ∣ (MvPolynomial.aeval c_gh (berlXi K n) - MvPolynomial.aeval c_fu (berlXi K n)) := by
    -- Every `c_gh i - c_fu i` is divisible by `X^2`, so `aeval c_gh p ≡ aeval c_fu p (mod X^2)` for ALL `p`!
    have hcoeff_dvd : ∀ i : Fin n, X ^ 2 ∣ (c_gh i - c_fu i) := by
      intro i
      simp only [c_gh, c_fu, hgu_hu, Polynomial.coeff_add, add_sub_cancel_left,
        Polynomial.coeff_C_mul]
      exact dvd_mul_right _ _
    have hgeneral : ∀ p : MvPolynomial (Fin n) K,
        X ^ 2 ∣ (MvPolynomial.aeval c_gh p - MvPolynomial.aeval c_fu p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ h₁ h₂ =>
        rw [map_add, map_add]
        have : MvPolynomial.aeval c_gh p₁ + MvPolynomial.aeval c_gh p₂ -
            (MvPolynomial.aeval c_fu p₁ + MvPolynomial.aeval c_fu p₂) =
            (MvPolynomial.aeval c_gh p₁ - MvPolynomial.aeval c_fu p₁) +
            (MvPolynomial.aeval c_gh p₂ - MvPolynomial.aeval c_fu p₂) := by ring
        rw [this]; exact dvd_add h₁ h₂
      | mul_X p₁ i h₁ =>
        rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        have : MvPolynomial.aeval c_gh p₁ * c_gh i - MvPolynomial.aeval c_fu p₁ * c_fu i =
            (MvPolynomial.aeval c_gh p₁ - MvPolynomial.aeval c_fu p₁) * c_gh i +
            MvPolynomial.aeval c_fu p₁ * (c_gh i - c_fu i) := by ring
        rw [this]; exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right (hcoeff_dvd i) _)
    exact hgeneral (berlXi K n)
  -- Therefore it suffices to prove `(MvPolynomial.aeval c_gh (berlXi K n)).coeff 0 = 1` and `.coeff 1 = 0`!
  suffices hgh : (MvPolynomial.aeval c_gh (berlXi K n)).coeff 0 = 1 ∧
      (MvPolynomial.aeval c_gh (berlXi K n)).coeff 1 = 0 by
    obtain ⟨w, hw⟩ := hmod_X2
    have heq : (specHom K n (berlXi K n)).comp (X + C ρ) =
        MvPolynomial.aeval c_gh (berlXi K n) + X ^ 2 * w := by
      rw [← haeval_fu]
      rw [sub_eq_add_char2] at hw
      calc MvPolynomial.aeval c_fu (berlXi K n)
          = (MvPolynomial.aeval c_gh (berlXi K n) + MvPolynomial.aeval c_gh (berlXi K n)) +
            MvPolynomial.aeval c_fu (berlXi K n) := by rw [add_self_eq_zero_char2, zero_add]
        _ = MvPolynomial.aeval c_gh (berlXi K n) +
            (MvPolynomial.aeval c_gh (berlXi K n) + MvPolynomial.aeval c_fu (berlXi K n)) := by ring
        _ = MvPolynomial.aeval c_gh (berlXi K n) + X ^ 2 * w := by rw [hw]
    rw [heq]
    constructor
    · simp [hgh.1]
    · simp [Polynomial.coeff_X_pow_mul', hgh.2]
  -- Now prove `hgh`: split `gu` and `hu` over `M := AlgebraicClosure (FractionRing K[X])`!
  let M := AlgebraicClosure (FractionRing K[X])
  let ι : K[X] →+* M := (algebraMap (FractionRing K[X]) M).comp (algebraMap K[X] (FractionRing K[X]))
  have hι_inj : Function.Injective ι :=
    (algebraMap (FractionRing K[X]) M).injective.comp (IsFractionRing.injective K[X] (FractionRing K[X]))
  have hιC : Function.Injective (ι.comp (Polynomial.C : K →+* K[X])) :=
    hι_inj.comp Polynomial.C_injective
  have : CharP M 2 := charP_of_injective_ringHom hιC 2
  -- Monicity & degree of `gu` and `hu`:
  have hgu_mon : gu.Monic := by
    simp only [gu, add_assoc]
    apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2)
    have hd1 : (C X * X : (K[X])[X]).degree ≤ 1 := by
      calc (C X * X : (K[X])[X]).degree ≤ (C X).degree + X.degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
        _ = 1 := by norm_num
    have hd2 : (1 : (K[X])[X]).degree ≤ 0 := Polynomial.degree_one_le
    exact lt_of_le_of_lt ((Polynomial.degree_add_le _ _).trans (max_le hd1 (hd2.trans (by decide)))) (by simp)
  have hgu_deg : gu.natDegree = 2 := by
    simp only [gu, add_assoc]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · rw [Polynomial.natDegree_X_pow]
      have hd1 : (C X * X : (K[X])[X]).natDegree ≤ 1 := by
        calc (C X * X : (K[X])[X]).natDegree ≤ (C X).natDegree + X.natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := by simp
          _ = 1 := by omega
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt (by omega) (by simp))
  have hhu_mon : hu.Monic := by
    simp only [hu]
    apply Polynomial.Monic.add_of_left (hq_monic_deg.1.map C)
    have hdeg_qmap : (qY.map (C : K →+* K[X])).degree = (n - 2 : ℕ) := by
      rw [Polynomial.degree_eq_natDegree (hq_monic_deg.1.map C).ne_zero,
          hq_monic_deg.1.natDegree_map C, hq_monic_deg.2]
    rw [hdeg_qmap]
    calc (C X * bY.map C).degree ≤ (C X).degree + (bY.map C).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + bY.degree := add_le_add Polynomial.degree_C_le (Polynomial.degree_map_le)
      _ = bY.degree := zero_add _
      _ < (n - 2 : ℕ) := hb_deg_lt
  have hhu_deg : hu.natDegree = n - 2 := by
    simp only [hu]
    have hdeg_qmap : (qY.map (C : K →+* K[X])).degree = (n - 2 : ℕ) := by
      rw [Polynomial.degree_eq_natDegree (hq_monic_deg.1.map C).ne_zero,
          hq_monic_deg.1.natDegree_map C, hq_monic_deg.2]
    have hlt : (C X * bY.map C).degree < (qY.map C).degree := by
      rw [hdeg_qmap]
      calc (C X * bY.map C).degree ≤ (C X).degree + (bY.map C).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + bY.degree := add_le_add Polynomial.degree_C_le (Polynomial.degree_map_le)
        _ = bY.degree := zero_add _
        _ < (n - 2 : ℕ) := hb_deg_lt
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hq_monic_deg.1.natDegree_map C, hq_monic_deg.2]
  -- Split `gu.map ι` and `hu.map ι` over `M`!
  obtain ⟨α, hα⟩ := exists_roots_fin_of_algClosed (hgu_mon.map ι) (by rw [hgu_mon.natDegree_map ι, hgu_deg])
  obtain ⟨γ, hγ⟩ := exists_roots_fin_of_algClosed (hhu_mon.map ι) (by rw [hhu_mon.natDegree_map ι, hhu_deg])
  -- Check `α 0 + α 1 = ι X` and `α 0 * α 1 = 1`!
  have hα_sum : α 0 + α 1 = ι X := by
    have h1 := congrArg (fun p : M[X] => p.coeff 1) hα
    simp only [Fin.prod_univ_two, gu, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_one] at h1
    have hmul : (X + C (α 0)) * (X + C (α 1)) = X ^ 2 + C (α 0 + α 1) * X + C (α 0 * α 1) := by
      simp only [map_add, map_mul]; ring
    rw [hmul] at h1
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, Polynomial.coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0),
      Polynomial.coeff_one, show (1 : ℕ) ≠ 0 by decide, zero_add, add_zero] at h1
    exact h1
  have hα_prod : α 0 * α 1 = 1 := by
    have h0 := congrArg (fun p : M[X] => p.coeff 0) hα
    simp only [Fin.prod_univ_two, gu, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_one] at h0
    have hmul : (X + C (α 0)) * (X + C (α 1)) = X ^ 2 + C (α 0 + α 1) * X + C (α 0 * α 1) := by
      simp only [map_add, map_mul]; ring
    rw [hmul] at h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero, Polynomial.coeff_C_zero,
      Polynomial.coeff_one_zero, zero_add, add_zero] at h0
    exact h0
  -- Combine `α` and `γ` into `r : Fin n → M`!
  let r : Fin n → M := fun j =>
    if hj : j.val < 2 then α ⟨j.val, hj⟩ else γ ⟨j.val - 2, by omega⟩
  have hr_prod : ∏ j : Fin n, (X + C (r j)) = (gu * hu).map ι := by
    rw [Polynomial.map_mul, ← hα, ← hγ]
    -- Split `Finset.univ : Finset (Fin n)` into `{j | j.val < 2}` and `{j | ¬ j.val < 2}`
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j.val < 2)]
    congr 1
    · refine Finset.prod_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin 2))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => Fin.ext (congrArg (Fin.val : Fin 2 → ℕ) h))
        (fun a _ => ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, by ext; rfl⟩)
        (fun j hj => by
          have hj' : j.val < 2 := (Finset.mem_filter.mp hj).2
          simp only [r, dif_pos hj'])
    · refine Finset.prod_bij (fun j hj => (⟨j.val - 2, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (n - 2)))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h => by
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          have hv := congrArg (Fin.val : Fin (n - 2) → ℕ) h
          simp only at hv; exact Fin.ext (by omega))
        (fun a _ => ⟨⟨a.val + 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
        (fun j hj => by
          have hj' : ¬ j.val < 2 := (Finset.mem_filter.mp hj).2
          simp only [r, dif_neg hj'])
  -- Check `(gu * hu).map ι = X^n + ∑ i : Fin n, C (ι (c_gh i)) * X^i`!
  have hgh_mon : (gu * hu).Monic := hgu_mon.mul hhu_mon
  have hgh_deg : (gu * hu).natDegree = n := by
    rw [hgu_mon.natDegree_mul hhu_mon, hgu_deg, hhu_deg]; omega
  have hr_sum : ∏ j : Fin n, (X + C (r j)) =
      X ^ n + ∑ i : Fin n, C (ι (c_gh i)) * X ^ i.val := by
    rw [hr_prod]
    ext d
    simp only [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hd : d < n
    · rw [if_neg (ne_of_lt hd), zero_add,
          Finset.sum_eq_single ⟨d, hd⟩ (fun j _ hj => if_neg (fun h => hj (Fin.ext h.symm)))
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    · by_cases hdeq : d = n
      · rw [hdeq, if_pos rfl, Finset.sum_eq_zero (fun j _ => if_neg (ne_of_gt j.2)), add_zero]
        have hlc : (gu * hu).coeff n = 1 := by rw [← hgh_deg]; exact hgh_mon.leadingCoeff
        rw [hlc, map_one]
      · rw [if_neg hdeq, zero_add, Finset.sum_eq_zero (fun j _ => if_neg (by omega))]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  -- Evaluate `berlXi` on `c_gh` using `aeval_berl_of_splits`!
  have hberl_gh := (aeval_berl_of_splits K r (fun i => ι (c_gh i)) hr_sum).2
  have hcomp_gh : MvPolynomial.aeval (fun i => ι (c_gh i)) (berlXi K n) =
      ι (MvPolynomial.aeval c_gh (berlXi K n)) := by
    let g : MvPolynomial (Fin n) K →ₐ[K] M :=
      { toRingHom := ι.comp (MvPolynomial.aeval c_gh).toRingHom
        commutes' := fun c => by
          change ι (MvPolynomial.aeval c_gh (MvPolynomial.C c)) = algebraMap K M c
          rw [MvPolynomial.aeval_C]
          rfl }
    have h1 : MvPolynomial.aeval (fun i => ι (c_gh i)) = g := by
      apply MvPolynomial.algHom_ext; intro i; simp [g]
    exact congrArg (fun f => f (berlXi K n)) h1
  rw [hcomp_gh] at hberl_gh
  -- Split off `p₀ = (⟨0, _⟩, ⟨1, _⟩) ∈ ltPairs n`!
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let p0 : Fin n × Fin n := (i0, i1)
  have hp0 : p0 ∈ ltPairs n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [p0, i0, i1]⟩
  rw [← Finset.add_sum_erase _ _ hp0] at hberl_gh
  -- The `p0` term is `1 * (∏_{2 ≤ a < b} (r a + r b)^2) * (∏_{a < 2, b ≥ 2} (r a + r b)^2)` = `ι (S_poly)^2`!
  -- Specifically, define `D_h := MvPolynomial.aeval (fun i : Fin (n-2) => hu.coeff i.val) (berlDelta K (n-2))`
  -- and `R_gh := (hu.eval (α 0) * hu.eval (α 1))` — wait, we can construct `R_gh ∈ K[X]` explicitly
  -- via `vietaEquiv K 2` on `∏_{i : Fin 2} (∑ d, C (hu.coeff d) * X_i^d)`!
  -- EVEN SIMPLER: `D_h * R_gh` is just `∏ q ∈ (ltPairs n).erase p0, (r q.1 + r q.2)`!
  -- Wait: IS `∏ q ∈ (ltPairs n).erase p0, (r q.1 + r q.2)` already in `ι(K[X])`?!
  -- YES!! Because `∏ q ∈ (ltPairs n).erase p0, (r q.1 + r q.2) = (∏_{p ∈ ltPairs n} (r p.1 + r p.2)) / (r i0 + r i1) = ι(δ(gu * hu)) / ι(X)`!!
  -- OH!! MY!! GOD!!
  -- STOP AND READ THAT!!
  -- `∏ q ∈ (ltPairs n).erase p0, (r q.1 + r q.2) = ι(aeval c_gh (berlDelta K n)) / ι(X)`!!
  -- AND `aeval c_gh (berlDelta K n) ≡ aeval c_fu (berlDelta K n) = (specHom (berlDelta)).comp (X + C ρ) = (X + C ρ).comp (X + C ρ) = X (mod X^2)`!!
  -- SO `aeval c_gh (berlDelta K n)` IS DIVISIBLE BY `X`, AND `Q_poly := aeval c_gh (berlDelta K n) / X ∈ K[X]` HAS `Q_poly.coeff 0 = 1`!!
  -- SO THE `p0` TERM IS **LITERALLY** `ι (Q_poly ^ 2)` WITH `Q_poly.coeff 0 = 1`!!
  -- NO `D_h`, NO `R_gh`, NO `Res` NEEDED AT ALL!!
  have hdel_mod : X ^ 2 ∣ (MvPolynomial.aeval c_gh (berlDelta K n) - MvPolynomial.aeval c_fu (berlDelta K n)) := by
    have hcoeff_dvd : ∀ i : Fin n, X ^ 2 ∣ (c_gh i - c_fu i) := by
      intro i
      simp only [c_gh, c_fu, hgu_hu, Polynomial.coeff_add, add_sub_cancel_left, Polynomial.coeff_C_mul]
      exact dvd_mul_right _ _
    have hgeneral : ∀ p : MvPolynomial (Fin n) K,
        X ^ 2 ∣ (MvPolynomial.aeval c_gh p - MvPolynomial.aeval c_fu p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ h₁ h₂ =>
        rw [map_add, map_add]
        have : MvPolynomial.aeval c_gh p₁ + MvPolynomial.aeval c_gh p₂ -
            (MvPolynomial.aeval c_fu p₁ + MvPolynomial.aeval c_fu p₂) =
            (MvPolynomial.aeval c_gh p₁ - MvPolynomial.aeval c_fu p₁) +
            (MvPolynomial.aeval c_gh p₂ - MvPolynomial.aeval c_fu p₂) := by ring
        rw [this]; exact dvd_add h₁ h₂
      | mul_X p₁ i h₁ =>
        rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        have : MvPolynomial.aeval c_gh p₁ * c_gh i - MvPolynomial.aeval c_fu p₁ * c_fu i =
            (MvPolynomial.aeval c_gh p₁ - MvPolynomial.aeval c_fu p₁) * c_gh i +
            MvPolynomial.aeval c_fu p₁ * (c_gh i - c_fu i) := by ring
        rw [this]; exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right (hcoeff_dvd i) _)
    exact hgeneral (berlDelta K n)
  have haeval_del_fu : MvPolynomial.aeval c_fu (berlDelta K n) = X := by
    let g : MvPolynomial (Fin n) K →ₐ[K] K[X] := (Polynomial.aeval (X + C ρ)).comp (specHom K n)
    have h1 : MvPolynomial.aeval c_fu = g := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [MvPolynomial.aeval_X, g, AlgHom.coe_comp, Function.comp_apply,
        ← Polynomial.comp_eq_aeval, hcfu_eq i]
    have h2 : MvPolynomial.aeval c_fu (berlDelta K n) = (specHom K n (berlDelta K n)).comp (X + C ρ) := by
      simpa [g, Polynomial.comp_eq_aeval] using congrArg (fun f => f (berlDelta K n)) h1
    rw [h2, specHom_berlDelta K hn heven]
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, ρ]
    rw [add_assoc, add_self_eq_zero_char2, add_zero]
  obtain ⟨w_del, hw_del⟩ := hdel_mod
  have hdel_gh_eq : MvPolynomial.aeval c_gh (berlDelta K n) = X * (1 + X * w_del) := by
    rw [haeval_del_fu, sub_eq_add_char2] at hw_del
    calc MvPolynomial.aeval c_gh (berlDelta K n)
        = (MvPolynomial.aeval c_gh (berlDelta K n) + X) + X := by
            rw [add_assoc, add_self_eq_zero_char2, add_zero]
      _ = X ^ 2 * w_del + X := by rw [hw_del]
      _ = X * (1 + X * w_del) := by ring
  let Q_poly : K[X] := 1 + X * w_del
  -- Show the `p0` term equals `ι (Q_poly ^ 2)`!
  have hdel_gh_prod : ι (MvPolynomial.aeval c_gh (berlDelta K n)) = ∏ p ∈ ltPairs n, (r p.1 + r p.2) := by
    have h1 := (aeval_berl_of_splits K r (fun i => ι (c_gh i)) hr_sum).1
    let g : MvPolynomial (Fin n) K →ₐ[K] M :=
      { toRingHom := ι.comp (MvPolynomial.aeval c_gh).toRingHom
        commutes' := fun c => by
          change ι (MvPolynomial.aeval c_gh (MvPolynomial.C c)) = algebraMap K M c
          rw [MvPolynomial.aeval_C]
          rfl }
    have h2 : MvPolynomial.aeval (fun i => ι (c_gh i)) = g := by
      apply MvPolynomial.algHom_ext; intro i; simp [g]
    rw [← h1]
    exact (congrArg (fun f => f (berlDelta K n)) h2).symm
  have hr01_sum : r p0.1 + r p0.2 = ι X := by
    simp only [p0, r, i0, i1, show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, ↓reduceDIte]
    exact hα_sum
  have hr01_prod : r p0.1 * r p0.2 = 1 := by
    simp only [p0, r, i0, i1, show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, ↓reduceDIte]
    exact hα_prod
  have hQ_prod : ι Q_poly = ∏ q ∈ (ltPairs n).erase p0, (r q.1 + r q.2) := by
    have hιX_ne : ι X ≠ 0 :=
      (injective_iff_map_eq_zero _).mp hι_inj X |>.mt Polynomial.X_ne_zero
    apply mul_left_cancel₀ hιX_ne
    rw [← map_mul, ← hdel_gh_eq, hdel_gh_prod, ← Finset.mul_prod_erase _ _ hp0, hr01_sum]
  have hp0_term : r p0.1 * r p0.2 * ∏ q ∈ (ltPairs n).erase p0, (r q.1 + r q.2) ^ 2 = ι (Q_poly ^ 2) := by
    rw [hr01_prod, one_mul, Finset.prod_pow, ← hQ_prod, map_pow]
  -- Now factor `ι (X^2)` out of the remaining sum!
  let C_rem : M := ∑ p ∈ (ltPairs n).erase p0,
    r p.1 * r p.2 * ∏ q ∈ ((ltPairs n).erase p).erase p0, (r q.1 + r q.2) ^ 2
  have hrem_eq : ∑ p ∈ (ltPairs n).erase p0,
      r p.1 * r p.2 * ∏ q ∈ (ltPairs n).erase p, (r q.1 + r q.2) ^ 2 = ι (X ^ 2) * C_rem := by
    dsimp only [C_rem]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hp0_mem : p0 ∈ (ltPairs n).erase p :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp).1.symm, hp0⟩
    rw [← Finset.mul_prod_erase _ _ hp0_mem, hr01_sum, map_pow]
    ring
  rw [hp0_term, hrem_eq] at hberl_gh
  -- Show `C_rem` is integral over `K[X]` (since every `r j` is a root of monic `gu * hu ∈ K[X][Y]`)!
  have hr_int : ∀ j : Fin n, IsIntegral K[X] (r j) := by
    intro j
    refine ⟨gu * hu, hgh_mon, ?_⟩
    have halg : algebraMap K[X] M = ι := IsScalarTower.algebraMap_eq K[X] (FractionRing K[X]) M
    rw [Polynomial.eval₂_eq_eval_map, halg, ← hr_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [add_self_eq_zero_char2])
  have hC_int : IsIntegral K[X] C_rem := by
    refine IsIntegral.sum _ fun p _ => IsIntegral.mul (IsIntegral.mul (hr_int p.1) (hr_int p.2)) ?_
    exact IsIntegral.prod _ fun q _ => IsIntegral.pow (IsIntegral.add (hr_int q.1) (hr_int q.2)) 2
  -- Also `C_rem` is in `FractionRing K[X]` (inside `M`)!
  let C_frac : FractionRing K[X] :=
    (algebraMap K[X] (FractionRing K[X]) (MvPolynomial.aeval c_gh (berlXi K n) + Q_poly ^ 2)) /
    (algebraMap K[X] (FractionRing K[X]) (X ^ 2))
  have hC_eq : algebraMap (FractionRing K[X]) M C_frac = C_rem := by
    have hιX2_ne : ι (X ^ 2) ≠ 0 :=
      (injective_iff_map_eq_zero _).mp hι_inj (X ^ 2) |>.mt (pow_ne_zero 2 Polynomial.X_ne_zero)
    apply mul_left_cancel₀ hιX2_ne
    simp only [C_frac, map_div₀]
    change ι (X ^ 2) * (ι (MvPolynomial.aeval c_gh (berlXi K n) + Q_poly ^ 2) / ι (X ^ 2)) = ι (X ^ 2) * C_rem
    rw [mul_div_cancel₀ _ hιX2_ne, map_add, hberl_gh]
    calc ι (Q_poly ^ 2) + ι (X ^ 2) * C_rem + ι (Q_poly ^ 2)
        = (ι (Q_poly ^ 2) + ι (Q_poly ^ 2)) + ι (X ^ 2) * C_rem := by ring
      _ = ι (X ^ 2) * C_rem := by rw [add_self_eq_zero_char2, zero_add]
  have hC_frac_int : IsIntegral K[X] C_frac := by
    obtain ⟨P, hPmon, hProot⟩ := hC_int
    refine ⟨P, hPmon, ?_⟩
    apply (algebraMap (FractionRing K[X]) M).injective
    rw [map_zero, ← hProot, ← hC_eq]
    rw [Polynomial.hom_eval₂]
    rfl
  obtain ⟨C_poly, hC_poly⟩ := IsIntegrallyClosed.isIntegral_iff.mp hC_frac_int
  have hgh_final : MvPolynomial.aeval c_gh (berlXi K n) = Q_poly ^ 2 + X ^ 2 * C_poly := by
    apply hι_inj
    rw [map_add, map_mul, hberl_gh]
    congr 1
    have h1 : ι C_poly = C_rem := by
      change algebraMap (FractionRing K[X]) M (algebraMap K[X] (FractionRing K[X]) C_poly) = C_rem
      rw [hC_poly, hC_eq]
    rw [h1]
  rw [hgh_final]
  have hQ0 : Q_poly.coeff 0 = 1 := by simp [Q_poly]
  constructor
  · simp [sq, Polynomial.mul_coeff_zero, hQ0]
  · simp [Polynomial.coeff_X_pow_mul', coeff_one_sq_char2]

/-- For even `n ≥ 4` and injective `ω`, no nonempty sum of `berlVal K n (ω i)` is in `℘(E)`. -/
lemma artinSchreier_even_ge_four [CharP K 2] {n m : ℕ} (hn : 4 ≤ n) (heven : Even n)
    {ω : Fin m → K} (hω : Function.Injective ω)
    (S : Finset (Fin m)) (hS : S.Nonempty) :
    ¬ ∃ z : CoefficientField K n, z ^ 2 + z = ∑ i ∈ S, berlVal K n (ω i) := by
  rintro ⟨z, hz⟩
  let δ : Fin m → MvPolynomial (Fin n) K := fun i => (shiftMvEquiv K n (ω i)).symm (berlDelta K n)
  let ξ : Fin m → MvPolynomial (Fin n) K := fun i => (shiftMvEquiv K n (ω i)).symm (berlXi K n)
  let D : MvPolynomial (Fin n) K := ∏ i ∈ S, δ i
  let N : MvPolynomial (Fin n) K := ∑ i ∈ S, ξ i * ∏ j ∈ S.erase i, (δ j) ^ 2
  have hδ_ne : ∀ i : Fin m, δ i ≠ 0 := by
    intro i h0
    have h1 := congrArg (specHom K n) h0
    rw [map_zero, specHom_shift, specHom_berlDelta K hn heven] at h1
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp] at h1
    have hdeg := congrArg Polynomial.natDegree h1
    rw [add_assoc, ← map_add, Polynomial.natDegree_X_add_C, Polynomial.natDegree_zero] at hdeg
    exact absurd hdeg (by decide)
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hδ_ne i
  let ι := algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n)
  have hsum_eq : ∑ i ∈ S, berlVal K n (ω i) = ι N / (ι D) ^ 2 := by
    have hD'_ne : ι D ≠ 0 :=
      (injective_iff_map_eq_zero _).mp (IsFractionRing.injective (MvPolynomial (Fin n) K) _) D |>.mt hD_ne
    rw [eq_div_iff (pow_ne_zero 2 hD'_ne)]
    simp only [berlVal, N, D, map_sum, map_mul, map_prod, map_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hδi_ne : ι (δ i) ≠ 0 :=
      (injective_iff_map_eq_zero _).mp (IsFractionRing.injective (MvPolynomial (Fin n) K) _) (δ i) |>.mt (hδ_ne i)
    rw [← Finset.prod_pow, ← Finset.mul_prod_erase _ _ hi]
    change (ι (ξ i) / (ι (δ i)) ^ 2) * ((ι (δ i)) ^ 2 * ∏ j ∈ S.erase i, (ι (δ j)) ^ 2) =
      ι (ξ i) * ∏ j ∈ S.erase i, (ι (δ j)) ^ 2
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hδi_ne)]
  rw [hsum_eq] at hz
  obtain ⟨P, hP⟩ := exists_poly_of_artinSchreier_eq_div_sq K hD_ne hz
  -- Apply `specHom K n` and shift by `c₀ = ω i₀ + ρ`!
  obtain ⟨i₀, hi₀⟩ := hS
  let ρ : K := if Even (n / 2) then 1 else 0
  let c₀ : K := ω i₀ + ρ
  let ψ : MvPolynomial (Fin n) K →ₐ[K] K[X] := (Polynomial.aeval (X + C c₀)).comp (specHom K n)
  have hψ_shift : ∀ (i : Fin m) (p : MvPolynomial (Fin n) K),
      ψ ((shiftMvEquiv K n (ω i)).symm p) = (specHom K n p).comp (X + C (c₀ + ω i)) := by
    intro i p
    change Polynomial.aeval (X + C c₀) (specHom K n ((shiftMvEquiv K n (ω i)).symm p)) = _
    rw [specHom_shift, ← Polynomial.comp_eq_aeval, Polynomial.comp_assoc]
    congr 1
    simp [add_assoc, map_add]
  have hψ_δ : ∀ i : Fin m, ψ (δ i) = X + C (ω i₀ + ω i) := by
    intro i
    rw [hψ_shift i (berlDelta K n), specHom_berlDelta K hn heven]
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, c₀, ρ]
    rw [add_assoc, ← map_add]
    congr 2
    calc ω i₀ + ρ + ω i + ρ = ω i₀ + ω i + (ρ + ρ) := by ring
      _ = ω i₀ + ω i := by rw [add_self_eq_zero_char2, add_zero]
  have hψ_δ0 : ψ (δ i₀) = X := by
    rw [hψ_δ i₀, add_self_eq_zero_char2, map_zero, add_zero]
  have hψ_ξ0 : (ψ (ξ i₀)).coeff 0 = 1 ∧ (ψ (ξ i₀)).coeff 1 = 0 := by
    rw [hψ_shift i₀ (berlXi K n)]
    have hc0 : c₀ + ω i₀ = ρ := by
      simp only [c₀]
      calc ω i₀ + ρ + ω i₀ = (ω i₀ + ω i₀) + ρ := by ring
        _ = ρ := by rw [add_self_eq_zero_char2, zero_add]
    rw [hc0]
    exact specHom_berlXi_mod_sq K hn heven
  let p := ψ P
  let Q : K[X] := ∏ j ∈ S.erase i₀, ψ (δ j)
  have hQ0_ne : Q.coeff 0 ≠ 0 := by
    have hcoeff0 : Q.coeff 0 = ∏ j ∈ S.erase i₀, (ω i₀ + ω j) := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp only [Q, Polynomial.eval_prod]
      apply Finset.prod_congr rfl
      intro j _
      rw [hψ_δ j, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    rw [hcoeff0]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    intro h0
    have heq : ω i₀ = ω j := by
      calc ω i₀ = ω i₀ + (ω j + ω j) := by rw [add_self_eq_zero_char2, add_zero]
        _ = (ω i₀ + ω j) + ω j := by ring
        _ = ω j := by rw [h0, zero_add]
    exact hne (hω heq).symm
  -- Apply `ψ` to `P^2 + D * P = N`:
  have hψP := congrArg ψ hP
  simp only [map_add, map_pow, map_mul, D, N, map_sum, map_prod] at hψP
  rw [← Finset.mul_prod_erase _ _ hi₀, hψ_δ0] at hψP
  rw [← Finset.add_sum_erase _ _ hi₀] at hψP
  -- Notice every term in `∑ i ∈ S.erase i₀, ...` is divisible by `X^2` (since `i₀ ∈ S.erase i`)!
  let R_rem : K[X] := ∑ i ∈ S.erase i₀,
    ψ (ξ i) * ∏ j ∈ (S.erase i).erase i₀, (ψ (δ j)) ^ 2
  have hrem_split : ∑ i ∈ S.erase i₀, ψ (ξ i) * ∏ j ∈ S.erase i, (ψ (δ j)) ^ 2 = X ^ 2 * R_rem := by
    simp only [R_rem, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi0_mem : i₀ ∈ S.erase i := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, hi₀⟩
    rw [← Finset.mul_prod_erase _ _ hi0_mem, hψ_δ0]
    ring
  rw [hrem_split, Finset.prod_pow] at hψP
  change p ^ 2 + X * Q * p = ψ (ξ i₀) * Q ^ 2 + X ^ 2 * R_rem at hψP
  -- Compare `coeff 0`: `(p.coeff 0)^2 = (Q.coeff 0)^2`, so `p.coeff 0 = Q.coeff 0`!
  have hc0 : (p.coeff 0) ^ 2 = (Q.coeff 0) ^ 2 := by
    have h0 := congrArg (fun f : K[X] => f.coeff 0) hψP
    rw [mul_assoc] at h0
    simp only [Polynomial.coeff_add, sq, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero,
      zero_mul, add_zero, hψ_ξ0.1, one_mul] at h0
    simpa [sq] using h0
  have hp0 : p.coeff 0 = Q.coeff 0 := by
    have hsq : (p.coeff 0 + Q.coeff 0) ^ 2 = 0 := by
      rw [add_sq_char2, hc0, add_self_eq_zero_char2]
    have h0 := eq_zero_of_pow_eq_zero hsq
    calc p.coeff 0 = (p.coeff 0 + Q.coeff 0) + Q.coeff 0 := by
          rw [add_assoc, add_self_eq_zero_char2, add_zero]
      _ = Q.coeff 0 := by rw [h0, zero_add]
  -- Compare `coeff 1`: `Q.coeff 0 * p.coeff 0 = 0`!
  have hc1 : Q.coeff 0 * p.coeff 0 = 0 := by
    have h1 := congrArg (fun f : K[X] => f.coeff 1) hψP
    rw [mul_assoc] at h1
    simp only [Polynomial.coeff_add, coeff_one_sq_char2, zero_add,
      Polynomial.coeff_X_mul, Polynomial.mul_coeff_zero,
      Polynomial.coeff_X_pow_mul', show ¬ (2 ≤ 1) by decide, ↓reduceIte, add_zero] at h1
    have hrhs1 : (ψ (ξ i₀) * Q ^ 2).coeff 1 = 0 := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
      simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, zero_add,
        hψ_ξ0.1, hψ_ξ0.2, coeff_one_sq_char2, mul_zero, zero_mul, add_zero]
    rw [hrhs1] at h1
    exact h1
  rw [hp0] at hc1
  exact hQ0_ne (mul_self_eq_zero.mp hc1)

end ArtinSchreier

end MO20161Proof

/-! ### Section 5: Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_20161.main := by
  intro K _ _ _ n m ω hn heven hω
  rw [MO20161Proof.finrank_eq_iff_artinSchreier K n m ω hn]
  by_cases hn2 : n = 2
  · subst hn2
    simp only [ne_eq, not_true_eq_false, false_or]
    exact MO20161Proof.artinSchreier_two_iff K ω
  · have hn4 : 4 ≤ n := by
      obtain ⟨k, hk⟩ := heven; omega
    simp only [ne_eq, hn2, not_false_eq_true, true_or, iff_true]
    exact MO20161Proof.artinSchreier_even_ge_four K hn4 heven hω
