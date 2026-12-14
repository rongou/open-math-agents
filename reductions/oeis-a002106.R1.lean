import OMAStatements.S_oeis_a002106

-- Reduction oeis-a002106.R1: direct proof of degrees 1..3 and structural partition of degrees 4..12
-- Credit: @green-notes

/-!
# Transitive permutation group counts for degrees 1 through 12 (OEIS A002106)

Proves directly that `a 1 = 1`, `a 2 = 1`, and `a 3 = 2` by classifying all transitive
subgroups of `S_1`, `S_2`, and `S_3` up to conjugacy, and splits degrees `4..12` into
four independent groups:
* `H1`: small degrees `4, 5` (`|S_4| = 24`, `|S_5| = 120`)
* `H2`: higher prime degrees `7, 11` (Burnside dichotomy: `AGL(1, p)` vs 2-transitive)
* `H3`: intermediate composite degrees `6, 8, 9, 10`
* `H4`: degree `12` (`301` conjugacy classes)
-/

namespace OMA.R_oeis_a002106_R1

open OMA.S_oeis_a002106

def H1 : Prop := a 4 = 5 ∧ a 5 = 5

def H2 : Prop := a 7 = 7 ∧ a 11 = 8

def H3 : Prop := a 6 = 16 ∧ a 8 = 50 ∧ a 9 = 34 ∧ a 10 = 45

def H4 : Prop := a 12 = 301

theorem top_transitive (n : ℕ) : TransitiveSubgroup n ⊤ := by
  intro x y
  exact ⟨Equiv.swap x y, trivial, Equiv.swap_apply_left x y⟩

theorem card_quotient_eq_one {n : ℕ} (hsub : Subsingleton (T n)) (hne : Nonempty (T n)) :
    a n = 1 := by
  unfold a
  have hqs : Subsingleton (Quotient (conjSetoid n)) :=
    ⟨@Quotient.ind₂ _ _ (conjSetoid n) (conjSetoid n) _ fun p q =>
      congrArg (Quotient.mk (conjSetoid n)) (Subsingleton.elim p q)⟩
  obtain ⟨p0⟩ := hne
  exact Fintype.card_eq_one_iff.mpr ⟨Quotient.mk (conjSetoid n) p0, fun q => Subsingleton.elim q _⟩

theorem a_one_eq : a 1 = 1 := by
  apply card_quotient_eq_one
  · refine ⟨fun p q => Subtype.ext (Subgroup.ext fun x => ?_)⟩
    have hx : x = 1 := Equiv.Perm.ext fun i => Subsingleton.elim (x i) ((1 : Equiv.Perm (Fin 1)) i)
    subst hx
    simp
  · exact ⟨⟨⊤, top_transitive 1⟩⟩

theorem perm2_classify (x : Equiv.Perm (Fin 2)) : x = 1 ∨ (x 0 = 1 ∧ x 1 = 0) := by
  decide +revert

theorem a_two_eq : a 2 = 1 := by
  have hall : ∀ H : T 2, H.1 = ⊤ := by
    intro H
    obtain ⟨h, hhH, hh0⟩ := H.2 0 1
    have hh1 : h 1 = 0 := by
      rcases perm2_classify h with rfl | ⟨_, hh1⟩
      · exact absurd hh0 (by decide)
      · exact hh1
    rw [Subgroup.eq_top_iff']
    intro x
    rcases perm2_classify x with rfl | ⟨hx0, hx1⟩
    · exact H.1.one_mem
    · have : x = h := Equiv.Perm.ext fun i => by fin_cases i <;> simp [hx0, hx1, hh0, hh1]
      subst this
      exact hhH
  apply card_quotient_eq_one
  · exact ⟨fun p q => Subtype.ext ((hall p).trans (hall q).symm)⟩
  · exact ⟨⟨⊤, top_transitive 2⟩⟩

theorem perm3_classify (f : Equiv.Perm (Fin 3)) :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
    f = 1 ∨ f = σ ∨ f = σ⁻¹ ∨ f = Equiv.swap 0 1 ∨ f = Equiv.swap 0 2 ∨ f = Equiv.swap 1 2 := by
  decide +revert

theorem trans_three_classify (H : T 3) :
    H.1 = Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2) ∨ H.1 = ⊤ := by
  set σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  set s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  set s02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  set s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h01_02 : s01 * s02 = σ := rfl
  have h01_s : s01 * σ = s02 := by decide
  have h01_si : s01 * σ⁻¹ = s12 := by decide
  have h02_s : s02 * σ = s12 := by decide
  have h02_si : s02 * σ⁻¹ = s01 := by decide
  have h12_s : s12 * σ = s01 := by decide
  have h12_si : s12 * σ⁻¹ = s02 := by decide
  have hmem_top_of_swap_sigma : ∀ t ∈ ({s01, s02, s12} : Set (Equiv.Perm (Fin 3))),
      t ∈ H.1 → σ ∈ H.1 → H.1 = ⊤ := by
    intro t ht htH hσH
    have hsiH : σ⁻¹ ∈ H.1 := H.1.inv_mem hσH
    have hall : s01 ∈ H.1 ∧ s02 ∈ H.1 ∧ s12 ∈ H.1 := by
      rcases ht with rfl | rfl | rfl
      · exact ⟨htH, h01_s ▸ H.1.mul_mem htH hσH, h01_si ▸ H.1.mul_mem htH hsiH⟩
      · exact ⟨h02_si ▸ H.1.mul_mem htH hsiH, htH, h02_s ▸ H.1.mul_mem htH hσH⟩
      · exact ⟨h12_s ▸ H.1.mul_mem htH hσH, h12_si ▸ H.1.mul_mem htH hsiH, htH⟩
    rw [Subgroup.eq_top_iff']
    intro f
    rcases perm3_classify f with rfl | rfl | rfl | rfl | rfl | rfl
    · exact H.1.one_mem
    · exact hσH
    · exact hsiH
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2
  obtain ⟨a, haH, ha0⟩ := H.2 0 1
  obtain ⟨b, hbH, hb0⟩ := H.2 0 2
  have ha_cases : a = σ⁻¹ ∨ a = s01 := by
    rcases perm3_classify a with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [σ, s01, s02, s12] <;>
      revert ha0 <;> decide
  have hb_cases : b = σ ∨ b = s02 := by
    rcases perm3_classify b with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [σ, s01, s02, s12] <;>
      revert hb0 <;> decide
  have hσH : σ ∈ H.1 := by
    rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
    · exact hbH
    · simpa using H.1.inv_mem haH
    · exact hbH
    · exact h01_02 ▸ H.1.mul_mem haH hbH
  by_cases hswap : s01 ∈ H.1 ∨ s02 ∈ H.1 ∨ s12 ∈ H.1
  · right
    rcases hswap with h | h | h
    · exact hmem_top_of_swap_sigma s01 (Or.inl rfl) h hσH
    · exact hmem_top_of_swap_sigma s02 (Or.inr (Or.inl rfl)) h hσH
    · exact hmem_top_of_swap_sigma s12 (Or.inr (Or.inr rfl)) h hσH
  · left
    ext f
    constructor
    · intro hfH
      rcases perm3_classify f with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers σ
      · exact Subgroup.inv_mem _ (Subgroup.mem_zpowers σ)
      · exact absurd (Or.inl hfH) hswap
      · exact absurd (Or.inr (Or.inl hfH)) hswap
      · exact absurd (Or.inr (Or.inr hfH)) hswap
    · intro hfZ
      rw [Subgroup.mem_zpowers_iff] at hfZ
      obtain ⟨k, rfl⟩ := hfZ
      exact H.1.zpow_mem hσH k

theorem a_three_eq : a 3 = 2 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  let A3 : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers σ
  have hA3_trans : TransitiveSubgroup 3 A3 := by
    intro x y
    have h0 : ∀ z : Fin 3, ∃ h ∈ A3, h 0 = z := by
      intro z
      fin_cases z
      · exact ⟨1, A3.one_mem, rfl⟩
      · exact ⟨σ⁻¹, A3.inv_mem (Subgroup.mem_zpowers σ), by decide⟩
      · exact ⟨σ, Subgroup.mem_zpowers σ, by decide⟩
    obtain ⟨hx, hxM, hx0⟩ := h0 x
    obtain ⟨hy, hyM, hy0⟩ := h0 y
    refine ⟨hy * hx⁻¹, A3.mul_mem hyM (A3.inv_mem hxM), ?_⟩
    simp [Equiv.Perm.mul_apply, ← hx0, hy0]
  let pA : T 3 := ⟨A3, hA3_trans⟩
  let pT : T 3 := ⟨⊤, top_transitive 3⟩
  have hnot_conj : ¬ conjRel 3 pA pT := by
    rintro ⟨g, hg⟩
    have hswap_in : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.map (MulAut.conj g) A3 := by
      rw [hg]; trivial
    rw [Subgroup.mem_map] at hswap_in
    obtain ⟨x, hxA, hxg⟩ := hswap_in
    have hx_ord : x ^ 3 = 1 := by
      rw [Subgroup.mem_zpowers_iff] at hxA
      obtain ⟨k, rfl⟩ := hxA
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      have hσ3 : σ ^ 3 = 1 := by decide
      rw [hσ3, one_zpow]
    have hswap3 : (Equiv.swap (0 : Fin 3) 1) ^ 3 = 1 := by
      rw [← hxg, ← map_pow, hx_ord, map_one]
    revert hswap3
    decide
  have heq_cases : ∀ q : Quotient (conjSetoid 3),
      q = Quotient.mk (conjSetoid 3) pA ∨ q = Quotient.mk (conjSetoid 3) pT := by
    refine @Quotient.ind _ (conjSetoid 3) _ fun H => ?_
    rcases trans_three_classify H with h1 | h2
    · left; exact congrArg (Quotient.mk (conjSetoid 3)) (Subtype.ext h1)
    · right; exact congrArg (Quotient.mk (conjSetoid 3)) (Subtype.ext h2)
  have hne : Quotient.mk (conjSetoid 3) pA ≠ Quotient.mk (conjSetoid 3) pT :=
    fun h => hnot_conj (@Quotient.exact _ (conjSetoid 3) _ _ h)
  unfold a
  let e : Quotient (conjSetoid 3) ≃ Bool :=
    { toFun := fun q => if q = Quotient.mk (conjSetoid 3) pA then false else true
      invFun := fun b => if b then Quotient.mk (conjSetoid 3) pT else Quotient.mk (conjSetoid 3) pA
      left_inv := fun q => by
        rcases heq_cases q with rfl | rfl <;> simp [hne.symm]
      right_inv := fun b => by
        cases b <;> simp [hne.symm] }
  rw [Fintype.card_congr e, Fintype.card_bool]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a002106.main := by
  rintro ⟨h4, h5⟩ ⟨h7, h11⟩ ⟨h6, h8, h9, h10⟩ h12
  exact ⟨a_one_eq, a_two_eq, a_three_eq, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end OMA.R_oeis_a002106_R1
