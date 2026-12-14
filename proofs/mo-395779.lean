import OMAStatements.S_mo_395779
import Mathlib.GroupTheory.Sylow

open OMA.S_mo_395779

theorem OMA.solution : type_of% @OMA.S_mo_395779.main := by
  intro G _ _ p _ P hTI
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (Sylow p G) := Fintype.ofFinite (Sylow p G)
  have hsmul_mem : ∀ (g : G) (x : G), x ∈ ((g • P : Sylow p G) : Subgroup G) ↔
      g⁻¹ * x * g ∈ (P : Subgroup G) := by
    intro g x
    change x ∈ ((g • P : Sylow p G) : Set G) ↔ g⁻¹ * x * g ∈ (P : Subgroup G)
    rw [Sylow.coe_smul, Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ (P : Subgroup G) := hy
      simpa [MulAut.conj_apply, mul_assoc] using hy'
    · intro hx
      refine ⟨g⁻¹ * x * g, hx, ?_⟩
      simp [MulAut.conj_apply, mul_assoc]
  have hnorm_iff : ∀ g : G, g ∈ Subgroup.normalizer (P : Set G) ↔ g • P = P := by
    intro g
    change (∀ x, x ∈ (P : Set G) ↔ g * x * g⁻¹ ∈ (P : Set G)) ↔ g • P = P
    constructor
    · intro h
      ext x
      rw [hsmul_mem]
      have hx := h (g⁻¹ * x * g)
      simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at hx
      rw [← mul_assoc] at hx
      exact hx
    · intro h x
      have hx := congrArg (fun Q : Sylow p G => g * x * g⁻¹ ∈ (Q : Subgroup G)) h
      simp only [hsmul_mem, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at hx
      change x ∈ (P : Subgroup G) ↔ g * x * g⁻¹ ∈ (P : Subgroup G)
      rw [← mul_assoc] at hx
      exact iff_of_eq hx
  have hdisj_sylow : ∀ Q₁ Q₂ : Sylow p G, Q₁ ≠ Q₂ →
      ∀ x : G, x ∈ (Q₁ : Subgroup G) → x ∈ (Q₂ : Subgroup G) → x = 1 := by
    intro Q₁ Q₂ hne x hx1 hx2
    obtain ⟨g₁, rfl⟩ := MulAction.exists_smul_eq G P Q₁
    obtain ⟨g₂, rfl⟩ := MulAction.exists_smul_eq G P Q₂
    let g := g₁⁻¹ * g₂
    have hgn : g ∉ Subgroup.normalizer (P : Set G) := by
      rw [hnorm_iff]
      intro hg
      apply hne
      calc g₁ • P = g₁ • (g • P) := by rw [hg]
        _ = (g₁ * g) • P := (mul_smul g₁ g P).symm
        _ = g₂ • P := by simp [g, mul_assoc]
    have hinf := (hTI g).resolve_left hgn
    have hy1 : g₁⁻¹ * x * g₁ ∈ (P : Subgroup G) := (hsmul_mem g₁ x).mp hx1
    have hy2 : g₁⁻¹ * x * g₁ ∈ (P : Subgroup G).map (MulAut.conj g).toMonoidHom := by
      rw [Subgroup.mem_map]
      refine ⟨g₂⁻¹ * x * g₂, (hsmul_mem g₂ x).mp hx2, ?_⟩
      simp [g, MulAut.conj_apply, mul_assoc]
    have hy : g₁⁻¹ * x * g₁ ∈ (⊥ : Subgroup G) := hinf ▸ Subgroup.mem_inf.mpr ⟨hy1, hy2⟩
    rw [Subgroup.mem_bot] at hy
    calc x = g₁ * (g₁⁻¹ * x * g₁) * g₁⁻¹ := by simp [mul_assoc]
      _ = g₁ * 1 * g₁⁻¹ := by rw [hy]
      _ = 1 := by simp
  let S : Sylow p G → Finset G := fun Q =>
    Finset.univ.filter fun x => x ∈ (Q : Subgroup G) ∧ x ≠ 1
  have hS_card : ∀ Q : Sylow p G, (S Q).card = Nat.card P - 1 := by
    intro Q
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
    have h1 : S (g • P) = (Finset.univ.filter fun x : G => x ∈ ((g • P : Sylow p G) : Subgroup G)).erase 1 := by
      ext x
      simp [S, and_comm]
    rw [h1, Finset.card_erase_of_mem (by simp [Subgroup.one_mem])]
    have hcard_eq : (Finset.univ.filter fun x : G => x ∈ ((g • P : Sylow p G) : Subgroup G)).card =
        Nat.card P := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine Finset.card_bij (fun x _ => (⟨g⁻¹ * x * g, (hsmul_mem g x).mp (by
          simpa using (show x ∈ Finset.univ.filter (fun x : G => x ∈ ((g • P : Sylow p G) : Subgroup G)) from ‹_›))⟩ : P))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro x₁ _ x₂ _ h
        have hv : g⁻¹ * x₁ * g = g⁻¹ * x₂ * g := congrArg Subtype.val h
        have hv1 := mul_right_cancel hv
        exact mul_left_cancel hv1
      · rintro ⟨y, hy⟩ _
        refine ⟨g * y * g⁻¹, ?_, ?_⟩
        · simp [hsmul_mem, mul_assoc, hy]
        · ext; simp [mul_assoc]
    rw [hcard_eq]
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Sylow p G)) : Set (Sylow p G)) S := by
    intro Q₁ _ Q₂ _ hne
    change Disjoint (S Q₁) (S Q₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact hx1.2 (hdisj_sylow Q₁ Q₂ hne x hx1.1 hx2.1)
  have hbiUnion : Finset.univ.biUnion S =
      Finset.univ.filter (fun x : G => x ≠ 1 ∧ ∃ k : ℕ, x ^ (p ^ k) = 1) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    constructor
    · rintro ⟨Q, hxQ, hne⟩
      refine ⟨hne, ?_⟩
      obtain ⟨k, hk⟩ := Q.isPGroup' ⟨x, hxQ⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    · rintro ⟨hne, k, hk⟩
      have hpg : IsPGroup p (Subgroup.zpowers x) := by
        rintro ⟨y, hy⟩
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
        refine ⟨k, Subtype.ext ?_⟩
        change (x ^ m) ^ (p ^ k) = 1
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hk, one_zpow]
      obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
      exact ⟨Q, hQ (Subgroup.mem_zpowers x), hne⟩
  have hlhs : Nat.card {x : G // x ≠ 1 ∧ ∃ k : ℕ, x ^ (p ^ k) = 1} =
      (Finset.univ.filter (fun x : G => x ≠ 1 ∧ ∃ k : ℕ, x ^ (p ^ k) = 1)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hlhs, ← hbiUnion, Finset.card_biUnion (fun Q₁ h1 Q₂ h2 hne => hS_disj h1 h2 hne)]
  simp only [hS_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, Sylow.card_eq_index_normalizer P]
