import OMAStatements.S_arxiv_2407_09881

open OMA.S_arxiv_2407_09881

namespace OMA.P_arxiv_2407_09881

def pairHom {H : Type} [Group H] (a b : H) (hc : Commute a b) : Multiplicative (ℤ × ℤ) →* H where
  toFun x := a ^ (Multiplicative.toAdd x).1 * b ^ (Multiplicative.toAdd x).2
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc, ((hc.zpow_zpow (Multiplicative.toAdd y).1
      (Multiplicative.toAdd x).2)).eq]

theorem key {H : Type} [Group H] [IsMulTorsionFree H] (χ : H →* Multiplicative ℤ) (a b : H)
    (hab : Commute a b) (ha : χ a ≠ 1) (hb : χ b = 1) (hne : b ≠ 1) :
    Nonempty (Multiplicative (ℤ × ℤ) ≃* ↥(Subgroup.closure {a, b})) := by
  obtain ⟨f, hf⟩ : ∃ f : Multiplicative (ℤ × ℤ) →* H,
      ∀ m n : ℤ, f (Multiplicative.ofAdd (m, n)) = a ^ m * b ^ n :=
    ⟨pairHom a b hab, fun _ _ => rfl⟩
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨⟨m, n⟩, rfl⟩ : ∃ p : ℤ × ℤ, Multiplicative.ofAdd p = x :=
      ⟨Multiplicative.toAdd x, rfl⟩
    rw [hf] at hx
    have h1 : χ (a ^ m * b ^ n) = 1 := by rw [hx, map_one]
    rw [map_mul, map_zpow, map_zpow, hb, one_zpow, mul_one] at h1
    have h2 : Multiplicative.toAdd (χ a ^ m) = 0 := by rw [h1]; rfl
    rw [toAdd_zpow, smul_eq_mul] at h2
    have hk : Multiplicative.toAdd (χ a) ≠ 0 := by
      intro h; apply ha; exact h
    have hm : m = 0 := by
      rcases Int.mul_eq_zero.mp h2 with h | h
      · exact h
      · exact absurd h hk
    subst hm
    rw [zpow_zero, one_mul, IsMulTorsionFree.zpow_eq_one_iff_right hne] at hx
    subst hx
    rfl
  have hrange : f.range = Subgroup.closure {a, b} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨⟨m, n⟩, rfl⟩ : ∃ p : ℤ × ℤ, Multiplicative.ofAdd p = x :=
        ⟨Multiplicative.toAdd x, rfl⟩
      rw [hf]
      exact Subgroup.mul_mem _
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert a {b})) m)
        (Subgroup.zpow_mem _ (Subgroup.subset_closure
          (Set.mem_insert_of_mem a (Set.mem_singleton b))) n)
    · rw [Subgroup.closure_le]
      intro y hy
      rcases hy with rfl | rfl
      · exact ⟨Multiplicative.ofAdd (1, 0), by rw [hf, zpow_one, zpow_zero, mul_one]⟩
      · exact ⟨Multiplicative.ofAdd (0, 1), by rw [hf, zpow_one, zpow_zero, one_mul]⟩
  exact ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)⟩

end OMA.P_arxiv_2407_09881

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_09881.main := by
  intro G H _ _ _ φ χ μ lon hc hμ hlon hne
  have hab : Commute (φ μ) (φ lon) := by
    show φ μ * φ lon = φ lon * φ μ
    rw [← map_mul, ← map_mul, hc.eq]
  rw [MonoidHom.map_closure, Set.image_pair]
  exact OMA.P_arxiv_2407_09881.key χ (φ μ) (φ lon) hab hμ hlon hne
