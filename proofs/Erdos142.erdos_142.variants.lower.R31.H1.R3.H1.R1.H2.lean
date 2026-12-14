import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H1_R1
import Mathlib
/-! Transfer an extremal progression-free set to a fiber of translated digit sums. -/
open Erdos142 Finset

private lemma af {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, tt⟩
    let f (i : ℕ) := a + i * d
    let T := (range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have zc : T.card = k := by simp [T, card_image_of_injective _ hf]
    have zs : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact tt i (mem_range.1 hi)
    exact hk'.not_ge (hA _ zs ⟨a, d, by simp [zc], hT⟩)
  · intro hno T zs hT
    obtain ⟨a, d, zc, tt⟩ := hT
    have zm (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [tt]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [tt, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.2; simpa using zm 0 (by omega)
      rw [hs] at zc
      exact hk'.ne (by simpa using zc)
    exact (hno ⟨a, d, hd, fun i hi => zs (zm i hi)⟩).elim

private lemma extremalSet {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, empty_subset _, (af hk).2 ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H1_R1.H2 := by
  classical
  intro k n N hk hn hN
  obtain ⟨S, hS, hf, hc⟩ := extremalSet (k := k) (by omega) N
  let D (w : Fin n → Fin k) := ∑ i, (w i).val
  have bound (w : Fin n → Fin k) : D w ≤ N := by
    calc
      D w ≤ ∑ _ : Fin n, k := sum_le_sum fun i _ => (w i).isLt.le
      _ ≤ N := by simpa using hn
  let P := S ×ˢ (univ : Finset (Fin n → Fin k))
  let key (p : ℕ × (Fin n → Fin k)) := p.1 + (N - D p.2)
  have maps : ∀ p ∈ P, key p ∈ Icc 1 (2*N) := by
    intro p hp
    have hx := mem_Icc.mp (hS (mem_product.mp hp).1)
    apply mem_Icc.mpr
    dsimp [key]
    omega
  let b := (r k N : ℝ) / (2*N) * k^n
  have avg : (Icc 1 (2*N)).card • b ≤ (P.card : ℝ) := by
    simp [P, b, hc, nsmul_eq_mul, Fintype.card_pi]
    field_simp
    <;> nlinarith
  obtain ⟨t, _, ht⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to maps
    (nonempty_Icc.mpr (by omega)) avg
  let F := P.filter (fun p => key p = t)
  refine ⟨F.image Prod.snd, ?_, ?_⟩
  · have inj : Set.InjOn Prod.snd (F : Set (ℕ × (Fin n → Fin k))) := by
      rintro ⟨x,w⟩ hx ⟨y,v⟩ hy he
      change w = v at he
      subst v
      have h := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      exact Prod.ext (Nat.add_right_cancel h) rfl
    rwa [card_image_of_injOn inj]
  · intro s hs w hall
    let base := ∑ i ∈ univ \ s, (w i).val
    have digits (a : Fin k) : D (fun i => if i ∈ s then a else w i) =
        base + a.val * s.card := by
      unfold D base
      rw [← sum_sdiff (subset_univ s)]
      simp [Finset.sum_congr rfl (fun i (hi : i ∈ univ \ s) =>
        show (if i ∈ s then a else w i).val = (w i).val by simp [(mem_sdiff.mp hi).2]),
        Finset.sum_congr rfl (fun i (hi : i ∈ s) =>
        show (if i ∈ s then a else w i).val = a.val by simp [hi]), Nat.mul_comm]
    have witness (i : ℕ) (hi : i < k) : ∃ x ∈ S, x + N = t + (base + i*s.card) := by
      let a : Fin k := ⟨i, hi⟩
      obtain ⟨⟨x,v⟩, hp, he⟩ := mem_image.mp (hall a)
      change v = _ at he
      subst v
      obtain ⟨hp, eq⟩ := mem_filter.mp hp
      refine ⟨x, (mem_product.mp hp).1, ?_⟩
      change x + (N - D _) = t at eq
      have le := bound (fun j => if j ∈ s then a else w j)
      rw [digits] at le eq
      change base + i*s.card ≤ N at le
      change x + (N - (base + i*s.card)) = t at eq
      omega
    obtain ⟨z, _, hz⟩ := witness 0 (by omega)
    simp at hz
    apply (af (by omega)).mp hf
    refine ⟨z, s.card, card_pos.mpr hs, ?_⟩
    intro i hi
    obtain ⟨x, hx, he⟩ := witness i hi
    have : z + i*s.card = x := by omega
    exact this.symm ▸ hx
