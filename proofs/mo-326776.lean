import OMAStatements.S_mo_326776
import Mathlib

open scoped Matrix
open OMA.S_mo_326776

theorem OMA.aux_nat (n r S : ℕ) (hr : r < n) :
    (2 * ((2 * S + 1) ^ r) * S + 1) ^ r < ((2 * S + 1) ^ r + 1) ^ n := by
  set H := (2 * S + 1) ^ r with hH
  have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 * H * S + 1 ≤ H * (2 * S + 1) := by nlinarith
  calc (2 * H * S + 1) ^ r ≤ (H * (2 * S + 1)) ^ r := Nat.pow_le_pow_left h1 r
    _ = H ^ r * H := by rw [mul_pow, ← hH]
    _ = H ^ (r + 1) := by rw [pow_succ]
    _ < (H + 1) ^ (r + 1) := Nat.pow_lt_pow_left (by omega) (by omega)
    _ ≤ (H + 1) ^ n := Nat.pow_le_pow_right (by omega) hr

theorem OMA.aux_pigeon (n r : ℕ) (hr : r < n) (B : Fin r → Fin n → ℤ) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧ (∀ i, B i ⬝ᵥ v = 0) ∧
      ∀ j, |v j| ≤ (2 * (entrySum B : ℤ) + 1) ^ r := by
  classical
  set S : ℕ := entrySum B with hS
  set H : ℕ := (2 * S + 1) ^ r with hH
  let s : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (0:ℤ) (H:ℤ))
  let t : Finset (Fin r → ℤ) :=
    Fintype.piFinset (fun _ => Finset.Icc (-((H:ℤ) * S)) ((H:ℤ) * S))
  let f : (Fin n → ℤ) → (Fin r → ℤ) := fun x i => B i ⬝ᵥ x
  have hcard : t.card < s.card := by
    have hs : s.card = (H + 1) ^ n := by
      have : (Finset.Icc (0:ℤ) (H:ℤ)).card = H + 1 := by
        rw [Int.card_Icc]; omega
      simp [s, Fintype.card_piFinset, this]
    have ht : t.card = (2 * H * S + 1) ^ r := by
      have : (Finset.Icc (-((H:ℤ) * S)) ((H:ℤ) * S)).card = 2 * H * S + 1 := by
        rw [Int.card_Icc]
        have h2 : (H:ℤ) * S + 1 - -((H:ℤ) * S) = ((2 * H * S + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [h2, Int.toNat_natCast]
      simp [t, Fintype.card_piFinset, this]
    rw [hs, ht]
    exact OMA.aux_nat n r S hr
  have hbound : ∀ x ∈ s, ∀ i, |B i ⬝ᵥ x| ≤ (H:ℤ) * S := by
    intro x hx i
    have hx' : ∀ j, 0 ≤ x j ∧ x j ≤ H := by
      intro j
      have := Fintype.mem_piFinset.mp hx j
      rwa [Finset.mem_Icc] at this
    calc |B i ⬝ᵥ x| = |∑ j, B i j * x j| := rfl
      _ ≤ ∑ j, |B i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (H:ℤ) * ((B i j).natAbs : ℤ) := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul, Int.natCast_natAbs, mul_comm]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          rw [abs_of_nonneg (hx' j).1]; exact (hx' j).2
      _ = (H:ℤ) * ∑ j, ((B i j).natAbs : ℤ) := by rw [Finset.mul_sum]
      _ ≤ (H:ℤ) * S := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hS]; unfold entrySum
          push_cast
          exact Finset.single_le_sum (f := fun i => ∑ j, |B i j|)
            (fun _ _ => by positivity) (Finset.mem_univ i)
  have hmaps : ∀ x ∈ s, f x ∈ t := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    rw [Finset.mem_Icc]
    exact abs_le.mp (hbound x hx i)
  obtain ⟨x, hx, y, hy, hne, hxy⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  refine ⟨x - y, sub_ne_zero.mpr hne, ?_, ?_⟩
  · intro i
    rw [dotProduct_sub]
    exact sub_eq_zero.mpr (congrFun hxy i)
  · intro j
    have hxj := Fintype.mem_piFinset.mp hx j
    have hyj := Fintype.mem_piFinset.mp hy j
    rw [Finset.mem_Icc] at hxj hyj
    have hHc : ((2 * (S:ℤ) + 1) ^ r) = (H : ℤ) := by rw [hH]; push_cast; ring
    rw [Pi.sub_apply, abs_le, hHc]
    constructor <;> linarith [hxj.1, hxj.2, hyj.1, hyj.2]

theorem OMA.aux_orth (c : ℤ) (hc : c ≠ 0) (v : Fin 2 → ℤ) :
    v ∈ orthogonal (Submodule.span ℤ ({![c, 0]} : Set (Fin 2 → ℤ))) ↔ v 0 = 0 := by
  change (∀ w ∈ Submodule.span ℤ ({![c, 0]} : Set (Fin 2 → ℤ)), w ⬝ᵥ v = 0) ↔ v 0 = 0
  constructor
  · intro h
    have h1 := h ![c, 0] (Submodule.subset_span rfl)
    simp [dotProduct, Fin.sum_univ_two] at h1
    exact h1.resolve_left hc
  · intro h w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp [dotProduct, Fin.sum_univ_two, h]

theorem OMA.solution : type_of% @OMA.S_mo_326776.main := by
  refine ⟨?_, ?_⟩
  · intro n r hr L hL B hB
    obtain ⟨v, hv0, hvB, hvb⟩ := OMA.aux_pigeon n r hr B
    refine ⟨v, ?_, hv0, ?_⟩
    · rw [← hL]
      change ∀ w ∈ orthogonal L, w ⬝ᵥ v = 0
      intro w hw
      rw [← hB] at hw
      induction hw using Submodule.span_induction with
      | mem w hw => obtain ⟨i, rfl⟩ := hw; exact hvB i
      | zero => exact zero_dotProduct v
      | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
      | smul c a _ ha => rw [smul_dotProduct, ha, smul_zero]
    · unfold squaredLength
      calc ∑ j, (v j)^2 ≤ ∑ _j : Fin n, ((2 * (entrySum B : ℤ) + 1) ^ r)^2 := by
            apply Finset.sum_le_sum
            intro j _
            exact sq_le_sq' (abs_le.mp (hvb j)).1 (abs_le.mp (hvb j)).2
        _ = (n:ℤ) * ((2 * (entrySum B : ℤ) + 1) ^ r)^2 := by simp
  · intro C
    have hC : ((C:ℤ) + 1) ≠ 0 := by positivity
    refine ⟨Submodule.span ℤ {![(C:ℤ) + 1, 0]}, ?_, ?_, ?_⟩
    · ext v
      rw [OMA.aux_orth _ hC v]
      unfold horizontalAxis
      rw [OMA.aux_orth 1 one_ne_zero v]
    · intro h
      have hm : ![(C:ℤ) + 1, 0] ∈ Submodule.span ℤ ({![(C:ℤ) + 1, 0]} : Set (Fin 2 → ℤ)) :=
        Submodule.subset_span rfl
      rw [h, Submodule.mem_bot] at hm
      have := congrFun hm 0
      simp at this
      exact hC this
    · intro v hv hv0
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
      have ha : a ≠ 0 := by
        rintro rfl
        simp at hv0
      have ha1 : 1 ≤ |a| := Int.one_le_abs ha
      have ha2 : 1 ≤ a ^ 2 := by nlinarith [sq_abs a]
      unfold squaredLength
      simp [Fin.sum_univ_two]
      have hCn : (0:ℤ) ≤ C := by positivity
      nlinarith [mul_pow a ((C:ℤ) + 1) 2]
