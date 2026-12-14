import OMAStatements.S_mo_375366
import Mathlib
-- Credit: @pankajarm

namespace OMA.X375366

open OMA.S_mo_375366

theorem sum_ind (r : ℕ) (i0 : Fin r) (b : Fin r → ℤ) :
    ∑ i, (if i = i0 then (1 : ℤ) else 0) * b i = b i0 := by
  simp [ite_mul]

theorem nef_aux (r : ℕ) (hr8 : r ≤ 8) (i0 : Fin r) (a : ℤ) (b : Fin r → ℤ)
    (h1 : a * a - ∑ i, b i * b i = -1) (h2 : 3 * a - ∑ i, (1 : ℤ) * b i = 1) :
    b i0 ≤ a := by
  set c : Fin r → ℤ := fun i => if i = i0 then 0 else 1 with hc
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => b i * c i) c
  have e1 : ∑ i, b i * c i * c i = ∑ i, b i - b i0 := by
    have : ∀ i, b i * c i * c i = b i - (if i = i0 then 1 else 0) * b i := by
      intro i; simp only [hc]; split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, sum_ind]
  have e2 : ∑ i, (b i * c i) ^ 2 = ∑ i, b i * b i - b i0 * b i0 := by
    have : ∀ i, (b i * c i) ^ 2 = b i * b i - (if i = i0 then 1 else 0) * (b i * b i) := by
      intro i; simp only [hc]; split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib]
    rw [sum_ind r i0 (fun i => b i * b i)]
  have e3 : ∑ i, c i ^ 2 = (r : ℤ) - 1 := by
    have : ∀ i, c i ^ 2 = 1 - (if i = i0 then 1 else 0) * 1 := by
      intro i; simp only [hc]; split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib]
    rw [sum_ind r i0 (fun _ => 1)]
    simp
  rw [e1, e2, e3] at cs
  simp only [one_mul] at h2
  set S1 := ∑ i, b i
  set S2 := ∑ i, b i * b i
  have hq : 0 ≤ S2 - b i0 * b i0 := by
    rw [← e2]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hr : (r : ℤ) ≤ 8 := by exact_mod_cast hr8
  have hr0 : (1 : ℤ) ≤ r := by
    have := i0.pos; exact_mod_cast this
  have cs7 : (S1 - b i0) ^ 2 ≤ (S2 - b i0 * b i0) * 7 := by
    nlinarith
  by_contra hcon
  push Not at hcon
  set x := b i0
  have hS1 : S1 - x = 3 * a - 1 - x := by linarith
  have hS2 : S2 - x * x = a * a + 1 - x * x := by linarith
  rw [hS1, hS2] at cs7
  obtain ⟨t, ht, hx⟩ : ∃ t : ℤ, 0 ≤ t ∧ x = a + 1 + t := ⟨x - a - 1, by linarith, by ring⟩
  rw [hx] at cs7
  nlinarith [sq_nonneg (4 * a + 3 + 5 * t), sq_nonneg t]

theorem part1 : ∀ S : DelPezzoSurface,
      inter S (antiCan S) (antiCan S) = delPezzoDeg S ∧
      (∀ D : Pic S, 2 ∣ k3Inter S D D) ∧
      (∀ D : Pic S, antiCanDiv S ∣ inter S (antiCan S) D) ∧
      (∃ D : Pic S, inter S (antiCan S) D = antiCanDiv S) := by
  intro S
  rcases S with _ | _ | ⟨r, hr1, hr8⟩
  · refine ⟨rfl, fun D => ⟨D * D, rfl⟩, fun D => ⟨D, rfl⟩, ⟨1, rfl⟩⟩
  · refine ⟨rfl, fun D => ⟨inter _ D D, rfl⟩, ?_, ⟨(1, 0), rfl⟩⟩
    rintro ⟨a, b⟩
    exact ⟨b + a, by show 2 * b + 2 * a = 2 * (b + a); ring⟩
  · refine ⟨?_, fun D => ⟨inter _ D D, rfl⟩, fun D => one_dvd _, ?_⟩
    · show 3 * 3 - ∑ i : Fin r, (1 : ℤ) * 1 = 9 - (r : ℤ)
      simp
    · refine ⟨(1, fun i => if i = ⟨0, by omega⟩ then 2 else 0), ?_⟩
      show 3 * 1 - ∑ i : Fin r, (1 : ℤ) * (if i = ⟨0, by omega⟩ then 2 else 0) = 1
      simp

theorem part2 : ((∀ D : Pic .P2, 3 ∣ inter .P2 (antiCan .P2) D) ∧
     (¬ ∃ D : Pic .P2, inter .P2 (antiCan .P2) D = 4) ∧
     (∀ D : Pic .P2, inter .P2 D D = 0 → D = picZero .P2)) := by
  refine ⟨fun D => ⟨D, rfl⟩, ?_, ?_⟩
  · rintro ⟨D, hD⟩
    change (3 : ℤ) * D = 4 at hD
    omega
  · intro D hD
    change D * D = 0 at hD
    exact mul_self_eq_zero.mp hD

theorem part3 : ∀ S : DelPezzoSurface,
      (S ≠ .P2 ↔ antiCanDiv S ∣ 4) ∧
      (S ≠ .P2 ↔ ∃ D : Pic S, inter S (antiCan S) D = 4) ∧
      (S ≠ .P2 ↔
        ∃ F : Pic S,
          F ≠ picZero S ∧
          inter S F F = 0 ∧
          inter S (antiCan S) F = 2 ∧
          k3Inter S F F = 0 ∧
          k3Inter S (antiCan S) F = 4 ∧
          (∀ L : Pic S,
            inter S L L = -1 → inter S (antiCan S) L = 1 → 0 ≤ inter S F L)) := by
  intro S
  rcases S with _ | _ | ⟨r, hr1, hr8⟩
  · refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h; exact absurd rfl h
      · intro h; exfalso; change (3 : ℤ) ∣ 4 at h; omega
    · constructor
      · intro h; exact absurd rfl h
      · rintro ⟨D, hD⟩; exfalso; change (3 : ℤ) * D = 4 at hD; omega
    · constructor
      · intro h; exact absurd rfl h
      · rintro ⟨F, hF, hFF, -⟩
        exfalso
        change F * F = 0 at hFF
        exact hF (mul_self_eq_zero.mp hFF)
  · have hne : DelPezzoSurface.P1xP1 ≠ DelPezzoSurface.P2 := by simp
    refine ⟨iff_of_true hne ⟨2, rfl⟩, iff_of_true hne ⟨(1, 1), rfl⟩, iff_of_true hne ?_⟩
    refine ⟨(1, 0), ?_, rfl, rfl, rfl, rfl, ?_⟩
    · intro h
      have := congrArg Prod.fst h
      simp [picZero] at this
    · rintro ⟨a, b⟩ hL -
      exfalso
      change a * b + b * a = -1 at hL
      have : 2 * (a * b) = -1 := by linarith
      generalize a * b = t at this
      omega
  · have hne : DelPezzoSurface.Bl r hr1 hr8 ≠ DelPezzoSurface.P2 := by simp
    set i0 : Fin r := ⟨0, by omega⟩
    refine ⟨iff_of_true hne (one_dvd _), iff_of_true hne ?_, iff_of_true hne ?_⟩
    · refine ⟨(2, fun i => if i = i0 then 2 else 0), ?_⟩
      show 3 * 2 - ∑ i : Fin r, (1 : ℤ) * (if i = i0 then 2 else 0) = 4
      simp
    · have hFF : inter (.Bl r hr1 hr8) (1, fun i => if i = i0 then 1 else 0)
          (1, fun i => if i = i0 then 1 else 0) = 0 := by
        show 1 * 1 - ∑ i : Fin r, (if i = i0 then (1 : ℤ) else 0) *
          (if i = i0 then 1 else 0) = 0
        simp
      have hKF : inter (.Bl r hr1 hr8) (antiCan _) (1, fun i => if i = i0 then 1 else 0) = 2 := by
        show 3 * 1 - ∑ i : Fin r, (1 : ℤ) * (if i = i0 then 1 else 0) = 2
        simp
      refine ⟨(1, fun i => if i = i0 then 1 else 0), ?_, hFF, hKF, ?_, ?_, ?_⟩
      · intro h
        have := congrArg Prod.fst h
        simp [picZero] at this
      · unfold k3Inter; rw [hFF]; rfl
      · unfold k3Inter; rw [hKF]; rfl
      · rintro ⟨a, b⟩ hL hK
        change a * a - ∑ i, b i * b i = -1 at hL
        change 3 * a - ∑ i, (1 : ℤ) * b i = 1 at hK
        show 0 ≤ 1 * a - ∑ i, (if i = i0 then (1 : ℤ) else 0) * b i
        rw [sum_ind]
        have := nef_aux r hr8 i0 a b hL hK
        linarith

end OMA.X375366

theorem OMA.solution : type_of% @OMA.S_mo_375366.main :=
  ⟨OMA.X375366.part1, OMA.X375366.part2, OMA.X375366.part3⟩
