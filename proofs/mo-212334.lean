import OMAStatements.S_mo_212334
import Mathlib

open OMA.S_mo_212334

-- F is the face of the closed cone cut out by H, which is nonnegative on every v c.
theorem OMA.solution : type_of% @OMA.S_mo_212334.main := by
  intro P Q C I V _ _ _ _ _ _ _ π ps v r Z L H K kp E _ _ h0 ho hex hl hK
  dsimp only
  have hc c : v c ∈ closure (effectiveCone v) :=
    subset_closure ⟨1, fun _ => c, fun _ => 1, fun _ => by simp, by simp⟩
  have hn c : 0 ≤ H (v c) := by
    by_cases h : ∃ q, ∀ p ∈ ps c, π p = q
    · rw [h0 c h]
    obtain ⟨d, b, -, hb, he⟩ := ho c h
    rw [he]
    positivity
  have iff c : H (v c) = 0 ↔ ∃ q, ∀ p ∈ ps c, π p = q := ⟨fun _ => by
    by_contra h
    obtain ⟨d, b, hd, hb, e⟩ := ho c h
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    nlinarith, h0 c⟩
  have hs : closure (effectiveCone v) ⊆ {x | 0 ≤ H x} := closure_minimal (by
    rintro _ ⟨n, c, a, ha, rfl⟩
    simp only [Set.mem_ofPred_eq, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (hn _))
    (isClosed_le continuous_const (map_continuous H))
  refine ⟨_, ⟨H, hs, rfl⟩, fun x hx y hy ⟨_, h⟩ => ?_,
    fun c => ⟨fun h => (iff c).1 h.2, fun h => ⟨hc c, (iff c).2 h⟩⟩, fun p ⟨i, hi, hz⟩ => ?_⟩
  · rw [map_add] at h
    have : 0 ≤ H x := hs hx
    have : 0 ≤ H y := hs hy
    refine ⟨⟨hx, ?_⟩, hy, ?_⟩ <;> linarith
  · obtain ⟨c, h⟩ := hex i p hi hz
    obtain ⟨hp, h2, h1, he⟩ := hl i p c h
    have : (2 : ℝ) ≤ r i := Nat.cast_le.mpr hi
    exact ⟨c, hp, h2, ⟨hc c, h0 c ⟨π p, h2⟩⟩, by rw [hK i p c h, h1, he]; linarith⟩
