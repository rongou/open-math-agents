import OMAStatements.S_mo_463592
import Mathlib

-- Problem: mo-463592
-- Upstream: https://mathoverflow.net/questions/463592
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_463592
open OMA.S_mo_463592

theorem pr0 : p2Ray 0 = (1, 0) := rfl
theorem pr1 : p2Ray 1 = (0, 1) := rfl
theorem pr2 : p2Ray 2 = (-1, -1) := rfl

theorem ray_of_neg (r : Fin 3) (χ v : Vec2) (h : pair2 χ (p2Ray r) ≤ -1) :
    raySpace omegaFilt r χ v := by
  simp [raySpace, omegaFilt, h]

theorem ray_pos (r : Fin 3) (χ v : Vec2) (h : 1 ≤ pair2 χ (p2Ray r))
    (hv : raySpace omegaFilt r χ v) : v = (0, 0) := by
  simp only [raySpace, omegaFilt] at hv
  rw [if_neg (by omega), if_neg (by omega)] at hv
  exact hv

theorem ray_zero (r : Fin 3) (χ : Vec2) : raySpace omegaFilt r χ (0, 0) := by
  simp only [raySpace, omegaFilt]
  split_ifs
  all_goals first | trivial | simp [pair2]

theorem ray_neg (r : Fin 3) (χ v : Vec2) (hv : raySpace omegaFilt r χ v) :
    raySpace omegaFilt r χ (-v.1, -v.2) := by
  simp only [raySpace, omegaFilt] at hv ⊢
  split_ifs at hv ⊢
  all_goals first | trivial | (simp only [pair2] at *; linarith) | simp [hv]

theorem filt : IsDecreasingSubgroupFilt (0, 0) add2 (fun x => (-x.1, -x.2)) omegaFilt := by
  intro r
  refine ⟨fun i => ?_, fun i x y hx hy => ?_, fun i x hx => ?_, fun i j hij x hx => ?_⟩
  · simp only [omegaFilt]
    split_ifs
    all_goals first | trivial | simp [pair2]
  · simp only [omegaFilt] at hx hy ⊢
    split_ifs at hx hy ⊢
    all_goals first | trivial | (simp only [pair2, add2] at *; linarith) | simp [hx, hy, add2]
  · simp only [omegaFilt] at hx ⊢
    split_ifs at hx ⊢
    all_goals first | trivial | (simp only [pair2] at *; linarith) | simp [hx]
  · simp only [omegaFilt] at hx ⊢
    split_ifs at hx ⊢
    all_goals first | trivial | omega | exact hx | simp [hx, pair2]

theorem cone0 {V : Type} (F : Fin 3 → Int → V → Prop) (χ : Vec2) (v : V) :
    coneSpace F 0 χ v ↔ raySpace F 0 χ v ∧ raySpace F 1 χ v := Iff.rfl
theorem cone1 {V : Type} (F : Fin 3 → Int → V → Prop) (χ : Vec2) (v : V) :
    coneSpace F 1 χ v ↔ raySpace F 1 χ v ∧ raySpace F 2 χ v := Iff.rfl
theorem cone2 {V : Type} (F : Fin 3 → Int → V → Prop) (χ : Vec2) (v : V) :
    coneSpace F 2 χ v ↔ raySpace F 2 χ v ∧ raySpace F 0 χ v := Iff.rfl

end OMA.Aux_mo_463592

theorem OMA.solution : type_of% @OMA.S_mo_463592.main := by
  open OMA.S_mo_463592 OMA.Aux_mo_463592 in
  have cone : ∀ (k : Fin 3) (v : Vec2), coneSpace omegaFilt k (0, 0) v → v = (0, 0) := by
    intro k v hv
    obtain ⟨a, b⟩ := v
    fin_cases k
    · change raySpace omegaFilt 0 (0, 0) (a, b) ∧ raySpace omegaFilt 1 (0, 0) (a, b) at hv
      simp [raySpace, omegaFilt, pair2, pr0, pr1] at hv
      simp only [Prod.mk.injEq]; omega
    · change raySpace omegaFilt 1 (0, 0) (a, b) ∧ raySpace omegaFilt 2 (0, 0) (a, b) at hv
      simp [raySpace, omegaFilt, pair2, pr1, pr2] at hv
      simp only [Prod.mk.injEq]; omega
    · change raySpace omegaFilt 2 (0, 0) (a, b) ∧ raySpace omegaFilt 0 (0, 0) (a, b) at hv
      simp [raySpace, omegaFilt, pair2, pr2, pr0] at hv
      simp only [Prod.mk.injEq]; omega
  refine ⟨?_, ⟨filt, cone, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro F hF χ c hc
    simp only [inC0, cone0, cone1, cone2] at hc
    obtain ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := hc
    have hsub : ∀ r x y, raySpace F r χ x → raySpace F r χ y → raySpace F r χ (sub2 x y) := by
      intro r x y hx hy
      have := (hF r).2.1 _ x _ hx ((hF r).2.2.1 _ y hy)
      have e : add2 x (-y.1, -y.2) = sub2 x y := by
        simp only [add2, sub2, Prod.mk.injEq]; constructor <;> ring
      rw [e] at this
      exact this
    refine ⟨⟨hsub _ _ _ h1a h0b, hsub _ _ _ h2a h1b, hsub _ _ _ h0a h2b⟩, ?_⟩
    simp only [d1, d0, add2, sub2, Prod.mk.injEq]; constructor <;> ring
  · intro w
    refine ⟨((w.1, 0), (0, 0), (0, w.2)), ?_, ?_⟩
    · simp [inC1, raySpace, omegaFilt, pair2, pr0, pr1, pr2]
    · simp [d1, add2]
  · intro t
    constructor
    · simp [inC1, raySpace, omegaFilt, pair2, pr0, pr1, pr2, omegaH1Gen]
    · simp [d1, add2, omegaH1Gen]
  · rintro ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a0, b0⟩⟩ hy hd
    simp [inC1, raySpace, omegaFilt, pair2, pr0, pr1, pr2] at hy
    simp [d1, add2] at hd
    obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨h4, h5⟩ := hd
    refine ⟨a2, ?_⟩
    simp only [omegaH1Gen, Prod.mk.injEq, true_and]
    omega
  · intro t1 t2 h
    simp only [omegaH1Gen, Prod.mk.injEq] at h
    omega
  · rintro ⟨⟨x0, x1, x2⟩, hc, hd⟩
    simp only [inC0] at hc
    have e0 := cone 0 x0 hc.1
    have e1 := cone 1 x1 hc.2.1
    have e2 := cone 2 x2 hc.2.2
    subst e0 e1 e2
    simp [d0, sub2, omegaH1Gen] at hd
  · rintro ⟨a, b⟩ hχ
    have n0 : pair2 (a, b) (p2Ray 0) = a := by simp [pair2, pr0]
    have n1 : pair2 (a, b) (p2Ray 1) = b := by simp [pair2, pr1]
    have n2 : pair2 (a, b) (p2Ray 2) = -a - b := by simp [pair2, pr2]; ring
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      rcases eq_or_ne a 0 with h | h
      · right; rintro rfl; exact hχ (by rw [h])
      · left; exact h
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x0, x1, x2⟩ hc hd
      simp only [inC0, cone0, cone1, cone2] at hc
      obtain ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := hc
      obtain ⟨p0, q0⟩ := x0
      obtain ⟨p1, q1⟩ := x1
      obtain ⟨p2, q2⟩ := x2
      simp only [d0, sub2, Prod.mk.injEq] at hd
      have e10 : (p1, q1) = (p0, q0) := by simp only [Prod.mk.injEq]; omega
      have e21 : (p2, q2) = (p1, q1) := by simp only [Prod.mk.injEq]; omega
      rw [e10] at h1b e21
      rw [e21, e10]
      have z : (p0, q0) = (0, 0) := by
        by_cases ha : 1 ≤ a
        · exact ray_pos 0 _ _ (by rw [n0]; exact ha) h0a
        by_cases hb : 1 ≤ b
        · exact ray_pos 1 _ _ (by rw [n1]; exact hb) h0b
        by_cases hc : 1 ≤ -a - b
        · exact ray_pos 2 _ _ (by rw [n2]; exact hc) h1b
        exfalso; omega
      rw [z]
    · rintro ⟨⟨p1, q1⟩, ⟨p2, q2⟩, ⟨p0, q0⟩⟩ ⟨hy1, hy2, hy0⟩ hd
      simp only [d1, add2, Prod.mk.injEq] at hd
      by_cases h2 : -a - b ≤ -1
      · have r2 : pair2 (a, b) (p2Ray 2) ≤ -1 := by rw [n2]; exact h2
        refine ⟨((0, 0), (p1, q1), (-p0, -q0)), ?_, ?_⟩
        · simp only [inC0, cone0, cone1, cone2]
          exact ⟨⟨ray_zero _ _, ray_zero _ _⟩, ⟨hy1, ray_of_neg 2 _ _ r2⟩,
            ⟨ray_of_neg 2 _ _ r2, ray_neg 0 _ _ hy0⟩⟩
        · simp only [d0, sub2, Prod.mk.injEq]; omega
      by_cases h0 : a ≤ -1
      · have r0 : pair2 (a, b) (p2Ray 0) ≤ -1 := by rw [n0]; exact h0
        refine ⟨((-p1, -q1), (0, 0), (p2, q2)), ?_, ?_⟩
        · simp only [inC0, cone0, cone1, cone2]
          exact ⟨⟨ray_of_neg 0 _ _ r0, ray_neg 1 _ _ hy1⟩, ⟨ray_zero _ _, ray_zero _ _⟩,
            ⟨hy2, ray_of_neg 0 _ _ r0⟩⟩
        · simp only [d0, sub2, Prod.mk.injEq]; omega
      by_cases h1 : b ≤ -1
      · have r1 : pair2 (a, b) (p2Ray 1) ≤ -1 := by rw [n1]; exact h1
        refine ⟨((p0, q0), (-p2, -q2), (0, 0)), ?_, ?_⟩
        · simp only [inC0, cone0, cone1, cone2]
          exact ⟨⟨hy0, ray_of_neg 1 _ _ r1⟩, ⟨ray_of_neg 1 _ _ r1, ray_neg 2 _ _ hy2⟩,
            ⟨ray_zero _ _, ray_zero _ _⟩⟩
        · simp only [d0, sub2, Prod.mk.injEq]; omega
      exfalso; omega
    · intro w
      by_cases h0 : a ≤ -1
      · have r0 : pair2 (a, b) (p2Ray 0) ≤ -1 := by rw [n0]; exact h0
        refine ⟨((0, 0), (0, 0), w), ⟨ray_zero _ _, ray_zero _ _, ray_of_neg 0 _ _ r0⟩, ?_⟩
        simp [d1, add2]
      by_cases h1 : b ≤ -1
      · have r1 : pair2 (a, b) (p2Ray 1) ≤ -1 := by rw [n1]; exact h1
        refine ⟨(w, (0, 0), (0, 0)), ⟨ray_of_neg 1 _ _ r1, ray_zero _ _, ray_zero _ _⟩, ?_⟩
        simp [d1, add2]
      by_cases h2 : -a - b ≤ -1
      · have r2 : pair2 (a, b) (p2Ray 2) ≤ -1 := by rw [n2]; exact h2
        refine ⟨((0, 0), w, (0, 0)), ⟨ray_zero _ _, ray_of_neg 2 _ _ r2, ray_zero _ _⟩, ?_⟩
        simp [d1, add2]
      exfalso; omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r
      refine ⟨fun i => ?_, fun i x y hx hy => ?_, fun i x hx => ?_, fun i j hij x hx => ?_⟩
      · simp [structFilt]
      · simp only [structFilt] at hx hy ⊢
        split_ifs at hx hy ⊢
        all_goals first | trivial | simp [hx, hy]
      · simp only [structFilt] at hx ⊢
        split_ifs at hx ⊢
        all_goals first | trivial | simp [hx]
      · simp only [structFilt] at hx ⊢
        split_ifs at hx ⊢
        all_goals first | trivial | omega
    · simp [inC0, cone0, cone1, cone2, raySpace, structFilt, pair2]
    · simp [d0]
    · rintro ⟨y1, y2, y0⟩ _ hd
      refine ⟨(0, y1, y1 + y2), ?_, ?_⟩
      · simp [inC0, cone0, cone1, cone2, raySpace, structFilt, pair2]
      · simp only [d1] at hd
        simp only [d0, Prod.mk.injEq]; omega
    · intro w
      exact ⟨(w, 0, 0), by simp [inC1, raySpace, structFilt, pair2], by simp [d1]⟩
    · intro r
      refine ⟨fun i => ?_, fun i x y hx hy => ?_, fun i x hx => ?_, fun i j hij x hx => ?_⟩
      · simp [canonFilt]
      · simp only [canonFilt] at hx hy ⊢
        split_ifs at hx hy ⊢
        all_goals first | trivial | simp [hx, hy]
      · simp only [canonFilt] at hx ⊢
        split_ifs at hx ⊢
        all_goals first | trivial | simp [hx]
      · simp only [canonFilt] at hx ⊢
        split_ifs at hx ⊢
        all_goals first | trivial | omega
    · rintro ⟨x0, x1, x2⟩ hc
      simp [inC0, cone0, cone1, cone2, raySpace, canonFilt, pair2] at hc
      simp [hc]
    · rintro ⟨y1, y2, y0⟩ hy
      simp [inC1, raySpace, canonFilt, pair2] at hy
      simp [hy]
    · rintro ⟨⟨y1, y2, y0⟩, hy, hd⟩
      simp [inC1, raySpace, canonFilt, pair2] at hy
      simp only [d1] at hd
      omega
