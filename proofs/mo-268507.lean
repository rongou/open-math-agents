import OMAStatements.S_mo_268507

open OMA.S_mo_268507
open MeasureTheory

namespace OMA.P_mo_268507

lemma lc (a b : ℝ) (v : V) : L a (L b v) = L b (L a v) := by
  apply Subtype.ext
  funext x
  change v.1 (x + a + b) - v.1 (x + a) - (v.1 (x + b) - v.1 x) =
    v.1 (x + b + a) - v.1 (x + b) - (v.1 (x + a) - v.1 x)
  rw [show x + a + b = x + b + a by ring]
  ring

lemma contv (v : V) : Continuous v.1 := v.2.1.continuous

lemma psub (v w z : V) : pairing (v - w) z = pairing v z - pairing w z := by
  change (∫ x in (0 : ℝ)..1, (v.1 x - w.1 x) * z.1 x) =
    (∫ x in (0 : ℝ)..1, v.1 x * z.1 x) - ∫ x in (0 : ℝ)..1, w.1 x * z.1 x
  simp_rw [sub_mul]
  exact intervalIntegral.integral_sub ((contv v).mul (contv z) |>.intervalIntegrable 0 1)
    ((contv w).mul (contv z) |>.intervalIntegrable 0 1)

lemma padd (v w z : V) : pairing v (w + z) = pairing v w + pairing v z := by
  change (∫ x in (0 : ℝ)..1, v.1 x * (w.1 x + z.1 x)) =
    (∫ x in (0 : ℝ)..1, v.1 x * w.1 x) + ∫ x in (0 : ℝ)..1, v.1 x * z.1 x
  simp_rw [mul_add]
  exact intervalIntegral.integral_add ((contv v).mul (contv w) |>.intervalIntegrable 0 1)
    ((contv v).mul (contv z) |>.intervalIntegrable 0 1)

lemma pneg (v w : V) : pairing v (-w) = -pairing v w := by
  change (∫ x in (0 : ℝ)..1, v.1 x * (-w.1 x)) = -(∫ x in (0 : ℝ)..1, v.1 x * w.1 x)
  simp_rw [mul_neg, intervalIntegral.integral_neg]

lemma psum {ι : Type*} (s : Finset ι) (v : V) (w : ι → V) :
    pairing v (∑ i ∈ s, w i) = ∑ i ∈ s, pairing v (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairing, mean]
  | insert i s hi ih => simp [Finset.sum_insert hi, padd, ih]

lemma pshift (a : ℝ) (v w : V) : pairing (shift a v) w = pairing v (shift (-a) w) := by
  let F : ℝ → ℝ := fun x => v.1 x * w.1 (x + -a)
  have hp : Function.Periodic F 1 := by
    intro x
    dsimp [F]
    rw [v.2.2.1 x, show x + 1 + -a = (x + -a) + 1 by ring, w.2.2.1 (x + -a)]
  change (∫ x in (0 : ℝ)..1, v.1 (x + a) * w.1 x) = ∫ x in (0 : ℝ)..1, F x
  calc
    _ = ∫ x in (0 : ℝ)..1, F (x + a) := by simp [F]
    _ = ∫ x in a..a + 1, F x := by rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ)]
    _ = _ := by simpa using hp.intervalIntegral_add_eq a 0

lemma pl (a : ℝ) (v w : V) : pairing (L a v) w = pairing v (L (-a) w) := by
  change pairing (shift a v - v) w = pairing v (shift (-a) w - w)
  rw [psub, pshift]
  simp only [sub_eq_add_neg, padd, pneg]

lemma ml {n : ℕ} (α : Fin n → ℝ) (a : ℝ) (v : V) : M α (L a v) = L a (M α v) := by
  simp only [M, Astar, A, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [lc (α i) a, lc (-α i) a]

lemma ms {n : ℕ} (α : Fin n → ℝ) (v w : V) : M α (v - w) = M α v - M α w := by
  simp [M, Astar, A, map_sub, Finset.sum_sub_distrib]

lemma common {n : ℕ} (α : Fin n → ℝ) (h : Function.Injective (M α)) (v : V)
    (hv : ∀ i, L (α i) v = 0) : v = 0 := by
  apply h
  simp [M, Astar, A, hv]

lemma bclosed {n : ℕ} (α : Fin n → ℝ) (w : Fin n → V) : Closed α (B α w) := by
  intro i j k
  simp only [B, map_sub]
  rw [lc (α i) (α j), lc (α i) (α k), lc (α j) (α k)]
  abel

lemma balt {n : ℕ} (α : Fin n → ℝ) (w : Fin n → V) : Alternating (B α w) := by
  intro i j
  simp only [B]
  abel

lemma res {n : ℕ} (α : Fin n → ℝ) (w : Fin n → V) (i : Fin n) :
    M α (w i) - A α (Astar α w) i = Bstar α (B α w) i := by
  simp only [M, A, Astar, Bstar, B, map_sum, map_sub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [lc (α i) (-α j)]

lemma brange {n : ℕ} (α : Fin n → ℝ) (hm : Function.Bijective (M α)) (z : Fin n → Fin n → V) :
    (∃ w : Fin n → V, B α w = z) ↔ Closed α z := by
  classical
  constructor
  · rintro ⟨w, rfl⟩
    exact bclosed α w
  · intro hz
    have H (i j : Fin n) : M α (z i j) = L (α i) (Bstar α z j) - L (α j) (Bstar α z i) := by
      simp only [M, Astar, A, Bstar, map_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [lc (α i) (-α k), lc (α j) (-α k), ← map_sub]
      congr 1
      calc
        _ = (L (α k) (z i j) - L (α i) (z k j) + L (α j) (z k i)) +
            (L (α i) (z k j) - L (α j) (z k i)) := by abel
        _ = _ := by rw [hz k i j, zero_add]
    choose w hw using fun i => hm.2 (Bstar α z i)
    refine ⟨w, ?_⟩
    funext i j
    apply hm.1
    simp only [B, ms, ml, hw, H]

lemma nzV : ∃ v : V, v ≠ 0 := by
  let f : ℝ → ℝ := fun x => Real.cos (2 * Real.pi * x)
  let c := mean f
  let v : V := ⟨fun x => f x - c, by
    refine ⟨(Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub contDiff_const, ?_, ?_⟩
    · intro x
      change Real.cos (2 * Real.pi * (x + 1)) - c = Real.cos (2 * Real.pi * x) - c
      rw [mul_add, mul_one, Real.cos_add_two_pi]
    · unfold mean
      rw [intervalIntegral.integral_sub (by exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1), intervalIntegral.integral_const]
      simp [c, mean]⟩
  refine ⟨v, ?_⟩
  intro h
  have h0 := congrArg (fun v : V => v.1 0) h
  have h1 := congrArg (fun v : V => v.1 (1/2)) h
  change Real.cos (2 * Real.pi * 0) - c = 0 at h0
  change Real.cos (2 * Real.pi * (1/2)) - c = 0 at h1
  rw [mul_zero, Real.cos_zero] at h0
  rw [show 2 * Real.pi * (1/2) = Real.pi by ring, Real.cos_pi] at h1
  linarith

lemma nonlinear (u : CircleDeg1Liftˣ) (f : CircleDeg1Lift) (a : ℝ)
    (hf : Continuous f) (ha : f.translationNumber = a) :
      (∃ x, displacement (conjugated u f) a x = 0) ∧
      (∀ (c e : ℝ), (∀ x, |displacement (conjugated u f) a x - c| ≤ e) →
        ∀ x, |displacement (conjugated u f) a x| ≤ 2 * e) ∧
      (∀ c e t : ℝ,
        (∀ x, |displacement f a x - (correction u (x + a) - correction u x) - c| ≤ e) →
        (∀ x, |displacement f a (u x) - displacement f a x| ≤ t) →
        (∀ x y, |correction u x - correction u y| ≤ (1 / 4 : ℝ) * |x - y|) →
        ∀ x, |displacement (conjugated u f) a x| ≤ 4 * (e + t)) := by
  let g := conjugated u f
  have hc (p : CircleDeg1Liftˣ) : Continuous (p : CircleDeg1Lift) :=
    (CircleDeg1Lift.continuous_iff_surjective _).2
      (fun x => ⟨(p⁻¹ : CircleDeg1Liftˣ) x, CircleDeg1Lift.units_apply_inv_apply p x⟩)
  have hg : Continuous g := by
    change Continuous (fun x => (u⁻¹ : CircleDeg1Liftˣ) (f (u x)))
    exact (hc u⁻¹).comp (hf.comp (hc u))
  have hga : g.translationNumber = a := (CircleDeg1Lift.translationNumber_conj_eq' u f).trans ha
  obtain ⟨x₀, hx₀⟩ := g.exists_eq_add_translationNumber hg
  have hz : displacement g a x₀ = 0 := by unfold displacement; rw [hx₀, hga]; ring
  refine ⟨⟨x₀, hz⟩, ?_, ?_⟩
  · intro c e h x
    have he := h x₀
    change |displacement g a x₀ - c| ≤ e at he
    rw [hz, zero_sub, abs_neg] at he
    calc
      _ ≤ |displacement g a x - c| + |c| := by
        simpa only [sub_add_cancel] using abs_add_le (displacement g a x - c) c
      _ ≤ _ := by linarith [h x]
  · intro c e t h₁ h₂ h₃
    have h (x : ℝ) :
        |displacement g a x - c| ≤ e + t + (1/4 : ℝ) * |displacement g a x| := by
      have hh : (u : CircleDeg1Lift) (g x) = f (u x) := by
        change (u : CircleDeg1Lift) ((u⁻¹ : CircleDeg1Liftˣ) (f (u x))) = f (u x)
        exact CircleDeg1Lift.units_apply_inv_apply u _
      have hd : g x = x + a + displacement g a x := by unfold displacement; ring
      have hrel : displacement g a x - c =
          (displacement f a x - (correction u (x + a) - correction u x) - c) +
          (displacement f a (u x) - displacement f a x) -
          (correction u (g x) - correction u (x+a)) := by
        unfold displacement correction
        rw [hh]
        ring
      have ht := h₃ (g x) (x+a)
      rw [show g x - (x+a) = displacement g a x by linarith [hd]] at ht
      rw [hrel]
      calc
        _ ≤ |(displacement f a x - (correction u (x + a) - correction u x) - c) +
          (displacement f a (u x) - displacement f a x)| +
          |correction u (g x) - correction u (x+a)| := abs_sub _ _
        _ ≤ _ := by
          have ht' := abs_add_le (displacement f a x - (correction u (x + a) - correction u x) - c)
            (displacement f a (u x) - displacement f a x)
          linarith [ht', h₁ x, h₂ x]
    have h0 := h x₀
    rw [hz, zero_sub, abs_neg, abs_zero, mul_zero, add_zero] at h0
    intro x
    have hnon := abs_nonneg (displacement g a x)
    have htri : |displacement g a x| ≤ |displacement g a x - c| + |c| := by
      simpa only [sub_add_cancel] using abs_add_le (displacement g a x - c) c
    change |displacement g a x| ≤ _
    linarith [h x]

end OMA.P_mo_268507

open OMA.P_mo_268507

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_268507.main := by
  classical
  refine ⟨?_, ?_, ?_, nonlinear⟩
  · intro n α v w
    simp [A, Astar, pl, psum]
  · intro n α w z hz
    simp only [B, Bstar, psub, pl, psum, Finset.sum_sub_distrib]
    have hswap : (∑ i, ∑ j, pairing (w i) (L (-α j) (z i j))) =
        -(∑ j, ∑ i, pairing (w j) (L (-α i) (z i j))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hz i j, map_neg, pneg]
    rw [hswap, Finset.sum_comm (f := fun i j => pairing (w j) (L (-α i) (z i j)))]
    ring
  · intro n α hm
    refine ⟨?_, ?_, ?_, balt α, ?_, ?_⟩
    · intro v w hv
      apply hm.1
      unfold M
      rw [hv]
    · intro g
      constructor
      · rintro ⟨v, rfl⟩
        funext i j
        change L (α i) (L (α j) v) - L (α j) (L (α i) v) = 0
        rw [lc, sub_self]
      · intro hg
        obtain ⟨v, hv⟩ := hm.2 (Astar α g)
        refine ⟨v, ?_⟩
        funext i
        apply hm.1
        change M α (L (α i) v) = M α (g i)
        rw [ml, hv]
        simp only [Astar, M, A, map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [lc (α i) (-α j)]
        congr 1
        exact sub_eq_zero.mp (congrFun (congrFun hg i) j)
    · intro g w hw i
      rw [← hw i, res]
    · exact brange α hm
    · constructor
      · intro hs
        by_contra! hn
        obtain ⟨v, hv⟩ := nzV
        apply hv
        apply common α hm.1
        intro k
        let i : Fin n := ⟨if k.val = 0 then 1 else 0, by split <;> omega⟩
        let j : Fin n := ⟨if k.val = 2 then 1 else 2, by split <;> omega⟩
        have hik : i ≠ k := by intro h; have := congrArg Fin.val h; dsimp [i] at this; split at this <;> omega
        have hjk : j ≠ k := by intro h; have := congrArg Fin.val h; dsimp [j] at this; split at this <;> omega
        have hij : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [i,j] at this; split at this <;> split at this <;> omega
        let z : Fin n → Fin n → V := fun p q => if p = i ∧ q = j then v else if p = j ∧ q = i then -v else 0
        have hza : Alternating z := by
          intro p q
          by_cases h : p = i ∧ q = j
          · rcases h with ⟨rfl,rfl⟩
            simp [z, hij, Ne.symm hij]
          · by_cases h' : p = j ∧ q = i
            · rcases h' with ⟨rfl,rfl⟩
              simp [z, hij, Ne.symm hij]
            · have h₁ : ¬ (q = i ∧ p = j) := fun h₁ => h' ⟨h₁.2,h₁.1⟩
              have h₂ : ¬ (q = j ∧ p = i) := fun h₂ => h ⟨h₂.2,h₂.1⟩
              simp [z, h, h', h₁, h₂]
        obtain ⟨w, hw⟩ := hs z hza
        have hh := bclosed α w
        rw [hw] at hh
        simpa [z, hik, hjk, hij, Ne.symm hik, Ne.symm hjk, Ne.symm hij] using hh k i j
      · intro hn z hz
        have hzz (i : Fin n) : z i i = 0 := by
          have h := hz i i
          have hh : (2 : ℝ) • z i i = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact h
          exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
        have hc : Closed α z := by
          intro i j k
          have hh : i = j ∨ i = k ∨ j = k := by
            by_contra! H
            have h₁ : i.val ≠ j.val := by simpa [Fin.ext_iff] using H.1
            have h₂ : i.val ≠ k.val := by simpa [Fin.ext_iff] using H.2.1
            have h₃ : j.val ≠ k.val := by simpa [Fin.ext_iff] using H.2.2
            omega
          rcases hh with rfl | rfl | rfl
          · simp [hzz]
          · rw [hz i j, hzz, map_neg, map_zero]
            abel
          · simp [hzz]
        exact (brange α hm z).mpr hc
