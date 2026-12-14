import OMAStatements.S_mo_496615
import Mathlib
-- Credit: @pankajarm

namespace OMA.X174w6B

open OMA.S_mo_496615

theorem vp0 (t : ℝ) (X : ℝ → ℝ) : vertPert t X 0 = X := by
  funext s; by_cases h : s = t
  · subst h; simp [vertPert]
  · simp [vertPert, h]

theorem p1a (f g : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (X : ℝ → ℝ)
    (hf : DifferentiableAt ℝ (fun h => f t (vertPert t X h)) 0)
    (hg : DifferentiableAt ℝ (fun h => g t (vertPert t X h)) 0) :
    dupireDx (prodFunc f g) t X = dupireDx f t X * g t X + f t X * dupireDx g t X := by
  unfold dupireDx prodFunc
  rw [deriv_fun_mul hf hg]
  simp only [vp0]

theorem p1b (f g : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (X : ℝ → ℝ)
    (hf2 : ∀ h, DifferentiableAt ℝ (fun u => f t (vertPert t (vertPert t X h) u)) 0)
    (hg2 : ∀ h, DifferentiableAt ℝ (fun u => g t (vertPert t (vertPert t X h) u)) 0)
    (hf : DifferentiableAt ℝ (fun h => f t (vertPert t X h)) 0)
    (hg : DifferentiableAt ℝ (fun h => g t (vertPert t X h)) 0)
    (hdf : DifferentiableAt ℝ (fun h => dupireDx f t (vertPert t X h)) 0)
    (hdg : DifferentiableAt ℝ (fun h => dupireDx g t (vertPert t X h)) 0) :
    dupireDxx (prodFunc f g) t X =
      dupireDxx f t X * g t X + 2 * (dupireDx f t X * dupireDx g t X) +
        f t X * dupireDxx g t X := by
  unfold dupireDxx
  have e : (fun h => dupireDx (prodFunc f g) t (vertPert t X h)) =
      fun h => dupireDx f t (vertPert t X h) * g t (vertPert t X h) +
        f t (vertPert t X h) * dupireDx g t (vertPert t X h) := by
    funext h; exact p1a f g t _ (hf2 h) (hg2 h)
  rw [e, ((hdf.hasDerivAt.fun_mul hg.hasDerivAt).fun_add (hf.hasDerivAt.fun_mul hdg.hasDerivAt)).deriv]
  simp only [vp0]
  have h1 : deriv (fun h => g t (vertPert t X h)) 0 = dupireDx g t X := rfl
  have h2 : deriv (fun h => f t (vertPert t X h)) 0 = dupireDx f t X := rfl
  rw [h1, h2]; ring

theorem hext (f : ℝ → (ℝ → ℝ) → ℝ) (hfa : IsContNonAnticipative f) (t : ℝ) (X : ℝ → ℝ) :
    f t (horizExt t X) = f t X :=
  hfa t _ _ (fun s hs => by simp [horizExt, hs])

theorem p1c (f g : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (X : ℝ → ℝ)
    (hfa : IsContNonAnticipative f) (hga : IsContNonAnticipative g)
    (hf : DifferentiableWithinAt ℝ (fun δ => f (t + δ) (horizExt t X)) (Set.Ioi 0) 0)
    (hg : DifferentiableWithinAt ℝ (fun δ => g (t + δ) (horizExt t X)) (Set.Ioi 0) 0) :
    dupireDt (prodFunc f g) t X = dupireDt f t X * g t X + f t X * dupireDt g t X := by
  unfold dupireDt prodFunc
  rw [derivWithin_fun_mul hf hg]
  simp only [add_zero, hext f hfa, hext g hga]

theorem p2a (φ : ℝ → ℝ → ℝ) (t : ℝ) (X : ℝ → ℝ) :
    dupireDx (stateFunc φ) t X = deriv (fun x => φ t x) (X t) ∧
    dupireDxx (stateFunc φ) t X = deriv (fun x => deriv (fun y => φ t y) x) (X t) ∧
    (∀ d : ℝ, HasDerivAt (fun s => φ s (X t)) d t → dupireDt (stateFunc φ) t X = d) := by
  have hx : ∀ Y : ℝ → ℝ, dupireDx (stateFunc φ) t Y = deriv (fun x => φ t x) (Y t) := by
    intro Y
    unfold dupireDx stateFunc
    simp only [vertPert, if_true]
    rw [deriv_comp_const_add]; simp
  refine ⟨hx X, ?_, ?_⟩
  · unfold dupireDxx
    simp only [hx]
    simp only [vertPert, if_true]
    rw [deriv_comp_const_add (f := fun x => deriv (fun y => φ t y) x)]; simp
  · intro d hd
    unfold dupireDt stateFunc
    have h1 : HasDerivAt (fun δ => φ (t + δ) (X t)) d 0 := by
      have hd' : HasDerivAt (fun s => φ s (X t)) d (t + 0) := by simpa using hd
      have := hd'.comp_const_add t 0
      simpa using this
    have h2 : HasDerivWithinAt (fun δ => φ (t + δ) (horizExt t X (t + δ))) d (Set.Ioi 0) 0 := by
      apply h1.hasDerivWithinAt.congr
      · intro δ hδ
        simp only [Set.mem_Ioi] at hδ
        have : ¬ (t + δ ≤ t) := by linarith
        simp [horizExt, this]
      · simp [horizExt]
    exact h2.derivWithin (uniqueDiffWithinAt_Ioi 0)

theorem p2b (a t : ℝ) (X : ℝ → ℝ) (d : ℝ) (ha : 0 < a) (hd : HasDerivAt X d (t - a)) :
    dupireDx (delayFunc a) t X = 0 ∧ dupireDxx (delayFunc a) t X = 0 ∧
      dupireDt (delayFunc a) t X = d := by
  have hne : t - a ≠ t := by linarith
  have hx : ∀ Y : ℝ → ℝ, dupireDx (delayFunc a) t Y = 0 := by
    intro Y
    unfold dupireDx delayFunc
    simp [vertPert, hne]
  refine ⟨hx X, ?_, ?_⟩
  · unfold dupireDxx; simp [hx]
  · unfold dupireDt delayFunc
    have h1 : HasDerivAt (fun δ => X (t + δ - a)) d 0 := by
      have hd' : HasDerivAt X d (t - a + 0) := by simpa using hd
      have := hd'.comp_const_add (t - a) 0
      simpa [add_sub_right_comm, add_comm, add_left_comm, sub_eq_add_neg, add_assoc] using this
    have h3 : HasDerivAt (fun δ => horizExt t X (t + δ - a)) d 0 := by
      apply h1.congr_of_eventuallyEq
      have : ∀ᶠ δ in nhds (0:ℝ), δ < a := eventually_lt_nhds ha
      filter_upwards [this] with δ hδ
      have : t + δ - a ≤ t := by linarith
      simp [horizExt, this]
    exact h3.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)


theorem rw_prefix (h : ℝ) (ω ω' : ℕ → Bool) (k : ℕ) (hω : ∀ i < k, ω i = ω' i) :
    ∀ j, j ≤ k → rwVal h ω j = rwVal h ω' j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    simp only [rwVal]
    rw [ih (by omega), hω j (by omega)]

theorem dStep_eq (h : ℝ) (ω ω' : ℕ → Bool) (k : ℕ) (hω : ∀ i < k, ω i = ω' i) (δ : ℝ) :
    dStepExt k (rwVal h ω) δ = dStepExt k (rwVal h ω') δ := by
  funext j
  unfold dStepExt
  split_ifs with hj
  · exact rw_prefix h ω ω' k hω j hj
  · rw [rw_prefix h ω ω' k hω k le_rfl]

theorem dHoriz_eq (h : ℝ) (ω ω' : ℕ → Bool) (k : ℕ) (hω : ∀ i < k, ω i = ω' i) :
    dHorizExt k (rwVal h ω) = dHorizExt k (rwVal h ω') := by
  funext j
  unfold dHorizExt
  split_ifs with hj
  · exact rw_prefix h ω ω' k hω j hj
  · exact rw_prefix h ω ω' k hω k le_rfl

theorem step (h : ℝ) (F : ℕ → (ℕ → ℝ) → ℝ) (hF : IsNonAnticipative F) (ω : ℕ → Bool) (k : ℕ) :
    F (k + 1) (rwVal h ω) = F (k + 1) (dStepExt k (rwVal h ω) (rwInc h ω k)) := by
  apply hF
  intro j hj
  unfold dStepExt
  split_ifs with h1
  · rfl
  · have : j = k + 1 := by omega
    subst this
    rfl

theorem stepT (h : ℝ) (F : ℕ → (ℕ → ℝ) → ℝ) (hF : IsNonAnticipative F) (ω : ℕ → Bool) (k : ℕ)
    (hb : ω k = true) : F (k + 1) (rwVal h ω) = F (k + 1) (dStepExt k (rwVal h ω) h) := by
  rw [step h F hF ω k]; simp [rwInc, hb]

theorem stepF (h : ℝ) (F : ℕ → (ℕ → ℝ) → ℝ) (hF : IsNonAnticipative F) (ω : ℕ → Bool) (k : ℕ)
    (hb : ω k = false) : F (k + 1) (rwVal h ω) = F (k + 1) (dStepExt k (rwVal h ω) (-h)) := by
  rw [step h F hF ω k]; simp [rwInc, hb]

theorem mart (N : ℕ) (h : ℝ) (G : ℕ → (ℕ → Bool) → ℝ)
    (hG : ∀ k ω ω', (∀ i < k, ω i = ω' i) → G k ω = G k ω') :
    ∑ m ∈ Finset.range (2 ^ N), ∑ k ∈ Finset.range N,
      G k (Nat.testBit m) * rwInc h (Nat.testBit m) k = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finset.mem_range] at hk
  have tb : ∀ m i, Nat.testBit (m ^^^ 2 ^ k) i = (Nat.testBit m i ^^ decide (k = i)) := by
    intro m i; rw [Nat.testBit_xor, Nat.testBit_two_pow]
  refine Finset.sum_involution (fun m _ => m ^^^ 2 ^ k) ?_ ?_ ?_ ?_
  · intro m _
    have hpre : ∀ i < k, Nat.testBit m i = Nat.testBit (m ^^^ 2 ^ k) i := by
      intro i hi
      rw [tb]
      have : ¬ k = i := by omega
      simp [this]
    rw [hG k _ _ hpre]
    have hk' : Nat.testBit (m ^^^ 2 ^ k) k = !Nat.testBit m k := by
      rw [tb]; simp
    unfold rwInc
    rw [hk']
    cases Nat.testBit m k <;> simp
  · intro m _ _ heq
    have := congrArg (fun n => Nat.testBit n k) heq
    simp only [tb] at this
    cases hb : Nat.testBit m k <;> simp [hb] at this
  · intro m hm
    rw [Finset.mem_range] at hm ⊢
    exact Nat.xor_lt_two_pow hm (Nat.pow_lt_pow_right (by norm_num) hk)
  · intro m _
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem p3 (N : ℕ) (h : ℝ) (F : ℕ → (ℕ → ℝ) → ℝ) (hh : h ≠ 0) (hF : IsNonAnticipative F) :
    (∀ ω : ℕ → Bool,
        F N (rwVal h ω) - F 0 (rwVal h ω) =
          (∑ k ∈ Finset.range N, dDupireDx h F k (rwVal h ω) * rwInc h ω k) +
          (∑ k ∈ Finset.range N, dDupireDt h F k (rwVal h ω) * h ^ 2) +
          (1 / 2) * (∑ k ∈ Finset.range N, dDupireDxx h F k (rwVal h ω) * h ^ 2)) ∧
      rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, dDupireDx h F k (rwVal h ω) * rwInc h ω k) = 0 := by
  constructor
  · intro ω
    rw [← Finset.sum_range_sub (fun k => F k (rwVal h ω)), Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold dDupireDx dDupireDt dDupireDxx
    cases hb : ω k
    · rw [stepF h F hF ω k hb]; simp only [rwInc, hb, if_true, if_false, Bool.false_eq_true]; field_simp; ring
    · rw [stepT h F hF ω k hb]; simp only [rwInc, hb, if_true, if_false, Bool.false_eq_true]; field_simp; ring
  · exact mart N h (fun k ω => dDupireDx h F k (rwVal h ω))
      (fun k ω ω' hω => by simp only [dDupireDx, dStep_eq h ω ω' k hω])

theorem p4a (N : ℕ) (h : ℝ) (f : ℕ → (ℕ → ℝ) → ℝ) (hh : h ≠ 0) (hf : IsNonAnticipative f)
    (ω : ℕ → Bool) :
    dBackwardIto N h f ω =
      dForwardIto N h f ω +
      (∑ k ∈ Finset.range N, dDupireDx h f k (rwVal h ω) * h ^ 2) +
      (1 / 2) * (∑ k ∈ Finset.range N, dDupireDxx h f k (rwVal h ω) * h ^ 2 * rwInc h ω k) := by
  unfold dBackwardIto dForwardIto
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold dDupireDx dDupireDxx
  cases hb : ω k
  · rw [stepF h f hf ω k hb]; simp only [rwInc, hb, if_false, Bool.false_eq_true]; field_simp; ring
  · rw [stepT h f hf ω k hb]; simp only [rwInc, hb, if_true]; field_simp; ring

theorem p4b (N : ℕ) (h : ℝ) (f : ℕ → (ℕ → ℝ) → ℝ) (hh : h ≠ 0) (hf : IsNonAnticipative f) :
    rwExpectSum N (fun ω => dBackwardIto N h f ω) =
      rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, dDupireDx h f k (rwVal h ω) * h ^ 2) := by
  unfold rwExpectSum
  rw [Finset.sum_congr rfl (fun m _ => p4a N h f hh hf (Nat.testBit m)),
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ m ∈ Finset.range (2 ^ N), dForwardIto N h f (Nat.testBit m) = 0 :=
    mart N h (fun k ω => f (k + 1) (dHorizExt k (rwVal h ω)))
      (fun k ω ω' hω => by simp only [dHoriz_eq h ω ω' k hω])
  have h2 : ∑ m ∈ Finset.range (2 ^ N), ∑ k ∈ Finset.range N,
      dDupireDxx h f k (rwVal h (Nat.testBit m)) * h ^ 2 * rwInc h (Nat.testBit m) k = 0 :=
    mart N h (fun k ω => dDupireDxx h f k (rwVal h ω) * h ^ 2)
      (fun k ω ω' hω => by simp only [dDupireDxx, dHoriz_eq h ω ω' k hω, dStep_eq h ω ω' k hω])
  rw [h1, h2]; ring

theorem dProd_na (f g : ℕ → (ℕ → ℝ) → ℝ) (hf : IsNonAnticipative f) (hg : IsNonAnticipative g) :
    IsNonAnticipative (dProd f g) := by
  intro k x y hxy
  simp only [dProd, hf k x y hxy, hg k x y hxy]

theorem p4 (N : ℕ) (h : ℝ) (f g : ℕ → (ℕ → ℝ) → ℝ) (hh : h ≠ 0)
    (hf : IsNonAnticipative f) (hg : IsNonAnticipative g) :
      (∀ ω : ℕ → Bool,
        dBackwardIto N h f ω =
          dForwardIto N h f ω +
          (∑ k ∈ Finset.range N, dDupireDx h f k (rwVal h ω) * h ^ 2) +
          (1 / 2) * (∑ k ∈ Finset.range N, dDupireDxx h f k (rwVal h ω) * h ^ 2 * rwInc h ω k)) ∧
      rwExpectSum N (fun ω => dBackwardIto N h f ω) =
        rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, dDupireDx h f k (rwVal h ω) * h ^ 2) ∧
      rwExpectSum N (fun ω =>
          ∑ k ∈ Finset.range N, dDupireDx h f k (rwVal h ω) * dVertAvg h g k (rwVal h ω) * h ^ 2) =
        rwExpectSum N (fun ω => dBackwardIto N h (dProd f g) ω) -
        rwExpectSum N (fun ω =>
          ∑ k ∈ Finset.range N, dVertAvg h f k (rwVal h ω) * dDupireDx h g k (rwVal h ω) * h ^ 2) := by
  refine ⟨p4a N h f hh hf, p4b N h f hh hf, ?_⟩
  rw [p4b N h (dProd f g) hh (dProd_na f g hf hg), eq_sub_iff_add_eq]
  unfold rwExpectSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold dDupireDx dVertAvg dProd
  field_simp
  ring

theorem p5pt (N : ℕ) (h : ℝ) (f g : ℕ → (ℕ → ℝ) → ℝ) (hh : h ≠ 0)
    (hf : IsNonAnticipative f) (hg : IsNonAnticipative g) (ω : ℕ → Bool) :
    f N (rwVal h ω) * g N (rwVal h ω) - f 0 (rwVal h ω) * g 0 (rwVal h ω) =
      (∑ k ∈ Finset.range N, dDupireDt h f k (rwVal h ω) * g k (rwVal h ω) * h ^ 2) +
      (∑ k ∈ Finset.range N,
            f (k + 1) (dHorizExt k (rwVal h ω)) * dDupireDt h g k (rwVal h ω) * h ^ 2) +
      (1 / 2) * (∑ k ∈ Finset.range N,
            (dDupireDxx h f k (rwVal h ω) * g (k + 1) (dHorizExt k (rwVal h ω)) +
             f (k + 1) (dHorizExt k (rwVal h ω)) * dDupireDxx h g k (rwVal h ω) +
             2 * (dDupireDx h f k (rwVal h ω) * dDupireDx h g k (rwVal h ω)) +
             (h ^ 2 / 2) * (dDupireDxx h f k (rwVal h ω) * dDupireDxx h g k (rwVal h ω))) * h ^ 2) +
      (∑ k ∈ Finset.range N, dDupireDx h (dProd f g) k (rwVal h ω) * rwInc h ω k) := by
  rw [← Finset.sum_range_sub (fun k => f k (rwVal h ω) * g k (rwVal h ω)), Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold dDupireDx dDupireDt dDupireDxx dProd
  cases hb : ω k
  · rw [stepF h f hf ω k hb, stepF h g hg ω k hb]
    simp only [rwInc, hb, if_false, Bool.false_eq_true]; field_simp; ring
  · rw [stepT h f hf ω k hb, stepT h g hg ω k hb]
    simp only [rwInc, hb, if_true]; field_simp; ring

theorem p5 (N : ℕ) (h : ℝ) (f g : ℕ → (ℕ → ℝ) → ℝ) (hh : h ≠ 0)
    (hf : IsNonAnticipative f) (hg : IsNonAnticipative g) :
      rwExpectSum N (fun ω =>
          ∑ k ∈ Finset.range N, dDupireDt h f k (rwVal h ω) * g k (rwVal h ω) * h ^ 2) =
        rwExpectSum N (fun ω =>
          f N (rwVal h ω) * g N (rwVal h ω) - f 0 (rwVal h ω) * g 0 (rwVal h ω)) -
        rwExpectSum N (fun ω =>
          ∑ k ∈ Finset.range N,
            f (k + 1) (dHorizExt k (rwVal h ω)) * dDupireDt h g k (rwVal h ω) * h ^ 2) -
        (1 / 2) * rwExpectSum N (fun ω =>
          ∑ k ∈ Finset.range N,
            (dDupireDxx h f k (rwVal h ω) * g (k + 1) (dHorizExt k (rwVal h ω)) +
             f (k + 1) (dHorizExt k (rwVal h ω)) * dDupireDxx h g k (rwVal h ω) +
             2 * (dDupireDx h f k (rwVal h ω) * dDupireDx h g k (rwVal h ω)) +
             (h ^ 2 / 2) * (dDupireDxx h f k (rwVal h ω) * dDupireDxx h g k (rwVal h ω))) * h ^ 2) := by
  unfold rwExpectSum
  rw [Finset.sum_congr rfl (fun m _ => p5pt N h f g hh hf hg (Nat.testBit m)),
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ m ∈ Finset.range (2 ^ N), ∑ k ∈ Finset.range N,
      dDupireDx h (dProd f g) k (rwVal h (Nat.testBit m)) * rwInc h (Nat.testBit m) k = 0 :=
    mart N h (fun k ω => dDupireDx h (dProd f g) k (rwVal h ω))
      (fun k ω ω' hω => by simp only [dDupireDx, dStep_eq h ω ω' k hω])
  rw [h1]; ring

theorem sol : type_of% @OMA.S_mo_496615.main :=
  ⟨fun f g t X => ⟨p1a f g t X, p1b f g t X, p1c f g t X⟩,
    ⟨p2a, p2b⟩, fun N h F hh hF => p3 N h F hh hF,
    fun N h f g hh hf hg => p4 N h f g hh hf hg,
    fun N h f g hh hf hg => p5 N h f g hh hf hg⟩
end OMA.X174w6B

theorem OMA.solution : type_of% @OMA.S_mo_496615.main := OMA.X174w6B.sol
