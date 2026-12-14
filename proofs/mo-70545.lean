import OMAStatements.S_mo_70545
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_70545.main := by
  intro D P E M a b c f n t ht o g u s hs ε he
  have step (i : ℕ) (hi : i < n) : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      f (s i) = a (o i)
        (b (c (f (t (i+1)))) (-δ)) ∧
      f (s (i+1)) = a (o i)
        (b (c (f (t (i+1)))) δ) := by
    obtain ⟨r, hr, h⟩ := u i hi
    have hl := ht (Nat.lt_succ_self i)
    have hu := ht (Nat.lt_succ_self (i+1))
    let d := min (min ε r) (min (t (i+1)-t i) (t (i+1+1)-t (i+1))) / 2
    have hd : 0 < d := by dsimp [d]; positivity
    have hb : d < min (min ε r)
        (min (t (i+1)-t i) (t (i+1+1)-t (i+1))) := by
      dsimp [d] at *
      linarith only [hd]
    simp only [lt_min_iff] at hb
    have eqv (j : ℕ) (hj : j ≤ n) (x : ℝ)
        (hx : x ∈ Set.Ioo (t j) (t (j+1))) : f (s j) = f x := by
      letI : PreconnectedSpace (Set.Ioo (t j) (t (j+1))) :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
      exact (g j hj).apply_eq_of_preconnectedSpace ⟨_, hs j hj⟩ ⟨_, hx⟩
    refine ⟨d, hd, hb.1.1, ?_, ?_⟩
    · refine (eqv i hi.le _ ⟨by linarith [hb.2.1], by linarith⟩).trans
          (h (-d) ?_ (by linarith))
      simpa [abs_neg, abs_of_pos hd] using hb.1.2
    · refine (eqv (i+1) hi _ ⟨by linarith, by linarith [hb.2.2]⟩).trans
          (h d ?_ hd.ne')
      simpa [abs_of_pos hd] using hb.1.2
  generalize hk : n = k
  have hk' : k ≤ n := hk.ge
  clear hk
  induction k with
  | zero => exact .refl
  | succ k ih =>
    obtain ⟨d, hd, he', ha, hb⟩ := step k hk'
    exact (ih (by omega)).tail
      ⟨o k, c (f (t (k+1))), d, hd, he', ha, hb⟩

