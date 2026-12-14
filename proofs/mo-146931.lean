import OMAStatements.S_mo_146931
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Ring

open MvPolynomial OMA.S_mo_146931

private lemma X_sub_X_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (X i - X j : MvPolynomial (Fin n) ℚ) ≠ 0 := by
  intro h
  have hev := congrArg (eval (fun k : Fin n => if k = i then (1 : ℚ) else 0)) h
  simp [hij.symm] at hev

private lemma sub_rename_swap_dvd {n : ℕ} (i j : Fin n) (f : MvPolynomial (Fin n) ℚ) :
    (X i - X j) ∣ (f - rename (Equiv.swap i j) f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp
  | add p q hp hq =>
    have heq : p + q - rename (Equiv.swap i j) (p + q) =
        (p - rename (Equiv.swap i j) p) + (q - rename (Equiv.swap i j) q) := by
      rw [map_add]
      ring
    rw [heq]
    exact dvd_add hp hq
  | mul_X p k hp =>
    have heq : p * X k - rename (Equiv.swap i j) (p * X k) =
        (p - rename (Equiv.swap i j) p) * X k +
          rename (Equiv.swap i j) p * (X k - X (Equiv.swap i j k)) := by
      rw [map_mul, rename_X]
      ring
    rw [heq]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    by_cases hki : k = i
    · subst hki
      simp
    · by_cases hkj : k = j
      · subst hkj
        rw [Equiv.swap_apply_right]
        exact ⟨-1, by ring⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, sub_self]
        exact dvd_zero _

private lemma rename_swap_invol {n : ℕ} (i j : Fin n) (f : MvPolynomial (Fin n) ℚ) :
    rename (Equiv.swap i j) (rename (Equiv.swap i j) f) = f := by
  rw [rename_rename]
  have h : (Equiv.swap i j ∘ Equiv.swap i j : Fin n → Fin n) = id := by
    ext k
    simp
  rw [h, rename_id]
  rfl

private lemma rename_swap_braid {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (f : MvPolynomial (Fin n) ℚ) :
    rename (Equiv.swap i j) (rename (Equiv.swap j k) (rename (Equiv.swap i j) f)) =
      rename (Equiv.swap j k) (rename (Equiv.swap i j) (rename (Equiv.swap j k) f)) := by
  rw [rename_rename, rename_rename, rename_rename, rename_rename]
  have hfun : ((⇑(Equiv.swap i j) ∘ ⇑(Equiv.swap j k)) ∘ ⇑(Equiv.swap i j) : Fin n → Fin n) =
      (⇑(Equiv.swap j k) ∘ ⇑(Equiv.swap i j)) ∘ ⇑(Equiv.swap j k) := by
    funext x
    change Equiv.swap i j (Equiv.swap j k (Equiv.swap i j x)) =
      Equiv.swap j k (Equiv.swap i j (Equiv.swap j k x))
    by_cases hxi : x = i
    · subst hxi
      rw [Equiv.swap_apply_left, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
        Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases hxj : x = j
      · subst hxj
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_left,
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
          Equiv.swap_apply_right]
      · by_cases hxk : x = k
        · subst hxk
          rw [Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm, Equiv.swap_apply_right,
            Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hij hik]
        · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj, Equiv.swap_apply_of_ne_of_ne hxj hxk,
            Equiv.swap_apply_of_ne_of_ne hxi hxj, Equiv.swap_apply_of_ne_of_ne hxj hxk]
  rw [hfun]

theorem OMA.solution : type_of% @OMA.S_mo_146931.main := by
  intro n
  let D : Fin n → Fin n → MvPolynomial (Fin n) ℚ → MvPolynomial (Fin n) ℚ :=
    fun i j f => (sub_rename_swap_dvd i j f).choose
  have hdef : ∀ (i j : Fin n) (f : MvPolynomial (Fin n) ℚ),
      (X i - X j) * D i j f = f - rename (Equiv.swap i j) f :=
    fun i j f => (sub_rename_swap_dvd i j f).choose_spec.symm
  refine ⟨D, fun i j _ f => hdef i j f, ?_, ?_, ?_⟩
  · intro i j hij f
    have hne := X_sub_X_ne_zero hij
    have hsym : rename (Equiv.swap i j) (D i j f) = D i j f := by
      apply mul_left_cancel₀ hne
      have h1 := congrArg (rename (Equiv.swap i j)) (hdef i j f)
      rw [map_mul, map_sub, rename_X, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
        map_sub, rename_swap_invol] at h1
      have h2 : (X i - X j) * rename (Equiv.swap i j) (D i j f) =
          -((X j - X i) * rename (Equiv.swap i j) (D i j f)) := by ring
      rw [h2, h1, hdef i j f]
      ring
    apply mul_left_cancel₀ hne
    rw [hdef i j (D i j f), hsym, sub_self, mul_zero]
  · intro i j hij f g
    apply mul_left_cancel₀ (X_sub_X_ne_zero hij)
    rw [hdef i j (f * g), map_mul]
    calc
      f * g - rename (Equiv.swap i j) f * rename (Equiv.swap i j) g
          = (f - rename (Equiv.swap i j) f) * g +
              rename (Equiv.swap i j) f * (g - rename (Equiv.swap i j) g) := by ring
      _ = ((X i - X j) * D i j f) * g +
              rename (Equiv.swap i j) f * ((X i - X j) * D i j g) := by
            rw [hdef i j f, hdef i j g]
      _ = (X i - X j) * (D i j f * g + rename (Equiv.swap i j) f * D i j g) := by ring
  · intro i j k hij hjk hik f
    set s1 := rename (Equiv.swap i j : Fin n → Fin n) (R := ℚ)
    set s2 := rename (Equiv.swap j k : Fin n → Fin n) (R := ℚ)
    set xi : MvPolynomial (Fin n) ℚ := X i
    set xj : MvPolynomial (Fin n) ℚ := X j
    set xk : MvPolynomial (Fin n) ℚ := X k
    have hD_ne : (xi - xj) * (xj - xk) * (xi - xk) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (X_sub_X_ne_zero hij) (X_sub_X_ne_zero hjk)) (X_sub_X_ne_zero hik)
    have hs1_xi : s1 xi = xj := by simp [s1, xi, xj]
    have hs1_xj : s1 xj = xi := by simp [s1, xi, xj]
    have hs1_xk : s1 xk = xk := by
      simp [s1, xk, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
    have hs2_xi : s2 xi = xi := by
      simp [s2, xi, Equiv.swap_apply_of_ne_of_ne hij hik]
    have hs2_xj : s2 xj = xk := by simp [s2, xj, xk]
    have hs2_xk : s2 xk = xj := by simp [s2, xj, xk]
    have hs1_invol : s1 (s1 f) = f := rename_swap_invol i j f
    have hs2_invol : s2 (s2 f) = f := rename_swap_invol j k f
    have hdef1 : (xi - xj) * D i j f = f - s1 f := hdef i j f
    have hdef2 : (xj - xk) * D j k f = f - s2 f := hdef j k f
    have hL : (xi - xj) * (xj - xk) * (xi - xk) * D i j (D j k (D i j f)) =
        f - s1 f - s2 f + s2 (s1 f) + s1 (s2 f) - s1 (s2 (s1 f)) := by
      have hmid : (xi - xj) * (xj - xk) * (xi - xk) * D j k (D i j f) =
          (xi - xk) * (f - s1 f) - (xi - xj) * (s2 f - s2 (s1 f)) := by
        have h1 : (xj - xk) * D j k (D i j f) = D i j f - s2 (D i j f) := hdef j k (D i j f)
        have h2 : (xi - xk) * s2 (D i j f) = s2 f - s2 (s1 f) := by
          have := congrArg s2 hdef1
          simpa only [map_mul, map_sub, hs2_xi, hs2_xj] using this
        calc
          (xi - xj) * (xj - xk) * (xi - xk) * D j k (D i j f)
              = (xi - xj) * (xi - xk) * ((xj - xk) * D j k (D i j f)) := by ring
          _ = (xi - xj) * (xi - xk) * (D i j f - s2 (D i j f)) := by rw [h1]
          _ = (xi - xk) * ((xi - xj) * D i j f) - (xi - xj) * ((xi - xk) * s2 (D i j f)) := by ring
          _ = (xi - xk) * (f - s1 f) - (xi - xj) * (s2 f - s2 (s1 f)) := by rw [hdef1, h2]
      have hmid_s1 : -((xi - xj) * (xj - xk) * (xi - xk)) * s1 (D j k (D i j f)) =
          (xj - xk) * (s1 f - f) - (xj - xi) * (s1 (s2 f) - s1 (s2 (s1 f))) := by
        have := congrArg s1 hmid
        simp only [map_mul, map_sub, hs1_xi, hs1_xj, hs1_xk, hs1_invol] at this
        calc
          -((xi - xj) * (xj - xk) * (xi - xk)) * s1 (D j k (D i j f))
              = (xj - xi) * (xi - xk) * (xj - xk) * s1 (D j k (D i j f)) := by ring
          _ = (xj - xk) * (s1 f - f) - (xj - xi) * (s1 (s2 f) - s1 (s2 (s1 f))) := this
      apply mul_left_cancel₀ (X_sub_X_ne_zero hij)
      calc
        (xi - xj) * ((xi - xj) * (xj - xk) * (xi - xk) * D i j (D j k (D i j f)))
            = (xi - xj) * (xj - xk) * (xi - xk) * ((xi - xj) * D i j (D j k (D i j f))) := by ring
        _ = (xi - xj) * (xj - xk) * (xi - xk) * (D j k (D i j f) - s1 (D j k (D i j f))) := by
              rw [hdef i j (D j k (D i j f))]
        _ = (xi - xj) * (xj - xk) * (xi - xk) * D j k (D i j f) +
              (-((xi - xj) * (xj - xk) * (xi - xk)) * s1 (D j k (D i j f))) := by ring
        _ = ((xi - xk) * (f - s1 f) - (xi - xj) * (s2 f - s2 (s1 f))) +
              ((xj - xk) * (s1 f - f) - (xj - xi) * (s1 (s2 f) - s1 (s2 (s1 f)))) := by
              rw [hmid, hmid_s1]
        _ = (xi - xj) * (f - s1 f - s2 f + s2 (s1 f) + s1 (s2 f) - s1 (s2 (s1 f))) := by ring
    have hR : (xi - xj) * (xj - xk) * (xi - xk) * D j k (D i j (D j k f)) =
        f - s2 f - s1 f + s1 (s2 f) + s2 (s1 f) - s2 (s1 (s2 f)) := by
      have hmid : (xi - xj) * (xj - xk) * (xi - xk) * D i j (D j k f) =
          (xi - xk) * (f - s2 f) - (xj - xk) * (s1 f - s1 (s2 f)) := by
        have h1 : (xi - xj) * D i j (D j k f) = D j k f - s1 (D j k f) := hdef i j (D j k f)
        have h2 : (xi - xk) * s1 (D j k f) = s1 f - s1 (s2 f) := by
          have := congrArg s1 hdef2
          simpa only [map_mul, map_sub, hs1_xj, hs1_xk] using this
        calc
          (xi - xj) * (xj - xk) * (xi - xk) * D i j (D j k f)
              = (xj - xk) * (xi - xk) * ((xi - xj) * D i j (D j k f)) := by ring
          _ = (xj - xk) * (xi - xk) * (D j k f - s1 (D j k f)) := by rw [h1]
          _ = (xi - xk) * ((xj - xk) * D j k f) - (xj - xk) * ((xi - xk) * s1 (D j k f)) := by ring
          _ = (xi - xk) * (f - s2 f) - (xj - xk) * (s1 f - s1 (s2 f)) := by rw [hdef2, h2]
      have hmid_s2 : -((xi - xj) * (xj - xk) * (xi - xk)) * s2 (D i j (D j k f)) =
          (xi - xj) * (s2 f - f) - (xk - xj) * (s2 (s1 f) - s2 (s1 (s2 f))) := by
        have := congrArg s2 hmid
        simp only [map_mul, map_sub, hs2_xi, hs2_xj, hs2_xk, hs2_invol] at this
        calc
          -((xi - xj) * (xj - xk) * (xi - xk)) * s2 (D i j (D j k f))
              = (xi - xk) * (xk - xj) * (xi - xj) * s2 (D i j (D j k f)) := by ring
          _ = (xi - xj) * (s2 f - f) - (xk - xj) * (s2 (s1 f) - s2 (s1 (s2 f))) := this
      apply mul_left_cancel₀ (X_sub_X_ne_zero hjk)
      calc
        (xj - xk) * ((xi - xj) * (xj - xk) * (xi - xk) * D j k (D i j (D j k f)))
            = (xi - xj) * (xj - xk) * (xi - xk) * ((xj - xk) * D j k (D i j (D j k f))) := by ring
        _ = (xi - xj) * (xj - xk) * (xi - xk) * (D i j (D j k f) - s2 (D i j (D j k f))) := by
              rw [hdef j k (D i j (D j k f))]
        _ = (xi - xj) * (xj - xk) * (xi - xk) * D i j (D j k f) +
              (-((xi - xj) * (xj - xk) * (xi - xk)) * s2 (D i j (D j k f))) := by ring
        _ = ((xi - xk) * (f - s2 f) - (xj - xk) * (s1 f - s1 (s2 f))) +
              ((xi - xj) * (s2 f - f) - (xk - xj) * (s2 (s1 f) - s2 (s1 (s2 f)))) := by
              rw [hmid, hmid_s2]
        _ = (xj - xk) * (f - s2 f - s1 f + s1 (s2 f) + s2 (s1 f) - s2 (s1 (s2 f))) := by ring
    apply mul_left_cancel₀ hD_ne
    rw [hL, hR, rename_swap_braid hij hjk hik f]
    ring
