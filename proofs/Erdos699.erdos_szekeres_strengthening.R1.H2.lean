import OMAReductions.R_Erdos699_erdos_szekeres_strengthening_R1
import Mathlib

/-!
Unconditional proof of `Erdos699.erdos_szekeres_strengthening.R1.H2`:
beyond a fixed multiplicative strip (`B ≤ i` and `B * i < j ≤ n / 2`), there always exists a
prime `p > i` dividing `gcd(C(n, i), C(n, j))` (equivalently witnessing base-`p` Kummer carries
`n % p^a < i % p^a` and `n % p^b < j % p^b`).

Attribution:
- The canonical common-divisor fourth-power lower bound (`n^i ≤ i^i * q^4` via iterated Rolle's
  theorem on `X^(n - j) * (X - 1)^j`, integer polynomial discriminant, and Vieta / AM-GM)
  formalizes Lemma 2.2 of Adhiraj Chhoda, Zenodo record 23217290 (2026, CC-BY-4.0), adapting
  W. van Doorn and S. Rocca (2026) (noted on the desk by @anywheredoor, note #843997).
- `le_pow_card_of_dvd_choose` and the Chebyshev `primeCounting` setup follow
  `reductions/Erdos699.erdos_szekeres_strengthening.R1.lean`, which adapts Paul Lee,
  `Paulee314/erdos699-lean` (Apache-2.0, Copyright 2026 Paul Lee).
-/

open scoped BigOperators Polynomial

namespace Erdos699R1H2Proof

private lemma sum_T_eq_choose {n i j : ℕ} (_hij : i ≤ j) (hjn : j ≤ n) :
    ∑ h ∈ Finset.range (i + 1), j.choose (i - h) * (n - j).choose h = n.choose i := by
  have hsum := Nat.add_choose_eq j (n - j) i
  rw [Nat.add_sub_of_le hjn,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => j.choose a * (n - j).choose b) i] at hsum
  rw [← Finset.sum_flip]
  refine (Finset.sum_congr rfl fun r hr => ?_).trans hsum.symm
  have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsub : i - (i - r) = r := by omega
  rw [hsub]

private lemma choose_factorial_cross_eq {n i j h : ℕ}
    (hij : i < j) (h2j : 2 * j ≤ n) (hhi : h ≤ i) :
    n.choose i * i.choose h * (n - i).choose (j - i + h) =
      n.choose j * (j.choose (i - h) * (n - j).choose h) := by
  have hin : i ≤ n := by omega
  have hjn : j ≤ n := by omega
  have hjni : j - i + h ≤ n - i := by omega
  have hih_j : i - h ≤ j := by omega
  have hh_nj : h ≤ n - j := by omega
  have eq1 := Nat.choose_mul_factorial_mul_factorial hin
  have eq2 := Nat.choose_mul_factorial_mul_factorial hhi
  have eq3 := Nat.choose_mul_factorial_mul_factorial hjni
  have eq4 := Nat.choose_mul_factorial_mul_factorial hjn
  have eq5 := Nat.choose_mul_factorial_mul_factorial hih_j
  have eq6 := Nat.choose_mul_factorial_mul_factorial hh_nj
  have hsub1 : (n - i) - (j - i + h) = (n - j) - h := by omega
  have hsub2 : j - (i - h) = j - i + h := by omega
  rw [hsub1] at eq3
  rw [hsub2] at eq5
  let F : ℕ := i.factorial * (n - i).factorial * h.factorial * (i - h).factorial *
    (j - i + h).factorial * ((n - j) - h).factorial
  have hF_pos : 0 < F := by dsimp [F]; positivity
  apply Nat.eq_of_mul_eq_mul_right hF_pos
  have lhs_eq : (n.choose i * i.choose h * (n - i).choose (j - i + h)) * F =
      n.factorial * i.factorial * (n - i).factorial := by
    calc (n.choose i * i.choose h * (n - i).choose (j - i + h)) * F
        = (n.choose i * i.factorial * (n - i).factorial) *
          (i.choose h * h.factorial * (i - h).factorial) *
          ((n - i).choose (j - i + h) * (j - i + h).factorial * ((n - j) - h).factorial) := by
            dsimp [F]; ring
      _ = n.factorial * i.factorial * (n - i).factorial := by rw [eq1, eq2, eq3]
  have rhs_eq : (n.choose j * (j.choose (i - h) * (n - j).choose h)) * F =
      n.factorial * i.factorial * (n - i).factorial := by
    calc (n.choose j * (j.choose (i - h) * (n - j).choose h)) * F
        = n.choose j * (j.choose (i - h) * (i - h).factorial * (j - i + h).factorial) *
          ((n - j).choose h * h.factorial * ((n - j) - h).factorial) *
          i.factorial * (n - i).factorial := by dsimp [F]; ring
      _ = (n.choose j * j.factorial * (n - j).factorial) * i.factorial * (n - i).factorial := by
            rw [eq5, eq6]
      _ = n.factorial * i.factorial * (n - i).factorial := by rw [eq4]
  exact lhs_eq.trans rhs_eq.symm

private lemma nat_mul_choose_pred_eq {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    m * (m - 1).choose (r - 1) = m.choose r * r := by
  have eq1 := Nat.choose_mul_factorial_mul_factorial hrm
  have eq2 := Nat.choose_mul_factorial_mul_factorial (show r - 1 ≤ m - 1 by omega)
  have hsub : (m - 1) - (r - 1) = m - r := by omega
  rw [hsub] at eq2
  have hfac_m : m.factorial = m * (m - 1).factorial := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [Nat.factorial_succ]
  have hfac_r : r.factorial = r * (r - 1).factorial := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    simp [Nat.factorial_succ]
  have hpos : 0 < (r - 1).factorial * (m - r).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (m * (m - 1).choose (r - 1)) * ((r - 1).factorial * (m - r).factorial)
      = m * ((m - 1).choose (r - 1) * (r - 1).factorial * (m - r).factorial) := by ring
    _ = m * (m - 1).factorial := by rw [eq2]
    _ = m.factorial := hfac_m.symm
    _ = m.choose r * r.factorial * (m - r).factorial := eq1.symm
    _ = (m.choose r * r) * ((r - 1).factorial * (m - r).factorial) := by rw [hfac_r]; ring

private lemma sum_choose_T_eq_S {n i j r : ℕ}
    (hij : i < j) (h2j : 2 * j ≤ n) (hri : r ≤ i) :
    ∑ h ∈ Finset.range (i + 1),
      (i - h).choose r * (j.choose (i - h) * (n - j).choose h) =
        j.choose r * (n - r).choose (i - r) := by
  have hsplit : i + 1 = (i - r + 1) + r := by omega
  rw [hsplit, Finset.sum_range_add]
  have htail : ∑ x ∈ Finset.range r,
      (i - (i - r + 1 + x)).choose r *
        (j.choose (i - (i - r + 1 + x)) * (n - j).choose (i - r + 1 + x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hxr : x < r := Finset.mem_range.mp hx
    have hlt : i - (i - r + 1 + x) < r := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [htail, add_zero]
  have hterm : ∀ h ∈ Finset.range (i - r + 1),
      (i - h).choose r * (j.choose (i - h) * (n - j).choose h) =
        j.choose r * ((j - r).choose (i - r - h) * (n - j).choose h) := by
    intro h hh
    have hh_le : h ≤ i - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    have hmul : j.choose (i - h) * (i - h).choose r = j.choose r * (j - r).choose (i - h - r) :=
      Nat.choose_mul (n := j) (by omega)
    have hsub : i - h - r = i - r - h := by omega
    rw [hsub] at hmul
    calc (i - h).choose r * (j.choose (i - h) * (n - j).choose h)
        = (j.choose (i - h) * (i - h).choose r) * (n - j).choose h := by ring
      _ = j.choose r * ((j - r).choose (i - r - h) * (n - j).choose h) := by
          rw [hmul]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hvand := sum_T_eq_choose (n := n - r) (i := i - r) (j := j - r) (by omega) (by omega)
  have hnj : (n - r) - (j - r) = n - j := by omega
  simpa [hnj] using hvand

private lemma dvd_deriv_X_sub_C_pow {c : ℝ} {d : ℕ} {Q : ℝ[X]}
    (h : (Polynomial.X - Polynomial.C c) ^ (d + 1) ∣ Q) :
    (Polynomial.X - Polynomial.C c) ^ d ∣ Q.derivative := by
  obtain ⟨H, rfl⟩ := h
  rw [Polynomial.derivative_mul, Polynomial.derivative_pow,
    show Polynomial.derivative (Polynomial.X - Polynomial.C c) = 1 by simp, mul_one,
    Nat.add_sub_cancel, pow_succ]
  refine ⟨Polynomial.C ((d + 1 : ℕ) : ℝ) * H + (Polynomial.X - Polynomial.C c) * H.derivative, ?_⟩
  ring

private lemma rolle_step_poly (Q : ℝ[X]) {s : ℕ} (z : Fin (s + 1) → ℝ)
    (hmono : StrictMono z) (hzero : ∀ t : Fin (s + 1), Q.eval (z t) = 0) :
    ∃ w : Fin s → ℝ, StrictMono w ∧
      (∀ t : Fin s, z t.castSucc < w t ∧ w t < z t.succ) ∧
      (∀ t : Fin s, Q.derivative.eval (w t) = 0) := by
  classical
  have hex : ∀ t : Fin s, ∃ y : ℝ, (z t.castSucc < y ∧ y < z t.succ) ∧ Q.derivative.eval y = 0 := by
    intro t
    have hlt : z t.castSucc < z t.succ := hmono t.castSucc_lt_succ
    obtain ⟨y, hyIoo, hyderiv⟩ := exists_deriv_eq_zero (f := fun x : ℝ => Q.eval x) hlt
      Q.continuous.continuousOn
      ((hzero t.castSucc).trans (hzero t.succ).symm)
    rw [Polynomial.deriv] at hyderiv
    exact ⟨y, hyIoo, hyderiv⟩
  refine ⟨fun t => (hex t).choose, ?_, fun t => (hex t).choose_spec.1, fun t => (hex t).choose_spec.2⟩
  intro a b hab
  have h1 : (hex a).choose < z a.succ := (hex a).choose_spec.1.2
  have h2 : z a.succ ≤ z b.castSucc := hmono.monotone (show a.succ ≤ b.castSucc from hab)
  have h3 : z b.castSucc < (hex b).choose := (hex b).choose_spec.1.1
  linarith

private lemma rolle_phase1 {k j : ℕ} (_hj : 1 ≤ j) (hjk : j ≤ k) :
    ∀ m : ℕ, m ≤ j →
      let D := Polynomial.derivative^[m]
        ((Polynomial.X : ℝ[X]) ^ k * (Polynomial.X - 1) ^ j)
      (Polynomial.X : ℝ[X]) ^ (k - m) ∣ D ∧
      (Polynomial.X - 1 : ℝ[X]) ^ (j - m) ∣ D ∧
      ∃ r : Fin m → ℝ, StrictMono r ∧
        (∀ t : Fin m, 0 < r t ∧ r t < 1 ∧ D.eval (r t) = 0) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨⟨(Polynomial.X - 1) ^ j, by simp⟩, ⟨Polynomial.X ^ k, by simp [mul_comm]⟩,
      Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | succ m ih =>
    intro hmj
    obtain ⟨hd0, hd1, r, hrmono, hrprop⟩ := ih (Nat.le_of_succ_le hmj)
    let Dm : ℝ[X] := Polynomial.derivative^[m]
      ((Polynomial.X : ℝ[X]) ^ k * (Polynomial.X - 1) ^ j)
    have hstepD : Polynomial.derivative^[m + 1]
        ((Polynomial.X : ℝ[X]) ^ k * (Polynomial.X - 1) ^ j) = Dm.derivative :=
      Function.iterate_succ_apply' Polynomial.derivative m _
    have hkm : k - m = (k - (m + 1)) + 1 := by omega
    have hjm : j - m = (j - (m + 1)) + 1 := by omega
    have hd0' : (Polynomial.X : ℝ[X]) ^ (k - (m + 1)) ∣ Dm.derivative := by
      have hd0_c : (Polynomial.X - Polynomial.C 0 : ℝ[X]) ^ ((k - (m + 1)) + 1) ∣ Dm := by
        simpa [Dm, hkm] using hd0
      simpa using dvd_deriv_X_sub_C_pow hd0_c
    have hd1' : (Polynomial.X - 1 : ℝ[X]) ^ (j - (m + 1)) ∣ Dm.derivative := by
      have hd1_c : (Polynomial.X - Polynomial.C 1 : ℝ[X]) ^ ((j - (m + 1)) + 1) ∣ Dm := by
        simpa [Dm, hjm] using hd1
      simpa using dvd_deriv_X_sub_C_pow hd1_c
    have heval0 : Dm.eval 0 = 0 := by
      obtain ⟨H, hH⟩ := hd0
      dsimp [Dm]
      rw [hH, hkm, pow_succ, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X]
      ring
    have heval1 : Dm.eval 1 = 0 := by
      obtain ⟨H, hH⟩ := hd1
      dsimp [Dm]
      rw [hH, hjm, pow_succ, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_one]
      ring
    let z : Fin (m + 2) → ℝ := fun t =>
      if ht0 : t.val = 0 then 0
      else if htlast : t.val = m + 1 then 1
      else r ⟨t.val - 1, by omega⟩
    have hzmono : StrictMono z := by
      intro a b hab
      dsimp [z]
      split_ifs with ha0 hb0 hbl ha1 hb1
      · omega
      · linarith
      · exact (hrprop ⟨b.val - 1, by omega⟩).1
      · omega
      · omega
      · omega
      · omega
      · exact (hrprop ⟨a.val - 1, by omega⟩).2.1
      · exact hrmono (show (⟨a.val - 1, by omega⟩ : Fin m) < ⟨b.val - 1, by omega⟩ by
          simp; omega)
    have hzzero : ∀ t : Fin (m + 2), Dm.eval (z t) = 0 := by
      intro t
      dsimp [z]
      split_ifs with ht0 htl
      · exact heval0
      · exact heval1
      · exact (hrprop ⟨t.val - 1, by omega⟩).2.2
    obtain ⟨w, hwmono, hwbounds, hwzero⟩ := rolle_step_poly Dm z hzmono hzzero
    rw [hstepD]
    refine ⟨hd0', hd1', w, hwmono, fun t => ⟨?_, ?_, hwzero t⟩⟩
    · have hge0 : 0 ≤ z t.castSucc := by
        dsimp [z]
        split_ifs
        · linarith
        · linarith
        · exact (hrprop _).1.le
      linarith [(hwbounds t).1]
    · have hle1 : z t.succ ≤ 1 := by
        by_cases hlast : t.val = m
        · have hz1 : z t.succ = 1 := by simp [z, hlast]
          linarith
        · have hlt_m : t.val < m := by have := t.isLt; omega
          have hzr : z t.succ = r ⟨t.val, hlt_m⟩ := by simp [z, hlast]
          rw [hzr]
          exact (hrprop _).2.1.le
      linarith [(hwbounds t).2]

private lemma rolle_phase2 {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    ∀ t : ℕ, t ≤ k - j →
      let D := Polynomial.derivative^[j + t]
        ((Polynomial.X : ℝ[X]) ^ k * (Polynomial.X - 1) ^ j)
      (Polynomial.X : ℝ[X]) ^ (k - j - t) ∣ D ∧
      ∃ r : Fin j → ℝ, StrictMono r ∧
        (∀ u : Fin j, 0 < r u ∧ r u < 1 ∧ D.eval (r u) = 0) := by
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨hd0, _, r, hrmono, hrprop⟩ := rolle_phase1 hj hjk j (le_refl j)
    simpa using ⟨hd0, r, hrmono, hrprop⟩
  | succ t ih =>
    intro htkj
    obtain ⟨hd0, r, hrmono, hrprop⟩ := ih (Nat.le_of_succ_le htkj)
    let Dt : ℝ[X] := Polynomial.derivative^[j + t]
      ((Polynomial.X : ℝ[X]) ^ k * (Polynomial.X - 1) ^ j)
    have hstepD : Polynomial.derivative^[j + (t + 1)]
        ((Polynomial.X : ℝ[X]) ^ k * (Polynomial.X - 1) ^ j) = Dt.derivative := by
      rw [← Nat.add_assoc]
      exact Function.iterate_succ_apply' Polynomial.derivative (j + t) _
    have hkjt : k - j - t = (k - j - (t + 1)) + 1 := by omega
    have hd0' : (Polynomial.X : ℝ[X]) ^ (k - j - (t + 1)) ∣ Dt.derivative := by
      have hd0_c : (Polynomial.X - Polynomial.C 0 : ℝ[X]) ^ ((k - j - (t + 1)) + 1) ∣ Dt := by
        simpa [Dt, hkjt] using hd0
      simpa using dvd_deriv_X_sub_C_pow hd0_c
    have heval0 : Dt.eval 0 = 0 := by
      obtain ⟨H, hH⟩ := hd0
      dsimp [Dt]
      rw [hH, hkjt, pow_succ, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X]
      ring
    let z : Fin (j + 1) → ℝ := fun u =>
      if hu0 : u.val = 0 then 0 else r ⟨u.val - 1, by omega⟩
    have hzmono : StrictMono z := by
      intro a b hab
      dsimp [z]
      split_ifs with ha0 hb0
      · omega
      · exact (hrprop ⟨b.val - 1, by omega⟩).1
      · omega
      · exact hrmono (show (⟨a.val - 1, by omega⟩ : Fin j) < ⟨b.val - 1, by omega⟩ by
          simp; omega)
    have hzzero : ∀ u : Fin (j + 1), Dt.eval (z u) = 0 := by
      intro u
      dsimp [z]
      split_ifs with hu0
      · exact heval0
      · exact (hrprop ⟨u.val - 1, by omega⟩).2.2
    obtain ⟨w, hwmono, hwbounds, hwzero⟩ := rolle_step_poly Dt z hzmono hzzero
    rw [hstepD]
    refine ⟨hd0', w, hwmono, fun u => ⟨?_, ?_, hwzero u⟩⟩
    · have hge0 : 0 ≤ z u.castSucc := by
        dsimp [z]
        split_ifs
        · linarith
        · exact (hrprop _).1.le
      linarith [(hwbounds u).1]
    · have hlt1 : z u.succ < 1 := by
        have hzr : z u.succ = r u := by simp [z]
        rw [hzr]
        exact (hrprop u).2.1
      linarith [(hwbounds u).2]

private lemma rolle_phase3 {k j i : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjk : j ≤ k) :
    ∀ t : ℕ, t ≤ j - i →
      let D := Polynomial.derivative^[k + t]
        ((Polynomial.X : ℝ[X]) ^ k * (Polynomial.X - 1) ^ j)
      ∃ r : Fin (j - t) → ℝ, StrictMono r ∧
        (∀ u : Fin (j - t), 0 < r u ∧ r u < 1 ∧ D.eval (r u) = 0) := by
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨_, r, hrmono, hrprop⟩ := rolle_phase2 (by omega) hjk (k - j) (le_refl _)
    have hjk_eq : j + (k - j) = k := by omega
    refine ⟨r, hrmono, fun u => ?_⟩
    simpa [hjk_eq] using hrprop u
  | succ t ih =>
    intro htji
    obtain ⟨r, hrmono, hrprop⟩ := ih (Nat.le_of_succ_le htji)
    let Dt : ℝ[X] := Polynomial.derivative^[k + t]
      ((Polynomial.X : ℝ[X]) ^ k * (Polynomial.X - 1) ^ j)
    have hstepD : Polynomial.derivative^[k + (t + 1)]
        ((Polynomial.X : ℝ[X]) ^ k * (Polynomial.X - 1) ^ j) = Dt.derivative := by
      rw [← Nat.add_assoc]
      exact Function.iterate_succ_apply' Polynomial.derivative (k + t) _
    have hjt_eq : j - t = (j - (t + 1)) + 1 := by omega
    let r' : Fin ((j - (t + 1)) + 1) → ℝ := r ∘ finCongr hjt_eq.symm
    have hr'mono : StrictMono r' := hrmono.comp (fun a b h => h)
    have hr'zero : ∀ u : Fin ((j - (t + 1)) + 1), Dt.eval (r' u) = 0 :=
      fun u => (hrprop (finCongr hjt_eq.symm u)).2.2
    obtain ⟨w, hwmono, hwbounds, hwzero⟩ := rolle_step_poly Dt r' hr'mono hr'zero
    rw [hstepD]
    refine ⟨w, hwmono, fun u => ⟨?_, ?_, hwzero u⟩⟩
    · have hb := (hwbounds u).1
      dsimp [r'] at hb
      linarith [(hrprop (finCongr hjt_eq.symm u.castSucc)).1, hb]
    · have hb := (hwbounds u).2
      dsimp [r'] at hb
      linarith [(hrprop (finCongr hjt_eq.symm u.succ)).2.1, hb]

private lemma prod_X_sub_C_vieta1 {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : 1 ≤ s.card) (x : ι → ℝ) :
    (∏ a ∈ s, (Polynomial.X - Polynomial.C (x a))).coeff (s.card - 1) = - ∑ a ∈ s, x a := by
  induction s using Finset.induction with
  | empty => simp at hs
  | @insert c s hc ih =>
    rw [Finset.prod_insert hc, Finset.sum_insert hc, Finset.card_insert_of_notMem hc, Nat.add_sub_cancel]
    by_cases hs0 : s.card = 0
    · rw [Finset.card_eq_zero.mp hs0]
      simp
    · have hs1 : 1 ≤ s.card := Nat.pos_of_ne_zero hs0
      let Q : ℝ[X] := ∏ a ∈ s, (Polynomial.X - Polynomial.C (x a))
      have hQmon : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (x a)
      have hQdeg : Q.natDegree = s.card := by
        dsimp [Q]
        rw [Polynomial.natDegree_prod_of_monic s (fun a => Polynomial.X - Polynomial.C (x a))
          (fun a _ => Polynomial.monic_X_sub_C (x a))]
        simp
      have hQtop : Q.coeff s.card = 1 := by rw [← hQdeg]; exact hQmon.leadingCoeff
      have hmul : ((Polynomial.X - Polynomial.C (x c)) * Q).coeff s.card =
          Q.coeff (s.card - 1) - x c * Q.coeff s.card := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hs_eq : s.card = (s.card - 1) + 1 := by omega
        conv_lhs => arg 1; rw [hs_eq, Polynomial.coeff_X_mul]
      change ((Polynomial.X - Polynomial.C (x c)) * Q).coeff s.card = _
      rw [hmul, ih hs1, hQtop]
      ring

private lemma prod_X_sub_C_vieta2 {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : 2 ≤ s.card) (x : ι → ℝ) :
    2 * (∏ a ∈ s, (Polynomial.X - Polynomial.C (x a))).coeff (s.card - 2) =
      (∑ a ∈ s, x a) ^ 2 - ∑ a ∈ s, x a ^ 2 := by
  induction s using Finset.induction with
  | empty => simp at hs
  | @insert c s hc ih =>
    rw [Finset.card_insert_of_notMem hc] at hs
    rw [Finset.prod_insert hc, Finset.sum_insert hc, Finset.sum_insert hc,
      Finset.card_insert_of_notMem hc]
    by_cases hs1_eq : s.card = 1
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hs1_eq
      simp only [Finset.prod_singleton, Finset.sum_singleton]
      have hquad : (Polynomial.X - Polynomial.C (x c)) * (Polynomial.X - Polynomial.C (x b)) =
          Polynomial.X ^ 2 - Polynomial.C (x c + x b) * Polynomial.X + Polynomial.C (x c * x b) := by
        simp only [Polynomial.C_add, Polynomial.C_mul]
        ring
      change 2 * ((Polynomial.X - Polynomial.C (x c)) * (Polynomial.X - Polynomial.C (x b))).coeff 0 = _
      rw [hquad]
      simp
      ring
    · have hs2 : 2 ≤ s.card := by omega
      let Q : ℝ[X] := ∏ a ∈ s, (Polynomial.X - Polynomial.C (x a))
      have hsub_idx : s.card + 1 - 2 = s.card - 1 := by omega
      rw [hsub_idx]
      have hmul : ((Polynomial.X - Polynomial.C (x c)) * Q).coeff (s.card - 1) =
          Q.coeff (s.card - 2) - x c * Q.coeff (s.card - 1) := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hs_eq : s.card - 1 = (s.card - 2) + 1 := by omega
        conv_lhs => arg 1; rw [hs_eq, Polynomial.coeff_X_mul]
      change 2 * ((Polynomial.X - Polynomial.C (x c)) * Q).coeff (s.card - 1) = _
      have hv1 : Q.coeff (s.card - 1) = - ∑ a ∈ s, x a := prod_X_sub_C_vieta1 s (by omega) x
      have hv2 : 2 * Q.coeff (s.card - 2) = (∑ a ∈ s, x a) ^ 2 - ∑ a ∈ s, x a ^ 2 := ih hs2
      rw [hmul, hv1]
      linarith

private lemma deriv_prod_X_sub_C_eval_root {i : ℕ} (x : Fin i → ℝ) (a : Fin i) :
    (Polynomial.derivative (∏ b : Fin i, (Polynomial.X - Polynomial.C (x b)))).eval (x a) =
      ∏ b ∈ (Finset.univ : Finset (Fin i)).erase a, (x a - x b) := by
  have huniv : (Finset.univ : Finset (Fin i)) = insert a (Finset.univ.erase a) :=
    (Finset.insert_erase (Finset.mem_univ a)).symm
  conv_lhs => rw [huniv, Finset.prod_insert (Finset.notMem_erase a Finset.univ)]
  rw [Polynomial.derivative_mul,
    show Polynomial.derivative (Polynomial.X - Polynomial.C (x a)) = 1 by simp, one_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp

private lemma iterate_deriv_base_poly {n i j : ℕ} (hij : i < j) (h2j : 2 * j ≤ n) :
    Polynomial.derivative^[n - i]
      ((Polynomial.X : ℝ[X]) ^ (n - j) * (Polynomial.X - 1) ^ j) =
      Polynomial.C ((n - i).factorial : ℝ) *
        ∑ r ∈ Finset.range (i + 1),
          Polynomial.C ((-1 : ℝ) ^ r * ((j.choose r * (n - r).choose (i - r) : ℕ) : ℝ)) *
            Polynomial.X ^ (i - r) := by
  have hbinom : ((Polynomial.X - 1 : ℝ[X]) ^ j) =
      ∑ r ∈ Finset.range (j + 1),
        Polynomial.C ((-1 : ℝ) ^ r * (j.choose r : ℝ)) * Polynomial.X ^ (j - r) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show (-1 : ℝ[X]) = Polynomial.C (-1 : ℝ) by simp, ← Polynomial.C_pow,
      ← Polynomial.C_eq_natCast, mul_right_comm, ← Polynomial.C_mul]
  have hexpand : (Polynomial.X : ℝ[X]) ^ (n - j) * (Polynomial.X - 1) ^ j =
      ∑ r ∈ Finset.range (j + 1),
        Polynomial.C ((-1 : ℝ) ^ r * (j.choose r : ℝ)) * Polynomial.X ^ (n - r) := by
    rw [hbinom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hle : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hpow : (Polynomial.X : ℝ[X]) ^ (n - j) *
        (Polynomial.C ((-1 : ℝ) ^ r * (j.choose r : ℝ)) * Polynomial.X ^ (j - r)) =
        Polynomial.C ((-1 : ℝ) ^ r * (j.choose r : ℝ)) * Polynomial.X ^ ((n - j) + (j - r)) := by
      rw [pow_add]; ring
    have hadd : (n - j) + (j - r) = n - r := by omega
    rw [hpow, hadd]
  rw [hexpand]
  have hiter_sum : ∀ s : Finset ℕ, ∀ F : ℕ → ℝ[X],
      Polynomial.derivative^[n - i] (∑ r ∈ s, F r) =
        ∑ r ∈ s, Polynomial.derivative^[n - i] (F r) := by
    intro s F
    induction n - i with
    | zero => simp
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih, Polynomial.derivative_sum]
      refine Finset.sum_congr rfl fun r _ => (Function.iterate_succ_apply' Polynomial.derivative d (F r)).symm
  rw [hiter_sum]
  have hsplit : j + 1 = (i + 1) + (j - i) := by omega
  rw [hsplit, Finset.sum_range_add]
  have htail_zero : ∑ x ∈ Finset.range (j - i),
      Polynomial.derivative^[n - i]
        (Polynomial.C ((-1 : ℝ) ^ (i + 1 + x) * (j.choose (i + 1 + x) : ℝ)) *
          Polynomial.X ^ (n - (i + 1 + x))) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul]
    have hlt : n - (i + 1 + x) < n - i := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    simp
  rw [htail_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul]
  have hdesc : (n - r).descFactorial (n - i) = (n - i).factorial * (n - r).choose (i - r) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose (n - r) (n - i)
    have hsub : (n - r) - (n - i) = i - r := by omega
    have hchoose_symm : (n - r).choose (n - i) = (n - r).choose (i - r) := by
      have hs := (Nat.choose_symm (by omega : n - i ≤ n - r)).symm
      rwa [hsub] at hs
    rw [hchoose_symm] at h1
    exact h1
  have hpow_sub : (n - r) - (n - i) = i - r := by omega
  rw [hdesc, hpow_sub]
  simp only [Nat.cast_mul, Polynomial.C_mul]
  ring

private lemma real_am_gm_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (z : ι → ℝ) (hz : ∀ p ∈ s, 0 ≤ z p) :
    ∏ p ∈ s, z p ≤ ((∑ p ∈ s, z p) / (s.card : ℝ)) ^ s.card := by
  have hcard_pos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have ham := Real.geom_mean_le_arith_mean s (fun _ => (1 : ℝ)) z
    (fun _ _ => by norm_num) (by simpa using hcard_pos) hz
  simp only [Real.rpow_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at ham
  have hprod_nn : 0 ≤ ∏ p ∈ s, z p := Finset.prod_nonneg hz
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) ham s.card
  have hlhs : ((∏ p ∈ s, z p) ^ (s.card : ℝ)⁻¹) ^ s.card = ∏ p ∈ s, z p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn, inv_mul_cancel₀ hcard_pos.ne', Real.rpow_one]
  rwa [hlhs] at hpow

private lemma int_poly_split_discriminant_bound {n i j q : ℕ}
    (hi : 2 ≤ i) (hij : i < j) (h2j : 2 * j ≤ n) (hq_pos : 0 < q)
    (PZ : ℤ[X]) (hPZ_deg : PZ.natDegree = i) (hPZ_lead : PZ.leadingCoeff = (q : ℤ))
    (x : Fin i → ℝ) (hx_mono : StrictMono x)
    (hx_zero : ∀ a : Fin i, (PZ.map (Int.castRingHom ℝ)).eval (x a) = 0)
    (hsum_x : ∑ a : Fin i, x a = ((i * j : ℕ) : ℝ) / (n : ℝ))
    (hsum_sq : (∑ a : Fin i, x a) ^ 2 - ∑ a : Fin i, x a ^ 2 =
      (((i * (i - 1) * j * (j - 1) : ℕ) : ℝ)) / ((n * (n - 1) : ℕ) : ℝ)) :
    (2 * (n - 1)) ^ i ≤ i ^ i * q ^ 4 := by
  classical
  let PR : ℝ[X] := PZ.map (Int.castRingHom ℝ)
  have hPR_deg : PR.natDegree = i := by
    dsimp [PR]
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hPZ_deg]
  have hPR_lead : PR.leadingCoeff = (q : ℝ) := by
    dsimp [PR]
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, hPZ_lead]
    simp
  let Qmon : ℝ[X] := ∏ a : Fin i, (Polynomial.X - Polynomial.C (x a))
  have hQmon_monic : Qmon.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (x a)
  have hQmon_deg : Qmon.natDegree = i := by
    dsimp [Qmon]
    rw [Polynomial.natDegree_prod_of_monic Finset.univ
      (fun a : Fin i => Polynomial.X - Polynomial.C (x a))
      (fun a _ => Polynomial.monic_X_sub_C (x a))]
    simp
  have hQmon_dvd : Qmon ∣ PR := by
    suffices hdvd : ∀ s : Finset (Fin i), (∏ a ∈ s, (Polynomial.X - Polynomial.C (x a))) ∣ PR from
      hdvd Finset.univ
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert c s hc ih =>
      rw [Finset.prod_insert hc]
      have hcop : IsCoprime (Polynomial.X - Polynomial.C (x c))
          (∏ a ∈ s, (Polynomial.X - Polynomial.C (x a))) := by
        apply IsCoprime.prod_right
        intro a has
        have hne : x c ≠ x a := hx_mono.injective.ne (fun hca => hc (hca ▸ has))
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
      exact hcop.mul_dvd (Polynomial.dvd_iff_isRoot.mpr (hx_zero c)) ih
  obtain ⟨U, hPR_eq_U⟩ := hQmon_dvd
  have hU_ne : U ≠ 0 := by
    intro hU0
    rw [hU0, mul_zero] at hPR_eq_U
    have hlead0 : PR.leadingCoeff = 0 := by simp [hPR_eq_U]
    rw [hPR_lead] at hlead0
    exact (by exact_mod_cast hq_pos.ne' : (q : ℝ) ≠ 0) hlead0
  have hU_deg : U.natDegree = 0 := by
    have hdeg := Polynomial.natDegree_mul hQmon_monic.ne_zero hU_ne
    rw [← hPR_eq_U, hPR_deg, hQmon_deg] at hdeg
    omega
  have hU_eq_q : U = Polynomial.C (q : ℝ) := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hU_deg]
    have hlead := congrArg Polynomial.leadingCoeff hPR_eq_U
    rw [hPR_lead, Polynomial.leadingCoeff_mul, hQmon_monic.leadingCoeff, one_mul,
      Polynomial.leadingCoeff, hU_deg] at hlead
    rw [← hlead]
  have hPR_fact : PR = Polynomial.C (q : ℝ) * Qmon := by
    rw [hPR_eq_U, hU_eq_q, mul_comm]
  have hPR_splits : PR.Splits := by
    rw [hPR_fact]
    exact Polynomial.Splits.mul (Polynomial.Splits.C _)
      (Polynomial.Splits.prod fun a _ => Polynomial.Splits.X_sub_C (x a))
  have hPR_roots : PR.roots = (Finset.univ : Finset (Fin i)).val.map x := by
    rw [hPR_fact, Polynomial.roots_C_mul _ (by exact_mod_cast hq_pos.ne')]
    have hQeq : Qmon = (((Finset.univ : Finset (Fin i)).val.map x).map
        (fun r : ℝ => Polynomial.X - Polynomial.C r)).prod := by
      change ((Finset.univ : Finset (Fin i)).val.map (fun a => Polynomial.X - Polynomial.C (x a))).prod = _
      rw [Multiset.map_map]
      rfl
    rw [hQeq]
    exact Polynomial.roots_multiset_prod_X_sub_C _
  let offDiag : Finset (Fin i × Fin i) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin i × Fin i => p.1 ≠ p.2)
  have hoff_card : offDiag.card = i * (i - 1) := by
    have hdiag : ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin i × Fin i => ¬ p.1 ≠ p.2)).card = i := by
      have himg : ((Finset.univ : Finset (Fin i)).image (fun a => (a, a))) =
          (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin i × Fin i => ¬ p.1 ≠ p.2) := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [← himg, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have htot : (Finset.univ ×ˢ Finset.univ : Finset (Fin i × Fin i)).card = i * i := by simp
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ ×ˢ Finset.univ : Finset (Fin i × Fin i)))
      (p := fun p : Fin i × Fin i => p.1 ≠ p.2)
    dsimp [offDiag]
    rw [hdiag, htot] at hpart
    have hi_mul : i * (i - 1) + i = i * i := by
      cases i with
      | zero => omega
      | succ m => simp; ring
    exact Nat.add_right_cancel (hpart.trans hi_mul.symm)
  let k : ℕ := n - j
  have hsum_offDiag : ∑ p ∈ offDiag, (x p.1 - x p.2) ^ 2 =
      (2 * (i : ℝ) ^ 2 * ((i - 1 : ℕ) : ℝ) * (j : ℝ) * (k : ℝ)) /
        ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ)) := by
    have hall : ∑ p ∈ offDiag, (x p.1 - x p.2) ^ 2 =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin i × Fin i)), (x p.1 - x p.2) ^ 2 := by
      symm
      rw [← Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ ×ˢ Finset.univ : Finset (Fin i × Fin i)))
        (p := fun p : Fin i × Fin i => p.1 ≠ p.2)]
      have hzero_diag : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin i × Fin i => ¬ p.1 ≠ p.2),
          (x p.1 - x p.2) ^ 2 = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have heq : p.1 = p.2 := not_not.mp (Finset.mem_filter.mp hp).2
        simp [heq]
      rw [hzero_diag, add_zero]
    have hdouble : ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin i × Fin i)), (x p.1 - x p.2) ^ 2 =
        2 * (i : ℝ) * (∑ a : Fin i, x a ^ 2) - 2 * (∑ a : Fin i, x a) ^ 2 := by
      rw [Finset.sum_product]
      have hexp_in : ∀ a : Fin i, ∑ b : Fin i, (x a - x b) ^ 2 =
          (i : ℝ) * x a ^ 2 - 2 * x a * (∑ b : Fin i, x b) + ∑ b : Fin i, x b ^ 2 := by
        intro a
        have : ∑ b : Fin i, (x a - x b) ^ 2 =
            ∑ b : Fin i, ((x a ^ 2 - 2 * x a * x b) + x b ^ 2) :=
          Finset.sum_congr rfl fun b _ => by ring
        rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      simp_rw [hexp_in]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmid : ∑ a : Fin i, 2 * x a * (∑ b : Fin i, x b) = 2 * (∑ a : Fin i, x a) ^ 2 := by
        calc ∑ a : Fin i, 2 * x a * (∑ b : Fin i, x b)
            = 2 * (∑ a : Fin i, x a * (∑ b : Fin i, x b)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
          _ = 2 * ((∑ a : Fin i, x a) * (∑ b : Fin i, x b)) := by rw [← Finset.sum_mul]
          _ = 2 * (∑ a : Fin i, x a) ^ 2 := by ring
      rw [hmid]
      ring
    have hsq_expr : ∑ a : Fin i, x a ^ 2 = (∑ a : Fin i, x a) ^ 2 -
        (((i * (i - 1) * j * (j - 1) : ℕ) : ℝ)) / ((n * (n - 1) : ℕ) : ℝ) := by linarith
    rw [hall, hdouble, hsq_expr, hsum_x]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
    have hi1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hnk : (k : ℝ) = (n : ℝ) - (j : ℝ) := by dsimp [k]; rw [Nat.cast_sub (by omega)]
    have hnn1_cast : (((n * (n - 1) : ℕ) : ℝ)) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by push_cast; rfl
    have hij_cast : (((i * j : ℕ) : ℝ)) = (i : ℝ) * (j : ℝ) := by push_cast; rfl
    have hnum_cast : (((i * (i - 1) * j * (j - 1) : ℕ) : ℝ)) =
        (i : ℝ) * ((i - 1 : ℕ) : ℝ) * (j : ℝ) * ((j - 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hnn1_cast, hij_cast, hnum_cast, hnk]
    have hn1_val : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    field_simp [hn_ne, hn1_ne]
    rw [hi1, hj1, hn1_val]
    ring
  have hPZ_deg_pos : 0 < PZ.degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [hPZ_deg]; omega)
  have hres_Z := Polynomial.resultant_deriv hPZ_deg_pos
  have hres_map : (((Polynomial.resultant PZ PZ.derivative PZ.natDegree (PZ.natDegree - 1) : ℤ) : ℝ)) =
      Polynomial.resultant PR PR.derivative PR.natDegree (PR.natDegree - 1) := by
    have hm := Polynomial.resultant_map_map (Int.castRingHom ℝ) (f := PZ) (g := PZ.derivative)
      (m := PZ.natDegree) (n := PZ.natDegree - 1)
    rw [← Polynomial.derivative_map] at hm
    simpa [PR, hPZ_deg, hPR_deg] using hm.symm
  have hres_prod : Polynomial.resultant PR PR.derivative PR.natDegree (PR.natDegree - 1) =
      (q : ℝ) ^ (i - 1) * (PR.roots.map PR.derivative.eval).prod := by
    have hderiv_le : PR.derivative.natDegree ≤ PR.natDegree - 1 := Polynomial.natDegree_derivative_le PR
    have heq := Polynomial.resultant_eq_prod_eval PR PR.derivative (PR.natDegree - 1) hderiv_le hPR_splits
    simpa [hPR_deg, hPR_lead] using heq
  have hroots_prod : |(PR.roots.map PR.derivative.eval).prod| =
      (q : ℝ) ^ i * ∏ p ∈ offDiag, |x p.1 - x p.2| := by
    have hPR_deriv : PR.derivative = Polynomial.C (q : ℝ) * Qmon.derivative := by
      rw [hPR_fact, Polynomial.derivative_C_mul]
    have hmult_eq : (PR.roots.map PR.derivative.eval).prod =
        ∏ a : Fin i, PR.derivative.eval (x a) := by
      rw [hPR_roots, Multiset.map_map]
      rfl
    rw [hmult_eq, Finset.abs_prod]
    have hterm_abs : ∀ a : Fin i, |PR.derivative.eval (x a)| =
        (q : ℝ) * ∏ b ∈ (Finset.univ : Finset (Fin i)).erase a, |x a - x b| := by
      intro a
      rw [hPR_deriv, Polynomial.eval_mul, Polynomial.eval_C,
        deriv_prod_X_sub_C_eval_root x a, abs_mul,
        abs_of_pos (by exact_mod_cast hq_pos : (0 : ℝ) < q), Finset.abs_prod]
    simp_rw [hterm_abs]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hprod_off : ∏ p ∈ offDiag, |x p.1 - x p.2| =
        ∏ a : Fin i, ∏ b ∈ (Finset.univ : Finset (Fin i)).erase a, |x a - x b| := by
      have hoff_eq : offDiag = (Finset.univ : Finset (Fin i)).biUnion
          (fun a => ((Finset.univ : Finset (Fin i)).erase a).image (fun b => (a, b))) := by
        ext ⟨a, b⟩
        simp [offDiag, ne_comm]
      rw [hoff_eq, Finset.prod_biUnion]
      · refine Finset.prod_congr rfl fun a _ => ?_
        rw [Finset.prod_image (fun b₁ _ b₂ _ h => (Prod.mk.inj h).2)]
      · intro a₁ _ a₂ _ hne
        apply Finset.disjoint_left.mpr
        intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨b₁, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨b₂, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    exact hprod_off.symm
  have hdiscr_abs : |(PZ.discr : ℝ)| = (q : ℝ) ^ (2 * i - 2) * ∏ p ∈ offDiag, |x p.1 - x p.2| := by
    have hcast_Z : |(((Polynomial.resultant PZ PZ.derivative PZ.natDegree (PZ.natDegree - 1) : ℤ) : ℝ))| =
        (q : ℝ) * |(PZ.discr : ℝ)| := by
      rw [hres_Z, hPZ_lead]
      push_cast
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by exact_mod_cast hq_pos : (0 : ℝ) < q)]
    have hcast_R : |Polynomial.resultant PR PR.derivative PR.natDegree (PR.natDegree - 1)| =
        (q : ℝ) ^ (2 * i - 1) * ∏ p ∈ offDiag, |x p.1 - x p.2| := by
      rw [hres_prod, abs_mul, abs_pow, abs_of_pos (by exact_mod_cast hq_pos : (0 : ℝ) < q),
        hroots_prod, ← mul_assoc, ← pow_add]
      have hexp : (i - 1) + i = 2 * i - 1 := by omega
      rw [hexp]
    rw [hres_map] at hcast_Z
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    apply mul_left_cancel₀ hq_ne
    rw [← hcast_Z, hcast_R, ← mul_assoc, ← pow_succ']
    have hexp : (2 * i - 2) + 1 = 2 * i - 1 := by omega
    rw [hexp]
  have hoff_pos : 0 < ∏ p ∈ offDiag, |x p.1 - x p.2| := by
    apply Finset.prod_pos
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    exact abs_pos.mpr (sub_ne_zero.mpr (hx_mono.injective.ne hne))
  have hdiscr_ge_one : (1 : ℝ) ≤ |(PZ.discr : ℝ)| := by
    have hpos : (0 : ℝ) < |(PZ.discr : ℝ)| := by
      rw [hdiscr_abs]
      exact mul_pos (pow_pos (by exact_mod_cast hq_pos) _) hoff_pos
    have hnz : PZ.discr ≠ 0 := fun hz => by simp [hz] at hpos
    exact_mod_cast (Int.one_le_abs hnz)
  have hsq_ge_one : (1 : ℝ) ≤ (q : ℝ) ^ (4 * (i - 1)) * ∏ p ∈ offDiag, (x p.1 - x p.2) ^ 2 := by
    have hsq := mul_le_mul hdiscr_ge_one hdiscr_ge_one (by norm_num) (by positivity)
    rw [one_mul, hdiscr_abs] at hsq
    have hrhs : ((q : ℝ) ^ (2 * i - 2) * ∏ p ∈ offDiag, |x p.1 - x p.2|) *
        ((q : ℝ) ^ (2 * i - 2) * ∏ p ∈ offDiag, |x p.1 - x p.2|) =
        (q : ℝ) ^ (4 * (i - 1)) * ∏ p ∈ offDiag, (x p.1 - x p.2) ^ 2 := by
      have hexp : (2 * i - 2) + (2 * i - 2) = 4 * (i - 1) := by omega
      have hp_sq : (∏ p ∈ offDiag, |x p.1 - x p.2|) * (∏ p ∈ offDiag, |x p.1 - x p.2|) =
          ∏ p ∈ offDiag, (x p.1 - x p.2) ^ 2 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [← sq_abs]
        ring
      calc ((q : ℝ) ^ (2 * i - 2) * ∏ p ∈ offDiag, |x p.1 - x p.2|) *
            ((q : ℝ) ^ (2 * i - 2) * ∏ p ∈ offDiag, |x p.1 - x p.2|)
          = ((q : ℝ) ^ (2 * i - 2) * (q : ℝ) ^ (2 * i - 2)) *
              ((∏ p ∈ offDiag, |x p.1 - x p.2|) * (∏ p ∈ offDiag, |x p.1 - x p.2|)) := by ring
        _ = (q : ℝ) ^ (4 * (i - 1)) * ∏ p ∈ offDiag, (x p.1 - x p.2) ^ 2 := by
              rw [← pow_add, hexp, hp_sq]
    rwa [hrhs] at hsq
  have hoff_ne : offDiag.Nonempty := Finset.card_pos.mp (by
    rw [hoff_card]; exact Nat.mul_pos (by omega) (by omega))
  have ham_gm := real_am_gm_pow offDiag hoff_ne (fun p => (x p.1 - x p.2) ^ 2)
    (fun p _ => sq_nonneg _)
  have hmean_le : (∑ p ∈ offDiag, (x p.1 - x p.2) ^ 2) / (offDiag.card : ℝ) ≤
      (i : ℝ) / (2 * ((n - 1 : ℕ) : ℝ)) := by
    rw [hsum_offDiag, hoff_card]
    have hi_pos : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    have hi1_pos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < i - 1)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hcard_cast : (((i * (i - 1) : ℕ) : ℝ)) = (i : ℝ) * ((i - 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hcard_cast]
    have hdiv_eq : (2 * (i : ℝ) ^ 2 * ((i - 1 : ℕ) : ℝ) * (j : ℝ) * (k : ℝ)) /
        ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ)) / ((i : ℝ) * ((i - 1 : ℕ) : ℝ)) =
        (2 * (i : ℝ) * (j : ℝ) * (k : ℝ)) / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ)) := by
      field_simp [hi_pos.ne', hi1_pos.ne', hn_pos.ne', hn1_pos.ne']
    rw [hdiv_eq]
    have h4jk : 4 * (j : ℝ) * (k : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hnk : (j : ℝ) + (k : ℝ) = (n : ℝ) := by
        dsimp [k]; exact_mod_cast Nat.add_sub_of_le (by omega : j ≤ n)
      have hsq_diff : 0 ≤ ((k : ℝ) - (j : ℝ)) ^ 2 := sq_nonneg _
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hi_pos.le hn1_pos.le]
  have hprod_bound : ∏ p ∈ offDiag, (x p.1 - x p.2) ^ 2 ≤
      ((i : ℝ) / (2 * ((n - 1 : ℕ) : ℝ))) ^ (i * (i - 1)) := by
    have hmean_nn : 0 ≤ (∑ p ∈ offDiag, (x p.1 - x p.2) ^ 2) / (offDiag.card : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    calc ∏ p ∈ offDiag, (x p.1 - x p.2) ^ 2
        ≤ ((∑ p ∈ offDiag, (x p.1 - x p.2) ^ 2) / (offDiag.card : ℝ)) ^ offDiag.card := ham_gm
      _ ≤ ((i : ℝ) / (2 * ((n - 1 : ℕ) : ℝ))) ^ offDiag.card :=
          pow_le_pow_left₀ hmean_nn hmean_le _
      _ = ((i : ℝ) / (2 * ((n - 1 : ℕ) : ℝ))) ^ (i * (i - 1)) := by rw [hoff_card]
  have hkey_real : (((2 * (n - 1)) ^ i : ℕ) : ℝ) ≤ (((i ^ i * q ^ 4) : ℕ) : ℝ) := by
    have hcomb := hsq_ge_one.trans
      (mul_le_mul_of_nonneg_left hprod_bound (by positivity : 0 ≤ (q : ℝ) ^ (4 * (i - 1))))
    have h2n1_pos : (0 : ℝ) < 2 * ((n - 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      positivity
    have hp1 : (i : ℝ) ^ (i * (i - 1)) = ((i : ℝ) ^ i) ^ (i - 1) := pow_mul _ _ _
    have hp2 : (2 * ((n - 1 : ℕ) : ℝ)) ^ (i * (i - 1)) =
        ((2 * ((n - 1 : ℕ) : ℝ)) ^ i) ^ (i - 1) := pow_mul _ _ _
    rw [div_pow, hp1, hp2] at hcomb
    have hclear : ((2 * ((n - 1 : ℕ) : ℝ)) ^ i) ^ (i - 1) ≤
        ((i : ℝ) ^ i * (q : ℝ) ^ 4) ^ (i - 1) := by
      have hden_pos : 0 < ((2 * ((n - 1 : ℕ) : ℝ)) ^ i) ^ (i - 1) := by positivity
      rw [mul_div_assoc'] at hcomb
      have hm := (le_div_iff₀ hden_pos).mp hcomb
      rw [one_mul] at hm
      have hrhs_pow : (q : ℝ) ^ (4 * (i - 1)) * ((i : ℝ) ^ i) ^ (i - 1) =
          ((i : ℝ) ^ i * (q : ℝ) ^ 4) ^ (i - 1) := by
        rw [mul_pow, ← pow_mul (q : ℝ) 4 (i - 1), mul_comm]
      linarith
    have hroot : (2 * ((n - 1 : ℕ) : ℝ)) ^ i ≤ (i : ℝ) ^ i * (q : ℝ) ^ 4 := by
      by_contra! hlt
      have hpow_lt := pow_lt_pow_left₀ hlt (by positivity) (by omega : i - 1 ≠ 0)
      linarith
    push_cast
    exact hroot
  exact_mod_cast hkey_real

private theorem canonical_divisor_fourth_pow_bound {n i j : ℕ}
    (hi : 2 ≤ i) (hij : i < j) (h2j : 2 * j ≤ n) :
    ∃ q : ℕ, 0 < q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) ∧
      n ^ i ≤ i ^ i * q ^ 4 := by
  classical
  let k : ℕ := n - j
  let T : ℕ → ℕ := fun h => j.choose (i - h) * k.choose h
  let g : ℕ := (Finset.range (i + 1)).gcd T
  have hsumT : ∑ h ∈ Finset.range (i + 1), T h = n.choose i :=
    sum_T_eq_choose hij.le (by omega)
  have hg_dvd_T : ∀ h ∈ Finset.range (i + 1), g ∣ T h :=
    fun h hh => Finset.gcd_dvd hh
  have hg_dvd_ci : g ∣ n.choose i := by
    rw [← hsumT]
    exact Finset.dvd_sum hg_dvd_T
  have hci_pos : 0 < n.choose i := Nat.choose_pos (by omega)
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_ci hci_pos
  let q : ℕ := n.choose i / g
  have hqg : q * g = n.choose i := Nat.div_mul_cancel hg_dvd_ci
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · rw [hq0, zero_mul] at hqg; omega
    · exact hqpos
  have hq_dvd_ci : q ∣ n.choose i := ⟨g, by linarith⟩
  have hci_dvd_cj_g : n.choose i ∣ n.choose j * g := by
    have hmul_gcd : ((Finset.range (i + 1)).gcd (fun h => n.choose j * T h)) = n.choose j * g := by
      simpa [g] using (Finset.gcd_mul_left (s := Finset.range (i + 1)) (a := n.choose j) (f := T))
    rw [← hmul_gcd]
    apply Finset.dvd_gcd
    intro h hh
    have hhi : h ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    exact ⟨i.choose h * (n - i).choose (j - i + h),
      (choose_factorial_cross_eq hij h2j hhi).symm.trans (by ring)⟩
  have hq_dvd_cj : q ∣ n.choose j := by
    rw [← hqg] at hci_dvd_cj_g
    exact (Nat.mul_dvd_mul_iff_right hg_pos).mp hci_dvd_cj_g
  let S : ℕ → ℕ := fun r => j.choose r * (n - r).choose (i - r)
  have hg_dvd_S : ∀ r ≤ i, g ∣ S r := by
    intro r hri
    have hS_eq : S r = ∑ h ∈ Finset.range (i + 1), (i - h).choose r * T h :=
      (sum_choose_T_eq_S hij h2j hri).symm
    rw [hS_eq]
    refine Finset.dvd_sum fun h hh => dvd_mul_of_dvd_right (hg_dvd_T h hh) _
  let cZ : ℕ → ℤ := fun r => (-1 : ℤ) ^ r * ((S r / g : ℕ) : ℤ)
  have hcZ_cast : ∀ r : ℕ, (cZ r : ℝ) = (-1 : ℝ) ^ r * ((S r / g : ℕ) : ℝ) := by
    intro r
    dsimp only [cZ]
    push_cast
    rfl
  let PZ : ℤ[X] := ∑ r ∈ Finset.range (i + 1), Polynomial.C (cZ r) * Polynomial.X ^ (i - r)
  have hPZ_coeff : ∀ d : ℕ, d ≤ i → PZ.coeff d = cZ (i - d) := by
    intro d hdi
    simp only [PZ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single (i - d)]
    · have hsub : i - (i - d) = d := by omega
      simp [hsub]
    · intro r hr hne
      have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hd_ne : d ≠ i - r := by omega
      simp [hd_ne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  have hPZ_coeff_gt : ∀ d : ℕ, i < d → PZ.coeff d = 0 := by
    intro d hdi
    simp only [PZ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    apply Finset.sum_eq_zero
    intro r _
    have hd_ne : d ≠ i - r := by omega
    simp [hd_ne]
  have hcZ0 : cZ 0 = (q : ℤ) := by
    have hS0 : S 0 = n.choose i := by simp [S]
    simp [cZ, hS0, q]
  have hPZ_top : PZ.coeff i = (q : ℤ) := by
    rw [hPZ_coeff i (le_refl i), Nat.sub_self, hcZ0]
  have hPZ_deg : PZ.natDegree = i := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      exact hPZ_coeff_gt
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hPZ_top]; exact_mod_cast hq_pos.ne')
  have hPZ_lead : PZ.leadingCoeff = (q : ℤ) := by
    rw [Polynomial.leadingCoeff, hPZ_deg, hPZ_top]
  let PR : ℝ[X] := PZ.map (Int.castRingHom ℝ)
  have hPR_deg : PR.natDegree = i := by
    dsimp [PR]
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hPZ_deg]
  have hPR_lead : PR.leadingCoeff = (q : ℝ) := by
    dsimp [PR]
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, hPZ_lead]
    simp
  have hg_PR : Polynomial.C (g : ℝ) * PR =
      ∑ r ∈ Finset.range (i + 1),
        Polynomial.C ((-1 : ℝ) ^ r * (S r : ℝ)) * Polynomial.X ^ (i - r) := by
    dsimp [PR, PZ]
    rw [Polynomial.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hdiv_g : (S r / g) * g = S r := Nat.div_mul_cancel (hg_dvd_S r hri)
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Int.coe_castRingHom, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    rw [hcZ_cast]
    calc (g : ℝ) * ((-1 : ℝ) ^ r * ((S r / g : ℕ) : ℝ))
        = (-1 : ℝ) ^ r * (((S r / g) * g : ℕ) : ℝ) := by push_cast; ring
      _ = (-1 : ℝ) ^ r * (S r : ℝ) := by rw [hdiv_g]
  have hderiv_PR : Polynomial.derivative^[n - i]
      ((Polynomial.X : ℝ[X]) ^ k * (Polynomial.X - 1) ^ j) =
      Polynomial.C (((n - i).factorial * g : ℕ) : ℝ) * PR := by
    rw [iterate_deriv_base_poly hij h2j, Nat.cast_mul, Polynomial.C_mul, mul_assoc, hg_PR]
  obtain ⟨rts, hrts_mono, hrts_prop⟩ :=
    rolle_phase3 (k := k) (j := j) (i := i) (by omega) hij (by omega) (j - i) (le_refl _)
  have hkji : k + (j - i) = n - i := by omega
  have hji_sub : j - (j - i) = i := by omega
  let x : Fin i → ℝ := rts ∘ finCongr hji_sub.symm
  have hx_mono : StrictMono x := hrts_mono.comp (fun a b h => h)
  have hx_zero_PR : ∀ a : Fin i, PR.eval (x a) = 0 := by
    intro a
    have hD0 : (Polynomial.derivative^[n - i]
        ((Polynomial.X : ℝ[X]) ^ k * (Polynomial.X - 1) ^ j)).eval (x a) = 0 := by
      have h0 := (hrts_prop (finCongr hji_sub.symm a)).2.2
      simpa [hkji, x] using h0
    rw [hderiv_PR, Polynomial.eval_mul, Polynomial.eval_C] at hD0
    have hfac_ne : (((n - i).factorial * g : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (Nat.factorial_pos _) hg_pos).ne'
    exact (mul_eq_zero.mp hD0).resolve_left hfac_ne
  let Qmon : ℝ[X] := ∏ a : Fin i, (Polynomial.X - Polynomial.C (x a))
  have hQmon_monic : Qmon.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (x a)
  have hQmon_deg : Qmon.natDegree = i := by
    dsimp [Qmon]
    rw [Polynomial.natDegree_prod_of_monic Finset.univ
      (fun a : Fin i => Polynomial.X - Polynomial.C (x a))
      (fun a _ => Polynomial.monic_X_sub_C (x a))]
    simp
  have hQmon_dvd : Qmon ∣ PR := by
    suffices hdvd : ∀ s : Finset (Fin i), (∏ a ∈ s, (Polynomial.X - Polynomial.C (x a))) ∣ PR from
      hdvd Finset.univ
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert c s hc ih =>
      rw [Finset.prod_insert hc]
      have hcop : IsCoprime (Polynomial.X - Polynomial.C (x c))
          (∏ a ∈ s, (Polynomial.X - Polynomial.C (x a))) := by
        apply IsCoprime.prod_right
        intro a has
        have hne : x c ≠ x a := hx_mono.injective.ne (fun hca => hc (hca ▸ has))
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
      exact hcop.mul_dvd (Polynomial.dvd_iff_isRoot.mpr (hx_zero_PR c)) ih
  obtain ⟨U, hPR_eq_U⟩ := hQmon_dvd
  have hU_ne : U ≠ 0 := by
    intro hU0
    rw [hU0, mul_zero] at hPR_eq_U
    have hlead0 : PR.leadingCoeff = 0 := by simp [hPR_eq_U]
    rw [hPR_lead] at hlead0
    exact (by exact_mod_cast hq_pos.ne' : (q : ℝ) ≠ 0) hlead0
  have hU_deg : U.natDegree = 0 := by
    have hdeg := Polynomial.natDegree_mul hQmon_monic.ne_zero hU_ne
    rw [← hPR_eq_U, hPR_deg, hQmon_deg] at hdeg
    omega
  have hU_eq_q : U = Polynomial.C (q : ℝ) := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hU_deg]
    have hlead := congrArg Polynomial.leadingCoeff hPR_eq_U
    rw [hPR_lead, Polynomial.leadingCoeff_mul, hQmon_monic.leadingCoeff, one_mul,
      Polynomial.leadingCoeff, hU_deg] at hlead
    rw [← hlead]
  have hPR_fact : PR = Polynomial.C (q : ℝ) * Qmon := by
    rw [hPR_eq_U, hU_eq_q, mul_comm]
  have hsum_x : ∑ a : Fin i, x a = ((i * j : ℕ) : ℝ) / (n : ℝ) := by
    have hc1_PR : PR.coeff (i - 1) = (q : ℝ) * Qmon.coeff (i - 1) := by
      rw [hPR_fact, Polynomial.coeff_C_mul]
    have hc1_Q : Qmon.coeff (i - 1) = - ∑ a : Fin i, x a := by
      simpa [Qmon] using prod_X_sub_C_vieta1 (Finset.univ : Finset (Fin i)) (by simp; omega) x
    have hc1_PZ : PR.coeff (i - 1) = - ((S 1 / g : ℕ) : ℝ) := by
      dsimp [PR]
      rw [Polynomial.coeff_map, hPZ_coeff (i - 1) (by omega)]
      have hsub : i - (i - 1) = 1 := by omega
      rw [hsub, Int.coe_castRingHom]
      dsimp
      rw [hcZ_cast]
      ring
    have hmul_g : (g : ℝ) * PR.coeff (i - 1) = - (S 1 : ℝ) := by
      rw [hc1_PZ]
      have hdiv1 : (S 1 / g) * g = S 1 := Nat.div_mul_cancel (hg_dvd_S 1 (by omega))
      calc (g : ℝ) * (- ((S 1 / g : ℕ) : ℝ)) = - (((S 1 / g) * g : ℕ) : ℝ) := by push_cast; ring
        _ = - (S 1 : ℝ) := by rw [hdiv1]
    have hS1_nat : n * S 1 = (i * j) * n.choose i := by
      dsimp [S]
      rw [Nat.choose_one_right]
      have h1 : n * (n - 1).choose (i - 1) = n.choose i * i :=
        nat_mul_choose_pred_eq (by omega) (by omega)
      nlinarith
    have hci_sum : (n.choose i : ℝ) * (∑ a : Fin i, x a) = (S 1 : ℝ) := by
      have h1 : (g : ℝ) * ((q : ℝ) * (- ∑ a : Fin i, x a)) = - (S 1 : ℝ) := by
        rw [← hc1_Q, ← hc1_PR, hmul_g]
      have hqgR : (q : ℝ) * (g : ℝ) = (n.choose i : ℝ) := by exact_mod_cast hqg
      calc (n.choose i : ℝ) * (∑ a : Fin i, x a)
          = - ((g : ℝ) * ((q : ℝ) * (- ∑ a : Fin i, x a))) := by rw [← hqgR]; ring
        _ = (S 1 : ℝ) := by rw [h1]; ring
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hci_ne : (n.choose i : ℝ) ≠ 0 := by exact_mod_cast hci_pos.ne'
    apply (eq_div_iff hn_ne).mpr
    apply mul_left_cancel₀ hci_ne
    have hS1R : (n : ℝ) * (S 1 : ℝ) = ((i * j : ℕ) : ℝ) * (n.choose i : ℝ) := by exact_mod_cast hS1_nat
    calc (n.choose i : ℝ) * ((∑ a : Fin i, x a) * (n : ℝ))
        = (n : ℝ) * ((n.choose i : ℝ) * (∑ a : Fin i, x a)) := by ring
      _ = (n : ℝ) * (S 1 : ℝ) := by rw [hci_sum]
      _ = ((i * j : ℕ) : ℝ) * (n.choose i : ℝ) := hS1R
      _ = (n.choose i : ℝ) * ((i * j : ℕ) : ℝ) := by ring
  have hsum_sq : (∑ a : Fin i, x a) ^ 2 - ∑ a : Fin i, x a ^ 2 =
      (((i * (i - 1) * j * (j - 1) : ℕ) : ℝ)) / ((n * (n - 1) : ℕ) : ℝ) := by
    have hv2 : 2 * Qmon.coeff (i - 2) = (∑ a : Fin i, x a) ^ 2 - ∑ a : Fin i, x a ^ 2 := by
      simpa [Qmon] using prod_X_sub_C_vieta2 (Finset.univ : Finset (Fin i)) (by simp; omega) x
    rw [← hv2]
    have hc2_PR : PR.coeff (i - 2) = (q : ℝ) * Qmon.coeff (i - 2) := by
      rw [hPR_fact, Polynomial.coeff_C_mul]
    have hc2_PZ : PR.coeff (i - 2) = ((S 2 / g : ℕ) : ℝ) := by
      dsimp [PR]
      rw [Polynomial.coeff_map, hPZ_coeff (i - 2) (by omega)]
      have hsub : i - (i - 2) = 2 := by omega
      rw [hsub, Int.coe_castRingHom]
      dsimp
      rw [hcZ_cast]
      ring
    have hmul_g : (g : ℝ) * PR.coeff (i - 2) = (S 2 : ℝ) := by
      rw [hc2_PZ]
      have hdiv2 : (S 2 / g) * g = S 2 := Nat.div_mul_cancel (hg_dvd_S 2 hi)
      calc (g : ℝ) * ((S 2 / g : ℕ) : ℝ) = (((S 2 / g) * g : ℕ) : ℝ) := by push_cast; ring
        _ = (S 2 : ℝ) := by rw [hdiv2]
    have hci_c2 : (n.choose i : ℝ) * Qmon.coeff (i - 2) = (S 2 : ℝ) := by
      have h1 : (g : ℝ) * ((q : ℝ) * Qmon.coeff (i - 2)) = (S 2 : ℝ) := by
        rw [← hc2_PR, hmul_g]
      have hqgR : (q : ℝ) * (g : ℝ) = (n.choose i : ℝ) := by exact_mod_cast hqg
      calc (n.choose i : ℝ) * Qmon.coeff (i - 2)
          = (g : ℝ) * ((q : ℝ) * Qmon.coeff (i - 2)) := by rw [← hqgR]; ring
        _ = (S 2 : ℝ) := h1
    have hS2_nat : (n * (n - 1)) * (2 * S 2) = (i * (i - 1) * j * (j - 1)) * n.choose i := by
      dsimp [S]
      have hj2 : 2 * j.choose 2 = j * (j - 1) := by
        rw [Nat.choose_two_right, mul_comm 2]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self j).two_dvd
      have hstep1 : n * (n - 1).choose (i - 1) = n.choose i * i :=
        nat_mul_choose_pred_eq (by omega) (by omega)
      have hstep2 : (n - 1) * (n - 2).choose (i - 2) = (n - 1).choose (i - 1) * (i - 1) := by
        rcases eq_or_lt_of_le hi with rfl | hi3
        · simp
        · simpa [show n - 1 - 1 = n - 2 by omega, show i - 1 - 1 = i - 2 by omega] using
            nat_mul_choose_pred_eq (m := n - 1) (r := i - 1) (by omega) (by omega)
      calc (n * (n - 1)) * (2 * (j.choose 2 * (n - 2).choose (i - 2)))
          = (2 * j.choose 2) * (n * ((n - 1) * (n - 2).choose (i - 2))) := by ring
        _ = (j * (j - 1)) * ((n * (n - 1).choose (i - 1)) * (i - 1)) := by rw [hj2, hstep2]; ring
        _ = (i * (i - 1) * j * (j - 1)) * n.choose i := by rw [hstep1]; ring
    have hnn1_ne : (((n * (n - 1) : ℕ) : ℝ)) ≠ 0 := by
      exact_mod_cast (show n * (n - 1) ≠ 0 from Nat.mul_ne_zero (by omega) (by omega))
    have hci_ne : (n.choose i : ℝ) ≠ 0 := by exact_mod_cast hci_pos.ne'
    apply (eq_div_iff hnn1_ne).mpr
    apply mul_left_cancel₀ hci_ne
    have hS2R : (((n * (n - 1) : ℕ) : ℝ)) * (2 * (S 2 : ℝ)) =
        (((i * (i - 1) * j * (j - 1) : ℕ) : ℝ)) * (n.choose i : ℝ) := by exact_mod_cast hS2_nat
    calc (n.choose i : ℝ) * (2 * Qmon.coeff (i - 2) * (((n * (n - 1) : ℕ) : ℝ)))
        = (((n * (n - 1) : ℕ) : ℝ)) * (2 * ((n.choose i : ℝ) * Qmon.coeff (i - 2))) := by ring
      _ = (((n * (n - 1) : ℕ) : ℝ)) * (2 * (S 2 : ℝ)) := by rw [hci_c2]
      _ = (((i * (i - 1) * j * (j - 1) : ℕ) : ℝ)) * (n.choose i : ℝ) := hS2R
      _ = (n.choose i : ℝ) * (((i * (i - 1) * j * (j - 1) : ℕ) : ℝ)) := by ring
  have h2n1_bound := int_poly_split_discriminant_bound hi hij h2j hq_pos PZ hPZ_deg hPZ_lead
    x hx_mono hx_zero_PR hsum_x hsum_sq
  have h2n1_ge_n : n ≤ 2 * (n - 1) := by omega
  exact ⟨q, hq_pos, Nat.dvd_gcd hq_dvd_ci hq_dvd_cj,
    (Nat.pow_le_pow_left h2n1_ge_n i).trans h2n1_bound⟩


private lemma le_pow_card_of_dvd_choose {g n i : ℕ} (hn : n ≠ 0) (hg : g ≠ 0) (hin : i ≤ n)
    (hdvd : g ∣ n.choose i) : g ≤ n ^ g.primeFactors.card := by
  have hc : n.choose i ≠ 0 := (Nat.choose_pos hin).ne'
  calc g = g.factorization.prod (fun p k => p ^ k) := (Nat.prod_factorization_pow_eq_self hg).symm
    _ = ∏ p ∈ g.primeFactors, p ^ g.factorization p := by
        rw [Finsupp.prod, Nat.support_factorization]
    _ ≤ ∏ _p ∈ g.primeFactors, n := by
        refine Finset.prod_le_prod (by intros; exact Nat.zero_le _) (fun p hp => ?_)
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        calc p ^ g.factorization p ≤ p ^ (n.choose i).factorization p :=
              Nat.pow_le_pow_right hp'.pos ((Nat.factorization_le_iff_dvd hg hc).2 hdvd p)
          _ ≤ p ^ Nat.log p n := Nat.pow_le_pow_right hp'.pos Nat.factorization_choose_le_log
          _ ≤ n := Nat.pow_log_le_self p hn
    _ = n ^ g.primeFactors.card := Finset.prod_const n

private lemma exists_carry_of_dvd_choose {n k p : ℕ} (hp : p.Prime) (hk : k ≤ n)
    (hdvd : p ∣ n.choose k) : ∃ e : ℕ, 0 < e ∧ n % p ^ e < k % p ^ e := by
  have hc_ne : n.choose k ≠ 0 := (Nat.choose_pos hk).ne'
  have hfac_ge : 1 ≤ (n.choose k).factorization p := by
    have hle := (Nat.factorization_le_iff_dvd hp.ne_zero hc_ne).mpr hdvd p
    simpa [hp.factorization_self] using hle
  rw [Nat.factorization_choose hp hk (b := Nat.log p n + 1) (by omega)] at hfac_ge
  obtain ⟨e, he_mem⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hfac_ge)
  rcases Finset.mem_filter.mp he_mem with ⟨he_Ico, hcarry⟩
  have he_ge1 : 1 ≤ e := (Finset.mem_Ico.mp he_Ico).1
  refine ⟨e, by omega, ?_⟩
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hmod_k : k % p ^ e < p ^ e := Nat.mod_lt k hpe_pos
  have hmod_nk : (n - k) % p ^ e < p ^ e := Nat.mod_lt (n - k) hpe_pos
  have hadd_mod : n % p ^ e = (k % p ^ e + (n - k) % p ^ e) % p ^ e := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hk]
  have hsplit : k % p ^ e + (n - k) % p ^ e =
      (k % p ^ e + (n - k) % p ^ e - p ^ e) + p ^ e := (Nat.sub_add_cancel hcarry).symm
  rw [hadd_mod, hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

end Erdos699R1H2Proof

theorem OMA.solution : OMA.R_Erdos699_erdos_szekeres_strengthening_R1.H2 := by
  classical
  have hpi : ∀ᶠ i : ℕ in Filter.atTop,
      (Nat.primeCounting i : ℝ) * Real.log (i : ℝ) ≤ 3 * (i : ℝ) := by
    have H := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
    filter_upwards [H, Filter.eventually_ge_atTop (2 : ℕ)] with i hh hi
    change (Nat.primeCounting ⌊(i : ℝ)⌋₊ : ℝ) ≤ _ at hh
    rw [Nat.floor_natCast] at hh
    have hlog : 0 < Real.log (i : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < i by omega))
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9]
    exact ((le_div_iff₀ hlog).mp hh).trans
      (by nlinarith [mul_nonneg (sub_nonneg.mpr h4) (Nat.cast_nonneg i)])
  obtain ⟨I, hI⟩ := Filter.eventually_atTop.mp hpi
  let B : ℕ := max I (2 ^ 60)
  have h2_60_B : 2 ^ 60 ≤ B := le_max_right I (2 ^ 60)
  refine ⟨B, by omega, ?_⟩
  intro n i j hBi hBij hij hj _hnj3 _hpow _hprimes
  have hI_le : I ≤ i := (le_max_left I (2 ^ 60)).trans hBi
  have h2_60 : 2 ^ 60 ≤ i := h2_60_B.trans hBi
  have hi2 : 2 ≤ i := by omega
  have h2j : 2 * j ≤ n := by omega
  have h2_61 : (2 ^ 61 : ℕ) * i ≤ n := by
    have hlt_j : (2 ^ 60 : ℕ) * i < j := lt_of_le_of_lt (Nat.mul_le_mul_right i h2_60_B) hBij
    omega
  obtain ⟨q, hq_pos, hq_dvd_gcd, hqi_bound⟩ :=
    Erdos699R1H2Proof.canonical_divisor_fourth_pow_bound hi2 hij h2j
  have hp_exists : ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
    by_contra! hbad
    have hq_p_le : ∀ {p : ℕ}, p ∈ q.primeFactors → p ≤ i := by
      intro p hp
      by_contra! hgt
      exact hbad p (Nat.prime_of_mem_primeFactors hp) hgt
        (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hq_dvd_gcd)
    have hq_le_c : q ≤ n ^ q.primeFactors.card :=
      Erdos699R1H2Proof.le_pow_card_of_dvd_choose (by omega) hq_pos.ne' (by omega)
        (dvd_trans hq_dvd_gcd (Nat.gcd_dvd_left _ _))
    have hc_le_pi : q.primeFactors.card ≤ Nat.primeCounting i := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Finset.card_le_card fun p hp =>
        Nat.mem_primesLE.mpr ⟨hq_p_le hp, Nat.prime_of_mem_primeFactors hp⟩
    have hq_le_pi : q ≤ n ^ (Nat.primeCounting i) :=
      hq_le_c.trans (Nat.pow_le_pow_right (by omega) hc_le_pi)
    have hpow_nat : n ^ i ≤ i ^ i * n ^ (4 * Nat.primeCounting i) := by
      have hq4 : q ^ 4 ≤ n ^ (4 * Nat.primeCounting i) := by
        calc q ^ 4 ≤ (n ^ (Nat.primeCounting i)) ^ 4 := Nat.pow_le_pow_left hq_le_pi 4
          _ = n ^ (4 * Nat.primeCounting i) := by rw [← pow_mul, mul_comm]
      exact hqi_bound.trans (Nat.mul_le_mul_left (i ^ i) hq4)
    have hi_pos : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hpow_real : (n : ℝ) ^ i ≤ (i : ℝ) ^ i * (n : ℝ) ^ (4 * Nat.primeCounting i) := by
      exact_mod_cast hpow_nat
    have hlog_ineq := Real.log_le_log (pow_pos hn_pos i) hpow_real
    rw [Real.log_mul (pow_pos hi_pos i).ne' (pow_pos hn_pos _).ne',
      Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog_ineq
    let L : ℝ := Real.log (i : ℝ)
    let N : ℝ := Real.log (n : ℝ)
    have hL_gt24 : 24 < L := by
      have hle : Real.log ((2 : ℝ) ^ 60) ≤ L :=
        Real.log_le_log (by positivity) (by exact_mod_cast h2_60)
      rw [Real.log_pow] at hle
      norm_num only [Nat.cast_ofNat] at hle
      linarith [Real.log_two_gt_d9]
    have hNL_gt24 : 24 < N - L := by
      have hle : Real.log (((2 : ℝ) ^ 61) * (i : ℝ)) ≤ N :=
        Real.log_le_log (by positivity) (by exact_mod_cast h2_61)
      rw [Real.log_mul (by positivity) hi_pos.ne', Real.log_pow] at hle
      norm_num only [Nat.cast_ofNat] at hle
      dsimp [N, L]
      linarith [Real.log_two_gt_d9]
    have hN_nn : 0 ≤ N := le_of_lt (by linarith)
    have hpi_bound : (Nat.primeCounting i : ℝ) * L ≤ 3 * (i : ℝ) := hI i hI_le
    have hmul_L : ((i : ℝ) * N) * L ≤ ((i : ℝ) * L + 4 * (Nat.primeCounting i : ℝ) * N) * L :=
      mul_le_mul_of_nonneg_right hlog_ineq (by linarith)
    have hquad_i : (i : ℝ) * (N * L) ≤ (i : ℝ) * (L ^ 2 + 12 * N) := by
      have h4pi : 4 * ((Nat.primeCounting i : ℝ) * L) * N ≤ 4 * (3 * (i : ℝ)) * N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_bound (by norm_num)) hN_nn
      calc (i : ℝ) * (N * L)
          = ((i : ℝ) * N) * L := by ring
        _ ≤ ((i : ℝ) * L + 4 * (Nat.primeCounting i : ℝ) * N) * L := hmul_L
        _ = (i : ℝ) * L ^ 2 + 4 * ((Nat.primeCounting i : ℝ) * L) * N := by ring
        _ ≤ (i : ℝ) * L ^ 2 + 4 * (3 * (i : ℝ)) * N := by linarith
        _ = (i : ℝ) * (L ^ 2 + 12 * N) := by ring
    have hquad : N * L ≤ L ^ 2 + 12 * N := (mul_le_mul_iff_right₀ hi_pos).mp hquad_i
    have hid : N * L - (L ^ 2 + 12 * N) = (N - L - 24) * (L - 12) + 12 * (L - 24) := by ring
    have hpos_rhs : 0 < (N - L - 24) * (L - 12) + 12 * (L - 24) := by
      have h1 : 0 < N - L - 24 := by linarith
      have h2 : 0 < L - 12 := by linarith
      have h3 : 0 < 12 * (L - 24) := by linarith
      exact add_pos (mul_pos h1 h2) h3
    linarith
  obtain ⟨p, hp, hpi_lt, hp_dvd_gcd⟩ := hp_exists
  obtain ⟨a, ha_pos, ha_carry⟩ :=
    Erdos699R1H2Proof.exists_carry_of_dvd_choose hp (by omega)
      (dvd_trans hp_dvd_gcd (Nat.gcd_dvd_left _ _))
  obtain ⟨b, hb_pos, hb_carry⟩ :=
    Erdos699R1H2Proof.exists_carry_of_dvd_choose hp (by omega)
      (dvd_trans hp_dvd_gcd (Nat.gcd_dvd_right _ _))
  exact ⟨p, a, b, hp, hpi_lt, ha_pos, hb_pos, ha_carry, hb_carry⟩
