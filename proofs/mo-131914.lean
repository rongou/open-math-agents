import OMAStatements.S_mo_131914
import Mathlib
namespace OMA.S_mo_131914
open Finset

theorem fsq : ∀ (n : ℕ) (f : Fin n → ℚ), finSumQ n f = ∑ i, f i
  | 0, f => by simp [finSumQ]
  | n + 1, f => by rw [finSumQ, fsq n, Fin.sum_univ_succ]

variable {n : ℕ}

theorem comm3 (F : Fin n → Fin n → Fin n → ℚ) :
    ∑ c, ∑ a, ∑ b, F c a b = ∑ b, ∑ c, ∑ a, F c a b :=
  (sum_congr rfl fun c _ => sum_comm).trans sum_comm

theorem comm4 (F : Fin n → Fin n → Fin n → Fin n → ℚ) :
    ∑ m, ∑ a, ∑ c, ∑ r, F m a c r = ∑ r, ∑ a, ∑ c, ∑ m, F m a c r :=
  ((sum_congr rfl fun m _ => comm3 (fun a c r => F m a c r)).trans sum_comm).trans
    (sum_congr rfl fun r _ => (comm3 (fun a c m => F m a c r)).symm)

theorem perm5 (F : Fin n → Fin n → Fin n → Fin n → Fin n → ℚ) :
    ∑ l, ∑ r, ∑ a, ∑ b, ∑ c, F l r a b c = ∑ a, ∑ c, ∑ l, ∑ b, ∑ r, F l r a b c := by
  calc ∑ l, ∑ r, ∑ a, ∑ b, ∑ c, F l r a b c = ∑ l, ∑ a, ∑ r, ∑ b, ∑ c, F l r a b c :=
        sum_congr rfl fun l _ => sum_comm
    _ = ∑ a, ∑ l, ∑ r, ∑ b, ∑ c, F l r a b c := sum_comm
    _ = ∑ a, ∑ l, ∑ r, ∑ c, ∑ b, F l r a b c :=
        sum_congr rfl fun a _ => sum_congr rfl fun l _ => sum_congr rfl fun r _ => sum_comm
    _ = ∑ a, ∑ l, ∑ c, ∑ r, ∑ b, F l r a b c :=
        sum_congr rfl fun a _ => sum_congr rfl fun l _ => sum_comm
    _ = ∑ a, ∑ c, ∑ l, ∑ r, ∑ b, F l r a b c := sum_congr rfl fun a _ => sum_comm
    _ = ∑ a, ∑ c, ∑ l, ∑ b, ∑ r, F l r a b c :=
        sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_congr rfl fun l _ => sum_comm

theorem perm5a (F : Fin n → Fin n → Fin n → Fin n → Fin n → ℚ) :
    ∑ r, ∑ a, ∑ b, ∑ c, ∑ m, F r a b c m = ∑ m, ∑ r, ∑ b, ∑ a, ∑ c, F r a b c m := by
  calc ∑ r, ∑ a, ∑ b, ∑ c, ∑ m, F r a b c m = ∑ r, ∑ a, ∑ b, ∑ m, ∑ c, F r a b c m :=
        sum_congr rfl fun r _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm
    _ = ∑ r, ∑ a, ∑ m, ∑ b, ∑ c, F r a b c m :=
        sum_congr rfl fun r _ => sum_congr rfl fun a _ => sum_comm
    _ = ∑ r, ∑ m, ∑ a, ∑ b, ∑ c, F r a b c m := sum_congr rfl fun r _ => sum_comm
    _ = ∑ m, ∑ r, ∑ a, ∑ b, ∑ c, F r a b c m := sum_comm
    _ = ∑ m, ∑ r, ∑ b, ∑ a, ∑ c, F r a b c m :=
        sum_congr rfl fun m _ => sum_congr rfl fun r _ => sum_comm

theorem contr2 (A B : Fin n → Fin n → ℚ) (hAB : ∀ i j, ∑ m, A i m * B m j = kronecker i j)
    (F : Fin n → Fin n → ℚ) :
    ∑ m, ∑ b, ∑ c, A b m * B m c * F b c = ∑ b, F b b := by
  refine (comm3 (fun b c m => A b m * B m c * F b c)).symm.trans ?_
  calc ∑ b, ∑ c, ∑ m, A b m * B m c * F b c = ∑ b, ∑ c, kronecker b c * F b c := by
        refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
        rw [← sum_mul, hAB]
    _ = ∑ b, F b b := by
        refine sum_congr rfl fun b _ => ?_
        simp [kronecker, ite_mul, sum_ite_eq]

theorem contr (A B : Fin n → Fin n → ℚ) (hAB : ∀ i j, ∑ m, A i m * B m j = kronecker i j)
    (X Y : Fin n → ℚ) :
    ∑ m, (∑ b, A b m * X b) * (∑ c, B m c * Y c) = ∑ b, X b * Y b := by
  refine Eq.trans ?_ (contr2 A B hAB (fun b c => X b * Y c))
  refine sum_congr rfl fun m _ => ?_
  rw [sum_mul_sum]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

theorem p20_eq (Q T : Fin n → Fin n → ℚ) (k m : Fin n) :
    pullTensor20 Q T k m = ∑ b, Q m b * ∑ a, Q k a * T a b := by
  simp only [pullTensor20, fsq]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun a _ => by ring

theorem p20_first (Q T : Fin n → Fin n → ℚ) (k m : Fin n) :
    pullTensor20 Q T k m = ∑ a, Q k a * ∑ b, Q m b * T a b := by
  simp only [pullTensor20, fsq]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

theorem p02_eq (P T : Fin n → Fin n → ℚ) (i k : Fin n) :
    pullTensor02 P T i k = ∑ b, P b k * ∑ a, P a i * T a b := by
  simp only [pullTensor02, fsq]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun a _ => by ring

theorem pdg_last (P : Fin n → Fin n → ℚ) (dg : Fin n → Fin n → Fin n → ℚ) (x y z : Fin n) :
    pullDG P dg x y z = ∑ b, P b z * ∑ c, ∑ a, P c x * P a y * dg c a b := by
  simp only [pullDG, fsq]
  refine (comm3 _).trans ?_
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun a _ => by ring

theorem pdg_first (P : Fin n → Fin n → ℚ) (dg : Fin n → Fin n → Fin n → ℚ) (x y z : Fin n) :
    pullDG P dg x y z = ∑ c, P c x * ∑ a, ∑ b, P a y * P b z * dg c a b := by
  simp only [pullDG, fsq]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

theorem Dsum (P : Fin n → Fin n → ℚ) (dg : Fin n → Fin n → Fin n → ℚ) (i j m : Fin n) :
    pullDG P dg i j m + pullDG P dg j i m - pullDG P dg m i j =
      ∑ b, P b m * ∑ a, ∑ c, P a i * P c j * (dg a c b + dg c a b - dg b a c) := by
  rw [pdg_last P dg i j m, pdg_last P dg j i m, pdg_first P dg m i j, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_add, ← mul_sub]
  congr 1
  have h2 : ∑ c, ∑ a, P c j * P a i * dg c a b = ∑ a, ∑ c, P c j * P a i * dg c a b := sum_comm
  rw [h2, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun c _ => by ring

theorem chris_pull (P Q : Fin n → Fin n → ℚ)
    (hPQ : ∀ i j, ∑ m, P i m * Q m j = kronecker i j)
    (ginv : Fin n → Fin n → ℚ) (dg : Fin n → Fin n → Fin n → ℚ) (k i j : Fin n) :
    christoffel (pullTensor20 Q ginv) (pullDG P dg) k i j =
      pullTensor12 P Q (christoffel ginv dg) k i j := by
  simp only [christoffel, pullTensor12, fsq]
  have hL : ∑ m, pullTensor20 Q ginv k m *
      (pullDG P dg i j m + pullDG P dg j i m - pullDG P dg m i j) =
      ∑ b, (∑ a, ∑ c, P a i * P c j * (dg a c b + dg c a b - dg b a c)) *
        ∑ r, Q k r * ginv r b := by
    simp only [p20_eq, Dsum]
    refine (sum_congr rfl fun m _ => mul_comm _ _).trans ?_
    exact contr P Q hPQ _ _
  rw [hL]
  calc (1 / 2 : ℚ) * ∑ b, (∑ a, ∑ c, P a i * P c j * (dg a c b + dg c a b - dg b a c)) *
        ∑ r, Q k r * ginv r b
      = ∑ b, ∑ a, ∑ c, ∑ r, Q k r * P a i * P c j *
          ((1 / 2 : ℚ) * (ginv r b * (dg a c b + dg c a b - dg b a c))) := by
        rw [mul_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_mul, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_mul, mul_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun r _ => by ring
    _ = ∑ r, ∑ a, ∑ c, ∑ b, Q k r * P a i * P c j *
          ((1 / 2 : ℚ) * (ginv r b * (dg a c b + dg c a b - dg b a c))) := comm4 _
    _ = _ := by
        refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
        rw [mul_sum, mul_sum]

theorem riem_pull (P Q : Fin n → Fin n → ℚ)
    (hPQ : ∀ i j, ∑ m, P i m * Q m j = kronecker i j)
    (G : Fin n → Fin n → Fin n → ℚ) (dgamma : Fin n → Fin n → Fin n → Fin n → ℚ)
    (l i j k : Fin n) :
    riemannTensor (pullTensor12 P Q G)
      (fun d r a b => pullTensor13 P Q (fun r' a' b' c' => dgamma b' r' a' c') r a d b)
      l i j k = pullTensor13 P Q (riemannTensor G dgamma) l i j k := by
  have GG : ∀ j k : Fin n, ∑ m, pullTensor12 P Q G l j m * pullTensor12 P Q G m i k =
      ∑ r, ∑ a, ∑ b, ∑ c, Q l r * P a i * P b j * P c k * ∑ m, G r b m * G m a c := by
    intro j k
    have h1 : ∀ m, pullTensor12 P Q G l j m = ∑ b, P b m * ∑ r, ∑ a, Q l r * P a j * G r a b := by
      intro m
      simp only [pullTensor12, fsq]
      refine (comm3 _).trans ?_
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by ring
    have h2 : ∀ m, pullTensor12 P Q G m i k = ∑ r, Q m r * ∑ a, ∑ b, P a i * P b k * G r a b := by
      intro m
      simp only [pullTensor12, fsq]
      refine sum_congr rfl fun r _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun b _ => by ring
    simp only [h1, h2]
    refine (contr P Q hPQ _ _).trans ?_
    calc ∑ m, (∑ r, ∑ b, Q l r * P b j * G r b m) * (∑ a, ∑ c, P a i * P c k * G m a c)
        = ∑ m, ∑ r, ∑ b, ∑ a, ∑ c, Q l r * P a i * P b j * P c k * (G r b m * G m a c) := by
          refine sum_congr rfl fun m _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun r _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun b _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun c _ => by ring
      _ = ∑ r, ∑ a, ∑ b, ∑ c, ∑ m, Q l r * P a i * P b j * P c k * (G r b m * G m a c) :=
          (perm5a _).symm
      _ = _ := by
          refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
            sum_congr rfl fun c _ => ?_
          rw [mul_sum]
  have hR : pullTensor13 P Q (riemannTensor G dgamma) l i j k =
      (∑ r, ∑ a, ∑ b, ∑ c, Q l r * P a i * P b j * P c k * dgamma b r a c) -
      (∑ r, ∑ a, ∑ b, ∑ c, Q l r * P a i * P b j * P c k * dgamma c r a b) +
      ((∑ r, ∑ a, ∑ b, ∑ c, Q l r * P a i * P b j * P c k * ∑ m, G r b m * G m a c) -
       (∑ r, ∑ a, ∑ b, ∑ c, Q l r * P a i * P b j * P c k * ∑ m, G r c m * G m a b)) := by
    simp only [pullTensor13, riemannTensor, fsq]
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
      sum_congr rfl fun c _ => ?_
    rw [sum_sub_distrib]; ring
  have hsw : ∀ H : Fin n → Fin n → Fin n → Fin n → ℚ,
      ∑ r, ∑ a, ∑ b, ∑ c, Q l r * P a i * P b k * P c j * H r a b c =
      ∑ r, ∑ a, ∑ b, ∑ c, Q l r * P a i * P b j * P c k * H r a c b := by
    intro H
    refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun b _ => by ring
  rw [hR]
  simp only [riemannTensor, fsq]
  rw [sum_sub_distrib, GG j k, GG k j]
  simp only [pullTensor13, fsq]
  rw [hsw (fun r a b c => dgamma b r a c), hsw (fun r a b c => ∑ m, G r b m * G m a c)]

theorem ric_pull (P Q : Fin n → Fin n → ℚ)
    (hPQ : ∀ i j, ∑ m, P i m * Q m j = kronecker i j)
    (G : Fin n → Fin n → Fin n → ℚ) (dgamma : Fin n → Fin n → Fin n → Fin n → ℚ)
    (i k : Fin n) :
    ricciTensor (pullTensor12 P Q G)
      (fun d r a b => pullTensor13 P Q (fun r' a' b' c' => dgamma b' r' a' c') r a d b) i k =
    pullTensor02 P (ricciTensor G dgamma) i k := by
  simp only [ricciTensor, fsq, riem_pull P Q hPQ]
  simp only [pullTensor13, pullTensor02, fsq]
  refine (perm5 _).trans ?_
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  calc ∑ l, ∑ b, ∑ r, Q l r * P a i * P b l * P c k * riemannTensor G dgamma r a b c
      = ∑ l, ∑ b, ∑ r, P b l * Q l r * (P a i * P c k * riemannTensor G dgamma r a b c) :=
        sum_congr rfl fun l _ => sum_congr rfl fun b _ => sum_congr rfl fun r _ => by ring
    _ = ∑ b, P a i * P c k * riemannTensor G dgamma b a b c :=
        contr2 P Q hPQ (fun b r => P a i * P c k * riemannTensor G dgamma r a b c)
    _ = _ := by simp only [ricciTensor, fsq, mul_sum]

end OMA.S_mo_131914

open Finset OMA.S_mo_131914 in
/-- Christoffel symbols, Riemann, Ricci are invariant under constant rescaling of the metric (scalar curvature scales by c⁻¹), Ricci-flow speed rescales accordingly, all of these are natural under an invertible linear change of coordinates, and the linear-in-time flow has constant derivative. -/
theorem OMA.solution : type_of% @OMA.S_mo_131914.main := by
  refine ⟨fun n c ginv dg dgamma hc => ?_, fun n c a gDot ric hc hg => ?_,
    fun n P Q g ginv dg dgamma hPQ hQP => ?_, fun n c lam g0 => ?_⟩
  · have hch : ∀ k i j, christoffel (fun a b => c⁻¹ * ginv a b) (fun r a b => c * dg r a b) k i j =
        christoffel ginv dg k i j := by
      intro k i j
      simp only [christoffel, fsq]
      congr 1
      refine sum_congr rfl fun m _ => ?_
      field_simp
      try ring
    have hch' : christoffel (fun a b => c⁻¹ * ginv a b) (fun r a b => c * dg r a b) =
        christoffel ginv dg := funext fun k => funext fun i => funext fun j => hch k i j
    refine ⟨hch, fun l i j k => by rw [hch'], fun i k => by rw [hch'], ?_⟩
    rw [hch']
    simp only [scalarCurv, fsq]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  · refine ⟨fun i j => by rw [hg]; field_simp, fun ⟨i, j, hij⟩ h => ?_⟩
    have h1 := h i j
    rw [hg] at h1
    have h2 : (c * a - 1) * (-2 * ric i j) = 0 := by linear_combination h1
    have h3 : c * a = 1 := by
      have := (mul_eq_zero.1 h2).resolve_right (by intro h; apply hij; linarith)
      linarith
    calc a = c⁻¹ * (c * a) := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      _ = c⁻¹ := by rw [h3, mul_one]
  · have hPQ' : ∀ i j, ∑ m, P i m * Q m j = kronecker i j := fun i j => by
      rw [← hPQ i j]; simp only [matMul, fsq]
    have hQP' : ∀ i j, ∑ m, Q i m * P m j = kronecker i j := fun i j => by
      rw [← hQP i j]; simp only [matMul, fsq]
    refine ⟨fun hg i j => ?_, chris_pull P Q hPQ' ginv dg, fun l i j k => ?_, fun i k => ?_⟩
    · have hg' : ∀ i j, ∑ m, g i m * ginv m j = kronecker i j := fun i j => by
        rw [← hg i j]; simp only [matMul, fsq]
      simp only [matMul, fsq, p02_eq, p20_first]
      refine (contr P Q hPQ' _ _).trans ?_
      calc ∑ b, (∑ a, P a i * g a b) * (∑ c, Q j c * ginv b c)
          = ∑ b, ∑ a, ∑ c, (P a i * Q j c) * (g a b * ginv b c) := by
            refine sum_congr rfl fun b _ => ?_
            rw [sum_mul_sum]
            exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
        _ = ∑ a, ∑ c, ∑ b, (P a i * Q j c) * (g a b * ginv b c) :=
            (comm3 (fun a c b => (P a i * Q j c) * (g a b * ginv b c))).symm
        _ = ∑ a, ∑ c, (P a i * Q j c) * kronecker a c := by
            refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
            rw [← mul_sum, hg']
        _ = ∑ a, Q j a * P a i := by
            refine sum_congr rfl fun a _ => ?_
            simp [kronecker, mul_ite, sum_ite_eq, mul_comm]
        _ = kronecker i j := by
            rw [hQP' j i]; simp only [kronecker, eq_comm]
    · rw [riem_pull P Q hPQ']
    · rw [ric_pull P Q hPQ']
  · intro gFlow i j k
    rcases k with _ | k <;> simp [dtPoly, gFlow] <;> ring
