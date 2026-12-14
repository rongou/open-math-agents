import OMAStatements.S_mo_204613
import Mathlib

namespace OMA.Aux204613
open Finset OMA.S_mo_204613 Equiv

theorem sumRange (n : ℕ) : ∀ A : Finset ℕ, A.card = n →
    ∑ i ∈ range n, i ≤ ∑ i ∈ A, i ∧ (∑ i ∈ A, i = ∑ i ∈ range n, i → A = range n) := by
  induction n with
  | zero => intro A hA; simp [card_eq_zero.mp hA]
  | succ n ih =>
    intro A hA
    have hne : A.Nonempty := by rw [← card_pos]; omega
    set m := A.max' hne
    have hmA : m ∈ A := A.max'_mem hne
    have hA' : (A.erase m).card = n := by rw [card_erase_of_mem hmA]; omega
    have hsub : A ⊆ range (m+1) := fun x hx => mem_range.2 (Nat.lt_succ_of_le (A.le_max' x hx))
    have hm : n ≤ m := by have := card_le_card hsub; simp at this; omega
    obtain ⟨h1, h2⟩ := ih _ hA'
    have hsum : ∑ i ∈ A, i = ∑ i ∈ A.erase m, i + m := (sum_erase_add A (fun i => i) hmA).symm
    rw [sum_range_succ, hsum]
    refine ⟨by omega, fun h => ?_⟩
    have e1 : ∑ i ∈ A.erase m, i = ∑ i ∈ range n, i := by omega
    have e2 : m = n := by omega
    have := h2 e1
    rw [range_add_one, ← this, ← e2, insert_erase hmA]

variable {r : ℕ} {μ : YoungDiagram}

theorem memOfInj (T : Fin r ≃ μ.cells) (g : Perm (Fin r))
    (hinj : ∀ i j, (T i : ℕ × ℕ).2 = (T j : ℕ × ℕ).2 →
      (T (g i) : ℕ × ℕ).1 = (T (g j) : ℕ × ℕ).1 → i = j) (j : Fin r) :
    ((T (g j) : ℕ × ℕ).1, (T j : ℕ × ℕ).2) ∈ μ := by
  classical
  set R : Fin r → ℕ := fun j => (T j : ℕ × ℕ).1 with hR
  set C : Fin r → ℕ := fun j => (T j : ℕ × ℕ).2 with hC
  have hTinj : ∀ i k, C i = C k → R i = R k → i = k := by
    intro i k h1 h2
    apply T.injective; apply Subtype.ext; exact Prod.ext h2 h1
  set F : ℕ → Finset (Fin r) := fun c => univ.filter (fun j => C j = c) with hF
  have hB : ∀ c, (F c).image R = range (μ.colLen c) := by
    intro c; ext ρ
    simp only [hF, mem_image, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [← YoungDiagram.mem_iff_lt_colLen]
      have := (T k).2
      rw [← hk]
      exact (YoungDiagram.mem_cells _).1 this
    · intro h
      have hm : (ρ, c) ∈ μ.cells := YoungDiagram.mem_iff_lt_colLen.2 h
      refine ⟨T.symm ⟨(ρ, c), hm⟩, ?_, ?_⟩
      · simp [hC]
      · simp [hR]
  have hBcard : ∀ c, (F c).card = μ.colLen c := by
    intro c
    rw [← card_range (μ.colLen c), ← hB c, card_image_of_injOn]
    intro i hi k hk h
    simp only [hF, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hk
    exact hTinj i k (hi.trans hk.symm) h
  have hAcard : ∀ c, ((F c).image (fun k => R (g k))).card = μ.colLen c := by
    intro c
    rw [← hBcard c, card_image_of_injOn]
    intro i hi k hk h
    simp only [hF, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hk
    exact hinj i k (hi.trans hk.symm) h
  set cols := univ.image C with hcols
  have hmaps : ∀ k ∈ (univ : Finset (Fin r)), C k ∈ cols := by
    intro k _; simp [hcols]
  have s1 : ∑ k, R (g k) = ∑ c ∈ cols, ∑ ρ ∈ (F c).image (fun k => R (g k)), ρ := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    apply sum_congr rfl; intro c _
    rw [sum_image]
    intro i hi k hk h
    simp only [hF, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hk
    exact hinj i k (hi.trans hk.symm) h
  have s2 : ∑ k, R k = ∑ c ∈ cols, ∑ ρ ∈ range (μ.colLen c), ρ := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    apply sum_congr rfl; intro c _
    rw [← hB c, sum_image]
    intro i hi k hk h
    simp only [hF, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hk
    exact hTinj i k (hi.trans hk.symm) h
  have s3 : ∑ k, R (g k) = ∑ k, R k := Equiv.sum_comp g R
  rw [s1, s2] at s3
  have hle : ∀ c ∈ cols, ∑ ρ ∈ range (μ.colLen c), ρ ≤
      ∑ ρ ∈ (F c).image (fun k => R (g k)), ρ := fun c _ => (sumRange _ _ (hAcard c)).1
  have heq := (sum_eq_sum_iff_of_le hle).1 s3.symm
  have hc : C j ∈ cols := hmaps j (mem_univ _)
  have hA := (sumRange _ _ (hAcard (C j))).2 (heq _ hc).symm
  have : R (g j) ∈ (F (C j)).image (fun k => R (g k)) := by
    apply mem_image.2; exact ⟨j, by simp [hF], rfl⟩
  rw [hA, mem_range] at this
  exact YoungDiagram.mem_iff_lt_colLen.2 this

theorem existsPQ (T : Fin r ≃ μ.cells) (g : Perm (Fin r))
    (hinj : ∀ i j, (T i : ℕ × ℕ).2 = (T j : ℕ × ℕ).2 →
      (T (g i) : ℕ × ℕ).1 = (T (g j) : ℕ × ℕ).1 → i = j) :
    ∃ p ∈ rowPerms T, ∃ q ∈ colPerms T, g = p * q := by
  classical
  set f : Fin r → Fin r := fun j => T.symm ⟨_, memOfInj T g hinj j⟩ with hf
  have hfT : ∀ j, (T (f j) : ℕ × ℕ) = ((T (g j) : ℕ × ℕ).1, (T j : ℕ × ℕ).2) := by
    intro j; simp [hf]
  have hfi : Function.Injective f := by
    intro i j h
    have := congrArg (fun k => (T k : ℕ × ℕ)) h
    simp only [hfT, Prod.mk.injEq] at this
    exact hinj i j this.2 this.1
  set q : Perm (Fin r) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi) with hq
  have hqa : ∀ j, q j = f j := fun j => rfl
  refine ⟨g * q⁻¹, ?_, q, ?_, by group⟩
  · simp only [rowPerms, mem_filter, mem_univ, true_and]
    intro i
    obtain ⟨k, rfl⟩ := q.surjective i
    have hk : q⁻¹ (q k) = k := by simp
    rw [Perm.mul_apply, hk, hqa, hfT]
  · simp only [colPerms, mem_filter, mem_univ, true_and]
    intro i; simp only [hqa, hfT]

theorem badPair (T : Fin r ≃ μ.cells) (g : Perm (Fin r))
    (hg : ∀ p ∈ rowPerms T, ∀ q ∈ colPerms T, g ≠ p * q) :
    ∃ i j, i ≠ j ∧ (T i : ℕ × ℕ).2 = (T j : ℕ × ℕ).2 ∧
      (T (g i) : ℕ × ℕ).1 = (T (g j) : ℕ × ℕ).1 := by
  by_contra h
  push Not at h
  obtain ⟨p, hp, q, hq, e⟩ := existsPQ T g (fun i j h1 h2 => by
    by_contra hne; exact h i j hne h1 h2)
  exact hg p hp q hq e

end OMA.Aux204613

namespace OMA.Aux204613
open Finset OMA.S_mo_204613 Equiv

variable {r : ℕ} {μ : YoungDiagram}

theorem memRow (T : Fin r ≃ μ.cells) (σ : Perm (Fin r)) :
    σ ∈ rowPerms T ↔ ∀ i, (T (σ i) : ℕ × ℕ).1 = (T i : ℕ × ℕ).1 := by
  simp [rowPerms]

theorem memCol (T : Fin r ≃ μ.cells) (σ : Perm (Fin r)) :
    σ ∈ colPerms T ↔ ∀ i, (T (σ i) : ℕ × ℕ).2 = (T i : ℕ × ℕ).2 := by
  simp [colPerms]

theorem row_mul (T : Fin r ≃ μ.cells) {a b : Perm (Fin r)} (ha : a ∈ rowPerms T)
    (hb : b ∈ rowPerms T) : a * b ∈ rowPerms T := by
  rw [memRow] at *; intro i; simp only [Perm.mul_apply]; rw [ha, hb]

theorem row_inv (T : Fin r ≃ μ.cells) {a : Perm (Fin r)} (ha : a ∈ rowPerms T) :
    a⁻¹ ∈ rowPerms T := by
  rw [memRow] at *; intro i
  have := ha (a⁻¹ i); rw [show a (a⁻¹ i) = i by simp] at this; exact this.symm

theorem col_mul (T : Fin r ≃ μ.cells) {a b : Perm (Fin r)} (ha : a ∈ colPerms T)
    (hb : b ∈ colPerms T) : a * b ∈ colPerms T := by
  rw [memCol] at *; intro i; simp only [Perm.mul_apply]; rw [ha, hb]

theorem col_inv (T : Fin r ≃ μ.cells) {a : Perm (Fin r)} (ha : a ∈ colPerms T) :
    a⁻¹ ∈ colPerms T := by
  rw [memCol] at *; intro i
  have := ha (a⁻¹ i); rw [show a (a⁻¹ i) = i by simp] at this; exact this.symm

theorem rowcol_one (T : Fin r ≃ μ.cells) {a : Perm (Fin r)} (h1 : a ∈ rowPerms T)
    (h2 : a ∈ colPerms T) : a = 1 := by
  rw [memRow] at h1; rw [memCol] at h2
  ext i; simp only [Perm.one_apply]
  have : T (a i) = T i := Subtype.ext (Prod.ext (h1 i) (h2 i))
  rw [T.injective this]

theorem pq_inj (T : Fin r ≃ μ.cells) {p p' q q' : Perm (Fin r)} (hp : p ∈ rowPerms T)
    (hp' : p' ∈ rowPerms T) (hq : q ∈ colPerms T) (hq' : q' ∈ colPerms T)
    (h : p * q = p' * q') : p = p' := by
  have e : p'⁻¹ * p = q' * q⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h]; group
  have h1 : p'⁻¹ * p ∈ rowPerms T := row_mul T (row_inv T hp') hp
  have h2 : p'⁻¹ * p ∈ colPerms T := by rw [e]; exact col_mul T hq' (col_inv T hq)
  have := rowcol_one T h1 h2
  rw [inv_mul_eq_one] at this; exact this.symm

theorem coeff_c (T : Fin r ≃ μ.cells) (g : Perm (Fin r)) :
    (youngSym T).coeff g = ∑ p ∈ rowPerms T, ∑ q ∈ colPerms T,
      if p * q = g then ((Perm.sign q : ℤ) : ℂ) else 0 := by
  classical
  simp only [youngSym, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem part1 (T : Fin r ≃ μ.cells) : ∀ p ∈ rowPerms T, ∀ q ∈ colPerms T,
    (youngSym T).coeff (p * q) = ((Perm.sign q : ℤ) : ℂ) := by
  classical
  intro p hp q hq
  rw [coeff_c, sum_eq_single p, sum_eq_single q]
  · simp
  · intro b hb hne
    rw [if_neg]; intro h
    exact hne (mul_left_cancel h)
  · intro h; exact absurd hq h
  · intro b hb hne
    apply sum_eq_zero; intro b' hb'
    rw [if_neg]; intro h
    exact hne (pq_inj T hb hp hb' hq h)
  · intro h; exact absurd hp h

theorem part2 (T : Fin r ≃ μ.cells) : ∀ g : Perm (Fin r),
    (∀ p ∈ rowPerms T, ∀ q ∈ colPerms T, g ≠ p * q) → (youngSym T).coeff g = 0 := by
  classical
  intro g hg
  rw [coeff_c]
  apply sum_eq_zero; intro p hp; apply sum_eq_zero; intro q hq
  rw [if_neg]; intro h; exact hg p hp q hq h.symm

theorem left_inv (T : Fin r ≃ μ.cells) {p : Perm (Fin r)} (hp : p ∈ rowPerms T) :
    MonoidAlgebra.single p (1 : ℂ) * youngSym T = youngSym T := by
  simp only [youngSym, mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  apply sum_nbij' (fun x => p * x) (fun x => p⁻¹ * x)
  · intro a ha; exact row_mul T hp ha
  · intro a ha; exact row_mul T (row_inv T hp) ha
  · intro a _; simp
  · intro a _; simp
  · intro a _; simp only [mul_assoc]

theorem right_inv (T : Fin r ≃ μ.cells) {q : Perm (Fin r)} (hq : q ∈ colPerms T) :
    youngSym T * MonoidAlgebra.single q (1 : ℂ) = ((Perm.sign q : ℤ) : ℂ) • youngSym T := by
  simp only [youngSym, sum_mul, smul_sum, MonoidAlgebra.single_mul_single, mul_one,
    MonoidAlgebra.smul_single, smul_eq_mul]
  apply sum_congr rfl; intro p _
  apply sum_nbij' (fun x => x * q) (fun x => x * q⁻¹)
  · intro a ha; exact col_mul T ha hq
  · intro a ha; exact col_mul T ha (col_inv T hq)
  · intro a _; simp
  · intro a _; simp
  · intro a _
    simp only [mul_assoc]
    congr 1
    rw [Perm.sign_mul]
    have : Perm.sign q * Perm.sign q = 1 := Int.units_mul_self _
    calc ((Perm.sign a : ℤ) : ℂ) = ((Perm.sign q * (Perm.sign a * Perm.sign q) : ℤˣ) : ℤ) := by
          congr 2; rw [mul_comm (Perm.sign a), ← mul_assoc, this, one_mul]
      _ = _ := by push_cast; ring

theorem keyK (T : Fin r ≃ μ.cells) (y : MonoidAlgebra ℂ (Perm (Fin r)))
    (hl : ∀ p ∈ rowPerms T, MonoidAlgebra.single p (1 : ℂ) * y = y)
    (hr : ∀ q ∈ colPerms T, y * MonoidAlgebra.single q (1 : ℂ) = ((Perm.sign q : ℤ) : ℂ) • y) :
    y = y.coeff 1 • youngSym T := by
  have L : ∀ p ∈ rowPerms T, ∀ h, y.coeff h = y.coeff (p⁻¹ * h) := by
    intro p hp h
    have := congrArg (fun z => z.coeff h) (hl p hp)
    simp only [MonoidAlgebra.coeff_single_mul_apply, one_mul] at this
    exact this.symm
  have Rr : ∀ q ∈ colPerms T, ∀ h, y.coeff (h * q⁻¹) = ((Perm.sign q : ℤ) : ℂ) * y.coeff h := by
    intro q hq h
    have := congrArg (fun z => z.coeff h) (hr q hq)
    simp only [MonoidAlgebra.coeff_mul_single_apply,
      mul_one, MonoidAlgebra.coeff_smul_apply, smul_eq_mul] at this
    exact this
  ext g
  rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  by_cases hg : ∃ p ∈ rowPerms T, ∃ q ∈ colPerms T, g = p * q
  · obtain ⟨p, hp, q, hq, rfl⟩ := hg
    rw [part1 T p hp q hq, L p hp, inv_mul_cancel_left]
    have h1 := Rr q hq q
    rw [mul_inv_cancel] at h1
    have hs : ((Perm.sign q : ℤ) : ℂ) * ((Perm.sign q : ℤ) : ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    calc y.coeff q = ((Perm.sign q : ℤ) : ℂ) * ((Perm.sign q : ℤ) : ℂ) * y.coeff q := by
          rw [hs, one_mul]
      _ = _ := by rw [mul_assoc, ← h1, mul_comm]
  · push Not at hg
    rw [part2 T g hg, mul_zero]
    obtain ⟨i, j, hij, hc, hrw⟩ := badPair T g hg
    have ht : Equiv.swap (g i) (g j) ∈ rowPerms T := by
      rw [memRow]; intro k
      rcases eq_or_ne k (g i) with rfl | h1
      · rw [swap_apply_left]; exact hrw.symm
      rcases eq_or_ne k (g j) with rfl | h2
      · rw [swap_apply_right]; exact hrw
      rw [swap_apply_of_ne_of_ne h1 h2]
    have hu : Equiv.swap i j ∈ colPerms T := by
      rw [memCol]; intro k
      rcases eq_or_ne k i with rfl | h1
      · rw [swap_apply_left]; exact hc.symm
      rcases eq_or_ne k j with rfl | h2
      · rw [swap_apply_right]; exact hc
      rw [swap_apply_of_ne_of_ne h1 h2]
    have hcomm : g * Equiv.swap i j = Equiv.swap (g i) (g j) * g := mul_swap_eq_swap_mul g i j
    have e1 := L _ ht g
    have e2 := Rr _ hu g
    rw [swap_inv] at e1 e2
    rw [hcomm, ← e1, Perm.sign_swap hij] at e2
    have : (2 : ℂ) * y.coeff g = 0 := by
      have : y.coeff g = -y.coeff g := by simpa using e2
      linear_combination this
    simpa using this

theorem trace_comm (x y : MonoidAlgebra ℂ (Perm (Fin r))) :
    (x * y).coeff 1 = (y * x).coeff 1 := by
  rw [MonoidAlgebra.coeff_mul_apply_left, MonoidAlgebra.coeff_mul_apply_left,
    Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
  rw [← Equiv.sum_comp (Equiv.inv (Perm (Fin r)))]
  apply sum_congr rfl; intro h _
  simp [mul_comm]

theorem solution0 : ∀ {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells),
    (∀ p ∈ rowPerms T, ∀ q ∈ colPerms T,
        (youngSym T).coeff (p * q) = ((Equiv.Perm.sign q : ℤ) : ℂ)) ∧
    (∀ g : Equiv.Perm (Fin r), (∀ p ∈ rowPerms T, ∀ q ∈ colPerms T, g ≠ p * q) →
        (youngSym T).coeff g = 0) ∧
    ∀ x : MonoidAlgebra ℂ (Equiv.Perm (Fin r)),
      youngSym T * x * youngSym T =
        ((youngSym T * youngSym T).coeff 1 * ∑ g, x.coeff g * (youngSym T).coeff g⁻¹) •
          youngSym T := by
  intro r μ T
  refine ⟨part1 T, part2 T, fun x => ?_⟩
  set c := youngSym T with hcdef
  have inv3 : ∀ z, (∀ p ∈ rowPerms T, MonoidAlgebra.single p (1 : ℂ) * (c * z * c) = c * z * c) ∧
      (∀ q ∈ colPerms T, c * z * c * MonoidAlgebra.single q (1 : ℂ) =
        ((Perm.sign q : ℤ) : ℂ) • (c * z * c)) := by
    intro z
    refine ⟨fun p hp => ?_, fun q hq => ?_⟩
    · rw [← mul_assoc, ← mul_assoc, left_inv T hp]
    · rw [mul_assoc, right_inv T hq, mul_smul_comm]
  have hcc : c * c = (c * c).coeff 1 • c := by
    have h := keyK T (c * 1 * c) (inv3 1).1 (inv3 1).2
    simpa using h
  have hcxc := keyK T (c * x * c) (inv3 x).1 (inv3 x).2
  rw [hcxc]
  congr 1
  have htr : (x * c).coeff 1 = ∑ g, x.coeff g * c.coeff g⁻¹ := by
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)]
    simp
  have h2 : (x * (c * c)).coeff 1 = (c * c).coeff 1 * (x * c).coeff 1 := by
    conv_lhs => rw [hcc]
    rw [mul_smul_comm, MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  rw [← htr, mul_assoc, trace_comm, mul_assoc, h2]

end OMA.Aux204613

theorem OMA.solution : type_of% @OMA.S_mo_204613.main := OMA.Aux204613.solution0
