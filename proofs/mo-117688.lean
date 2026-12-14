import OMAStatements.S_mo_117688
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

namespace OMA.P_mo_117688

open OMA.S_mo_117688

/-! ### Section 1: Basic algebra of the complexification V × V -/

private lemma cSmul_zero_right {V : Type} [AddCommGroup V] [Module ℝ V] (c : ℂ) :
    cSmul c ((0 : V), (0 : V)) = (0, 0) := by
  simp [cSmul]

private lemma cSmul_add {V : Type} [AddCommGroup V] [Module ℝ V] (c : ℂ) (z w : V × V) :
    cSmul c (cAdd z w) = cAdd (cSmul c z) (cSmul c w) := by
  ext <;> (simp only [cSmul, cAdd, smul_add]; abel)

private lemma cSmul_cSmul {V : Type} [AddCommGroup V] [Module ℝ V] (a b : ℂ) (z : V × V) :
    cSmul a (cSmul b z) = cSmul (a * b) z := by
  ext <;> (simp only [cSmul, Complex.mul_re, Complex.mul_im, smul_sub, smul_add, smul_smul,
      sub_smul, add_smul]; abel)

private lemma cSmul_real {V : Type} [AddCommGroup V] [Module ℝ V] (a : ℝ) (z : V × V) :
    cSmul (a : ℂ) z = (a • z.1, a • z.2) := by
  ext <;> simp [cSmul]

private lemma cConj_cSmul {V : Type} [AddCommGroup V] [Module ℝ V] (c : ℂ) (z : V × V) :
    cConj (cSmul c z) = cSmul (starRingEnd ℂ c) (cConj z) := by
  ext
  · simp [cConj, cSmul, smul_neg]
  · simp [cConj, cSmul, smul_neg]; abel

private lemma cConj_cSum {V : Type} [AddCommGroup V] {m : ℕ} (f : Fin m → V × V) :
    cConj (cSum f) = cSum (fun i => cConj (f i)) := by
  ext
  · simp [cConj, cSum]
  · simp [cConj, cSum, Finset.sum_neg_distrib]

private lemma smul_sum_fin {V : Type} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (a : ℝ) (f : Fin m → V) :
    a • Finset.univ.sum f = Finset.univ.sum (fun i => a • f i) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, smul_add, ih (fun i => f i.castSucc), Fin.sum_univ_castSucc]

private lemma cSmul_cSum {V : Type} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (c : ℂ) (f : Fin m → V × V) :
    cSmul c (cSum f) = cSum (fun i => cSmul c (f i)) := by
  ext
  · simp only [cSmul, cSum, smul_sum_fin, Finset.sum_sub_distrib]
  · simp only [cSmul, cSum, smul_sum_fin, Finset.sum_add_distrib]

private lemma cAdd_cSum {V : Type} [AddCommGroup V] {m : ℕ} (f g : Fin m → V × V) :
    cAdd (cSum f) (cSum g) = cSum (fun i => cAdd (f i) (g i)) := by
  ext <;> simp [cAdd, cSum, Finset.sum_add_distrib]

/-! ### Section 2: Identities for a square root r of -1 in ℂ -/

private lemma root_eq_I_or_neg_I {r : ℂ} (hr : r ^ 2 = -1) :
    r = Complex.I ∨ r = -Complex.I := by
  have h : (r - Complex.I) * (r + Complex.I) = 0 := by
    calc (r - Complex.I) * (r + Complex.I) = r ^ 2 - Complex.I ^ 2 := by ring
      _ = -1 - (-1) := by rw [hr, Complex.I_sq]
      _ = 0 := by ring
  rcases mul_eq_zero.mp h with h1 | h2
  · left; exact sub_eq_zero.mp h1
  · right; exact eq_neg_of_add_eq_zero_left h2

private lemma root_conj {r : ℂ} (hr : r ^ 2 = -1) :
    starRingEnd ℂ r = -r := by
  rcases root_eq_I_or_neg_I hr with rfl | rfl <;> simp

private lemma root_inv {r : ℂ} (hr : r ^ 2 = -1) :
    r⁻¹ = -r := by
  rcases root_eq_I_or_neg_I hr with rfl | rfl <;> simp

private lemma root_conj_inv {r : ℂ} (hr : r ^ 2 = -1) :
    (starRingEnd ℂ r)⁻¹ = r := by
  rw [root_conj hr, inv_neg, root_inv hr, neg_neg]

private lemma root_pow_flip {r : ℂ} {n p : ℕ} (hp : p ≤ n) :
    (-r) ^ p * r ^ (n - p) = (-1 : ℂ) ^ n * (r ^ p * (-r) ^ (n - p)) := by
  have h1 : (-r) ^ p = (-1 : ℂ) ^ p * r ^ p := by rw [neg_eq_neg_one_mul, mul_pow]
  have h2 : (-r) ^ (n - p) = (-1 : ℂ) ^ (n - p) * r ^ (n - p) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have h3 : (-1 : ℂ) ^ n = (-1 : ℂ) ^ p * (-1 : ℂ) ^ (n - p) := by
    rw [← pow_add, Nat.add_sub_of_le hp]
  have h4 : (-1 : ℂ) ^ (n - p) * (-1 : ℂ) ^ (n - p) = 1 := by
    rw [← mul_pow]; norm_num
  rw [h1, h2, h3]
  calc (-1 : ℂ) ^ p * r ^ p * r ^ (n - p)
      = (-1 : ℂ) ^ p * ((-1 : ℂ) ^ (n - p) * (-1 : ℂ) ^ (n - p)) * (r ^ p * r ^ (n - p)) := by
          rw [h4]; ring
    _ = (-1 : ℂ) ^ p * (-1 : ℂ) ^ (n - p) * (r ^ p * ((-1 : ℂ) ^ (n - p) * r ^ (n - p))) := by
          ring

private lemma root_pow_sq {r : ℂ} (hr : r ^ 2 = -1) {n p : ℕ} (hp : p ≤ n) :
    (r ^ p * (-r) ^ (n - p)) * (r ^ p * (-r) ^ (n - p)) = (-1 : ℂ) ^ n := by
  have h1 : (-r) ^ 2 = -1 := by rw [neg_sq, hr]
  have h2 : (r ^ p * (-r) ^ (n - p)) * (r ^ p * (-r) ^ (n - p)) =
      (r ^ 2) ^ p * ((-r) ^ 2) ^ (n - p) := by
    calc (r ^ p * (-r) ^ (n - p)) * (r ^ p * (-r) ^ (n - p))
        = (r ^ p * r ^ p) * ((-r) ^ (n - p) * (-r) ^ (n - p)) := by ring
      _ = (r ^ 2) ^ p * ((-r) ^ 2) ^ (n - p) := by
          rw [← sq, ← sq, ← pow_mul, ← pow_mul, mul_comm p 2, mul_comm (n - p) 2,
            pow_mul, pow_mul]
  rw [h2, hr, h1, ← pow_add, Nat.add_sub_of_le hp]

private lemma root_pow_prod {r : ℂ} (hr : r ^ 2 = -1) {n p : ℕ} :
    (r ^ p * (-r) ^ (n - p)) * (r ^ (n - p) * (-r) ^ p) = 1 := by
  have h1 : r * (-r) = 1 := by
    calc r * (-r) = -(r ^ 2) := by ring
      _ = 1 := by rw [hr]; ring
  calc (r ^ p * (-r) ^ (n - p)) * (r ^ (n - p) * (-r) ^ p)
      = (r * (-r)) ^ p * (r * (-r)) ^ (n - p) := by
          rw [mul_pow, mul_pow]; ring
    _ = 1 ^ p * 1 ^ (n - p) := by rw [h1]
    _ = 1 := by simp

/-! ### Section 3: Deligne and Corvallis actions and Weil operators -/

private lemma deligneAction_add {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) (z : ℂ) (v w : V × V) :
    deligneAction H z (cAdd v w) = cAdd (deligneAction H z v) (deligneAction H z w) := by
  unfold deligneAction
  rw [cAdd_cSum]
  congr 1
  ext p
  · rw [H.proj_add, cSmul_add]
  · rw [H.proj_add, cSmul_add]

private lemma deligneAction_smul {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) (z c : ℂ) (v : V × V) :
    deligneAction H z (cSmul c v) = cSmul c (deligneAction H z v) := by
  unfold deligneAction
  rw [cSmul_cSum]
  congr 1
  ext p
  · rw [H.proj_smul, cSmul_cSmul, cSmul_cSmul, mul_comm]
  · rw [H.proj_smul, cSmul_cSmul, cSmul_cSmul, mul_comm]

private lemma deligneAction_sum {n m : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) (z : ℂ) (f : Fin m → V × V) :
    deligneAction H z (cSum f) = cSum (fun i => deligneAction H z (f i)) := by
  have hproj : ∀ (p : Fin (n + 1)), H.proj p (cSum f) = cSum (fun i => H.proj p (f i)) := by
    intro p
    induction m with
    | zero =>
      have h0 : cSum f = (0, 0) := by ext <;> simp [cSum]
      have h0' : cSum (fun i => H.proj p (f i)) = (0, 0) := by ext <;> simp [cSum]
      rw [h0, h0']
      have hz := H.proj_smul p 0 (0, 0)
      simpa [cSmul] using hz
    | succ k ih =>
      have hsplit : ∀ (g : Fin (k + 1) → V × V),
          cSum g = cAdd (cSum (fun i : Fin k => g i.castSucc)) (g (Fin.last k)) := by
        intro g
        ext <;> simp [cSum, cAdd, Fin.sum_univ_castSucc]
      rw [hsplit f, H.proj_add, ih (fun i => f i.castSucc), hsplit (fun i => H.proj p (f i))]
  unfold deligneAction
  simp_rw [hproj]
  ext
  · simp only [cSum, cSmul, smul_sum_fin, Finset.sum_sub_distrib]
    congr 1 <;> exact Finset.sum_comm
  · simp only [cSum, cSmul, smul_sum_fin, Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_comm

private lemma deligneAction_proj {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) (z : ℂ) (p : Fin (n + 1)) (v : V × V) :
    deligneAction H z (H.proj p v) =
      cSmul (z ^ p.val * (starRingEnd ℂ z) ^ (n - p.val)) (H.proj p v) := by
  unfold deligneAction
  ext
  · simp only [cSum]
    rw [Finset.sum_eq_single p]
    · rw [H.proj_idem]
    · intro p' _ hne
      rw [H.proj_orth p' p v hne, cSmul_zero_right]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · simp only [cSum]
    rw [Finset.sum_eq_single p]
    · rw [H.proj_idem]
    · intro p' _ hne
      rw [H.proj_orth p' p v hne, cSmul_zero_right]
    · intro hp; exact absurd (Finset.mem_univ p) hp

private def finRev (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun p := ⟨n - p.val, by omega⟩
  invFun p := ⟨n - p.val, by omega⟩
  left_inv p := by apply Fin.ext; dsimp only; omega
  right_inv p := by apply Fin.ext; dsimp only; omega

private lemma deligneAction_cConj {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) (z : ℂ) (v : V × V) :
    cConj (deligneAction H z v) = deligneAction H z (cConj v) := by
  unfold deligneAction
  rw [cConj_cSum]
  have hterm : ∀ p : Fin (n + 1),
      cConj (cSmul (z ^ p.val * (starRingEnd ℂ z) ^ (n - p.val)) (H.proj p v)) =
      cSmul (z ^ (finRev n p).val * (starRingEnd ℂ z) ^ (n - (finRev n p).val))
        (H.proj (finRev n p) (cConj v)) := by
    intro p
    rw [cConj_cSmul, H.proj_conj p v]
    have hq : n - (finRev n p).val = p.val := by dsimp [finRev]; omega
    have hcoeff : starRingEnd ℂ (z ^ p.val * (starRingEnd ℂ z) ^ (n - p.val)) =
        z ^ (finRev n p).val * (starRingEnd ℂ z) ^ (n - (finRev n p).val) := by
      rw [map_mul, map_pow, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply, hq]
      dsimp [finRev]
      ring
    rw [hcoeff]
    rfl
  ext
  · simp only [cSum, hterm]
    exact Fintype.sum_equiv (finRev n) _ _ (fun _ => rfl)
  · simp only [cSum, hterm]
    exact Fintype.sum_equiv (finRev n) _ _ (fun _ => rfl)

private lemma deligneAction_real_eq {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) (z : ℂ) (x : V) :
    deligneAction H z (x, 0) = (weilOp H z x, 0) := by
  have hc := deligneAction_cConj H z (x, 0)
  have hconj0 : cConj ((x : V), (0 : V)) = (x, 0) := by simp [cConj]
  rw [hconj0] at hc
  have hneg : -(deligneAction H z (x, 0)).2 = (deligneAction H z (x, 0)).2 :=
    congrArg Prod.snd hc
  have h2 : (2 : ℝ) • (deligneAction H z (x, 0)).2 = 0 := by
    rw [two_smul]
    calc (deligneAction H z (x, 0)).2 + (deligneAction H z (x, 0)).2
        = -(deligneAction H z (x, 0)).2 + (deligneAction H z (x, 0)).2 :=
            congrArg (· + (deligneAction H z (x, 0)).2) hneg.symm
      _ = 0 := neg_add_cancel _
  have him : (deligneAction H z (x, 0)).2 = 0 := by
    calc (deligneAction H z (x, 0)).2
        = ((2 : ℝ)⁻¹ * (2 : ℝ)) • (deligneAction H z (x, 0)).2 := by norm_num
      _ = (2 : ℝ)⁻¹ • ((2 : ℝ) • (deligneAction H z (x, 0)).2) := mul_smul _ _ _
      _ = (2 : ℝ)⁻¹ • 0 := by rw [h2]
      _ = 0 := smul_zero _
  ext
  · rfl
  · exact him

private lemma deligneAction_pair {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) (z : ℂ) (u v : V) :
    deligneAction H z (u, v) = (weilOp H z u, weilOp H z v) := by
  have hdecomp : (u, v) = cAdd (u, 0) (cSmul Complex.I (v, 0)) := by
    ext <;> simp [cAdd, cSmul]
  rw [hdecomp, deligneAction_add, deligneAction_smul,
    deligneAction_real_eq H z u, deligneAction_real_eq H z v]
  ext <;> simp [cAdd, cSmul]

private lemma deligneAction_neg_root {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) {r : ℂ} (hr : r ^ 2 = -1) (v : V × V) :
    deligneAction H (-r) v = cSmul ((-1 : ℂ) ^ n) (deligneAction H r v) := by
  unfold deligneAction
  rw [cSmul_cSum]
  congr 1
  ext p
  · rw [cSmul_cSmul, map_neg, root_conj hr, neg_neg, root_pow_flip (Nat.le_of_lt_succ p.isLt)]
  · rw [cSmul_cSmul, map_neg, root_conj hr, neg_neg, root_pow_flip (Nat.le_of_lt_succ p.isLt)]

private lemma weilOp_neg_root {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) {r : ℂ} (hr : r ^ 2 = -1) (x : V) :
    weilOp H (-r) x = (-1 : ℝ) ^ n • weilOp H r x := by
  unfold weilOp
  rw [deligneAction_neg_root H hr (x, 0)]
  have hcast : ((-1 : ℂ) ^ n) = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by norm_cast
  rw [hcast, cSmul_real]

private lemma corvallisAction_eq_deligne_neg {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) {r : ℂ} (hr : r ^ 2 = -1) (v : V × V) :
    corvallisAction H r v = deligneAction H (-r) v := by
  unfold corvallisAction deligneAction
  congr 1
  ext p
  · rw [root_inv hr, root_conj_inv hr, map_neg, root_conj hr, neg_neg]
  · rw [root_inv hr, root_conj_inv hr, map_neg, root_conj hr, neg_neg]

private lemma corvallisWeilOp_eq {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) {r : ℂ} (hr : r ^ 2 = -1) (x : V) :
    corvallisWeilOp H r x = (-1 : ℝ) ^ n • weilOp H r x := by
  unfold corvallisWeilOp
  rw [corvallisAction_eq_deligne_neg H hr (x, 0)]
  exact weilOp_neg_root H hr x

private lemma deligneAction_comp_self {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) {r : ℂ} (hr : r ^ 2 = -1) (v : V × V) :
    deligneAction H r (deligneAction H r v) = cSmul ((-1 : ℂ) ^ n) v := by
  conv_lhs => rw [← H.proj_sum v]
  rw [deligneAction_sum, deligneAction_sum]
  have hterm : ∀ p : Fin (n + 1),
      deligneAction H r (deligneAction H r (H.proj p v)) =
      cSmul ((-1 : ℂ) ^ n) (H.proj p v) := by
    intro p
    rw [deligneAction_proj, deligneAction_smul, deligneAction_proj, cSmul_cSmul,
      root_conj hr, root_pow_sq hr (Nat.le_of_lt_succ p.isLt)]
  have hsum : cSum (fun p => deligneAction H r (deligneAction H r (H.proj p v))) =
      cSum (fun p => cSmul ((-1 : ℂ) ^ n) (H.proj p v)) := by
    congr 1; funext p; exact hterm p
  rw [hsum, ← cSmul_cSum, H.proj_sum]

private lemma weilOp_comp_self {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) {r : ℂ} (hr : r ^ 2 = -1) (x : V) :
    weilOp H r (weilOp H r x) = (-1 : ℝ) ^ n • x := by
  have h := congrArg Prod.fst (deligneAction_comp_self H hr (x, 0))
  rw [deligneAction_real_eq H r x, deligneAction_real_eq H r (weilOp H r x)] at h
  have hcast : ((-1 : ℂ) ^ n) = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by norm_cast
  rw [hcast, cSmul_real] at h
  exact h

private lemma corvallisWeilOp_comp_weilOp {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) {r : ℂ} (hr : r ^ 2 = -1) (x : V) :
    corvallisWeilOp H r (weilOp H r x) = x := by
  rw [corvallisWeilOp_eq H hr, weilOp_comp_self H hr, smul_smul, ← mul_pow]
  norm_num

private lemma weilOp_comp_corvallisWeilOp {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) {r : ℂ} (hr : r ^ 2 = -1) (x : V) :
    weilOp H r (corvallisWeilOp H r x) = x := by
  have hsmul : ∀ (a : ℝ) (y : V), weilOp H r (a • y) = a • weilOp H r y := by
    intro a y
    have h := congrArg Prod.fst (deligneAction_smul H r (a : ℂ) (y, 0))
    rw [cSmul_real, smul_zero, deligneAction_real_eq H r (a • y),
      deligneAction_real_eq H r y, cSmul_real] at h
    exact h
  rw [corvallisWeilOp_eq H hr, hsmul, weilOp_comp_self H hr, smul_smul, ← mul_pow]
  norm_num

/-! ### Section 4: Bilinearity and Hodge invariance of extendC ψ -/

private lemma psi_zero_left {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {H : HodgeStructure n V} {ψ : V → V → ℂ} (hψ : IsHodgeBilin n π_val H ψ) (y : V) :
    ψ 0 y = 0 := by
  have h := hψ.smul_left 0 0 y
  simpa using h

private lemma psi_zero_right {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {H : HodgeStructure n V} {ψ : V → V → ℂ} (hψ : IsHodgeBilin n π_val H ψ) (x : V) :
    ψ x 0 = 0 := by
  have h := hψ.smul_right 0 x 0
  simpa using h

private lemma psi_neg_left {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {H : HodgeStructure n V} {ψ : V → V → ℂ} (hψ : IsHodgeBilin n π_val H ψ) (x y : V) :
    ψ (-x) y = -ψ x y := by
  have h := hψ.smul_left (-1) x y
  simpa using h

private lemma psi_neg_right {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {H : HodgeStructure n V} {ψ : V → V → ℂ} (hψ : IsHodgeBilin n π_val H ψ) (x y : V) :
    ψ x (-y) = -ψ x y := by
  have h := hψ.smul_right (-1) x y
  simpa using h

private lemma psi_sub_left {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {H : HodgeStructure n V} {ψ : V → V → ℂ} (hψ : IsHodgeBilin n π_val H ψ) (x₁ x₂ y : V) :
    ψ (x₁ - x₂) y = ψ x₁ y - ψ x₂ y := by
  rw [sub_eq_add_neg, hψ.add_left, psi_neg_left hψ, sub_eq_add_neg]

private lemma psi_sub_right {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {H : HodgeStructure n V} {ψ : V → V → ℂ} (hψ : IsHodgeBilin n π_val H ψ) (x y₁ y₂ : V) :
    ψ x (y₁ - y₂) = ψ x y₁ - ψ x y₂ := by
  rw [sub_eq_add_neg, hψ.add_right, psi_neg_right hψ, sub_eq_add_neg]

private lemma extendC_real {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {H : HodgeStructure n V} {ψ : V → V → ℂ} (hψ : IsHodgeBilin n π_val H ψ) (x y : V) :
    extendC ψ (x, 0) (y, 0) = ψ x y := by
  simp [extendC, psi_zero_left hψ, psi_zero_right hψ]

private lemma extendC_add_left {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {H : HodgeStructure n V} {ψ : V → V → ℂ} (hψ : IsHodgeBilin n π_val H ψ)
    (z₁ z₂ w : V × V) :
    extendC ψ (cAdd z₁ z₂) w = extendC ψ z₁ w + extendC ψ z₂ w := by
  simp only [extendC, cAdd, hψ.add_left]
  ring

private lemma extendC_add_right {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {H : HodgeStructure n V} {ψ : V → V → ℂ} (hψ : IsHodgeBilin n π_val H ψ)
    (z w₁ w₂ : V × V) :
    extendC ψ z (cAdd w₁ w₂) = extendC ψ z w₁ + extendC ψ z w₂ := by
  simp only [extendC, cAdd, hψ.add_right]
  ring

private lemma extendC_zero_left {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {H : HodgeStructure n V} {ψ : V → V → ℂ} (hψ : IsHodgeBilin n π_val H ψ) (w : V × V) :
    extendC ψ (0, 0) w = 0 := by
  simp [extendC, psi_zero_left hψ]

private lemma extendC_zero_right {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {H : HodgeStructure n V} {ψ : V → V → ℂ} (hψ : IsHodgeBilin n π_val H ψ) (z : V × V) :
    extendC ψ z (0, 0) = 0 := by
  simp [extendC, psi_zero_right hψ]

private lemma extendC_smul_left {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {H : HodgeStructure n V} {ψ : V → V → ℂ} (hψ : IsHodgeBilin n π_val H ψ)
    (c : ℂ) (z w : V × V) :
    extendC ψ (cSmul c z) w = c * extendC ψ z w := by
  simp only [extendC, cSmul, psi_sub_left hψ, hψ.add_left, hψ.smul_left]
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
  conv_rhs => rw [hc]
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hi]
  ring

private lemma extendC_smul_right {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {H : HodgeStructure n V} {ψ : V → V → ℂ} (hψ : IsHodgeBilin n π_val H ψ)
    (c : ℂ) (z w : V × V) :
    extendC ψ z (cSmul c w) = c * extendC ψ z w := by
  simp only [extendC, cSmul, psi_sub_right hψ, hψ.add_right, hψ.smul_right]
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
  conv_rhs => rw [hc]
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hi]
  ring

private lemma extendC_sum_left {n m : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {H : HodgeStructure n V} {ψ : V → V → ℂ} (hψ : IsHodgeBilin n π_val H ψ)
    (f : Fin m → V × V) (w : V × V) :
    extendC ψ (cSum f) w = Finset.univ.sum (fun i => extendC ψ (f i) w) := by
  induction m with
  | zero =>
    have h0 : cSum f = (0, 0) := by ext <;> simp [cSum]
    rw [h0, extendC_zero_left hψ]; simp
  | succ k ih =>
    have hsplit : cSum f = cAdd (cSum (fun i : Fin k => f i.castSucc)) (f (Fin.last k)) := by
      ext <;> simp [cSum, cAdd, Fin.sum_univ_castSucc]
    rw [hsplit, extendC_add_left hψ, ih (fun i => f i.castSucc), Fin.sum_univ_castSucc]

private lemma extendC_sum_right {n m : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {H : HodgeStructure n V} {ψ : V → V → ℂ} (hψ : IsHodgeBilin n π_val H ψ)
    (z : V × V) (f : Fin m → V × V) :
    extendC ψ z (cSum f) = Finset.univ.sum (fun i => extendC ψ z (f i)) := by
  induction m with
  | zero =>
    have h0 : cSum f = (0, 0) := by ext <;> simp [cSum]
    rw [h0, extendC_zero_right hψ]; simp
  | succ k ih =>
    have hsplit : cSum f = cAdd (cSum (fun i : Fin k => f i.castSucc)) (f (Fin.last k)) := by
      ext <;> simp [cSum, cAdd, Fin.sum_univ_castSucc]
    rw [hsplit, extendC_add_right hψ, ih (fun i => f i.castSucc), Fin.sum_univ_castSucc]

private lemma extendC_deligne_inv {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {H : HodgeStructure n V} {ψ : V → V → ℂ} (hψ : IsHodgeBilin n π_val H ψ)
    {r : ℂ} (hr : r ^ 2 = -1) (z w : V × V) :
    extendC ψ (deligneAction H r z) (deligneAction H r w) = extendC ψ z w := by
  conv_rhs => rw [← H.proj_sum z, ← H.proj_sum w]
  unfold deligneAction
  rw [extendC_sum_left hψ, extendC_sum_left hψ]
  apply Finset.sum_congr rfl
  intro p _
  rw [extendC_sum_right hψ, extendC_sum_right hψ]
  apply Finset.sum_congr rfl
  intro p' _
  rw [extendC_smul_left hψ, extendC_smul_right hψ, root_conj hr]
  by_cases hsum : p.val + p'.val = n
  · have hp' : p'.val = n - p.val := by omega
    have hnp' : n - p'.val = p.val := by omega
    rw [hnp', hp', ← mul_assoc, root_pow_prod hr, one_mul]
  · rw [hψ.hodge_orth p p' z w hsum, mul_zero, mul_zero]

private lemma psi_weilOp_inv {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {H : HodgeStructure n V} {ψ : V → V → ℂ} (hψ : IsHodgeBilin n π_val H ψ)
    {r : ℂ} (hr : r ^ 2 = -1) (x y : V) :
    ψ (weilOp H r x) (weilOp H r y) = ψ x y := by
  have h := extendC_deligne_inv hψ hr (x, 0) (y, 0)
  rw [deligneAction_real_eq H r x, deligneAction_real_eq H r y,
    extendC_real hψ, extendC_real hψ] at h
  exact h

private lemma psi_corvallis_left_eq_weil_right {n : ℕ} {π_val : ℝ} {V : Type}
    [AddCommGroup V] [Module ℝ V] {H : HodgeStructure n V} {ψ : V → V → ℂ}
    (hψ : IsHodgeBilin n π_val H ψ) {r : ℂ} (hr : r ^ 2 = -1) (x y : V) :
    ψ (corvallisWeilOp H r x) y = ψ x (weilOp H r y) := by
  calc ψ (corvallisWeilOp H r x) y
      = ψ (weilOp H r (corvallisWeilOp H r x)) (weilOp H r y) :=
          (psi_weilOp_inv hψ hr _ _).symm
    _ = ψ x (weilOp H r y) := by rw [weilOp_comp_corvallisWeilOp H hr]

private lemma tate_im_zero_root {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {H : HodgeStructure n V} {ψ : V → V → ℂ} (hψ : IsHodgeBilin n π_val H ψ)
    {r : ℂ} (hr : r ^ 2 = -1) (x y : V) :
    ((2 * (π_val : ℂ) * r) ^ n * ψ x y).im = 0 := by
  rcases root_eq_I_or_neg_I hr with rfl | rfl
  · exact hψ.in_tate x y
  · have hfac : (2 * (π_val : ℂ) * (-Complex.I)) ^ n =
        ((-1 : ℝ) ^ n : ℂ) * (2 * (π_val : ℂ) * Complex.I) ^ n := by
      have h1 : 2 * (π_val : ℂ) * (-Complex.I) = (-1 : ℂ) * (2 * (π_val : ℂ) * Complex.I) := by
        ring
      rw [h1, mul_pow]
      norm_cast
    rw [hfac, mul_assoc]
    have hre : (((-1 : ℝ) ^ n : ℂ) * ((2 * (π_val : ℂ) * Complex.I) ^ n * ψ x y)).im =
        ((-1 : ℝ) ^ n) * ((2 * (π_val : ℂ) * Complex.I) ^ n * ψ x y).im := by
      have hcast : ((-1 : ℝ) ^ n : ℂ) = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by norm_cast
      rw [hcast, Complex.im_ofReal_mul]
    rw [hre, hψ.in_tate x y, mul_zero]

private lemma tate_eq_re {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {H : HodgeStructure n V} {ψ : V → V → ℂ} (hψ : IsHodgeBilin n π_val H ψ)
    {r : ℂ} (hr : r ^ 2 = -1) (x y : V) :
    (2 * (π_val : ℂ) * r) ^ n * ψ x y = (((2 * (π_val : ℂ) * r) ^ n * ψ x y).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [tate_im_zero_root hψ hr]

private lemma tate_factor_ne_zero {n : ℕ} {π_val : ℝ} (hπ : 0 < π_val)
    {r : ℂ} (hr : r ^ 2 = -1) : (2 * (π_val : ℂ) * r) ^ n ≠ 0 := by
  apply pow_ne_zero
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0] at hr; norm_num at hr
  have hπ0 : (π_val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hπ)
  exact mul_ne_zero (mul_ne_zero two_ne_zero hπ0) hr0

private lemma tate_extendC_weil_conj {n : ℕ} {π_val : ℝ} {V : Type}
    [AddCommGroup V] [Module ℝ V] {H : HodgeStructure n V} {ψ : V → V → ℂ}
    (hψ : IsHodgeBilin n π_val H ψ) {r : ℂ} (hr : r ^ 2 = -1) (z : V × V) :
    (2 * (π_val : ℂ) * r) ^ n * extendC ψ z (deligneAction H r (cConj z)) =
      ((((2 * (π_val : ℂ) * r) ^ n * ψ z.1 (weilOp H r z.1)).re +
        ((2 * (π_val : ℂ) * r) ^ n * ψ z.2 (weilOp H r z.2)).re : ℝ) : ℂ) +
      Complex.I *
        (((-((2 * (π_val : ℂ) * r) ^ n * ψ z.1 (weilOp H r z.2)).re +
           ((2 * (π_val : ℂ) * r) ^ n * ψ z.2 (weilOp H r z.1)).re : ℝ) : ℂ)) := by
  rcases z with ⟨u, v⟩
  have hw : deligneAction H r (cConj (u, v)) = (weilOp H r u, -(weilOp H r v)) := by
    simp only [cConj]
    rw [deligneAction_pair]
    have hneg : weilOp H r (-v) = -weilOp H r v := by
      have h := congrArg Prod.fst (deligneAction_smul H r (-1 : ℂ) (v, 0))
      have h1 : cSmul (-1 : ℂ) (v, (0 : V)) = (-v, 0) := by ext <;> simp [cSmul]
      rw [h1, deligneAction_real_eq H r (-v), deligneAction_real_eq H r v] at h
      have h2 : (cSmul (-1 : ℂ) (weilOp H r v, (0 : V))).1 = -weilOp H r v := by simp [cSmul]
      rw [h2] at h
      exact h
    rw [hneg]
  rw [hw]
  simp only [extendC, psi_neg_right hψ]
  have h1 := tate_eq_re hψ hr u (weilOp H r u)
  have h2 := tate_eq_re hψ hr v (weilOp H r v)
  have h3 := tate_eq_re hψ hr u (weilOp H r v)
  have h4 := tate_eq_re hψ hr v (weilOp H r u)
  push_cast
  calc (2 * (π_val : ℂ) * r) ^ n *
        (ψ u (weilOp H r u) - -ψ v (weilOp H r v) +
          Complex.I * (-ψ u (weilOp H r v) + ψ v (weilOp H r u)))
      = ((2 * (π_val : ℂ) * r) ^ n * ψ u (weilOp H r u) +
         (2 * (π_val : ℂ) * r) ^ n * ψ v (weilOp H r v)) +
        Complex.I * (-((2 * (π_val : ℂ) * r) ^ n * ψ u (weilOp H r v)) +
          (2 * (π_val : ℂ) * r) ^ n * ψ v (weilOp H r u)) := by ring
    _ = (((2 * (π_val : ℂ) * r) ^ n * ψ u (weilOp H r u)).re +
         ((2 * (π_val : ℂ) * r) ^ n * ψ v (weilOp H r v)).re) +
        Complex.I * (-((2 * (π_val : ℂ) * r) ^ n * ψ u (weilOp H r v)).re +
          ((2 * (π_val : ℂ) * r) ^ n * ψ v (weilOp H r u)).re) := by
        conv_lhs => rw [h1, h2, h3, h4]

private lemma tate_extendC_proj_conj {n : ℕ} {π_val : ℝ} {V : Type}
    [AddCommGroup V] [Module ℝ V] {H : HodgeStructure n V} {ψ : V → V → ℂ}
    (hψ : IsHodgeBilin n π_val H ψ) {r : ℂ} (hr : r ^ 2 = -1)
    (p : Fin (n + 1)) (z : V × V) (hz : H.proj p z = z) :
    (2 * (π_val : ℂ) * r) ^ n * extendC ψ z (deligneAction H r (cConj z)) =
      (2 * (π_val : ℂ) * r) ^ n * r ^ (n - p.val) * (-r) ^ p.val * extendC ψ z (cConj z) := by
  have hc : H.proj ⟨n - p.val, by omega⟩ (cConj z) = cConj z := by
    rw [← H.proj_conj p z, hz]
  have hact : deligneAction H r (cConj z) =
      cSmul (r ^ (n - p.val) * (-r) ^ p.val) (cConj z) := by
    conv_lhs => rw [← hc]
    rw [deligneAction_proj, hc, root_conj hr]
    have hsub : n - (n - p.val) = p.val := by omega
    rw [hsub]
  rw [hact, extendC_smul_right hψ]
  ring

/-! ### Section 5: Proofs of Parts 1, 2, 3 -/

private lemma mul_sum_fin {m : ℕ} (a : ℂ) (f : Fin m → ℂ) :
    a * Finset.univ.sum f = Finset.univ.sum (fun i => a * f i) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, mul_add, ih (fun i => f i.castSucc), Fin.sum_univ_castSucc]

private lemma re_sum_fin {m : ℕ} (f : Fin m → ℂ) :
    (Finset.univ.sum f).re = Finset.univ.sum (fun i => (f i).re) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Complex.add_re, ih (fun i => f i.castSucc), Fin.sum_univ_castSucc]

private lemma sum_nonneg_fin {m : ℕ} {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ Finset.univ.sum f := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    exact add_nonneg (ih (fun i => hf i.castSucc)) (hf (Fin.last k))

private lemma sum_pos_fin {m : ℕ} {f : Fin m → ℝ}
    (hf : ∀ i, 0 ≤ f i) (i₀ : Fin m) (hi₀ : 0 < f i₀) :
    0 < Finset.univ.sum f := by
  induction m with
  | zero => exact Fin.elim0 i₀
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ ?_ i₀ hi₀
    · intro hlast
      exact add_pos_of_nonneg_of_pos (sum_nonneg_fin (fun i => hf i.castSucc)) hlast
    · intro j hj
      exact add_pos_of_pos_of_nonneg (ih (fun i => hf i.castSucc) j hj) (hf (Fin.last k))

private lemma part1 {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) (r : ℂ) (ψ : V → V → ℂ)
    (hπ : 0 < π_val) (hr : r ^ 2 = -1) (hψ : IsHodgeBilin n π_val H ψ) :
    IsDelignePolarization n π_val H r ψ ↔
      (∀ x y : V, ψ y x = (-1 : ℂ) ^ n * ψ x y) ∧
      (∀ (p : Fin (n + 1)) (z : V × V),
        H.proj p z = z → z ≠ (0, 0) →
        ((2 * (π_val : ℂ) * r) ^ n * r ^ (n - p.val) * (-r) ^ p.val *
          extendC ψ z (cConj z)).im = 0 ∧
        0 < ((2 * (π_val : ℂ) * r) ^ n * r ^ (n - p.val) * (-r) ^ p.val *
          extendC ψ z (cConj z)).re) := by
  constructor
  · rintro ⟨_, hsym, hpos⟩
    refine ⟨?_, ?_⟩
    · intro x y
      have hsymC : ∀ a b : V,
          (2 * (π_val : ℂ) * r) ^ n * ψ a (weilOp H r b) =
          (2 * (π_val : ℂ) * r) ^ n * ψ b (weilOp H r a) := by
        intro a b
        rw [tate_eq_re hψ hr a (weilOp H r b), tate_eq_re hψ hr b (weilOp H r a), hsym a b]
      have h1 := hsymC (weilOp H r x) y
      rw [psi_weilOp_inv hψ hr x y, weilOp_comp_self H hr x, hψ.smul_right] at h1
      have hcast : (((-1 : ℝ) ^ n : ℝ) : ℂ) = (-1 : ℂ) ^ n := by norm_cast
      rw [hcast] at h1
      have h3 := mul_left_cancel₀ (tate_factor_ne_zero hπ hr) h1
      calc ψ y x = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ψ y x := by
            rw [← mul_pow]; norm_num
        _ = (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * ψ y x) := by ring
        _ = (-1 : ℂ) ^ n * ψ x y := by rw [← h3]
    · intro p z hz hzne
      rw [← tate_extendC_proj_conj hψ hr p z hz, tate_extendC_weil_conj hψ hr z]
      have hsym_uv : -((2 * (π_val : ℂ) * r) ^ n * ψ z.1 (weilOp H r z.2)).re +
          ((2 * (π_val : ℂ) * r) ^ n * ψ z.2 (weilOp H r z.1)).re = 0 := by
        rw [hsym z.1 z.2]; ring
      rw [hsym_uv]
      simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_im, Complex.ofReal_re]
      refine ⟨trivial, ?_⟩
      have hnonneg : ∀ a : V, 0 ≤ ((2 * (π_val : ℂ) * r) ^ n * ψ a (weilOp H r a)).re := by
        intro a
        by_cases ha : a = 0
        · rw [ha, psi_zero_left hψ, mul_zero, Complex.zero_re]
        · exact le_of_lt (hpos a ha)
      by_cases h1 : z.1 = 0
      · have h2 : z.2 ≠ 0 := by
          intro h2; exact hzne (Prod.ext h1 h2)
        have ha : ((2 * (π_val : ℂ) * r) ^ n * ψ z.1 (weilOp H r z.1)).re = 0 := by
          rw [h1, psi_zero_left hψ, mul_zero, Complex.zero_re]
        rw [ha, zero_add]
        exact hpos z.2 h2
      · exact add_pos_of_pos_of_nonneg (hpos z.1 h1) (hnonneg z.2)
  · rintro ⟨hskew, hhr⟩
    refine ⟨hψ, ?_, ?_⟩
    · intro x y
      have h1 : ψ y (weilOp H r x) = ψ x (weilOp H r y) := by
        calc ψ y (weilOp H r x)
            = (-1 : ℂ) ^ n * ψ (weilOp H r x) y := hskew (weilOp H r x) y
          _ = (-1 : ℂ) ^ n * ψ (weilOp H r (weilOp H r x)) (weilOp H r y) := by
              rw [psi_weilOp_inv hψ hr (weilOp H r x) y]
          _ = (-1 : ℂ) ^ n * (((-1 : ℝ) ^ n : ℝ) * ψ x (weilOp H r y)) := by
              rw [weilOp_comp_self H hr x, hψ.smul_left]
          _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ψ x (weilOp H r y) := by
              push_cast; ring
          _ = ψ x (weilOp H r y) := by rw [← mul_pow]; norm_num
      rw [h1]
    · intro x hx
      have hdiag : (2 * (π_val : ℂ) * r) ^ n * ψ x (weilOp H r x) =
          Finset.univ.sum (fun p : Fin (n + 1) =>
            (2 * (π_val : ℂ) * r) ^ n * r ^ (n - p.val) * (-r) ^ p.val *
              extendC ψ (H.proj p (x, 0)) (cConj (H.proj p (x, 0)))) := by
        have hstart : (2 * (π_val : ℂ) * r) ^ n * ψ x (weilOp H r x) =
            (2 * (π_val : ℂ) * r) ^ n *
              extendC ψ (x, 0) (deligneAction H r (cConj (x, 0))) := by
          have hc0 : cConj (x, (0 : V)) = (x, 0) := by simp [cConj]
          rw [hc0, deligneAction_real_eq H r x, extendC_real hψ]
        rw [hstart]
        conv_lhs =>
          rw [← H.proj_sum (x, (0 : V))]
        rw [cConj_cSum, deligneAction_sum, extendC_sum_left hψ, mul_sum_fin]
        apply Finset.sum_congr rfl
        intro p _
        rw [extendC_sum_right hψ, mul_sum_fin]
        rw [Finset.sum_eq_single p]
        · exact tate_extendC_proj_conj hψ hr p (H.proj p (x, 0)) (H.proj_idem p (x, 0))
        · intro p' _ hne
          rw [H.proj_conj p' (x, 0), deligneAction_proj, extendC_smul_right hψ]
          have hne_sum : p.val + (n - p'.val) ≠ n := by
            intro hEq
            apply hne
            apply Fin.ext
            omega
          rw [hψ.hodge_orth p ⟨n - p'.val, by omega⟩ (x, 0) (cConj (x, 0)) hne_sum,
            mul_zero, mul_zero]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      have hre : ((2 * (π_val : ℂ) * r) ^ n * ψ x (weilOp H r x)).re =
          Finset.univ.sum (fun p : Fin (n + 1) =>
            ((2 * (π_val : ℂ) * r) ^ n * r ^ (n - p.val) * (-r) ^ p.val *
              extendC ψ (H.proj p (x, 0)) (cConj (H.proj p (x, 0)))).re) := by
        rw [hdiag, re_sum_fin]
      rw [hre]
      have hexists : ∃ p₀ : Fin (n + 1), H.proj p₀ (x, 0) ≠ (0, 0) := by
        by_contra hall
        push Not at hall
        have hsum0 : cSum (fun p => H.proj p (x, 0)) = (0, 0) := by
          ext <;> simp [cSum, hall]
        rw [H.proj_sum] at hsum0
        exact hx (congrArg Prod.fst hsum0)
      rcases hexists with ⟨p₀, hp₀⟩
      apply sum_pos_fin
      · intro p
        by_cases hpz : H.proj p (x, 0) = (0, 0)
        · rw [hpz, extendC_zero_left hψ, mul_zero, Complex.zero_re]
        · exact le_of_lt (hhr p (H.proj p (x, 0)) (H.proj_idem p (x, 0)) hpz).2
      · exact (hhr p₀ (H.proj p₀ (x, 0)) (H.proj_idem p₀ (x, 0)) hp₀).2

private lemma part2 {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) (r : ℂ) (ψ : V → V → ℂ)
    (hr : r ^ 2 = -1) (hψ : IsHodgeBilin n π_val H ψ) :
    (∀ x : V, weilOp H (-r) x = (-1 : ℝ) ^ n • weilOp H r x) ∧
    (∀ x y : V,
      (2 * (π_val : ℂ) * (-r)) ^ n * ψ x (weilOp H (-r) y) =
      (2 * (π_val : ℂ) * r) ^ n * ψ x (weilOp H r y)) ∧
    (IsDelignePolarization n π_val H (-r) ψ ↔ IsDelignePolarization n π_val H r ψ) := by
  have hneg_eq : ∀ x y : V,
      (2 * (π_val : ℂ) * (-r)) ^ n * ψ x (weilOp H (-r) y) =
      (2 * (π_val : ℂ) * r) ^ n * ψ x (weilOp H r y) := by
    intro x y
    rw [weilOp_neg_root H hr y, hψ.smul_right]
    have h1 : (2 * (π_val : ℂ) * (-r)) ^ n = (-1 : ℂ) ^ n * (2 * (π_val : ℂ) * r) ^ n := by
      have h2 : 2 * (π_val : ℂ) * (-r) = (-1 : ℂ) * (2 * (π_val : ℂ) * r) := by ring
      rw [h2, mul_pow]
    have hcast : (((-1 : ℝ) ^ n : ℝ) : ℂ) = (-1 : ℂ) ^ n := by norm_cast
    rw [h1, hcast]
    calc (-1 : ℂ) ^ n * (2 * (π_val : ℂ) * r) ^ n * ((-1 : ℂ) ^ n * ψ x (weilOp H r y))
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ((2 * (π_val : ℂ) * r) ^ n * ψ x (weilOp H r y)) := by
            ring
      _ = (2 * (π_val : ℂ) * r) ^ n * ψ x (weilOp H r y) := by
            rw [← mul_pow]; norm_num
  refine ⟨fun x => weilOp_neg_root H hr x, hneg_eq, ?_⟩
  unfold IsDelignePolarization
  constructor <;> rintro ⟨h1, h2, h3⟩
  · refine ⟨h1, fun x y => ?_, fun x hx => ?_⟩
    · rw [← hneg_eq x y, ← hneg_eq y x]; exact h2 x y
    · rw [← hneg_eq x x]; exact h3 x hx
  · refine ⟨h1, fun x y => ?_, fun x hx => ?_⟩
    · rw [hneg_eq x y, hneg_eq y x]; exact h2 x y
    · rw [hneg_eq x x]; exact h3 x hx

private lemma isHodgeBilin_scale_sign {n : ℕ} {π_val : ℝ} {V : Type}
    [AddCommGroup V] [Module ℝ V] {H : HodgeStructure n V} {ψ : V → V → ℂ}
    (hψ : IsHodgeBilin n π_val H ψ) :
    IsHodgeBilin n π_val H (fun x y => (-1 : ℂ) ^ n * ψ x y) := by
  refine
    { add_left := fun x₁ x₂ y => by rw [hψ.add_left, mul_add]
      smul_left := fun a x y => by rw [hψ.smul_left]; ring
      add_right := fun x y₁ y₂ => by rw [hψ.add_right, mul_add]
      smul_right := fun a x y => by rw [hψ.smul_right]; ring
      in_tate := fun x y => by
        have hcast : (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by norm_cast
        have hrew : (2 * (π_val : ℂ) * Complex.I) ^ n * ((-1 : ℂ) ^ n * ψ x y) =
            (((-1 : ℝ) ^ n : ℝ) : ℂ) * ((2 * (π_val : ℂ) * Complex.I) ^ n * ψ x y) := by
          rw [hcast]; ring
        rw [hrew, Complex.im_ofReal_mul, hψ.in_tate x y, mul_zero]
      hodge_orth := fun p p' z w hne => by
        have hext : extendC (fun x y => (-1 : ℂ) ^ n * ψ x y) (H.proj p z) (H.proj p' w) =
            (-1 : ℂ) ^ n * extendC ψ (H.proj p z) (H.proj p' w) := by
          simp only [extendC]; ring
        rw [hext, hψ.hodge_orth p p' z w hne, mul_zero] }

private lemma part3 {n : ℕ} {π_val : ℝ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HodgeStructure n V) (r : ℂ) (ψ : V → V → ℂ)
    (hr : r ^ 2 = -1) (hψ : IsHodgeBilin n π_val H ψ) :
    (∀ x : V, corvallisWeilOp H r x = (-1 : ℝ) ^ n • weilOp H r x) ∧
    (∀ x : V, corvallisWeilOp H r (weilOp H r x) = x) ∧
    (IsCorvallisPolarization n π_val H r ψ ↔
      IsDelignePolarization n π_val H r (fun x y => (-1 : ℂ) ^ n * ψ x y)) ∧
    (IsDelignePolarization n π_val H r ψ ↔
      (IsHodgeBilin n π_val H ψ ∧
        (∀ x y : V,
          ((2 * (π_val : ℂ) * r) ^ n * ψ (corvallisWeilOp H r x) y).re =
          ((2 * (π_val : ℂ) * r) ^ n * ψ (corvallisWeilOp H r y) x).re) ∧
        (∀ x : V, x ≠ 0 →
          0 < ((2 * (π_val : ℂ) * r) ^ n * ψ (corvallisWeilOp H r x) x).re))) := by
  have hcorv_form : ∀ x y : V,
      (2 * (π_val : ℂ) * r) ^ n * ψ x (corvallisWeilOp H r y) =
      (2 * (π_val : ℂ) * r) ^ n * ((-1 : ℂ) ^ n * ψ x (weilOp H r y)) := by
    intro x y
    rw [corvallisWeilOp_eq H hr y, hψ.smul_right]
    have hcast : (((-1 : ℝ) ^ n : ℝ) : ℂ) = (-1 : ℂ) ^ n := by norm_cast
    rw [hcast]
  refine ⟨fun x => corvallisWeilOp_eq H hr x,
    fun x => corvallisWeilOp_comp_weilOp H hr x, ?_, ?_⟩
  · unfold IsCorvallisPolarization IsDelignePolarization
    constructor <;> rintro ⟨_, hsym, hpos⟩
    · refine ⟨isHodgeBilin_scale_sign hψ, fun x y => ?_, fun x hx => ?_⟩
      · rw [← hcorv_form x y, ← hcorv_form y x]; exact hsym x y
      · rw [← hcorv_form x x]; exact hpos x hx
    · refine ⟨hψ, fun x y => ?_, fun x hx => ?_⟩
      · rw [hcorv_form x y, hcorv_form y x]; exact hsym x y
      · rw [hcorv_form x x]; exact hpos x hx
  · unfold IsDelignePolarization
    constructor <;> rintro ⟨_, hsym, hpos⟩
    · refine ⟨hψ, fun x y => ?_, fun x hx => ?_⟩
      · rw [psi_corvallis_left_eq_weil_right hψ hr x y,
          psi_corvallis_left_eq_weil_right hψ hr y x]
        exact hsym x y
      · rw [psi_corvallis_left_eq_weil_right hψ hr x x]
        exact hpos x hx
    · refine ⟨hψ, fun x y => ?_, fun x hx => ?_⟩
      · rw [← psi_corvallis_left_eq_weil_right hψ hr x y,
          ← psi_corvallis_left_eq_weil_right hψ hr y x]
        exact hsym x y
      · rw [← psi_corvallis_left_eq_weil_right hψ hr x x]
        exact hpos x hx

/-! ### Section 6: Exact sign of the Griffiths–Harris permutation ghPerm p q -/

private def ghPermN (n p : ℕ) (hp : p ≤ n) : Equiv.Perm (Fin (2 * n)) where
  toFun j :=
    if h1 : j.val < p then ⟨2 * j.val, by omega⟩
    else if h2 : j.val < n then ⟨2 * j.val + 1, by omega⟩
    else if h3 : j.val < n + p then ⟨2 * (j.val - n) + 1, by omega⟩
    else ⟨2 * (j.val - n), by omega⟩
  invFun k :=
    if h1 : k.val % 2 = 0 then
      if h2 : k.val / 2 < p then ⟨k.val / 2, by omega⟩
      else ⟨n + k.val / 2, by omega⟩
    else
      if h2 : k.val / 2 < p then ⟨n + k.val / 2, by omega⟩
      else ⟨k.val / 2, by omega⟩
  left_inv j := by
    apply Fin.ext
    by_cases h1 : j.val < p
    · simp [h1]
    · by_cases h2 : j.val < n
      · have hsub : ¬ (2 * j.val + 1) / 2 < p := by omega
        simp [h1, h2, hsub]; omega
      · by_cases h3 : j.val < n + p
        · have hsub : (2 * (j.val - n) + 1) / 2 < p := by omega
          simp [h1, h2, h3, hsub]; omega
        · have hsub : ¬ (j.val - n) < p := by omega
          simp [h1, h2, h3, hsub]; omega
  right_inv k := by
    apply Fin.ext
    by_cases h1 : k.val % 2 = 0
    · by_cases h2 : k.val / 2 < p
      · simp [h1, h2]; omega
      · have h3 : ¬ (n + k.val / 2) < p := by omega
        have h4 : ¬ (n + k.val / 2) < n := by omega
        have h5 : ¬ (n + k.val / 2) < n + p := by omega
        simp [h1, h2, h3, h4, h5]; omega
    · by_cases h2 : k.val / 2 < p
      · have h3 : ¬ (n + k.val / 2) < p := by omega
        have h4 : ¬ (n + k.val / 2) < n := by omega
        have h5 : (n + k.val / 2) < n + p := by omega
        simp [h1, h2, h3, h4, h5]; omega
      · have h3 : k.val / 2 < n := by omega
        simp [h1, h2, h3]; omega

private lemma ghPerm_eq_ghPermN (p q : ℕ) :
    ghPerm p q = ghPermN (p + q) p (Nat.le_add_right p q) := by
  ext j
  rfl

private lemma ghPermN_step_p (n p : ℕ) (hp : p < n) :
    ghPermN n p (Nat.le_of_lt hp) =
      Equiv.swap ⟨2 * p, by omega⟩ ⟨2 * p + 1, by omega⟩ *
        ghPermN n (p + 1) hp := by
  ext j
  simp only [Equiv.Perm.mul_apply]
  by_cases hj1 : j.val < p
  · have hj2 : j.val < p + 1 := by omega
    have hne1 : (⟨2 * j.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * p, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hne2 : (⟨2 * j.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * p + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    simp only [ghPermN, Equiv.coe_fn_mk, hj1, hj2, dite_true,
      Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  · by_cases hjp : j.val = p
    · have hj2 : j.val < p + 1 := by omega
      have hjn : j.val < n := by omega
      simp only [ghPermN, Equiv.coe_fn_mk, hj1, hjn, hj2, dite_false, dite_true]
      simp only [hjp, Equiv.swap_apply_left]
    · by_cases hjn : j.val < n
      · have hj2 : ¬ j.val < p + 1 := by omega
        have hne1 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * p, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        have hne2 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * p + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        simp only [ghPermN, Equiv.coe_fn_mk, hj1, hjn, hj2, dite_false, dite_true,
          Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · by_cases hj3 : j.val < n + p
        · have hj2 : ¬ j.val < p + 1 := by omega
          have hj4 : j.val < n + (p + 1) := by omega
          have hne1 : (⟨2 * (j.val - n) + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * p, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          have hne2 : (⟨2 * (j.val - n) + 1, by omega⟩ : Fin (2 * n)) ≠
              ⟨2 * p + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          simp only [ghPermN, Equiv.coe_fn_mk, hj1, hjn, hj2, hj3, hj4, dite_false, dite_true,
            Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · by_cases hjnp : j.val = n + p
          · have hj2 : ¬ j.val < p + 1 := by omega
            have hj4 : j.val < n + (p + 1) := by omega
            have hsub : j.val - n = p := by omega
            simp only [ghPermN, Equiv.coe_fn_mk, hj1, hjn, hj2, hj3, hj4, dite_false, dite_true,
              hsub, Equiv.swap_apply_right]
          · have hj2 : ¬ j.val < p + 1 := by omega
            have hj4 : ¬ j.val < n + (p + 1) := by omega
            have hne1 : (⟨2 * (j.val - n), by omega⟩ : Fin (2 * n)) ≠ ⟨2 * p, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega
            have hne2 : (⟨2 * (j.val - n), by omega⟩ : Fin (2 * n)) ≠ ⟨2 * p + 1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega
            simp only [ghPermN, Equiv.coe_fn_mk, hj1, hjn, hj2, hj3, hj4, dite_false,
              Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private lemma sign_ghPermN_reduce_p (n p : ℕ) (hp : p ≤ n) :
    Equiv.Perm.sign (ghPermN n p hp) =
      (-1 : ℤˣ) ^ (n - p) * Equiv.Perm.sign (ghPermN n n le_rfl) := by
  induction hk : n - p generalizing p with
  | zero =>
    have hpn : p = n := by omega
    subst hpn
    simp
  | succ k ih =>
    have hlt : p < n := by omega
    rw [ghPermN_step_p n p hlt, map_mul]
    have hne : (⟨2 * p, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * p + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    rw [Equiv.Perm.sign_swap hne, ih (p + 1) hlt (by omega)]
    rw [← mul_assoc, ← pow_succ']

private def bubbleRight (n : ℕ) : (k : ℕ) → k ≤ n → Equiv.Perm (Fin (2 * (n + 1)))
  | 0, _ => 1
  | k + 1, hk =>
    bubbleRight n k (Nat.le_of_succ_le hk) *
      Equiv.swap ⟨n + k, by omega⟩ ⟨n + k + 1, by omega⟩

private lemma sign_bubbleRight (n k : ℕ) (hk : k ≤ n) :
    Equiv.Perm.sign (bubbleRight n k hk) = (-1 : ℤˣ) ^ k := by
  induction k with
  | zero => simp [bubbleRight]
  | succ k ih =>
    simp only [bubbleRight, map_mul]
    have hne : (⟨n + k, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨n + k + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    rw [Equiv.Perm.sign_swap hne, ih (Nat.le_of_succ_le hk), pow_succ]

private lemma bubbleRight_apply (n k : ℕ) (hk : k ≤ n) (j : Fin (2 * (n + 1))) :
    (bubbleRight n k hk j).val =
      if j.val < n then j.val
      else if j.val < n + k then j.val + 1
      else if j.val = n + k then n
      else j.val := by
  induction k generalizing j with
  | zero =>
    simp only [bubbleRight, Equiv.Perm.coe_one, id_eq]
    split_ifs <;> omega
  | succ k ih =>
    simp only [bubbleRight, Equiv.Perm.mul_apply]
    by_cases h1 : j.val = n + k
    · have hj : j = ⟨n + k, by omega⟩ := Fin.ext h1
      rw [hj, Equiv.swap_apply_left, ih (Nat.le_of_succ_le hk)]
      dsimp only
      split_ifs <;> omega
    · by_cases h2 : j.val = n + k + 1
      · have hj : j = ⟨n + k + 1, by omega⟩ := Fin.ext h2
        rw [hj, Equiv.swap_apply_right, ih (Nat.le_of_succ_le hk)]
        dsimp only
        split_ifs <;> omega
      · have hne1 : j ≠ ⟨n + k, by omega⟩ := fun h => h1 (congrArg Fin.val h)
        have hne2 : j ≠ ⟨n + k + 1, by omega⟩ := fun h => h2 (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, ih (Nat.le_of_succ_le hk)]
        split_ifs <;> omega

private def finInitEquiv (n : ℕ) :
    Fin (2 * n) ≃ { j : Fin (2 * (n + 1)) // j.val < 2 * n } where
  toFun i := ⟨⟨i.val, by omega⟩, i.isLt⟩
  invFun j := ⟨j.1.val, j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma ghPermN_diag_val (n : ℕ) (j : Fin (2 * n)) :
    (ghPermN n n le_rfl j).val =
      if j.val < n then 2 * j.val else 2 * (j.val - n) + 1 := by
  by_cases h1 : j.val < n
  · simp [ghPermN, h1]
  · have h2 : j.val < n + n := by omega
    simp [ghPermN, h1, h2]

private lemma ghPermN_succ_mul_bubble (n : ℕ) :
    ghPermN (n + 1) (n + 1) le_rfl * bubbleRight n n le_rfl =
      (ghPermN n n le_rfl).extendDomain (finInitEquiv n) := by
  ext j
  simp only [Equiv.Perm.mul_apply]
  rw [ghPermN_diag_val]
  have hb := bubbleRight_apply n n le_rfl j
  by_cases hjlt : j.val < 2 * n
  · have hdom : ((ghPermN n n le_rfl).extendDomain (finInitEquiv n) j).val =
        (ghPermN n n le_rfl ⟨j.val, hjlt⟩).val := by
      have h2 := Equiv.Perm.extendDomain_apply_image (ghPermN n n le_rfl) (finInitEquiv n)
        ⟨j.val, hjlt⟩
      change ((ghPermN n n le_rfl).extendDomain (finInitEquiv n)
        ((finInitEquiv n) ⟨j.val, hjlt⟩)).val = _
      rw [h2]
      rfl
    rw [hdom, ghPermN_diag_val, hb]
    dsimp only
    split_ifs <;> omega
  · have hdom : (ghPermN n n le_rfl).extendDomain (finInitEquiv n) j = j := by
      apply Equiv.Perm.extendDomain_apply_not_subtype
      exact hjlt
    rw [hdom, hb]
    split_ifs <;> omega

private lemma sign_ghPermN_diag (n : ℕ) :
    Equiv.Perm.sign (ghPermN n n le_rfl) = (-1 : ℤˣ) ^ (n * (n - 1) / 2) := by
  induction n with
  | zero =>
    have h1 : ghPermN 0 0 le_rfl = 1 := by ext j; exact Fin.elim0 j
    rw [h1, map_one]; rfl
  | succ n ih =>
    have hmul := congrArg Equiv.Perm.sign (ghPermN_succ_mul_bubble n)
    rw [map_mul, sign_bubbleRight n n le_rfl, Equiv.Perm.sign_extendDomain, ih] at hmul
    have htri : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
      cases n with
      | zero => rfl
      | succ m =>
        have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
        simp
    have hstep : Equiv.Perm.sign (ghPermN (n + 1) (n + 1) le_rfl) =
        (-1 : ℤˣ) ^ (n * (n - 1) / 2) * (-1 : ℤˣ) ^ n := by
      calc Equiv.Perm.sign (ghPermN (n + 1) (n + 1) le_rfl)
          = Equiv.Perm.sign (ghPermN (n + 1) (n + 1) le_rfl) *
              ((-1 : ℤˣ) ^ n * (-1 : ℤˣ) ^ n) := by
                have hs : (-1 : ℤˣ) ^ n * (-1 : ℤˣ) ^ n = 1 := by
                  rw [← mul_pow]; norm_num
                rw [hs, mul_one]
        _ = (Equiv.Perm.sign (ghPermN (n + 1) (n + 1) le_rfl) * (-1 : ℤˣ) ^ n) *
              (-1 : ℤˣ) ^ n := by rw [mul_assoc]
        _ = (-1 : ℤˣ) ^ (n * (n - 1) / 2) * (-1 : ℤˣ) ^ n := by rw [hmul]
    rw [hstep, ← pow_add, ← htri]
    simp

private lemma sign_ghPerm (p q : ℕ) :
    Equiv.Perm.sign (ghPerm p q) = (-1 : ℤˣ) ^ ((p + q) * (p + q - 1) / 2 + q) := by
  rw [ghPerm_eq_ghPermN, sign_ghPermN_reduce_p (p + q) p (Nat.le_add_right p q),
    sign_ghPermN_diag (p + q)]
  have hsub : p + q - p = q := by omega
  rw [hsub, ← pow_add, add_comm]

private lemma part4_aux (p q : ℕ) :
    Equiv.Perm.sign (ghPerm p q) = (-1 : ℤˣ) ^ ((p + q) * (p + q - 1) / 2 + q) ∧
    (-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) * (Complex.I ^ p * (-Complex.I) ^ q) *
      wedgeCoeff p q = (2 : ℂ) ^ (p + q) ∧
    (-1 : ℂ) ^ ((p + q) * (p + q + 1) / 2) * (Complex.I ^ q * (-Complex.I) ^ p) *
      wedgeCoeff p q = (2 : ℂ) ^ (p + q) := by
  have hs := sign_ghPerm p q
  have hcast_sign : ((Equiv.Perm.sign (ghPerm p q) : ℤ) : ℂ) =
      (-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2 + q) := by
    rw [hs]
    push_cast
    rfl
  have hgh : (-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) * (Complex.I ^ p * (-Complex.I) ^ q) *
      wedgeCoeff p q = (2 : ℂ) ^ (p + q) := by
    unfold wedgeCoeff
    rw [hcast_sign, pow_add]
    have hsq : (-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) *
        (-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) = 1 := by
      rw [← mul_pow]; norm_num
    have hnegI : (-Complex.I) ^ q * (-1 : ℂ) ^ q = Complex.I ^ q := by
      rw [← mul_pow]; simp
    have hIprod : Complex.I * (-2 * Complex.I) = 2 := by
      calc Complex.I * (-2 * Complex.I) = -2 * Complex.I ^ 2 := by ring
        _ = -2 * (-1) := by rw [Complex.I_sq]
        _ = 2 := by ring
    calc (-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) * (Complex.I ^ p * (-Complex.I) ^ q) *
          ((-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) * (-1 : ℂ) ^ q * (-2 * Complex.I) ^ (p + q))
        = ((-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) * (-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2)) *
          (Complex.I ^ p * ((-Complex.I) ^ q * (-1 : ℂ) ^ q)) * (-2 * Complex.I) ^ (p + q) := by
            ring
      _ = 1 * (Complex.I ^ p * Complex.I ^ q) * (-2 * Complex.I) ^ (p + q) := by
            rw [hsq, hnegI]
      _ = Complex.I ^ (p + q) * (-2 * Complex.I) ^ (p + q) := by
            rw [one_mul, ← pow_add]
      _ = (Complex.I * (-2 * Complex.I)) ^ (p + q) := by rw [← mul_pow]
      _ = (2 : ℂ) ^ (p + q) := by rw [hIprod]
  have hdel : (-1 : ℂ) ^ ((p + q) * (p + q + 1) / 2) * (Complex.I ^ q * (-Complex.I) ^ p) *
      wedgeCoeff p q = (2 : ℂ) ^ (p + q) := by
    have htri : (p + q) * (p + q + 1) / 2 = (p + q) * (p + q - 1) / 2 + (p + q) := by
      cases h : p + q with
      | zero => rfl
      | succ m =>
        have h1 : (m + 1) * (m + 1 + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
        simp
    have hflip : Complex.I ^ q * (-Complex.I) ^ p =
        (-1 : ℂ) ^ (p + q) * (Complex.I ^ p * (-Complex.I) ^ q) := by
      have h1 := root_pow_flip (r := Complex.I) (n := p + q) (p := p) (Nat.le_add_right p q)
      have hsub : p + q - p = q := by omega
      rw [hsub] at h1
      calc Complex.I ^ q * (-Complex.I) ^ p = (-Complex.I) ^ p * Complex.I ^ q := by ring
        _ = (-1 : ℂ) ^ (p + q) * (Complex.I ^ p * (-Complex.I) ^ q) := h1
    have hsq : (-1 : ℂ) ^ (p + q) * (-1 : ℂ) ^ (p + q) = 1 := by
      rw [← mul_pow]; norm_num
    rw [htri, pow_add, hflip]
    calc (-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) * (-1 : ℂ) ^ (p + q) *
          ((-1 : ℂ) ^ (p + q) * (Complex.I ^ p * (-Complex.I) ^ q)) * wedgeCoeff p q
        = ((-1 : ℂ) ^ (p + q) * (-1 : ℂ) ^ (p + q)) *
          ((-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) * (Complex.I ^ p * (-Complex.I) ^ q) *
            wedgeCoeff p q) := by ring
      _ = (2 : ℂ) ^ (p + q) := by rw [hsq, one_mul, hgh]
  exact ⟨hs, hgh, hdel⟩

private lemma part4_weight2 (p q : ℕ) (hpq : p + q = 2) :
    (Complex.I ^ p * (-Complex.I) ^ q) * wedgeCoeff p q = -4 ∧
    (Complex.I ^ q * (-Complex.I) ^ p) * wedgeCoeff p q = -4 := by
  have ⟨_, hgh, hdel⟩ := part4_aux p q
  rw [hpq] at hgh hdel
  have h1 : (-1 : ℂ) ^ (2 * (2 - 1) / 2) = -1 := by norm_num
  have h2 : (-1 : ℂ) ^ (2 * (2 + 1) / 2) = -1 := by norm_num
  rw [h1] at hgh
  rw [h2] at hdel
  constructor
  · calc (Complex.I ^ p * (-Complex.I) ^ q) * wedgeCoeff p q
        = -((-1 : ℂ) * (Complex.I ^ p * (-Complex.I) ^ q) * wedgeCoeff p q) := by ring
      _ = -((2 : ℂ) ^ 2) := by rw [hgh]
      _ = -4 := by norm_num
  · calc (Complex.I ^ q * (-Complex.I) ^ p) * wedgeCoeff p q
        = -((-1 : ℂ) * (Complex.I ^ q * (-Complex.I) ^ p) * wedgeCoeff p q) := by ring
      _ = -((2 : ℂ) ^ 2) := by rw [hdel]
      _ = -4 := by norm_num

end OMA.P_mo_117688

theorem OMA.solution : type_of% @OMA.S_mo_117688.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n π_val V _ _ H r ψ hπ hr hψ
    exact OMA.P_mo_117688.part1 H r ψ hπ hr hψ
  · intro n π_val V _ _ H r ψ hr hψ
    exact OMA.P_mo_117688.part2 H r ψ hr hψ
  · intro n π_val V _ _ H r ψ hr hψ
    exact OMA.P_mo_117688.part3 H r ψ hr hψ
  · intro p q
    exact OMA.P_mo_117688.part4_aux p q
  · intro p q hpq
    exact OMA.P_mo_117688.part4_weight2 p q hpq
