import OMAStatements.S_mo_162667
import Mathlib

namespace OMA.MO162667

section GLCard

variable (p : ℕ) [Fact p.Prime]

private lemma q24 {m k : ℕ}
    (u : Fin k → (Fin m → ZMod p)) (hu : LinearIndependent (ZMod p) u) :
    Nat.card (Submodule.span (ZMod p) (Set.range u)) = p ^ k := by
  let f : (Fin k → ZMod p) → Submodule.span (ZMod p) (Set.range u) :=
    fun c => ⟨∑ i, c i • u i,
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro c₁ c₂ h
      have hval : ∑ i, c₁ i • u i = ∑ i, c₂ i • u i := congrArg Subtype.val h
      have hsub : ∑ i, (c₁ i - c₂ i) • u i = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, hval, sub_self]
      have h0 := Fintype.linearIndependent_iff.mp hu (fun i => c₁ i - c₂ i) hsub
      ext i
      exact sub_eq_zero.mp (h0 i)
    · rintro ⟨x, hx⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, rfl⟩ := hx
      exact ⟨c, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma q13 {m k : ℕ}
    (u : Fin k → (Fin m → ZMod p)) (w : Fin m → ZMod p) :
    LinearIndependent (ZMod p) (Fin.snoc (α := fun _ => Fin m → ZMod p) u w) ↔
      LinearIndependent (ZMod p) u ∧ w ∉ Submodule.span (ZMod p) (Set.range u) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hcomp := h.comp Fin.castSucc (Fin.castSucc_injective k)
      convert hcomp using 1
      ext i
      simp [Fin.snoc_castSucc]
    · intro hw
      rw [Submodule.mem_span_range_iff_exists_fun] at hw
      obtain ⟨c, hc⟩ := hw
      let g : Fin (k + 1) → ZMod p := Fin.snoc (α := fun _ => ZMod p) c (-1)
      have hsum : ∑ i : Fin (k + 1),
          g i • Fin.snoc (α := fun _ => Fin m → ZMod p) u w i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp [g, Fin.snoc_castSucc, Fin.snoc_last, hc]
      have hlast := Fintype.linearIndependent_iff.mp h g hsum (Fin.last k)
      simp [g, Fin.snoc_last] at hlast
  · rintro ⟨hu, hw⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_castSucc] at hg
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
    have hlast : g (Fin.last k) = 0 := by
      by_contra hne
      have hw_eq : w = ∑ i : Fin k, (-(g (Fin.last k))⁻¹ * g i.castSucc) • u i := by
        have h1 : g (Fin.last k) • w = -(∑ i : Fin k, g i.castSucc • u i) :=
          eq_neg_of_add_eq_zero_right hg
        calc
          w = (g (Fin.last k))⁻¹ • (g (Fin.last k) • w) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = (g (Fin.last k))⁻¹ • (-(∑ i : Fin k, g i.castSucc • u i)) := by rw [h1]
          _ = ∑ i : Fin k, (-(g (Fin.last k))⁻¹ * g i.castSucc) • u i := by
            rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
            congr 1; ext i; rw [← neg_smul, smul_smul, neg_mul]
      apply hw
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨fun i => -(g (Fin.last k))⁻¹ * g i.castSucc, hw_eq.symm⟩
    rw [hlast, zero_smul, add_zero] at hg
    have hinit := Fintype.linearIndependent_iff.mp hu (fun i => g i.castSucc) hg
    intro i
    refine Fin.lastCases hlast (fun j => hinit j) i

private lemma q26 (m k : ℕ) :
    Nat.card { v : Fin k → (Fin m → ZMod p) // LinearIndependent (ZMod p) v } =
      ∏ i : Fin k, (p ^ m - p ^ i.val) := by
  classical
  rw [Nat.card_eq_fintype_card]
  induction k with
  | zero =>
    have h1 : Unique { v : Fin 0 → (Fin m → ZMod p) // LinearIndependent (ZMod p) v } :=
      { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
        uniq := fun ⟨v, _⟩ => by ext i; exact Fin.elim0 i }
    simp [Fintype.card_unique]
  | succ k ih =>
    let e : { v : Fin (k + 1) → (Fin m → ZMod p) // LinearIndependent (ZMod p) v } ≃
        Σ u : { u : Fin k → (Fin m → ZMod p) // LinearIndependent (ZMod p) u },
          { w : Fin m → ZMod p // w ∉ Submodule.span (ZMod p) (Set.range u.val) } :=
      { toFun := fun ⟨v, hv⟩ =>
          have hsnoc : Fin.snoc (α := fun _ => Fin m → ZMod p) (Fin.init v) (v (Fin.last k)) = v :=
            Fin.snoc_init_self v
          have hpair := (q13 p (Fin.init v) (v (Fin.last k))).mp
            (hsnoc.symm ▸ hv)
          ⟨⟨Fin.init v, hpair.1⟩, ⟨v (Fin.last k), hpair.2⟩⟩
        invFun := fun ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ =>
          ⟨Fin.snoc (α := fun _ => Fin m → ZMod p) u w,
            (q13 p u w).mpr ⟨hu, hw⟩⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (Fin.snoc_init_self v)
        right_inv := fun ⟨⟨u, _⟩, ⟨w, _⟩⟩ => by
          ext i
          · simp [Fin.init_snoc]
          · simp [Fin.snoc_last] }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hfiber : ∀ u : { u : Fin k → (Fin m → ZMod p) // LinearIndependent (ZMod p) u },
        Fintype.card { w : Fin m → ZMod p // w ∉ Submodule.span (ZMod p) (Set.range u.val) } =
          p ^ m - p ^ k := by
      intro ⟨u, hu⟩
      have hcompl := Fintype.card_subtype_compl
        (p := fun w : Fin m → ZMod p => w ∈ Submodule.span (ZMod p) (Set.range u))
      rw [hcompl, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      congr 1
      rw [← Nat.card_eq_fintype_card]
      exact q24 p u hu
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, ih,
      Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]

private lemma q68 (m : ℕ) :
    Nat.card (Matrix.GeneralLinearGroup (Fin m) (ZMod p)) =
      ∏ i : Fin m, (p ^ m - p ^ i.val) := by
  classical
  rw [← q26 p m m, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hdet_iff : ∀ A : Matrix (Fin m) (Fin m) (ZMod p),
      IsUnit A.det ↔ LinearIndependent (ZMod p) A := by
    intro A
    rw [isUnit_iff_ne_zero]
    constructor
    · exact Matrix.linearIndependent_rows_of_det_ne_zero
    · intro hli hdet
      have htr : A.transpose.det = 0 := by rw [Matrix.det_transpose, hdet]
      obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr htr
      have hlin : ∑ i : Fin m, v i • A i = 0 := by
        ext j
        have hj := congrFun hmul j
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
      have hv_zero := Fintype.linearIndependent_iff.mp hli v hlin
      exact hv0 (funext hv_zero)
  let e : Matrix.GeneralLinearGroup (Fin m) (ZMod p) ≃
      { A : Fin m → (Fin m → ZMod p) // LinearIndependent (ZMod p) A } :=
    { toFun := fun A => ⟨A.val, (hdet_iff A.val).mp ((Matrix.isUnit_iff_isUnit_det A.val).mp A.isUnit)⟩
      invFun := fun ⟨A, hA⟩ => Matrix.nonsingInvUnit A ((hdet_iff A).mpr hA)
      left_inv := fun A => Units.ext rfl
      right_inv := fun ⟨A, _⟩ => Subtype.ext rfl }
  exact Fintype.card_congr e

private lemma q50 (m : ℕ) : ∑ i : Fin m, i.val = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma q11 (m : ℕ) :
    (Nat.card (Matrix.GeneralLinearGroup (Fin m) (ZMod p))).factorization p = m.choose 2 := by
  have hp : p.Prime := Fact.out
  rw [q68]
  have hfac : ∀ i : Fin m, p ^ m - p ^ i.val = p ^ i.val * (p ^ (m - i.val) - 1) := by
    intro i
    have hi : i.val ≤ m := le_of_lt i.isLt
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hi]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, q50]
  set N := ∏ i : Fin m, (p ^ (m - i.val) - 1)
  have hN_pos : 0 < N := by
    apply Finset.prod_pos
    intro i _
    have h1 : 1 < p ^ (m - i.val) := one_lt_pow₀ hp.one_lt (by omega)
    omega
  have hnotdvd : ¬ p ∣ N := by
    rw [hp.prime.dvd_finsetProd_iff]
    rintro ⟨i, _, hdvd⟩
    have h1 : p ∣ p ^ (m - i.val) := dvd_pow_self p (by omega)
    have hpos : 1 ≤ p ^ (m - i.val) := Nat.one_le_pow _ _ hp.pos
    have hsub : p ^ (m - i.val) - (p ^ (m - i.val) - 1) = 1 := by omega
    have hdvd1 : p ∣ 1 := by
      rw [← hsub]
      exact Nat.dvd_sub h1 hdvd
    exact hp.not_dvd_one hdvd1
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hN_pos.ne', Finsupp.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hnotdvd, add_zero]

end GLCard

section Unitriangular

variable (p : ℕ) [Fact p.Prime]

private def q31 {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod p)) : Prop :=
  (∀ i, A i i = 1) ∧ (∀ i j, i < j → A i j = 0)

private lemma q57 (m : ℕ) : q31 p (1 : Matrix (Fin m) (Fin m) (ZMod p)) := by
  refine ⟨fun i => by simp, fun i j hij => by simp [ne_of_lt hij]⟩

private lemma q58 {m : ℕ} {A B : Matrix (Fin m) (Fin m) (ZMod p)}
    (hA : q31 p A) (hB : q31 p B) : q31 p (A * B) := by
  constructor
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.1 i, hB.1 i, mul_one]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hB.2 k i hlt, mul_zero]
      · rw [hA.2 i k hgt, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro i j hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_or_ge i k with hik | hki
    · rw [hA.2 i k hik, zero_mul]
    · rw [hB.2 k j (lt_of_le_of_lt hki hij), mul_zero]

private lemma q59 {m : ℕ} {A : Matrix (Fin m) (Fin m) (ZMod p)}
    (hA : q31 p A) : A.det = 1 := by
  have hlt : A.BlockTriangular OrderDual.toDual := fun i j hij => hA.2 i j hij
  rw [Matrix.det_of_isLowerTriangular A hlt]
  simp [hA.1]

private def q35 (m : ℕ) : Submonoid (Matrix.GeneralLinearGroup (Fin m) (ZMod p)) where
  carrier := { A | q31 p A.val }
  one_mem' := q57 p m
  mul_mem' := fun hA hB => q58 p hA hB

private def q30 (m : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin m) (ZMod p)) :=
  { toSubmonoid := q35 p m
    inv_mem' := fun {A} hA => by
      have hfin : IsOfFinOrder A := isOfFinOrder_of_finite A
      have hpos : 0 < orderOf A := hfin.orderOf_pos
      have hinv : A⁻¹ = A ^ (orderOf A - 1) := by
        symm
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
      rw [hinv]
      exact (q35 p m).pow_mem hA _ }

private lemma q42 (m : ℕ) :
    Fintype.card { ij : Fin m × Fin m // ij.2 < ij.1 } = m.choose 2 := by
  classical
  have h1 : Fintype.card { ij : Fin m × Fin m // ij.2 < ij.1 } =
      ∑ i : Fin m, Fintype.card { j : Fin m // j < i } := by
    let e : { ij : Fin m × Fin m // ij.2 < ij.1 } ≃ Σ i : Fin m, { j : Fin m // j < i } :=
      { toFun := fun ⟨⟨i, j⟩, h⟩ => ⟨i, ⟨j, h⟩⟩
        invFun := fun ⟨i, ⟨j, h⟩⟩ => ⟨⟨i, j⟩, h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
  rw [h1, ← q50]
  congr 1
  ext i
  let e' : { j : Fin m // j < i } ≃ Fin i.val :=
    { toFun := fun ⟨j, hj⟩ => ⟨j.val, hj⟩
      invFun := fun k => ⟨⟨k.val, lt_trans k.isLt i.isLt⟩, k.isLt⟩
      left_inv := fun ⟨j, _⟩ => by ext; rfl
      right_inv := fun k => by ext; rfl }
  rw [Fintype.card_congr e', Fintype.card_fin]

private lemma q43 (m : ℕ) : Nat.card (q30 p m) = p ^ (m.choose 2) := by
  classical
  rw [Nat.card_eq_fintype_card]
  let e : q30 p m ≃ ({ ij : Fin m × Fin m // ij.2 < ij.1 } → ZMod p) :=
    { toFun := fun A ij => A.val.val ij.val.1 ij.val.2
      invFun := fun f =>
        let M : Matrix (Fin m) (Fin m) (ZMod p) := fun i j =>
          if h : j < i then f ⟨(i, j), h⟩ else if i = j then 1 else 0
        have hM : q31 p M := by
          refine ⟨fun i => by simp [M], fun i j hij => ?_⟩
          have h1 : ¬ j < i := not_lt.mpr (le_of_lt hij)
          have h2 : i ≠ j := ne_of_lt hij
          simp [M, h1, h2]
        have hdet : IsUnit M.det := by rw [q59 p hM]; exact isUnit_one
        ⟨Matrix.nonsingInvUnit M hdet, hM⟩
      left_inv := fun ⟨A, hA⟩ => by
        ext i j
        change (if h : j < i then A.val i j else if i = j then 1 else 0) = A.val i j
        rcases lt_trichotomy j i with hlt | heq | hgt
        · simp [hlt]
        · subst heq; simp [hA.1]
        · have h1 : ¬ j < i := not_lt.mpr (le_of_lt hgt)
          have h2 : i ≠ j := ne_of_lt hgt
          simp [h1, h2, hA.2 i j hgt]
      right_inv := fun f => by
        ext ⟨⟨i, j⟩, hij⟩
        change (if h : j < i then f ⟨(i, j), h⟩ else if i = j then 1 else 0) = f ⟨(i, j), hij⟩
        simp [hij] }
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, q42]

private noncomputable def q61 (m : ℕ) :
    Sylow p (Matrix.GeneralLinearGroup (Fin m) (ZMod p)) :=
  Sylow.ofCard (q30 p m) (by rw [q43, q11])

end Unitriangular

section Heisenberg

private structure Heis (p : ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p
deriving DecidableEq

private lemma Heis.ext {p : ℕ} {u v : Heis p} (ha : u.a = v.a) (hb : u.b = v.b)
    (hc : u.c = v.c) : u = v := by
  cases u; cases v; congr

private instance (p : ℕ) : Group (Heis p) where
  mul u v := ⟨u.a + v.a, u.b + v.b, u.c + v.c + u.a * v.b⟩
  one := ⟨0, 0, 0⟩
  inv u := ⟨-u.a, -u.b, -u.c + u.a * u.b⟩
  mul_assoc u v w := by
    apply Heis.ext
    · exact add_assoc u.a v.a w.a
    · exact add_assoc u.b v.b w.b
    · change (u.c + v.c + u.a * v.b) + w.c + (u.a + v.a) * w.b =
        u.c + (v.c + w.c + v.a * w.b) + u.a * (v.b + w.b)
      ring
  one_mul u := by
    apply Heis.ext
    · exact zero_add u.a
    · exact zero_add u.b
    · change 0 + u.c + 0 * u.b = u.c
      ring
  mul_one u := by
    apply Heis.ext
    · exact add_zero u.a
    · exact add_zero u.b
    · change u.c + 0 + u.a * 0 = u.c
      ring
  inv_mul_cancel u := by
    apply Heis.ext
    · exact neg_add_cancel u.a
    · exact neg_add_cancel u.b
    · change (-u.c + u.a * u.b) + u.c + (-u.a) * u.b = 0
      ring

private def q45 (p : ℕ) : Heis p ≃ ZMod p × ZMod p × ZMod p where
  toFun u := (u.a, u.b, u.c)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

private instance (p : ℕ) [NeZero p] : Fintype (Heis p) :=
  Fintype.ofEquiv _ (q45 p).symm

private lemma q62 (p : ℕ) [NeZero p] : Fintype.card (Heis p) = p ^ 3 := by
  rw [Fintype.card_congr (q45 p), Fintype.card_prod, Fintype.card_prod, ZMod.card]
  ring

private lemma q20 {p : ℕ} [Fact p.Prime] {M : Type*} [Group M]
    (hexp : Monoid.exponent M = p) (hnonab : ∃ x y : M, x * y ≠ y * x) : p ≠ 2 := by
  intro hp2
  have hsq : ∀ g : M, g ^ 2 = 1 := fun g => by
    have h := Monoid.pow_exponent_eq_one g
    rwa [hexp, hp2] at h
  have hinv : ∀ g : M, g⁻¹ = g := fun g => by
    have h := hsq g
    rw [sq] at h
    exact inv_eq_of_mul_eq_one_right h
  obtain ⟨x, y, hxy⟩ := hnonab
  apply hxy
  calc
    x * y = (x * y)⁻¹ := (hinv (x * y)).symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    _ = y * x := by rw [hinv y, hinv x]

private lemma q14 {G : Type*} [Group G]
    (hcyc : IsCyclic (G ⧸ Subgroup.center G)) : ∀ x y : G, x * y = y * x := by
  obtain ⟨q, hq⟩ := hcyc
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hrep : ∀ x : G, ∃ k : ℤ, ∃ z ∈ Subgroup.center G, x = g ^ k * z := by
    intro x
    obtain ⟨k, hk⟩ := hq (QuotientGroup.mk (s := Subgroup.center G) x)
    have hmk : QuotientGroup.mk (s := Subgroup.center G) (g ^ k) =
        QuotientGroup.mk (s := Subgroup.center G) x := by
      simpa using hk
    have hmem : (g ^ k)⁻¹ * x ∈ Subgroup.center G := (QuotientGroup.eq).mp hmk
    exact ⟨k, (g ^ k)⁻¹ * x, hmem, by group⟩
  intro x y
  obtain ⟨k, zx, hzx, rfl⟩ := hrep x
  obtain ⟨l, zy, hzy, rfl⟩ := hrep y
  have hzx' := Subgroup.mem_center_iff.mp hzx
  have hzy' := Subgroup.mem_center_iff.mp hzy
  calc
    g ^ k * zx * (g ^ l * zy) = g ^ k * (zx * g ^ l) * zy := by group
    _ = g ^ k * (g ^ l * zx) * zy := by rw [hzx' (g ^ l)]
    _ = (g ^ k * g ^ l) * (zx * zy) := by group
    _ = (g ^ l * g ^ k) * (zy * zx) := by
      rw [← zpow_add, add_comm, zpow_add, hzx' zy]
    _ = g ^ l * (g ^ k * zy) * zx := by group
    _ = g ^ l * (zy * g ^ k) * zx := by rw [hzy' (g ^ k)]
    _ = g ^ l * zy * (g ^ k * zx) := by group

private lemma q51 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = p ^ 2) : ∀ x y : G, x * y = y * x := by
  have hp : p.Prime := Fact.out
  have hpg : IsPGroup p G := IsPGroup.of_card hcard
  have hnt : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    exact one_lt_pow₀ hp.one_lt (by omega)
  have hZnt : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
  have hZdvd : Nat.card (Subgroup.center G) ∣ p ^ 2 := by
    rw [← hcard]
    exact Subgroup.card_subgroup_dvd_card (Subgroup.center G)
  have hZgt1 : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.mpr hZnt
  obtain ⟨k, hk2, hZeq⟩ := (Nat.dvd_prime_pow hp).mp hZdvd
  have hkpos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', pow_zero] at hZeq
    omega
  have hqcard : Nat.card (G ⧸ Subgroup.center G) = p ^ (2 - k) := by
    have hmul := Subgroup.card_mul_index (Subgroup.center G)
    rw [Subgroup.index_eq_card, hZeq, hcard] at hmul
    have hpow : p ^ k * p ^ (2 - k) = p ^ 2 := by rw [← pow_add, Nat.add_sub_of_le hk2]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) (hmul.trans hpow.symm)
  have hcyc : IsCyclic (G ⧸ Subgroup.center G) := by
    have hle1 : 2 - k ≤ 1 := by omega
    interval_cases (2 - k)
    · have h1 : Nat.card (G ⧸ Subgroup.center G) = 1 := by simpa using hqcard
      have : Subsingleton (G ⧸ Subgroup.center G) :=
        Finite.card_le_one_iff_subsingleton.mp h1.le
      exact isCyclic_of_subsingleton
    · have hp1 : Nat.card (G ⧸ Subgroup.center G) = p := by simpa using hqcard
      exact isCyclic_of_prime_card hp1
  exact q14 hcyc

private lemma q32 {p : ℕ} [Fact p.Prime] {M : Type*} [Group M] [Fintype M]
    (hcard : Fintype.card M = p ^ 3) (hexp : Monoid.exponent M = p)
    (hnonab : ∃ x y : M, x * y ≠ y * x) : Nonempty (M ≃* Heis p) := by
  have hp : p.Prime := Fact.out
  have hcard' : Nat.card M = p ^ 3 := by rw [Nat.card_eq_fintype_card, hcard]
  have hpg : IsPGroup p M := IsPGroup.of_card hcard'
  have hnt : Nontrivial M := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard']
    exact one_lt_pow₀ hp.one_lt (by omega)
  have hZnt : Nontrivial (Subgroup.center M) := hpg.center_nontrivial
  have hZgt1 : 1 < Nat.card (Subgroup.center M) := Finite.one_lt_card_iff_nontrivial.mpr hZnt
  have hZdvd : Nat.card (Subgroup.center M) ∣ p ^ 3 := by
    rw [← hcard']
    exact Subgroup.card_subgroup_dvd_card (Subgroup.center M)
  obtain ⟨k, hk3, hZeq⟩ := (Nat.dvd_prime_pow hp).mp hZdvd
  have hk1 : k = 1 := by
    have hk_ne0 : k ≠ 0 := by intro h0; rw [h0, pow_zero] at hZeq; omega
    have hk_ne3 : k ≠ 3 := by
      intro h3
      rw [h3] at hZeq
      have htop : Subgroup.center M = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (hZeq.trans hcard'.symm)
      obtain ⟨x, y, hxy⟩ := hnonab
      have hx : x ∈ Subgroup.center M := by rw [htop]; trivial
      exact hxy (Subgroup.mem_center_iff.mp hx y).symm
    have hk_ne2 : k ≠ 2 := by
      intro h2
      have hqcard : Nat.card (M ⧸ Subgroup.center M) = p := by
        have hmul := Subgroup.card_mul_index (Subgroup.center M)
        rw [Subgroup.index_eq_card, hZeq, h2, hcard'] at hmul
        have hpow : p ^ 2 * p = p ^ 3 := by ring
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (hmul.trans hpow.symm)
      have hcyc : IsCyclic (M ⧸ Subgroup.center M) := isCyclic_of_prime_card hqcard
      obtain ⟨x, y, hxy⟩ := hnonab
      exact hxy (q14 hcyc x y)
    omega
  have hZcard : Nat.card (Subgroup.center M) = p := by simpa [hk1] using hZeq
  have hqcard : Nat.card (M ⧸ Subgroup.center M) = p ^ 2 := by
    have hmul := Subgroup.card_mul_index (Subgroup.center M)
    rw [Subgroup.index_eq_card, hZcard, hcard'] at hmul
    have hpow : p * p ^ 2 = p ^ 3 := by ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos (hmul.trans hpow.symm)
  have hqcomm : ∀ a b : M ⧸ Subgroup.center M, a * b = b * a := q51 hqcard
  obtain ⟨x, y, hxy⟩ := hnonab
  set z : M := x⁻¹ * y⁻¹ * x * y
  have hz_center : z ∈ Subgroup.center M := by
    have hmk : QuotientGroup.mk (s := Subgroup.center M) z = 1 := by
      simp only [z, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [hqcomm (QuotientGroup.mk (s := Subgroup.center M) x)⁻¹
        (QuotientGroup.mk (s := Subgroup.center M) y)⁻¹]
      group
    exact (QuotientGroup.eq_one_iff z).mp hmk
  have hz_ne1 : z ≠ 1 := by
    intro h1
    apply hxy
    calc
      x * y = y * x * (x⁻¹ * y⁻¹ * x * y) := by group
      _ = y * x * z := rfl
      _ = y * x := by rw [h1, mul_one]
  have hpow_p : ∀ g : M, g ^ p = 1 := fun g => by
    have h := Monoid.pow_exponent_eq_one g
    rwa [hexp] at h
  have hord_z : orderOf z = p := by
    have hdvd : orderOf z ∣ p := orderOf_dvd_of_pow_eq_one (hpow_p z)
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) hz_ne1
    · exact hp'
  have hpow_mod : ∀ (g : M) (k : ℕ), g ^ (k % p) = g ^ k := by
    intro g k
    conv_rhs => rw [← Nat.div_add_mod k p]
    rw [pow_add, pow_mul, hpow_p g, one_pow, one_mul]
  have hz_comm : ∀ g : M, z * g = g * z := fun g => (Subgroup.mem_center_iff.mp hz_center g).symm
  have hzc : ∀ (k : ℕ) (w : M), z ^ k * w = w * z ^ k := by
    intro k w
    induction k with
    | zero => simp
    | succ k ihk => rw [pow_succ, mul_assoc, hz_comm w, ← mul_assoc, ihk, mul_assoc]
  have hxy_rel : x * y = y * x * z := by
    dsimp [z]; group
  have hxy_pow_r : ∀ b : ℕ, x * y ^ b = y ^ b * x * z ^ b := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      calc
        x * y ^ (b + 1) = (x * y ^ b) * y := by rw [pow_succ, mul_assoc]
        _ = (y ^ b * x * z ^ b) * y := by rw [ih]
        _ = y ^ b * (x * y) * z ^ b := by
          rw [mul_assoc (y ^ b * x), hzc b y, ← mul_assoc, mul_assoc (y ^ b)]
        _ = y ^ b * (y * x * z) * z ^ b := by rw [hxy_rel]
        _ = y ^ (b + 1) * x * z ^ (b + 1) := by
          rw [pow_succ, pow_succ]; group
  have hxy_pow : ∀ a b : ℕ, x ^ a * y ^ b = y ^ b * x ^ a * z ^ (a * b) := by
    intro a b
    induction a with
    | zero => simp
    | succ a ih =>
      calc
        x ^ (a + 1) * y ^ b = x ^ a * (x * y ^ b) := by rw [pow_succ, mul_assoc]
        _ = x ^ a * (y ^ b * x * z ^ b) := by rw [hxy_pow_r b]
        _ = (x ^ a * y ^ b) * x * z ^ b := by group
        _ = (y ^ b * x ^ a * z ^ (a * b)) * x * z ^ b := by rw [ih]
        _ = y ^ b * x ^ a * (z ^ (a * b) * x) * z ^ b := by group
        _ = y ^ b * x ^ a * (x * z ^ (a * b)) * z ^ b := by rw [hzc (a * b) x]
        _ = y ^ b * x ^ (a + 1) * z ^ ((a + 1) * b) := by
          rw [pow_succ, add_mul, one_mul, pow_add]; group
  have hpow_zmod_add : ∀ (g : M) (u v : ZMod p), g ^ (u + v).val = g ^ u.val * g ^ v.val := by
    intro g u v
    rw [ZMod.val_add, hpow_mod, pow_add]
  have hpow_zmod_mul : ∀ (g : M) (u v : ZMod p), g ^ (u * v).val = g ^ (u.val * v.val) := by
    intro g u v
    rw [ZMod.val_mul, hpow_mod]
  let ψ : Heis p →* M :=
    { toFun := fun u => y ^ u.b.val * x ^ u.a.val * z ^ u.c.val
      map_one' := by
        change y ^ (0 : ZMod p).val * x ^ (0 : ZMod p).val * z ^ (0 : ZMod p).val = 1
        simp
      map_mul' := fun u v => by
        change y ^ (u.b + v.b).val * x ^ (u.a + v.a).val * z ^ (u.c + v.c + u.a * v.b).val =
          (y ^ u.b.val * x ^ u.a.val * z ^ u.c.val) * (y ^ v.b.val * x ^ v.a.val * z ^ v.c.val)
        rw [hpow_zmod_add y, hpow_zmod_add x, hpow_zmod_add z, hpow_zmod_add z, hpow_zmod_mul z]
        calc
          y ^ u.b.val * y ^ v.b.val * (x ^ u.a.val * x ^ v.a.val) *
              (z ^ u.c.val * z ^ v.c.val * z ^ (u.a.val * v.b.val))
            = y ^ u.b.val * y ^ v.b.val * x ^ u.a.val *
                (x ^ v.a.val * z ^ (u.a.val * v.b.val)) * (z ^ u.c.val * z ^ v.c.val) := by
              have hzc_ord : z ^ u.c.val * z ^ v.c.val * z ^ (u.a.val * v.b.val) =
                  z ^ (u.a.val * v.b.val) * (z ^ u.c.val * z ^ v.c.val) :=
                (hzc (u.a.val * v.b.val) (z ^ u.c.val * z ^ v.c.val)).symm
              rw [hzc_ord]
              simp only [mul_assoc]
          _ = y ^ u.b.val * (y ^ v.b.val * x ^ u.a.val * z ^ (u.a.val * v.b.val)) *
                x ^ v.a.val * (z ^ u.c.val * z ^ v.c.val) := by
              rw [← hzc (u.a.val * v.b.val) (x ^ v.a.val)]
              simp only [mul_assoc]
          _ = y ^ u.b.val * (x ^ u.a.val * y ^ v.b.val) * x ^ v.a.val *
                (z ^ u.c.val * z ^ v.c.val) := by rw [← hxy_pow]
          _ = (y ^ u.b.val * x ^ u.a.val * z ^ u.c.val) *
                (y ^ v.b.val * x ^ v.a.val * z ^ v.c.val) := by
              have h1 := hzc u.c.val (y ^ v.b.val * x ^ v.a.val)
              calc
                y ^ u.b.val * (x ^ u.a.val * y ^ v.b.val) * x ^ v.a.val *
                    (z ^ u.c.val * z ^ v.c.val)
                  = y ^ u.b.val * x ^ u.a.val * ((y ^ v.b.val * x ^ v.a.val) * z ^ u.c.val) *
                      z ^ v.c.val := by simp only [mul_assoc]
                _ = y ^ u.b.val * x ^ u.a.val * (z ^ u.c.val * (y ^ v.b.val * x ^ v.a.val)) *
                      z ^ v.c.val := by rw [← h1]
                _ = _ := by simp only [mul_assoc] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro u hu
    change y ^ u.b.val * x ^ u.a.val * z ^ u.c.val = 1 at hu
    have hb0 : u.b = 0 := by
      have hcomm_x : x * (y ^ u.b.val * x ^ u.a.val * z ^ u.c.val) =
          (y ^ u.b.val * x ^ u.a.val * z ^ u.c.val) * x := by rw [hu, mul_one, one_mul]
      have hlhs : x * (y ^ u.b.val * x ^ u.a.val * z ^ u.c.val) =
          (y ^ u.b.val * x ^ u.a.val * z ^ u.c.val) * x * z ^ u.b.val := by
        calc
          x * (y ^ u.b.val * x ^ u.a.val * z ^ u.c.val)
            = (x * y ^ u.b.val) * x ^ u.a.val * z ^ u.c.val := by simp only [mul_assoc]
          _ = (y ^ u.b.val * x * z ^ u.b.val) * x ^ u.a.val * z ^ u.c.val := by
              rw [hxy_pow_r u.b.val]
          _ = y ^ u.b.val * x * (x ^ u.a.val * z ^ u.b.val) * z ^ u.c.val := by
              rw [mul_assoc (y ^ u.b.val * x), hzc u.b.val (x ^ u.a.val)]
          _ = y ^ u.b.val * (x * x ^ u.a.val) * (z ^ u.c.val * z ^ u.b.val) := by
              have hzc2 : z ^ u.b.val * z ^ u.c.val = z ^ u.c.val * z ^ u.b.val :=
                hzc u.b.val (z ^ u.c.val)
              simp only [mul_assoc, hzc2]
          _ = y ^ u.b.val * (x ^ u.a.val * x) * (z ^ u.c.val * z ^ u.b.val) := by
              rw [← pow_succ', ← pow_succ]
          _ = (y ^ u.b.val * x ^ u.a.val * z ^ u.c.val) * x * z ^ u.b.val := by
              have h1 := hzc u.c.val x
              calc
                y ^ u.b.val * (x ^ u.a.val * x) * (z ^ u.c.val * z ^ u.b.val)
                  = y ^ u.b.val * x ^ u.a.val * (x * z ^ u.c.val) * z ^ u.b.val := by
                    simp only [mul_assoc]
                _ = y ^ u.b.val * x ^ u.a.val * (z ^ u.c.val * x) * z ^ u.b.val := by rw [← h1]
                _ = _ := by simp only [mul_assoc]
      rw [hlhs, hu, one_mul] at hcomm_x
      have hzb1 : z ^ u.b.val = 1 := mul_left_cancel (a := x) (by simpa [mul_one] using hcomm_x)
      have hdvd : p ∣ u.b.val := by
        have h := orderOf_dvd_of_pow_eq_one hzb1
        rwa [hord_z] at h
      have hv0 : u.b.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd u.b.val_lt
      exact (ZMod.val_eq_zero u.b).mp hv0
    have ha0 : u.a = 0 := by
      rw [hb0, ZMod.val_zero, pow_zero, one_mul] at hu
      have hcomm_y : (x ^ u.a.val * z ^ u.c.val) * y = y * (x ^ u.a.val * z ^ u.c.val) := by
        rw [hu, mul_one, one_mul]
      have hlhs : (x ^ u.a.val * z ^ u.c.val) * y =
          y * (x ^ u.a.val * z ^ u.c.val) * z ^ u.a.val := by
        calc
          (x ^ u.a.val * z ^ u.c.val) * y = x ^ u.a.val * (z ^ u.c.val * y) := by
            simp only [mul_assoc]
          _ = x ^ u.a.val * (y * z ^ u.c.val) := by rw [hzc u.c.val y]
          _ = (x ^ u.a.val * y ^ 1) * z ^ u.c.val := by simp [mul_assoc]
          _ = (y ^ 1 * x ^ u.a.val * z ^ (u.a.val * 1)) * z ^ u.c.val := by rw [hxy_pow]
          _ = y * x ^ u.a.val * (z ^ u.a.val * z ^ u.c.val) := by simp only [pow_one, mul_one, mul_assoc]
          _ = y * (x ^ u.a.val * z ^ u.c.val) * z ^ u.a.val := by
              rw [hzc u.a.val (z ^ u.c.val)]; simp only [mul_assoc]
      rw [hlhs, hu, mul_one] at hcomm_y
      have hza1 : z ^ u.a.val = 1 := mul_left_cancel (a := y) (by simpa [mul_one] using hcomm_y)
      have hdvd : p ∣ u.a.val := by
        have h := orderOf_dvd_of_pow_eq_one hza1
        rwa [hord_z] at h
      have hv0 : u.a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd u.a.val_lt
      exact (ZMod.val_eq_zero u.a).mp hv0
    have hc0 : u.c = 0 := by
      rw [hb0, ha0] at hu
      simp only [ZMod.val_zero, pow_zero, one_mul] at hu
      have hdvd : p ∣ u.c.val := by
        have h := orderOf_dvd_of_pow_eq_one hu
        rwa [hord_z] at h
      have hv0 : u.c.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd u.c.val_lt
      exact (ZMod.val_eq_zero u.c).mp hv0
    exact Heis.ext ha0 hb0 hc0
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by rw [q62, hcard]⟩
  exact ⟨(MulEquiv.ofBijective ψ hψ_bij).symm⟩

end Heisenberg

section HeisExtGroup

private structure q1 (p n : ℕ) where
  v : Fin (n + 3) → ZMod p
deriving DecidableEq

private lemma q1.ext {p n : ℕ} {u w : q1 p n} (h : u.v = w.v) : u = w := by
  cases u; cases w; congr

private def idx0 (n : ℕ) : Fin (n + 3) := ⟨0, by omega⟩
private def idx1 (n : ℕ) : Fin (n + 3) := ⟨1, by omega⟩
private def q2 (n : ℕ) : Fin (n + 3) := Fin.last (n + 2)
private def q4 {n : ℕ} (j : Fin n) : Fin (n + 3) := ⟨j.val + 2, by omega⟩

private lemma q6 (n : ℕ) : idx0 n ≠ q2 n := by
  intro h; have := congrArg Fin.val h; simp [idx0, q2] at this

private lemma q8 (n : ℕ) : idx1 n ≠ q2 n := by
  intro h; have := congrArg Fin.val h; simp [idx1, q2] at this

private lemma q5 (n : ℕ) : idx0 n ≠ idx1 n := by
  intro h; have := congrArg Fin.val h; simp [idx0, idx1] at this

private lemma q16 {n : ℕ} (j : Fin n) : q4 j ≠ q2 n := by
  intro h; have := congrArg Fin.val h; simp [q4, q2] at this; omega

private lemma q10 {n : ℕ} (j : Fin n) : q4 j ≠ idx0 n := by
  intro h; have := congrArg Fin.val h; simp [q4, idx0] at this

private lemma q12 {n : ℕ} (j : Fin n) : q4 j ≠ idx1 n := by
  intro h; have := congrArg Fin.val h; simp [q4, idx1] at this

private instance (p n : ℕ) : Group (q1 p n) where
  mul u w := ⟨fun i => u.v i + w.v i + if i = q2 n then u.v (idx0 n) * w.v (idx1 n) else 0⟩
  one := ⟨0⟩
  inv u := ⟨fun i => -u.v i + if i = q2 n then u.v (idx0 n) * u.v (idx1 n) else 0⟩
  mul_assoc u w t := by
    apply q1.ext
    ext i
    change (u.v i + w.v i + if i = q2 n then u.v (idx0 n) * w.v (idx1 n) else 0) + t.v i +
        (if i = q2 n then (u.v (idx0 n) + w.v (idx0 n) +
          if idx0 n = q2 n then u.v (idx0 n) * w.v (idx1 n) else 0) * t.v (idx1 n) else 0) =
      u.v i + (w.v i + t.v i + if i = q2 n then w.v (idx0 n) * t.v (idx1 n) else 0) +
        (if i = q2 n then u.v (idx0 n) * (w.v (idx1 n) + t.v (idx1 n) +
          if idx1 n = q2 n then w.v (idx0 n) * t.v (idx1 n) else 0) else 0)
    simp only [q6, q8, ↓reduceIte, add_zero]
    split_ifs <;> ring
  one_mul u := by
    apply q1.ext
    ext i
    change 0 + u.v i + (if i = q2 n then 0 * u.v (idx1 n) else 0) = u.v i
    simp
  mul_one u := by
    apply q1.ext
    ext i
    change u.v i + 0 + (if i = q2 n then u.v (idx0 n) * 0 else 0) = u.v i
    simp
  inv_mul_cancel u := by
    apply q1.ext
    ext i
    change (-u.v i + if i = q2 n then u.v (idx0 n) * u.v (idx1 n) else 0) + u.v i +
        (if i = q2 n then (-u.v (idx0 n) +
          if idx0 n = q2 n then u.v (idx0 n) * u.v (idx1 n) else 0) * u.v (idx1 n) else 0) = 0
    simp only [q6, ↓reduceIte, add_zero]
    split_ifs <;> ring

private lemma q1.one_v {p n : ℕ} (i : Fin (n + 3)) : (1 : q1 p n).v i = 0 := rfl

private lemma q1.mul_v {p n : ℕ} (u w : q1 p n) (i : Fin (n + 3)) :
    (u * w).v i = u.v i + w.v i + if i = q2 n then u.v (idx0 n) * w.v (idx1 n) else 0 := rfl

private lemma q1.inv_v {p n : ℕ} (u : q1 p n) (i : Fin (n + 3)) :
    u⁻¹.v i = -u.v i + if i = q2 n then u.v (idx0 n) * u.v (idx1 n) else 0 := rfl

private def q52 (p n : ℕ) : q1 p n ≃ (Fin (n + 3) → ZMod p) where
  toFun := q1.v
  invFun := q1.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

private instance (p n : ℕ) [NeZero p] : Fintype (q1 p n) :=
  Fintype.ofEquiv _ (q52 p n).symm

private def q55 (p n : ℕ) :
    Heis p × Multiplicative (Fin n → ZMod p) ≃* q1 p n where
  toFun := fun ⟨h, e⟩ =>
    ⟨fun i =>
      if h0 : i = idx0 n then h.a
      else if h1 : i = idx1 n then h.b
      else if hL : i = q2 n then h.c
      else (Multiplicative.toAdd e) ⟨i.val - 2, by
        have hne0 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
        have hne1 : i.val ≠ 1 := fun hv => h1 (Fin.ext hv)
        have hnel : i.val ≠ n + 2 := fun hv => hL (Fin.ext hv)
        omega⟩⟩
  invFun := fun u =>
    (⟨u.v (idx0 n), u.v (idx1 n), u.v (q2 n)⟩,
     Multiplicative.ofAdd (fun j : Fin n => u.v (q4 j)))
  left_inv := fun ⟨h, e⟩ => by
    apply Prod.ext
    · apply Heis.ext
      · simp
      · simp [(q5 n).symm]
      · simp [(q6 n).symm, (q8 n).symm]
    · apply Multiplicative.toAdd.injective
      ext j
      simp only [toAdd_ofAdd, q10, q12, q16, ↓reduceDIte]
      congr 1
  right_inv := fun u => by
    apply q1.ext
    ext i
    by_cases h0 : i = idx0 n
    · subst h0; simp
    · by_cases h1 : i = idx1 n
      · subst h1; simp [h0]
      · by_cases hl : i = q2 n
        · subst hl; simp [h0, h1]
        · simp only [h0, h1, hl, ↓reduceDIte, toAdd_ofAdd]
          congr 1
          ext
          have hne0 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
          have hne1 : i.val ≠ 1 := fun hv => h1 (Fin.ext hv)
          simp [q4]
          omega
  map_mul' := fun ⟨h₁, e₁⟩ ⟨h₂, e₂⟩ => by
    apply q1.ext
    ext i
    rw [q1.mul_v]
    change (if h0 : i = idx0 n then h₁.a + h₂.a
      else if h1 : i = idx1 n then h₁.b + h₂.b
      else if hL : i = q2 n then h₁.c + h₂.c + h₁.a * h₂.b
      else (Multiplicative.toAdd e₁ + Multiplicative.toAdd e₂) _) = _
    by_cases h0 : i = idx0 n
    · subst h0; simp [q6]
    · by_cases h1 : i = idx1 n
      · subst h1; simp [h0, q8]
      · by_cases hl : i = q2 n
        · subst hl; simp [h0, h1, (q5 n).symm]
        · simp [h0, h1, hl]

end HeisExtGroup

section Embedding

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

private lemma q9 {ι κ R : Type*} [Fintype κ] [DecidableEq κ] [Semiring R]
    (M : Matrix ι κ R) (j : κ) (i : ι) :
    M.mulVec (Pi.single j (1 : R)) i = M i j := by
  rw [Matrix.mulVec, dotProduct]
  simp [Pi.single_apply]

private lemma q48 (hp2 : p ≠ 2) : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hge : 2 ≤ p := hp.two_le
    exact hp2 (by omega)
  exact mul_inv_cancel₀ h2ne

private def q3 (A : q30 p (n + 3)) (u : q1 p n) : q1 p n :=
  ⟨fun i =>
    A.val.val.mulVec u.v i +
      if i = q2 n then (2 : ZMod p)⁻¹ * A.val.val (idx1 n) (idx0 n) * u.v (idx0 n) ^ 2
      else 0⟩

private lemma q27 (A : q30 p (n + 3)) (v : Fin (n + 3) → ZMod p) :
    A.val.val.mulVec v (idx0 n) = v (idx0 n) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (idx0 n)]
  · rw [A.prop.1 (idx0 n), one_mul]
  · intro j _ hj
    have hlt : idx0 n < j := lt_of_le_of_ne (Nat.zero_le j.val) (Ne.symm hj)
    rw [A.prop.2 (idx0 n) j hlt, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma q46 (A : q30 p (n + 3)) (v : Fin (n + 3) → ZMod p) :
    A.val.val.mulVec v (idx1 n) = A.val.val (idx1 n) (idx0 n) * v (idx0 n) + v (idx1 n) := by
  rw [Matrix.mulVec, dotProduct]
  have hsum : ∑ j : Fin (n + 3), A.val.val (idx1 n) j * v j =
      ∑ j ∈ ({idx0 n, idx1 n} : Finset (Fin (n + 3))), A.val.val (idx1 n) j * v j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hlt : idx1 n < j := by
      change 1 < j.val
      have h0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
      have h1 : j.val ≠ 1 := fun h => hj.2 (Fin.ext h)
      omega
    rw [A.prop.2 (idx1 n) j hlt, zero_mul]
  rw [hsum, Finset.sum_pair (q5 n), A.prop.1 (idx1 n), one_mul]

private lemma q56 (A B : q30 p (n + 3)) :
    (A * B).val.val (idx1 n) (idx0 n) =
      A.val.val (idx1 n) (idx0 n) + B.val.val (idx1 n) (idx0 n) := by
  change (A.val.val * B.val.val) (idx1 n) (idx0 n) = _
  rw [Matrix.mul_apply]
  have hsum : ∑ k : Fin (n + 3), A.val.val (idx1 n) k * B.val.val k (idx0 n) =
      ∑ k ∈ ({idx0 n, idx1 n} : Finset (Fin (n + 3))),
        A.val.val (idx1 n) k * B.val.val k (idx0 n) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hlt : idx1 n < k := by
      change 1 < k.val
      have h0 : k.val ≠ 0 := fun h => hk.1 (Fin.ext h)
      have h1 : k.val ≠ 1 := fun h => hk.2 (Fin.ext h)
      omega
    rw [A.prop.2 (idx1 n) k hlt, zero_mul]
  rw [hsum, Finset.sum_pair (q5 n), B.prop.1 (idx0 n), A.prop.1 (idx1 n),
    mul_one, one_mul]

private lemma q36 (A : q30 p (n + 3)) (i : Fin (n + 3)) :
    A.val.val i (q2 n) = if i = q2 n then 1 else 0 := by
  by_cases hi : i = q2 n
  · subst hi; simp [A.prop.1]
  · simp only [hi, ↓reduceIte]
    have hlt : i < q2 n := lt_of_le_of_ne (Fin.le_last i) hi
    exact A.prop.2 i (q2 n) hlt

private lemma q53 (hp2 : p ≠ 2) (A : q30 p (n + 3)) (u w : q1 p n) :
    q3 p n A (u * w) = q3 p n A u * q3 p n A w := by
  have h2 := q48 p hp2
  have huv : (u * w).v = u.v + w.v + (u.v (idx0 n) * w.v (idx1 n)) • Pi.single (q2 n) 1 := by
    ext i
    rw [q1.mul_v]
    by_cases hi : i = q2 n
    · subst hi; simp
    · simp [hi]
  have hu0 : (q3 p n A u).v (idx0 n) = u.v (idx0 n) := by
    simp [q3, q6, q27]
  have hw1 : (q3 p n A w).v (idx1 n) =
      A.val.val (idx1 n) (idx0 n) * w.v (idx0 n) + w.v (idx1 n) := by
    simp [q3, q8, q46]
  have huw0 : (u * w).v (idx0 n) = u.v (idx0 n) + w.v (idx0 n) := by
    rw [q1.mul_v]; simp [q6]
  apply q1.ext
  ext i
  rw [q1.mul_v]
  change A.val.val.mulVec (u * w).v i +
      (if i = q2 n then (2 : ZMod p)⁻¹ * A.val.val (idx1 n) (idx0 n) * (u * w).v (idx0 n) ^ 2
        else 0) =
    (q3 p n A u).v i + (q3 p n A w).v i +
      (if i = q2 n then (q3 p n A u).v (idx0 n) * (q3 p n A w).v (idx1 n)
        else 0)
  rw [huw0, hu0, hw1, huv, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hsingle : (A.val.val.mulVec (Pi.single (q2 n) 1)) i =
      if i = q2 n then 1 else 0 := by
    rw [q9, q36]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsingle, q3]
  by_cases hi : i = q2 n
  · subst hi
    simp only [↓reduceIte, mul_one]
    have hq : (2 : ZMod p)⁻¹ * A.val.val (idx1 n) (idx0 n) * (u.v (idx0 n) + w.v (idx0 n)) ^ 2 =
        (2 : ZMod p)⁻¹ * A.val.val (idx1 n) (idx0 n) * u.v (idx0 n) ^ 2 +
        (2 : ZMod p)⁻¹ * A.val.val (idx1 n) (idx0 n) * w.v (idx0 n) ^ 2 +
        A.val.val (idx1 n) (idx0 n) * u.v (idx0 n) * w.v (idx0 n) := by
      calc
        (2 : ZMod p)⁻¹ * A.val.val (idx1 n) (idx0 n) * (u.v (idx0 n) + w.v (idx0 n)) ^ 2
          = (2 : ZMod p)⁻¹ * A.val.val (idx1 n) (idx0 n) * u.v (idx0 n) ^ 2 +
            (2 : ZMod p)⁻¹ * A.val.val (idx1 n) (idx0 n) * w.v (idx0 n) ^ 2 +
            ((2 : ZMod p) * (2 : ZMod p)⁻¹) * A.val.val (idx1 n) (idx0 n) *
              u.v (idx0 n) * w.v (idx0 n) := by ring
        _ = _ := by rw [h2, one_mul]
    rw [hq]
    ring
  · simp only [hi, ↓reduceIte, mul_zero, add_zero]

private lemma q22 (A B : q30 p (n + 3)) (u : q1 p n) :
    q3 p n (A * B) u = q3 p n A (q3 p n B u) := by
  have hBu : (q3 p n B u).v =
      B.val.val.mulVec u.v +
        ((2 : ZMod p)⁻¹ * B.val.val (idx1 n) (idx0 n) * u.v (idx0 n) ^ 2) •
          Pi.single (q2 n) 1 := by
    ext i
    by_cases hi : i = q2 n
    · subst hi; simp [q3]
    · simp [q3, hi]
  have hBu0 : (q3 p n B u).v (idx0 n) = u.v (idx0 n) := by
    simp [q3, q6, q27]
  apply q1.ext
  ext i
  change (A * B).val.val.mulVec u.v i +
      (if i = q2 n then (2 : ZMod p)⁻¹ * (A * B).val.val (idx1 n) (idx0 n) * u.v (idx0 n) ^ 2
        else 0) =
    A.val.val.mulVec (q3 p n B u).v i +
      (if i = q2 n then
        (2 : ZMod p)⁻¹ * A.val.val (idx1 n) (idx0 n) * (q3 p n B u).v (idx0 n) ^ 2
        else 0)
  rw [hBu0, hBu, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have hsingle : (A.val.val.mulVec (Pi.single (q2 n) 1)) i =
      if i = q2 n then 1 else 0 := by
    rw [q9, q36]
  have hAB : (A * B).val.val = A.val.val * B.val.val := rfl
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsingle]
  by_cases hi : i = q2 n
  · subst hi
    simp only [↓reduceIte, mul_one]
    rw [q56, hAB]
    ring
  · simp only [hi, ↓reduceIte, mul_zero, add_zero, hAB]

private lemma q25 (u : q1 p n) :
    q3 p n 1 u = u := by
  apply q1.ext
  ext i
  change (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) (ZMod p)).mulVec u.v i +
      (if i = q2 n then
        (2 : ZMod p)⁻¹ * (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) (ZMod p)) (idx1 n) (idx0 n) *
          u.v (idx0 n) ^ 2
      else 0) = u.v i
  have h10 : (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) (ZMod p)) (idx1 n) (idx0 n) = 0 := by
    simp [(q5 n).symm]
  rw [Matrix.one_mulVec, h10]
  simp

private def q21 (hp2 : p ≠ 2) : q30 p (n + 3) →* MulAut (q1 p n) where
  toFun A :=
    { toFun := q3 p n A
      invFun := q3 p n A⁻¹
      left_inv := fun u => by rw [← q22, inv_mul_cancel, q25]
      right_inv := fun u => by rw [← q22, mul_inv_cancel, q25]
      map_mul' := q53 p n hp2 A }
  map_one' := by ext u; exact q25 p n u
  map_mul' A B := by ext u; exact q22 p n A B u

private lemma q17 (hp2 : p ≠ 2) : Function.Injective (q21 p n hp2) := by
  rw [injective_iff_map_eq_one]
  intro A hA
  have hfix : ∀ u : q1 p n, q3 p n A u = u := fun u => by
    have := congrArg (fun f : MulAut (q1 p n) => f u) hA
    exact this
  have h10 : A.val.val (idx1 n) (idx0 n) = 0 := by
    have h := congrArg (fun u : q1 p n => u.v (idx1 n)) (hfix ⟨Pi.single (idx0 n) 1⟩)
    simp only [q3, q8, ↓reduceIte, add_zero, q9,
      Pi.single_eq_of_ne (q5 n).symm] at h
    exact h
  ext i j
  have h := congrArg (fun u : q1 p n => u.v i) (hfix ⟨Pi.single j 1⟩)
  simp only [q3, h10, mul_zero, zero_mul, ite_self, add_zero, q9] at h
  change A.val.val i j = (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) (ZMod p)) i j
  rw [h, Matrix.one_apply, Pi.single_apply]

end Embedding

section AutUpperBound

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

private def gen (k : Fin (n + 3)) : q1 p n := ⟨Pi.single k 1⟩

private lemma q18 (k : Fin (n + 3)) (m : ℕ) :
    (gen p n k ^ m).v = fun i => if i = k then (m : ZMod p) else 0 := by
  induction m with
  | zero =>
    ext i
    rw [pow_zero, q1.one_v]
    simp
  | succ m ih =>
    rw [pow_succ]
    ext i
    rw [q1.mul_v, ih]
    have hprod : (if idx0 n = k then (m : ZMod p) else 0) * (gen p n k).v (idx1 n) = 0 := by
      by_cases hk : idx0 n = k
      · subst hk
        simp [gen, Pi.single_eq_of_ne (q5 n).symm]
      · simp [hk]
    rw [hprod, ite_self, add_zero]
    simp only [gen, Pi.single_apply, Nat.cast_add, Nat.cast_one]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]

private lemma q33 (u : q1 p n) :
    u ∈ Subgroup.center (q1 p n) ↔ u.v (idx0 n) = 0 ∧ u.v (idx1 n) = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hu
    have h1 := congrArg (fun x : q1 p n => x.v (q2 n)) (hu (gen p n (idx1 n)))
    have h0 := congrArg (fun x : q1 p n => x.v (q2 n)) (hu (gen p n (idx0 n)))
    rw [q1.mul_v, q1.mul_v] at h1 h0
    simp only [↓reduceIte, gen, Pi.single_eq_same, Pi.single_eq_of_ne (q5 n),
      Pi.single_eq_of_ne (q5 n).symm, Pi.single_eq_of_ne (q6 n).symm,
      Pi.single_eq_of_ne (q8 n).symm, zero_add, add_zero, zero_mul, mul_zero,
      mul_one, one_mul] at h1 h0
    exact ⟨by simpa using h1.symm, by simpa using h0⟩
  · rintro ⟨h0, h1⟩ w
    apply q1.ext
    ext i
    rw [q1.mul_v, q1.mul_v]
    simp [h0, h1, add_comm]

private lemma q23 (x y : q1 p n) :
    (x * y * x⁻¹ * y⁻¹).v =
      fun i => if i = q2 n then x.v (idx0 n) * y.v (idx1 n) - y.v (idx0 n) * x.v (idx1 n)
        else 0 := by
  ext i
  simp only [q1.mul_v, q1.inv_v, q6, q8, ↓reduceIte, add_zero]
  split_ifs <;> ring

private lemma q7 (φ : MulAut (q1 p n)) (u : q1 p n) :
    u.v (idx0 n) = 0 ∧ u.v (idx1 n) = 0 →
      (φ u).v (idx0 n) = 0 ∧ (φ u).v (idx1 n) = 0 := by
  intro hu
  rw [← q33] at hu ⊢
  rw [Subgroup.mem_center_iff] at hu ⊢
  intro w
  calc
    w * φ u = φ (φ.symm w) * φ u := by simp
    _ = φ (φ.symm w * u) := (map_mul φ _ _).symm
    _ = φ (u * φ.symm w) := by rw [hu (φ.symm w)]
    _ = φ u * w := by simp

private lemma q47 (φ : MulAut (q1 p n)) (u : q1 p n) :
    (∀ i, i ≠ q2 n → u.v i = 0) → (∀ i, i ≠ q2 n → (φ u).v i = 0) := by
  intro hu
  let x : q1 p n := ⟨Pi.single (idx0 n) (u.v (q2 n))⟩
  let y : q1 p n := gen p n (idx1 n)
  have hu_eq : u = x * y * x⁻¹ * y⁻¹ := by
    apply q1.ext
    rw [q23]
    ext i
    by_cases hi : i = q2 n
    · subst hi
      simp [x, y, gen, Pi.single_eq_of_ne (q5 n),
        Pi.single_eq_of_ne (q5 n).symm]
    · simp [hi, hu i hi]
  rw [hu_eq, map_mul, map_mul, map_mul, map_inv, map_inv, q23]
  intro i hi
  simp [hi]

private def q37 (u : q1 p n) : q1 p n :=
  ((List.finRange n).map (fun j => gen p n (q4 j) ^ (u.v (q4 j)).val)).prod

private lemma q49 (u : q1 p n) (l : List (Fin n)) (hl : l.Nodup) :
    ((l.map (fun j => gen p n (q4 j) ^ (u.v (q4 j)).val)).prod).v =
      fun i => if ∃ j ∈ l, q4 j = i then u.v i else 0 := by
  induction l with
  | nil =>
    ext i
    rw [List.map_nil, List.prod_nil, q1.one_v]
    simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons]
    ext i
    rw [q1.mul_v, q18, ih hl.2]
    dsimp only
    have h0 : (if idx0 n = q4 a then ((u.v (q4 a)).val : ZMod p) else 0) = 0 := by
      simp [(q10 a).symm]
    rw [h0, zero_mul, ite_self, add_zero]
    by_cases hia : i = q4 a
    · subst hia
      have hnot : ¬ ∃ j ∈ t, q4 j = q4 a := by
        rintro ⟨j, hjt, hj⟩
        have : j = a := Fin.ext (by have := congrArg Fin.val hj; simp [q4] at this; omega)
        exact hl.1 (this ▸ hjt)
      simp [hnot]
    · simp [hia, Ne.symm hia]

private lemma q19 (u : q1 p n) :
    u = gen p n (idx1 n) ^ (u.v (idx1 n)).val *
        gen p n (idx0 n) ^ (u.v (idx0 n)).val *
        q37 p n u *
        gen p n (q2 n) ^ (u.v (q2 n)).val := by
  have h10 : (gen p n (idx1 n) ^ (u.v (idx1 n)).val *
      gen p n (idx0 n) ^ (u.v (idx0 n)).val).v =
      fun k => if k = idx1 n then u.v (idx1 n) else if k = idx0 n then u.v (idx0 n) else 0 := by
    ext k
    rw [q1.mul_v, q18, q18]
    simp only [q5, (q5 n).symm, ↓reduceIte, zero_mul, ite_self, add_zero,
      ZMod.natCast_zmod_val]
    by_cases hk1 : k = idx1 n
    · subst hk1; simp [(q5 n).symm]
    · by_cases hk0 : k = idx0 n
      · subst hk0; simp [hk1]
      · simp [hk1, hk0]
  have hmid : (q37 p n u).v =
      fun i => if ∃ j ∈ List.finRange n, q4 j = i then u.v i else 0 :=
    q49 p n u (List.finRange n) (List.nodup_finRange n)
  have hnot1 : ¬ ∃ j ∈ List.finRange n, q4 j = idx1 n := by
    rintro ⟨j, _, hj⟩; exact q12 j hj
  have hnot0 : ¬ ∃ j ∈ List.finRange n, q4 j = idx0 n := by
    rintro ⟨j, _, hj⟩; exact q10 j hj
  have hnotL : ¬ ∃ j ∈ List.finRange n, q4 j = q2 n := by
    rintro ⟨j, _, hj⟩; exact q16 j hj
  apply q1.ext
  ext i
  rw [q1.mul_v, q1.mul_v, h10, hmid, q18]
  dsimp only
  simp only [hnot1, q8, ↓reduceIte, mul_zero, ZMod.natCast_zmod_val]
  by_cases hi1 : i = idx1 n
  · subst hi1; simp [q8, q12]
  · by_cases hi0 : i = idx0 n
    · subst hi0; simp [hi1, q6, q10]
    · by_cases hiL : i = q2 n
      · subst hiL; simp [hi1, hi0, q16]
      · have hex : ∃ j : Fin n, q4 j = i := by
          have hne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          have hne1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
          have hneL : i.val ≠ n + 2 := fun h => hiL (Fin.ext h)
          refine ⟨⟨i.val - 2, by omega⟩, Fin.ext ?_⟩
          simp [q4]; omega
        simp [hi1, hi0, hiL, hex]

private def q41 (u : q1 p n) : Fin 2 → ZMod p :=
  fun i => u.v ⟨i.val, by omega⟩

private lemma q38 (u w : q1 p n) :
    q41 p n (u * w) = q41 p n u + q41 p n w := by
  ext i
  have hne : (⟨i.val, by omega⟩ : Fin (n + 3)) ≠ q2 n := by
    intro h; have := congrArg Fin.val h; simp [q2] at this; omega
  simp only [q41, q1.mul_v, hne, ↓reduceIte, add_zero, Pi.add_apply]

private lemma q60 (u : q1 p n) (m : ℕ) :
    q41 p n (u ^ m) = (m : ZMod p) • q41 p n u := by
  induction m with
  | zero => ext i; simp [q41, q1.one_v]
  | succ m ih =>
    rw [pow_succ, q38, ih]
    ext i
    simp [Nat.cast_add, add_mul]

private def M2 (φ : MulAut (q1 p n)) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  fun i j => (φ (gen p n ⟨j.val, by omega⟩)).v ⟨i.val, by omega⟩

private lemma q39 (φ : MulAut (q1 p n)) (u : q1 p n) :
    q41 p n (φ u) = (M2 p n φ).mulVec (q41 p n u) := by
  have hz : ∀ j : Fin n,
      (φ (gen p n (q4 j) ^ (u.v (q4 j)).val)).v (idx0 n) = 0 ∧
      (φ (gen p n (q4 j) ^ (u.v (q4 j)).val)).v (idx1 n) = 0 := fun j => by
    apply q7
    rw [q18]
    simp [(q10 j).symm, (q12 j).symm]
  have hprod_z : q41 p n (φ (q37 p n u)) = 0 := by
    dsimp [q37]
    rw [map_list_prod]
    have : ∀ l : List (Fin n),
        q41 p n ((l.map (fun j => gen p n (q4 j) ^ (u.v (q4 j)).val)).map φ).prod = 0 := by
      intro l
      induction l with
      | nil => ext i; simp [q41, q1.one_v]
      | cons a t ih =>
        rw [List.map_cons, List.map_cons, List.prod_cons, q38, ih, add_zero]
        ext i
        fin_cases i
        · exact (hz a).1
        · exact (hz a).2
    exact this (List.finRange n)
  have hlast_z : q41 p n (φ (gen p n (q2 n) ^ (u.v (q2 n)).val)) = 0 := by
    have h := q7 p n φ (gen p n (q2 n) ^ (u.v (q2 n)).val) (by
      rw [q18]; simp [q6, q8])
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  conv_lhs => rw [q19 p n u]
  rw [map_mul, map_mul, map_mul, q38, q38, q38, hprod_z, hlast_z,
    add_zero, add_zero, map_pow, map_pow, q60, q60]
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ZMod.natCast_zmod_val, M2, q41,
    Fin.val_zero, Fin.val_one, idx0, idx1]
  ring

private lemma q63 : M2 p n 1 = 1 := by
  ext i j
  simp only [M2, MulAut.one_apply, gen, Matrix.one_apply, Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (⟨i.val, by omega⟩ : Fin (n + 3)) ≠ ⟨j.val, by omega⟩ := fun h =>
      hij (Fin.ext (congrArg (Fin.val : Fin (n + 3) → ℕ) h))
    simp [hij, hne]

private lemma q64 (φ ψ : MulAut (q1 p n)) :
    M2 p n (φ * ψ) = M2 p n φ * M2 p n ψ := by
  ext i j
  have h := congrFun (q39 p n φ (ψ (gen p n ⟨j.val, by omega⟩))) i
  rw [q39 p n ψ, Matrix.mulVec_mulVec] at h
  have hj : q41 p n (gen p n ⟨j.val, by omega⟩) = Pi.single j 1 := by
    ext k
    simp only [q41, gen, Pi.single_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : (⟨k.val, by omega⟩ : Fin (n + 3)) ≠ ⟨j.val, by omega⟩ := fun h =>
        hkj (Fin.ext (congrArg (Fin.val : Fin (n + 3) → ℕ) h))
      simp [hkj, hne]
  rw [hj, q9] at h
  exact h

private def pi2 : MulAut (q1 p n) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p) where
  toFun φ :=
    { val := M2 p n φ
      inv := M2 p n φ⁻¹
      val_inv := by rw [← q64, mul_inv_cancel, q63]
      inv_val := by rw [← q64, inv_mul_cancel, q63] }
  map_one' := Units.ext (q63 p n)
  map_mul' φ ψ := Units.ext (q64 p n φ ψ)

private def q34 (u : q1 p n) : Fin n → ZMod p :=
  fun j => u.v (q4 j)

private lemma q54 (u w : q1 p n) :
    q34 p n (u * w) = q34 p n u + q34 p n w := by
  ext j
  simp only [q34, q1.mul_v, q16, ↓reduceIte, add_zero, Pi.add_apply]

private lemma q65 (u : q1 p n) (m : ℕ) :
    q34 p n (u ^ m) = (m : ZMod p) • q34 p n u := by
  induction m with
  | zero => ext j; simp [q34, q1.one_v]
  | succ m ih =>
    rw [pow_succ, q54, ih]
    ext j
    simp [Nat.cast_add, add_mul]

private def MN (φ : MulAut (q1 p n)) : Matrix (Fin n) (Fin n) (ZMod p) :=
  fun i j => (φ (gen p n (q4 j))).v (q4 i)

private lemma q40 (φ : MulAut (q1 p n)) (u : q1 p n)
    (hu0 : u.v (idx0 n) = 0) (hu1 : u.v (idx1 n) = 0) :
    q34 p n (φ u) = (MN p n φ).mulVec (q34 p n u) := by
  have hlast : q34 p n (φ (gen p n (q2 n) ^ (u.v (q2 n)).val)) = 0 := by
    have h := q47 p n φ (gen p n (q2 n) ^ (u.v (q2 n)).val) (by
      intro i hi; rw [q18]; simp [hi])
    ext j
    exact h (q4 j) (q16 j)
  conv_lhs => rw [q19 p n u]
  rw [hu0, hu1]
  simp only [ZMod.val_zero, pow_zero, one_mul]
  rw [map_mul, q54, hlast, add_zero]
  dsimp [q37]
  rw [map_list_prod]
  have hlist : ∀ l : List (Fin n),
      q34 p n ((l.map (fun j => gen p n (q4 j) ^ (u.v (q4 j)).val)).map φ).prod =
        (l.map (fun j => u.v (q4 j) • q34 p n (φ (gen p n (q4 j))))).sum := by
    intro l
    induction l with
    | nil => ext i; simp [q34, q1.one_v]
    | cons a t ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, q54, ih,
        List.map_cons, List.sum_cons, map_pow, q65, ZMod.natCast_zmod_val]
  rw [hlist (List.finRange n)]
  have hsum_eq :
      ((List.finRange n).map (fun j => u.v (q4 j) • q34 p n (φ (gen p n (q4 j))))).sum =
      ∑ j : Fin n, u.v (q4 j) • q34 p n (φ (gen p n (q4 j))) := by
    rw [← Fin.sum_univ_def]
  rw [hsum_eq]
  ext i
  rw [Matrix.mulVec, dotProduct]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, MN, q34, mul_comm]

private lemma q66 : MN p n 1 = 1 := by
  ext i j
  simp only [MN, MulAut.one_apply, gen, Matrix.one_apply, Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : q4 i ≠ q4 j := fun h =>
      hij (Fin.ext (by have := congrArg Fin.val h; simp [q4] at this; omega))
    simp [hij, hne]

private lemma q67 (φ ψ : MulAut (q1 p n)) :
    MN p n (φ * ψ) = MN p n φ * MN p n ψ := by
  ext i j
  have hz : (ψ (gen p n (q4 j))).v (idx0 n) = 0 ∧ (ψ (gen p n (q4 j))).v (idx1 n) = 0 := by
    apply q7
    simp [gen, Pi.single_eq_of_ne (q10 j).symm, Pi.single_eq_of_ne (q12 j).symm]
  have h := congrFun (q40 p n φ (ψ (gen p n (q4 j))) hz.1 hz.2) i
  have hgj0 : (gen p n (q4 j)).v (idx0 n) = 0 := by
    simp [gen, Pi.single_eq_of_ne (q10 j).symm]
  have hgj1 : (gen p n (q4 j)).v (idx1 n) = 0 := by
    simp [gen, Pi.single_eq_of_ne (q12 j).symm]
  rw [q40 p n ψ _ hgj0 hgj1, Matrix.mulVec_mulVec] at h
  have hj : q34 p n (gen p n (q4 j)) = Pi.single j 1 := by
    ext k
    simp only [q34, gen, Pi.single_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : q4 k ≠ q4 j := fun h =>
        hkj (Fin.ext (by have := congrArg Fin.val h; simp [q4] at this; omega))
      simp [hkj, hne]
  rw [hj, q9] at h
  exact h

private def piN : MulAut (q1 p n) →* Matrix.GeneralLinearGroup (Fin n) (ZMod p) where
  toFun φ :=
    { val := MN p n φ
      inv := MN p n φ⁻¹
      val_inv := by rw [← q67, mul_inv_cancel, q66]
      inv_val := by rw [← q67, inv_mul_cancel, q66] }
  map_one' := Units.ext (q66 p n)
  map_mul' φ ψ := Units.ext (q67 p n φ ψ)

private def q15 :
    MulAut (q1 p n) →*
      Matrix.GeneralLinearGroup (Fin 2) (ZMod p) ×
      Matrix.GeneralLinearGroup (Fin n) (ZMod p) :=
  (pi2 p n).prod (piN p n)

private lemma q44 :
    Nat.card (q15 p n).ker ≤ p ^ (3 * n + 2) := by
  classical
  let f : (q15 p n).ker →
      (Fin (n + 1) → ZMod p) × (Fin (n + 1) → ZMod p) × (Fin n → ZMod p) :=
    fun φ =>
      (fun k => (φ.val (gen p n (idx0 n))).v ⟨k.val + 2, by omega⟩,
       fun k => (φ.val (gen p n (idx1 n))).v ⟨k.val + 2, by omega⟩,
       fun j => (φ.val (gen p n (q4 j))).v (q2 n))
  have hf_inj : Function.Injective f := by
    rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩ hfeq
    have hφ2 : M2 p n φ = 1 := congrArg Units.val (Prod.ext_iff.mp hφ).1
    have hφN : MN p n φ = 1 := congrArg Units.val (Prod.ext_iff.mp hφ).2
    have hψ2 : M2 p n ψ = 1 := congrArg Units.val (Prod.ext_iff.mp hψ).1
    have hψN : MN p n ψ = 1 := congrArg Units.val (Prod.ext_iff.mp hψ).2
    have hgen0 : φ (gen p n (idx0 n)) = ψ (gen p n (idx0 n)) := by
      apply q1.ext
      ext i
      by_cases h0 : i = idx0 n
      · subst h0
        have h1 := congrFun (congrFun hφ2 0) 0
        have h2 := congrFun (congrFun hψ2 0) 0
        simpa [M2, idx0] using h1.trans h2.symm
      · by_cases h1 : i = idx1 n
        · subst h1
          have h1' := congrFun (congrFun hφ2 1) 0
          have h2' := congrFun (congrFun hψ2 1) 0
          simpa [M2, idx0, idx1] using h1'.trans h2'.symm
        · have hge2 : 2 ≤ i.val := by
            have hn0 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
            have hn1 : i.val ≠ 1 := fun hv => h1 (Fin.ext hv)
            omega
          have hk := congrFun (Prod.ext_iff.mp hfeq).1 ⟨i.val - 2, by omega⟩
          have hi_eq : (⟨i.val - 2 + 2, by omega⟩ : Fin (n + 3)) = i := Fin.ext (by dsimp; omega)
          simpa [f, hi_eq] using hk
    have hgen1 : φ (gen p n (idx1 n)) = ψ (gen p n (idx1 n)) := by
      apply q1.ext
      ext i
      by_cases h0 : i = idx0 n
      · subst h0
        have h1 := congrFun (congrFun hφ2 0) 1
        have h2 := congrFun (congrFun hψ2 0) 1
        simpa [M2, idx0, idx1] using h1.trans h2.symm
      · by_cases h1 : i = idx1 n
        · subst h1
          have h1' := congrFun (congrFun hφ2 1) 1
          have h2' := congrFun (congrFun hψ2 1) 1
          simpa [M2, idx1] using h1'.trans h2'.symm
        · have hge2 : 2 ≤ i.val := by
            have hn0 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
            have hn1 : i.val ≠ 1 := fun hv => h1 (Fin.ext hv)
            omega
          have hk := congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp hfeq).2).1 ⟨i.val - 2, by omega⟩
          have hi_eq : (⟨i.val - 2 + 2, by omega⟩ : Fin (n + 3)) = i := Fin.ext (by dsimp; omega)
          simpa [f, hi_eq] using hk
    have hgenMid : ∀ j : Fin n, φ (gen p n (q4 j)) = ψ (gen p n (q4 j)) := by
      intro j
      have hφz := q7 p n φ (gen p n (q4 j)) (by
        simp [gen, Pi.single_eq_of_ne (q10 j).symm,
          Pi.single_eq_of_ne (q12 j).symm])
      have hψz := q7 p n ψ (gen p n (q4 j)) (by
        simp [gen, Pi.single_eq_of_ne (q10 j).symm,
          Pi.single_eq_of_ne (q12 j).symm])
      apply q1.ext
      ext i
      by_cases h0 : i = idx0 n
      · subst h0; exact hφz.1.trans hψz.1.symm
      · by_cases h1 : i = idx1 n
        · subst h1; exact hφz.2.trans hψz.2.symm
        · by_cases hL : i = q2 n
          · subst hL
            exact congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp hfeq).2).2 j
          · have hi_mid : ∃ k : Fin n, q4 k = i := by
              have hn0 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
              have hn1 : i.val ≠ 1 := fun hv => h1 (Fin.ext hv)
              have hnL : i.val ≠ n + 2 := fun hv => hL (Fin.ext hv)
              exact ⟨⟨i.val - 2, by omega⟩, Fin.ext (by simp [q4]; omega)⟩
            obtain ⟨k, rfl⟩ := hi_mid
            have h1' := congrFun (congrFun hφN k) j
            have h2' := congrFun (congrFun hψN k) j
            simpa [MN] using h1'.trans h2'.symm
    have hgenLast : φ (gen p n (q2 n)) = ψ (gen p n (q2 n)) := by
      have hcomm : gen p n (q2 n) =
          gen p n (idx0 n) * gen p n (idx1 n) *
          (gen p n (idx0 n))⁻¹ * (gen p n (idx1 n))⁻¹ := by
        apply q1.ext
        rw [q23]
        ext i
        by_cases hi : i = q2 n
        · subst hi
          simp [gen, Pi.single_eq_of_ne (q5 n),
            Pi.single_eq_of_ne (q5 n).symm]
        · simp [gen, hi]
      rw [hcomm, map_mul, map_mul, map_mul, map_inv, map_inv,
        map_mul, map_mul, map_mul, map_inv, map_inv, hgen0, hgen1]
    have hmidProd : ∀ u : q1 p n, φ (q37 p n u) = ψ (q37 p n u) := by
      intro u
      dsimp [q37]
      rw [map_list_prod, map_list_prod]
      congr 1
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, map_pow, hgenMid j]
    apply Subtype.ext
    ext u
    conv_lhs => rw [q19 p n u]
    conv_rhs => rw [q19 p n u]
    simp only [map_mul, map_pow, hgen0, hgen1, hmidProd, hgenLast]
  have hle := Fintype.card_le_of_injective f hf_inj
  rw [Nat.card_eq_fintype_card]
  calc
    Fintype.card (q15 p n).ker
      ≤ Fintype.card ((Fin (n + 1) → ZMod p) × (Fin (n + 1) → ZMod p) × (Fin n → ZMod p)) := hle
    _ = p ^ (n + 1) * (p ^ (n + 1) * p ^ n) := by
        simp [Fintype.card_prod, ZMod.card]
    _ = p ^ (3 * n + 2) := by
        rw [← pow_add, ← pow_add]
        congr 1; omega

private lemma q28 :
    (Nat.card (MulAut (q1 p n))).factorization p ≤ (n + 3).choose 2 := by
  have hp : p.Prime := Fact.out
  have hker_pos : 0 < Nat.card (q15 p n).ker := Nat.card_pos
  have hrange_pos : 0 < Nat.card (q15 p n).range := Nat.card_pos
  have hmul : Nat.card (MulAut (q1 p n)) =
      Nat.card (q15 p n).ker * Nat.card (q15 p n).range := by
    have h1 := Subgroup.card_mul_index (q15 p n).ker
    have h2 : (q15 p n).ker.index = Nat.card (q15 p n).range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange (q15 p n)).toEquiv
    rw [h2] at h1
    exact h1.symm
  have hker_fac : (Nat.card (q15 p n).ker).factorization p ≤ 3 * n + 2 := by
    have hpow_le : p ^ ((Nat.card (q15 p n).ker).factorization p) ≤ p ^ (3 * n + 2) :=
      le_trans (Nat.le_of_dvd hker_pos (Nat.ordProj_dvd _ p)) (q44 p n)
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le
  have hrange_dvd : Nat.card (q15 p n).range ∣
      Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) *
      Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) := by
    rw [← Nat.card_prod]
    exact Subgroup.card_subgroup_dvd_card (q15 p n).range
  have hGL2_pos : 0 < Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) := Nat.card_pos
  have hGLn_pos : 0 < Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) := Nat.card_pos
  have hrange_fac : (Nat.card (q15 p n).range).factorization p ≤ 1 + n.choose 2 := by
    have hdvd_fac := Nat.factorization_le_iff_dvd hrange_pos.ne'
      (mul_ne_zero hGL2_pos.ne' hGLn_pos.ne') |>.mpr hrange_dvd p
    rw [Nat.factorization_mul hGL2_pos.ne' hGLn_pos.ne', Finsupp.add_apply,
      q11 p 2, q11 p n] at hdvd_fac
    simpa [Nat.choose_two_right] using hdvd_fac
  rw [hmul, Nat.factorization_mul hker_pos.ne' hrange_pos.ne', Finsupp.add_apply]
  have hchoose : 3 * n + 2 + (1 + n.choose 2) = (n + 3).choose 2 := by
    have h1 : (n + 3).choose 2 = (n + 2).choose 2 + (n + 2) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have h2 : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have h3 : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    omega
  omega

private lemma q29 (hp2 : p ≠ 2) :
    (Nat.card (MulAut (q1 p n))).factorization p = (n + 3).choose 2 := by
  have hp : p.Prime := Fact.out
  apply le_antisymm (q28 p n)
  have hrange_card : Nat.card (q21 p n hp2).range = p ^ (n + 3).choose 2 := by
    rw [← q43 p (n + 3)]
    exact Nat.card_congr
      (MulEquiv.ofBijective (q21 p n hp2).rangeRestrict
        ⟨fun a b h => q17 p n hp2 (congrArg Subtype.val h),
         MonoidHom.rangeRestrict_surjective _⟩).symm.toEquiv
  have hdvd : p ^ (n + 3).choose 2 ∣ Nat.card (MulAut (q1 p n)) := by
    rw [← hrange_card]
    exact Subgroup.card_subgroup_dvd_card (q21 p n hp2).range
  have hpos : 0 < Nat.card (MulAut (q1 p n)) := Nat.card_pos
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hpos.ne').mpr hdvd p
  rw [hp.factorization_pow, Finsupp.single_eq_same] at hle
  exact hle

end AutUpperBound

private lemma main_proof :
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ)
      (M : Type) [Group M] [Fintype M],
      Fintype.card M = p ^ 3 →
      Monoid.exponent M = p →
      (∃ x y : M, x * y ≠ y * x) →
      ∀ (S₁ : Sylow p (MulAut (M × Multiplicative (Fin n → ZMod p))))
        (S₂ : Sylow p (Matrix.GeneralLinearGroup (Fin (n + 3)) (ZMod p))),
        Nonempty (S₁ ≃* S₂) := by
  intro p hp n M _ _ hcard hexp hnonab S₁ S₂
  have hp2 : p ≠ 2 := q20 hexp hnonab
  obtain ⟨eM⟩ := q32 hcard hexp hnonab
  let eG : M × Multiplicative (Fin n → ZMod p) ≃* q1 p n :=
    (eM.prodCongr (MulEquiv.refl _)).trans (q55 p n)
  let eAut : MulAut (M × Multiplicative (Fin n → ZMod p)) ≃* MulAut (q1 p n) :=
    MulAut.congr eG
  have hS1_card : Nat.card (S₁.toSubgroup.map eAut.toMonoidHom) =
      p ^ (Nat.card (MulAut (q1 p n))).factorization p := by
    have h1 : Nat.card (S₁.toSubgroup.map eAut.toMonoidHom) = Nat.card S₁ := by
      exact Nat.card_congr (eAut.subgroupMap S₁.toSubgroup).symm.toEquiv
    rw [h1, Sylow.card_eq_multiplicity S₁, Nat.card_congr eAut.toEquiv]
  let S₁' : Sylow p (MulAut (q1 p n)) :=
    Sylow.ofCard (S₁.toSubgroup.map eAut.toMonoidHom) hS1_card
  have hrange_card : Nat.card (q21 p n hp2).range =
      p ^ (Nat.card (MulAut (q1 p n))).factorization p := by
    rw [q29 p n hp2, ← q43 p (n + 3)]
    exact Nat.card_congr
      (MulEquiv.ofBijective (q21 p n hp2).rangeRestrict
        ⟨fun a b h => q17 p n hp2 (congrArg Subtype.val h),
         MonoidHom.rangeRestrict_surjective _⟩).symm.toEquiv
  let S_aut : Sylow p (MulAut (q1 p n)) :=
    Sylow.ofCard (q21 p n hp2).range hrange_card
  let e1 : S₁ ≃* S₁' := eAut.subgroupMap S₁.toSubgroup
  let e2 : S₁' ≃* S_aut := Sylow.equiv S₁' S_aut
  let e3 : S_aut ≃* q30 p (n + 3) :=
    (MulEquiv.ofBijective (q21 p n hp2).rangeRestrict
      ⟨fun a b h => q17 p n hp2 (congrArg Subtype.val h),
       MonoidHom.rangeRestrict_surjective _⟩).symm
  let e4 : q30 p (n + 3) ≃* S₂ := Sylow.equiv (q61 p (n + 3)) S₂
  exact ⟨e1.trans (e2.trans (e3.trans e4))⟩

end OMA.MO162667

theorem OMA.solution : type_of% @OMA.S_mo_162667.main :=
  OMA.MO162667.main_proof
