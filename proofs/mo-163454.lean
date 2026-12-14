import OMAStatements.S_mo_163454

/-!
# Proof of MathOverflow 163454: Low-Degree Cohomology of MCG_g and SL_2(Z)

Purely constructive formal proof of `OMA.S_mo_163454.main` (zero `Classical.choice`,
zero extra imports):
1. Concrete `SL_2(Z)` matrix verification for `S`, `T`, and `U = S * T`.
2. Universal abelianization `H_1(SL_2(Z), Z) ≅ Z/12Z` and `H^1(SL_2(Z), Z) = 0`.
3. Mayer-Vietoris exactness (`coker(mvRes) = 0` and `z12ToProd : Z/12Z ≅ ker(mvRes)`).
4. Genus-2 Birman-Hilden abelianization (`H_1(MCG_2, Z) ≅ Z/10Z`) and UCT resolution.
-/

namespace OMA.P_mo_163454

open OMA.S_mo_163454

/-! ### Part 1: Concrete `SL_2(Z)` Matrix Relations -/

private theorem part1_sl2_matrices :
    matDet matS = 1 ∧ matDet matT = 1 ∧ matDet matU = 1 ∧
    matPow matS 4 = matOne ∧ matPow matU 6 = matOne ∧
    matPow matS 2 = matNegOne ∧ matPow matU 3 = matNegOne ∧
    matPow matS 2 ≠ matOne ∧ matPow matU 2 ≠ matOne ∧ matPow matU 3 ≠ matOne := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro h; cases (congrArg Mat2Z.a h)
  · intro h; cases (congrArg Mat2Z.a h)
  · intro h; cases (congrArg Mat2Z.a h)

/-! ### Elementary `AddCommGroup` and `natSmul` Helpers -/

private theorem add_right_cancel' {A : Type} [AddCommGroup A] {a b c : A}
    (h : a + c = b + c) : a = b := by
  have h1 := congrArg (· + -c) h
  rw [add_assoc, add_assoc, add_neg_cancel, add_zero, add_zero] at h1
  exact h1

private theorem neg_zero' {A : Type} [AddCommGroup A] : -(0 : A) = 0 := by
  have h := neg_add_cancel (0 : A)
  rw [add_zero] at h
  exact h

private theorem neg_neg' {A : Type} [AddCommGroup A] (a : A) : -(-a) = a := by
  apply add_right_cancel' (c := -a)
  rw [neg_add_cancel, add_neg_cancel]

private theorem natSmul_zero {A : Type} [AddCommGroup A] : ∀ n : Nat, natSmul n (0 : A) = 0
  | 0 => rfl
  | n + 1 => by simp only [natSmul, natSmul_zero n, add_zero]

private theorem natSmul_add_nat {A : Type} [AddCommGroup A] (m : Nat) :
    ∀ (n : Nat) (x : A), natSmul (m + n) x = natSmul m x + natSmul n x
  | 0, x => by simp only [Nat.add_zero, natSmul, add_zero]
  | n + 1, x => by
    change natSmul (m + n) x + x = natSmul m x + (natSmul n x + x)
    rw [natSmul_add_nat m n x, add_assoc]

private theorem natSmul_mul_nat {A : Type} [AddCommGroup A] :
    ∀ (m n : Nat) (x : A), natSmul (m * n) x = natSmul m (natSmul n x)
  | 0, _, _ => by simp only [Nat.zero_mul, natSmul]
  | m + 1, n, x => by
    rw [Nat.succ_mul, natSmul_add_nat, natSmul_mul_nat m n x]
    rfl

private theorem natSmul_add_elem {A : Type} [AddCommGroup A] :
    ∀ (n : Nat) (x y : A), natSmul n (x + y) = natSmul n x + natSmul n y
  | 0, _, _ => (add_zero 0).symm
  | n + 1, x, y => by
    simp only [natSmul, natSmul_add_elem n x y]
    rw [add_assoc, ← add_assoc (natSmul n y), add_comm (natSmul n y) x,
      add_assoc x, ← add_assoc]

private theorem natSmul_neg {A : Type} [AddCommGroup A] (n : Nat) (x : A) :
    natSmul n (-x) = -natSmul n x := by
  apply add_right_cancel' (c := natSmul n x)
  rw [← natSmul_add_elem, neg_add_cancel, natSmul_zero, neg_add_cancel]

private theorem natSmul_sub {A : Type} [AddCommGroup A] (n : Nat) (x y : A) :
    natSmul n (x - y) = natSmul n x - natSmul n y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, natSmul_add_elem, natSmul_neg]

private theorem natSmul_succ_sub {A : Type} [AddCommGroup A] (n : Nat) (x : A) :
    natSmul (n + 1) x - natSmul n x = x := by
  simp only [natSmul]
  rw [sub_eq_add_neg, add_comm (natSmul n x) x, add_assoc, add_neg_cancel, add_zero]

private theorem natSmul_sub_succ {A : Type} [AddCommGroup A] (n : Nat) (x : A) :
    natSmul n x - natSmul (n + 1) x = -x := by
  apply add_right_cancel' (c := natSmul (n + 1) x)
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
  simp only [natSmul]
  rw [add_comm (natSmul n x) x, ← add_assoc, neg_add_cancel, zero_add]

/-! ### Part 2: Universal Abelianization `H_1(SL_2(Z), Z) ≅ Z/12Z` and `H^1 = 0` -/

private theorem part2_sl2_abelianization {A : Type} [AddCommGroup A] :
    (∀ s u : A, IsSL2AbHom s u →
      natSmul 12 (u - s) = 0 ∧ s = -natSmul 3 (u - s) ∧ u = -natSmul 2 (u - s)) ∧
    (∀ g : A, natSmul 12 g = 0 →
      IsSL2AbHom (-natSmul 3 g) (-natSmul 2 g) ∧
      (-natSmul 2 g) - (-natSmul 3 g) = g) := by
  constructor
  · rintro s u ⟨h4, h6, h23⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [natSmul_sub]
      have h12u : natSmul 12 u = 0 := by
        change natSmul (2 * 6) u = 0
        rw [natSmul_mul_nat, h6, natSmul_zero]
      have h12s : natSmul 12 s = 0 := by
        change natSmul (3 * 4) s = 0
        rw [natSmul_mul_nat, h4, natSmul_zero]
      rw [h12u, h12s, sub_eq_add_neg, neg_zero', add_zero]
    · rw [natSmul_sub, ← h23, natSmul_sub_succ, neg_neg']
    · rw [natSmul_sub, h23, natSmul_sub_succ, neg_neg']
  · intro g h12
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [natSmul_neg, ← natSmul_mul_nat]
      change -natSmul 12 g = 0
      rw [h12, neg_zero']
    · rw [natSmul_neg, ← natSmul_mul_nat]
      change -natSmul 12 g = 0
      rw [h12, neg_zero']
    · rw [natSmul_neg, natSmul_neg, ← natSmul_mul_nat, ← natSmul_mul_nat]
    · rw [sub_eq_add_neg, neg_neg', add_comm (-natSmul 2 g) (natSmul 3 g),
        ← sub_eq_add_neg, natSmul_succ_sub]

private theorem part2_h1_zero (s u : Int)
    (h : 4 * s = 0 ∧ 6 * u = 0 ∧ 2 * s = 3 * u) : s = 0 ∧ u = 0 := by
  rcases h with ⟨h4, h6, _⟩
  constructor
  · rcases Int.mul_eq_zero.mp h4 with h40 | hs
    · cases h40
    · exact hs
  · rcases Int.mul_eq_zero.mp h6 with h60 | hu
    · cases h60
    · exact hu

/-! ### Part 3: Mayer-Vietoris Exactness for `SL_2(Z) = Z/4Z *_{Z/2Z} Z/6Z` -/

private def prodToZ12 (p : Fin 4 × Fin 6) : Fin 12 :=
  ⟨(9 * p.1.val + 4 * p.2.val) % 12, Nat.mod_lt _ (by decide)⟩

private theorem part3_mayer_vietoris :
    (∀ y : Fin 2, ∃ p : Fin 4 × Fin 6, mvRes p = y) ∧
    (∀ k₁ k₂ : Fin 12, z12ToProd k₁ = z12ToProd k₂ → k₁ = k₂) ∧
    (∀ k₁ k₂ : Fin 12,
      let ksum : Fin 12 := ⟨(k₁.val + k₂.val) % 12, Nat.mod_lt _ (by decide)⟩
      (z12ToProd ksum).1.val = ((z12ToProd k₁).1.val + (z12ToProd k₂).1.val) % 4 ∧
      (z12ToProd ksum).2.val = ((z12ToProd k₁).2.val + (z12ToProd k₂).2.val) % 6) ∧
    (∀ p : Fin 4 × Fin 6, mvRes p = ⟨0, by decide⟩ ↔ ∃ k : Fin 12, z12ToProd k = p) := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · intro ⟨y, hy⟩
    match y with
    | 0 => exact ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), rfl⟩
    | 1 => exact ⟨(⟨1, by decide⟩, ⟨0, by decide⟩), rfl⟩
  · rintro ⟨a, b⟩
    constructor
    · intro h
      refine ⟨prodToZ12 (a, b), ?_⟩
      revert a b h
      decide
    · rintro ⟨k, hk⟩
      rw [← hk]
      clear hk
      revert k
      decide

/-! ### Part 4: Genus-2 Abelianization `Z/10Z` and UCT Dualization -/

private theorem part4_mcg2_ab {A : Type} [AddCommGroup A] (t : A) :
    (natSmul 30 t = 0 ∧ natSmul 10 t = 0) ↔ natSmul 10 t = 0 := by
  constructor
  · exact And.right
  · intro h10
    refine ⟨?_, h10⟩
    change natSmul (3 * 10) t = 0
    rw [natSmul_mul_nat, h10, natSmul_zero]

private theorem part4_uct_resolution (m : Nat) (hm : 0 < m) :
    (∀ x : Int, (m : Int) * x = 0 → x = 0) ∧
    (∀ x : Int, ∃ r : Fin m, (∃ q : Int, x = (m : Int) * q + (r.val : Int)) ∧
      ∀ r' : Fin m, (∃ q : Int, x = (m : Int) * q + (r'.val : Int)) → r' = r) := by
  have hm_ne : (m : Int) ≠ 0 := by
    intro h
    have hm0 : m = 0 := Int.ofNat.inj h
    rw [hm0] at hm
    exact Nat.lt_irrefl 0 hm
  have hm_pos : (0 : Int) < (m : Int) := Int.ofNat_lt.mpr hm
  constructor
  · intro x hx
    rcases Int.mul_eq_zero.mp hx with h | h
    · exact False.elim (hm_ne h)
    · exact h
  · intro x
    have hnonneg : 0 ≤ x % (m : Int) := Int.emod_nonneg x hm_ne
    have hlt : x % (m : Int) < (m : Int) := Int.emod_lt_of_pos x hm_pos
    have htoNat_eq : ((x % (m : Int)).toNat : Int) = x % (m : Int) :=
      Int.toNat_of_nonneg hnonneg
    have hlt_nat : (x % (m : Int)).toNat < m := by
      apply Int.ofNat_lt.mp
      rw [htoNat_eq]
      exact hlt
    let r : Fin m := ⟨(x % (m : Int)).toNat, hlt_nat⟩
    refine ⟨r, ⟨x / (m : Int), ?_⟩, ?_⟩
    · change x = (m : Int) * (x / (m : Int)) + ((x % (m : Int)).toNat : Int)
      rw [htoNat_eq, Int.mul_ediv_add_emod]
    · rintro r' ⟨q', hq'⟩
      have hmod : x % (m : Int) = (r'.val : Int) := by
        rw [hq', Int.mul_add_emod_self_left,
          Int.emod_eq_of_lt (Int.natCast_nonneg r'.val) (Int.ofNat_lt.mpr r'.isLt)]
      have hval : r'.val = r.val := by
        apply Int.ofNat.inj
        change (r'.val : Int) = ((x % (m : Int)).toNat : Int)
        rw [htoNat_eq, hmod]
      exact Fin.ext hval

end OMA.P_mo_163454

theorem OMA.solution : type_of% @OMA.S_mo_163454.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_163454.part1_sl2_matrices
  · intro A _
    exact OMA.P_mo_163454.part2_sl2_abelianization
  · exact OMA.P_mo_163454.part2_h1_zero
  · exact OMA.P_mo_163454.part3_mayer_vietoris
  · intro A _ t
    exact OMA.P_mo_163454.part4_mcg2_ab t
  · exact OMA.P_mo_163454.part4_uct_resolution
