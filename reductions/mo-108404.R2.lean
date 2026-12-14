import OMAStatements.S_mo_108404
import Mathlib

/-!
# Reduction of MathOverflow 108404 (Kaplansky's sixth conjecture): the two-degree case

-- Credit: @bigdegenenergy

We decompose Kaplansky's sixth conjecture for a finite-dimensional semisimple Hopf algebra `H`
over an algebraically closed field `k` of characteristic `0` according to the number of distinct
non-linear irreducible representation degrees of `H`:

* `H1` (the classical two-degree case, provable via Wedderburn-Artin, the convolution character
  group `G = AlgHom k H k`, and the adjoint `H`-action on `End_k(V)`): every simple left `H`-module
  has `k`-dimension `1` or `d` for a common degree `d`. This subsumes all commutative semisimple
  Hopf algebras (`d = 1`), all semisimple Hopf algebras of dimension `≤ 13` (since
  `1 + 2^2 + 3^2 = 14`), dihedral/quaternion/extraspecial group algebras, `k[A_4]`, and the
  non-commutative non-cocommutative Kac-Paljutkin algebra `H_8`.
* `H2` (the open multi-degree remainder): `H` admits simple left `H`-modules of at least two
  distinct `k`-dimensions strictly greater than `1`, and `V` is a non-linear simple `H`-module.

In `main`, we prove that every simple `H`-module over a finite-dimensional `k`-algebra `H` is a
cyclic quotient of `H`, hence finite-dimensional over `k` of positive `finrank`. One-dimensional
simple modules satisfy `1 ∣ finrank k H` unconditionally, while for `1 < finrank k V` either every
simple `H`-module has dimension in `{1, finrank k V}` (handled by `H1`) or some simple `H`-module
`W` has `finrank k W ∉ {1, finrank k V}`, hence `1 < finrank k W` by positivity, witnessing two
distinct non-linear simple degrees `(V, W)` (handled by `H2`).
-/

namespace OMA.R_mo_108404_R2

/-- Kaplansky's sixth conjecture for two-degree semisimple Hopf algebras: every simple left
`H`-module has dimension `1` or `d`. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (H : Type) [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] (d : ℕ),
    (∀ (W : Type) [AddCommGroup W] [Module H W] [Module k W] [IsScalarTower k H W],
      IsSimpleModule H W → Module.finrank k W = 1 ∨ Module.finrank k W = d) →
    ∀ (V : Type) [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V],
      IsSimpleModule H V → Module.finrank k V ∣ Module.finrank k H

/-- The complementary open remainder: semisimple Hopf algebras possessing simple left `H`-modules
of at least two distinct dimensions strictly greater than `1`. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (H : Type) [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H]
    (W₁ W₂ : Type) [AddCommGroup W₁] [Module H W₁] [Module k W₁] [IsScalarTower k H W₁]
    [AddCommGroup W₂] [Module H W₂] [Module k W₂] [IsScalarTower k H W₂],
    IsSimpleModule H W₁ → IsSimpleModule H W₂ →
    1 < Module.finrank k W₁ → 1 < Module.finrank k W₂ →
    Module.finrank k W₁ ≠ Module.finrank k W₂ →
    ∀ (V : Type) [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V],
      IsSimpleModule H V → 1 < Module.finrank k V →
      Module.finrank k V ∣ Module.finrank k H

/-- Every simple module over a finite-dimensional `k`-algebra `H` is cyclic over `H`, hence a
surjective `k`-linear image of `H`, so it is finite-dimensional over `k` of positive `finrank`. -/
lemma finrank_pos_of_isSimpleModule
    (k : Type) [Field k] (H : Type) [Ring H] [Algebra k H] [FiniteDimensional k H]
    (W : Type) [AddCommGroup W] [Module H W] [Module k W] [IsScalarTower k H W]
    (hW : IsSimpleModule H W) :
    0 < Module.finrank k W := by
  obtain ⟨hNontriv, hSurj⟩ :=
    (isSimpleModule_iff_toSpanSingleton_surjective (R := H) (M := W)).mp hW
  obtain ⟨w, hw⟩ := @exists_ne W hNontriv 0
  have : Module.Finite k W :=
    Module.Finite.of_surjective
      ((LinearMap.toSpanSingleton H W w).restrictScalars k) (hSurj w hw)
  have : Nontrivial W := hNontriv
  exact Module.finrank_pos

theorem main : H1 → H2 → type_of% @OMA.S_mo_108404.main := by
  intro h1 h2 k _ _ _ H _ _ _ _ V _ _ _ _ hV
  have hVpos : 0 < Module.finrank k V := finrank_pos_of_isSimpleModule k H V hV
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hVpos) with hV1 | hVgt1
  · rw [← hV1]
    exact one_dvd _
  · by_cases htwo :
        ∀ (W : Type) [AddCommGroup W] [Module H W] [Module k W] [IsScalarTower k H W],
          IsSimpleModule H W →
            Module.finrank k W = 1 ∨ Module.finrank k W = Module.finrank k V
    · exact h1 k H (Module.finrank k V) htwo V hV
    · push Not at htwo
      obtain ⟨W, _, _, _, _, hW, hWne1, hWneV⟩ := htwo
      have hWpos : 0 < Module.finrank k W := finrank_pos_of_isSimpleModule k H W hW
      have hWgt1 : 1 < Module.finrank k W :=
        lt_of_le_of_ne (Nat.succ_le_of_lt hWpos) (Ne.symm hWne1)
      exact h2 k H V W hV hW hVgt1 hWgt1 (Ne.symm hWneV) V hV hVgt1

end OMA.R_mo_108404_R2
