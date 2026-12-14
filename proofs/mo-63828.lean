import OMAStatements.S_mo_63828
import Mathlib

open OMA.S_mo_63828 Polynomial
open scoped BigOperators

private noncomputable def diagH {F : Type} [Field F] (n : ℕ) : P F n →+* F[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun ij => if ij.1 = ij.2 then X else 0)

private lemma diagD {F : Type} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    diagH n (d A) = A.charpoly := by
  unfold d Matrix.charpoly
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [diagH, Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply, h]

private lemma frobrel {F : Type} [Field F] [Fintype F] (g : F[X]) (hq : 2 < Fintype.card F) :
    let m : F[X] := X ^ (Fintype.card F - 1) - X
    AdjoinRoot.mk m (expand F 2 g) = (AdjoinRoot.mk m g) ^ Fintype.card F := by
  intro m
  let r := AdjoinRoot.root m
  have hr : r ^ (Fintype.card F - 1) = r := by
    have hh := AdjoinRoot.mk_self (f := m)
    simpa [m, map_sub, sub_eq_zero, r] using hh
  have hs : r ^ Fintype.card F = r ^ 2 := by
    conv_lhs => rw [show Fintype.card F = (Fintype.card F - 1) + 1 by omega, pow_succ, hr]
    ring
  let a := Polynomial.aeval (R := F) r
  have ha : a.toRingHom = AdjoinRoot.mk m := by
    apply Polynomial.ringHom_ext
    · intro x
      simp [a, AdjoinRoot.algebraMap_eq]
    · simp [a, r]
  have he : a.comp (expand F 2) = (FiniteField.frobeniusAlgHom F _).comp a := by
    apply Polynomial.algHom_ext
    simp [a, FiniteField.frobeniusAlgHom_apply, hs]
  have hh := DFunLike.congr_fun he g
  change a.toRingHom (expand F 2 g) = (a.toRingHom g) ^ Fintype.card F at hh
  rwa [ha] at hh

 theorem OMA.solution : type_of% @OMA.S_mo_63828.main := by
  classical
  intro t
  refine ⟨6*t*t+3, ?_⟩
  intro F _ _ hq A B _ hmem
  let q := Fintype.card F
  change 6*t*t+3 < q at hq
  let m : F[X] := X ^ (q-1) - X
  let k := AdjoinRoot.mk m
  let H := k.comp (diagH (2*t))
  have hr : k X ^ (q-1) = k X := by
    have hh := AdjoinRoot.mk_self (f := m)
    simpa only [m, map_sub, map_pow, sub_eq_zero, k] using hh
  have hi : I F (2*t) ≤ RingHom.ker H := by
    apply Ideal.span_le.mpr
    rintro _ ⟨ij, rfl⟩
    change H _ = 0
    dsimp [H, diagH]
    by_cases e : ij.1 = ij.2 <;> simp [e, hr, q, show Fintype.card F - 1 ≠ 0 by change q-1 ≠ 0; omega] at *
  have hz := hi hmem
  change H _ = 0 at hz
  simp only [H, RingHom.comp_apply, map_mul, map_prod, map_sub, map_pow, map_one, diagD] at hz
  let f := fun i : Fin t => (A i).charpoly
  let g := fun i : Fin t => (B i).charpoly
  let u := fun i => expand F 2 (g i) - g i
  have hu (i : Fin t) : k (u i) = (k (g i) ^ (q-1) - 1) * k (g i) := by
    have hh : k (expand F 2 (g i)) = k (g i) ^ Fintype.card F := frobrel (g i) (by change 2 < q; omega)
    simp only [u, map_sub, hh]
    rw [show Fintype.card F = (q-1)+1 by dsimp [q]; omega, pow_succ]; ring
  let w := (∏ i, f i) * ∏ i, u i
  have hw : m ∣ w := by
    apply AdjoinRoot.mk_eq_zero.mp
    change k w = 0
    simp only [w, map_mul, map_prod, hu, Finset.prod_mul_distrib, ← mul_assoc]
    change (∏ i, k (f i)) * (∏ i, (k (g i) ^ (q-1) - 1)) = 0 at hz
    rw [hz, zero_mul]
  have hf (i : Fin t) : (f i).natDegree = 2*t := by simp [f, Matrix.charpoly_natDegree_eq_dim]
  have hg (i : Fin t) : (g i).natDegree = 2*t := by simp [g, Matrix.charpoly_natDegree_eq_dim]
  have hd (i : Fin t) : (u i).natDegree = 2*t*2 := by
    have := i.isLt
    rw [show u i = _ - _ from rfl, natDegree_sub_eq_left_of_natDegree_lt, natDegree_expand, hg]
    rw [natDegree_expand, hg]; omega
  have hn (i : Fin t) : u i ≠ 0 := by
    intro h
    have hh := hd i
    rw [h, natDegree_zero] at hh
    have := i.isLt
    omega
  have hfn (i : Fin t) : f i ≠ 0 := (A i).charpoly_monic.ne_zero
  have hw' : w ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hfn i)) (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i))
  have hl := Polynomial.natDegree_le_of_dvd hw hw'
  rw [show w = _ * _ from rfl, natDegree_mul (Finset.prod_ne_zero_iff.mpr (fun i _ => hfn i)) (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)), natDegree_prod _ _ (fun i _ => hfn i), natDegree_prod _ _ (fun i _ => hn i)] at hl
  simp only [hf, hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hl
  have hm : m.natDegree = q-1 := by
    unfold m
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X, natDegree_X_pow]; omega
  rw [hm] at hl
  nlinarith [Nat.sub_add_cancel (show 1 ≤ q by omega)]
