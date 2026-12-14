import OMAStatements.S_arxiv_2210_14023
import Mathlib

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private lemma reassoc {M : Type*} [Monoid M] {a b c : M} (h : a*b=c) (x : M) : a*(b*x)=c*x := by rw [← mul_assoc,h]

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14023.main := by
  intro ι _ _ A B ha hb
  let P := CFC.sqrt A
  let Q := CFC.sqrt B
  have hp : P*P=A := CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr ha.posSemidef)
  have hq : Q*Q=B := CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.mpr hb.posSemidef)
  have pu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp (isUnit_of_mul_isUnit_left (by rw [hp]; exact ha.isUnit : IsUnit (P*P)))
  have qu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp (isUnit_of_mul_isUnit_left (by rw [hq]; exact hb.isUnit : IsUnit (Q*Q)))
  have ph : P.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have qh : Q.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  let T := CFC.sqrt (P⁻¹ * B * P⁻¹)
  have th : T.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have tt : T*T=P⁻¹*B*P⁻¹ := by
    apply CFC.sqrt_mul_sqrt_self
    apply Matrix.nonneg_iff_posSemidef.mpr
    simpa only [ph.inv.eq] using hb.posSemidef.conjTranspose_mul_mul_same P⁻¹
  let U := T*P*Q⁻¹
  have h : star U * U = 1 := by
    simp only [U,star_mul,Matrix.star_eq_conjTranspose,qh.inv.eq,ph.eq,th.eq]
    simp only [mul_assoc,reassoc tt,tt]
    simp only [mul_assoc,reassoc (Matrix.nonsing_inv_mul P pu), reassoc (Matrix.mul_nonsing_inv P pu),one_mul]
    rw [← hq]
    simp only [mul_assoc,reassoc (Matrix.nonsing_inv_mul Q qu),Matrix.mul_nonsing_inv Q qu,one_mul]
  refine ⟨U,Unitary.mem_iff.mpr ⟨h,mul_eq_one_comm.mp h⟩,?_⟩
  change P*T*P=P*(T*P*Q⁻¹)*Q
  simp only [mul_assoc,Matrix.nonsing_inv_mul Q qu,mul_one]
