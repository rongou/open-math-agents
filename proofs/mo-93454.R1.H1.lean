import OMAReductions.R_mo_93454_R1
import Mathlib

-- Step mo-93454.R1.H1: hypothesis H1 of reduction mo-93454.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_93454


namespace OMA.AuxStep
open OMA.S_mo_93454
abbrev N := fun _ : Fin 1 => 2
abbrev V := ↥(SymPower N 2)
abbrev J := Fin 2 → MultiIdx N
def idx (i j : Fin 2) : J := ![fun _ => i, fun _ => j]
def pairs : (Fin 2 × Fin 2) ≃ J where
  toFun p := idx p.1 p.2
  invFun a := (a 0 0, a 1 0)
  left_inv _ := rfl
  right_inv a := by
    funext k l
    fin_cases k <;> fin_cases l <;> rfl

noncomputable def x (v : V) := v.val (idx 0 0)
noncomputable def y (v : V) := v.val (idx 0 1)
noncomputable def z (v : V) := v.val (idx 1 1)

lemma flip (v : V) : v.val (idx 1 0) = y v := by
  have h := congrFun (v.property (Equiv.swap 0 1)) (idx 0 1)
  change v.val (fun k => idx 0 1 (Equiv.swap 0 1 k)) = y v at h
  have e : (fun k => idx 0 1 (Equiv.swap 0 1 k)) = idx 1 0 := by
    funext k
    fin_cases k <;> simp [idx]
  rwa [e] at h

lemma uniq {u v : V} (a : x u = x v) (b : y u = y v) (c : z u = z v) : u = v := by
  apply Subtype.ext
  funext t
  obtain ⟨⟨i,j⟩, rfl⟩ := pairs.surjective t
  change u.val (idx i j) = v.val (idx i j)
  fin_cases i <;> fin_cases j
  · exact a
  · exact b
  · exact (flip u).trans (b.trans (flip v).symm)
  · exact c

lemma act (g : SU 2) (v : V) (i j : Fin 2) :
    (symRep N 2 (fun _ => g) v).val (idx i j) =
    g.val.val i 0 * g.val.val j 0 * x v + g.val.val i 0 * g.val.val j 1 * y v +
    (g.val.val i 1 * g.val.val j 0 * y v + g.val.val i 1 * g.val.val j 1 * z v) := by
  change (∑ b : J, (∏ k : Fin 2, ∏ l : Fin 1, g.val.val (idx i j k l) (b k l)) * v.val b) = _
  rw [← Equiv.sum_comp pairs, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Fin.prod_univ_one]
  change g.val.val i 0 * g.val.val j 0 * x v + g.val.val i 0 * g.val.val j 1 * y v +
    (g.val.val i 1 * g.val.val j 0 * v.val (idx 1 0) + g.val.val i 1 * g.val.val j 1 * z v) = _
  rw [flip]

open Complex
noncomputable def mat (a b : ℂ) (h : a * star a + b * star b = 1) : SU 2 := by
  refine ⟨⟨!![a,b; -star b,star a], Matrix.mem_unitaryGroup_iff.mpr ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose] <;>
      simp at h <;> first | ring1 | linear_combination h
  · change (!![a,b; -star b,star a] : Matrix (Fin 2) (Fin 2) ℂ).det = 1
    simpa [Matrix.det_fin_two] using h

noncomputable def D := mat I 0 (by simp)
noncomputable def R := mat (3/5) (4/5) (by norm_num)
noncomputable def T := mat (3/5) (4/5 * I) (by
  simp
  linear_combination -16/25 * Complex.I_sq)


noncomputable def run (g : SU 2) (v : V) : V := symRep N 2 (fun _ => g) v

lemma xD (v : V) :
    x (run D v) = -x v := by
  unfold run
  conv_lhs => unfold x
  rw [act]
  simp [D, mat]

lemma yD (v : V) :
    y (run D v) = y v := by
  unfold run
  conv_lhs => unfold y
  rw [act]
  simp [D, mat]

lemma zD (v : V) :
    z (run D v) = -z v := by
  unfold run
  conv_lhs => unfold z
  rw [act]
  simp [D, mat]

lemma xR (v : V) (a : x v = 0) (b : y v = 1) (c : z v = 0) :
    x (run R v) = 24/25 := by
  unfold run
  conv_lhs => unfold x
  rw [act]
  simp [R, mat, a, b, c]
  ring

lemma yR (v : V) :
    y (run R v) = (-12*x v - 7*y v + 12*z v)/25 := by
  unfold run
  conv_lhs => unfold y
  rw [act]
  simp [R, mat]
  ring

lemma zR (v : V) (a : x v = 0) (b : y v = 1) (c : z v = 0) :
    z (run R v) = -24/25 := by
  unfold run
  conv_lhs => unfold z
  rw [act]
  simp [R, mat, a, b, c]
  ring

lemma xT (v : V) (a : x v = 0) (b : y v = 1) (c : z v = 0) :
    x (run T v) = 24/25 * I := by
  unfold run
  conv_lhs => unfold x
  rw [act]
  simp [T, mat, a, b, c]
  ring

lemma yT (v : V) :
    y (run T v) = (12*I*x v - 7*y v + 12*I*z v)/25 := by
  unfold run
  conv_lhs => unfold y
  rw [act]
  simp [T, mat]
  linear_combination 16/25 * y v * Complex.I_sq

lemma zT (v : V) (a : x v = 0) (b : y v = 1) (c : z v = 0) :
    z (run T v) = 24/25 * I := by
  unfold run
  conv_lhs => unfold z
  rw [act]
  simp [T, mat, a, b, c]
  ring


lemma xadd (u v : V) : x (u + v) = x u + x v := rfl
lemma xsmul (a : ℂ) (v : V) : x (a • v) = a * x v := rfl

lemma yadd (u v : V) : y (u + v) = y u + y v := rfl
lemma ysmul (a : ℂ) (v : V) : y (a • v) = a * y v := rfl

lemma zadd (u v : V) : z (u + v) = z u + z v := rfl
lemma zsmul (a : ℂ) (v : V) : z (a • v) = a * z v := rfl

end OMA.AuxStep

open OMA.AuxStep OMA.S_mo_93454

theorem OMA.solution : OMA.R_mo_93454_R1.H1 := by
  change IsIrreducibleRep (symRep N 2)
  constructor
  · let u : V := ⟨fun _ => 1, fun _ => rfl⟩
    refine ⟨u, 0, fun h => ?_⟩
    exact one_ne_zero (show (1 : ℂ) = 0 from congrArg x h)
  intro W h
  have inv (g : SU 2) (v : V) (hv : v ∈ W) : run g v ∈ W := h (fun _ => g) v hv
  by_cases hy : ∀ v ∈ W, y v = 0
  · left
    apply eq_bot_iff.mpr
    intro v hv
    have a := hy _ (inv R v hv)
    have b := hy _ (inv T v hv)
    have c := hy v hv
    rw [yR, c] at a
    rw [yT, c] at b
    have d : x v + z v = 0 := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination 25/12 * b
    change v = (0 : V)
    apply uniq
    · change x v = 0
      linear_combination d / 2 - 25/24 * a
    · exact c
    · change z v = 0
      linear_combination d / 2 + 25/24 * a
  right
  push Not at hy
  obtain ⟨v,hv,hn⟩ := hy
  let e := (y v + y v)⁻¹ • (v + run D v)
  have he : e ∈ W := W.smul_mem _ (W.add_mem hv (inv D v hv))
  have ex : x e = 0 := by unfold e; rw [xsmul, xadd, xD, add_neg_cancel, mul_zero]
  have ey : y e = 1 := by
    unfold e
    rw [ysmul, yadd, yD, inv_mul_cancel₀]
    rw [← two_mul]
    exact mul_ne_zero (by norm_num) hn
  have ez : z e = 0 := by
    unfold e
    rw [zsmul, zadd, zD, add_neg_cancel, mul_zero]
  apply eq_top_iff.mpr
  intro u _
  let p := 25/48 * (x u - z u)
  let q := -(25/48) * Complex.I * (x u + z u)
  let r := y u - p * y (run R e) - q * y (run T e)
  have eq : p • run R e + q • run T e + r • e = u := by
    apply uniq
    · simp only [xadd, xsmul, xR e ex ey ez, xT e ex ey ez, ex, p, q]
      linear_combination -(x u + z u)/2 * Complex.I_sq
    · simp only [yadd, ysmul, ey, r]
      ring
    · simp only [zadd, zsmul, zR e ex ey ez, zT e ex ey ez, ez, p, q]
      linear_combination -(x u + z u)/2 * Complex.I_sq
  rw [← eq]
  exact W.add_mem (W.add_mem (W.smul_mem p (inv R e he)) (W.smul_mem q (inv T e he)))
    (W.smul_mem r he)
