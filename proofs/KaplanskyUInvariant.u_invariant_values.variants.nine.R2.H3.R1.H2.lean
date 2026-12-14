import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2_H3_R1

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

/-!
# Normalizing a vector in a doubled composition form

Conjugate multiplication normalizes the first component. A block rotation then
removes the second component. If the first component is isotropic, a scaled
interchange of the components first puts a nonzero norm on the left.
-/

namespace PfisterDouble

variable {F J : Type} [Field F] [Fintype J]

private def dot (w x y : J → F) : F := ∑ i, w i * x i * y i

/-- Pairing on the orthogonal sum of a form and its scalar multiple. -/
private def doubleDot (w : J → F) (t : F) (v v' : (J → F) × (J → F)) : F :=
  dot w v.1 v'.1 + t * dot w v.2 v'.2

private def HasComposition (w e : J → F) : Prop :=
  ∀ z : J → F, ∃ l r : (J → F) →ₗ[F] (J → F),
    l e = z ∧ r z = dot w z z • e ∧
    (∀ x, dot w (l x) (l x) = dot w z z * dot w x x) ∧
    (∀ x, dot w (r x) (r x) = dot w z z * dot w x x) ∧
    ∀ x y, dot w x (r y) = dot w (l x) y

private theorem dot_smul_sq (w x : J → F) (s : F) :
    dot w (s • x) (s • x) = s ^ 2 * dot w x x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem dot_axpy (w x y : J → F) (s : F) :
    dot w (x + s • y) (x + s • y) =
      dot w x x + 2 * s * dot w x y + s ^ 2 * dot w y y := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem dot_comm (w x y : J → F) : dot w x y = dot w y x := by
  apply Finset.sum_congr rfl
  intro i _
  ring


/-- First normalize the left component by conjugation. In these coordinates
the vector is `(e,z)`, where an octonionic block rotation cancels `z`. -/
private theorem normalizeLeft (w e : J → F)
    (comp : HasComposition w e) (t : F) (p q : J → F)
    (hp : dot w p p ≠ 0) (hv : doubleDot w t (p,q) (p,q) ≠ 0) :
    ∃ g : ((J → F) × (J → F)) →ₗ[F] ((J → F) × (J → F)),
      g (p,q) = (e,0) ∧ ∀ x, doubleDot w t (p,q) (p,q) *
        doubleDot w t (g x) (g x) = doubleDot w t x x := by
  obtain ⟨_, r, _, hr, _, hnr, _⟩ := comp p
  let C := (dot w p p)⁻¹ • r
  have hCp : C p = e := by simp [C, hr, smul_smul, hp]
  have hC (x : J → F) : dot w (C x) (C x) = dot w x x / dot w p p := by
    change dot w ((dot w p p)⁻¹ • r x) ((dot w p p)⁻¹ • r x) = _
    rw [dot_smul_sq, hnr]
    field_simp
  let z := C q
  obtain ⟨L, R, hL, hR, hNL, hNR, adj⟩ := comp z
  let d := 1 + t * dot w z z
  have hdv : dot w p p * d = doubleDot w t (p,q) (p,q) := by
    dsimp only [d, z, doubleDot]
    rw [hC]
    field_simp
  have hd : d ≠ 0 := (mul_ne_zero_iff.mp (hdv ▸ hv)).2
  let P := LinearMap.fst F (J → F) (J → F)
  let Q := LinearMap.snd F (J → F) (J → F)
  let rotation := (P + t • R.comp Q).prod (Q - L.comp P)
  have hrot (x y : J → F) :
      doubleDot w t (rotation (x,y)) (rotation (x,y)) =
        d * doubleDot w t (x,y) (x,y) := by
    change dot w (x + t • R y) (x + t • R y) + t * dot w (y - L x) (y - L x) = _
    rw [show y - L x = y + (-1 : F) • L x by simp [sub_eq_add_neg],
      dot_axpy, dot_axpy, hNR, hNL, adj, dot_comm w y (L x)]
    dsimp only [d, doubleDot]
    ring
  let g := d⁻¹ • rotation.comp ((C.comp P).prod (C.comp Q))
  refine ⟨g, ?_, ?_⟩
  · have hfirst : e + t • (dot w z z • e) = d • e := by
      rw [smul_smul, show d = 1 + t * dot w z z from rfl, add_smul, one_smul]
    apply Prod.ext
    · change d⁻¹ • (C p + t • R (C q)) = e
      rw [hCp, show C q = z from rfl, hR, hfirst, smul_smul, inv_mul_cancel₀ hd, one_smul]
    · change d⁻¹ • (C q - L (C p)) = 0
      rw [hCp, hL, show C q = z from rfl, sub_self, smul_zero]
  · rintro ⟨x,y⟩
    let v := rotation (C x,C y)
    change doubleDot w t (p,q) (p,q) *
      (dot w (d⁻¹ • v.1) (d⁻¹ • v.1) + t * dot w (d⁻¹ • v.2) (d⁻¹ • v.2)) = _
    rw [dot_smul_sq, dot_smul_sq, ← hdv]
    have h := hrot (C x) (C y)
    change dot w v.1 v.1 + t * dot w v.2 v.2 =
      d * (dot w (C x) (C x) + t * dot w (C y) (C y)) at h
    rw [hC, hC] at h
    change _ = dot w x x + t * dot w y y
    field_simp [hd, hp] at h ⊢
    linear_combination h

end PfisterDouble

open PfisterDouble in
theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2_H3_R1.H2 := by
  dsimp only [OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2_H3_R1.H2]
  intro F J _ _ w e comp t ht v hv
  change PfisterDouble.doubleDot w t v v ≠ 0 at hv
  change ∃ g : ((J → F) × (J → F)) →ₗ[F] ((J → F) × (J → F)), g v = (e,0) ∧
    ∀ x, doubleDot w t v v * doubleDot w t (g x) (g x) = doubleDot w t x x
  obtain ⟨p,q⟩ := v
  by_cases hp : dot w p p = 0
  · have hq : dot w q q ≠ 0 := by
      intro hq
      exact hv (by simp [doubleDot, hp, hq])
    let P := LinearMap.fst F (J → F) (J → F)
    let Q := LinearMap.snd F (J → F) (J → F)
    let swap := (t • Q).prod P
    have hs (x y : J → F) : doubleDot w t (swap (x,y)) (swap (x,y)) =
        t * doubleDot w t (x,y) (x,y) := by
      change dot w (t • y) (t • y) + t * dot w x x = _
      rw [dot_smul_sq]
      dsimp only [doubleDot]
      ring
    obtain ⟨g, hgv, hg⟩ := PfisterDouble.normalizeLeft w e comp t (t • q) p
      (by rw [dot_smul_sq]; exact mul_ne_zero (pow_ne_zero 2 ht) hq)
      (by change doubleDot w t (swap (p,q)) (swap (p,q)) ≠ 0
          rw [hs]; exact mul_ne_zero ht hv)
    refine ⟨g.comp swap, hgv, ?_⟩
    rintro ⟨x,y⟩
    have h := hg (swap (x,y))
    change doubleDot w t (swap (p,q)) (swap (p,q)) * _ = _ at h
    rw [hs, hs] at h
    apply mul_left_cancel₀ ht
    simpa only [mul_assoc, LinearMap.comp_apply] using h
  · exact PfisterDouble.normalizeLeft w e comp t p q hp hv
