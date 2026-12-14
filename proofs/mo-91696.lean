import OMAStatements.S_mo_91696
import Mathlib
open OMA.S_mo_91696
private lemma fourth {R : Type*} [CommRing R] [CharP R 2] (x y : R) : (x+y)^4=x^4+y^4 := by
  simpa using add_pow_expChar_pow x y 2 2
private noncomputable def D (x : K) := max x.intDegree 0
private lemma plus (x y : K) : D (x+y) ≤ max (D x) (D y) := by
  by_cases h : y=0
  · simp [h]
  by_cases hh : x+y=0
  · simp [D, hh, RatFunc.intDegree_zero]
  have hdeg := RatFunc.intDegree_add_le h hh
  dsimp [D]; omega
private lemma tri (a b c : K) : D (a+b+c) ≤ max (max (D a) (D b)) (D c) := by
  have h₁ := plus a b; have h₂ := plus (a+b) c; omega
private lemma Dneg (x : K) : D (-x) = D x := by simp [D, RatFunc.intDegree_neg]
private lemma sqd (x : K) : (x^2).intDegree = 2*x.intDegree := by
  by_cases h : x=0
  · simp [h,RatFunc.intDegree_zero]
  rw [pow_two, RatFunc.intDegree_mul h h]; ring
private lemma fourd (x : K) : (x^4).intDegree = 4*x.intDegree := by
  rw [show x^4=(x^2)^2 by ring,sqd,sqd]; ring
private lemma impossible (x y : K) (h : x^4+x+t*y^4=t^2) : False := by
  have A := tri (t^2) (-x) (-(t*y^4))
  have B := tri (t^2) (-(x^4)) (-x)
  have C := tri (x^4) x (t*y^4)
  rw [show t^2 + -x + -(t*y^4) = x^4 by linear_combination -h, Dneg,Dneg] at A
  rw [show t^2 + -(x^4) + -x = t*y^4 by linear_combination -h, Dneg,Dneg] at B
  rw [h] at C
  have T : D (t^2) = 2 := by norm_num [D,sqd,RatFunc.intDegree_X]
  rw [T] at A B C
  by_cases hy : y=0
  · simp only [hy,zero_pow (by decide : 4≠0),mul_zero] at A B C
    simp only [D, RatFunc.intDegree_zero, fourd] at A B C
    omega
  · have M := RatFunc.intDegree_mul (RatFunc.X_ne_zero (K := ZMod 2)) (pow_ne_zero 4 hy)
    simp only [D, M, fourd,RatFunc.intDegree_X,t] at A B C
    omega

theorem OMA.solution : type_of% @OMA.S_mo_91696.main := by
  constructor
  · intro R _ _ c
    have add : ∀ v w : R × R, P c (v+w) = P c v + P c w := by
      intro v w
      rcases subsingleton_or_nontrivial R with hR | hR
      · letI := hR
        exact Subsingleton.elim _ _
      · letI := hR
        letI := charP_of_injective_ringHom (FaithfulSMul.algebraMap_injective K R) 2
        simp [P, fourth]; ring
    constructor
    · exact add
    · intro v w hv hw
      refine ⟨w-v, ⟨?_, sub_add_cancel ..⟩, ?_⟩
      · have h := add (w-v) v
        rw [sub_add_cancel, hw, hv] at h
        exact add_right_cancel (show P c (w-v)+c^2 = 0+c^2 by simpa using h.symm)
      · intro g hg
        exact eq_sub_of_add_eq hg.2
  · constructor
    · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) t) (by decide : 0 < 4)
      have hn : u ≠ 0 := by
        intro h
        have ht : algebraMap K (AlgebraicClosure K) t ≠ 0 := by
          intro hz
          apply RatFunc.X_ne_zero (K := ZMod 2)
          apply FaithfulSMul.algebraMap_injective K (AlgebraicClosure K)
          simpa only [map_zero] using hz
        apply ht
        rw [← hu, h]
        simp
      refine ⟨u, hn, hu, ?_⟩
      intro R _ _ b a
      have au : IsUnit a := (isUnit_iff_ne_zero.mpr hn).map (algebraMap _ R)
      have form (v : R × R) : P (a^4) v = (v.1+a*v.2)^4+v.1 := by
        rcases subsingleton_or_nontrivial R with hR | hR
        · letI := hR
          exact Subsingleton.elim _ _
        · letI := hR
          letI := charP_of_injective_ringHom (FaithfulSMul.algebraMap_injective (AlgebraicClosure K) R) 2
          rw [fourth, mul_pow]; unfold P; ring
      constructor
      · intro v w h
        change v.val.1+a*v.val.2 = w.val.1+a*w.val.2 at h
        have hv := v.property; have hw := w.property
        rw [form, h] at hv; rw [form] at hw
        have hx := add_left_cancel (hv.trans hw.symm)
        rw [hx] at h
        exact Subtype.ext (Prod.ext hx (au.mul_right_inj.mp (add_left_cancel h)))
      · intro z
        let x := b-z^4
        let y := ↑au.unit⁻¹ * (z-x)
        have hy : a*y=z-x := by dsimp [y]; nth_rw 1 [← au.unit_spec]; rw [← mul_assoc]; simp
        have hz : x+a*y=z := by rw [hy]; abel
        refine ⟨⟨(x,y), ?_⟩, hz⟩
        rw [form]; change (x+a*y)^4+x=b; rw [hz]; dsimp [x]; abel
    · rintro ⟨⟨x,y⟩,h⟩
      exact impossible x y h
