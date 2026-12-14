import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H2_R1_H1_R1

-- Step Erdos101.erdos_101.R20.H2.R3.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R20.H2.R3.H2.R1.H1.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H2 of reduction Erdos101.erdos_101.R20.H2.R3.H2.R1.H1.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos101.erdos_101.R20.H2.R3.H2.R1.H1.R2.H2.lean

/-! Encode projected coordinates and collinearity by polynomial signs. -/

open EuclideanGeometry
open scoped Classical

private lemma collinear_triple_iff_det_zero (p q r : ℝ²) :
    Collinear ℝ ({p, q, r} : Set ℝ²) ↔
      (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) = 0 := by
  constructor
  · intro hcol
    rw [collinear_iff_of_mem (Set.mem_insert p _)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨tq, htq⟩ := hv q (Set.mem_insert_of_mem p (Set.mem_insert q _))
    obtain ⟨tr, htr⟩ := hv r (Set.mem_insert_of_mem p (Set.mem_insert_of_mem q (Set.mem_singleton r)))
    have hq0 : q 0 = tq * v 0 + p 0 := by
      have h := congrArg (fun x : ℝ² => x 0) htq; simpa using h
    have hq1 : q 1 = tq * v 1 + p 1 := by
      have h := congrArg (fun x : ℝ² => x 1) htq; simpa using h
    have hr0 : r 0 = tr * v 0 + p 0 := by
      have h := congrArg (fun x : ℝ² => x 0) htr; simpa using h
    have hr1 : r 1 = tr * v 1 + p 1 := by
      have h := congrArg (fun x : ℝ² => x 1) htr; simpa using h
    rw [hq0, hq1, hr0, hr1]
    ring
  · intro hdet
    by_cases h0 : q 0 - p 0 = 0
    · by_cases h1 : q 1 - p 1 = 0
      · have hpq : q = p := by
          ext i
          fin_cases i
          · exact sub_eq_zero.mp h0
          · exact sub_eq_zero.mp h1
        rw [collinear_iff_of_mem (Set.mem_insert p _)]
        refine ⟨r - p, fun x hx => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨0, by simp [hpq]⟩
        · exact ⟨1, by simp⟩
      · have hr0 : r 0 - p 0 = 0 := by
          rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet
          exact (mul_eq_zero.mp hdet).resolve_left h1
        rw [collinear_iff_of_mem (Set.mem_insert p _)]
        refine ⟨q - p, fun x hx => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx | hx | hx
        · exact ⟨0, by simp [hx]⟩
        · exact ⟨1, by simp [hx]⟩
        · rw [hx]
          refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
          ext i
          fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul, PiLp.sub_apply]
            rw [h0, mul_zero, zero_add]
            exact sub_eq_zero.mp hr0
          · simp only [Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul, PiLp.sub_apply]
            have hm : (r 1 - p 1) / (q 1 - p 1) * (q 1 - p 1) = r 1 - p 1 := div_mul_cancel₀ _ h1
            linarith
    · rw [collinear_iff_of_mem (Set.mem_insert p _)]
      refine ⟨q - p, fun x hx => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx | hx
      · exact ⟨0, by simp [hx]⟩
      · exact ⟨1, by simp [hx]⟩
      · rw [hx]
        refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, PiLp.sub_apply]
          have hm : (r 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) = r 0 - p 0 := div_mul_cancel₀ _ h0
          linarith
        · simp only [Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, PiLp.sub_apply]
          have hm : (r 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) = r 1 - p 1 := by
            field_simp [h0]
            linarith
          linarith

private lemma triple_test (S : Set ℝ²) :
    Collinear ℝ S ↔ ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, Collinear ℝ ({p,q,r} : Set ℝ²) := by
  constructor
  · intro h p hp q hq r hr
    exact h.subset (Set.insert_subset hp (Set.insert_subset hq (Set.singleton_subset_iff.mpr hr)))
  · intro h
    rcases S.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
    · exact collinear_empty _ _
    rw [collinear_iff_of_mem hp]
    by_cases ex : ∃ q ∈ S, p ≠ q
    · obtain ⟨q,hq,ne⟩ := ex
      refine ⟨q-p, fun r hr => ?_⟩
      have hm := (h p hp q hq r hr).mem_affineSpan_of_mem_of_ne
        (by simp : p ∈ ({p,q,r} : Set ℝ²)) (by simp : q ∈ ({p,q,r} : Set ℝ²))
        (by simp : r ∈ ({p,q,r} : Set ℝ²)) ne
      obtain ⟨c, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
      exact ⟨c, by simp [AffineMap.lineMap_apply]⟩
    · push Not at ex
      exact ⟨0, fun q hq => ⟨0, by simp [ex q hq]⟩⟩

private def area {R : Type*} [Ring R] (x y : R × R) (z : R × R) : R :=
  (y.1-x.1)*(z.2-x.2) - (y.2-x.2)*(z.1-x.1)

private lemma frame (T : Finset ℝ²) (x : ℝ² →ₗ[ℝ] ℝ) (sep : Set.InjOn x T) :
    ∃ y : ℝ² → ℝ, ∀ p q r : T,
      area (x p,y p) (x q,y q) (x r,y r) = 0 ↔ Collinear ℝ ({p.val,q.val,r.val} : Set ℝ²) := by
  let A := x (EuclideanSpace.single 0 1)
  let B := x (EuclideanSpace.single 1 1)
  have rep (v : ℝ²) : x v = v 0 * A + v 1 * B := by
    have eq : v = v 0 • EuclideanSpace.single 0 (1:ℝ) + v 1 • EuclideanSpace.single 1 (1:ℝ) := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [eq]
    simp [A,B]
  by_cases ha : A = 0
  · refine ⟨fun v => v 0, fun p q r => ?_⟩
    by_cases hb : B = 0
    · have allEq (u v : T) : u.val = v.val := sep u.property v.property (by simp [rep,ha,hb])
      simp [allEq q p, allEq r p, area, collinear_singleton]
    · rw [collinear_triple_iff_det_zero]
      simp only [area, rep, ha, mul_zero, zero_add]
      constructor
      · intro h
        apply (mul_eq_zero.mp (show B * _ = 0 by linear_combination -h)).resolve_left hb
      · intro h
        linear_combination -B*h
  · refine ⟨fun v => v 1, fun p q r => ?_⟩
    rw [collinear_triple_iff_det_zero]
    simp only [area, rep]
    constructor
    · intro h
      apply (mul_eq_zero.mp (show A * _ = 0 by linear_combination h)).resolve_left ha
    · intro h
      linear_combination A*h

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H2_R1_H1_R1.H2 := by
  classical
  intro T x sep
  obtain ⟨y, hy⟩ := frame T x sep
  let I := T × Fin 2
  let e := Fintype.equivFin I
  let j (t : T) := e (t,0)
  let k (t : T) := e (t,1)
  let a (i : Fin (Fintype.card I)) := if (e.symm i).2 = 0 then x (e.symm i).1 else y (e.symm i).1
  have aj (t : T) : a (j t) = x t := by simp [a,j]
  have ak (t : T) : a (k t) = y t := by simp [a,k]
  let X (t : T) : MvPolynomial (Fin (Fintype.card I)) ℚ := MvPolynomial.X (j t)
  let Y (t : T) : MvPolynomial (Fin (Fintype.card I)) ℚ := MvPolynomial.X (k t)
  let D (u : T × T) := X u.1 - X u.2
  let V (u : T × T × T) := area (X u.1,Y u.1) (X u.2.1,Y u.2.1) (X u.2.2,Y u.2.2)
  let P := Finset.univ.image D ∪ Finset.univ.image V
  refine ⟨_,a,P,j,k,aj,?_⟩
  intro b hs
  have zeroTest (p) (hp : p ∈ P) : MvPolynomial.aeval b p = 0 ↔ MvPolynomial.aeval a p = 0 := by
    simpa only [sign_eq_zero_iff] using (congrArg (· = (0 : SignType)) (hs p hp)).to_iff
  let g (t : T) : ℝ² := WithLp.toLp 2 ![b (j t), b (k t)]
  have inj : Function.Injective g := by
    intro t u eq
    have test := zeroTest (D (t,u)) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    simp [D,X,aj,sub_eq_zero] at test
    exact Subtype.ext (sep t.property u.property (test.mp (congrArg (fun z : ℝ² => z 0) eq)))
  obtain ⟨f,hf⟩ := Equiv.Perm.exists_extending_pair Subtype.val g Subtype.val_injective inj
  refine ⟨f,f.injective,fun t => by rw [hf]; exact ⟨rfl,rfl⟩,?_⟩
  have tri (p q r : T) : Collinear ℝ ({f p,f q,f r} : Set ℝ²) ↔ Collinear ℝ ({p.val,q.val,r.val} : Set ℝ²) := by
    rw [hf,hf,hf,collinear_triple_iff_det_zero, ← hy]
    have test := zeroTest (V (p,q,r)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    simpa [V,area,X,Y,g,aj,ak] using test
  intro S sub
  rw [triple_test,triple_test]
  constructor
  · intro h p hp q hq r hr
    exact (tri ⟨p,sub hp⟩ ⟨q,sub hq⟩ ⟨r,sub hr⟩).mp
      (h _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ _ ⟨r,hr,rfl⟩)
  · rintro h _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ _ ⟨r,hr,rfl⟩
    exact (tri ⟨p,sub hp⟩ ⟨q,sub hq⟩ ⟨r,sub hr⟩).mpr (h p hp q hq r hr)
