import OMAStatements.S_mo_450038
import Mathlib.Tactic

open OMA.S_mo_450038

theorem OMA.solution : type_of% @OMA.S_mo_450038.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G M V mul one inv actM actV mu xi hassoc hone hleft hright hmone hmmul hvone hvmul hequiv
    have cancelM (g : G) (m : M) : actM g (actM (inv g) m) = m := by
      rw [← hmmul, hright, hmone]
    have cancelV (g : G) (v : V) : actV (inv g) (actV g v) = v := by
      rw [← hvmul, hleft, hvone]
    constructor
    · intro m eta g hg hmu
      exact ⟨by rw [hequiv, hmu, ← hg, cancelV], cancelM g m, hg⟩
    · intro m1 m2 eta1 eta2 g1 g2 hg1 _ hg2 _
      constructor
      · rintro ⟨g, hgm, hgv⟩
        refine ⟨mul (inv g2) (mul g g1), ?_, ?_⟩
        · rw [hvmul, hvmul, hg1, hgv, ← hg2, cancelV]
        · rw [hmmul, hmmul, cancelM, hgm]
      · rintro ⟨h, hhv, hhm⟩
        refine ⟨mul g2 (mul h (inv g1)), ?_, ?_⟩
        · rw [hmmul, hmmul, hhm, cancelM]
        · rw [hvmul, hvmul, ← hg1, cancelV, hhv, hg2]
  · intro g add smul bracket xi hAdd hScale hAddL hAddR hScaleL hScaleR hAnti hAlt hJac
    let ω := kksForm bracket xi
    have scaleZero (x : g) : xi (smul 0 x) = 0 := by rw [hScale, zero_mul]
    have alt (x : g) : ω x x = 0 := by
      change xi (bracket x x) = 0
      rw [hAlt, scaleZero]
    have skew (x y : g) : ω x y = -ω y x := by
      have h := congrArg xi (hAnti x y)
      rw [hAdd, scaleZero] at h
      change xi (bracket x y) = -xi (bracket y x)
      linarith
    have jac (x y z : g) : ω (bracket x y) z + ω (bracket y z) x + ω (bracket z x) y = 0 := by
      have h := congrArg xi (hJac x y z)
      rw [hAdd, hAdd, scaleZero] at h
      exact h
    have addL (x y z : g) : ω (add x y) z = ω x z + ω y z := by
      change xi (bracket (add x y) z) = _
      rw [hAddL, hAdd]
      rfl
    have addR (x y z : g) : ω x (add y z) = ω x y + ω x z := by
      change xi (bracket x (add y z)) = _
      rw [hAddR, hAdd]
      rfl
    have rightZero (x y : g) (hy : ∀ w, ω y w = 0) : ω x y = 0 := by
      rw [skew x y, hy, neg_zero]
    refine ⟨alt, skew, jac, ?_, ?_, ?_⟩
    · intro x y hx hy
      change (∀ w, ω x w = 0) at hx
      change (∀ w, ω y w = 0) at hy
      change (∀ w, ω (add x y) w = 0) ∧
        (∀ c w, ω (smul c x) w = 0) ∧ (∀ w, ω (bracket x y) w = 0)
      refine ⟨?_, ?_, ?_⟩
      · intro w
        rw [addL, hx, hy, add_zero]
      · intro c w
        change xi (bracket (smul c x) w) = 0
        rw [hScaleL, hScale, show xi (bracket x w) = 0 from hx w, mul_zero]
      · intro w
        simpa only [rightZero _ x hx, rightZero _ y hy, add_zero] using jac x y w
    · intro x y z hx
      change ω (bracket x y) z + ω y (bracket x z) = 0
      have h'' := jac x y z
      rw [rightZero _ x hx] at h''
      have swap (a b : g) : ω (bracket a b) y = -ω (bracket b a) y := by
        have hs := congrArg (fun t => xi (bracket t y)) (hAnti a b)
        simp only [hAddL, hAdd, hScaleL, scaleZero] at hs
        change xi (bracket (bracket a b) y) = -xi (bracket (bracket b a) y)
        linarith
      rw [skew y (bracket x z), swap x z]
      linarith only [h'']
    · intro B hB b1 b2 r1 r2 hb1 hb2 hr1 hr2
      change ω (add b1 r1) (add b2 r2) = 0
      have hrad : ω r1 (add b2 r2) = 0 := hr1 _
      have hiso : ω b1 b2 = 0 := hB b1 b2 hb1 hb2
      rw [addL, hrad, add_zero, addR, hiso, rightZero _ r2 hr2, add_zero]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u
      funext i
      fin_cases i <;> simp [so3Bracket, mul_comm]
    · intro u v w i
      fin_cases i <;> simp [so3Bracket] <;> ring
    · intro u
      constructor
      · intro h
        have h0 := h (fun i => if i = 1 then 1 else 0)
        have h1 := h (fun i => if i = 0 then 1 else 0)
        norm_num [kksForm, so3Xi, so3Bracket] at h0 h1
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h0, h1⟩ v
        simp [kksForm, so3Xi, so3Bracket, h0, h1]
    · intro B he hclosed hiso u hu
      have h := hiso u (so3Bracket so3E3 u) hu (hclosed so3E3 u he hu)
      simp [so3Xi, so3Bracket, so3E3] at h
      have h0 : u 0 * u 0 = 0 := by nlinarith [mul_self_nonneg (u 1)]
      have h1 : u 1 * u 1 = 0 := by nlinarith [mul_self_nonneg (u 0)]
      exact ⟨mul_self_eq_zero.mp h0, mul_self_eq_zero.mp h1⟩
    · intro X Y i j
      fin_cases i <;> fin_cases j <;> simp [mat2Mul, sl2Mat, sl2Bracket] <;> ring
    · intro X
      simp [sl2Bracket, mul_comm]
    · intro X Y Z
      simp only [sl2Bracket, Prod.mk.injEq]
      constructor
      · ring
      · constructor <;> ring
    · intro X
      constructor
      · intro h
        have hb := h (0, 0, 1)
        have hc := h (0, 1, 0)
        norm_num [kksForm, sl2Bracket, sl2Xi] at hb hc
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hb, hc⟩ Y
        simp [kksForm, sl2Bracket, sl2Xi, hb, hc]
    · intro X Y hx hy
      simp [inBorel] at hx hy
      simp [inBorel, sl2Xi, sl2Bracket, hx, hy]
    · intro X h
      have hc := h (0, 1, 0)
      norm_num [kksForm, sl2Bracket, sl2Xi] at hc
      change X.2.2 = 0
      linarith
    · refine ⟨(0, 1, 0), rfl, ?_⟩
      intro h
      have h' := h (0, 0, 1)
      norm_num [kksForm, sl2Bracket, sl2Xi] at h'
