import OMAStatements.S_arxiv_2306_05025

open OMA.S_arxiv_2306_05025 PowerSeries WeierstrassCurve WeierstrassCurve.Affine

private abbrev W := curve 0 2 0 1
private theorem hd : W.Δ ≠ 0 := by
  norm_num [W, curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private abbrev P := basePoint 0 2 0 1 hd
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma vn {x : ℚ} (h : padicValRat 2 x < 0) : x ≠ 0 := by
  intro e
  simp [e] at h

private lemma va {x y : ℚ} (h : padicValRat 2 x < padicValRat 2 y) (hx : padicValRat 2 x < 0) :
    padicValRat 2 (x+y) = padicValRat 2 x := by
  by_cases hy : y = 0
  · simp [hy]
  have hs : x+y ≠ 0 := by
    intro e
    have he : x = -y := eq_neg_of_add_eq_zero_left e
    rw [he, padicValRat.neg] at h
    exact (lt_irrefl _) h
  exact padicValRat.add_eq_of_lt hs (vn hx) hy h

private lemma vtwo : padicValRat 2 2 = 1 := padicValRat.self (by decide : 1 < 2)
private lemma vodd (n : ℕ) (h : ¬2 ∣ n) : padicValRat 2 (n : ℚ) = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h]
  rfl

private lemma vthree : padicValRat 2 3 = 0 := vodd 3 (by decide)

private lemma dbl {x y : ℚ} (h : W.Nonsingular x y) (k : ℤ)
    (hk : 0 < k) (hx : padicValRat 2 x = -2*k) (hy : padicValRat 2 y = -3*k) :
    ∃ (x' y' : ℚ) (h' : W.Nonsingular x' y'),
      (2 : ℕ) • (Point.some x y h) = Point.some x' y' h' ∧
      padicValRat 2 x' = -2*(k+1) ∧ padicValRat 2 y' = -3*(k+1) := by
  have hxn : x ≠ 0 := vn (by omega)
  have hyn : y ≠ 0 := vn (by omega)
  have hnum : padicValRat 2 (3*x^2) = -4*k := by
    rw [padicValRat.mul (by norm_num) (pow_ne_zero _ hxn), padicValRat.pow, vthree, hx]
    ring
  have hn : padicValRat 2 (3*x^2+1) = -4*k := by
    rw [va (by simp; omega) (by omega), hnum]
  have hy1 : padicValRat 2 (y+1) = -3*k := by
    rw [va (by simp; omega) (by omega), hy]
  have hden : padicValRat 2 (2*(y+1)) = 1-3*k := by
    rw [padicValRat.mul (by norm_num) (vn (by omega)), vtwo, hy1]
    ring
  let l : ℚ := (3*x^2+1)/(2*(y+1))
  have hl : padicValRat 2 l = -k-1 := by
    dsimp [l]
    rw [padicValRat.div (vn (by omega)) (vn (by omega)), hn, hden]
    ring
  have hneg : y ≠ W.negY x y := by
    simp [W, curve, WeierstrassCurve.Affine.negY]
    intro e
    have hz : y+1 = 0 := by linarith
    simp [hz] at hy1
    omega
  let xx : ℚ := l^2 - 2*x
  have hv2x : padicValRat 2 (2*x) = 1-2*k := by
    rw [padicValRat.mul (by norm_num) hxn, vtwo, hx]
    ring
  have hvl2 : padicValRat 2 (l^2) = -2*k-2 := by rw [padicValRat.pow, hl]; ring
  have hxx : padicValRat 2 xx = -2*(k+1) := by
    dsimp only [xx]
    rw [sub_eq_add_neg]
    rw [va (by rw [padicValRat.neg, hv2x]; omega) (by omega), hvl2]
    ring
  have hdiff : padicValRat 2 (xx-x) = -2*(k+1) := by
    rw [sub_eq_add_neg]
    rw [va (by rw [padicValRat.neg, hx]; omega) (by omega), hxx]
  have hprod : padicValRat 2 (l*(xx-x)) = -3*(k+1) := by
    rw [padicValRat.mul (vn (by omega)) (vn (by omega)), hl, hdiff]
    ring
  have hs : padicValRat 2 (l*(xx-x)+y) = -3*(k+1) := by
    rw [va (by omega) (by omega), hprod]
  let yy : ℚ := -(l*(xx-x)+y) + -2
  have hyy : padicValRat 2 yy = -3*(k+1) := by
    dsimp [yy]
    rw [va (by rw [padicValRat.neg, padicValRat.neg, hs, vtwo]; omega)
      (by rw [padicValRat.neg, hs]; omega), padicValRat.neg, hs]
  have hsl : W.slope x x y y = l := by
    rw [slope_of_Y_ne rfl hneg]
    simp [W, curve, WeierstrassCurve.Affine.negY, l]
    congr 1 <;> ring
  have hex : W.addX x x l = xx := by simp [W, curve, xx]; ring
  have hey : W.addY x x y l = yy := by
    simp [addY, negY, W, curve, yy, xx]
    ring
  have he := nonsingular_add h h (fun hxy => hneg hxy.2)
  rw [hsl, hex, hey] at he
  refine ⟨xx, yy, he, ?_, hxx, hyy⟩
  rw [two_nsmul, Point.add_self_of_Y_ne hneg, Point.some.injEq, hsl, hex, hey]
  exact ⟨rfl, rfl⟩

private lemma orbit : ∀ n : ℕ, ∃ (x y : ℚ) (h : W.Nonsingular x y),
    (2^(n+1) : ℕ) • P = Point.some x y h ∧
    padicValRat 2 x = -2*((n : ℤ)+1) ∧ padicValRat 2 y = -3*((n : ℤ)+1) := by
  intro n
  induction n with
  | zero =>
    have hn : (0 : ℚ) ≠ W.negY 0 0 := by norm_num [W, curve, negY]
    change ∃ x y h, (2 : ℕ) • P = Point.some x y h ∧ _ 
    rw [two_nsmul]
    change ∃ x y h, Point.some 0 0 _ + Point.some 0 0 _ = Point.some x y h ∧ _
    rw [Point.add_self_of_Y_ne hn]
    refine ⟨_, _, _, rfl, ?_, ?_⟩
    · have e : W.addX 0 0 (W.slope 0 0 0 0) = (1:ℚ)/2^2 := by
        norm_num [W, curve, WeierstrassCurve.Affine.slope, negY]
      rw [e, padicValRat.div (by norm_num) (by norm_num), padicValRat.pow, vtwo]
      norm_num
    · have e : W.addY 0 0 0 (W.slope 0 0 0 0) = -(17:ℚ)/2^3 := by
        norm_num [W, curve, WeierstrassCurve.Affine.slope, negY, addY]
      rw [e, padicValRat.div (by norm_num) (by norm_num), padicValRat.neg,
        show padicValRat 2 17 = 0 from vodd 17 (by decide), padicValRat.pow, vtwo]
      norm_num
  | succ n ih =>
    obtain ⟨x,y,h,he,hx,hy⟩ := ih
    obtain ⟨xx,yy,hh,ee,vx,vy⟩ := dbl h ((n : ℤ)+1) (by omega) hx hy
    refine ⟨xx,yy,hh,?_,by push_cast; omega,by push_cast; omega⟩
    rw [show n+1+1 = (n+1)+1 by rfl, pow_succ, mul_nsmul, he, ee]

private def px : W.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

private def py : W.Point → ℚ
  | .zero => 0
  | .some _ y _ => y

private lemma infiniteP (n : ℕ) (hn : 0 < n) : n • P ≠ 0 := by
  intro h
  let f : ℕ → Fin n := fun k => ⟨2^(k+1)%n, Nat.mod_lt _ hn⟩
  apply not_injective_infinite_finite f
  intro i j hij
  have he : (2^(i+1) : ℕ) • P = (2^(j+1) : ℕ) • P := by
    calc
      _ = (2^(i+1)%n) • P := nsmul_eq_mod_nsmul _ h
      _ = (2^(j+1)%n) • P := by rw [show 2^(i+1)%n = 2^(j+1)%n from congrArg Fin.val hij]
      _ = _ := (nsmul_eq_mod_nsmul _ h).symm
  obtain ⟨x,y,hx,ex,vx,vy⟩ := orbit i
  obtain ⟨u,w,hu,eu,vu,vw⟩ := orbit j
  rw [ex,eu,Point.some.injEq] at he
  rw [he.1] at vx
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2306_05025.main) := by
  intro H
  let x : ℕ → ℚ := fun n => px (n • P)
  let y : ℕ → ℚ := fun n => py (n • P)
  have hc : Coordinates P x y := by
    refine ⟨by simp [x, px, Point.zero_def], by simp [y, py, Point.zero_def], ?_⟩
    intro n hn
    have hne := infiniteP n hn
    cases he : n • P with
    | zero => exact (hne he).elim
    | some u w h => exact ⟨by simp [x,y,he,px,py]; exact h, by simp [x,y,he,px,py]⟩
  obtain ⟨s,t,_,hs,ht,he⟩ := H 0 2 0 1 hd (by norm_num) x y hc
  have hx : x 1 = 0 := by simp [x, px, P, basePoint]
  have h0 := ht 0
  have h1 := ht 1
  simp [alpha,beta,hx] at h0 h1
  have hh : (t 0) * (1-2*X^2) = 1+X := by
    linear_combination (1+X)*h0 + t 0 * X^2*h1
  have hN : s*(1+X) = 1+ C 5*X+C 8*X^2-C 28*X^3 := by
    norm_num [F,G, map_ofNat, map_neg] at he
    simp only [map_ofNat]
    linear_combination (1-2*X^2)*he - (s + (-36)*X^2 + 28*X-1)*hh
  have hp : (1+ Polynomial.C (5:ℚ)*Polynomial.X+Polynomial.C 8*Polynomial.X^2-
        Polynomial.C 28*Polynomial.X^3)^2 =
      (Polynomial.C (-176)*Polynomial.X^4+Polynomial.C (-32)*Polynomial.X^3+
        Polynomial.C 24*Polynomial.X^2+Polynomial.C 8*Polynomial.X+1)*(1+Polynomial.X)^2 := by
    apply Polynomial.coe_injective ℚ
    push_cast
    rw [← hN, mul_pow, hs]
    norm_num [radicand,A,B,quadratic,D]
  have hv := congrArg (Polynomial.eval (-1)) hp
  norm_num at hv
