import OMAReductions.R_oeis_a400277_R1

/-!
Source: https://oeis.org/A400277

Schur's polynomial prime-divisor argument supplies an odd prime
dividing one value of P+1 after denominators are cleared. A primitive
element in a common field of a root of P and a cyclotomic root gives
a prime p with a root of P modulo p and ell dividing p-1. The Chinese
remainder theorem makes both congruences hold throughout a progression.
-/

open Polynomial Filter
open scoped Topology

private theorem eval_modEq (P : ℤ[X]) {m x y : ℤ} (h : x ≡ y [ZMOD m]) :
    P.eval x ≡ P.eval y [ZMOD m] := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa using hP.add hQ
  | monomial k a => simpa using (Int.ModEq.refl a).mul (h.pow k)

private theorem schur_nat_argument (P : ℤ[X]) (hP : 0 < P.natDegree) (B : ℕ) :
    ∃ p n : ℕ, B < p ∧ p.Prime ∧ (p : ℤ) ∣ P.eval (n:ℤ) := by
  let Q := P.map (Int.castRingHom ℝ)
  have hQ : 0 < Q.degree := by
    rw [show Q.degree = P.degree from Polynomial.degree_map_eq_of_injective Int.cast_injective _]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp hP
  have hev (z : ℤ) : Q.eval (z : ℝ) = ((P.eval z : ℤ) : ℝ) := by
    change (P.map (Int.castRingHom ℝ)).eval (z:ℝ) = ((P.eval z : ℤ) : ℝ)
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply (p:=P) (Int.castRingHom ℝ) z
  have hlim : Tendsto (fun n : ℕ => |((P.eval (n:ℤ) : ℤ) : ℝ)|) atTop atTop := by
    have h := (Polynomial.abs_tendsto_atTop Q hQ).comp tendsto_natCast_atTop_atTop
    have heq : (fun n : ℕ => |((P.eval (n:ℤ) : ℤ) : ℝ)|) = (fun x => |Q.eval x|) ∘ (fun n : ℕ => (n : ℝ)) := by
      funext n
      simpa only [Int.cast_natCast, Function.comp_apply] using (congrArg abs (hev (n:ℤ))).symm
    rw [heq]
    exact h
  obtain ⟨v,hv⟩ := (hlim.eventually_gt_atTop 0).exists
  let g : ℤ := P.eval v
  have hg : g ≠ 0 := by
    intro h
    simpa [g, h] using hv
  let M : ℕ := (B+1).factorial
  let D : ℕ := g.natAbs ^ 2 * M
  have hD : 0 < D := mul_pos (pow_pos (Int.natAbs_pos.mpr hg) _) (Nat.factorial_pos _)
  have hf : Tendsto (fun t : ℕ => v + D*t) atTop atTop := by
    exact tendsto_atTop_mono (fun t => by
      have h := Nat.mul_le_mul_right t (show 1 ≤ D by omega)
      change t ≤ v + D * t
      omega) tendsto_id
  obtain ⟨t,ht⟩ := ((hlim.comp hf).eventually_gt_atTop |(g:ℝ)|).exists
  let n : ℕ := v+D*t
  have hn : (v : ℤ) ≡ (n : ℤ) [ZMOD g*(M:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨g*(t:ℤ), ?_⟩
    push_cast [n,D]
    rw [sq_abs]
    ring
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (eval_modEq P hn)
  have hfact : P.eval (n:ℤ) = g*(1+(M:ℤ)*k) := by
    change P.eval (n:ℤ) - g = g*(M:ℤ)*k at hk
    linear_combination hk
  have hne : (1+(M:ℤ)*k).natAbs ≠ 1 := by
    intro hu
    change |(g:ℝ)| < |((P.eval (n:ℤ) : ℤ):ℝ)| at ht
    rw [hfact, Int.cast_mul, abs_mul] at ht
    have h' : |((1+(M:ℤ)*k : ℤ):ℝ)| = 1 := by
      have hcast := congrArg (fun x : ℕ => (x : ℝ)) hu
      simpa only [Nat.cast_natAbs, Nat.cast_one, Int.cast_abs] using hcast
    push_cast at h' ht
    simpa [h'] using ht
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpi : (p:ℤ) ∣ 1+(M:ℤ)*k := Int.natCast_dvd.mpr hpd
  refine ⟨p,n,?_,hp,?_⟩
  · by_contra! h
    have hpM : p ∣ M := Nat.dvd_factorial hp.pos (by omega)
    have hpMi : (p:ℤ) ∣ (M:ℤ)*k :=
      dvd_mul_of_dvd_left (by exact_mod_cast hpM) _
    have h1 : (p:ℤ) ∣ 1 := by
      convert Int.dvd_sub hpi hpMi using 1 <;> ring
    exact hp.ne_one (Nat.dvd_one.mp (by exact_mod_cast h1))
  · rw [hfact]
    exact dvd_mul_of_dvd_right hpi _

private theorem totient_remainder_obstruction {m p ell : ℕ}
    (hp : p.Prime) (hell : ell.Prime) (hell2 : 2 < ell)
    (hpm : p ∣ m) (hellp : ell ∣ p - 1) (hellm : ell ∣ m + 1) :
    m.totient ^ 2 % (m + 1) ≠ 4 := by
  intro h
  have hphi : ell ∣ m.totient := by
    apply dvd_trans _ (Nat.totient_dvd_of_dvd hpm)
    rwa [Nat.totient_prime hp]
  have hphi2 : ell ∣ m.totient ^ 2 := by
    simpa [pow_two] using dvd_mul_of_dvd_left hphi m.totient
  have h4 : ell ∣ 4 := by
    have hre := Nat.mod_add_div (m.totient ^ 2) (m + 1)
    have hdiv : ell ∣ m.totient ^ 2 - (m + 1) * (m.totient ^ 2 / (m + 1)) :=
      Nat.dvd_sub hphi2 (dvd_mul_of_dvd_left hellm _)
    have he : m.totient ^ 2 - (m + 1) * (m.totient ^ 2 / (m + 1)) = 4 := by omega
    rwa [he] at hdiv
  have h2 : ell ∣ 2 := by
    change ell ∣ 2 * 2 at h4
    exact (hell.dvd_mul.mp h4).elim id id
  exact (not_le_of_gt hell2) (Nat.le_of_dvd (by decide) h2)

private theorem progression_from_modular_roots (F : ℤ[X]) {D ell p u v N : ℕ}
    (hD_ell : ¬ ell ∣ D) (hD_p : ¬ p ∣ D)
    (hell : ell.Prime) (hell2 : 2 < ell) (hp : p.Prime) (hellp : ell ∣ p - 1)
    (hFu : (ell:ℤ) ∣ F.eval (u:ℤ) + (D:ℤ))
    (hFv : (p:ℤ) ∣ F.eval (v:ℤ))
    (hlater : ∀ j ≥ N, ∃ m : ℕ, p < m ∧ F.eval (j:ℤ) = (D:ℤ)*m) :
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ m : ℕ,
      F.eval ((a+d*k:ℕ):ℤ) = (D:ℤ)*m ∧ 1 < m ∧ ¬m.Prime ∧
        m.totient ^ 2 % (m+1) ≠ 4 := by
  have help : ell ≠ p := by
    intro he
    subst ell
    have h := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) hellp
    omega
  let a₀ := Nat.chineseRemainder ((Nat.coprime_primes hell hp).2 help) u v
  let d := ell*p
  have hd : 0 < d := Nat.mul_pos hell.pos hp.pos
  refine ⟨a₀.val+d*N,d,hd,?_⟩
  intro k
  let j := a₀.val+d*N+d*k
  have hNj : N ≤ j := by
    have hm := Nat.mul_le_mul_right N (show 1 ≤ d by omega)
    dsimp [j]
    omega
  obtain ⟨m,hm,he⟩ := hlater j hNj
  have hjell : j ≡ u [MOD ell] := by
    have hdiv : ell ∣ d*N+d*k := by
      apply dvd_add <;> exact dvd_mul_of_dvd_left (dvd_mul_right ell p) _
    have hmod := (Nat.modEq_zero_iff_dvd.mpr hdiv)
    simpa [j, Nat.add_assoc] using a₀.prop.1.add hmod
  have hjp : j ≡ v [MOD p] := by
    have hdiv : p ∣ d*N+d*k := by
      apply dvd_add <;> exact dvd_mul_of_dvd_left (dvd_mul_left p ell) _
    have hmod := (Nat.modEq_zero_iff_dvd.mpr hdiv)
    simpa [j, Nat.add_assoc] using a₀.prop.2.add hmod
  have hFu' : (ell:ℤ) ∣ F.eval (j:ℤ) + (D:ℤ) := by
    have hh := (eval_modEq F (Int.natCast_modEq_iff.mpr hjell)).add (Int.ModEq.refl (D:ℤ))
    exact Int.modEq_zero_iff_dvd.mp (hh.trans hFu.modEq_zero_int)
  have hFv' : (p:ℤ) ∣ F.eval (j:ℤ) :=
    Int.modEq_zero_iff_dvd.mp ((eval_modEq F (Int.natCast_modEq_iff.mpr hjp)).trans hFv.modEq_zero_int)
  have hpm : p ∣ m := by
    rw [he] at hFv'
    exact (hp.dvd_mul.mp (by exact_mod_cast hFv')).resolve_left hD_p
  have hEllM : ell ∣ m+1 := by
    rw [he] at hFu'
    have hh : ell ∣ D*m + D := by exact_mod_cast hFu'
    rw [show D*m + D = D*(m+1) by ring] at hh
    exact (hell.dvd_mul.mp hh).resolve_left hD_ell
  refine ⟨m,he,?_,?_,totient_remainder_obstruction hp hell hell2 hpm hellp hEllM⟩
  · have := hp.two_le
    omega
  · intro hmP
    exact (hmP.eq_one_or_self_of_dvd p hpm).elim hp.ne_one (by omega)

open scoped nonZeroDivisors

private theorem rational_progression_of_simultaneous_roots
    (roots : ∀ (F : ℤ[X]), 0 < F.natDegree → ∀ ell : ℕ, ell.Prime →
      ∀ B : ℕ, ∃ p v : ℕ, B < p ∧ p.Prime ∧ ell ∣ p-1 ∧ (p:ℤ) ∣ F.eval (v:ℤ))
    (P : ℚ[X]) (hP : 0 < P.natDegree) (hp : 0 < P.leadingCoeff)
    (hint : ∀ j : ℕ, ∃ z : ℤ, P.eval (j:ℚ) = (z:ℚ)) :
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ m : ℕ,
      P.eval ((a+d*k:ℕ):ℚ) = (m:ℚ) ∧ 1 < m ∧ ¬m.Prime ∧
        m.totient ^ 2 % (m+1) ≠ 4 := by
  let F₀ := IsLocalization.integerNormalization ℤ⁰ P
  obtain ⟨c,hc,hF₀⟩ := IsLocalization.integerNormalization_spec ℤ⁰ P
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  let D := c.natAbs ^ 2
  let F : ℤ[X] := C c * F₀
  have hD : 0 < D := pow_pos (Int.natAbs_pos.mpr hc0) _
  have hF₀' : F₀.map (Int.castRingHom ℚ) = C (c:ℚ) * P := by
    simpa [Algebra.smul_def, Polynomial.algebraMap_apply] using hF₀
  have hF : F.map (Int.castRingHom ℚ) = C (D:ℚ)*P := by
    change (C c * F₀).map _ = _
    rw [Polynomial.map_mul, Polynomial.map_C, hF₀', ← mul_assoc, ← C_mul]
    congr 2
    change (c:ℚ)*(c:ℚ) = ((c.natAbs^2:ℕ):ℚ)
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, pow_two]
  have hdeg : F.natDegree = P.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective,
      hF, Polynomial.natDegree_C_mul (by exact_mod_cast hD.ne')]
  have hG : 0 < (F+C (D:ℤ)).natDegree := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, hdeg]; exact hP),hdeg]
    exact hP
  obtain ⟨ell,u,hellB,hell,hFu⟩ := schur_nat_argument (F+C (D:ℤ)) hG (max 2 D)
  rw [Polynomial.eval_add, Polynomial.eval_C] at hFu
  have hell2 : 2 < ell := (le_max_left 2 D).trans_lt hellB
  have hellD : ¬ ell ∣ D := fun hh => (not_le_of_gt ((le_max_right 2 D).trans_lt hellB)) (Nat.le_of_dvd hD hh)
  obtain ⟨p,v,hpD,hpr,hellp,hFv⟩ := roots F (hdeg.symm ▸ hP) ell hell D
  have hDp : ¬ p ∣ D := fun hh => (not_le_of_gt hpD) (Nat.le_of_dvd hD hh)
  have hFeval (j : ℕ) : ((F.eval (j:ℤ) : ℤ):ℚ) = (D:ℚ)*P.eval (j:ℚ) := by
    have hv := congrArg (Polynomial.eval (j:ℚ)) hF
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map] at hv
    calc
      _ = F.eval₂ (Int.castRingHom ℚ) ((j:ℤ):ℚ) :=
        (Polynomial.eval₂_at_apply (p:=F) (Int.castRingHom ℚ) (j:ℤ)).symm
      _ = _ := by simpa only [Int.cast_natCast] using hv
  let Pℝ := P.map (Rat.castHom ℝ)
  have hPrdeg : 0 < Pℝ.degree := by
    rw [show Pℝ.degree = P.degree from Polynomial.degree_map_eq_of_injective Rat.cast_injective _]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp hP
  have hPrlc : 0 ≤ Pℝ.leadingCoeff := by
    rw [show Pℝ.leadingCoeff = (P.leadingCoeff:ℝ) from Polynomial.leadingCoeff_map_of_injective Rat.cast_injective _]
    exact_mod_cast hp.le
  have hPeval (j : ℕ) : Pℝ.eval (j:ℝ) = ((P.eval (j:ℚ):ℚ):ℝ) := by
    change (P.map (Rat.castHom ℝ)).eval (j:ℝ) = _
    rw [Polynomial.eval_map]
    simpa using Polynomial.eval₂_at_apply (p:=P) (Rat.castHom ℝ) (j:ℚ)
  have hlim : Tendsto (fun j : ℕ => Pℝ.eval (j:ℝ)) atTop atTop :=
    (Pℝ.tendsto_atTop_of_leadingCoeff_nonneg hPrdeg hPrlc).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually_gt_atTop (p:ℝ))
  have hLater : ∀ j ≥ N, ∃ m : ℕ, p < m ∧ F.eval (j:ℤ) = (D:ℤ)*m := by
    intro j hj
    obtain ⟨z,hz⟩ := hint j
    have hzgt : (p:ℤ) < z := by
      have h := hN j hj
      simp only [hPeval, hz, Rat.cast_intCast] at h
      exact_mod_cast h
    have hzn : (z.toNat:ℤ) = z := Int.toNat_of_nonneg (by omega)
    refine ⟨z.toNat,by exact_mod_cast (hzn.symm ▸ hzgt),?_⟩
    have he := hFeval j
    rw [hz] at he
    exact_mod_cast (show ((F.eval (j:ℤ):ℤ):ℚ) = (D:ℚ)*((z.toNat:ℤ):ℚ) by rwa [hzn])
  obtain ⟨a,d,hd,hadv⟩ := progression_from_modular_roots F hellD hDp hell hell2 hpr hellp hFu hFv hLater
  refine ⟨a,d,hd,?_⟩
  intro k
  obtain ⟨m,hm,hgt,hnp,hr⟩ := hadv k
  refine ⟨m,?_,hgt,hnp,hr⟩
  have hf := hFeval (a+d*k)
  rw [hm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hf
  exact (mul_left_cancel₀ (by exact_mod_cast hD.ne') hf).symm

private theorem normalize_rat_poly (P : ℚ[X]) :
    ∃ (D : ℤ) (F : ℤ[X]), D ≠ 0 ∧ F.map (Int.castRingHom ℚ) = C (D:ℚ) * P := by
  obtain ⟨d,hd,h⟩ := IsLocalization.integerNormalization_spec ℤ⁰ P
  refine ⟨d,IsLocalization.integerNormalization ℤ⁰ P,nonZeroDivisors.ne_zero hd,?_⟩
  simpa [Algebra.smul_def, Polynomial.algebraMap_apply] using h

private theorem make_integer_relation {E : Type*} [Field E] [Algebra ℚ E]
    {theta : E} (F : ℤ[X]) {alpha : E} (ha : aeval alpha F = 0)
    (A : ℚ[X]) (hA : aeval theta A = alpha) 
    (m : ℤ[X]) (b : ℤ) (hm : m.map (Int.castRingHom ℚ) = C (b:ℚ)* minpoly ℚ theta) :
    ∃ (d c : ℤ) (U W : ℤ[X]), d ≠ 0 ∧ c ≠ 0 ∧
      C (b*c) * ((F.scaleRoots d).comp U) = m*W := by
  obtain ⟨d,U,hd,hU⟩ := normalize_rat_poly A
  have hUev : aeval theta U = algebraMap ℤ E d * alpha := by
    have h := congrArg (aeval theta : ℚ[X] →ₐ[ℚ] E) hU
    change aeval theta (U.map (algebraMap ℤ ℚ)) = _ at h
    rw [Polynomial.aeval_map_algebraMap ℚ] at h
    simpa [hA] using h
  let H := (F.scaleRoots d).comp U
  have hH : aeval theta (H.map (Int.castRingHom ℚ)) = 0 := by
    change aeval theta (H.map (algebraMap ℤ ℚ)) = 0
    rw [Polynomial.aeval_map_algebraMap ℚ]
    change aeval theta ((F.scaleRoots d).comp U) = _
    rw [Polynomial.aeval_comp, hUev]
    exact Polynomial.scaleRoots_aeval_eq_zero ha
  obtain ⟨R,hR⟩ := minpoly.dvd ℚ theta hH
  obtain ⟨c,W,hc,hW⟩ := normalize_rat_poly R
  refine ⟨d,c,U,W,hd,hc,?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  change (C (b*c) * H).map _ = _
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hm, hW, hR]
  simp only [map_mul]
  change C (b:ℚ) * C (c:ℚ) * (minpoly ℚ theta * R) =
    (C (b:ℚ)*minpoly ℚ theta) * (C (c:ℚ)*R)
  ring

private theorem modular_root_of_relation (F M U W : ℤ[X]) {p t : ℕ} [Fact p.Prime]
    {b c d : ℤ} (hb : (b:ZMod p) ≠ 0) (hc : (c:ZMod p) ≠ 0)
    (hd : (d:ZMod p) ≠ 0) (hM : (p:ℤ) ∣ M.eval (t:ℤ))
    (hrel : C (b*c) * ((F.scaleRoots d).comp U) = M*W) :
    ∃ v : ℕ, (p:ℤ) ∣ F.eval (v:ℤ) := by
  let f := Int.castRingHom (ZMod p)
  have hm : eval₂ f (t:ZMod p) M = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (M.eval (t:ℤ)) p).mpr hM
  have hrel' := congrArg (eval₂ f (t:ZMod p)) hrel
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_mul, hm, zero_mul,
    Polynomial.eval₂_comp] at hrel'
  have hf0 : eval₂ f (eval₂ f (t:ZMod p) U) (F.scaleRoots d) = 0 :=
    (mul_eq_zero.mp hrel').resolve_left (by simpa using mul_ne_zero hb hc)
  let w := (d:ZMod p)⁻¹ * eval₂ f (t:ZMod p) U
  have hw : f d * w = eval₂ f (t:ZMod p) U := by
    change (d:ZMod p)*((d:ZMod p)⁻¹*_) = _
    simp [← mul_assoc, hd]
  rw [← hw, Polynomial.scaleRoots_eval₂_mul] at hf0
  have hF : eval₂ f w F = 0 :=
    (mul_eq_zero.mp hf0).resolve_left (pow_ne_zero _ hd)
  refine ⟨w.val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  have hwval : ((w.val:ℤ):ZMod p) = w := by simp
  change f (F.eval (w.val:ℤ)) = 0
  rw [← Polynomial.eval₂_at_apply]
  change eval₂ f ((w.val:ℤ):ZMod p) F = 0
  rwa [hwval]

private theorem simultaneous_modular_roots (F G : ℤ[X])
    (hF : 0 < F.natDegree) (hG : 0 < G.natDegree) (B : ℕ) :
    ∃ p u v : ℕ, B < p ∧ p.Prime ∧ (p:ℤ) ∣ F.eval (u:ℤ) ∧ (p:ℤ) ∣ G.eval (v:ℤ) := by
  let L := AlgebraicClosure ℚ
  letI : Algebra.IsAlgebraic ℚ L := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨alpha,ha⟩ := IsAlgClosed.exists_aeval_eq_zero L F (natDegree_pos_iff_degree_pos.mp hF).ne'
  obtain ⟨beta,hb⟩ := IsAlgClosed.exists_aeval_eq_zero L G (natDegree_pos_iff_degree_pos.mp hG).ne'
  let E := IntermediateField.adjoin ℚ ({alpha,beta} : Set L)
  haveI : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin_pair
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) alpha).isIntegral
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) beta).isIntegral
  let a : E := ⟨alpha,IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let b : E := ⟨beta,IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have haE : aeval a F = 0 := by
    let i := IsScalarTower.toAlgHom ℤ E L
    apply i.injective
    calc
      i (aeval a F) = aeval (i a) F :=
        (Polynomial.aeval_algHom_apply (R:=ℤ) (F:=E →ₐ[ℤ] L) i a F).symm
      _ = 0 := ha
      _ = i 0 := (map_zero i).symm
  have hbE : aeval b G = 0 := by
    let i := IsScalarTower.toAlgHom ℤ E L
    apply i.injective
    calc
      i (aeval b G) = aeval (i b) G :=
        (Polynomial.aeval_algHom_apply (R:=ℤ) (F:=E →ₐ[ℤ] L) i b G).symm
      _ = 0 := hb
      _ = i 0 := (map_zero i).symm
  obtain ⟨theta,hgen⟩ := Field.exists_primitive_element ℚ E
  have hti : IsIntegral ℚ theta := Algebra.IsIntegral.isIntegral theta
  have hgen' : Algebra.adjoin ℚ ({theta}:Set E) = ⊤ :=
    Algebra.adjoin_eq_top_of_primitive_element hti.isAlgebraic hgen
  have repr (z : E) : ∃ P : ℚ[X], aeval theta P = z := by
    have hm : z ∈ Algebra.adjoin ℚ ({theta}:Set E) := by rw [hgen']; trivial
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at hm
  obtain ⟨A,hA⟩ := repr a
  obtain ⟨C',hC⟩ := repr b
  obtain ⟨s,M,hs,hM⟩ := normalize_rat_poly (minpoly ℚ theta)
  obtain ⟨dF,cF,UF,WF,hdF,hcF,hrelF⟩ := make_integer_relation F haE A hA M s hM
  obtain ⟨dG,cG,UG,WG,hdG,hcG,hrelG⟩ := make_integer_relation G hbE C' hC M s hM
  have hMdeg : 0 < M.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective,
      hM, Polynomial.natDegree_C_mul (by exact_mod_cast hs)]
    exact minpoly.natDegree_pos hti
  let bound := B + s.natAbs + dF.natAbs + cF.natAbs + dG.natAbs + cG.natAbs
  obtain ⟨p,t,hpB,hp,hMt⟩ := schur_nat_argument M hMdeg bound
  letI : Fact p.Prime := ⟨hp⟩
  have nonzero {z : ℤ} (hz : z ≠ 0) (hzB : z.natAbs ≤ bound) : (z:ZMod p) ≠ 0 := by
    intro hzero
    have hdiv := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hzero)
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hdiv
    omega
  have hs' := nonzero hs (by dsimp [bound]; omega)
  have hdF' := nonzero hdF (by dsimp [bound]; omega)
  have hcF' := nonzero hcF (by dsimp [bound]; omega)
  have hdG' := nonzero hdG (by dsimp [bound]; omega)
  have hcG' := nonzero hcG (by dsimp [bound]; omega)
  obtain ⟨u,hu⟩ := modular_root_of_relation F M UF WF hs' hcF' hdF' hMt hrelF
  obtain ⟨v,hv⟩ := modular_root_of_relation G M UG WG hs' hcG' hdG' hMt hrelG
  refine ⟨p,u,v,?_,hp,hu,hv⟩
  dsimp [bound] at hpB
  omega

private theorem cyclotomic_primes_for_poly (F : ℤ[X]) (hF : 0 < F.natDegree)
    (ell : ℕ) (hell : ell.Prime) (B : ℕ) :
    ∃ p v : ℕ, B < p ∧ p.Prime ∧ ell ∣ p-1 ∧ (p:ℤ) ∣ F.eval (v:ℤ) := by
  let G := cyclotomic ell ℤ
  have hG : 0 < G.natDegree := by
    change 0 < (cyclotomic ell ℤ).natDegree
    rw [natDegree_cyclotomic]
    exact Nat.totient_pos.mpr hell.pos
  obtain ⟨p,v,w,hpB,hp,hv,hw⟩ := simultaneous_modular_roots F G hF hG (max B ell)
  letI : Fact p.Prime := ⟨hp⟩
  have hellp : ell < p := (le_max_right B ell).trans_lt hpB
  have hell' : (ell:ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ ell := (ZMod.natCast_eq_zero_iff _ _).mp hz
    exact hellp.not_ge (Nat.le_of_dvd hell.pos hd)
  letI : NeZero (ell:ZMod p) := ⟨hell'⟩
  have hroot : (cyclotomic ell (ZMod p)).IsRoot (w:ZMod p) := by
    rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic_int ell (ZMod p), Polynomial.eval_map]
    simpa [G] using (ZMod.intCast_zmod_eq_zero_iff_dvd (G.eval (w:ℤ)) p).mpr hw
  have hprim : IsPrimitiveRoot (w:ZMod p) ell := Polynomial.isRoot_cyclotomic_iff.mp hroot
  refine ⟨p,v,(le_max_left B ell).trans_lt hpB,hp,?_,hv⟩
  rw [hprim.eq_orderOf]
  exact ZMod.orderOf_dvd_card_sub_one (hprim.ne_zero hell.ne_zero)

private theorem rational_progression_A400277 (P : ℚ[X]) (hP : 0 < P.natDegree)
    (hp : 0 < P.leadingCoeff) (hint : ∀ j : ℕ, ∃ z : ℤ, P.eval (j:ℚ) = (z:ℚ)) :
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ m : ℕ,
      P.eval ((a+d*k:ℕ):ℚ) = (m:ℚ) ∧ 1 < m ∧ ¬m.Prime ∧
        m.totient ^ 2 % (m+1) ≠ 4 :=
  rational_progression_of_simultaneous_roots cyclotomic_primes_for_poly P hP hp hint

theorem OMA.solution : OMA.R_oeis_a400277_R1.H2 := by
  intro P hdegree hleading hintegral
  exact rational_progression_A400277 P hdegree hleading hintegral
