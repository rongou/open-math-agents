import OMAStatements.S_mo_487515

open OMA.S_mo_487515

namespace OMA.Mo487515

abbrev R := MvPolynomial (Fin 2) ℚ
abbrev K := FractionRing R
noncomputable abbrev j := algebraMap R K
noncomputable abbrev x : R := MvPolynomial.X 0
noncomputable abbrev y : R := MvPolynomial.X 1

lemma curve_eq : curve11a3 = y ^ 2 + y - x ^ 3 + x ^ 2 := rfl

lemma regular_iff (P : R) (z : K) :
    IsRegularAtCurve P z ↔ ∃ a b : R, ¬ P ∣ b ∧ z = j a / j b := Iff.rfl

noncomputable def atPoint (u w : ℚ) : R →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval (![u,w] : Fin 2 → ℚ)

lemma curve_at_zero : atPoint 0 0 curve11a3 = 0 := by
  norm_num [curve_eq, atPoint, MvPolynomial.aeval_X]

lemma curve_at_neg_one : atPoint 0 (-1) curve11a3 = 0 := by
  norm_num [curve_eq, atPoint, MvPolynomial.aeval_X]

lemma not_dvd_at (g : R →ₐ[ℚ] ℚ) (hg : g curve11a3 = 0) {p : R}
    (hp : g p ≠ 0) : ¬ curve11a3 ∣ p := by
  rintro ⟨q,rfl⟩
  exact hp (by rw [map_mul, hg, zero_mul])

lemma regular_fraction {p q : R} (hq : ¬ curve11a3 ∣ q) :
    IsRegularAtCurve curve11a3 (j p / j q) :=
  (regular_iff _ _).mpr ⟨p,q,hq,rfl⟩

lemma regular_poly (p : R) : IsRegularAtCurve curve11a3 (j p) := by
  have hn : ¬ curve11a3 ∣ (1 : R) :=
    not_dvd_at (atPoint 0 0) curve_at_zero (by simp)
  simpa using regular_fraction (p := p) hn

lemma regular_zero : IsRegularAtCurve curve11a3 0 := by
  simpa using regular_poly 0

lemma regular_one : IsRegularAtCurve curve11a3 1 := by
  simpa using regular_poly 1

def step {F : Type*} [CommRing F] (v : F × F × F) : F × F × F :=
  (v.1 * v.2.2, -v.1 * (v.2.1 + v.2.2), v.2.2 * (v.1 + v.2.1))

def orbit {F : Type*} [CommRing F] (a b c : F) (i : Fin 5) : F × F × F :=
  ![(a, b, c), (a*c, -a*(b+c), c*(a+b)),
    (c*(a+b), b*(a-c), -b*(a+b)),
    (-c*(a+b), c*(b+c), -a*(b+c)),
    (a*(a+b), (a+b)*(c-a), -a*(c-a))] i

def scale {F : Type*} [CommRing F] (k : F) (v : F × F × F) : F × F × F :=
  (k*v.1, k*v.2.1, k*v.2.2)

lemma core {F : Type*} [CommRing F] (a b c : F) (i : Fin 5) :
    step (orbit a b c i) =
      scale (![1, a*c, b*(a+b), c*(b+c), -a*(a+b)*(c-a)] i)
        (orbit a b c (i+1)) := by
  fin_cases i <;> apply Prod.ext <;> try apply Prod.ext
  all_goals simp [step, orbit, scale, Fin.reduceAdd] <;> ring

noncomputable abbrev a : R := 1 - x
noncomputable abbrev b : R := x + y
noncomputable abbrev c : R := -y

noncomputable abbrev v (i : Fin 5) := orbit a b c i
def total {S : Type*} [Add S] (p : S × S × S) := p.1 + p.2.1 + p.2.2
def numX {S : Type*} [Add S] (p : S × S × S) := p.2.1 + p.2.2

noncomputable abbrev den (i : Fin 5) := total (v i)
noncomputable abbrev nx (i : Fin 5) := numX (v i)
noncomputable abbrev ny (i : Fin 5) := -(v i).2.2
noncomputable abbrev factor (i : Fin 5) :=
  (![1, a*c, b*(a+b), c*(b+c), -a*(a+b)*(c-a)] : Fin 5 → R) i

lemma den_ne (i : Fin 5) : j (den i) ≠ 0 := by
  intro h
  have hz : den i = 0 := (IsFractionRing.injective R K) (h.trans (map_zero j).symm)
  have he := congrArg (atPoint 2 3) hz
  fin_cases i <;>
    norm_num [total, orbit, atPoint, MvPolynomial.aeval_X] at he

lemma factor_ne (i : Fin 5) : j (factor i) ≠ 0 := by
  intro h
  have hz : factor i = 0 := (IsFractionRing.injective R K) (h.trans (map_zero j).symm)
  have he := congrArg (atPoint 2 3) hz
  fin_cases i <;>
    norm_num [atPoint, MvPolynomial.aeval_X] at he

noncomputable def coord (i : Fin 5) : Fin 2 → K :=
  ![j (nx i) / j (den i), j (ny i) / j (den i)]

lemma coord_zero (k : Fin 2) : coord 0 k = j (MvPolynomial.X k) := by
  have hd : den 0 = 1 := by change (1-x)+(x+y)+(-y)=1; ring
  have hx : nx 0 = x := by change x+y+(-y)=x; ring
  have hy : ny 0 = y := neg_neg y
  fin_cases k <;> simp [coord, hd, hx, hy]

lemma on_triangle (i : Fin 5) (g : R →ₐ[ℚ] K)
    (hg : ∀ k, g (MvPolynomial.X k) = coord i k) :
    g a = j (v i).1 / j (den i) ∧
    g b = j (v i).2.1 / j (den i) ∧
    g c = j (v i).2.2 / j (den i) := by
  have h0 := hg 0
  have h1 := hg 1
  change g x = j (nx i) / j (den i) at h0
  change g y = j (ny i) / j (den i) at h1
  refine ⟨?_, ?_, ?_⟩
  · change g (1-x) = _
    rw [map_sub, map_one, h0]
    field_simp [den_ne i]
    simp only [total, numX, map_add]
    ring
  · change g (x+y) = _
    rw [map_add, h0, h1]
    simp only [numX, map_add, map_neg]
    ring
  · change g (-y) = _
    rw [map_neg, h1, map_neg, neg_div, neg_neg]

lemma next_values (i : Fin 5) (g : R →ₐ[ℚ] K)
    (hg : ∀ k, g (MvPolynomial.X k) = coord i k) :
    g (den 1) ≠ 0 ∧
    g (nx 1) / g (den 1) = coord (i+1) 0 ∧
    g (ny 1) / g (den 1) = coord (i+1) 1 := by
  obtain ⟨ha,hb,hc⟩ := on_triangle i g hg
  have hh := core a b c i
  have hA := congrArg (fun w : R × R × R => j w.1) hh
  have hB := congrArg (fun w : R × R × R => j w.2.1) hh
  have hC := congrArg (fun w : R × R × R => j w.2.2) hh
  dsimp only [step, scale] at hA hB hC
  change j ((v i).1*(v i).2.2) = j (factor i * (v (i+1)).1) at hA
  change j (-(v i).1*((v i).2.1+(v i).2.2)) = j (factor i * (v (i+1)).2.1) at hB
  change j ((v i).2.2*((v i).1+(v i).2.1)) = j (factor i * (v (i+1)).2.2) at hC
  have hA' : g (a*c) = j (factor i * (v (i+1)).1) / j (den i)^2 := by
    rw [← hA]
    simp only [map_mul, ha, hc]
    ring
  have hB' : g (-a*(b+c)) = j (factor i * (v (i+1)).2.1) / j (den i)^2 := by
    rw [← hB]
    simp only [map_mul, map_neg, map_add, ha, hb, hc]
    ring
  have hC' : g (c*(a+b)) = j (factor i * (v (i+1)).2.2) / j (den i)^2 := by
    rw [← hC]
    simp only [map_mul, map_add, ha, hb, hc]
    ring
  let m := j (factor i) / j (den i)^2
  have hm : m ≠ 0 := div_ne_zero (factor_ne i) (pow_ne_zero _ (den_ne i))
  have hd : g (den 1) = m * j (den (i+1)) := by
    change g (a*c + -a*(b+c) + c*(a+b)) = _
    simp only [map_add g, hA', hB', hC']
    simp only [m, total, map_add, map_mul]
    ring
  refine ⟨hd ▸ ?_, ?_, ?_⟩
  · exact mul_ne_zero hm (den_ne _)
  · change g (-a*(b+c)+c*(a+b)) / g (den 1) = j (nx (i+1)) / j (den (i+1))
    have hn : g (-a*(b+c)+c*(a+b)) = m * j (nx (i+1)) := by
      simp only [map_add g, hB', hC']
      simp only [m, numX, map_add, map_mul]
      ring
    rw [hn, hd]
    exact mul_div_mul_left _ _ hm
  · change g (-(c*(a+b))) / g (den 1) = j (ny (i+1)) / j (den (i+1))
    have hn : g (-(c*(a+b))) = m * j (ny (i+1)) := by
      simp only [map_neg, hC', m, map_mul]
      ring
    rw [hn, hd]
    exact mul_div_mul_left _ _ hm

noncomputable def ev (i : Fin 5) : R →ₐ[ℚ] K := MvPolynomial.aeval (coord i)

lemma clear_eval (e g : R →ₐ[ℚ] K) (d : R) (n : Fin 2 → R)
    (he : ∀ k, e (MvPolynomial.X k) * j d = j (n k))
    (hg : ∀ k, j (MvPolynomial.X k) * g d = g (n k)) (p : R) :
    ∃ q : R, ∃ t : ℕ, e p * j d ^ t = j q ∧ j p * g d ^ t = g q := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨MvPolynomial.C r, 0, ?_, ?_⟩
    · rw [pow_zero, mul_one, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply ℚ R K]
    · rw [pow_zero, mul_one, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply ℚ R K]
  | add p p' hp hp' =>
    obtain ⟨q,t,hq,hgq⟩ := hp
    obtain ⟨q',t',hq',hgq'⟩ := hp'
    refine ⟨q * d^t' + q' * d^t, t+t', ?_, ?_⟩
    · simp only [map_add, map_mul, map_pow, ← hq, ← hq', pow_add]
      ring
    · simp only [map_add, map_mul, map_pow, ← hgq, ← hgq', pow_add]
      ring
  | mul_X p k hp =>
    obtain ⟨q,t,hq,hgq⟩ := hp
    refine ⟨q * n k, t+1, ?_, ?_⟩
    · simp only [map_mul, ← hq, ← he, pow_succ]
      ring
    · simp only [map_mul, ← hgq, ← hg, pow_succ]
      ring

lemma ev_inj : Function.Injective (ev 1) := by
  let n : Fin 2 → R := ![nx 1, ny 1]
  obtain ⟨hd,hx,hy⟩ := next_values 4 (ev 4) (by intro k; simp [ev])
  have he (k : Fin 2) : ev 1 (MvPolynomial.X k) * j (den 1) = j (n k) := by
    fin_cases k <;> simp [ev, coord, n] <;> exact div_mul_cancel₀ _ (den_ne 1)
  have hg (k : Fin 2) : j (MvPolynomial.X k) * ev 4 (den 1) = ev 4 (n k) := by
    have hz : (4 : Fin 5) + 1 = 0 := by decide
    rw [hz, coord_zero] at hx hy
    fin_cases k
    · exact ((div_eq_iff hd).mp hx).symm
    · exact ((div_eq_iff hd).mp hy).symm
  intro p q hpq
  have hp : ev 1 (p-q) = 0 := by simp [hpq]
  obtain ⟨w,t,hw,hw'⟩ := clear_eval (ev 1) (ev 4) (den 1) n he hg (p-q)
  have hzero : w = 0 := (IsFractionRing.injective R K) (by rw [← hw, hp, zero_mul, map_zero])
  rw [hzero, map_zero] at hw'
  have hj := (mul_eq_zero.mp hw').resolve_right (pow_ne_zero t hd)
  exact sub_eq_zero.mp ((IsFractionRing.injective R K) (hj.trans (map_zero j).symm))

noncomputable def F : K →ₐ[ℚ] K := IsFractionRing.liftAlgHom ev_inj

lemma F_on (p : R) : F (j p) = ev 1 p := by
  rw [F, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

noncomputable def iter : ℕ → K →ₐ[ℚ] K
  | 0 => AlgHom.id ℚ K
  | n+1 => (iter n).comp F

lemma iter_on (n : ℕ) (k : Fin 2) :
    iter n (j (MvPolynomial.X k)) = coord (Fin.ofNat 5 n) k := by
  induction n generalizing k with
  | zero => exact (coord_zero k).symm
  | succ n ih =>
    let g : R →ₐ[ℚ] K := (iter n).comp (Algebra.algHom ℚ R K)
    have hg (l : Fin 2) : g (MvPolynomial.X l) = coord (Fin.ofNat 5 n) l := by
      exact ih l
    obtain ⟨_, hx, hy⟩ := next_values (Fin.ofNat 5 n) g hg
    have hs : Fin.ofNat 5 (n+1) = Fin.ofNat 5 n + 1 := by
      apply Fin.ext
      change (n+1)%5 = (n%5+1)%5
      omega
    rw [hs]
    change iter n (F (j (MvPolynomial.X k))) = _
    rw [F_on]
    simp only [ev, MvPolynomial.aeval_X]
    fin_cases k
    · change iter n (j (nx 1) / j (den 1)) = _
      rw [map_div₀]
      exact hx
    · change iter n (j (ny 1) / j (den 1)) = _
      rw [map_div₀]
      exact hy

lemma iter_five : iter 5 = AlgHom.id ℚ K := by
  apply IsLocalization.algHom_ext (nonZeroDivisors R)
  apply MvPolynomial.algHom_ext
  intro k
  change iter 5 (j (MvPolynomial.X k)) = j (MvPolynomial.X k)
  rw [iter_on]
  exact coord_zero k

noncomputable def f : K ≃ₐ[ℚ] K :=
  AlgEquiv.ofBijective F ⟨F.injective, fun z => ⟨iter 4 z, by
    change iter 5 z = z
    rw [iter_five]
    rfl⟩⟩

lemma f_five : f ^ 5 = 1 := by
  ext z
  change iter 5 z = z
  rw [iter_five]
  rfl

lemma f_on (p : R) : f (j p) = ev 1 p := F_on p

lemma f_inv_on (k : Fin 2) : f.symm (j (MvPolynomial.X k)) = coord 4 k := by
  change f.symm (j (MvPolynomial.X k)) = coord (Fin.ofNat 5 4) k
  rw [← iter_on 4 k]
  apply f.injective
  rw [f.apply_symm_apply]
  change j (MvPolynomial.X k) = iter 5 (j (MvPolynomial.X k))
  rw [iter_five]
  rfl

noncomputable def asPoly : R ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
  (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).trans
    (MvPolynomial.finSuccEquiv ℚ 1)

lemma asPoly_x : asPoly x = Polynomial.C (MvPolynomial.X 0) := by
  change MvPolynomial.finSuccEquiv ℚ 1
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 0)) = _
  rw [MvPolynomial.rename_X, Equiv.swap_apply_left]
  have hs : (1 : Fin 2) = Fin.succ (0 : Fin 1) := rfl
  rw [hs, MvPolynomial.finSuccEquiv_X_succ]

lemma asPoly_y : asPoly y = Polynomial.X := by
  change MvPolynomial.finSuccEquiv ℚ 1
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 1)) = _
  rw [MvPolynomial.rename_X, Equiv.swap_apply_right]
  exact MvPolynomial.finSuccEquiv_X_zero

lemma curve_prime : Prime curve11a3 := by
  apply Irreducible.prime
  apply (MulEquiv.irreducible_iff asPoly.toRingEquiv).mp
  let z : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0
  have hp : asPoly curve11a3 =
      Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (-z ^ 3 + z ^ 2) := by
    rw [curve_eq, map_add, map_sub, map_add, map_pow, map_pow, map_pow, asPoly_x, asPoly_y]
    simp only [map_add, map_neg, map_pow, z]
    ring
  change Irreducible (asPoly curve11a3)
  rw [hp]
  let w : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] ℚ := MvPolynomial.aeval (fun _ => -1)
  apply Polynomial.Monic.irreducible_of_irreducible_map w.toRingHom
  · monicity!
  · have hq : Polynomial.map w.toRingHom
        (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (-z ^ 3 + z ^ 2)) =
        Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (2 : ℚ) := by
      simp [w, z]
      norm_num
      exact (map_ofNat Polynomial.C 2).symm
    rw [hq]
    have hn : (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (2 : ℚ)).natDegree = 2 := by
      compute_degree!
    apply (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
      (by omega : 2 ≤ _) (by omega : _ ≤ 3)).mpr
    apply Multiset.eq_zero_of_forall_notMem
    intro u hu
    have hu' := (Polynomial.mem_roots (by
      intro hz
      simp [hz] at hn)).mp hu
    have hh : u^2 + u + 2 = 0 := by
      simpa [Polynomial.IsRoot] using hu'
    nlinarith [sq_nonneg (u + 1/2)]

lemma den_forward : ¬ curve11a3 ∣ den 1 := by
  apply not_dvd_at (atPoint 0 (-1)) curve_at_neg_one
  norm_num [total, orbit, atPoint, MvPolynomial.aeval_X]

lemma den_inverse : ¬ curve11a3 ∣ den 4 := by
  apply not_dvd_at (atPoint 0 0) curve_at_zero
  change atPoint 0 0 (a*(a+b) + (a+b)*(c-a) + -a*(c-a)) ≠ 0
  norm_num [atPoint, MvPolynomial.aeval_X]

lemma coord_regular (i : Fin 5) (k : Fin 2) (hi : ¬ curve11a3 ∣ den i) :
    IsRegularAtCurve curve11a3 (coord i k) := by
  fin_cases k
  · exact regular_fraction (p := nx i) hi
  · exact regular_fraction (p := ny i) hi

lemma f_y : f (j y) = j (ny 1) / j (den 1) := by
  rw [f_on]
  change MvPolynomial.aeval (coord 1) (MvPolynomial.X 1) = _
  rw [MvPolynomial.aeval_X]
  rfl

noncomputable abbrev multiplier : R := a*b*y

lemma multiplier_identity :
    ny 1 ^ 2 * den 1 + ny 1 * den 1 ^ 2 - nx 1 ^ 3 + nx 1 ^ 2 * den 1 =
      multiplier * curve11a3 := by
  simp [curve_eq, total, numX, orbit]
  ring

lemma stable :
    ∃ p q : R, ¬ curve11a3 ∣ p ∧ ¬ curve11a3 ∣ q ∧
      f (j curve11a3) = (j p / j q) * j curve11a3 := by
  refine ⟨multiplier, den 1 ^ 3, ?_, ?_, ?_⟩
  · apply not_dvd_at (atPoint 0 (-1)) curve_at_neg_one
    norm_num [atPoint, MvPolynomial.aeval_X]
  · apply not_dvd_at (atPoint 0 (-1)) curve_at_neg_one
    norm_num [total, orbit, atPoint, MvPolynomial.aeval_X]
  · have h := congrArg (fun p : R => j p) multiplier_identity
    simp only [map_add, map_sub, map_mul, map_pow] at h
    conv_lhs => rw [curve_eq]
    rw [f_on]
    simp only [map_add, map_sub, map_pow, ev, MvPolynomial.aeval_X]
    change (j (ny 1) / j (den 1)) ^ 2 + j (ny 1) / j (den 1) -
      (j (nx 1) / j (den 1)) ^ 3 + (j (nx 1) / j (den 1)) ^ 2 = _
    calc
      _ = (j (ny 1)^2*j (den 1) + j (ny 1)*j (den 1)^2 -
          j (nx 1)^3 + j (nx 1)^2*j (den 1)) / j (den 1)^3 := by
        field_simp [den_ne 1]
      _ = _ := by rw [h]; simp only [map_mul, map_sub, map_add]; ring

lemma moves :
    ¬ (∃ p q : R, ¬ curve11a3 ∣ q ∧
      f (j y) - j y = (j p / j q) * j curve11a3) := by
  rintro ⟨p,q,hq,h⟩
  have hd : ¬ curve11a3 ∣ ny 1 - y * den 1 := by
    apply not_dvd_at (atPoint 0 (-1)) curve_at_neg_one
    norm_num [total, orbit, atPoint, MvPolynomial.aeval_X]
  have hqj : j q ≠ 0 := by
    intro hz
    have hz' : q = 0 := (IsFractionRing.injective R K) (hz.trans (map_zero j).symm)
    exact hq (hz' ▸ dvd_zero _)
  rw [f_y] at h
  have he : (ny 1 - y * den 1) * q = p * curve11a3 * den 1 := by
    apply IsFractionRing.injective R K
    simp only [map_mul, map_sub]
    calc
      _ = (j (ny 1) / j (den 1) - j y) * (j (den 1) * j q) := by
        field_simp [den_ne 1]
      _ = _ := by rw [h]; field_simp [hqj]
  apply hq
  have hh : curve11a3 ∣ (ny 1 - y * den 1) * q := by
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact (curve_prime.dvd_mul.mp hh).resolve_left hd

lemma f_order : orderOf f = 5 := by
  have hp : Nat.Prime 5 := by decide
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one f_five) with h | h
  · have hf : f = 1 := orderOf_eq_one_iff.mp h
    exfalso
    apply moves
    refine ⟨0, den 1, den_forward, ?_⟩
    simp [hf]
  · exact h

end OMA.Mo487515

open OMA.Mo487515

theorem OMA.solution : type_of% @OMA.S_mo_487515.main := by
  refine ⟨f, f_order, ?_, ?_, stable, moves⟩
  · intro k
    rw [f_on]
    simpa [ev] using coord_regular 1 k den_forward
  · intro k
    rw [f_inv_on]
    exact coord_regular 4 k den_inverse
