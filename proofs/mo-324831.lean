import OMAStatements.S_mo_324831
import Mathlib

-- Problem: mo-324831
-- Upstream: https://mathoverflow.net/questions/324831
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_324831

theorem OMA.Aux324831.hE1 : ∀ (K : Type) [CommRing K], (cliffE1 (K := K)) = fun i j =>
    (![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 0]] : Fin 4 → Fin 4 → K) i j := by
  intro K _; funext i j; fin_cases i <;> fin_cases j <;> rfl

theorem OMA.Aux324831.hE2 : ∀ (K : Type) [CommRing K], (cliffE2 (K := K)) = fun i j =>
    (![![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, -1, 0, 0]] : Fin 4 → Fin 4 → K) i j := by
  intro K _; funext i j; fin_cases i <;> fin_cases j <;> rfl

theorem OMA.Aux324831.hF1 : ∀ (K : Type) [CommRing K], (cliffF1 (K := K)) = fun i j =>
    (![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]] : Fin 4 → Fin 4 → K) i j := by
  intro K _; funext i j; fin_cases i <;> fin_cases j <;> rfl

theorem OMA.Aux324831.hF2 : ∀ (K : Type) [CommRing K], (cliffF2 (K := K)) = fun i j =>
    (![![0, 0, 1, 0], ![0, 0, 0, -1], ![0, 0, 0, 0], ![0, 0, 0, 0]] : Fin 4 → Fin 4 → K) i j := by
  intro K _; funext i j; fin_cases i <;> fin_cases j <;> rfl

theorem OMA.Aux324831.hEB : ∀ (K : Type) [CommRing K] (A B : Mat2 K), evenBlock A B = fun i j =>
    (![![A.a, 0, 0, A.b], ![0, B.a, B.b, 0], ![0, B.c, B.d, 0], ![A.c, 0, 0, A.d]] :
      Fin 4 → Fin 4 → K) i j := by
  intro K _ A B; funext i j; fin_cases i <;> fin_cases j <;> rfl

open OMA.Aux324831

theorem OMA.Aux324831.p1 :
    (∀ (G Z M : Type) [Group G] [Group Z] [Group M]
      (ι : Z → M) (π : M → G) (s : G → M),
      (∀ z₁ z₂, ι (z₁ * z₂) = ι z₁ * ι z₂) →
      (∀ z₁ z₂, ι z₁ = ι z₂ → z₁ = z₂) →
      (∀ z m, ι z * m = m * ι z) →
      (∀ m₁ m₂, π (m₁ * m₂) = π m₁ * π m₂) →
      (∀ m, π m = 1 ↔ ∃ z, ι z = m) →
      (∀ g₁ g₂, s (g₁ * g₂) = s g₁ * s g₂) →
      (∀ g, π (s g) = g) →
      let Φ : G × Z → M := fun p => s p.1 * ι p.2
      (∀ p₁ p₂ : G × Z, Φ (p₁.1 * p₂.1, p₁.2 * p₂.2) = Φ p₁ * Φ p₂) ∧
      (∀ p₁ p₂ : G × Z, Φ p₁ = Φ p₂ → p₁ = p₂) ∧
      (∀ m : M, ∃ p : G × Z, Φ p = m) ∧
      (∀ (ν : M → Z) (detG : G → Z),
        (∀ m₁ m₂, ν (m₁ * m₂) = ν m₁ * ν m₂) →
        (∀ z, ν (ι z) = z * z) →
        (∀ g, ν (s g) = detG g) →
        ∀ p : G × Z, ν (Φ p) = 1 ↔ detG p.1 * (p.2 * p.2) = 1)) := by
  · intro G Z M _ _ _ ι π s hι hinj hc hπ hker hs hsec Φ
    have hιπ : ∀ z, π (ι z) = 1 := fun z => (hker _).mpr ⟨z, rfl⟩
    have hι1 : ι 1 = 1 := by
      have h := hι 1 1
      rw [mul_one] at h
      exact mul_left_cancel (h.symm.trans (mul_one _).symm)
    have hπ1 : π 1 = 1 := by rw [← hι1]; exact hιπ 1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨g1, z1⟩ ⟨g2, z2⟩
      show s (g1 * g2) * ι (z1 * z2) = s g1 * ι z1 * (s g2 * ι z2)
      rw [hs, hι, mul_assoc, mul_assoc]
      congr 1
      rw [← mul_assoc, ← mul_assoc, hc z1 (s g2)]
    · rintro ⟨g1, z1⟩ ⟨g2, z2⟩ h
      change s g1 * ι z1 = s g2 * ι z2 at h
      have hg := congrArg π h
      rw [hπ, hπ, hsec, hsec, hιπ, hιπ, mul_one, mul_one] at hg
      subst hg
      have hz := hinj _ _ (mul_left_cancel h)
      rw [hz]
    · intro m
      have hx : π ((s (π m))⁻¹ * m) = 1 := by
        rw [hπ]
        calc π (s (π m))⁻¹ * π m = π (s (π m))⁻¹ * π (s (π m)) := by rw [hsec]
          _ = π ((s (π m))⁻¹ * s (π m)) := (hπ _ _).symm
          _ = 1 := by rw [inv_mul_cancel, hπ1]
      obtain ⟨z, hz⟩ := (hker _).mp hx
      refine ⟨(π m, z), ?_⟩
      show s (π m) * ι z = m
      rw [hz, mul_inv_cancel_left]
    · intro ν detG hν hνι hνs p
      show ν (s p.1 * ι p.2) = 1 ↔ _
      rw [hν, hνι, hνs]
theorem OMA.Aux324831.p2a (K : Type) [CommRing K] :
      (mat4Mul (cliffE1 (K := K)) cliffE1 = mat4Zero ∧
       mat4Mul (cliffE2 (K := K)) cliffE2 = mat4Zero ∧
       mat4Mul (cliffF1 (K := K)) cliffF1 = mat4Zero ∧
       mat4Mul (cliffF2 (K := K)) cliffF2 = mat4Zero ∧
       mat4Add (mat4Mul (cliffE1 (K := K)) cliffE2) (mat4Mul cliffE2 cliffE1) = mat4Zero) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat4Mul, mat4Add, mat4Smul, mat4One, mat4Zero, hE1, hE2, hF1, hF2]

theorem OMA.Aux324831.p2a' (K : Type) [CommRing K] :
       (mat4Add (mat4Mul (cliffF1 (K := K)) cliffF2) (mat4Mul cliffF2 cliffF1) = mat4Zero ∧
       mat4Add (mat4Mul (cliffE1 (K := K)) cliffF1) (mat4Mul cliffF1 cliffE1) = mat4One ∧
       mat4Add (mat4Mul (cliffE2 (K := K)) cliffF2) (mat4Mul cliffF2 cliffE2) = mat4One ∧
       mat4Add (mat4Mul (cliffE1 (K := K)) cliffF2) (mat4Mul cliffF2 cliffE1) = mat4Zero ∧
       mat4Add (mat4Mul (cliffE2 (K := K)) cliffF1) (mat4Mul cliffF1 cliffE2) = mat4Zero) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat4Mul, mat4Add, mat4Smul, mat4One, mat4Zero, hE1, hE2, hF1, hF2]

theorem OMA.Aux324831.p2b1 (K : Type) [CommRing K] : siegelEmbed (K := K) mat2One 1 = mat4One := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat4One, siegelEmbed, hEB, mat2Det, mat2One, mat2Smul]

theorem OMA.Aux324831.p2b2 (K : Type) [CommRing K] : (∀ (g₁ g₂ : Mat2 K) (l₁ l₂ : K),
         mat4Mul (siegelEmbed g₁ l₁) (siegelEmbed g₂ l₂) =
           siegelEmbed (mat2Mul g₁ g₂) (l₁ * l₂)) := by
  intro g₁ g₂ l₁ l₂
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat4Mul, siegelEmbed, hEB, mat2Det, mat2Mul, mat2Smul] <;> ring

theorem OMA.Aux324831.p2b3 (K : Type) [CommRing K] : (∀ (g : Mat2 K) (lam : K),
         mat4Mul (siegelEmbed g lam)
           (evenRev ⟨lam, 0, 0, lam * mat2Det g⟩ (mat2Smul lam g)) =
           mat4Smul (lam * lam * mat2Det g) mat4One) := by
  intro g lam
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat4Mul, mat4Smul, mat4One, siegelEmbed, evenRev, hEB, mat2Det, mat2Adj,
      mat2Smul] <;> ring

theorem OMA.Aux324831.p2b4a (K : Type) [CommRing K] (g : Mat2 K) (lam : K) :
         mat4Mul (siegelEmbed g lam) cliffE1 =
           mat4Mul (mat4Add (mat4Smul g.a cliffE1) (mat4Smul g.c cliffE2)) (siegelEmbed g lam) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat4Mul, mat4Add, mat4Smul, siegelEmbed, hEB, mat2Det, mat2Smul,
      hE1, hE2, hF1, hF2] <;> ring

theorem OMA.Aux324831.p2b4b (K : Type) [CommRing K] (g : Mat2 K) (lam : K) :
         mat4Mul (siegelEmbed g lam) cliffE2 =
           mat4Mul (mat4Add (mat4Smul g.b cliffE1) (mat4Smul g.d cliffE2)) (siegelEmbed g lam) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat4Mul, mat4Add, mat4Smul, siegelEmbed, hEB, mat2Det, mat2Smul,
      hE1, hE2, hF1, hF2] <;> ring

theorem OMA.Aux324831.p2b4c (K : Type) [CommRing K] (g : Mat2 K) (lam : K) :
         mat4Mul (mat4Smul (mat2Det g) (siegelEmbed g lam)) cliffF1 =
           mat4Mul (mat4Add (mat4Smul g.d cliffF1) (mat4Smul (-g.b) cliffF2)) (siegelEmbed g lam) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat4Mul, mat4Add, mat4Smul, siegelEmbed, hEB, mat2Det, mat2Smul,
      hE1, hE2, hF1, hF2] <;> ring

theorem OMA.Aux324831.p2b4d (K : Type) [CommRing K] (g : Mat2 K) (lam : K) :
         mat4Mul (mat4Smul (mat2Det g) (siegelEmbed g lam)) cliffF2 =
           mat4Mul (mat4Add (mat4Smul (-g.c) cliffF1) (mat4Smul g.a cliffF2)) (siegelEmbed g lam) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat4Mul, mat4Add, mat4Smul, siegelEmbed, hEB, mat2Det, mat2Smul,
      hE1, hE2, hF1, hF2] <;> ring

theorem OMA.Aux324831.p2c (K : Type) [CommRing K] :
      (∀ (A B g h : Mat2 K) (lamInv : K),
        A.a * lamInv = 1 →
        mat4Mul (evenBlock A B) cliffE1 =
          mat4Mul (mat4Add (mat4Smul g.a cliffE1) (mat4Smul g.c cliffE2)) (evenBlock A B) →
        mat4Mul (evenBlock A B) cliffE2 =
          mat4Mul (mat4Add (mat4Smul g.b cliffE1) (mat4Smul g.d cliffE2)) (evenBlock A B) →
        mat4Mul (evenBlock A B) cliffF1 =
          mat4Mul (mat4Add (mat4Smul h.a cliffF1) (mat4Smul h.c cliffF2)) (evenBlock A B) →
        evenBlock A B = siegelEmbed g A.a ∧
        (∀ (g' : Mat2 K) (lam' : K),
          siegelEmbed g' lam' = evenBlock A B → lam' = A.a ∧ g' = g)) := by
    · rintro ⟨a1, b1, c1, d1⟩ ⟨ba, bb, bc, bd⟩ ⟨ga, gb, gc, gd⟩ ⟨ha, hb, hc', hd⟩ lamInv hl
        h1 h2 h3
      have eBa : ba = a1 * ga := by
        have e := congrFun (congrFun h1 ⟨1, by decide⟩) ⟨0, by decide⟩
        simp [mat4Mul, mat4Add, mat4Smul, hEB, hE1, hE2] at e
        first | linear_combination e | linear_combination -e
      have eBc : bc = a1 * gc := by
        have e := congrFun (congrFun h1 ⟨2, by decide⟩) ⟨0, by decide⟩
        simp [mat4Mul, mat4Add, mat4Smul, hEB, hE1, hE2] at e
        first | linear_combination e | linear_combination -e
      have eBb : bb = a1 * gb := by
        have e := congrFun (congrFun h2 ⟨1, by decide⟩) ⟨0, by decide⟩
        simp [mat4Mul, mat4Add, mat4Smul, hEB, hE1, hE2] at e
        first | linear_combination e | linear_combination -e
      have eBd : bd = a1 * gd := by
        have e := congrFun (congrFun h2 ⟨2, by decide⟩) ⟨0, by decide⟩
        simp [mat4Mul, mat4Add, mat4Smul, hEB, hE1, hE2] at e
        first | linear_combination e | linear_combination -e
      have eAc : c1 = 0 := by
        have e := congrFun (congrFun h3 ⟨3, by decide⟩) ⟨1, by decide⟩
        simp [mat4Mul, mat4Add, mat4Smul, hEB, hF1, hF2] at e
        first | exact e | linear_combination e | linear_combination -e
      have eAbga : b1 * ga = 0 := by
        have e := congrFun (congrFun h1 ⟨1, by decide⟩) ⟨3, by decide⟩
        simp [mat4Mul, mat4Add, mat4Smul, hEB, hE1, hE2] at e
        first | linear_combination e | linear_combination -e
      have eAbgc : b1 * gc = 0 := by
        have e := congrFun (congrFun h1 ⟨2, by decide⟩) ⟨3, by decide⟩
        simp [mat4Mul, mat4Add, mat4Smul, hEB, hE1, hE2] at e
        first | linear_combination e | linear_combination -e
      have eAa : a1 = ha * ba + hc' * bc := by
        have e := congrFun (congrFun h3 ⟨0, by decide⟩) ⟨1, by decide⟩
        simp [mat4Mul, mat4Add, mat4Smul, hEB, hF1, hF2] at e
        first | linear_combination e | linear_combination -e
      have eAd : d1 = ga * bd - gc * bb := by
        have e := congrFun (congrFun h1 ⟨3, by decide⟩) ⟨2, by decide⟩
        simp [mat4Mul, mat4Add, mat4Smul, hEB, hE1, hE2] at e
        first | linear_combination e | linear_combination -e
      have t1 : b1 * a1 = 0 := by
        linear_combination b1 * eAa + b1 * ha * eBa + b1 * hc' * eBc + ha * a1 * eAbga +
          hc' * a1 * eAbgc
      have eAb : b1 = 0 := by linear_combination lamInv * t1 - b1 * hl
      subst eBa eBb eBc eBd eAc eAb eAd
      refine ⟨?_, ?_⟩
      · simp only [siegelEmbed, mat2Smul, mat2Det]
        congr 2 <;> ring
      · rintro ⟨ga', gb', gc', gd'⟩ lam' H
        have e0 : lam' = a1 := by
          have e := congrFun (congrFun H ⟨0, by decide⟩) ⟨0, by decide⟩
          simp [siegelEmbed, hEB, mat2Smul] at e
          first | exact e | exact e.symm
        subst e0
        have e11 := congrFun (congrFun H ⟨1, by decide⟩) ⟨1, by decide⟩
        have e12 := congrFun (congrFun H ⟨1, by decide⟩) ⟨2, by decide⟩
        have e21 := congrFun (congrFun H ⟨2, by decide⟩) ⟨1, by decide⟩
        have e22 := congrFun (congrFun H ⟨2, by decide⟩) ⟨2, by decide⟩
        simp [siegelEmbed, hEB, mat2Smul] at e11 e12 e21 e22
        refine ⟨rfl, ?_⟩
        simp only [Mat2.mk.injEq]
        simp only at hl
        refine ⟨?_, ?_, ?_, ?_⟩
        · first | linear_combination lamInv * e11 - (ga' - ga) * hl | linear_combination -lamInv * e11 - (ga' - ga) * hl
        · first | linear_combination lamInv * e12 - (gb' - gb) * hl | linear_combination -lamInv * e12 - (gb' - gb) * hl
        · first | linear_combination lamInv * e21 - (gc' - gc) * hl | linear_combination -lamInv * e21 - (gc' - gc) * hl
        · first | linear_combination lamInv * e22 - (gd' - gd) * hl | linear_combination -lamInv * e22 - (gd' - gd) * hl
theorem OMA.Aux324831.p2d : (∀ (p q : Int), q ≠ 0 → 2 * (p * p) ≠ q * q) := by
  · intro p q hq h
    have hp : p ≠ 0 := by
      rintro rfl
      have : q * q = 0 := by rw [← h]; ring
      exact hq (mul_self_eq_zero.mp this)
    have h' : (2:ℝ) * ((p:ℝ) * p) = (q:ℝ) * q := by exact_mod_cast h
    have key : Real.sqrt 2 = |(q:ℝ) / p| := by
      rw [← Real.sqrt_sq_eq_abs]
      congr 1
      rw [div_pow, eq_div_iff (pow_ne_zero 2 (Int.cast_ne_zero.mpr hp))]
      nlinarith [h']
    exact irrational_sqrt_two ⟨|(q:ℚ) / p|, by rw [key]; simp⟩
theorem OMA.Aux324831.p3 : (∀ (K : Type) [CommRing K], (1 : K) ≠ 0 →
      ∀ (A B Ainv Binv : Mat2 K),
        mat4Mul (evenBlock A B) (evenBlock Ainv Binv) = mat4One →
        ¬ ∃ (c : K),
          mat4Mul (mat4Mul (evenBlock A B) (mat4Mul cliffE1 cliffE2)) (evenBlock Ainv Binv) =
            mat4Smul c (mat4Mul cliffE1 cliffF2) ∧ c ≠ 0) := by
  · intro K _ _ A B Ainv Binv _ ⟨c, hc, hc0⟩
    have e := congrFun (congrFun hc ⟨1, by decide⟩) ⟨2, by decide⟩
    simp [mat4Mul, mat4Smul, hEB, hE1, hE2, hF2] at e
    exact hc0 (by first | exact e | exact e.symm)
theorem OMA.Aux324831.p4 : (∀ (K : Type) [CommRing K] (n : Nat),
      (∀ (t₁ t₂ : Fin n → K) (l₁ l₂ : K) (s : Fin n → Bool),
        torusEmbed n t₁ l₁ s * torusEmbed n t₂ l₂ s =
          torusEmbed n (fun i => t₁ i * t₂ i) (l₁ * l₂) s) ∧
      (∀ (t : Fin n → K) (lam : K) (s : Fin n → Bool),
        torusEmbed n t lam s * torusEmbed n t lam (fun i => !s i) =
          lam * lam * prodAll n t) ∧
      (∀ (t₁ t₂ : Fin n → K) (l₁ l₂ l₁Inv : K),
        l₁ * l₁Inv = 1 →
        torusEmbed n t₁ l₁ = torusEmbed n t₂ l₂ →
        l₁ = l₂ ∧ t₁ = t₂)) := by
  · intro K _ n
    have hps : ∀ (m : ℕ) (t : Fin m → K) (s : Fin m → Bool),
        prodSelected m t s = ∏ i, if s i then t i else 1 := by
      intro m
      induction m with
      | zero => intro t s; simp [prodSelected]
      | succ m ih => intro t s; rw [prodSelected, ih, Fin.prod_univ_castSucc]; rfl
    have hpa : ∀ (m : ℕ) (t : Fin m → K), prodAll m t = ∏ i, t i := by
      intro m
      induction m with
      | zero => intro t; simp [prodAll]
      | succ m ih => intro t; rw [prodAll, ih, Fin.prod_univ_castSucc]; rfl
    refine ⟨?_, ?_, ?_⟩
    · intro t₁ t₂ l₁ l₂ s
      have key : prodSelected n (fun i => t₁ i * t₂ i) s =
          prodSelected n t₁ s * prodSelected n t₂ s := by
        rw [hps, hps, hps, ← Finset.prod_mul_distrib]
        congr 1
        funext i
        split <;> simp
      simp only [torusEmbed]
      rw [key]
      ring
    · intro t lam s
      have key : prodSelected n t s * prodSelected n t (fun i => !s i) = prodAll n t := by
        rw [hps, hps, hpa, ← Finset.prod_mul_distrib]
        congr 1
        funext i
        cases s i <;> simp
      simp only [torusEmbed]
      linear_combination lam * lam * key
    · intro t₁ t₂ l₁ l₂ l₁Inv hl h
      have hp0 : ∀ t : Fin n → K, prodSelected n t (fun _ => false) = 1 := by
        intro t; rw [hps]; simp
      have el : l₁ = l₂ := by
        have e := congrFun h (fun _ => false)
        simp only [torusEmbed, hp0, mul_one] at e
        exact e
      refine ⟨el, ?_⟩
      funext i
      have hpi : ∀ t : Fin n → K, prodSelected n t (fun j => decide (j = i)) = t i := by
        intro t; rw [hps]; simp
      have e := congrFun h (fun j => decide (j = i))
      simp only [torusEmbed, hpi] at e
      linear_combination l₁Inv * e - (t₁ i - t₂ i) * hl - l₁Inv * t₂ i * el

theorem OMA.solution : type_of% @OMA.S_mo_324831.main :=
  ⟨p1, fun K _ => ⟨⟨(p2a K).1, (p2a K).2.1, (p2a K).2.2.1, (p2a K).2.2.2.1, (p2a K).2.2.2.2,
      (p2a' K).1, (p2a' K).2.1, (p2a' K).2.2.1, (p2a' K).2.2.2.1, (p2a' K).2.2.2.2⟩,
    ⟨p2b1 K, p2b2 K, p2b3 K, fun g lam => ⟨p2b4a K g lam, p2b4b K g lam, p2b4c K g lam,
      p2b4d K g lam⟩⟩, p2c K⟩, p2d, p3, p4⟩
