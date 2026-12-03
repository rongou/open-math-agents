import OMAStatements.S_oeis_a328418
import Mathlib

/-!
The counting conjecture follows from Dirichlet's theorem and the Maynard–Tao theorem for
admissible linear forms. The construction uses a progression that keeps the two half-orders
coprime and avoids a fixed prime divisor for every form.

The Maynard–Tao statement used here is the form quoted in Banks, Freiberg, and
Turnage-Butterbaugh, *Consecutive primes in tuples*, Acta Arith. 167 (2015), §1,
DOI 10.4064/aa167-3-4. Its positive slopes, pairwise nonzero determinants, and
nonexistence of a fixed prime divisor are the three conditions in H2.
-/

namespace OMA.R_oeis_a328418_R1

/-- The residue −1 case of Dirichlet's theorem, with modulus twice the input. -/
def H1 : Prop :=
  ∀ g : ℕ, 0 < g → ∃ x : ℕ, 0 < x ∧ (2 * (g * x) - 1).Prime

/-- The Maynard–Tao theorem for nonproportional admissible integral linear forms. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ (u v : Fin k → ℕ),
    (∀ i, 0 < u i) →
    (∀ i j, i ≠ j → u i * v j ≠ u j * v i) →
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, ∀ i, ¬ p ∣ u i * x + v i) →
    ∀ L : ℕ, ∃ x ≥ L, ∃ s : Finset (Fin k), m ≤ s.card ∧
      ∀ i ∈ s, (u i * x + v i).Prime

theorem primeUnits {a : ℕ} (hp : (2 * a + 1).Prime) :
    Nonempty ((ZMod (2 * a + 1))ˣ ≃* Multiplicative (ZMod (2 * a))) := by
  have hc : Nat.card (ZMod (2 * a + 1))ˣ = 2 * a := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    omega
  let e := (zmodCyclicMulEquiv (ZMod.isCyclic_units_prime hp)).symm
  exact ⟨Eq.mp (congrArg (fun d => (ZMod (2 * a + 1))ˣ ≃*
    Multiplicative (ZMod d)) hc) e⟩

theorem unitGroup {a b : ℕ} (hp : (2 * a + 1).Prime) (hq : (2 * b + 1).Prime)
    (hne : 2 * a + 1 ≠ 2 * b + 1) (ha : Odd a) (hab : a.Coprime b) :
    Nonempty ((ZMod ((2 * a + 1) * (2 * b + 1)))ˣ ≃*
      Multiplicative (ZMod 2 × ZMod (2 * (a * b)))) := by
  obtain ⟨eP⟩ := primeUnits hp
  obtain ⟨eQ⟩ := primeUnits hq
  have hpq : (2 * a + 1).Coprime (2 * b + 1) :=
    (hp.coprime_iff_not_dvd).mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  let eUnits := (Units.mapEquiv (ZMod.chineseRemainder hpq).toMulEquiv).trans
    (MulEquiv.prodUnits.trans (MulEquiv.prodCongr eP eQ))
  have hs : a * (2 * b) = 2 * (a * b) := by ring
  let eAdd : ZMod (2 * a) × ZMod (2 * b) ≃+ ZMod 2 × ZMod (a * (2 * b)) :=
    (AddEquiv.prodCongr (ZMod.chineseRemainder ha.coprime_two_left).toAddEquiv (AddEquiv.refl _)).trans
      (AddEquiv.prodAssoc.trans
        (AddEquiv.prodCongr (AddEquiv.refl _)
          (ZMod.chineseRemainder (ha.coprime_two_right.mul_right hab)).symm.toAddEquiv))
  let eMul := AddEquiv.toMultiplicative eAdd
  apply Nonempty.intro
  rw [← hs]
  exact eUnits.trans eMul

theorem dvd_totient_factorial {m : ℕ} (hm : m ≠ 0) : m ∣ (2 * m.totient).factorial := by
  rw [← Nat.factorization_le_iff_dvd hm (Nat.factorial_ne_zero _)]
  intro p
  by_cases hp : p.Prime
  · apply (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp
    apply Nat.dvd_factorial (pow_pos hp.pos _)
    have hdvd : p ^ m.factorization p ∣ m := (hp.pow_dvd_iff_le_factorization hm).mpr le_rfl
    have htot := Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm))
      (Nat.totient_dvd_of_dvd hdvd)
    generalize m.factorization p = e at *
    cases e with
    | zero =>
      simp only [pow_zero]
      have := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm)
      omega
    | succ e =>
      rw [Nat.totient_prime_pow_succ hp, pow_succ] at *
      exact le_trans
        (by simpa [mul_assoc, mul_left_comm, mul_comm] using
          Nat.mul_le_mul_left (p ^ e) (show p ≤ 2 * (p - 1) by have := hp.two_le; omega))
        (Nat.mul_le_mul_left 2 htot)
  · rw [Nat.factorization_eq_zero_of_not_prime m hp]
    exact Nat.zero_le _

theorem finiteSolutions {n : ℕ} (hn : 0 < n) :
    {m : ℕ | Nonempty ((ZMod m)ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 * n)))}.Finite := by
  classical
  have hnOne : 1 ≤ n := hn
  apply (Set.finite_Iic (4 * n * 2).factorial).subset
  rintro m ⟨e⟩
  have hcard := Nat.card_congr e.toEquiv
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod] at hcard
  have hm : m ≠ 0 := by
    intro h
    subst m
    change Nat.card ℤˣ = 2 * (2 * n) at hcard
    rw [Nat.card_eq_fintype_card, Fintype.card_units_int] at hcard
    omega
  let _ : NeZero m := ⟨hm⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hcard
  have hd := dvd_totient_factorial hm
  rw [hcard] at hd
  have hEq : 2 * (2 * (2 * n)) = 4 * n * 2 := by omega
  rw [hEq] at hd
  exact Nat.le_of_dvd (Nat.factorial_pos _) hd



theorem pair_count {n k : ℕ} (hn : 0 < n) (s : Finset (Fin k)) (a b : Fin k → ℕ)
    (haInj : Function.Injective a)
    (ha : ∀ i ∈ s, Odd (a i) ∧ (2 * a i + 1).Prime)
    (hb : ∀ i ∈ s, (2 * b i + 1).Prime ∧ (a i).Coprime (b i) ∧ a i * b i = n)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, a i < b j) :
    s.card ≤ {m : ℕ | Nonempty ((ZMod m)ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 * n)))}.ncard := by
  let f (i : Fin k) := (2 * a i + 1) * (2 * b i + 1)
  have hi : Set.InjOn f (↑s : Set (Fin k)) := by
    intro i hsi j hsj he
    have hdi : 2 * a i + 1 ∣ f j := he ▸ (dvd_mul_right (2 * a i + 1) _)
    rcases ((ha i hsi).2.dvd_mul).mp hdi with h | h
    · apply haInj
      have := (Nat.prime_dvd_prime_iff_eq (ha i hsi).2 (ha j hsj).2).mp h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq (ha i hsi).2 (hb j hsj).1).mp h
      have := hsep i hsi j hsj
      omega
  rw [← Finset.card_image_iff.mpr hi, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (finiteSolutions hn)
  intro m hm
  obtain ⟨i, hsi, rfl⟩ := Finset.mem_image.mp hm
  have hh := hsep i hsi i hsi
  change Nonempty ((ZMod (f i))ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 * n)))
  rw [← (hb i hsi).2.2]
  exact unitGroup (ha i hsi).2 (hb i hsi).1 (by omega) (ha i hsi).1 (hb i hsi).2.1

theorem from_prime_tuple {k m : ℕ}
    (a : Fin k → ℕ) (haI : Function.Injective a) (haO : ∀ i, Odd (a i))
    (haP : ∀ i, (2 * a i + 1).Prime)
    (haC : Pairwise (fun i j => (a i).Coprime (a j)))
    (hM : ∀ (u v : Fin k → ℕ),
      (∀ i, 0 < u i) →
      (∀ i j, i ≠ j → u i * v j ≠ u j * v i) →
      (∀ p : ℕ, p.Prime → ∃ x : ℕ, ∀ i, ¬ p ∣ u i * x + v i) →
      ∀ L : ℕ, ∃ x ≥ L, ∃ s : Finset (Fin k), m ≤ s.card ∧
        ∀ i ∈ s, (u i * x + v i).Prime) :
    ∃ n : ℕ, 0 < n ∧ m ≤
      {z : ℕ | Nonempty ((ZMod z)ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 * n)))}.ncard := by
  classical
  let P : ℕ := ∏ i, a i
  let C (i : Fin k) : ℕ := ∏ j ∈ (Finset.univ.erase i), a j
  have ha0 (i) : 0 < a i := (haO i).pos
  have hP : 0 < P := Finset.prod_pos fun i _ => ha0 i
  have hC (i) : 0 < C i := Finset.prod_pos fun j _ => ha0 j
  have hSplit (i) : C i * a i = P := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hCopr (i) : (a i).Coprime (C i) := Nat.Coprime.prod_right fun j hj =>
    haC (Finset.mem_erase.mp hj).1.symm
  have hCInj : Function.Injective C := by
    intro i j h
    apply haI
    have h1 := hSplit i
    have h2 := hSplit j
    rw [h] at h1
    exact Nat.eq_of_mul_eq_mul_left (hC j) (h1.trans h2.symm)
  have hInv (i) : (2 * C i).Coprime (a i) := (haO i).coprime_two_right.mul_right (hCopr i) |>.symm
  let inv (i : Fin k) := (((2 * C i : ℕ) : ZMod (a i))⁻¹).val
  obtain ⟨r, hr⟩ := Nat.chineseRemainderOfFinset inv a Finset.univ
    (fun i _ => (ha0 i).ne') (fun i _ j _ hij => haC hij)
  have hrInv (i) : 2 * C i * r ≡ 1 [MOD a i] := by
    have h := (hr i (Finset.mem_univ _)).mul_left (2 * C i)
    refine h.trans ?_
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_one, Nat.cast_mul, inv] using ZMod.mul_val_inv (hInv i)
  let u (i : Fin k) := 2 * C i * P
  let v (i : Fin k) := 2 * C i * r + 1
  have hForm (i) (x : ℕ) : u i * x + v i = 2 * (C i * (r + P * x)) + 1 := by
    dsimp [u, v]
    ring
  have hAdmiss (p : ℕ) (hp : p.Prime) : ∃ x : ℕ, ∀ i, ¬ p ∣ u i * x + v i := by
    let _ : Fact p.Prime := ⟨hp⟩
    by_cases hd : p ∣ P
    · obtain ⟨j, hj, hja⟩ := (hp.prime.dvd_finsetProd_iff a).mp hd
      refine ⟨0, fun i hi => ?_⟩
      simp only [mul_zero, zero_add] at hi
      by_cases hij : i = j
      · subst j
        have hMod := ((hrInv i).of_dvd hja).add_right 1
        have hTwo : p ∣ 2 := Nat.modEq_zero_iff_dvd.mp (hMod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hi))
        have hEq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hTwo
        exact (Nat.not_even_iff_odd.mpr (haO i)) (even_iff_two_dvd.mpr (hEq ▸ hja))
      · have hCdiv : p ∣ C i := hja.trans (Finset.dvd_prod_of_mem a (Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩))
        have hZero : p ∣ 2 * C i * r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hCdiv 2) r
        have hone : p ∣ 1 := (Nat.dvd_add_iff_right hZero).2 hi
        exact hp.not_dvd_one hone
    · let z : ZMod p := -(r : ZMod p) / (P : ZMod p)
      have hPN : (P : ZMod p) ≠ 0 := fun e => hd ((ZMod.natCast_eq_zero_iff P p).mp e)
      refine ⟨z.val, fun i hi => ?_⟩
      have hZ : ((r + P * z.val : ℕ) : ZMod p) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        dsimp [z]
        rw [mul_div_left_comm, div_self hPN, mul_one, add_neg_cancel]
      have h1 := (ZMod.natCast_eq_zero_iff _ _).mpr hi
      rw [hForm] at h1
      push_cast at h1
      have hZ' : (r : ZMod p) + (P : ZMod p) * (z.val : ZMod p) = 0 := by exact_mod_cast hZ
      rw [hZ'] at h1
      simp at h1

  have hNonpar (i j) (hij : i ≠ j) : u i * v j ≠ u j * v i := by
    intro hh
    have hh' : 2 * P * C i + 4 * P * r * C i * C j =
        2 * P * C j + 4 * P * r * C i * C j := by
      calc
        _ = u i * v j := by dsimp [u, v]; ring
        _ = u j * v i := hh
        _ = _ := by dsimp [u, v]; ring
    apply hij
    apply hCInj
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 * P) (Nat.add_right_cancel hh')
  let L : ℕ := 1 + ∑ i, a i
  obtain ⟨x, hx, s, hs, hp⟩ := hM u v (fun i => by exact Nat.mul_pos (Nat.mul_pos (by decide) (hC i)) hP) hNonpar hAdmiss L
  let b (i : Fin k) := C i * (r + P * x)
  let n := P * (r + P * x)
  have hx0 : 0 < x := by dsimp [L] at hx; omega
  have hn : 0 < n := by dsimp [n]; positivity
  refine ⟨n, hn, hs.trans (pair_count hn s a b haI (fun i _ => ⟨haO i, haP i⟩) ?_ ?_)⟩
  · intro i hi
    have hb : (2 * b i + 1).Prime := hForm i x ▸ hp i hi
    refine ⟨hb, (hCopr i).mul_right ?_, ?_⟩
    · apply Nat.coprime_comm.mp
      apply Nat.coprime_of_mul_modEq_one (2 * C i)
      have hRx : r + P * x ≡ r [MOD a i] := by
        have hd := (show a i ∣ P from ⟨C i, by rw [mul_comm, hSplit]⟩)
        simpa using ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd x)).add_left r)
      rw [mul_comm]
      exact (hRx.mul_left _).trans (hrInv i)
    · dsimp [b, n]
      rw [← mul_assoc, mul_comm (a i), hSplit]
  · intro i _ j _
    have hAi : a i ≤ ∑ i, a i := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ _)
    have hxAi : a i < x := by dsimp [L] at hx; omega
    exact hxAi.trans_le <| calc
      x ≤ P * x := Nat.le_mul_of_pos_left _ hP
      _ ≤ r + P * x := Nat.le_add_left _ _
      _ ≤ b j := Nat.le_mul_of_pos_left _ (hC j)

theorem coprimeHalfPrimes
    (hAP : ∀ g : ℕ, 0 < g → ∃ x : ℕ, 0 < x ∧ (2 * (g * x) - 1).Prime) (k : ℕ) :
    ∃ a : Fin k → ℕ, Function.Injective a ∧ (∀ i, 1 < a i ∧ Odd (a i) ∧ (2 * a i + 1).Prime) ∧
      Pairwise (fun i j => (a i).Coprime (a j)) := by
  classical
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨a, haI, ha, haC⟩ := ih
    let P : ℕ := ∏ i, a i
    have hP : 0 < P := Finset.prod_pos fun i _ => by have := (ha i).1; omega
    obtain ⟨x, hx, hprime⟩ := hAP (4 * P) (by positivity)
    let g := 4 * P * x
    have hg : 4 ≤ g := by
      dsimp [g]
      have hpx : 0 < P * x := Nat.mul_pos hP hx
      nlinarith
    let v := g - 1
    have hv : 1 < v := by dsimp [v]; omega
    have hvO : Odd v := by
      refine ⟨2 * P * x - 1, ?_⟩
      have hp : 0 < 2 * P * x := Nat.mul_pos (Nat.mul_pos (by decide) hP) hx
      have hEq : g = 2 * (2 * P * x) := by dsimp [g]; ring
      dsimp [v]
      omega
    have hvP : (2 * v + 1).Prime := by
      change (2 * g - 1).Prime at hprime
      convert hprime using 1
      dsimp [v]
      omega
    have hvC (i : Fin k) : v.Coprime (a i) := by
      have hdiv : a i ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
      have hdiv' : a i ∣ g := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiv _) _
      have hs : v + 1 = g := by dsimp [v]; omega
      have hcop : v.Coprime (v + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
      exact hcop.of_dvd_right (hs ▸ hdiv') 
    have hvNe (i : Fin k) : v ≠ a i := by
      intro he
      have hc := hvC i
      rw [← he, Nat.coprime_self] at hc
      omega
    refine ⟨Fin.cons v a, ?_, ?_, ?_⟩
    · intro i j h
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · exact (hvNe _ (by simpa using h)).elim
      · exact (hvNe _ (by simpa using h.symm)).elim
      · congr 1
        apply haI
        simpa using h
    · intro i
      cases i using Fin.cases
      · simpa using ⟨hv, hvO, hvP⟩
      · simpa using ha _
    · intro i j h
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (h rfl).elim
      · simpa using hvC _
      · simpa using (hvC _).symm
      · exact haC (fun he => h (congrArg Fin.succ he))

/-- The progression input follows from the same admissible-forms theorem. -/
theorem dirichlet_special_of_maynard (hMT : H2) : H1 := by
  intro d hd
  obtain ⟨k, hk⟩ := hMT 2 le_rfl
  let g : ℕ := 2 * d * k.factorial
  have hg : 0 < g := Nat.mul_pos (Nat.mul_pos (by decide) hd) (Nat.factorial_pos _)
  let u (_ : Fin k) := g
  let v (i : Fin k) := g * (i.val + 1) - 1
  have hgi (i : Fin k) : 0 < g * (i.val + 1) := Nat.mul_pos hg (by omega)
  have hv1 (i : Fin k) : v i + 1 = g * (i.val + 1) := by
    have := hgi i
    dsimp [v]
    omega
  have hNonpar (i j : Fin k) (hij : i ≠ j) : u i * v j ≠ u j * v i := by
    intro h
    have he := Nat.eq_of_mul_eq_mul_left hg h
    have he' := (hv1 j).symm.trans ((congrArg (· + 1) he).trans (hv1 i))
    apply hij
    apply Fin.ext
    have := Nat.eq_of_mul_eq_mul_left hg he'
    omega
  have hAdm (p : ℕ) (hp : p.Prime) : ∃ x : ℕ, ∀ i, ¬ p ∣ u i * x + v i := by
    let _ : Fact p.Prime := ⟨hp⟩
    by_cases hPg : p ∣ g
    · refine ⟨0, fun i h => ?_⟩
      simp only [mul_zero, zero_add] at h
      have hAdd : p ∣ v i + 1 := hv1 i ▸ dvd_mul_of_dvd_left hPg _
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hAdd)
    · have hCast : (g : ZMod p) ≠ 0 := fun h => hPg ((ZMod.natCast_eq_zero_iff _ _).mp h)
      let z := (g : ZMod p)⁻¹
      have hz : (g : ZMod p) * (z.val : ZMod p) = 1 := by
        rw [ZMod.natCast_zmod_val]
        exact mul_inv_cancel₀ hCast
      refine ⟨z.val, fun i hi => ?_⟩
      have hZero := (ZMod.natCast_eq_zero_iff _ _).mpr hi
      simp only [Nat.cast_add, Nat.cast_mul, u] at hZero
      rw [hz] at hZero
      have hVcast : (v i : ZMod p) + 1 =
          (g : ZMod p) * ((i.val : ZMod p) + 1) := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
          congrArg (fun t : ℕ => (t : ZMod p)) (hv1 i)
      have hiZero : (g : ZMod p) * ((i.val : ZMod p) + 1) = 0 := by rwa [← hVcast, add_comm]
      have hiDvd : p ∣ i.val + 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
        push_cast
        exact (mul_eq_zero.mp hiZero).resolve_left hCast)
      have hkDvd : i.val + 1 ∣ k.factorial := Nat.dvd_factorial (by omega) i.isLt
      exact hPg ((hiDvd.trans hkDvd).trans (dvd_mul_left _ _))
  obtain ⟨x, _, s, hs, hp⟩ := hk k le_rfl u v (fun _ => hg) hNonpar hAdm 0
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  refine ⟨k.factorial * (x + i.val + 1), Nat.mul_pos (Nat.factorial_pos _) (by omega), ?_⟩
  have hEq : u i * x + v i = 2 * (d * (k.factorial * (x + i.val + 1))) - 1 := by
    have h1 : u i * x + v i + 1 = g * (x + i.val + 1) := by
      rw [Nat.add_assoc, hv1]
      dsimp [u]
      ring
    have h2 : g * (x + i.val + 1) = 2 * (d * (k.factorial * (x + i.val + 1))) := by
      dsimp [g]
      ring
    omega
  rw [← hEq]
  exact hp i hi

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a328418.main := by
  intro hAP hMT B
  obtain ⟨k, hk⟩ := hMT (B + 2) (by omega)
  obtain ⟨a, haI, ha, haC⟩ := coprimeHalfPrimes hAP k
  obtain ⟨n, hn, hc⟩ := from_prime_tuple a haI (fun i => (ha i).2.1)
    (fun i => (ha i).2.2) haC (hk k le_rfl)
  exact ⟨n, hn, lt_of_lt_of_le (by omega : B < B + 2) hc⟩

/-- The Maynard–Tao theorem alone suffices for the original OEIS conjecture. -/
theorem main_of_maynard (hMT : H2) : type_of% @OMA.S_oeis_a328418.main :=
  main (dirichlet_special_of_maynard hMT) hMT

end OMA.R_oeis_a328418_R1
