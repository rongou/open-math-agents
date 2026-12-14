import OMAStatements.S_mo_256091
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.BigOperators.NatAntidiagonal

open OMA.S_mo_256091 Polynomial

namespace OMA.P_mo_256091

variable {R : Type*} [CommRing R]

theorem finCoeff (p : Polynomial R) : isFinSupp p.coeff :=
  ⟨p.natDegree, fun _ h => coeff_eq_zero_of_natDegree_lt h⟩

theorem realize {f : ℕ → R} (hf : isFinSupp f) : ∃ p : Polynomial R, p.coeff = f := by
  classical
  obtain ⟨N, hN⟩ := hf
  refine ⟨ofFn (N + 1) (fun i => f i), funext fun i => ?_⟩
  by_cases h : i < N + 1
  · exact ofFn_coeff_eq_val_of_lt _ h
  · rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt h), hN i (by omega)]

theorem mulCoeff (p q : Polynomial R) : polyMul p.coeff q.coeff = (p * q).coeff := by
  funext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]
  change polyCauchy p.coeff q.coeff n n = _
  suffices ∀ j, polyCauchy p.coeff q.coeff n j =
      ∑ i ∈ Finset.range (j + 1), p.coeff i * q.coeff (n - i) by exact this _
  intro j
  induction j with
  | zero => simp [polyCauchy]
  | succ j ih => rw [polyCauchy, Finset.sum_range_succ, ih]

theorem addCoeff (p q : Polynomial R) : polyAdd p.coeff q.coeff = (p + q).coeff :=
  funext fun n => (coeff_add p q n).symm

theorem monoCoeff (n : ℕ) (c : R) : (monomial n c).coeff = polyMono n c :=
  funext fun i => by simp [coeff_monomial, polyMono, eq_comm]

theorem oneCoeff : (1 : Polynomial R).coeff = polyOne :=
  funext fun _ => coeff_one

theorem zeroCoeff : (0 : Polynomial R).coeff = polyZero :=
  funext coeff_zero

theorem finAdd {f g : ℕ → R} (hf : isFinSupp f) (hg : isFinSupp g) :
    isFinSupp (polyAdd f g) := by
  obtain ⟨p, rfl⟩ := realize hf
  obtain ⟨q, rfl⟩ := realize hg
  rw [addCoeff]
  exact finCoeff _

theorem finMul {f g : ℕ → R} (hf : isFinSupp f) (hg : isFinSupp g) :
    isFinSupp (polyMul f g) := by
  obtain ⟨p, rfl⟩ := realize hf
  obtain ⟨q, rfl⟩ := realize hg
  rw [mulCoeff]
  exact finCoeff _

theorem coeffMulZero (f g : ℕ → R) : polyMul f g 0 = f 0 * g 0 := rfl

theorem coeffMulOne (f g : ℕ → R) : polyMul f g 1 = f 0 * g 1 + f 1 * g 0 := rfl

variable {k K : Type*} [Field k] [Field K]

theorem bOfZero (ι : k →+* K) {f : ℕ → K} (h : inMPlus f) : inGradedB ι f :=
  ⟨⟨0, h.1.trans (map_zero ι).symm⟩, h.2⟩

theorem factor (ι : k →+* K) {g : ℕ → K} (hg : inMPlus g) (hne : g ≠ polyZero) :
    ∃ (n : ℕ) (c : K) (u : ℕ → K),
      1 ≤ n ∧ c ≠ 0 ∧ inGradedB ι u ∧ u 0 = 1 ∧ g = polyMul (polyMono n c) u := by
  obtain ⟨p, rfl⟩ := realize hg.2
  let n := p.natTrailingDegree
  let c := p.coeff n
  have hc : c ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr (by rintro rfl; exact hne zeroCoeff)
  have hn : 1 ≤ n := by
    by_contra! h
    exact hc (by simpa [c, show n = 0 by omega] using hg.1)
  have hd : (X : Polynomial K) ^ n ∣ p :=
    X_pow_dvd_iff.mpr (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h)
  obtain ⟨q, hp⟩ := hd
  have hq : q.coeff 0 = c := by
    change q.coeff 0 = p.coeff n
    rw [hp]
    simpa only [zero_add] using (coeff_X_pow_mul q n 0).symm
  let u := C c⁻¹ * q
  have hu : u.coeff 0 = 1 := by simp [u, hq, hc]
  refine ⟨n, c, u.coeff, hn, hc, ⟨⟨1, hu.trans (map_one ι).symm⟩, finCoeff _⟩, hu, ?_⟩
  rw [← monoCoeff, mulCoeff, ← C_mul_X_pow_eq_monomial]
  congr 1
  calc
    p = X ^ n * q := hp
    _ = (C c * C c⁻¹) * (X ^ n * q) := by rw [← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    _ = (C c * X ^ n) * u := by dsimp [u]; ring

theorem height (ι : k →+* K) (P : (ℕ → K) → Prop) (hP : isPrimeInB ι P)
    (hle : ∀ f, P f → inMPlus f) (hex : ∃ g, P g ∧ g ≠ polyZero)
    (h : ℕ → K) (hh : inMPlus h) : P h := by
  obtain ⟨g, hg, hg'⟩ := hex
  obtain ⟨n, c, u, hn, hc, hub, hu, he⟩ := factor ι (hle g hg) hg'
  have hm : inMPlus (polyMono n c) :=
    ⟨by simp [polyMono, show 0 ≠ n by omega], monoCoeff n c ▸ finCoeff (monomial n c)⟩
  have hmon : P (monomial n c).coeff := by
    rw [monoCoeff]
    rw [he] at hg
    rcases hP.2.2.2.2.2 _ _ (bOfZero ι hm) hub hg with hp | hp
    · exact hp
    · exact False.elim (one_ne_zero (hu.symm.trans (hle u hp).1))
  obtain ⟨p, rfl⟩ := realize hh.2
  have hp0 : p.coeff 0 = 0 := hh.1
  obtain ⟨q, hp⟩ := X_dvd_iff.mpr hp0
  let r := C c⁻¹ * (X * q ^ (n + 1))
  have hr : inMPlus r.coeff := ⟨by simp [r], finCoeff _⟩
  have heq : monomial n c * r = p ^ (n + 1) := by
    rw [hp, mul_pow, pow_succ' (X : Polynomial K), ← C_mul_X_pow_eq_monomial]
    calc
      _ = (C c * C c⁻¹) * ((X * X ^ n) * q ^ (n + 1)) := by dsimp [r]; ring
      _ = _ := by rw [← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  have hpow : P (p ^ (n + 1)).coeff := by
    rw [← heq, ← mulCoeff]
    exact hP.2.2.2.2.1 _ _ hmon (bOfZero ι hr)
  have bpow (j : ℕ) : inGradedB ι (p ^ j).coeff := by
    refine ⟨⟨(0 : k) ^ j, ?_⟩, finCoeff _⟩
    change constantCoeff (p ^ j) = _
    rw [map_pow, map_pow]
    exact congrArg (· ^ j) (hp0.trans (map_zero ι).symm)
  have peel (j : ℕ) : P (p ^ (j + 1)).coeff → P p.coeff := by
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [pow_succ, ← mulCoeff]
      intro hprod
      exact (hP.2.2.2.2.2 _ _ (bpow (j + 1)) (bOfZero ι hh) hprod).elim ih id
  exact peel n hpow

theorem graded (ι : k →+* K) :
      inGradedB ι polyZero ∧ inGradedB ι polyOne ∧
      (∀ f g, inGradedB ι f → inGradedB ι g → inGradedB ι (polyAdd f g)) ∧
      (∀ f g, inGradedB ι f → inGradedB ι g → inGradedB ι (polyMul f g)) ∧
      isPrimeInB ι (inMPlus (K := K)) := by
  have hz : inMPlus (polyZero (R := K)) := ⟨rfl, zeroCoeff (R := K) ▸ finCoeff 0⟩
  refine ⟨bOfZero ι hz, ⟨⟨1, (map_one ι).symm⟩, oneCoeff (R := K) ▸ finCoeff 1⟩, ?_, ?_,
    fun _ h => bOfZero ι h, hz, fun h => one_ne_zero h.1, ?_, ?_, ?_⟩
  · rintro f g ⟨⟨a, ha⟩, hf⟩ ⟨⟨b, hb⟩, hg⟩
    exact ⟨⟨a + b, by simp [polyAdd, ha, hb]⟩, finAdd hf hg⟩
  · rintro f g ⟨⟨a, ha⟩, hf⟩ ⟨⟨b, hb⟩, hg⟩
    exact ⟨⟨a * b, by simp [coeffMulZero, ha, hb]⟩, finMul hf hg⟩
  · exact fun f g hf hg => ⟨by simp [polyAdd, hf.1, hg.1], finAdd hf.2 hg.2⟩
  · exact fun f g hf hg => ⟨by simp [coeffMulZero, hf.1], finMul hf.2 hg.2⟩
  · intro f g hf hg hp
    exact (mul_eq_zero.mp hp.1).imp (fun h => ⟨h, hf.2⟩) (fun h => ⟨h, hg.2⟩)

noncomputable def rows (p : Polynomial (Polynomial k)) : ℕ → ℕ → k :=
  fun i => (p.coeff i).coeff

theorem rowFin (p : Polynomial (Polynomial k)) : isBivFinSupp (rows p) :=
  ⟨⟨p.natDegree, fun i hi => by rw [rows, coeff_eq_zero_of_natDegree_lt hi, zeroCoeff]⟩,
    fun i => finCoeff (p.coeff i)⟩

theorem realizeRows {f : ℕ → ℕ → k} (hf : isBivFinSupp f) :
    ∃ p : Polynomial (Polynomial k), rows p = f := by
  choose g hg using fun i => realize (hf.2 i)
  obtain ⟨N, hN⟩ := hf.1
  have hfin : isFinSupp g :=
    ⟨N, fun i hi => Polynomial.ext fun j => by exact congrFun ((hg i).trans ((hN i hi).trans zeroCoeff.symm)) j⟩
  obtain ⟨p, hp⟩ := realize hfin
  exact ⟨p, funext fun i => by simpa only [rows, hp] using hg i⟩

theorem rowCauchy (p q : Polynomial (Polynomial k)) (n j : ℕ) :
    bivCauchy (rows p) (rows q) n j = (polyCauchy p.coeff q.coeff n j).coeff := by
  induction j with
  | zero => exact mulCoeff _ _
  | succ j ih => simp only [bivCauchy, polyCauchy, ih, rows, mulCoeff, addCoeff]

theorem rowMul (p q : Polynomial (Polynomial k)) : bivMul (rows p) (rows q) = rows (p * q) := by
  funext i
  change bivCauchy (rows p) (rows q) i i = ((p * q).coeff i).coeff
  rw [rowCauchy]
  exact congrArg Polynomial.coeff (congrFun (mulCoeff p q) i)

theorem rowAdd (p q : Polynomial (Polynomial k)) : bivAdd (rows p) (rows q) = rows (p + q) :=
  funext fun i => by
    change polyAdd (p.coeff i).coeff (q.coeff i).coeff = ((p + q).coeff i).coeff
    rw [coeff_add, addCoeff]

theorem rowZero : rows (0 : Polynomial (Polynomial k)) = bivZero :=
  funext fun i => by simp [rows, bivZero, zeroCoeff]

theorem rowOne : rows (1 : Polynomial (Polynomial k)) = bivOne := by
  funext i
  by_cases hi : i = 0 <;> simp [rows, bivOne, coeff_one, hi, oneCoeff, zeroCoeff]

theorem rowInj : Function.Injective (rows (k := k)) :=
  fun _ _ h => Polynomial.ext fun i => Polynomial.ext fun j => congrFun (congrFun h i) j

theorem xyPrime (s : Prop) [Decidable s] :
    isPrimeInBiv (fun f : ℕ → ℕ → k => isBivFinSupp f ∧
      if s then f 0 = polyZero else f 0 0 = 0) := by
  classical
  refine ⟨fun _ h => h.1, ⟨rowZero (k := k) ▸ rowFin 0, by split <;> rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    by_cases hs : s
    · exact one_ne_zero (congrFun (by simpa [hs, bivOne] using h.2 : polyOne = polyZero) 0)
    · exact (one_ne_zero : (1 : k) ≠ 0) (by simpa [hs, bivOne, polyOne] using h.2)
  · rintro f g ⟨hf, hf0⟩ ⟨hg, hg0⟩
    obtain ⟨p, rfl⟩ := realizeRows hf
    obtain ⟨q, rfl⟩ := realizeRows hg
    refine ⟨rowAdd p q ▸ rowFin (p + q), ?_⟩
    by_cases hs : s <;> simp_all [bivAdd, polyAdd, polyZero]
    exact funext fun _ => zero_add _
  · rintro f g ⟨hf, hf0⟩ hg
    obtain ⟨p, rfl⟩ := realizeRows hf
    obtain ⟨q, rfl⟩ := realizeRows hg
    refine ⟨rowMul p q ▸ rowFin (p * q), ?_⟩
    by_cases hs : s
    · have hrow : rows p 0 = polyZero := by simpa [hs] using hf0
      have h0 : p.coeff 0 = 0 := Polynomial.ext fun i =>
        congrFun (hrow.trans zeroCoeff.symm) i
      rw [rowMul]
      simp [hs, rows, h0, zeroCoeff]
    · simpa [hs, bivMul, bivCauchy, coeffMulZero, show rows p 0 0 = 0 by simpa [hs] using hf0]
  · intro f g hf hg h
    obtain ⟨p, rfl⟩ := realizeRows hf
    obtain ⟨q, rfl⟩ := realizeRows hg
    rw [rowMul] at h
    by_cases hs : s
    · have h0 : (p.coeff 0) * (q.coeff 0) = 0 := Polynomial.ext fun i => by
        simpa [hs, rows, polyZero] using congrFun (by simpa [hs] using h.2 :
          rows (p * q) 0 = polyZero) i
      exact (mul_eq_zero.mp h0).imp
        (fun hp => ⟨hf, by simp [hs, rows, hp, zeroCoeff]⟩)
        (fun hq => ⟨hg, by simp [hs, rows, hq, zeroCoeff]⟩)
    · have h0 : (p.coeff 0).coeff 0 * (q.coeff 0).coeff 0 = 0 := by
        simpa [hs, rows] using h.2
      exact (mul_eq_zero.mp h0).imp (fun hp => ⟨hf, by simp [hs, rows, hp]⟩)
        (fun hq => ⟨hg, by simp [hs, rows, hq]⟩)

theorem bivPrimeZero : isPrimeInBiv (bivIdealZero (k := k)) := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · rintro f (rfl : f = bivZero)
    exact rowZero (k := k) ▸ rowFin 0
  · intro h
    exact one_ne_zero (congrFun (congrFun (show bivOne = bivZero from h) 0) 0)
  · rintro f g (rfl : f = bivZero) (rfl : g = bivZero)
    rw [bivIdealZero, ← rowZero, rowAdd, zero_add]
  · rintro f g (rfl : f = bivZero) hg
    obtain ⟨q, rfl⟩ := realizeRows hg
    rw [bivIdealZero, ← rowZero, rowMul, zero_mul]
  · intro f g hf hg h
    obtain ⟨p, rfl⟩ := realizeRows hf
    obtain ⟨q, rfl⟩ := realizeRows hg
    change bivMul (rows p) (rows q) = bivZero at h
    rw [rowMul, ← rowZero] at h
    rcases mul_eq_zero.mp (rowInj h) with hp | hq
    · exact Or.inl (hp ▸ rowZero)
    · exact Or.inr (hq ▸ rowZero)

end OMA.P_mo_256091

open OMA.P_mo_256091 in
theorem OMA.solution : type_of% @OMA.S_mo_256091.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ P hP
    have eqZero (Q : F → Prop) (hQ : isPrimeInRing Q) (a : F) : Q a ↔ a = 0 := by
      refine ⟨fun ha => ?_, fun h => h.symm ▸ hQ.1⟩
      by_contra h
      exact hQ.2.1 (by simpa [h] using hQ.2.2.2.1 a a⁻¹ ha)
    exact ⟨eqZero P hP, fun ⟨Q, hQ, _, a, ha, hn⟩ => hn ((eqZero P hP a).mpr ((eqZero Q hQ a).mp ha))⟩
  · intro k K _ _ ι
    obtain ⟨hz, ho, ha, hm, hp⟩ := graded ι
    refine ⟨hz, ho, ha, hm, hp, ⟨⟨by simp [polyMono], ?_⟩, ?_⟩, (fun _ => factor ι), height ι⟩
    · rw [← monoCoeff]
      exact finCoeff _
    · intro h
      exact one_ne_zero (congrFun h 1)
  · intro k K _ _ ι
    refine ⟨coeffMulOne, fun f g hf hg => by simp [coeffMulOne, hf.1, hg.1], ?_⟩
    intro V hz ha hs
    refine ⟨hz, hz, fun _ _ _ _ hf hg => ha _ _ hf hg, ?_⟩
    rintro f g ⟨⟨a, ha'⟩, _⟩ ⟨⟨b, hb'⟩, _⟩ hf hg
    rw [coeffMulOne, ha', hb', mul_comm (f 1)]
    exact ha _ _ (hs a _ hg) (hs b _ hf)
  · intro k _
    refine ⟨bivPrimeZero, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact xyPrime (k := k) True
    · exact xyPrime (k := k) False
    · rintro f (rfl : f = bivZero)
      exact ⟨rowZero (k := k) ▸ rowFin 0, rfl⟩
    · refine ⟨rows (X : Polynomial (Polynomial k)), ⟨rowFin _, by simp [rows, zeroCoeff]⟩, ?_⟩
      intro h
      have he := congrFun (congrFun (show rows (X : Polynomial (Polynomial k)) = bivZero from h) 1) 0
      exact (one_ne_zero : (1 : k) ≠ 0) (by simpa [rows, bivZero, polyZero] using he)
    · intro f hf
      exact ⟨hf.1, congrFun hf.2 0⟩
    · refine ⟨rows (C (X : Polynomial k)), ⟨rowFin _, by simp [rows]⟩, ?_⟩
      intro h
      exact (one_ne_zero : (1 : k) ≠ 0) (by simpa [rows, polyZero] using congrFun h.2 1)
