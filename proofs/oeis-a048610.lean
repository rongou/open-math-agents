import OMAStatements.S_oeis_a048610

-- The Gaussian norm counting lemmas up through the split and inert prime-power
-- counts are adapted from TheWaler's proof of GaussCircleProblem.exact_form_floor.
-- The correction for axes and diagonals converts them to unordered positive pairs.

namespace McEachen
noncomputable section
open Finset

private def q2 (z : GaussianInt) : ℕ := z.norm.natAbs

private lemma q21 (z : GaussianInt) :
    q2 z = z.re.natAbs ^ 2 + z.im.natAbs ^ 2 := by
  simpa [q2, sq] using GaussianInt.natAbs_norm_eq z

private lemma q6 (z w : GaussianInt) : q2 (z * w) = q2 z * q2 w := by
  simp [q2, Zsqrtd.norm_mul, Int.natAbs_mul]

private lemma q32 (z : GaussianInt) (k : ℕ) : q2 (z ^ k) = (q2 z) ^ k := by
  induction k with
  | zero => simp [q2]
  | succ k ih => rw [pow_succ, q6, ih, pow_succ]

private lemma q58 (z : GaussianInt) : q2 (star z) = q2 z := by
  simp [q2, Zsqrtd.norm_conj]

private lemma q17 (n : ℕ) : q2 (n : GaussianInt) = n ^ 2 := by
  simp [q2, Zsqrtd.norm_natCast, Int.natAbs_mul, sq]

private lemma q5 (z : GaussianInt) : q2 z = 1 ↔ IsUnit z :=
  Zsqrtd.norm_eq_one_iff

private lemma q4 (z : GaussianInt) : q2 z = 0 ↔ z = 0 := by
  simp only [q2, Int.natAbs_eq_zero]
  exact Zsqrtd.norm_eq_zero_iff (d := -1) (by norm_num) z

private lemma q13 {z w : GaussianInt} (h : Associated z w) :
    q2 z = q2 w := by
  rcases h with ⟨u, rfl⟩
  rw [q6, (q5 (u : GaussianInt)).mpr u.isUnit, mul_one]

private lemma q24 {z w : GaussianInt} (h : z ∣ w) : q2 z ∣ q2 w := by
  rcases h with ⟨c, rfl⟩
  rw [q6]
  exact dvd_mul_right _ _

private lemma q26 (z : GaussianInt) : z * star z = (q2 z : GaussianInt) := by
  have h1 : (z.norm : GaussianInt) = z * star z := Zsqrtd.norm_eq_mul_conj z
  have h2 : (q2 z : GaussianInt) = (z.norm : GaussianInt) := by
    simp [q2]
  exact h1.symm.trans h2.symm

private def giI : GaussianInt := ⟨0, 1⟩

private def giUnits : Finset GaussianInt := {1, -1, giI, -giI}


private lemma q15 (u : GaussianInt) : u ∈ giUnits ↔ IsUnit u := by
  constructor
  · intro hu
    rw [← q5]
    simp only [giUnits, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> decide
  · intro hu
    have hnorm : u.re.natAbs ^ 2 + u.im.natAbs ^ 2 = 1 := by
      rw [← q21, (q5 u).mpr hu]
    have ha : u.re.natAbs ≤ 1 := by nlinarith
    have hb : u.im.natAbs ≤ 1 := by nlinarith
    have hcases : (u.re = 1 ∧ u.im = 0) ∨ (u.re = -1 ∧ u.im = 0) ∨
        (u.re = 0 ∧ u.im = 1) ∨ (u.re = 0 ∧ u.im = -1) := by
      interval_cases ha' : u.re.natAbs <;> interval_cases hb' : u.im.natAbs <;>
        omega
    simp only [giUnits, Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; ext <;> simp [h1, h2]
    · right; left; ext <;> simp [h1, h2]
    · right; right; left; ext <;> simp [giI, h1, h2]
    · right; right; right; ext <;> simp [giI, h1, h2]

private def InQ1 (z : GaussianInt) : Prop := 0 < z.re ∧ 0 ≤ z.im

private instance : DecidablePred InQ1 := fun z => inferInstanceAs (Decidable (0 < z.re ∧ 0 ≤ z.im))

private def q22 (z : GaussianInt) : GaussianInt :=
  if 0 < z.re ∧ 0 ≤ z.im then z
  else if z.re ≤ 0 ∧ 0 < z.im then -giI * z
  else if z.re < 0 ∧ z.im ≤ 0 then -z
  else giI * z

private lemma q7 (z : GaussianInt) : Associated z (q22 z) := by
  have h2 : IsUnit (-1 : GaussianInt) := (q15 (-1)).mp (by decide)
  have h3 : IsUnit giI := (q15 giI).mp (by decide)
  have h4 : IsUnit (-giI) := (q15 (-giI)).mp (by decide)
  unfold q22
  split_ifs
  · exact Associated.refl z
  · rcases h4 with ⟨u, hu⟩
    exact ⟨u, by rw [hu, mul_comm]⟩
  · rcases h2 with ⟨u, hu⟩
    exact ⟨u, by rw [hu]; ring⟩
  · rcases h3 with ⟨u, hu⟩
    exact ⟨u, by rw [hu, mul_comm]⟩

private lemma q14 {z : GaussianInt} (hz : z ≠ 0) : InQ1 (q22 z) := by
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (by ext <;> simp [h.1, h.2])
  unfold q22 InQ1
  split_ifs with h1 h2 h3
  · exact h1
  · constructor <;> simp [giI] <;> omega
  · constructor <;> simp <;> omega
  · constructor <;> simp [giI] <;> omega

private lemma q8 {z w : GaussianInt}
    (hz : InQ1 z) (hw : InQ1 w) (h : Associated z w) : z = w := by
  rcases h with ⟨u, hu⟩
  have hmem : (u : GaussianInt) ∈ giUnits := (q15 u).mpr u.isUnit
  simp only [giUnits, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | h1 | h1 | h1
  · rw [h1, mul_one] at hu; exact hu
  · rw [h1] at hu
    have hre : w.re = -z.re := by rw [← hu]; simp
    have : 0 < z.re := hz.1
    have : 0 < w.re := hw.1
    omega
  · rw [h1] at hu
    have hre : w.re = -z.im := by rw [← hu]; simp [giI]
    have : 0 ≤ z.im := hz.2
    have : 0 < w.re := hw.1
    omega
  · rw [h1] at hu
    have him : w.im = -z.re := by rw [← hu]; simp [giI]
    have : 0 < z.re := hz.1
    have : 0 ≤ w.im := hw.2
    omega

private lemma q11 {z w : GaussianInt} (hz : z ≠ 0) (hw : w ≠ 0) :
    q22 z = q22 w ↔ Associated z w := by
  constructor
  · intro h
    exact (q7 z).trans (h ▸ (q7 w).symm)
  · intro h
    have hass : Associated (q22 z) (q22 w) :=
      (q7 z).symm.trans (h.trans (q7 w))
    exact q8 (q14 hz) (q14 hw) hass

private lemma q37 {z : GaussianInt} (hz : InQ1 z) : q22 z = z := by
  have hz0 : z ≠ 0 := by
    intro h0; subst h0; exact lt_irrefl 0 hz.1
  exact q8 (q14 hz0) hz (q7 z).symm

private lemma q25 (z : GaussianInt) : q2 (q22 z) = q2 z :=
  q13 (q7 z).symm

/- ### Finite sets of Gaussian integers of norm `n` -/

private def q52 (n : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).image fun p => (⟨p.1, p.2⟩ : GaussianInt)).filter
    fun z => q2 z = n

private lemma q46 {n : ℕ} {z : GaussianInt} :
    z ∈ q52 n ↔ q2 z = n := by
  simp only [q52, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro hn
    refine ⟨⟨(z.re, z.im), ⟨?_, ?_⟩, by ext <;> rfl⟩, hn⟩
    · have hle : z.re.natAbs ≤ n := by
        have hsq : z.re.natAbs ≤ z.re.natAbs ^ 2 := Nat.le_self_pow (by norm_num) _
        have := q21 z
        omega
      omega
    · have hle : z.im.natAbs ≤ n := by
        have hsq : z.im.natAbs ≤ z.im.natAbs ^ 2 := Nat.le_self_pow (by norm_num) _
        have := q21 z
        omega
      omega

private def q27 (n : ℕ) : Finset GaussianInt :=
  (q52 n).filter InQ1

private lemma q1 {n : ℕ} {z : GaussianInt} :
    z ∈ q27 n ↔ q2 z = n ∧ InQ1 z := by
  simp [q27, q46]

private lemma q28 {m n : ℕ} (hmn : Nat.Coprime m n) :
    IsCoprime (m : GaussianInt) (n : GaussianInt) := by
  have hbez := Nat.gcd_eq_gcd_ab m n
  rw [hmn.gcd_eq_one] at hbez
  refine ⟨(Nat.gcdA m n : GaussianInt), (Nat.gcdB m n : GaussianInt), ?_⟩
  have hcast : ((1 : ℤ) : GaussianInt) =
      ((m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n : ℤ) := by
    exact_mod_cast hbez
  push_cast at hcast
  linear_combination -hcast

private lemma q30 {a b c d : GaussianInt}
    (h : IsCoprime a b) (hc : c ∣ a) (hd : d ∣ b) : IsCoprime c d := by
  rcases h with ⟨x, y, hxy⟩
  rcases hc with ⟨u, rfl⟩
  rcases hd with ⟨v, rfl⟩
  exact ⟨x * u, y * v, by linear_combination hxy⟩

private lemma q16 {a b : GaussianInt}
    (h : Nat.Coprime (q2 a) (q2 b)) : IsCoprime a b := by
  have hmn : IsCoprime (q2 a : GaussianInt) (q2 b : GaussianInt) := q28 h
  have ha : a ∣ (q2 a : GaussianInt) := ⟨star a, (q26 a).symm⟩
  have hb : b ∣ (q2 b : GaussianInt) := ⟨star b, (q26 b).symm⟩
  exact q30 hmn ha hb

private lemma q53 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : Nat.Coprime m n) :
    (q27 (m * n)).card = (q27 m).card * (q27 n).card := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => q22 (p.1 * p.2)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
    have hum := (q1.mp hu).1
    have hvn := (q1.mp hv).1
    have huv0 : p.1 * p.2 ≠ 0 := by
      intro h0
      have := q6 p.1 p.2
      rw [h0, (q4 0).mpr rfl, hum, hvn] at this
      nlinarith
    exact q1.mpr ⟨by rw [q25, q6, hum, hvn], q14 huv0⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨hu₁, hv₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hu₂, hv₂⟩
    have hum₁ := (q1.mp hu₁).1
    have hvn₁ := (q1.mp hv₁).1
    have hum₂ := (q1.mp hu₂).1
    have hvn₂ := (q1.mp hv₂).1
    have hne₁ : p₁.1 * p₁.2 ≠ 0 := by
      intro h0
      have := q6 p₁.1 p₁.2
      rw [h0, (q4 0).mpr rfl, hum₁, hvn₁] at this
      nlinarith
    have hne₂ : p₂.1 * p₂.2 ≠ 0 := by
      intro h0
      have := q6 p₂.1 p₂.2
      rw [h0, (q4 0).mpr rfl, hum₂, hvn₂] at this
      nlinarith
    have hass : Associated (p₁.1 * p₁.2) (p₂.1 * p₂.2) :=
      (q11 hne₁ hne₂).mp heq
    have hdvd1 : p₁.1 ∣ p₂.1 * p₂.2 := (dvd_mul_right p₁.1 p₁.2).trans hass.dvd
    have hdvd2 : p₂.1 ∣ p₁.1 * p₁.2 := (dvd_mul_right p₂.1 p₂.2).trans hass.symm.dvd
    have hcop12 : IsCoprime p₁.1 p₂.2 := q16 (by rwa [hum₁, hvn₂])
    have hcop21 : IsCoprime p₂.1 p₁.2 := q16 (by rwa [hum₂, hvn₁])
    have hu_ass : Associated p₁.1 p₂.1 :=
      associated_of_dvd_dvd (hcop12.dvd_of_dvd_mul_right hdvd1) (hcop21.dvd_of_dvd_mul_right hdvd2)
    have hu_eq : p₁.1 = p₂.1 :=
      q8 (q1.mp hu₁).2 (q1.mp hu₂).2 hu_ass
    have hv_dvd1 : p₁.2 ∣ p₂.2 := by
      have h1 : p₁.2 ∣ p₂.1 * p₂.2 := (dvd_mul_left p₁.2 p₁.1).trans hass.dvd
      exact hcop21.symm.dvd_of_dvd_mul_left h1
    have hv_dvd2 : p₂.2 ∣ p₁.2 := by
      have h2 : p₂.2 ∣ p₁.1 * p₁.2 := (dvd_mul_left p₂.2 p₂.1).trans hass.symm.dvd
      exact hcop12.symm.dvd_of_dvd_mul_left h2
    have hv_eq : p₁.2 = p₂.2 :=
      q8 (q1.mp hv₁).2 (q1.mp hv₂).2
        (associated_of_dvd_dvd hv_dvd1 hv_dvd2)
    exact Prod.ext hu_eq hv_eq
  · intro w hw
    have hwn := (q1.mp hw).1
    have hwq := (q1.mp hw).2
    have hw0 : w ≠ 0 := by
      intro h0; rw [h0, (q4 0).mpr rfl] at hwn; nlinarith
    have hw_dvd_mn : w ∣ (m : GaussianInt) * (n : GaussianInt) := by
      refine ⟨star w, ?_⟩
      rw [q26, hwn, Nat.cast_mul]
    let g₁ : GaussianInt := EuclideanDomain.gcd w (m : GaussianInt)
    let g₂ : GaussianInt := EuclideanDomain.gcd w (n : GaussianInt)
    have hg1_w : g₁ ∣ w := EuclideanDomain.gcd_dvd_left w (m : GaussianInt)
    have hg1_m : g₁ ∣ (m : GaussianInt) := EuclideanDomain.gcd_dvd_right w (m : GaussianInt)
    have hg2_w : g₂ ∣ w := EuclideanDomain.gcd_dvd_left w (n : GaussianInt)
    have hg2_n : g₂ ∣ (n : GaussianInt) := EuclideanDomain.gcd_dvd_right w (n : GaussianInt)
    have hcop_g : IsCoprime g₁ g₂ :=
      q30 (q28 hmn) hg1_m hg2_n
    have hg12_dvd_w : g₁ * g₂ ∣ w := hcop_g.mul_dvd hg1_w hg2_w
    have hw_dvd_g12 : w ∣ g₁ * g₂ := by
      have h1 := EuclideanDomain.gcd_eq_gcd_ab w (m : GaussianInt)
      have h2 := EuclideanDomain.gcd_eq_gcd_ab w (n : GaussianInt)
      have hexp : g₁ * g₂ =
          w * (w * EuclideanDomain.gcdA w m * EuclideanDomain.gcdA w n +
               (m : GaussianInt) * EuclideanDomain.gcdB w m * EuclideanDomain.gcdA w n +
               (n : GaussianInt) * EuclideanDomain.gcdB w n * EuclideanDomain.gcdA w m) +
          ((m : GaussianInt) * (n : GaussianInt)) *
            (EuclideanDomain.gcdB w m * EuclideanDomain.gcdB w n) := by
        change EuclideanDomain.gcd w m * EuclideanDomain.gcd w n = _
        rw [h1, h2]
        ring
      rw [hexp]
      exact dvd_add (dvd_mul_right w _) (dvd_mul_of_dvd_left hw_dvd_mn _)
    have hass_w : Associated (g₁ * g₂) w := associated_of_dvd_dvd hg12_dvd_w hw_dvd_g12
    have hprod_norm : q2 g₁ * q2 g₂ = m * n := by
      rw [← q6, q13 hass_w, hwn]
    have hg1_dvd_m2 : q2 g₁ ∣ m ^ 2 := by
      simpa [q17] using q24 hg1_m
    have hg2_dvd_n2 : q2 g₂ ∣ n ^ 2 := by
      simpa [q17] using q24 hg2_n
    have hcop_g1_n : Nat.Coprime (q2 g₁) n :=
      ((hmn.pow_left 2).coprime_dvd_left hg1_dvd_m2)
    have hcop_g2_m : Nat.Coprime (q2 g₂) m :=
      ((hmn.symm.pow_left 2).coprime_dvd_left hg2_dvd_n2)
    have hg1_eq : q2 g₁ = m := by
      have hd1 : q2 g₁ ∣ m := hcop_g1_n.dvd_of_dvd_mul_right ⟨q2 g₂, hprod_norm.symm⟩
      have hd2 : m ∣ q2 g₁ := hcop_g2_m.symm.dvd_of_dvd_mul_right ⟨n, by linarith⟩
      exact Nat.dvd_antisymm hd1 hd2
    have hg2_eq : q2 g₂ = n := by
      rw [hg1_eq] at hprod_norm
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hprod_norm
    have hg1_ne : g₁ ≠ 0 := by
      intro h0; rw [h0, (q4 0).mpr rfl] at hg1_eq; omega
    have hg2_ne : g₂ ≠ 0 := by
      intro h0; rw [h0, (q4 0).mpr rfl] at hg2_eq; omega
    refine ⟨(q22 g₁, q22 g₂), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact q1.mpr ⟨by rw [q25, hg1_eq], q14 hg1_ne⟩
    · exact q1.mpr ⟨by rw [q25, hg2_eq], q14 hg2_ne⟩
    · have hc_ass : Associated (q22 g₁ * q22 g₂) w :=
        ((q7 g₁).symm.mul_mul (q7 g₂).symm).trans hass_w
      have hc_ne : q22 g₁ * q22 g₂ ≠ 0 := by
        intro h0
        have := q13 hc_ass
        rw [h0, (q4 0).mpr rfl, hwn] at this
        nlinarith
      rw [← q37 hwq]
      exact (q11 hc_ne hw0).mpr hc_ass

/- ### Prime power cases for `(q27 (p ^ k)).card` -/

private lemma q23 {π : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hπ : q2 π = p) : Prime π := by
  have hπ0 : π ≠ 0 := by
    intro h0; rw [h0, (q4 0).mpr rfl] at hπ; exact hp.ne_zero hπ.symm
  have hnu : ¬ IsUnit π := by
    rw [← q5, hπ]; exact hp.ne_one
  refine ⟨hπ0, hnu, fun x y hxy => ?_⟩
  by_cases hx : π ∣ x
  · exact Or.inl hx
  · right
    let g := EuclideanDomain.gcd π x
    have hgπ : g ∣ π := EuclideanDomain.gcd_dvd_left π x
    have hgx : g ∣ x := EuclideanDomain.gcd_dvd_right π x
    have hgdvd : q2 g ∣ p := by rw [← hπ]; exact q24 hgπ
    rcases hp.eq_one_or_self_of_dvd _ hgdvd with hg1 | hgp
    · rcases (q5 g).mp hg1 with ⟨u, hu⟩
      have hab := EuclideanDomain.gcd_eq_gcd_ab π x
      change g = π * EuclideanDomain.gcdA π x + x * EuclideanDomain.gcdB π x at hab
      have hy : y = π * (EuclideanDomain.gcdA π x * (u⁻¹ : GaussianIntˣ) * y) +
          (x * y) * (EuclideanDomain.gcdB π x * (u⁻¹ : GaussianIntˣ)) := by
        have h1 : (1 : GaussianInt) =
            π * (EuclideanDomain.gcdA π x * (u⁻¹ : GaussianIntˣ)) +
            x * (EuclideanDomain.gcdB π x * (u⁻¹ : GaussianIntˣ)) := by
          calc
            (1 : GaussianInt) = (u : GaussianInt) * (u⁻¹ : GaussianIntˣ) := by simp
            _ = g * (u⁻¹ : GaussianIntˣ) := by rw [hu]
            _ = (π * EuclideanDomain.gcdA π x + x * EuclideanDomain.gcdB π x) *
                  (u⁻¹ : GaussianIntˣ) := by rw [hab]
            _ = _ := by ring
        calc
          y = 1 * y := (one_mul y).symm
          _ = (π * (EuclideanDomain.gcdA π x * (u⁻¹ : GaussianIntˣ)) +
                x * (EuclideanDomain.gcdB π x * (u⁻¹ : GaussianIntˣ))) * y := by rw [← h1]
          _ = _ := by ring
      rw [hy]
      exact dvd_add (dvd_mul_right π _) (dvd_mul_of_dvd_left hxy _)
    · exfalso
      rcases hgπ with ⟨c, hc⟩
      have hc1 : q2 c = 1 := by
        have hmul := q6 g c
        rw [← hc, hπ, hgp] at hmul
        exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
      rcases (q5 c).mp hc1 with ⟨u, hu⟩
      have hπg : π ∣ g := ⟨(u⁻¹ : GaussianIntˣ), by rw [hc, ← hu]; simp⟩
      exact hx (hπg.trans hgx)

private lemma q39 (k : ℕ) : (q27 (2 ^ k)).card = 1 := by
  let π : GaussianInt := ⟨1, 1⟩
  have hπ_norm : q2 π = 2 := by decide
  have hall : ∀ m : ℕ, ∀ z : GaussianInt, q2 z = 2 ^ m → Associated z (π ^ m) := by
    intro m
    induction m with
    | zero =>
      intro z hz
      rw [pow_zero, q5] at hz
      rcases hz with ⟨u, hu⟩
      exact ⟨u⁻¹, by rw [pow_zero, ← hu]; simp⟩
    | succ m ih =>
      intro z hz
      have h2dvd : 2 ∣ z.re.natAbs ^ 2 + z.im.natAbs ^ 2 := by
        rw [← q21, hz, pow_succ]
        exact dvd_mul_left 2 _
      have hpar : (z.re + z.im) % 2 = 0 ∧ (z.im - z.re) % 2 = 0 := by
        have h2int : (2 : ℤ) ∣ z.re ^ 2 + z.im ^ 2 := by
          have : (z.re.natAbs ^ 2 + z.im.natAbs ^ 2 : ℤ) = z.re ^ 2 + z.im ^ 2 := by
            simp
          rw [← this]
          exact_mod_cast h2dvd
        have hsq_mod : ∀ a : ℤ, a ^ 2 % 2 = a % 2 := by
          intro a
          rcases Int.emod_two_eq_zero_or_one a with h0 | h1
          · rw [sq, Int.mul_emod, h0]; norm_num
          · rw [sq, Int.mul_emod, h1]; norm_num
        have h1 : (z.re ^ 2 + z.im ^ 2) % 2 = 0 := Int.emod_eq_zero_of_dvd h2int
        rw [Int.add_emod, hsq_mod, hsq_mod] at h1
        omega
      let w : GaussianInt := ⟨(z.re + z.im) / 2, (z.im - z.re) / 2⟩
      have hzw : z = π * w := by
        ext <;> simp [π, w] <;> omega
      have hwn : q2 w = 2 ^ m := by
        have hmul := q6 π w
        rw [← hzw, hz, hπ_norm, pow_succ] at hmul
        omega
      have hass := ih w hwn
      rw [hzw, pow_succ']
      exact (Associated.refl π).mul_mul hass
  have hπk0 : π ^ k ≠ 0 := by
    intro h0
    have := q32 π k
    rw [h0, (q4 0).mpr rfl, hπ_norm] at this
    exact (pow_ne_zero k (by norm_num : (2 : ℕ) ≠ 0)) this.symm
  have hset : q27 (2 ^ k) = {q22 (π ^ k)} := by
    ext z
    simp only [q1, Finset.mem_singleton]
    constructor
    · rintro ⟨hzn, hzq⟩
      have hass : Associated z (q22 (π ^ k)) :=
        (hall k z hzn).trans (q7 (π ^ k))
      exact q8 hzq (q14 hπk0) hass
    · rintro rfl
      exact ⟨by rw [q25, q32, hπ_norm], q14 hπk0⟩
  rw [hset, Finset.card_singleton]

private lemma q34 {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (k : ℕ) :
    ((q27 (p ^ k)).card : ℤ) = if Even k then 1 else 0 := by
  have hdvd_both : ∀ z : GaussianInt, p ∣ q2 z → (p : GaussianInt) ∣ z := by
    intro z hz
    have hmod : ((z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2) = 0 := by
      have h2 : (p : ℤ) ∣ z.re ^ 2 + z.im ^ 2 := by
        have : (z.re.natAbs ^ 2 + z.im.natAbs ^ 2 : ℤ) = z.re ^ 2 + z.im ^ 2 := by
          simp
        rw [← this]
        rw [q21] at hz
        exact_mod_cast hz
      rcases h2 with ⟨c, hc⟩
      have hcast : (((z.re ^ 2 + z.im ^ 2 : ℤ) : ZMod p)) = ((p : ℤ) * c : ℤ) := by
        rw [hc]
      push_cast at hcast
      simpa using hcast
    have : Fact p.Prime := ⟨hp⟩
    have hre0 : (z.re : ZMod p) = 0 := by
      by_contra hne
      have hsq : IsSquare (-1 : ZMod p) := by
        refine ⟨(z.im : ZMod p) * (z.re : ZMod p)⁻¹, ?_⟩
        have h1 : (z.im : ZMod p) ^ 2 = -(z.re : ZMod p) ^ 2 := eq_neg_of_add_eq_zero_right hmod
        calc
          (-1 : ZMod p) = -((z.re : ZMod p) ^ 2 * ((z.re : ZMod p)⁻¹) ^ 2) := by
            rw [← mul_pow, mul_inv_cancel₀ hne, one_pow]
          _ = (-(z.re : ZMod p) ^ 2) * ((z.re : ZMod p)⁻¹) ^ 2 := by ring
          _ = (z.im : ZMod p) ^ 2 * ((z.re : ZMod p)⁻¹) ^ 2 := by rw [← h1]
          _ = ((z.im : ZMod p) * (z.re : ZMod p)⁻¹) * ((z.im : ZMod p) * (z.re : ZMod p)⁻¹) := by
            ring
      have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
      exact hne3 hp3
    have him0 : (z.im : ZMod p) = 0 := by
      rw [hre0, zero_pow (by norm_num), zero_add] at hmod
      exact eq_zero_of_pow_eq_zero hmod
    have hdre : (p : ℤ) ∣ z.re := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re p).mp hre0
    have hdim : (p : ℤ) ∣ z.im := (ZMod.intCast_zmod_eq_zero_iff_dvd z.im p).mp him0
    rcases hdre with ⟨a, ha⟩
    rcases hdim with ⟨b, hb⟩
    refine ⟨⟨a, b⟩, ?_⟩
    ext <;> simp [ha, hb]
  have hstep : ∀ m : ℕ, (q27 (p ^ (m + 2))).card = (q27 (p ^ m)).card := by
    intro m
    symm
    refine Finset.card_bij (fun w _ => (p : GaussianInt) * w) ?_ ?_ ?_
    · intro w hw
      rcases q1.mp hw with ⟨hwn, hre, him⟩
      refine q1.mpr ⟨?_, ?_, ?_⟩
      · rw [q6, q17, hwn]; ring
      · simp
        have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
        nlinarith
      · simp
        have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
        nlinarith
    · intro w₁ _ w₂ _ heq
      have hp0 : (p : GaussianInt) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact mul_left_cancel₀ hp0 heq
    · intro z hz
      rcases q1.mp hz with ⟨hzn, hre, him⟩
      have hpdvd : p ∣ q2 z := by
        rw [hzn, pow_add]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by norm_num)) _
      rcases hdvd_both z hpdvd with ⟨w, hw⟩
      refine ⟨w, q1.mpr ⟨?_, ?_, ?_⟩, hw.symm⟩
      · have hmul := q6 (p : GaussianInt) w
        rw [← hw, hzn, q17, pow_add] at hmul
        have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
        exact Nat.eq_of_mul_eq_mul_left hp2_pos (by linarith)
      · have hre' : z.re = (p : ℤ) * w.re := by rw [hw]; simp
        have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
        nlinarith
      · have him' : z.im = (p : ℤ) * w.im := by rw [hw]; simp
        have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
        nlinarith
  have hbase0 : (q27 1).card = 1 := by
    have hset : q27 1 = {1} := by
      ext z
      simp only [q1, Finset.mem_singleton]
      constructor
      · rintro ⟨hz1, hzq⟩
        have hass : Associated z 1 := by
          rcases (q5 z).mp hz1 with ⟨u, hu⟩
          exact ⟨u⁻¹, by rw [← hu]; simp⟩
        exact q8 hzq ⟨by decide, by decide⟩ hass
      · rintro rfl
        exact ⟨by decide, ⟨by decide, by decide⟩⟩
    rw [hset, Finset.card_singleton]
  have hbase1 : (q27 p).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    have hzn : q2 z = p := (q1.mp hz).1
    rcases hdvd_both z (by rw [hzn]) with ⟨w, hw⟩
    have hmul := q6 (p : GaussianInt) w
    rw [← hw, hzn, q17] at hmul
    have hp2 : p ^ 2 ≤ p := by
      have hw1 : 1 ≤ q2 w := by
        by_contra h0
        have hw0 : q2 w = 0 := by omega
        rw [hw0, mul_zero] at hmul
        exact hp.ne_zero hmul
      nlinarith [hp.two_le]
    nlinarith [hp.two_le]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [hbase0]
    | 1 => simp [hbase1]
    | m + 2 =>
      rw [hstep m, ih m (by omega)]
      have hev : Even (m + 2) ↔ Even m := by
        constructor
        · rintro ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
        · rintro ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
      simp [hev]

private lemma q35 {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (k : ℕ) :
    (q27 (p ^ k)).card = k + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rcases Nat.Prime.sq_add_sq (p := p) (by omega : p % 4 ≠ 3) with ⟨a, b, hab⟩
  let π : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  let π' : GaussianInt := star π
  have hπ_norm : q2 π = p := by
    simp only [q21, π, Int.natAbs_natCast]
    exact hab
  have hπ'_norm : q2 π' = p := by rw [q58, hπ_norm]
  have hπ_prime : Prime π := q23 hp hπ_norm
  have hπ'_prime : Prime π' := q23 hp hπ'_norm
  have hmul_p : π * π' = (p : GaussianInt) := by
    simpa [π', hπ_norm] using q26 π
  have hnot_ass : ¬ Associated π π' := by
    intro hass
    have ha_ne0 : a ≠ 0 := by
      intro h0; subst h0
      have hb2 : b ^ 2 = p := by simpa using hab
      have hb_pos : 0 < b := by nlinarith [hp.two_le]
      rcases (by omega : b = 1 ∨ 2 ≤ b) with rfl | hb2'
      · nlinarith [hp.two_le]
      · have hdvd : b ∣ p := ⟨b, by linarith⟩
        rcases hp.eq_one_or_self_of_dvd b hdvd with h1 | hbp
        · omega
        · nlinarith
    have hb_ne0 : b ≠ 0 := by
      intro h0; subst h0
      have ha2 : a ^ 2 = p := by simpa using hab
      have ha_pos : 0 < a := by nlinarith [hp.two_le]
      rcases (by omega : a = 1 ∨ 2 ≤ a) with rfl | ha2'
      · nlinarith [hp.two_le]
      · have hdvd : a ∣ p := ⟨a, by linarith⟩
        rcases hp.eq_one_or_self_of_dvd a hdvd with h1 | hap
        · omega
        · nlinarith
    have hab_ne : a ≠ b := by
      intro heq; subst heq
      have h2 : 2 ∣ p := ⟨a ^ 2, by linarith⟩
      rcases hp.eq_one_or_self_of_dvd 2 h2 with h1 | h2p
      · omega
      · omega
    rcases hass with ⟨u, hu⟩
    have hmem := (q15 u).mpr u.isUnit
    simp only [giUnits, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1 | h1 | h1
    · rw [h1, mul_one] at hu
      have := congr_arg Zsqrtd.im hu
      simp [π, π'] at this; omega
    · rw [h1] at hu
      have := congr_arg Zsqrtd.re hu
      simp [π, π'] at this; omega
    · rw [h1] at hu
      have := congr_arg Zsqrtd.re hu
      simp [π, π', giI] at this; omega
    · rw [h1] at hu
      have := congr_arg Zsqrtd.re hu
      simp [π, π', giI] at this; omega
  have hall : ∀ m : ℕ, ∀ z : GaussianInt, q2 z = p ^ m →
      ∃ j ≤ m, Associated z (π ^ j * π' ^ (m - j)) := by
    intro m
    induction m with
    | zero =>
      intro z hz
      rw [pow_zero, q5] at hz
      rcases hz with ⟨u, hu⟩
      exact ⟨0, le_refl 0, ⟨u⁻¹, by simp [← hu]⟩⟩
    | succ m ih =>
      intro z hz
      have hprod : z * star z = (p ^ (m + 1) : GaussianInt) := by
        simpa [hz] using q26 z
      have hπ_dvd_prod : π ∣ z * star z := by
        refine ⟨π' * (p : GaussianInt) ^ m, ?_⟩
        calc
          z * star z = (p : GaussianInt) * (p : GaussianInt) ^ m := by
            rw [hprod, pow_succ']
          _ = (π * π') * (p : GaussianInt) ^ m := by rw [hmul_p]
          _ = π * (π' * (p : GaussianInt) ^ m) := by ring
      rcases hπ_prime.dvd_or_dvd hπ_dvd_prod with hπz | hπsz
      · rcases hπz with ⟨w, hw⟩
        have hwn : q2 w = p ^ m := by
          have hmul := q6 π w
          rw [← hw, hz, hπ_norm, pow_succ'] at hmul
          exact Nat.eq_of_mul_eq_mul_left hp.pos hmul.symm
        rcases ih w hwn with ⟨j, hjm, hass⟩
        refine ⟨j + 1, by omega, ?_⟩
        have hsub : m + 1 - (j + 1) = m - j := by omega
        rw [hsub, hw, pow_succ', mul_assoc]
        exact (Associated.refl π).mul_mul hass
      · rcases hπsz with ⟨w, hw⟩
        have hπ'z : z = π' * star w := by
          have := congr_arg star hw
          simpa [π', star_mul, mul_comm] using this
        have hwn : q2 (star w) = p ^ m := by
          have hmul := q6 π' (star w)
          rw [← hπ'z, hz, hπ'_norm, pow_succ'] at hmul
          exact Nat.eq_of_mul_eq_mul_left hp.pos hmul.symm
        rcases ih (star w) hwn with ⟨j, hjm, hass⟩
        refine ⟨j, by omega, ?_⟩
        have hsub : m + 1 - j = (m - j) + 1 := by omega
        rw [hsub, hπ'z, pow_succ', mul_left_comm]
        exact (Associated.refl π').mul_mul hass
  rw [← Finset.card_range (k + 1)]
  symm
  refine Finset.card_bij (fun j _ => q22 (π ^ j * π' ^ (k - j))) ?_ ?_ ?_
  · intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnorm : q2 (π ^ j * π' ^ (k - j)) = p ^ k := by
      rw [q6, q32, q32, hπ_norm, hπ'_norm, ← pow_add,
        Nat.add_sub_of_le hjk]
    have hne : π ^ j * π' ^ (k - j) ≠ 0 := by
      intro h0
      rw [h0, (q4 0).mpr rfl] at hnorm
      exact pow_ne_zero k hp.ne_zero hnorm.symm
    exact q1.mpr ⟨by rw [q25, hnorm], q14 hne⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    have hjk₁ : j₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    have hjk₂ : j₂ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    have hne₁ : π ^ j₁ * π' ^ (k - j₁) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hπ_prime.ne_zero) (pow_ne_zero _ hπ'_prime.ne_zero)
    have hne₂ : π ^ j₂ * π' ^ (k - j₂) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hπ_prime.ne_zero) (pow_ne_zero _ hπ'_prime.ne_zero)
    have hass := (q11 hne₁ hne₂).mp heq
    by_contra hne
    have hcontra : ∀ a b : ℕ, a < b → b ≤ k →
        Associated (π ^ a * π' ^ (k - a)) (π ^ b * π' ^ (k - b)) → False := by
      intro a b hab hbk hba
      have hba_dvd : π ^ b * π' ^ (k - b) ∣ π ^ a * π' ^ (k - a) := hba.symm.dvd
      have hre1 : π ^ b * π' ^ (k - b) = (π ^ a * π' ^ (k - b)) * π ^ (b - a) := by
        rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le (le_of_lt hab)]
      have hre2 : π ^ a * π' ^ (k - a) = (π ^ a * π' ^ (k - b)) * π' ^ (b - a) := by
        rw [mul_assoc, ← pow_add, show (k - b) + (b - a) = k - a by omega]
      rw [hre1, hre2] at hba_dvd
      have hc0 : π ^ a * π' ^ (k - b) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hπ_prime.ne_zero) (pow_ne_zero _ hπ'_prime.ne_zero)
      have hpow_dvd : π ^ (b - a) ∣ π' ^ (b - a) := (mul_dvd_mul_iff_left hc0).mp hba_dvd
      have hπ_dvd_pow : π ∣ π' ^ (b - a) :=
        (dvd_pow_self π (by omega : b - a ≠ 0)).trans hpow_dvd
      have hπ_dvd_π' : π ∣ π' := hπ_prime.dvd_of_dvd_pow hπ_dvd_pow
      rcases hπ_dvd_π' with ⟨c, hc⟩
      have hc1 : q2 c = 1 := by
        have hmul := q6 π c
        rw [← hc, hπ'_norm, hπ_norm] at hmul
        exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
      rcases (q5 c).mp hc1 with ⟨u, hu⟩
      exact hnot_ass ⟨u, by rw [hu, ← hc]⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra j₁ j₂ hlt hjk₂ hass
    · exact hcontra j₂ j₁ hgt hjk₁ hass.symm
  · intro z hz
    rcases q1.mp hz with ⟨hzn, hzq⟩
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, (q4 0).mpr rfl] at hzn
      exact pow_ne_zero k hp.ne_zero hzn.symm
    rcases hall k z hzn with ⟨j, hjk, hass⟩
    refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    have hne : π ^ j * π' ^ (k - j) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hπ_prime.ne_zero) (pow_ne_zero _ hπ'_prime.ne_zero)
    rw [← q37 hzq]
    exact (q11 hne hz0).mpr hass.symm

def q3 (m : ℕ) : ℕ := (q27 m).card

theorem q12 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) : q3 (m*n) = q3 m * q3 n := q53 hm hn hcop

theorem q19 (k : ℕ) : q3 (2 ^ k) = 1 := q39 k

theorem q10 {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (k : ℕ) : q3 (p ^ k) = k + 1 := q35 hp hp1 k

theorem q42 {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (k : ℕ) : (q3 (p ^ k) : ℤ) = if Even k then 1 else 0 := q34 hp hp3 k

private def q9 (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 m) ×ˢ (Icc 0 m)).filter (fun p => p.1 ^ 2 + p.2 ^ 2 = m)

private theorem q45 (m : ℕ) : q3 m = (q9 m).card := by
  classical
  unfold q3
  apply Finset.card_bij (fun z _ => (z.re.natAbs, z.im.natAbs))
  · intro z hz
    have h := q1.mp hz
    have hn := q21 z
    have hx : 1 ≤ z.re.natAbs := by
      have hzpos : 0 < z.re := h.2.1
      have := Int.natAbs_of_nonneg (le_of_lt hzpos)
      omega
    have hx2 : z.re.natAbs ≤ z.re.natAbs ^ 2 := Nat.le_self_pow (by decide) _
    have hy2 : z.im.natAbs ≤ z.im.natAbs ^ 2 := Nat.le_self_pow (by decide) _
    simp only [q9, mem_filter, mem_product, mem_Icc]
    exact ⟨⟨⟨hx, by omega⟩, ⟨Nat.zero_le _, by omega⟩⟩, by omega⟩
  · intro a ha b hb hab
    have ha' := (q1.mp ha).2
    have hb' := (q1.mp hb).2
    have hx := congrArg Prod.fst hab
    have hy := congrArg Prod.snd hab
    have ar := Int.natAbs_of_nonneg (le_of_lt ha'.1)
    have br := Int.natAbs_of_nonneg (le_of_lt hb'.1)
    have ai := Int.natAbs_of_nonneg ha'.2
    have bi := Int.natAbs_of_nonneg hb'.2
    ext <;> omega
  · intro p hp
    rcases p with ⟨x,y⟩
    simp only [q9, mem_filter, mem_product, mem_Icc] at hp
    refine ⟨⟨(x:ℤ), (y:ℤ)⟩, ?_, ?_⟩
    · rw [q1]
      simp only [q21, Int.natAbs_natCast]
      exact ⟨hp.2, by simp [InQ1]; omega⟩
    · simp

private def q29 (m : ℕ) := (q9 m).filter (fun p => 0 < p.2 ∧ p.1 ≤ p.2)
private def q55 (m : ℕ) := (q9 m).filter (fun p => 0 < p.2 ∧ p.2 < p.1)
private def axis (m : ℕ) := (q9 m).filter (fun p => p.2 = 0)
private def diag (m : ℕ) := (q29 m).filter (fun p => p.1 = p.2)
private def q43 (m : ℕ) := (q29 m).filter (fun p => p.1 ≠ p.2)

private theorem q54 (m : ℕ) : (q29 m).card = OMA.S_oeis_a048610.ways m := by
  congr 1
  ext ⟨x,y⟩
  simp only [q29, q9, mem_filter, mem_product, mem_Icc]
  omega

private theorem q44 (m : ℕ) : (q55 m).card = (q43 m).card := by
  apply Finset.card_bij (fun p _ => (p.2, p.1))
  · intro ⟨x,y⟩ h
    simp only [q55, q43, q29, q9, mem_filter, mem_product, mem_Icc] at *
    constructor
    · constructor
      · constructor
        · constructor <;> omega
        · omega
      · constructor <;> omega
    · omega
  · intro ⟨a,b⟩ ha ⟨c,d⟩ hb h
    cases h
    rfl
  · intro ⟨x,y⟩ h
    simp only [q55, q43, q29, q9, mem_filter, mem_product, mem_Icc] at *
    refine ⟨(y,x), ?_, rfl⟩
    dsimp only
    constructor
    · constructor
      · constructor
        · constructor <;> omega
        · omega
      · omega
    · constructor <;> omega

private theorem q51 (m : ℕ) :
    (q9 m).card = (q29 m).card + (q55 m).card + (axis m).card := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := q9 m) (fun p => p.2 = 0)
  have h2 := Finset.card_filter_add_card_filter_not (s := (q9 m).filter (fun p => p.2 ≠ 0)) (fun p => p.1 ≤ p.2)
  have hlow : ((q9 m).filter (fun p => p.2 ≠ 0)).filter (fun p => p.1 ≤ p.2) = q29 m := by
    ext ⟨x,y⟩; simp [q29, Nat.pos_iff_ne_zero, and_assoc]
  have hupp : ((q9 m).filter (fun p => p.2 ≠ 0)).filter (fun p => ¬ p.1 ≤ p.2) = q55 m := by
    ext ⟨x,y⟩; simp [q55, Nat.pos_iff_ne_zero, and_assoc]
  have hn : ((q9 m).filter (fun p => ¬ p.2 = 0)) = ((q9 m).filter (fun p => p.2 ≠ 0)) := by rfl
  rw [hn] at h1
  rw [hlow, hupp] at h2
  change (axis m).card + _ = _ at h1
  omega

private theorem q57 (m : ℕ) :
    (q29 m).card = (diag m).card + (q43 m).card := by
  classical
  simpa only [diag, q43] using (Finset.card_filter_add_card_filter_not (s := q29 m) (fun p => p.1 = p.2)).symm

private theorem q56 (m : ℕ) :
    2 * OMA.S_oeis_a048610.ways m + (axis m).card = q3 m + (diag m).card := by
  have h := q51 m
  have h' := q57 m
  rw [q45, ← q54]
  rw [q44] at h
  omega

private theorem q60 (m : ℕ) (hm : 0 < m) :
    (axis m).card = if IsSquare m then 1 else 0 := by
  classical
  by_cases hs : IsSquare m
  · simp only [hs, if_true]
    obtain ⟨x,hx⟩ := hs
    have hx0 : 0 < x := by nlinarith
    have hxm : x ≤ m := by nlinarith
    apply Finset.card_eq_one.mpr
    refine ⟨(x,0), ?_⟩
    ext ⟨u,v⟩
    simp only [axis, q9, mem_filter, mem_product, mem_Icc, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨hu, hum⟩, ⟨_, _⟩⟩, heq⟩, rfl⟩
      have : u = x := by nlinarith
      simp [this]
    · rintro ⟨rfl, rfl⟩
      have hh : 1 ≤ u := by omega
      simp [hh, hxm, pow_two, hx.symm]
  · simp only [hs, if_false]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨u,v⟩ h
    simp only [axis, q9, mem_filter, mem_product, mem_Icc] at h
    apply hs
    refine ⟨u, ?_⟩
    have hv : v=0 := h.2
    nlinarith [h.1.2]

open Classical

private theorem q59 (m : ℕ) (hm : 0 < m) :
    (diag m).card = if ∃ x : ℕ, m = 2*x^2 then 1 else 0 := by
  classical
  by_cases hs : ∃ x : ℕ, m = 2*x^2
  · simp only [hs, if_true]
    obtain ⟨x,hx⟩ := hs
    have hx0 : 0 < x := by nlinarith
    have hxm : x ≤ m := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) x]
    apply Finset.card_eq_one.mpr
    refine ⟨(x,x), ?_⟩
    ext ⟨u,v⟩
    simp only [diag, q29, q9, mem_filter, mem_product, mem_Icc, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨⟨hu, hum⟩, ⟨_, _⟩⟩, heq⟩, ⟨_, _⟩⟩, rfl⟩
      have : u = x := by nlinarith
      simp [this]
    · rintro ⟨rfl, rfl⟩
      have hh : 1 ≤ v := by omega
      simp only [hh, hxm, Nat.zero_le, hx0, le_refl, and_true, true_and]
      nlinarith
  · simp only [hs, if_false]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨u,v⟩ h
    simp only [diag, q29, q9, mem_filter, mem_product, mem_Icc] at h
    apply hs
    refine ⟨u, ?_⟩
    have hv : u=v := h.2
    nlinarith [h.1.1.2]

theorem sectors_ways (m : ℕ) (hm : 0 < m) :
    2 * OMA.S_oeis_a048610.ways m + (if IsSquare m then 1 else 0) =
    q3 m + (if ∃ x : ℕ, m = 2*x^2 then 1 else 0) := by
  simpa [q60 m hm, q59 m hm] using q56 m

end
end McEachen

namespace McEachen
noncomputable section
open Classical
open OMA.S_oeis_a048610

variable (bridge : ∀ m : ℕ, 0 < m →
  2 * ways m + (if IsSquare m then 1 else 0) =
    q3 m + (if ∃ x : ℕ, m = 2 * x^2 then 1 else 0))

include bridge

lemma q20 {m t : ℕ} (hm : 0 < m) (ht : 0 < t)
    (hd : ¬ ∃ x : ℕ, m = 2 * x^2) (hsec : q3 m = q3 t) : ways m ≤ ways t := by
  have h1 := bridge m hm
  have h2 := bridge t ht
  simp only [hd, if_false] at h1
  split_ifs at h1 h2 <;> omega

lemma q49 {m : ℕ} (hm : 0 < m) : 2 * ways m ≤ q3 m + 1 := by
  have h := bridge m hm
  split_ifs at h <;> omega

lemma q48 {m k : ℕ} (hm : 0 < m) (h : 2 * k + 1 ≤ q3 m) : k ≤ ways m := by
  have hb := bridge m hm
  split_ifs at hb <;> omega

lemma q36 (n : ℕ) : ∃ m : ℕ, 0 < m ∧ n ≤ ways m := by
  refine ⟨5 ^ (2*n+1), by positivity, ?_⟩
  apply q48 bridge (by positivity)
  rw [q10 (by norm_num : Nat.Prime 5) (by norm_num)]
  omega

omit bridge

lemma q31 {m : ℕ} (hm : 0 < m) (h : 1 < q3 m) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ p ∣ m := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    by_cases hp2 : p = 2
    · subst p
      rw [q19] at h
      omega
    · have hpodd : p % 2 = 1 := by
        have := hp.eq_two_or_odd
        rcases this with htwo | hodd
        · contradiction
        · exact hodd
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hp4 with hs | hi
      · refine ⟨p, hp, hs, ?_⟩
        have hk : 0 < k := by
          by_contra hk
          have : k = 0 := by omega
          subst k
          rw [q10 hp hs] at h
          omega
        exact dvd_pow_self p (by omega)
      · have hs := q42 hp hi k
        split_ifs at hs <;> omega
  | coprime a b ha hb hab iha ihb =>
    rw [q12 (by omega) (by omega) hab] at h
    have hor : 1 < q3 a ∨ 1 < q3 b := by
      by_contra hh
      push Not at hh
      nlinarith
    rcases hor with h1 | h2
    · obtain ⟨p, hp, hs, hd⟩ := iha (by omega) h1
      exact ⟨p, hp, hs, dvd_mul_of_dvd_left hd b⟩
    · obtain ⟨p, hp, hs, hd⟩ := ihb (by omega) h2
      exact ⟨p, hp, hs, dvd_mul_of_dvd_right hd a⟩

lemma q33 {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hd : p ∣ m) :
    ∃ k r : ℕ, 0 < k ∧ 0 < r ∧ Nat.Coprime p r ∧ m = p^k * r := by
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨padicValNat p m, Nat.divMaxPow m p, ?_, ?_, ?_, ?_⟩
  · exact one_le_padicValNat_of_dvd (by omega) hd
  · have h := Nat.pow_padicValNat_mul_divMaxPow p m
    have hp0 : 0 < p ^ padicValNat p m := pow_pos hp.pos _
    by_contra hnot
    have : Nat.divMaxPow m p = 0 := by omega
    simp [this] at h
    omega
  · exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow hp.one_lt (by omega))
  · exact (Nat.pow_padicValNat_mul_divMaxPow p m).symm

lemma q61 {m : ℕ} (hm : 0 < m) (he : 2 ∣ m) :
    ∃ t : ℕ, 0 < t ∧ t < m ∧ q3 t = q3 m := by
  obtain ⟨k, r, hk, hr, hc, hm_eq⟩ := q33 (by norm_num) hm he
  refine ⟨r, hr, ?_, ?_⟩
  · rw [hm_eq]
    have hpow : 1 < 2 ^ k := one_lt_pow₀ (by norm_num) (by omega)
    nlinarith
  · rw [hm_eq, q12 (by exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))) hr (hc.pow_left _), q19]
    simp

lemma q38 {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hp4 : p % 4 = 1) (hd : p ∣ m) (h5 : ¬5 ∣ m) :
    ∃ t : ℕ, 0 < t ∧ t < m ∧ q3 t = q3 m := by
  obtain ⟨k, r, hk, hr, hc, hm_eq⟩ := q33 hp hm hd
  have hp5 : 5 < p := by
    have hp_ne : p ≠ 5 := by
      intro h
      subst p
      exact h5 hd
    have := hp.two_le
    omega
  have h5r : ¬ 5 ∣ r := by
    intro h
    apply h5
    rw [hm_eq]
    exact dvd_mul_of_dvd_right h _
  have hc5 : Nat.Coprime 5 r := (by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr h5r
  refine ⟨5 ^ k * r, by positivity, ?_, ?_⟩
  · rw [hm_eq]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hp5 (by omega)) hr
  · rw [hm_eq, q12 (by exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))) hr (hc5.pow_left _),
      q12 (by exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))) hr (hc.pow_left _),
      q10 (by norm_num : Nat.Prime 5) (by norm_num), q10 hp hp4]

include bridge

theorem final_minimality
    (diagonal : ∀ s : ℕ, 0 < s → 3 ≤ ways (2*s^2) →
      ∃ m, 0 < m ∧ m < 2*s^2 ∧ ways (2*s^2) ≤ ways m)
    (n : ℕ) (hn : 2 < n) : a n % 10 = 5 := by
  have hne : {m : ℕ | 0 < m ∧ n ≤ ways m}.Nonempty := q36 bridge n
  have hmem : 0 < a n ∧ n ≤ ways (a n) := Nat.sInf_mem hne
  have hmin : ∀ t : ℕ, 0 < t → n ≤ ways t → a n ≤ t := by
    intro t ht hw
    exact Nat.sInf_le ⟨ht, hw⟩
  have hdiag : ¬ ∃ x : ℕ, a n = 2*x^2 := by
    rintro ⟨x, hx⟩
    have hxpos : 0 < x := by
      by_contra h
      have : x = 0 := by omega
      subst x
      simp at hx
      omega
    have hw : 3 ≤ ways (2*x^2) := by rw [← hx]; omega
    obtain ⟨t, ht, hlt, hwt⟩ := diagonal x hxpos hw
    have hge : n ≤ ways t := by rw [← hx] at hwt; omega
    have := hmin t ht hge
    omega
  have h2 : ¬ 2 ∣ a n := by
    intro hd
    obtain ⟨t, ht, hlt, heq⟩ := q61 hmem.1 hd
    have hw := q20 bridge hmem.1 ht hdiag heq.symm
    have := hmin t ht (by omega)
    omega
  have hsec : 1 < q3 (a n) := by
    have hw := q49 bridge hmem.1
    omega
  obtain ⟨p, hp, hp4, hpdiv⟩ := q31 hmem.1 hsec
  have h5 : 5 ∣ a n := by
    by_contra hnot
    obtain ⟨t, ht, hlt, heq⟩ := q38 hmem.1 hp hp4 hpdiv hnot
    have hw := q20 bridge hmem.1 ht hdiag heq.symm
    have := hmin t ht (by omega)
    omega
  have h5mod := Nat.dvd_iff_mod_eq_zero.mp h5
  have h2mod : a n % 2 ≠ 0 := by
    intro h
    exact h2 (Nat.dvd_iff_mod_eq_zero.mpr h)
  omega

end
end McEachen

namespace McEachen

-- Trading some factors 5 for 13, or conversely, can increase the number
-- of representations while increasing the represented integer by less than a factor of two.
private theorem q47 (a b : ℕ) (hb : Even b) (hlarge : 16 ≤ a ∨ 10 ≤ b) :
    ∃ i j : ℕ, 5 ^ i * 13 ^ j < 2 * (5 ^ a * 13 ^ b) ∧
      (a+1)*(b+1) < (i+1)*(j+1) := by
  obtain ⟨v, hv⟩ := hb
  by_cases h : a+1 < 2*b
  · obtain ⟨k, rfl⟩ : ∃ k, b = k+1 := ⟨b-1, by omega⟩
    refine ⟨a+2, k, ?_, ?_⟩
    · simp only [pow_add, pow_one]
      have hp : 0 < 5^a * 13^k := by positivity
      nlinarith
    · nlinarith
  · obtain ⟨k, rfl⟩ : ∃ k, a = k+3 := ⟨a-3, by omega⟩
    refine ⟨k, b+2, ?_, ?_⟩
    · simp only [pow_add]
      have hp : 0 < 5^k * 13^b := by positivity
      nlinarith
    · have h' : 3*b+7 < 2*(k+3) := by omega
      nlinarith

theorem q41 (p : ℕ) (hl : 13 ≤ p) (hu : p < 195313) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 1 ∧ p < q ∧ q < 2*p := by
  by_cases h0 : p < 17
  · exact ⟨17, by norm_num, by decide, h0, by omega⟩
  by_cases h1 : p < 29
  · exact ⟨29, by norm_num, by decide, h1, by omega⟩
  by_cases h2 : p < 53
  · exact ⟨53, by norm_num, by decide, h2, by omega⟩
  by_cases h3 : p < 101
  · exact ⟨101, by norm_num, by decide, h3, by omega⟩
  by_cases h4 : p < 197
  · exact ⟨197, by norm_num, by decide, h4, by omega⟩
  by_cases h5 : p < 389
  · exact ⟨389, by norm_num, by decide, h5, by omega⟩
  by_cases h6 : p < 773
  · exact ⟨773, by norm_num, by decide, h6, by omega⟩
  by_cases h7 : p < 1493
  · exact ⟨1493, by norm_num, by decide, h7, by omega⟩
  by_cases h8 : p < 2969
  · exact ⟨2969, by norm_num, by decide, h8, by omega⟩
  by_cases h9 : p < 5897
  · exact ⟨5897, by norm_num, by decide, h9, by omega⟩
  by_cases h10 : p < 11789
  · exact ⟨11789, by norm_num, by decide, h10, by omega⟩
  by_cases h11 : p < 23561
  · exact ⟨23561, by norm_num, by decide, h11, by omega⟩
  by_cases h12 : p < 47093
  · exact ⟨47093, by norm_num, by decide, h12, by omega⟩
  by_cases h13 : p < 94169
  · exact ⟨94169, by norm_num, by decide, h13, by omega⟩
  by_cases h14 : p < 188333
  · exact ⟨188333, by norm_num, by decide, h14, by omega⟩
  exact ⟨376657, by norm_num, by decide, by omega, by omega⟩

theorem q18 {s p q i j : ℕ}
    (hs : 0 < s) (hsec : 0 < q3 (s^2)) (hp : p.Prime) (hq : q.Prime)
    (hp1 : p%4=1) (hq1 : q%4=1) (hpq : p≠q)
    (cost : p^i*q^j < 2*(p^(2*s.factorization p)*q^(2*s.factorization q)))
    (gain : (2*s.factorization p+1)*(2*s.factorization q+1) < (i+1)*(j+1)) :
    ∃ k, 0<k ∧ k<2*s^2 ∧ q3 (s^2)<q3 k := by
  let u := ordCompl[p] s
  let r := ordCompl[q] u
  have hu : 0 < u := Nat.ordCompl_pos p hs.ne'
  have hr : 0 < r := Nat.ordCompl_pos q hu.ne'
  have hqu : u.factorization q = s.factorization q := by
    simp [u, Nat.factorization_ordCompl, Ne.symm hpq]
  have hp_u : p.Coprime u := Nat.coprime_ordCompl hp hs.ne'
  have hp_r : p.Coprime r := hp_u.coprime_dvd_right (Nat.ordCompl_dvd u q)
  have hq_r : q.Coprime r := Nat.coprime_ordCompl hq hu.ne'
  have hp_q : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hu_eq : q^s.factorization q*r = u := by
    rw [← hqu]
    exact Nat.ordProj_mul_ordCompl_eq_self u q
  have hs_eq : p^s.factorization p*(q^s.factorization q*r) = s := by
    rw [hu_eq]
    exact Nat.ordProj_mul_ordCompl_eq_self s p
  have hsq : s^2 = p^(2*s.factorization p)*q^(2*s.factorization q)*r^2 := by
    calc
      s^2 = (p ^ s.factorization p * (q ^ s.factorization q * r)) ^ 2 := congrArg (·^2) hs_eq.symm
      _ = _ := by rw [pow_mul,pow_mul]; ring
  have heval (a b : ℕ) : q3 (p^a*q^b*r^2) = (a+1)*(b+1)*q3 (r^2) := by
    rw [q12 (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) (pow_pos hr _)
      ((hp_r.pow a 2).mul_left (hq_r.pow b 2)),
      q12 (pow_pos hp.pos _) (pow_pos hq.pos _) (hp_q.pow a b),
      q10 hp hp1, q10 hq hq1]
  have horig : q3 (s^2) = (2*s.factorization p+1)*(2*s.factorization q+1)*q3 (r^2) := by
    rw [hsq, heval]
  have hpos : 0 < q3 (r^2) := by
    by_contra! h
    rw [horig, show q3 (r^2) = 0 by omega, mul_zero] at hsec
    omega
  refine ⟨p^i*q^j*r^2, Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) (pow_pos hr _), ?_, ?_⟩
  · rw [hsq, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right cost (by positivity)
  · rw [horig, heval]
    exact Nat.mul_lt_mul_of_pos_right gain hpos

theorem q50 {m : ℕ} (hm : 0 < m) : q3 (2*m) = q3 m := by
  obtain ⟨e, r, hnr, hr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 2 (by decide)
  have hrpos : 0 < r := by
    by_contra! h
    simp [show r = 0 by omega] at hr
    omega
  have hcp : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr hnr
  rw [hr, show 2 * (2^e*r) = 2^(e+1)*r by rw [pow_succ]; ring,
    q12 (pow_pos (by decide : 0 < (2 : ℕ)) _) hrpos (hcp.pow_left _),
    q12 (pow_pos (by decide : 0 < (2 : ℕ)) _) hrpos (hcp.pow_left _),
    q19, q19]

open Classical in
open OMA.S_oeis_a048610 in
theorem diagonal_step
    (bridge : ∀ m : ℕ, 0 < m →
      2 * ways m + (if IsSquare m then 1 else 0) =
      q3 m + (if ∃ x : ℕ, m = 2 * x^2 then 1 else 0))
    (bounded : ∀ s : ℕ, 0 < s → 5 ≤ q3 (s^2) → 2*s.factorization 5 ≤ 14 →
      ∃ k, 0 < k ∧ k < 2*s^2 ∧ q3 (s^2) < q3 k)
    (s : ℕ) (hs : 0 < s) (hw : 3 ≤ ways (2*s^2)) :
    ∃ k, 0 < k ∧ k < 2*s^2 ∧ ways (2*s^2) ≤ ways k := by
  have hd : q3 (2*s^2) = q3 (s^2) := q50 (pow_pos hs _)
  have hb := bridge (2*s^2) (by positivity)
  rw [hd] at hb
  have hcount : 5 ≤ q3 (s^2) := by
    split_ifs at hb <;> omega
  have hbetter : ∃ k, 0 < k ∧ k < 2*s^2 ∧ q3 (s^2) < q3 k := by
    by_cases ha : 2*s.factorization 5 ≤ 14
    · exact bounded s hs hcount ha
    · obtain ⟨i,j,hcost,hgain⟩ :=
        q47 (2*s.factorization 5) (2*s.factorization 13)
          ⟨s.factorization 13, by omega⟩ (Or.inl (by omega))
      exact q18 hs (by omega) (by norm_num : Nat.Prime 5)
        (by norm_num : Nat.Prime 13) (by decide) (by decide) (by decide) hcost hgain
  obtain ⟨k, hk, hlt, hgain⟩ := hbetter
  refine ⟨k, hk, hlt, ?_⟩
  have hk' := bridge k hk
  split_ifs at hb hk' <;> omega

end McEachen

namespace McEachen

private lemma q40 (s : ℕ) (hs : 0<s)
    (hnone : ∀ p, p.Prime → p%4=1 → p∣s → p<13) :
    q3 (s^2) ≤ 2*s.factorization 5+1 := by
  let e := s.factorization 5
  let b := s / 5^e
  have hp : Nat.Prime 5 := by norm_num
  have hcop : Nat.Coprime 5 b := Nat.coprime_ordCompl hp (by omega)
  have hmul : 5^e*b=s := Nat.mul_div_cancel' (Nat.ordProj_dvd s 5)
  have hb : 0<b := by
    apply Nat.pos_of_ne_zero
    intro hb0
    rw [hb0, mul_zero] at hmul
    omega
  have hsec : q3 (b^2) ≤ 1 := by
    by_contra h
    obtain ⟨p,hp',hmod,hd⟩ := q31 (by positivity : 0<b^2) (by omega)
    have hpb : p∣b := hp'.dvd_of_dvd_pow hd
    have hps : p∣s := by rw [←hmul]; exact dvd_mul_of_dvd_right hpb _
    have hlt := hnone p hp' hmod hps
    have hp5 : p=5 := by
      have hp2 := hp'.two_le
      interval_cases p <;> norm_num at *
    subst p
    exact (hp.coprime_iff_not_dvd.mp hcop) hpb
  have hc : Nat.Coprime (5^e) b := hcop.pow_left e
  have hc2 : Nat.Coprime ((5^e)^2) (b^2) := hc.pow 2 2
  have hm2 : s^2=(5^e)^2*b^2 := by rw [←hmul, mul_pow]
  have ha2 : 1 ≤ (5^e)^2 := Nat.succ_le_iff.mpr (by positivity)
  have hb2 : 1 ≤ b^2 := Nat.succ_le_iff.mpr (pow_pos hb _)
  rw [hm2, q12 ha2 hb2 hc2, ←pow_mul,
    q10 hp (by norm_num)]
  nlinarith

theorem bounded_diagonal (s : ℕ) (hs : 0<s) (hsec : 5 ≤ q3 (s^2))
    (ha : 2*s.factorization 5≤14) :
    ∃ k, 0<k ∧ k<2*s^2 ∧ q3 (s^2)<q3 k := by
  classical
  let S := s.primeFactors.filter (fun p => p%4=1 ∧ 13≤p)
  by_cases hS : S.Nonempty
  · let p := S.max' hS
    have hpS : p∈S := Finset.max'_mem S hS
    have hpinfo : p.Prime ∧ p∣s ∧ p%4=1 ∧ 13≤p := by
      have h := Finset.mem_filter.mp hpS
      have h' := Nat.mem_primeFactors.mp h.1
      exact ⟨h'.1,h'.2.1,h.2.1,h.2.2⟩
    obtain ⟨hp,hps,hp1,hp13⟩ := hpinfo
    have hfac : 1 ≤ s.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp hps
    let e := 2*s.factorization p
    let i := e-1
    have he : 2≤e := by dsimp [e]; omega
    have hei : e=i+1 := by dsimp [i]; omega
    have hp5 : p≠5 := by omega
    by_cases hsmall : p<195313
    · obtain ⟨q,hq,hq1,hpq,hq2⟩ := q41 p hp13 hsmall
      have hqnd : ¬q∣s := by
        intro hqdiv
        have hqS : q∈S := by
          apply Finset.mem_filter.mpr
          exact ⟨Nat.mem_primeFactors.mpr ⟨hq,hqdiv,by omega⟩, hq1, by omega⟩
        have := Finset.le_max' S q hqS
        change q≤p at this
        omega
      have hqf : s.factorization q=0 := Nat.factorization_eq_zero_of_not_dvd hqnd
      apply q18 hs (by omega) hp hq hp1 hq1 (by omega : p≠q)
        (i:=i) (j:=1)
      · change p^i*q^1 < 2*(p^e*q^(2*s.factorization q))
        simp only [hqf, mul_zero, pow_zero, pow_one, mul_one]
        rw [hei, pow_succ]
        have hpos : 0<p^i := by positivity
        nlinarith
      · change (e+1)*(2*s.factorization q+1) < (i+1)*(1+1)
        rw [hqf, mul_zero]
        omega
    · apply q18 hs (by omega) hp (by norm_num : Nat.Prime 5) hp1 (by norm_num) hp5
        (i:=i) (j:=2*s.factorization 5+8)
      · change p^i*5^(2*s.factorization 5+8) < 2*(p^e*5^(2*s.factorization 5))
        rw [hei]
        have hpos : 0<p^i*5^(2*s.factorization 5) := by positivity
        calc
          p^i*5^(2*s.factorization 5+8) = (p^i*5^(2*s.factorization 5))*390625 := by
            rw [pow_add]; norm_num; ring
          _ < (p^i*5^(2*s.factorization 5))*(2*p) :=
            Nat.mul_lt_mul_of_pos_left (by omega) hpos
          _ = 2*(p^(i+1)*5^(2*s.factorization 5)) := by rw [pow_succ]; ring
      · change (e+1)*(2*s.factorization 5+1) < (i+1)*(2*s.factorization 5+8+1)
        nlinarith
  · have hnone : ∀ p, p.Prime → p%4=1 → p∣s → p<13 := by
      intro p hp hp1 hd
      by_contra hn
      apply hS
      exact ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩, hp1, by omega⟩⟩
    have hbound := q40 s hs hnone
    have ha4 : 4≤2*s.factorization 5 := by omega
    have h13nd : ¬13∣s := by
      intro hd
      have := hnone 13 (by norm_num) (by norm_num) hd
      omega
    have h13f : s.factorization 13=0 := Nat.factorization_eq_zero_of_not_dvd h13nd
    let i := 2*s.factorization 5-2
    have hi : 2*s.factorization 5=i+2 := by dsimp [i]; omega
    apply q18 hs (by omega) (by norm_num : Nat.Prime 5) (by norm_num : Nat.Prime 13)
      (by norm_num) (by norm_num) (by norm_num : 5≠13) (i:=i) (j:=1)
    · rw [h13f, mul_zero, pow_zero, mul_one, hi, pow_add, pow_one]
      norm_num only [show 5^2=25 by norm_num]
      have hpos : 0<5^i := by positivity
      nlinarith
    · rw [h13f, mul_zero, hi]
      omega

end McEachen

theorem OMA.solution : type_of% @OMA.S_oeis_a048610.main := by
  exact McEachen.final_minimality McEachen.sectors_ways
    (McEachen.diagonal_step McEachen.sectors_ways McEachen.bounded_diagonal)
