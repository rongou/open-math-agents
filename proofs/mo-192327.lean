import OMAStatements.S_mo_192327

namespace PadicPeriodic

open OMA.S_mo_192327
open scoped Nat

/-! ### Returns of a deterministic sequence in a finite set -/

theorem seq_return {T : Type*} [Fintype T] (t : ℕ → T)
    (hdet : ∀ k l, t k = t l → t (k + 1) = t (l + 1)) {M : ℕ} (hM : 0 < M) (h : t M = t 0)
    (j : ℕ) : t (j * (Fintype.card T)!) = t 0 := by
  have hshift : ∀ k l, t k = t l → ∀ a, t (k + a) = t (l + a) := fun k l hkl a => by
    induction a with
    | zero => exact hkl
    | succ a ih => exact hdet _ _ ih
  have hmul : ∀ c, t c = t 0 → ∀ b, t (b * c) = t 0 := fun c hc b => by
    induction b with
    | zero => rw [zero_mul]
    | succ b ih =>
      have := hshift _ _ ih c
      rw [zero_add, hc] at this
      rw [Nat.succ_mul, this]
  have key : ∃ c, 0 < c ∧ c ≤ Fintype.card T ∧ t c = t 0 := by
    obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card T + 1) => t i) (by rw [Fintype.card_fin]; omega)
    have main : ∀ k l : ℕ, k < l → l ≤ Fintype.card T → t k = t l →
        ∃ c, 0 < c ∧ c ≤ Fintype.card T ∧ t c = t 0 := fun k l hkl hl he => by
      refine ⟨l - k, by omega, by omega, ?_⟩
      have h1 := hmul M h k
      have hk : k ≤ k * M := Nat.le_mul_of_pos_right k hM
      have h2 := hshift _ _ he (k * M - k)
      have h3 := hshift _ _ h1 (l - k)
      rw [zero_add] at h3
      rw [← h3, ← h1]
      have e1 : k * M + (l - k) = l + (k * M - k) := by omega
      have e2 : k + (k * M - k) = k * M := by omega
      rw [e1, ← h2, e2]
    rcases lt_or_gt_of_ne (fun h => hxy (Fin.ext h) : (x : ℕ) ≠ y) with h1 | h1
    · exact main x y h1 (by omega) he
    · exact main y x h1 (by omega) he.symm
  obtain ⟨c, hc0, hc, hct⟩ := key
  obtain ⟨d, hd⟩ := Nat.dvd_factorial hc0 hc
  rw [hd, mul_comm c d, ← mul_assoc]
  exact hmul c hct _

/-! ### First-order congruences -/

section Congruence

variable {p : ℕ} [Fact p.Prime]

/-- Two pairs with congruent base points and congruent differences. -/
def Q4 (e : ℕ) (a b a' b' : ℤ_[p]) : Prop :=
  (p : ℤ_[p]) ^ e ∣ b - a ∧ (p : ℤ_[p]) ^ e ∣ b' - a' ∧ (p : ℤ_[p]) ^ 2 ∣ a' - a ∧
    (p : ℤ_[p]) ^ (e + 2) ∣ (b' - a') - (b - a)

theorem Q4.const (e : ℕ) (a : ℤ_[p]) : Q4 e a a a a := by
  unfold Q4
  simp

theorem Q4.add {e : ℕ} {a b a' b' c d c' d' : ℤ_[p]} (h : Q4 e a b a' b') (k : Q4 e c d c' d') :
    Q4 e (a + c) (b + d) (a' + c') (b' + d') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := k
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert dvd_add h1 k1 using 1; ring
  · convert dvd_add h2 k2 using 1; ring
  · convert dvd_add h3 k3 using 1; ring
  · convert dvd_add h4 k4 using 1; ring

theorem Q4.snd {e : ℕ} (he : 2 ≤ e) {a b a' b' : ℤ_[p]} (h : Q4 e a b a' b') :
    (p : ℤ_[p]) ^ 2 ∣ b' - b := by
  obtain ⟨h1, h2, h3, -⟩ := h
  have hp : (p : ℤ_[p]) ^ 2 ∣ (p : ℤ_[p]) ^ e := pow_dvd_pow _ he
  convert dvd_sub (dvd_add (hp.trans h2) h3) (hp.trans h1) using 1
  ring

theorem Q4.mul {e : ℕ} (he : 2 ≤ e) {a b a' b' c d c' d' : ℤ_[p]} (h : Q4 e a b a' b')
    (k : Q4 e c d c' d') : Q4 e (a * c) (b * d) (a' * c') (b' * d') := by
  have k5 := k.snd he
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := k
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert dvd_add (h1.mul_right d) (k1.mul_left a) using 1; ring
  · convert dvd_add (h2.mul_right d') (k2.mul_left a') using 1; ring
  · convert dvd_add (h3.mul_right c') (k3.mul_left a) using 1; ring
  · have h6 : (p : ℤ_[p]) ^ (e + 2) ∣ (b - a) * (d' - d) := by
      rw [pow_add]; exact mul_dvd_mul h1 k5
    have h7 : (p : ℤ_[p]) ^ (e + 2) ∣ (d - c) * (a' - a) := by
      rw [pow_add]; exact mul_dvd_mul k1 h3
    convert dvd_add (dvd_add (dvd_add (h4.mul_right d') h6) (k4.mul_left a')) h7 using 1
    ring

theorem Q4.inv {e : ℕ} (he : 2 ≤ e) {a b a' b' x y x' y' : ℤ_[p]} (h : Q4 e a b a' b')
    (ha : a * x = 1) (hb : b * y = 1) (ha' : a' * x' = 1) (hb' : b' * y' = 1) :
    Q4 e x y x' y' := by
  have h5 := h.snd he
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : y - x = (b - a) * (-(x * y)) := by linear_combination (-y) * ha + x * hb
  have e2 : y' - x' = (b' - a') * (-(x' * y')) := by linear_combination (-y') * ha' + x' * hb'
  have e3 : x' - x = (a' - a) * (-(x * x')) := by linear_combination (-x') * ha + x * ha'
  have e4 : y' - y = (b' - b) * (-(y * y')) := by linear_combination (-y') * hb + y * hb'
  have h6 : (p : ℤ_[p]) ^ 2 ∣ x * y - x' * y' := by
    have h7 : (p : ℤ_[p]) ^ 2 ∣ x' - x := e3 ▸ h3.mul_right _
    have h8 : (p : ℤ_[p]) ^ 2 ∣ y' - y := e4 ▸ h5.mul_right _
    convert dvd_add (h7.mul_right (-y')) (h8.mul_right (-x)) using 1
    ring
  refine ⟨e1 ▸ h1.mul_right _, e2 ▸ h2.mul_right _, e3 ▸ h3.mul_right _, ?_⟩
  have h9 : (p : ℤ_[p]) ^ (e + 2) ∣ (b - a) * (x * y - x' * y') := by
    rw [pow_add]; exact mul_dvd_mul h1 h6
  rw [e1, e2]
  convert dvd_add (h4.mul_right (-(x' * y'))) h9 using 1
  ring

theorem Q4.eval {ι : Type*} {e : ℕ} (he : 2 ≤ e) {v w v' w' : ι → ℤ_[p]}
    (h : ∀ i, Q4 e (v i) (w i) (v' i) (w' i)) (F : MvPolynomial ι ℤ_[p]) :
    Q4 e (MvPolynomial.eval v F) (MvPolynomial.eval w F) (MvPolynomial.eval v' F)
      (MvPolynomial.eval w' F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact Q4.const e a
  | add F G hF hG =>
    simp only [map_add]
    exact hF.add hG
  | mul_X F i hF =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hF.mul he (h i)

theorem Q4.diag {e : ℕ} {a b : ℤ_[p]} (h : (p : ℤ_[p]) ^ e ∣ b - a) : Q4 e a b a b :=
  ⟨h, h, by rw [sub_self]; exact dvd_zero _, by rw [sub_self]; exact dvd_zero _⟩

theorem toZModPow_eq_iff (n : ℕ) (a b : ℤ_[p]) :
    PadicInt.toZModPow n a = PadicInt.toZModPow n b ↔ (p : ℤ_[p]) ^ n ∣ b - a := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]

/-! ### Periods are bounded -/

theorem bounded_period {X ι : Type*} [Finite ι] (f : X → X) (s : X → ι → ℤ_[p])
    (hs : Function.Injective s)
    (hstep : ∀ e, 2 ≤ e → ∀ P Q P' Q' : X, (∀ i, Q4 e (s P i) (s Q i) (s P' i) (s Q' i)) →
      ∀ i, Q4 e (s (f P) i) (s (f Q) i) (s (f P') i) (s (f Q') i)) :
    ∃ N, 0 < N ∧ ∀ P ∈ Function.periodicPts f, f^[N] P = P := by
  classical
  have := Fintype.ofFinite ι
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  have hp0 : ∀ n : ℕ, (p : ℤ_[p]) ^ n ≠ 0 := fun n => pow_ne_zero n PadicInt.prime_p.ne_zero
  let T := (ι → ZMod (p ^ 2)) × (ι → ZMod (p ^ 2))
  refine ⟨(Fintype.card T)!, Nat.factorial_pos _, ?_⟩
  rintro P ⟨M₀, hM₀, hPM⟩
  set N := (Fintype.card T)! with hN
  have hPM' : f^[M₀] P = P := hPM
  -- the point returns modulo `p ^ 2`
  have hret : ∀ j i, (p : ℤ_[p]) ^ 2 ∣ s (f^[j * N] P) i - s P i := by
    intro j i
    let t : ℕ → T := fun k => (fun i => PadicInt.toZModPow 2 (s (f^[k] P) i), 0)
    have hdet : ∀ k l, t k = t l → t (k + 1) = t (l + 1) := fun k l hkl => by
      have h1 : ∀ i, Q4 2 (s (f^[k] P) i) (s (f^[l] P) i) (s (f^[k] P) i) (s (f^[l] P) i) :=
        fun i => Q4.diag ((toZModPow_eq_iff 2 _ _).1 (congrFun (congrArg Prod.fst hkl) i))
      have h2 := hstep 2 le_rfl _ _ _ _ h1
      refine Prod.ext (funext fun i => (toZModPow_eq_iff 2 _ _).2 ?_) rfl
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (h2 i).1
    have h0 : t M₀ = t 0 := by
      change (fun i => PadicInt.toZModPow 2 (s (f^[M₀] P) i), (0 : ι → ZMod (p ^ 2))) = _
      rw [hPM']
      rfl
    have h1 := seq_return t hdet hM₀ h0 j
    exact (toZModPow_eq_iff 2 _ _).1 (congrFun (congrArg Prod.fst h1.symm) i)
  by_contra hne
  set g := f^[N] with hg
  have hgM : Function.IsPeriodicPt g M₀ P := by
    change (f^[N])^[M₀] P = P
    rw [← Function.iterate_mul, mul_comm, Function.iterate_mul]
    exact Function.iterate_fixed hPM' N
  set m := Function.minimalPeriod g P with hm
  have hm0 : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts ⟨M₀, hM₀, hgM⟩
  have hgm : g^[m] P = P := Function.isPeriodicPt_minimalPeriod g P
  have hm1 : m ≠ 1 := fun h => by
    rw [h] at hgm
    exact hne hgm
  obtain ⟨m', hm'⟩ := Nat.minFac_dvd m
  set l := m.minFac with hl
  have hlp : l.Prime := Nat.minFac_prime hm1
  have hm'0 : 0 < m' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hm'; omega
  have hm'm : m' < m := by
    have := hlp.two_le
    nlinarith
  set K := m' * N with hK
  have hK0 : 0 < K := Nat.mul_pos hm'0 (Nat.factorial_pos _)
  have hgit : ∀ a, f^[a * N] P = g^[a] P := fun a => by
    rw [mul_comm, Function.iterate_mul]
  set B := f^[K] P with hB
  have hBP : B ≠ P := fun h => by
    rw [hB, hK, hgit] at h
    exact absurd (Function.IsPeriodicPt.minimalPeriod_le hm'0 h) (not_le.2 hm'm)
  have hKl : f^[K * l] P = P := by
    have e1 : K * l = m * N := by rw [hK, hm']; ring
    rw [e1, hgit, hgm]
  -- the exact order of the first difference
  have hex : ∃ n, ∃ i, ¬ (p : ℤ_[p]) ^ n ∣ s B i - s P i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hs.ne hBP)
    have h1 : FiniteMultiplicity (p : ℤ_[p]) (s B i - s P i) :=
      FiniteMultiplicity.of_prime_left PadicInt.prime_p (sub_ne_zero.2 hi)
    obtain ⟨n, hn⟩ := h1
    exact ⟨n + 1, i, hn⟩
  set n := Nat.find hex with hn
  obtain ⟨i₀, hi₀⟩ := Nat.find_spec hex
  have hn3 : 3 ≤ n := by
    by_contra h
    refine hi₀ ((pow_dvd_pow _ (by omega : Nat.find hex ≤ 2)).trans ?_)
    rw [hB, hK]
    exact hret m' i₀
  obtain ⟨e, hne'⟩ : ∃ e, n = e + 1 := ⟨n - 1, by omega⟩
  have he : 2 ≤ e := by omega
  have hdiv : ∀ i, (p : ℤ_[p]) ^ e ∣ s B i - s P i := fun i => by
    by_contra h
    exact Nat.find_min hex (by omega : e < Nat.find hex) ⟨i, h⟩
  have hdivk : ∀ k i, (p : ℤ_[p]) ^ e ∣ s (f^[k] B) i - s (f^[k] P) i := fun k => by
    induction k with
    | zero => exact hdiv
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hstep e he _ _ _ _ (fun i => Q4.diag (ih i)) i).1
  choose u hu using hdivk
  let t : ℕ → T := fun k =>
    (fun i => PadicInt.toZModPow 2 (s (f^[k] P) i), fun i => PadicInt.toZModPow 2 (u k i))
  have hdet : ∀ k l, t k = t l → t (k + 1) = t (l + 1) := fun k l hkl => by
    have h1 : ∀ i, Q4 e (s (f^[k] P) i) (s (f^[k] B) i) (s (f^[l] P) i) (s (f^[l] B) i) := by
      intro i
      refine ⟨⟨_, hu k i⟩, ⟨_, hu l i⟩,
        (toZModPow_eq_iff 2 _ _).1 (congrFun (congrArg Prod.fst hkl) i), ?_⟩
      rw [hu, hu, ← mul_sub, pow_add]
      exact mul_dvd_mul_left _ ((toZModPow_eq_iff 2 _ _).1 (congrFun (congrArg Prod.snd hkl) i))
    have h2 := hstep e he _ _ _ _ h1
    simp only [← Function.iterate_succ_apply' f] at h2
    refine Prod.ext (funext fun i => (toZModPow_eq_iff 2 _ _).2 (h2 i).2.2.1)
      (funext fun i => (toZModPow_eq_iff 2 _ _).2 ?_)
    have h3 := (h2 i).2.2.2
    rw [hu, hu, ← mul_sub, pow_add] at h3
    exact (mul_dvd_mul_iff_left (hp0 e)).1 h3
  have hBl : f^[K * l] B = B := by
    rw [hB, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hKl]
  have h0 : t (K * l) = t 0 := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change PadicInt.toZModPow 2 (s (f^[K * l] P) i) = PadicInt.toZModPow 2 (s P i)
      rw [hKl]
    · change PadicInt.toZModPow 2 (u (K * l) i) = PadicInt.toZModPow 2 (u 0 i)
      have h1 := hu (K * l) i
      have h2 := hu 0 i
      rw [hBl, hKl] at h1
      rw [Function.iterate_zero, id, id, h1] at h2
      rw [mul_left_cancel₀ (hp0 e) h2]
  have hall : ∀ j, (p : ℤ_[p]) ^ 2 ∣ u (K * j) i₀ - u 0 i₀ := fun j => by
    have h1 := seq_return t hdet (Nat.mul_pos hK0 hlp.pos) h0 (m' * j)
    have e1 : m' * j * (Fintype.card T)! = K * j := by rw [hK, hN]; ring
    rw [e1] at h1
    exact (toZModPow_eq_iff 2 _ _).1 (congrFun (congrArg Prod.snd h1.symm) i₀)
  have hsum : ∑ j ∈ Finset.range l, u (K * j) i₀ = 0 := by
    have h1 : ∑ j ∈ Finset.range l, (s (f^[K * (j + 1)] P) i₀ - s (f^[K * j] P) i₀) = 0 := by
      rw [Finset.sum_range_sub (fun j => s (f^[K * j] P) i₀), hKl, mul_zero]
      exact sub_self _
    have h2 : ∀ j, s (f^[K * (j + 1)] P) i₀ - s (f^[K * j] P) i₀ =
        (p : ℤ_[p]) ^ e * u (K * j) i₀ := fun j => by
      rw [← hu, hB, ← Function.iterate_add_apply, mul_add, mul_one]
    simp_rw [h2] at h1
    rw [← Finset.mul_sum] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hp0 e)
  have hlu : (p : ℤ_[p]) ^ 2 ∣ (l : ℤ_[p]) * u 0 i₀ := by
    have h1 : (p : ℤ_[p]) ^ 2 ∣ ∑ j ∈ Finset.range l, (u (K * j) i₀ - u 0 i₀) :=
      Finset.dvd_sum fun j _ => hall j
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      zero_sub, dvd_neg] at h1
    exact h1
  have hu0 : ¬ (p : ℤ_[p]) ∣ u 0 i₀ := fun h => by
    refine hi₀ ?_
    have h2 := hu 0 i₀
    rw [Function.iterate_zero, id, id] at h2
    rw [h2, ← hn, hne', pow_succ]
    exact mul_dvd_mul_left _ h
  have hl2 : (p : ℤ_[p]) ^ 2 ∣ (l : ℤ_[p]) :=
    PadicInt.prime_p.pow_dvd_of_dvd_mul_right 2 hu0 hlu
  have hl3 : p ^ 2 ∣ l := by
    have h1 := (PadicInt.pow_p_dvd_int_iff (p := p) 2 (l : ℤ)).1 (by exact_mod_cast hl2)
    exact_mod_cast h1
  rcases (Nat.dvd_prime hlp).1 hl3 with h | h
  · exact absurd h (Nat.one_lt_pow two_ne_zero (Fact.out : p.Prime).one_lt).ne'
  · exact Nat.Prime.not_prime_pow le_rfl (h ▸ hlp)

end Congruence

/-! ### Fixed points of homogeneous maps -/

section Fixed

open MvPolynomial

variable {ι : Type*} [Fintype ι]

/-- Forms of degree `d` without common zero. -/
def Good {R : Type*} [CommRing R] (F : ι → MvPolynomial ι R) (d : ℕ) : Prop :=
  (∀ i, (F i).IsHomogeneous d) ∧ ∀ i, X i ∈ (Ideal.span (Set.range F)).radical

omit [Fintype ι] in
theorem weight_one (a : ι →₀ ℕ) : Finsupp.weight 1 a = a.degree := by
  rw [Finsupp.degree_eq_weight_one]
  rfl

omit [Fintype ι] in
theorem component_mul {R : Type*} [CommRing R] {F : MvPolynomial ι R} {d : ℕ}
    (hF : F.IsHomogeneous d) (G : MvPolynomial ι R) (n : ℕ) :
    homogeneousComponent (n + d) (G * F) = homogeneousComponent n G * F := by
  conv_lhs => rw [← sum_homogeneousComponent G, Finset.sum_mul, map_sum]
  have h1 : ∀ k, homogeneousComponent (n + d) (homogeneousComponent k G * F) =
      if n = k then homogeneousComponent k G * F else 0 := fun k => by
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous k G).mul hF)]
    simp only [Nat.add_right_cancel_iff]
  simp_rw [h1]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero, zero_mul]
    rw [Finset.mem_range] at h
    omega

theorem finite_fixed {K : Type*} [Field K] {F : ι → MvPolynomial ι K} {d : ℕ} (hF : Good F d)
    (hd : 1 < d) : {w : ι → K | ∀ i, eval w (F i) = w i}.Finite := by
  classical
  obtain ⟨hhom, hrad⟩ := hF
  set Z := {w : ι → K | ∀ i, eval w (F i) = w i} with hZ
  choose n hn using hrad
  set q := ∑ i, n i with hq
  have hpow : ∀ i, ∃ h : ι → MvPolynomial ι K, (∀ j, (h j).IsHomogeneous q) ∧
      X i ^ (q + d) = ∑ j, h j * F j := fun i => by
    have h1 : (X i : MvPolynomial ι K) ^ (q + d) ∈ Ideal.span (Set.range F) :=
      Ideal.pow_mem_of_pow_mem _ (hn i)
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (Nat.le_add_right q d))
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    refine ⟨fun j => homogeneousComponent q (c j), fun j => homogeneousComponent_isHomogeneous _ _,
      ?_⟩
    have h2 := congrArg (homogeneousComponent (q + d)) hc
    rw [map_sum, homogeneousComponent_eq_self (isHomogeneous_X_pow i (q + d))] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun j _ => component_mul (hhom j) (c j) q
  let ev : MvPolynomial ι K →ₗ[K] (Z → K) :=
    { toFun := fun P w => eval w.1 P
      map_add' := fun P Q => by ext w; simp
      map_smul' := fun a P => by ext w; simp }
  have hev : ∀ P w, ev P w = eval w.1 P := fun _ _ => rfl
  set b := Fintype.card ι * (q + d) with hb
  have hfin : {m : ι →₀ ℕ | m.degree ≤ b}.Finite := Finsupp.finite_of_degree_le b
  let W : Submodule K (Z → K) :=
    Submodule.span K ((fun m : ι →₀ ℕ => ev (monomial m 1)) '' {m | m.degree ≤ b})
  have hWfin : Module.Finite K W := Module.Finite.span_of_finite K (hfin.image _)
  have hmon : ∀ k, ∀ m : ι →₀ ℕ, m.degree = k → ev (monomial m 1) ∈ W := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro m hm
      by_cases hk : m.degree ≤ b
      · exact Submodule.subset_span ⟨m, hk, rfl⟩
      have hi : ∃ i, q + d ≤ m i := by
        by_contra hcon
        push Not at hcon
        refine hk ?_
        rw [Finsupp.degree_eq_sum, hb, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
        exact Finset.sum_le_sum fun i _ => (hcon i).le
      obtain ⟨i, hi⟩ := hi
      obtain ⟨h, hh, hX⟩ := hpow i
      set m' := m - Finsupp.single i (q + d) with hm'
      have hmm : Finsupp.single i (q + d) + m' = m :=
        add_tsub_cancel_of_le (Finsupp.single_le_iff.2 hi)
      have hdeg : q + d + m'.degree = k := by
        rw [← hm, ← hmm, map_add, Finsupp.degree_single]
      set G := ∑ j, h j * X j * monomial m' (1 : K) with hG
      have hGh : G.IsHomogeneous (q + 1 + m'.degree) :=
        IsHomogeneous.sum _ _ _ fun j _ =>
          ((hh j).mul (isHomogeneous_X K j)).mul (isHomogeneous_monomial 1 rfl)
      have heq : ev (monomial m 1) = ev G := by
        ext w
        have h1 : (monomial m (1 : K)) = X i ^ (q + d) * monomial m' 1 := by
          rw [X_pow_eq_monomial, monomial_mul, hmm, one_mul]
        rw [hev, hev, h1, hX, hG, Finset.sum_mul, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul, eval_X]
        rw [w.2 j]
      rw [heq, as_sum G, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have h2 : a.degree = q + 1 + m'.degree := by
        exact (weight_one a).symm.trans (hGh (mem_support_iff.1 ha))
      have h3 : monomial a (coeff a G) = coeff a G • monomial a (1 : K) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [h3, map_smul]
      exact W.smul_mem _ (ih _ (by omega) a h2)
  have hroot : ∀ i, ∃ P : Polynomial K, P ≠ 0 ∧ ∀ w ∈ Z, P.eval (w i) = 0 := by
    intro i
    by_contra hcon
    push Not at hcon
    let L : Polynomial K →ₗ[K] (Z → K) :=
      { toFun := fun P w => P.eval (w.1 i)
        map_add' := fun P Q => by ext w; simp
        map_smul' := fun a P => by ext w; simp }
    have hL : ∀ P, L P ∈ W := fun P => by
      induction P using Polynomial.induction_on' with
      | add P Q hP hQ => rw [map_add]; exact W.add_mem hP hQ
      | monomial k a =>
        have h1 : L (Polynomial.monomial k a) = a • ev (monomial (Finsupp.single i k) 1) := by
          ext w
          change Polynomial.eval (w.1 i) (Polynomial.monomial k a) =
            a * eval w.1 (monomial (Finsupp.single i k) 1)
          rw [Polynomial.eval_monomial, ← X_pow_eq_monomial, map_pow, eval_X]
        rw [h1]
        exact W.smul_mem _ (hmon _ _ rfl)
    have hinj : Function.Injective (L.codRestrict W hL) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro P hP
      by_contra hP0
      obtain ⟨w, hw, hw2⟩ := hcon P hP0
      exact hw2 (congrFun (congrArg Subtype.val hP) ⟨w, hw⟩)
    exact Polynomial.not_finite (Module.Finite.of_injective _ hinj)
  choose P hP0 hP using hroot
  refine (Set.Finite.pi' fun i => (P i).roots.toFinset.finite_toSet).subset ?_
  intro w hw i
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hP0 i)]
  exact hP i w hw

/-- The forms of an iterate. -/
noncomputable def iter {R : Type*} [CommRing R] (F : ι → MvPolynomial ι R) :
    ℕ → ι → MvPolynomial ι R
  | 0 => X
  | n + 1 => fun i => aeval (iter F n) (F i)

omit [Fintype ι] in
theorem good_iter {R : Type*} [CommRing R] {F : ι → MvPolynomial ι R} {d : ℕ} (hF : Good F d) :
    ∀ n, Good (iter F n) (d ^ n)
  | 0 => ⟨fun i => by rw [pow_zero]; exact isHomogeneous_X R i,
      fun i => Ideal.le_radical (Ideal.subset_span ⟨i, rfl⟩)⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := good_iter hF n
    refine ⟨fun i => by rw [pow_succ]; exact (hF.1 i).aeval _ h1, fun i => ?_⟩
    have h3 : Ideal.span (Set.range (iter F n)) ≤ (Ideal.span (Set.range (iter F (n + 1)))).radical := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := hF.2 j
      refine ⟨k, ?_⟩
      have h4 : Ideal.span (Set.range F) ≤
          (Ideal.span (Set.range (iter F (n + 1)))).comap (aeval (R := R) (iter F n)) := by
        rw [Ideal.span_le]
        rintro _ ⟨l, rfl⟩
        exact Ideal.subset_span ⟨l, rfl⟩
      have h5 := h4 hk
      rw [Ideal.mem_comap, map_pow, aeval_X] at h5
      exact h5
    have h6 := Ideal.radical_mono h3 (h2 i)
    rwa [Ideal.radical_idem] at h6

omit [Fintype ι] in
theorem eval_iter {R : Type*} [CommRing R] (F : ι → MvPolynomial ι R) (w : ι → R) :
    ∀ n, (fun i => eval w (iter F n i)) = (fun v i => eval v (F i))^[n] w
  | 0 => by
    funext i
    exact eval_X i
  | n + 1 => by
    rw [Function.iterate_succ_apply', ← eval_iter F w n]
    funext i
    change eval w (aeval (iter F n) (F i)) = eval (fun j => eval w (iter F n j)) (F i)
    rw [aeval_def, ← eval₂_id, ← eval₂_id, ← coe_eval₂Hom, ← coe_eval₂Hom, ← coe_eval₂Hom]
    rw [← RingHom.comp_apply]
    congr 1
    refine ringHom_ext (fun a => ?_) fun j => ?_
    · simp [algebraMap_eq]
    · simp

omit [Fintype ι] in
theorem eval_smul_of_homogeneous {K : Type*} [Field K] {F : MvPolynomial ι K} {d : ℕ}
    (hF : F.IsHomogeneous d) (c : K) (w : ι → K) : eval (c • w) F = c ^ d * eval w F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : m.degree = d := by
    exact (weight_one m).symm.trans (hF (mem_support_iff.1 hm))
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum]
  have h2 : ∑ i ∈ m.support, m i = d := h1
  rw [h2]
  ring

end Fixed

/-! ### Projective points -/

section Projective

open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {r d : ℕ}

theorem not_isUnit_iff (z : ℤ_[p]) : ¬ IsUnit z ↔ (p : ℤ_[p]) ∣ z := by
  rw [PadicInt.isUnit_iff, ← PadicInt.norm_lt_one_iff_dvd]
  exact ⟨fun h => lt_of_le_of_ne (PadicInt.norm_le_one z) h, fun h => h.ne⟩

theorem exists_rep (P : Projectivization ℚ_[p] (Fin (r + 1) → ℚ_[p])) :
    ∃ (v : Fin (r + 1) → ℤ_[p]) (h : (fun i => (v i : ℚ_[p])) ≠ 0) (i : Fin (r + 1)),
      P = Projectivization.mk ℚ_[p] _ h ∧ v i = 1 ∧ ∀ j < i, (p : ℤ_[p]) ∣ v j := by
  classical
  induction P using Projectivization.ind with
  | h x hx =>
    have hne : (Finset.univ.filter fun i => ∀ j, ‖x j‖ ≤ ‖x i‖).Nonempty := by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖x i‖
      exact ⟨i, by simpa using hi⟩
    set i := (Finset.univ.filter fun i => ∀ j, ‖x j‖ ≤ ‖x i‖).min' hne with hi
    have hi1 : ∀ j, ‖x j‖ ≤ ‖x i‖ := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    have hi0 : x i ≠ 0 := fun h => hx (funext fun j => by
      have := hi1 j
      rw [h, norm_zero] at this
      exact norm_le_zero_iff.1 this)
    have hpos : 0 < ‖x i‖ := norm_pos_iff.2 hi0
    have hle : ∀ j, ‖x j / x i‖ ≤ 1 := fun j => by
      rw [norm_div]
      exact div_le_one_of_le₀ (hi1 j) hpos.le
    let v : Fin (r + 1) → ℤ_[p] := fun j => ⟨x j / x i, hle j⟩
    have hv : ∀ j, (v j : ℚ_[p]) = x j / x i := fun j => rfl
    have hvi : v i = 1 := Subtype.ext (div_self hi0)
    have hv0 : (fun j => (v j : ℚ_[p])) ≠ 0 := fun h => by
      have h1 := congrFun h i
      simp only [hvi] at h1
      exact one_ne_zero h1
    refine ⟨v, hv0, i, ?_, hvi, fun j hj => ?_⟩
    · rw [Projectivization.mk_eq_mk_iff']
      refine ⟨x i, funext fun j => ?_⟩
      change x i * (x j / x i) = x j
      field_simp
    · rw [← PadicInt.norm_lt_one_iff_dvd]
      change ‖x j / x i‖ < 1
      rw [norm_div, div_lt_one hpos]
      by_contra hcon
      have h1 : j ∈ Finset.univ.filter fun i => ∀ j, ‖x j‖ ≤ ‖x i‖ :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, fun k => (hi1 k).trans (not_lt.1 hcon)⟩
      exact absurd (Finset.min'_le _ _ h1) (not_le.2 hj)

/-- Normalized integral coordinates. -/
noncomputable def rep (P : Projectivization ℚ_[p] (Fin (r + 1) → ℚ_[p])) : Fin (r + 1) → ℤ_[p] :=
  (exists_rep P).choose

theorem rep_ne (P : Projectivization ℚ_[p] (Fin (r + 1) → ℚ_[p])) :
    (fun i => (rep P i : ℚ_[p])) ≠ 0 := (exists_rep P).choose_spec.choose

/-- The index of the normalized coordinate. -/
noncomputable def idx (P : Projectivization ℚ_[p] (Fin (r + 1) → ℚ_[p])) : Fin (r + 1) :=
  (exists_rep P).choose_spec.choose_spec.choose

theorem mk_rep (P : Projectivization ℚ_[p] (Fin (r + 1) → ℚ_[p])) :
    P = Projectivization.mk ℚ_[p] _ (rep_ne P) :=
  (exists_rep P).choose_spec.choose_spec.choose_spec.1

theorem rep_idx (P : Projectivization ℚ_[p] (Fin (r + 1) → ℚ_[p])) : rep P (idx P) = 1 :=
  (exists_rep P).choose_spec.choose_spec.choose_spec.2.1

theorem rep_lt (P : Projectivization ℚ_[p] (Fin (r + 1) → ℚ_[p])) :
    ∀ j < idx P, (p : ℤ_[p]) ∣ rep P j :=
  (exists_rep P).choose_spec.choose_spec.choose_spec.2.2

theorem rep_injective :
    Function.Injective (rep : Projectivization ℚ_[p] (Fin (r + 1) → ℚ_[p]) → _) := fun P Q h => by
  rw [mk_rep P, mk_rep Q, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul, h]⟩

variable (Φ : ProjectiveEndomorphism p r d)

theorem evaluate_ne {v : Fin (r + 1) → ℚ_[p]} (hv : v ≠ 0) : Φ.evaluate v ≠ 0 := by
  intro h
  apply hv
  funext i
  obtain ⟨n, hn⟩ := Φ.noBasePoints i
  have hspan : Ideal.span (Set.range Φ.forms) ≤
      RingHom.ker (eval₂Hom (algebraMap ℤ_[p] ℚ_[p]) v) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact congrFun h i
  have hz := hspan hn
  rw [RingHom.mem_ker, map_pow, eval₂Hom_X'] at hz
  refine (pow_eq_zero_iff fun h0 => ?_).1 hz
  rw [h0, pow_zero] at hz
  exact one_ne_zero hz

theorem onRationalPoints_mk {v : Fin (r + 1) → ℚ_[p]} (hv : v ≠ 0) :
    Φ.onRationalPoints (Projectivization.mk ℚ_[p] v hv) =
      Projectivization.mk ℚ_[p] (Φ.evaluate v) (evaluate_ne Φ hv) := rfl

theorem evaluate_coe (v : Fin (r + 1) → ℤ_[p]) (i : Fin (r + 1)) :
    Φ.evaluate (fun i => (v i : ℚ_[p])) i = ((eval v (Φ.forms i) : ℤ_[p]) : ℚ_[p]) := by
  have h := eval₂_comp_left (algebraMap ℤ_[p] ℚ_[p]) (RingHom.id ℤ_[p]) v (Φ.forms i)
  rw [RingHom.comp_id] at h
  exact h.symm

theorem exists_unit {v : Fin (r + 1) → ℤ_[p]} {i : Fin (r + 1)} (hv : v i = 1) :
    ∃ j, ¬ (p : ℤ_[p]) ∣ eval v (Φ.forms j) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hn⟩ := Φ.noBasePoints i
  have hspan : Ideal.span (Set.range Φ.forms) ≤
      (Ideal.span {(p : ℤ_[p])}).comap (eval v) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact Ideal.mem_span_singleton.2 (hcon j)
  have h1 := hspan hn
  rw [Ideal.mem_comap, map_pow, eval_X, hv, one_pow, Ideal.mem_span_singleton] at h1
  exact PadicInt.prime_p.not_dvd_one h1

theorem step (P : Projectivization ℚ_[p] (Fin (r + 1) → ℚ_[p])) :
    (∀ j, eval (rep P) (Φ.forms j) =
      eval (rep P) (Φ.forms (idx (Φ.onRationalPoints P))) * rep (Φ.onRationalPoints P) j) ∧
    IsUnit (eval (rep P) (Φ.forms (idx (Φ.onRationalPoints P)))) := by
  set Q := Φ.onRationalPoints P with hQ
  have h1 : Projectivization.mk ℚ_[p] _ (evaluate_ne Φ (rep_ne P)) =
      Projectivization.mk ℚ_[p] _ (rep_ne Q) :=
    (onRationalPoints_mk Φ (rep_ne P)).symm.trans
      ((congrArg Φ.onRationalPoints (mk_rep P).symm).trans (mk_rep Q))
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 h1
  have h2 : ∀ j, a * (rep Q j : ℚ_[p]) = ((eval (rep P) (Φ.forms j) : ℤ_[p]) : ℚ_[p]) := fun j => by
    rw [← evaluate_coe]
    exact congrFun ha j
  have h3 : a = ((eval (rep P) (Φ.forms (idx Q)) : ℤ_[p]) : ℚ_[p]) := by
    rw [← h2, rep_idx, PadicInt.coe_one, mul_one]
  have h4 : ∀ j, eval (rep P) (Φ.forms j) = eval (rep P) (Φ.forms (idx Q)) * rep Q j := fun j => by
    refine Subtype.ext ?_
    rw [← h2 j, h3]
    rfl
  refine ⟨h4, ?_⟩
  obtain ⟨j, hj⟩ := exists_unit Φ (rep_idx P)
  by_contra hcon
  rw [not_isUnit_iff] at hcon
  exact hj (by rw [h4 j]; exact hcon.mul_right _)

theorem idx_le {P Q : Projectivization ℚ_[p] (Fin (r + 1) → ℚ_[p])}
    (h : ∀ j, (p : ℤ_[p]) ∣ eval (rep Q) (Φ.forms j) - eval (rep P) (Φ.forms j)) :
    idx (Φ.onRationalPoints Q) ≤ idx (Φ.onRationalPoints P) := by
  by_contra hcon
  have h1 := rep_lt (Φ.onRationalPoints Q) _ (not_le.1 hcon)
  have h2 := (step Φ Q).1 (idx (Φ.onRationalPoints P))
  have h3 := (step Φ P).2
  refine (not_isUnit_iff _).2 ?_ h3
  have h4 := h (idx (Φ.onRationalPoints P))
  rw [h2] at h4
  exact (dvd_sub_right (h1.mul_left _)).1 h4

theorem step_Q4 {e : ℕ} (he : 2 ≤ e) (P Q P' Q' : Projectivization ℚ_[p] (Fin (r + 1) → ℚ_[p]))
    (h : ∀ i, Q4 e (rep P i) (rep Q i) (rep P' i) (rep Q' i)) (i : Fin (r + 1)) :
    Q4 e (rep (Φ.onRationalPoints P) i) (rep (Φ.onRationalPoints Q) i)
      (rep (Φ.onRationalPoints P') i) (rep (Φ.onRationalPoints Q') i) := by
  have hF := fun j => Q4.eval he h (Φ.forms j)
  have hpe : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ e := dvd_pow_self _ (by omega)
  have hp2 : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ 2 := dvd_pow_self _ two_ne_zero
  have hsymm : ∀ {a b : ℤ_[p]}, (p : ℤ_[p]) ∣ b - a → (p : ℤ_[p]) ∣ a - b := fun {a b} h => by
    rw [← neg_sub]
    exact (dvd_neg).2 h
  have e1 : idx (Φ.onRationalPoints Q) = idx (Φ.onRationalPoints P) :=
    le_antisymm (idx_le Φ fun j => hpe.trans (hF j).1)
      (idx_le Φ fun j => hsymm (hpe.trans (hF j).1))
  have e2 : idx (Φ.onRationalPoints P') = idx (Φ.onRationalPoints P) :=
    le_antisymm (idx_le Φ fun j => hp2.trans (hF j).2.2.1)
      (idx_le Φ fun j => hsymm (hp2.trans (hF j).2.2.1))
  have e3 : idx (Φ.onRationalPoints Q') = idx (Φ.onRationalPoints P) := by
    rw [← e2]
    exact le_antisymm (idx_le Φ fun j => hpe.trans (hF j).2.1)
      (idx_le Φ fun j => hsymm (hpe.trans (hF j).2.1))
  obtain ⟨a1, b1⟩ := step Φ P
  obtain ⟨a2, b2⟩ := step Φ Q
  obtain ⟨a3, b3⟩ := step Φ P'
  obtain ⟨a4, b4⟩ := step Φ Q'
  rw [e1] at a2 b2
  rw [e2] at a3 b3
  rw [e3] at a4 b4
  obtain ⟨c1, hc1⟩ := b1.exists_right_inv
  obtain ⟨c2, hc2⟩ := b2.exists_right_inv
  obtain ⟨c3, hc3⟩ := b3.exists_right_inv
  obtain ⟨c4, hc4⟩ := b4.exists_right_inv
  have h5 := (hF i).mul he ((hF (idx (Φ.onRationalPoints P))).inv he hc1 hc2 hc3 hc4)
  have key : ∀ {x y z c : ℤ_[p]}, x = y * z → y * c = 1 → x * c = z := fun {x y z c} h1 h2 => by
    rw [h1]
    linear_combination z * h2
  rwa [key (a1 i) hc1, key (a2 i) hc2, key (a3 i) hc3, key (a4 i) hc4] at h5

theorem iterate_mk {v : Fin (r + 1) → ℚ_[p]} (hv : v ≠ 0) : ∀ n, ∃ h : Φ.evaluate^[n] v ≠ 0,
    Φ.onRationalPoints^[n] (Projectivization.mk ℚ_[p] v hv) = Projectivization.mk ℚ_[p] _ h
  | 0 => ⟨hv, rfl⟩
  | n + 1 => by
    obtain ⟨h, h'⟩ := iterate_mk hv n
    have h2 := evaluate_ne Φ h
    have e1 : Φ.evaluate^[n + 1] v = Φ.evaluate (Φ.evaluate^[n] v) :=
      Function.iterate_succ_apply' _ _ _
    refine ⟨e1 ▸ h2, ?_⟩
    rw [Function.iterate_succ_apply', h', onRationalPoints_mk]
    congr 1
    exact e1.symm

theorem finite_fixedPoints (hd : 1 < d) {N : ℕ} (hN : 0 < N) :
    {P | Φ.onRationalPoints^[N] P = P}.Finite := by
  classical
  let K := AlgebraicClosure ℚ_[p]
  let c : ℚ_[p] →+* K := algebraMap ℚ_[p] K
  have hc : Function.Injective c := c.injective
  let F : Fin (r + 1) → MvPolynomial (Fin (r + 1)) K :=
    fun i => map (c.comp (algebraMap ℤ_[p] ℚ_[p])) (Φ.forms i)
  have hF : Good F d := by
    refine ⟨fun i => (Φ.homogeneous i).map _, fun i => ?_⟩
    obtain ⟨n, hn⟩ := Φ.noBasePoints i
    refine ⟨n, ?_⟩
    have h1 : Ideal.span (Set.range Φ.forms) ≤
        (Ideal.span (Set.range F)).comap (map (c.comp (algebraMap ℤ_[p] ℚ_[p]))) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ⟨j, rfl⟩
    have h2 := h1 hn
    rwa [Ideal.mem_comap, map_pow, map_X] at h2
  have hD : 1 < d ^ N := Nat.one_lt_pow hN.ne' hd
  have hfin := finite_fixed (good_iter hF N) hD
  have hcomm : ∀ v : Fin (r + 1) → ℚ_[p],
      (fun i => eval (c ∘ v) (F i)) = c ∘ Φ.evaluate v := fun v => by
    funext i
    change eval (c ∘ v) (map _ (Φ.forms i)) = c (eval₂ (algebraMap ℤ_[p] ℚ_[p]) v (Φ.forms i))
    rw [eval_map, eval₂_comp_left]
  have hcommN : ∀ n, ∀ v : Fin (r + 1) → ℚ_[p],
      (fun w i => eval w (F i))^[n] (c ∘ v) = c ∘ Φ.evaluate^[n] v := fun n v => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hcomm]
  have hex : ∀ P : Projectivization ℚ_[p] (Fin (r + 1) → ℚ_[p]), Φ.onRationalPoints^[N] P = P →
      ∃ (v : Fin (r + 1) → ℚ_[p]) (hv : v ≠ 0) (μ : K), P = Projectivization.mk ℚ_[p] v hv ∧
        μ ≠ 0 ∧ ∀ i, eval (μ • (c ∘ v)) (iter F N i) = (μ • (c ∘ v)) i := by
    intro P
    induction P using Projectivization.ind with
    | h v hv =>
      intro hP
      obtain ⟨h, h'⟩ := iterate_mk Φ hv N
      rw [h'] at hP
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 hP
      have ha0 : a ≠ 0 := fun h0 => h (by rw [← ha, h0, zero_smul])
      obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c a)⁻¹ (by omega : 0 < d ^ N - 1)
      have hca : c a ≠ 0 := (map_ne_zero c).2 ha0
      have hμ0 : μ ≠ 0 := fun h0 => by
        rw [h0, zero_pow (by omega)] at hμ
        exact inv_ne_zero hca hμ.symm
      refine ⟨v, hv, μ, rfl, hμ0, fun i => ?_⟩
      rw [eval_smul_of_homogeneous ((good_iter hF N).1 i)]
      have h1 := congrFun (eval_iter F (c ∘ v) N) i
      rw [hcommN N v, ← ha] at h1
      have h2 : eval (c ∘ v) (iter F N i) = c a * c (v i) := by
        refine h1.trans ?_
        change c (a * v i) = _
        exact map_mul c _ _
      rw [h2]
      change μ ^ d ^ N * (c a * c (v i)) = μ * c (v i)
      have h3 : μ ^ d ^ N = μ ^ (d ^ N - 1) * μ := by
        rw [← pow_succ]
        congr 1
        omega
      rw [h3, hμ]
      linear_combination μ * c (v i) * inv_mul_cancel₀ hca
  choose! v hv μ hP hμ hfix using hex
  refine Set.Finite.of_finite_image (f := fun P => μ P • (c ∘ v P)) (hfin.subset ?_) ?_
  · rintro _ ⟨P, hPf, rfl⟩
    exact hfix P hPf
  · intro P hPf Q hQf hPQ
    have hPQ' : ∀ i, μ P * c (v P i) = μ Q * c (v Q i) := fun i => congrFun hPQ i
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hv Q hQf)
    have hi' : v Q i ≠ 0 := hi
    rw [hP P hPf, hP Q hQf, Projectivization.mk_eq_mk_iff']
    refine ⟨v P i / v Q i, funext fun j => ?_⟩
    change v P i / v Q i * v Q j = v P j
    have h1 : v P i * v Q j = v P j * v Q i := by
      apply hc
      rw [map_mul, map_mul]
      refine mul_left_cancel₀ (hμ P hPf) ?_
      linear_combination c (v Q j) * hPQ' i - c (v Q i) * hPQ' j
    field_simp
    linear_combination h1

end Projective

theorem main_proof : type_of% @OMA.S_mo_192327.main := by
  intro p _ r d hd Φ
  obtain ⟨N, hN, h⟩ := bounded_period Φ.onRationalPoints rep rep_injective
    fun e he P Q P' Q' => step_Q4 Φ he P Q P' Q'
  exact (finite_fixedPoints Φ hd hN).subset h

end PadicPeriodic

theorem OMA.solution : type_of% @OMA.S_mo_192327.main := PadicPeriodic.main_proof
