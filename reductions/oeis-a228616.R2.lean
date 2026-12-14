import OMAStatements.S_oeis_a228616

-- Reduction of Sun's prime-indicator Hankel conjecture, credited to @vick33.
-- The all-field normal-index theorem and the quadratic Frobenius bound are unconditional.
open Polynomial Finset Matrix
namespace HankelNormal
variable {K : Type*} [Field K]

/-- Every field has infinitely many nonsingular prime-indicator Hankel minors. Each
positive nonsingular order has an expressly bounded successor. No nonzero polynomial
annihilates all shifts, and nonsingular minors are precisely those with trivial kernel. -/
theorem prime_hankel_facts :
    (∀ N : ℕ, ∃ n>N, (Matrix.of (fun i j : Fin n => if Nat.Prime (2*(i.val+j.val)+3) then (1:K) else 0)).det≠0) ∧
    (∀ r : ℕ, 0<r → (Matrix.of (fun i j : Fin r => if Nat.Prime (2*(i.val+j.val)+3) then (1:K) else 0)).det≠0 →
       ∃ n, r<n ∧ n≤2*(primorial (2*r+3)+r)+4 ∧ (Matrix.of (fun i j : Fin n => if Nat.Prime (2*(i.val+j.val)+3) then (1:K) else 0)).det≠0) ∧
    (∀ P : K[X], P≠0 → ∃ k : ℕ, (∑ i : Fin (P.natDegree+1), (fun i : ℕ => if Nat.Prime (2*i+3) then (1:K) else 0) (k+i.val) * P.coeff i)≠0) ∧
    (∀ r : ℕ, 0<r → ((Matrix.of (fun i j : Fin r => if Nat.Prime (2*(i.val+j.val)+3) then (1:K) else 0)).det≠0 ↔
       ∀ P : K[X], P.natDegree<r → (∀ k<r, (∑ i : Fin (P.natDegree+1), (fun i : ℕ => if Nat.Prime (2*i+3) then (1:K) else 0) (k+i.val) * P.coeff i)=0) → P=0)) ∧
    (∀ r B : ℕ, (∀ P : K[X], P.Monic → P.natDegree≤r →
        ∃ k≤B, (∑ i : Fin (P.natDegree+1), (if Nat.Prime (2*(k+i.val)+3) then (1:K) else 0)*P.coeff i)≠0) →
      ∃ n>r, n≤B+1 ∧ (Matrix.of (fun i j : Fin n => if Nat.Prime (2*(i.val+j.val)+3) then (1:K) else 0)).det≠0) := by
  classical
  let H (s : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K := fun i j => s (i.val+j.val)

  let moment (s : ℕ → K) (k : ℕ) : K[X] →ₗ[K] K :=
    Polynomial.lsum fun i => s (k+i) • (LinearMap.id : K →ₗ[K] K)

  have moment_mono (s : ℕ → K) (k i : ℕ) (c : K) :
      moment s k (monomial i c) = s (k+i)*c := by
    simp [moment, Polynomial.lsum_apply, Polynomial.sum_monomial_index]

  have moment_mul (s : ℕ → K) (k : ℕ) (P Q : K[X]) :
      moment s k (P*Q) = moment (fun j => moment s j Q) k P := by
    induction P using Polynomial.induction_on' with
    | add P R hP hR => simp [add_mul, hP, hR]
    | monomial i c =>
      induction Q using Polynomial.induction_on' with
      | add Q R hQ hR => simp_all [mul_add,add_mul]
      | monomial j d =>
        simp [monomial_mul_monomial, moment_mono, Nat.add_assoc]; ring

  have moment_fin (s : ℕ → K) (k r : ℕ) (P : K[X]) (h : P.natDegree < r) :
      moment s k P = ∑ i : Fin r, s (k+i.val) * P.coeff i := by
    conv_lhs => rw [P.as_sum_range' r h]
    rw [map_sum, ← Fin.sum_univ_eq_sum_range (fun j => (moment s k) (monomial j (P.coeff j)))]
    simp [moment_mono]

  have moment_zero_prefix (s : ℕ → K) (k : ℕ) (P : K[X])
      (h : ∀ i ≤ P.natDegree, s (k+i) = 0) : moment s k P = 0 := by
    rw [moment_fin s k (P.natDegree+1) P (by omega)]
    exact sum_eq_zero fun i _ => by rw [h _ (by have := i.isLt; omega), zero_mul]

  have moment_first (s : ℕ → K) (k : ℕ) (P : K[X])
      (h : ∀ i < P.natDegree, s (k+i) = 0) :
      moment s k P = s (k+P.natDegree)*P.leadingCoeff := by
    rw [moment_fin s k (P.natDegree+1) P (by omega), Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc, coeff_natDegree]
    have hz : (∑ i : Fin P.natDegree, s (k+i.val)*P.coeff i) = 0 :=
      sum_eq_zero fun i _ => by rw [h _ i.isLt, zero_mul]
    rw [hz, zero_add]

  have kernel_forward (s : ℕ → K) {r : ℕ} (h : (H s r).det ≠ 0)
      (Q : K[X]) (hQ : Q.natDegree < r) (hz : ∀ i < r, moment s i Q = 0) : Q = 0 := by
    let c (i : Fin r) := Q.coeff i
    have hc : (H s r) *ᵥ c = 0 := by
      funext i
      exact (moment_fin s i r Q hQ).symm.trans (hz _ i.isLt)
    have hc0 : c = 0 := (Matrix.mulVec_injective_of_det_ne_zero h) (by rwa [Matrix.mulVec_zero])
    ext i
    by_cases hi : i < r
    · simpa [c] using congrFun hc0 ⟨i,hi⟩
    · rw [coeff_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

  let enc {r : ℕ} (c : Fin r → K) : K[X] := ∑ i : Fin r, monomial i.val (c i)

  have enc_coeff {r : ℕ} (c : Fin r → K) (i : Fin r) : (enc c).coeff i = c i := by
    classical
    simp [enc, finsetSum_coeff, coeff_monomial, Fin.val_inj]

  have enc_deg {r : ℕ} (c : Fin r → K) (hr : 0 < r) : (enc c).natDegree < r := by
    by_cases hn : enc c = 0
    · simpa [hn] using hr
    apply (natDegree_lt_iff_degree_lt hn).mpr
    
    apply (degree_lt_iff_coeff_zero _ _).mpr
    intro i hi
    simp only [enc, finsetSum_coeff, coeff_monomial]
    apply sum_eq_zero
    intro j hj
    rw [if_neg (by have := j.isLt; omega)]

  have kernel_backward (s : ℕ → K) {r : ℕ} (hr : 0<r)
      (h : ∀ Q : K[X], Q.natDegree<r → (∀ i<r, moment s i Q=0) → Q=0) :
      (H s r).det ≠ 0 := by
    apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det (H s r)).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro c d hcd
    let v := c-d
    have hv : (H s r)*ᵥv=0 := by simp [v, Matrix.mulVec_sub, hcd]
    have hP := h (enc v) (enc_deg v hr) (fun i hi => by
      rw [moment_fin s i r (enc v) (enc_deg v hr)]
      simp_rw [enc_coeff]
      exact congrFun hv ⟨i,hi⟩)
    funext i
    have hz := congrArg (fun p : K[X] => p.coeff i) hP
    simpa [enc_coeff, v, sub_eq_zero] using hz

  have predictor (s : ℕ → K) {r : ℕ} (hr : 0<r) (hn : (H s r).det ≠ 0) :
      ∃ P : K[X], P.Monic ∧ P.natDegree=r ∧ ∀ i<r, moment s i P=0 := by
    let A := H s r
    let b (i : Fin r) := s (i.val+r)
    let c := A⁻¹ *ᵥ b
    have hc : A *ᵥ c = b := by
      rw [show c = A⁻¹ *ᵥ b from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hn), Matrix.one_mulVec]
    let P := (X:K[X])^r - enc c
    have hd : P.natDegree = r := by
      rw [show P = (X:K[X])^r - enc c from rfl, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
      simpa using enc_deg c hr
    refine ⟨P, ?_, hd, ?_⟩
    · change P.coeff P.natDegree = 1
      rw [hd]; dsimp [P]
      rw [coeff_sub, coeff_X_pow, if_pos rfl, coeff_eq_zero_of_natDegree_lt (enc_deg c hr), sub_zero]
    · intro i hi
      change moment s i ((X:K[X])^r - enc c) = 0
      rw [map_sub, ← monomial_one_right_eq_X_pow, moment_mono, mul_one, moment_fin s i r _ (enc_deg c hr)]
      simp_rw [enc_coeff]
      exact sub_eq_zero.mpr (congrFun hc ⟨i,hi⟩).symm

  /- If the monic predictor first fails at index j, the next invertible leading Hankel
  minor has order j+1. All intervening orders have zero determinant. -/
  have first_error (s : ℕ → K) {r j : ℕ} (hr : 0<r) (hn : (H s r).det≠0)
      (P : K[X]) (hm : P.Monic) (hd : P.natDegree=r)
      (hj : r≤j) (hz : ∀ i<j, moment s i P=0) (hnz : moment s j P≠0) :
      (H s (j+1)).det≠0 ∧ ∀ k, r<k → k≤j → (H s k).det=0 := by
    constructor
    · apply kernel_backward s (by omega)
      intro Q hQ hker
      let A := Q /ₘ P
      let B := Q %ₘ P
      have hsplit : Q = B + A*P := by simpa [A,B,mul_comm] using (modByMonic_add_div Q P).symm
      have hA : A.natDegree ≤ j-r := by
        rw [show A=Q /ₘ P from rfl,natDegree_divByMonic Q hm,hd]; omega
      have hone : P ≠ 1 := by intro h; rw [h, natDegree_one] at hd; omega
      have hB : B.natDegree < r := by rw [← hd]; exact natDegree_modByMonic_lt Q hm hone
      have hB0 : B=0 := by
        apply kernel_forward s hn _ hB
        intro i hi
        have hk := hker i (by omega)
        rw [hsplit, map_add, moment_mul, moment_zero_prefix (fun t => moment s t P) i A] at hk
        · simpa using hk
        · intro t ht; exact hz _ (by omega)
      rw [hB0,zero_add] at hsplit
      by_cases hA0 : A=0
      · simp [hsplit,hA0]
      have hix : j-A.natDegree < j+1 := by omega
      have hk := hker (j-A.natDegree) hix
      rw [hsplit, moment_mul, moment_first (fun t => moment s t P) (j-A.natDegree) A] at hk
      · rw [Nat.sub_add_cancel (by omega)] at hk
        exact False.elim ((mul_ne_zero hnz (leadingCoeff_ne_zero.mpr hA0)) hk)
      · intro t ht
        exact hz _ (by omega)
    · intro k hk hkj
      by_contra hn'
      have hP0 := kernel_forward s hn' P (by omega) fun i hi => hz _ (by omega)
      exact hm.ne_zero hP0


  have must_fail (s : ℕ → K) {r : ℕ} (P : K[X]) (hm : P ≠ 0) (hd : P.natDegree=r)
      (a t : ℕ) (hz : ∀ i<r, s (a+i)=0) (hn : s (a+t)≠0) :
      ∃ k ≤ a+t, moment s k P≠0 := by
    by_contra! h
    have hprop (n : ℕ) : n≤t → s (a+n)=0 := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hnt
        by_cases hnr : n<r
        · exact hz _ hnr
        have hh := h (a+(n-r)) (by omega)
        rw [moment_first s (a+(n-r)) P, hd,
          show a+(n-r)+r=a+n by omega] at hh
        · exact (mul_eq_zero.mp hh).resolve_right (leadingCoeff_ne_zero.mpr hm)
        · intro l hl
          rw [hd] at hl
          rw [Nat.add_assoc]
          exact ih ((n-r)+l) (by omega) (by omega)
    exact hn (hprop t le_rfl)

  let primeSeq (i : ℕ) : K := if Nat.Prime (2*i+3) then 1 else 0

  have prime_gap (r : ℕ) :
      let a := primorial (2*r+3)
      (∀ i<r, primeSeq (a+i)=0) ∧
        ∃ t, a+t ≤ 2*(a+r)+3 ∧ primeSeq (a+t)≠0 := by
    let a := primorial (2*r+3)
    have ha : 0<a := primorial_pos _
    constructor
    · intro i hi
      let d := 2*i+3
      have hp : d.minFac.Prime := Nat.minFac_prime (by dsimp [d]; omega)
      have hpd : d.minFac≤d := Nat.minFac_le (by dsimp [d]; omega)
      have hpa : d.minFac ∣ a := hp.dvd_primorial_iff.mpr (by dsimp [d] at *; omega)
      have hpm : d.minFac ∣ 2*a+d := dvd_add (dvd_mul_of_dvd_right hpa _) (Nat.minFac_dvd d)
      have hc : ¬Nat.Prime (2*a+d) :=
        Nat.not_prime_of_dvd_of_lt hpm hp.two_le (by omega)
      change (if Nat.Prime (2*(a+i)+3) then (1:K) else 0)=0
      rw [show 2*(a+i)+3=2*a+d by dsimp [d]; omega, if_neg hc]
    · obtain ⟨p,hp,hpl,hph⟩ := Nat.exists_prime_lt_and_le_two_mul (2*(a+r)+3) (by omega)
      have hodd := hp.eq_two_or_odd
      have hpm : p%2=1 := by rcases hodd with h|h <;> omega
      let t := (p-3)/2-a
      have ht : 2*(a+t)+3=p := by dsimp [t]; omega
      refine ⟨t, by dsimp [t]; omega, ?_⟩
      change (if Nat.Prime (2*(a+t)+3) then (1:K) else 0)≠0
      simp [ht,hp]

  have next_prime_normal {r : ℕ} (hr : 0<r) (hn : (H (primeSeq) r).det≠0) :
      ∃ n, r<n ∧ n≤2*(primorial (2*r+3)+r)+4 ∧ (H (primeSeq) n).det≠0 := by
    classical
    obtain ⟨P,hm,hd,hz⟩ := predictor _ hr hn
    obtain ⟨hz',t,ht,ht'⟩ := prime_gap r
    obtain ⟨k,hk,hkn⟩ := must_fail _ P hm.ne_zero hd _ t hz' ht'
    have hex : ∃ j, moment (primeSeq) j P≠0 := ⟨k,hkn⟩
    let j := Nat.find hex
    have hjs : moment (primeSeq) j P≠0 := Nat.find_spec hex
    have hjr : r≤j := by by_contra! h; exact hjs (hz _ h)
    have hjk : j≤k := Nat.find_min' hex hkn
    have hmin (i : ℕ) (hi : i<j) : moment (primeSeq) i P=0 := by
      simpa using Nat.find_min hex hi
    exact ⟨j+1, by omega, by omega, (first_error _ hr hn P hm hd hjr hmin hjs).1⟩

  have unbounded_prime_normal (N : ℕ) :
      ∃ n, N<n ∧ (H (primeSeq) n).det≠0 := by
    induction N with
    | zero =>
      refine ⟨1,by omega,?_⟩
      rw [Matrix.det_fin_one]; simp [H,primeSeq,Nat.prime_three]
    | succ N ih =>
      obtain ⟨r, hr, hn⟩ := ih
      obtain ⟨n, hl, _, hn'⟩ := next_prime_normal (by omega) hn
      exact ⟨n, by omega, hn'⟩


  refine ⟨unbounded_prime_normal,fun r hr hn => next_prime_normal hr hn,?_,?_,?_⟩
  · intro P hP
    obtain ⟨hz,t,_,ht⟩ := prime_gap P.natDegree
    obtain ⟨k,_,hk⟩ := must_fail _ P hP rfl _ t hz ht
    exact ⟨k,by rw [← moment_fin primeSeq k (P.natDegree+1) P (by omega)]; exact hk⟩
  · intro r hr
    constructor
    · intro hn P hP hz
      apply kernel_forward primeSeq hn P hP
      intro k hk
      rw [moment_fin primeSeq k (P.natDegree+1) P (by omega)]
      exact hz _ hk
    · intro h
      apply kernel_backward primeSeq hr
      intro P hP hz
      apply h P hP
      intro k hk
      rw [← moment_fin primeSeq k (P.natDegree+1) P (by omega)]
      exact hz _ hk

  · intro r B hb
    have hi (k : ℕ) (hk : k≤r) : ∃ n>k, n≤B+1 ∧ (H primeSeq n).det≠0 := by
      induction k with
      | zero =>
        exact ⟨1,by omega,by omega,by rw [Matrix.det_fin_one]; simp [H,primeSeq,Nat.prime_three]⟩
      | succ k ih =>
        obtain ⟨d,hkd,hdb,hd⟩ := ih (by omega)
        by_cases hl : k+1<d
        · exact ⟨d,hl,hdb,hd⟩
        obtain ⟨P,hm,hdeg,hpre⟩ := predictor _ (by omega) hd
        obtain ⟨l,hlb,hln'⟩ := hb P hm (by omega)
        have hln : moment primeSeq l P≠0 := by
          rw [moment_fin primeSeq l (P.natDegree+1) P (by omega)]; exact hln'
        have ex : ∃ i, moment primeSeq i P≠0 := ⟨l,hln⟩
        let j := Nat.find ex
        have hj := Nat.find_spec ex
        have hjd : d≤j := by by_contra! hc; exact hj (hpre j hc)
        have hjl : j≤l := Nat.find_min' ex hln
        have hzm (i : ℕ) (hil : i<j) : moment primeSeq i P=0 := by
          simpa using Nat.find_min ex hil
        exact ⟨j+1,by omega,by omega,
          (first_error _ (by omega) hd P hm hdeg hjd hzm hj).1⟩

    exact hi r le_rfl
theorem prime_field_certificate {p a : ℕ} [hp : Fact p.Prime] (ha : 2*a+3=p)
    (P₀ : (ZMod p)[X]) (hn₀ : P₀≠0) (hd₀ : P₀.natDegree≤a) :
    ∃ k≤a+(p-1)*P₀.natDegree, (∑ i : Fin (P₀.natDegree+1),
      (if Nat.Prime (2*(k+i.val)+3) then (1:ZMod p) else 0)*P₀.coeff i)≠0 := by
  classical
  let primeSeq (i : ℕ) : ZMod p := if Nat.Prime (2*i+3) then 1 else 0
  let moment (s : ℕ → (ZMod p)) (k : ℕ) : (ZMod p)[X] →ₗ[(ZMod p)] (ZMod p) :=
    Polynomial.lsum fun i => s (k+i) • (LinearMap.id : (ZMod p) →ₗ[(ZMod p)] (ZMod p))

  have moment_mono (s : ℕ → (ZMod p)) (k i : ℕ) (c : (ZMod p)) :
      moment s k (monomial i c) = s (k+i)*c := by
    simp [moment, Polynomial.lsum_apply, Polynomial.sum_monomial_index]

  have moment_mul (s : ℕ → (ZMod p)) (k : ℕ) (P Q : (ZMod p)[X]) :
      moment s k (P*Q) = moment (fun j => moment s j Q) k P := by
    induction P using Polynomial.induction_on' with
    | add P R hP hR => simp [add_mul, hP, hR]
    | monomial i c =>
      induction Q using Polynomial.induction_on' with
      | add Q R hQ hR => simp_all [mul_add,add_mul]
      | monomial j d =>
        simp [monomial_mul_monomial, moment_mono, Nat.add_assoc]; ring

  have moment_fin (s : ℕ → (ZMod p)) (k r : ℕ) (P : (ZMod p)[X]) (h : P.natDegree < r) :
      moment s k P = ∑ i : Fin r, s (k+i.val) * P.coeff i := by
    conv_lhs => rw [P.as_sum_range' r h]
    rw [map_sum, ← Fin.sum_univ_eq_sum_range (fun j => (moment s k) (monomial j (P.coeff j)))]
    simp [moment_mono]

  have moment_zero_prefix (s : ℕ → (ZMod p)) (k : ℕ) (P : (ZMod p)[X])
      (h : ∀ i ≤ P.natDegree, s (k+i) = 0) : moment s k P = 0 := by
    rw [moment_fin s k (P.natDegree+1) P (by omega)]
    exact sum_eq_zero fun i _ => by rw [h _ (by have := i.isLt; omega), zero_mul]

  have frobenius_detects_constant
      (Q : (ZMod p)[X]) :
      moment (primeSeq) a (Q^p) = Q.coeff 0 ^ p := by
    induction Q using Polynomial.induction_on' with
    | add Q R hQ hR =>
      rw [add_pow_char, map_add, hQ, hR, coeff_add, add_pow_char]
    | monomial i c =>
      rw [monomial_pow, moment_mono]
      by_cases hi : i=0
      · subst i; simp [primeSeq,ha,hp.out]
      · have hcomp : ¬(2*(a+i*p)+3).Prime := by
          have hval : 2*(a+i*p)+3=p*(1+2*i) := by nlinarith
          rw [hval]
          exact Nat.not_prime_of_dvd_of_lt (dvd_mul_right p _) hp.out.two_le (by simpa using Nat.mul_lt_mul_of_pos_left (show 1<1+2*i by omega) hp.out.pos)
        simp [primeSeq,hcomp,coeff_monomial,hi,hp.out.ne_zero]

  /- Every nonzero mod-p filter of degree at most (p-3)/2 fails before this
  explicit quadratic cutoff. The p-th shift power isolates the prime p itself. -/
  have finite_field_failure
      (P : (ZMod p)[X]) (hn : P≠0) (hd : P.natDegree≤a) :
      ∃ k≤a+(p-1)*P.natDegree, moment (primeSeq) k P≠0 := by
    classical
    by_contra! h
    obtain ⟨Q,hPQ,hnd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn 0
    simp only [map_zero, sub_zero] at hPQ hnd
    let v := P.rootMultiplicity 0
    have hP' : P = X^v * Q := hPQ
    have hQ : Q≠0 := by intro he; simp [he] at hnd
    have hq : Q.coeff 0 ≠ 0 := by simpa [X_dvd_iff] using hnd
    have hv : v+Q.natDegree=P.natDegree := by
      conv_rhs => rw [hP',natDegree_mul (pow_ne_zero _ X_ne_zero) hQ, natDegree_X_pow]
    have hdet := frobenius_detects_constant Q
    have hsh : moment (primeSeq) (a-v) (X^v*Q^p) =
        moment (primeSeq) a (Q^p) := by
      rw [moment_mul, ← monomial_one_right_eq_X_pow, moment_mono (fun j => moment primeSeq j (Q^p)) (a-v) v 1, mul_one,
        Nat.sub_add_cancel (by omega)]
    have hid : X^v*Q^p=Q^(p-1)*P := by
      rw [hP',mul_left_comm,← pow_succ, Nat.sub_add_cancel (by omega : 1≤p)]
    have hdeg : (Q^(p-1)).natDegree ≤ (p-1)*P.natDegree := by
      rw [natDegree_pow]; exact Nat.mul_le_mul_left _ (by omega)
    rw [hid, moment_mul, moment_zero_prefix (fun j => moment primeSeq j P) (a-v) (Q^(p-1))] at hsh
    · exact (pow_ne_zero p hq) (hdet.symm.trans hsh.symm)
    · intro j hj
      exact h _ (by omega)


  obtain ⟨k,hk,hkn⟩ := finite_field_failure P₀ hn₀ hd₀
  refine ⟨k,hk,?_⟩
  rw [← moment_fin primeSeq k (P₀.natDegree+1) P₀ (by omega)]
  exact hkn

theorem quadratic_normal_order (r : ℕ) :
    ∃ p n : ℕ, p.Prime ∧ r<n ∧ n≤4*(r+1)^2+1 ∧
      (Matrix.of (fun i j : Fin n => if Nat.Prime (2*(i.val+j.val)+3) then (1:ZMod p) else 0)).det≠0 := by
  classical
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2*r+2) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  let a := (p-3)/2
  have hodd : p%2=1 := by rcases hp.eq_two_or_odd with h|h <;> omega
  have ha : 2*a+3=p := by dsimp [a]; omega
  let B := a+(p-1)*r
  obtain ⟨n,hrn,hn,hd⟩ := (prime_hankel_facts (K:=ZMod p)).2.2.2.2 r B (by
    intro P hm hPr
    obtain ⟨k,hk,hkn⟩ := prime_field_certificate ha P hm.ne_zero (by omega)
    exact ⟨k,by dsimp [B]; exact hk.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hPr) _),hkn⟩)
  refine ⟨p,n,hp,hrn,?_,hd⟩
  dsimp [B] at hn
  have hm := Nat.mul_le_mul_right r (show p-1≤4*r+3 by omega)
  nlinarith

end HankelNormal

namespace OMA.R_oeis_a228616_R2

open OMA.S_oeis_a228616

/-- No nonzero rational polynomial gives a homogeneous recurrence at every shift. -/
def H1 : Prop :=
  ∀ P : ℚ[X], P≠0 → ∃ k : ℕ, (∑ i : Fin (P.natDegree+1),
    (if Nat.Prime (2*(k+i.val)+3) then (1:ℚ) else 0)*P.coeff i) ≠ 0

/-- Vanishing of the first r shifts of a filter of degree below r propagates one
more step, once r reaches eight. The hypothesis only concerns finite prime tables. -/
def H2 : Prop :=
  ∀ r : ℕ, 8≤r → ∀ P : ℚ[X], P.natDegree<r →
    (∀ k<r, (∑ i : Fin (P.natDegree+1),
      (if Nat.Prime (2*(k+i.val)+3) then (1:ℚ) else 0)*P.coeff i)=0) →
    (∑ i : Fin (P.natDegree+1),
      (if Nat.Prime (2*(r+i.val)+3) then (1:ℚ) else 0)*P.coeff i)=0

theorem no_global_recurrence : H1 := (HankelNormal.prime_hankel_facts (K:=ℚ)).2.2.1

theorem cast_prime_det (n : ℕ) :
    (((primeMatrix n).det : ℤ) : ℚ) =
      (Matrix.of (fun i j : Fin n => if Nat.Prime (2*(i.val+j.val)+3) then (1:ℚ) else 0)).det := by
  change (Int.castRingHom ℚ) (primeMatrix n).det=_
  rw [RingHom.map_det]
  congr 1
  ext i j
  change (Int.castRingHom ℚ) (if Nat.Prime (2*((i.val+1)+(j.val+1))-1) then 1 else 0)=_
  rw [show 2*((i.val+1)+(j.val+1))-1=2*(i.val+j.val)+3 by omega]
  split <;> simp_all

/-- Every window (r, 4(r+1)^2+1] contains an integer determinant different from zero. -/
theorem quadratic_integer_minors (r : ℕ) :
    ∃ n>r, n≤4*(r+1)^2+1 ∧ (primeMatrix n).det≠0 := by
  obtain ⟨p,n,_hp,hr,hn,hd⟩ := HankelNormal.quadratic_normal_order r
  refine ⟨n,hr,hn,fun hz => hd ?_⟩
  have he : ((primeMatrix n).map (Int.castRingHom (ZMod p))) =
      Matrix.of (fun i j : Fin n => if Nat.Prime (2*(i.val+j.val)+3) then (1:ZMod p) else 0) := by
    ext i j
    change (Int.castRingHom (ZMod p)) (if Nat.Prime (2*((i.val+1)+(j.val+1))-1) then 1 else 0)=_
    rw [show 2*((i.val+1)+(j.val+1))-1=2*(i.val+j.val)+3 by omega]
    split <;> simp_all
  have hm := (Int.castRingHom (ZMod p)).map_det (primeMatrix n)
  rw [hz,map_zero] at hm
  rw [← he]
  exact hm.symm

theorem unbounded_integer_minors (N : ℕ) : ∃ n>N, (primeMatrix n).det ≠ 0 := by
  obtain ⟨n,hn,hd⟩ := (HankelNormal.prime_hankel_facts (K:=ℚ)).1 N
  refine ⟨n,hn,fun h => hd ?_⟩
  rw [← cast_prime_det,h]
  norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228616.main := by
  intro h1 h2 r hr
  have hn := (HankelNormal.prime_hankel_facts (K:=ℚ)).2.2.2.1 r (by omega)
  have hc := hn.mpr (by
    intro P hP hz
    by_contra hp
    obtain ⟨k,hk⟩ := h1 P hp
    apply hk
    have hprefix (m : ℕ) : ∀ i < m+r, (∑ j : Fin (P.natDegree+1),
        (if Nat.Prime (2*(i+j.val)+3) then (1:ℚ) else 0)*P.coeff j)=0 := by
      induction m with
      | zero => simpa using hz
      | succ m ih =>
        intro i hi
        by_cases h : i < m+r
        · exact ih i h
        have hi' : i=m+r := by omega
        subst i
        exact h2 (m+r) (by omega) P (by omega) ih
    exact hprefix (k+1) k (by omega))
  intro h
  apply hc
  rw [← cast_prime_det,h]; norm_num

theorem conjecture_iff_propagation : (∀ n : ℕ, 7<n → (primeMatrix n).det≠0) ↔ H2 := by
  refine ⟨?_,main no_global_recurrence⟩
  intro h r hr P hP hz
  have hd := h r (by omega)
  have hc : (((primeMatrix r).det : ℤ):ℚ)≠0 := by exact_mod_cast hd
  rw [cast_prime_det] at hc
  have hp := ((HankelNormal.prime_hankel_facts (K:=ℚ)).2.2.2.1 r (by omega)).mp hc P hP hz
  simp [hp]

end OMA.R_oeis_a228616_R2
