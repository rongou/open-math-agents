import OMAStatements.S_oeis_a369228

/-!
OEIS A369228. Construct admissible affine forms for *arbitrary* prescribed
differences of Big Omega on consecutive integers. For a run we include
two guard positions, so no additional primality tests at the ends are needed.
Equal residual factor counts suffice, even when they are not one.
The source suggests Dickson's conjecture. The exact division at each
offset uses an extra prime power in the CRT modulus.
-/

namespace OMA.R_oeis_a369228_R1

open OMA.S_oeis_a369228 Finset

/-- Finite certificates, without a claim about the minimality of the witnesses. -/
def H1 : Prop := ∀ L : ℕ, 0 < L → L ≤ 12 → ∃ i, StartsRun L i

/-- A weakening of simultaneous primality. One balanced value suffices. -/
def H2 : Prop :=
  ∀ K : ℕ, 15 ≤ K → ∀ A B : ℕ → ℕ,
    (∀ i ∈ Finset.Icc 1 K, 0 < A i ∧ 0 < B i) →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i ∈ Finset.Icc 1 K, ¬ p ∣ A i * t + B i) →
    ∃ t r : ℕ, ∀ i ∈ Finset.Icc 1 K, (A i * t + B i).primeFactorsList.length = r

open Nat

private theorem omega_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (a*b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  simpa using (Nat.perm_primeFactorsList_mul ha.ne' hb.ne').length_eq

/-- Prescribe a positive number of copies of an independent prime at each offset. -/
theorem progression (K : ℕ) (d : ℕ → ℕ) (hd : ∀ i, 0 < d i) :
    ∃ M C : ℕ, 0 < M ∧ ∃ q : ℕ → ℕ,
    (∀ i ∈ Icc 1 K, (q i).Prime ∧ K < q i ∧ i * q i ^ d i ∣ M ∧
      i * q i ^ d i ∣ C+i) ∧
    ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i ∈ Icc 1 K, ¬ p * (i * q i ^ d i) ∣ M*t+C+i := by
  let D := Icc 1 K
  let q := fun i => Nat.nth Nat.Prime (K+i+1)
  have inf := Nat.infinite_setOfPred_prime
  have hp (i) : (q i).Prime := Nat.nth_mem_of_infinite inf _
  have big (i) : K < q i := by
    have : K+i+1 ≤ Nat.nth Nat.Prime (K+i+1) := (Nat.nth_strictMono inf).id_le (K+i+1)
    dsimp [q]; omega
  let F := fun i => if i = 0 then K.factorial^2 else q i ^ (d i+1)
  have F0 : F 0 = K.factorial^2 := by simp [F]
  have Fi (i) (hi : i ∈ D) : F i = q i ^ (d i+1) :=
    if_neg (Nat.ne_of_gt (mem_Icc.mp hi).1)
  have hF (i) : 0 < F i := by
    have := (hp i).pos
    dsimp [F]; split <;> positivity
  have cop (i) : (K.factorial^2).Coprime (q i ^ (d i+1)) :=
    (((hp i).coprime_iff_not_dvd.mpr (mt (hp i).dvd_factorial.mp (big i).not_ge)).symm).pow _ _
  have pair : Set.Pairwise (↑(insert 0 D) : Set ℕ) (Function.onFun Nat.Coprime F) := by
    intro i hi j hj hij
    change (F i).Coprime (F j)
    rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
    · exact (hij rfl).elim
    · rw [F0,Fi j hj]; exact cop j
    · rw [Fi i hi,F0]; exact (cop i).symm
    · rw [Fi i hi,Fi j hj]
      apply Nat.Coprime.pow
      apply (Nat.coprime_primes (hp i) (hp j)).mpr
      intro he
      have := (Nat.nth_strictMono inf).injective he
      omega
  let r := fun i => if i = 0 then 0 else q i ^ d i - i
  let c := Nat.chineseRemainderOfFinset r F (insert 0 D) (fun i _ => (hF i).ne') pair
  let C := c.val
  let M := ∏ i ∈ insert 0 D, F i
  have hM : 0 < M := prod_pos fun i _ => hF i
  have hMC : K.factorial^2 ∣ M ∧ K.factorial^2 ∣ C := by
    constructor
    · rw [← F0]; exact Finset.dvd_prod_of_mem F (mem_insert_self ..)
    · apply Nat.modEq_zero_iff_dvd.mp
      simpa [C,r,F] using c.property 0 (mem_insert_self ..)
  have hm (i) (hi : i ∈ D) : q i ^ (d i+1) ∣ M := by
    rw [← Fi i hi]; exact Finset.dvd_prod_of_mem F (mem_insert_of_mem hi)
  have hc (i) (hi : i ∈ D) : C+i ≡ q i ^ d i [MOD q i ^ (d i+1)] := by
    have hi0 : 0 < i := (mem_Icc.mp hi).1
    have hle : i ≤ q i ^ d i := (mem_Icc.mp hi).2.trans ((big i).le.trans
      (by simpa using Nat.pow_le_pow_right (hp i).pos (hd i)))
    have hh := (c.property i (mem_insert_of_mem hi)).add_right i
    rwa [Fi i hi,show r i = q i ^ d i-i from if_neg hi0.ne', Nat.sub_add_cancel hle] at hh
  have small (i) (hi : i ∈ D) := Nat.dvd_factorial (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have data (i) (hi : i ∈ D) : (q i).Prime ∧ K < q i ∧ i * q i ^ d i ∣ M ∧
      i * q i ^ d i ∣ C+i := by
    have hco := ((hp i).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans_lt (big i)))).symm.pow_right (d i)
    have hpow : q i ^ d i ∣ q i ^ (d i+1) := pow_dvd_pow _ (by omega)
    have hfi := (small i hi).trans (dvd_pow_self K.factorial (by decide : 2 ≠ 0))
    exact ⟨hp i,big i,hco.mul_dvd_of_dvd_of_dvd (hfi.trans hMC.1) (hpow.trans (hm i hi)),
      hco.mul_dvd_of_dvd_of_dvd (dvd_add (hfi.trans hMC.2) dvd_rfl)
        (((hc i hi).dvd_iff hpow).mpr dvd_rfl)⟩
  refine ⟨M,C,hM,q,data,?_⟩
  intro p hpr
  by_cases hpm : p ∣ M
  · refine ⟨0,fun i hi hbad => ?_⟩
    rw [mul_zero,zero_add] at hbad
    have hpi : p ∣ C+i := (dvd_mul_right ..).trans hbad
    by_cases hpk : p ≤ K
    · have hdiv : p*i ∣ K.factorial^2 := by
        rw [sq]; exact Nat.mul_dvd_mul (hpr.dvd_factorial.mpr hpk) (small i hi)
      have hd : p*i ∣ C+i := (Nat.mul_dvd_mul_left p (dvd_mul_right ..)).trans hbad
      have hi' := (Nat.dvd_add_iff_right (hdiv.trans hMC.2)).mpr hd
      exact (Nat.not_dvd_of_pos_of_lt (mem_Icc.mp hi).1
        (by simpa using Nat.mul_lt_mul_of_pos_right hpr.one_lt (mem_Icc.mp hi).1)) hi'
    obtain ⟨j,hj,hpj⟩ := (hpr.prime.dvd_finsetProd_iff F).mp hpm
    rcases mem_insert.mp hj with rfl | hj
    · rw [F0] at hpj
      exact hpk (hpr.dvd_factorial.mp (hpr.dvd_of_dvd_pow hpj))
    rw [Fi j hj] at hpj
    have he := ((Nat.dvd_prime (hp j)).mp (hpr.dvd_of_dvd_pow hpj)).resolve_left hpr.ne_one
    have hpj' : p ∣ C+j := by
      rw [he]
      exact (dvd_pow_self _ (hd j).ne').trans ((dvd_mul_left ..).trans (data j hj).2.2.2)
    have hij : i = j := by
      have hh := (Nat.modEq_zero_iff_dvd.mpr hpi).trans (Nat.modEq_zero_iff_dvd.mpr hpj').symm
      exact (Nat.ModEq.add_left_cancel (Nat.ModEq.refl C) hh).eq_of_lt_of_lt
        ((mem_Icc.mp hi).2.trans_lt (by omega)) ((mem_Icc.mp hj).2.trans_lt (by omega))
    subst j
    rw [he] at hbad
    have he' : q i^(d i+1) ∣ C+i := by
      rw [pow_succ']; exact (Nat.mul_dvd_mul_left _ (dvd_mul_left ..)).trans hbad
    have hn := ((hc i hi).dvd_iff dvd_rfl).mp he'
    exact Nat.not_dvd_of_pos_of_lt (pow_pos (hp i).pos _)
      (Nat.pow_lt_pow_right (hp i).one_lt (by omega)) hn
  · have hpk : K < p := by
      by_contra! h
      exact hpm (((hpr.dvd_factorial.mpr h).trans (dvd_pow_self _ (by decide : 2 ≠ 0))).trans hMC.1)
    let w := Nat.chineseRemainder (hpr.coprime_iff_not_dvd.mpr hpm) 0 C
    let N := w.val + M*(p*C)
    have hn : C ≤ N := by
      have := Nat.le_mul_of_pos_left C hpr.pos
      exact this.trans ((Nat.le_mul_of_pos_left _ hM).trans (Nat.le_add_left ..))
    have hpn : p ∣ N := dvd_add (Nat.modEq_zero_iff_dvd.mp w.property.1)
      (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
    have hmn : C ≡ N [MOD M] := by
      simpa [N] using w.property.2.symm.add
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M (p*C))).symm
    obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hn).mp hmn
    refine ⟨t,fun i hi hbad => ?_⟩
    rw [← ht,Nat.sub_add_cancel hn] at hbad
    exact Nat.not_dvd_of_pos_of_lt (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans_lt hpk)
      ((Nat.dvd_add_iff_right hpn).mpr ((dvd_mul_right ..).trans hbad))

/-- Under balance, prescribe every factor count on a block up to a common shift. -/
theorem prescribe (bal : H2) (K : ℕ) (large : 15 ≤ K) (g : ℕ → ℕ) :
    ∃ n r : ℕ, ∀ i ∈ Icc 1 K, (n+i).primeFactorsList.length = r + g i := by
  let U := (Icc 1 K).sup (fun i => i.primeFactorsList.length) + 1
  let d := fun i : ℕ => U + g i - i.primeFactorsList.length + 1
  have hd (i) : 0 < d i := Nat.succ_pos _
  obtain ⟨M,C,hM,q,hq,avoid⟩ := progression K d hd
  let f := fun i : ℕ => i * q i ^ d i
  let A := fun i => M / f i
  let B := fun i => (C+i) / f i
  have spec (i) (hi : i ∈ Icc 1 K) :
      0 < A i ∧ 0 < B i ∧ ∀ t, f i * (A i*t + B i) = M*t+C+i := by
    obtain ⟨_,_,hm,hc⟩ := hq i hi
    have h₁ : f i * A i = M := Nat.mul_div_cancel' hm
    have h₂ : f i * B i = C+i := Nat.mul_div_cancel' hc
    have hi0 := (mem_Icc.mp hi).1
    refine ⟨Nat.pos_of_ne_zero (fun he => ?_),Nat.pos_of_ne_zero (fun he => ?_),fun t => ?_⟩
    · rw [he,mul_zero] at h₁; omega
    · rw [he,mul_zero] at h₂; omega
    · rw [mul_add, ← mul_assoc, h₁, h₂, add_assoc]
  have ok (p : ℕ) (hp : p.Prime) : ∃ t, ∀ i ∈ Icc 1 K, ¬ p ∣ A i*t+B i := by
    obtain ⟨t,ht⟩ := avoid p hp
    refine ⟨t,fun i hi hbad => ht i hi ?_⟩
    rw [← (spec i hi).2.2 t,mul_comm (f i)]
    exact Nat.mul_dvd_mul hbad dvd_rfl
  obtain ⟨t,r,hr⟩ := bal K large A B (fun i hi => ⟨(spec i hi).1,(spec i hi).2.1⟩) ok
  refine ⟨M*t+C,U+1+r,fun i hi => ?_⟩
  have hp := (hq i hi).1
  have hi0 : 0 < i := (mem_Icc.mp hi).1
  have hb := (spec i hi).2.1
  have hpp := pow_pos hp.pos (d i)
  have hle : i.primeFactorsList.length < U :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun j : ℕ => j.primeFactorsList.length) hi)
  rw [← (spec i hi).2.2 t,omega_mul (Nat.mul_pos hi0 hpp) (by omega : 0 < A i*t+B i),
    hr i hi,omega_mul hi0 hpp,hp.primeFactorsList_pow,List.length_replicate]
  unfold d
  omega

theorem long_run (bal : H2) (L : ℕ) (hl : 12 < L) : ∃ i, StartsRun L i := by
  let g (i : ℕ) := if i = 1 ∨ i = L+2 then L+2 else L+2-i
  obtain ⟨n,r,hr⟩ := prescribe bal (L+2) (by omega) g
  have middle (j : ℕ) (hj : j < L) : shiftedOmega (n+2+j) = n+r+L+2 := by
    have he := hr (2+j) (mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [show g (2+j) = L+2-(2+j) from if_neg (by omega)] at he
    unfold shiftedOmega
    rw [add_assoc n 2 j]
    omega
  have h0 := middle 0 (by omega)
  rw [add_zero] at h0
  refine ⟨n+2,by omega,fun j hj => (middle j hj).trans h0.symm,Or.inr ?_,?_⟩
  · have he := hr 1 (mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [show g 1 = L+2 from if_pos (Or.inl rfl)] at he
    rw [h0,show n+2-1 = n+1 by omega]
    unfold shiftedOmega
    omega
  · have he := hr (L+2) (mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [show g (L+2) = L+2 from if_pos (Or.inr rfl)] at he
    rw [h0,show n+2+L = n+(L+2) by omega]
    unfold shiftedOmega
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a369228.main := by
  intro small bal L hl
  have ex : ∃ i, StartsRun L i := by
    rcases le_or_gt L 12 with h | h
    · exact small L hl h
    · exact long_run bal L h
  classical
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ hi => Nat.find_min' ex hi⟩

end OMA.R_oeis_a369228_R1
