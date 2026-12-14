import OMAReductions.R_Erdos396_erdos_396_R44
/- References:
Ernst Eduard Kummer, Über die Ergänzungssätze zu den allgemeinen Reciprocitätsgesetzen (1852), https://doi.org/10.1515/crll.1852.44.93
The carry-count form of Kummer's theorem is formalized in Mathlib as Nat.factorization_choose'.
-/

open Finset

private theorem carryCount {p n B : ℕ} (hp : p.Prime) (hB : Nat.log p (2*n) < B) :
    n.centralBinom.factorization p =
      ((Ico 1 B).filter (fun j => p^j ≤ 2*(n % p^j))).card := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (by simpa only [two_mul] using hB)]
  simp only [two_mul]

private theorem smallDigitShift {p q i : ℕ} (hp : p.Prime) (hi : 2*i < p) :
    (p*q+i).centralBinom.factorization p = q.centralBinom.factorization p := by
  let B := Nat.log p (2*q) + Nat.log p (2*(p*q+i)) + 1
  rw [carryCount hp (show Nat.log p (2*(p*q+i)) < B+1 by dsimp [B]; omega),
    carryCount hp (show Nat.log p (2*q) < B by dsimp [B]; omega)]
  symm
  have hm : (p*q+i) % p = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hd : (p*q+i) / p = q := by
    rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hshift (j : ℕ) : p^(j+1) ≤ 2*((p*q+i) % p^(j+1)) ↔ p^j ≤ 2*(q % p^j) := by
    rw [pow_succ', Nat.mod_mul, hm, hd]
    constructor
    · intro h
      by_contra! hbad
      have hnext := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hbad)
      rw [Nat.mul_succ] at hnext
      nlinarith only [h, hnext, hi]
    · intro h
      have hmul := Nat.mul_le_mul_left p h
      nlinarith only [hmul, Nat.zero_le i]
  apply card_bij (fun j _ => j+1)
  · intro j hj
    obtain ⟨hall, hc⟩ := mem_filter.mp hj
    have := mem_Ico.mp hall
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, (hshift _).mpr hc⟩
  · intro j _ k _ eq
    omega
  · intro j hj
    obtain ⟨hall,hc⟩ := mem_filter.mp hj
    obtain ⟨jl,ju⟩ := mem_Ico.mp hall
    have hne : j ≠ 1 := by
      rintro rfl
      simp only [pow_one,hm] at hc
      omega
    have heq : j-1+1=j := by omega
    exact ⟨j-1,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,
      (hshift _).mp (heq.symm ▸ hc)⟩,heq⟩

private theorem mulPowShift {p e q : ℕ} (hp : p.Prime) :
    (p^e*q).centralBinom.factorization p = q.centralBinom.factorization p := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', Nat.mul_assoc]
    have h := smallDigitShift (q:=p^e*q) (i:=0) hp (by simpa using hp.pos)
    rw [Nat.add_zero] at h
    exact h.trans ih

private theorem chopEnd {p n : ℕ} (hp : p.Prime) :
    n.centralBinom.factorization p =
      (n / p^n.factorization p).centralBinom.factorization p := by
  have h := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  conv_lhs => rw [← h]
  exact mulPowShift hp

private theorem zeroTail {p n k : ℕ} (hp : p.Prime) (hkn : k < n)
    (hsmall : k < p^n.factorization p) :
    (n.descFactorial (k+1)).factorization p = n.factorization p + k.factorial.factorization p := by
  let R := p^n.factorization p
  have hn : R ∣ n := Nat.ordProj_dvd n p
  have hv (i : ℕ) (hi : i < k) : (n-(i+1)).factorization p = (i+1).factorization p := by
    have hiR : i+1 < R := by omega
    have hn0 : n-(i+1) ≠ 0 := by omega
    let e := (i+1).factorization p
    have he : e < n.factorization p := by
      by_contra! h
      have dv := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero i)).mpr h
      have := Nat.le_of_dvd (Nat.succ_pos i) dv
      omega
    have test (j : ℕ) (hj : j ≤ n.factorization p) : p^j ∣ n-(i+1) ↔ p^j ∣ i+1 := by
      have hn' := (Nat.pow_dvd_pow p hj).trans hn
      have hn'' : p^j ∣ n-(i+1)+(i+1) := by
        rw [Nat.sub_add_cancel (by omega)]
        exact hn'
      constructor
      · intro h
        exact (Nat.dvd_add_right h).mp hn''
      · intro h
        exact (Nat.dvd_add_left h).mp hn''
    apply le_antisymm
    · by_contra! h
      have hdiv := (hp.pow_dvd_iff_le_factorization hn0).mpr (Nat.succ_le_of_lt h)
      have := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero i)).mp
        ((test (e+1) (by omega)).mp hdiv)
      change e+1 ≤ e at this
      omega
    · exact (hp.pow_dvd_iff_le_factorization hn0).mp
        ((test e (by omega)).mpr ((hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero i)).mpr le_rfl))
  rw [Nat.descFactorial_eq_prod_range, Nat.factorial_eq_prod_range_add_one,
    Nat.factorization_prod (fun i hi => by have := mem_range.mp hi; omega),
    Nat.factorization_prod (fun _ _ => Nat.succ_ne_zero _)]
  simp only [sum_range_succ', Finsupp.add_apply, Finsupp.finsetSum_apply, Nat.sub_zero]
  rw [Nat.add_comm (n.factorization p)]
  congr 1
  exact sum_congr rfl fun i hi => hv i (mem_range.mp hi)

private theorem ceiling {p n e : ℕ} (hp : p.Prime) (hn : 0 < n)
    (he : e ≤ n.centralBinom.factorization p) : p^e ≤ 2*n := by
  have hcut : n.centralBinom.factorization p ≤ (Ico 1 (Nat.log p (2*n)+1)).card := by
    rw [carryCount hp (Nat.lt_succ_self _)]
    exact card_filter_le _ _
  rw [Nat.card_Ico] at hcut
  exact Nat.pow_le_of_le_log (by omega) (by omega)


theorem OMA.solution : OMA.R_Erdos396_erdos_396_R44.H1 := by
  constructor
  · intro p k n hp hkn
    exact ⟨chopEnd hp, zeroTail hp hkn⟩
  · intro k n hkn
    constructor
    · intro hdiv
      refine ⟨?_, hdiv⟩
      intro p hp hsmall
      have hn : 0 < n := by omega
      let e := n.factorization p
      let q := n / p^e
      have heq : p^e*q=n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hq : 0 < q := by
        apply Nat.pos_of_ne_zero
        intro hz
        rw [hz, mul_zero] at heq
        omega
      have hin : (n.descFactorial (k+1)).factorization p ≤ n.centralBinom.factorization p :=
        (Nat.factorization_le_iff_dvd (Nat.descFactorial_pos.mpr (by omega)).ne'
          (Nat.centralBinom_pos n).ne').mpr hdiv p
      rw [zeroTail hp hkn hsmall, chopEnd hp] at hin
      have hceil := ceiling hp hq hin
      calc
        p^(2*e+k.factorial.factorization p) = p^e * p^(e+k.factorial.factorization p) := by
          rw [← pow_add]
          congr 1
          omega
        _ ≤ p^e * (2*q) := Nat.mul_le_mul_left _ hceil
        _ = 2*n := by rw [← heq]; ring
    · exact And.right
