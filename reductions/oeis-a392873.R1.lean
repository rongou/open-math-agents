import OMAStatements.S_oeis_a392873

/-!
The least nonzero primorial digit of the derivative in any putative
counterexample must be one. Its place prime p occurs exactly once in k.
Removing p leaves a strictly smaller nonsquarefree cofactor u. The remaining
condition uses only the radix positions after p.
-/

namespace OMA.R_oeis_a392873_R1

open OMA.S_oeis_a392873
open scoped BigOperators


private theorem primeAt (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem place_succ (i : ℕ) : (∏ j ∈ Finset.range (i+1), Nat.nth Nat.Prime j) = (∏ j ∈ Finset.range i, Nat.nth Nat.Prime j) * Nat.nth Nat.Prime i :=
  Finset.prod_range_succ _ _

private theorem not_dvd_place (i : ℕ) : ¬ Nat.nth Nat.Prime i ∣ (∏ j ∈ Finset.range i, Nat.nth Nat.Prime j) := by
  intro hd
  obtain ⟨j,hj,hdiv⟩ := ((primeAt i).prime.dvd_finsetProd_iff _).mp hd
  have hlt : Nat.nth Nat.Prime j < Nat.nth Nat.Prime i :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Finset.mem_range.mp hj)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (primeAt j).pos hdiv)

private theorem code_zero (f i : ℕ) : expAux f i 0 = 1 := by cases f <;> simp [expAux]

private theorem code_stable (f : ℕ) : ∀ g i m, m ≤ f → m ≤ g → expAux f i m = expAux g i m := by
  induction f with
  | zero => intro g i m hm _; have := Nat.eq_zero_of_le_zero hm; subst m; simp [code_zero]
  | succ f ih =>
    intro g i m hf hg
    by_cases h0 : m = 0
    · simp [h0, code_zero]
    cases g with
    | zero => omega
    | succ g =>
      simp only [expAux, if_neg h0]
      have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (primeAt i).one_lt
      rw [ih g (i+1) (m / Nat.nth Nat.Prime i) (by omega) (by omega)]

private theorem split_digits (fuel : ℕ) : ∀ i m, 0 < m → m ≤ fuel →
    ∃ j b t : ℕ, i ≤ j ∧ 0 < b ∧ b < Nat.nth Nat.Prime j ∧
      (∏ j ∈ Finset.range i, Nat.nth Nat.Prime j) * m = (∏ j ∈ Finset.range j, Nat.nth Nat.Prime j) * (b + Nat.nth Nat.Prime j*t) ∧
      expAux fuel i m = Nat.nth Nat.Prime j^b * expAux t (j+1) t := by
  induction fuel with
  | zero => intro i m hm hf; omega
  | succ f ih =>
    intro i m hm hf
    let p := Nat.nth Nat.Prime i
    let t := m / p
    have hlt : t < m := Nat.div_lt_self hm (primeAt i).one_lt
    have ht : t ≤ f := by omega
    by_cases hz : m % p = 0
    · have hv : p ∣ m := Nat.dvd_of_mod_eq_zero hz
      have hpos : 0 < t := Nat.div_pos (Nat.le_of_dvd hm hv) (primeAt i).pos
      obtain ⟨j,b,u,hj,hb,hbp,he,hcode⟩ := ih (i+1) t hpos ht
      refine ⟨j,b,u,by omega,hb,hbp,?_,?_⟩
      · calc (∏ j ∈ Finset.range i, Nat.nth Nat.Prime j)*m = ((∏ j ∈ Finset.range i, Nat.nth Nat.Prime j)*p)*t := by rw [mul_assoc, Nat.mul_div_cancel' hv]
             _ = _ := by rwa [← place_succ]
      · simp only [expAux, if_neg hm.ne']
        change p ^ (m%p) * expAux f (i+1) t = _
        simpa [hz] using hcode
    · refine ⟨i,m%p,t,le_rfl,Nat.pos_of_ne_zero hz,Nat.mod_lt _ (primeAt i).pos,?_,?_⟩
      · rw [show m%p+p*t=m from Nat.mod_add_div m p]
      · simp only [expAux, if_neg hm.ne']
        change p^(m%p) * expAux f (i+1) t = _
        rw [code_stable f t (i+1) t ht le_rfl]

private theorem deriv_pos {k : ℕ} (hk : 1 < k) : 0 < arithDeriv k := by
  obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd hk.ne'
  have hpos : 0 < k := by omega
  have he := hp.factorization_pos_of_dvd hpos.ne' hpk
  have hm : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpk,hpos.ne'⟩
  have hterm := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hpos hpk) hp.pos) he
  exact hterm.trans_le (Finset.single_le_sum (fun q _ => Nat.zero_le (k/q*k.factorization q)) hm)

private theorem square_dvd_deriv {k p : ℕ} (hp : p.Prime) (hpk : p*p ∣ k) : p ∣ arithDeriv k := by
  have hd : p ∣ k := dvd_trans (dvd_mul_right p p) hpk
  apply Finset.dvd_sum
  intro q hq
  obtain ⟨hqp,hqk,_⟩ := Nat.mem_primeFactors.mp hq
  apply dvd_mul_of_dvd_left
  apply (Nat.dvd_div_iff_mul_dvd hqk).mpr
  by_cases he : p=q
  · simpa [← he] using hpk
  · simpa only [Nat.mul_comm q p] using ((Nat.coprime_primes hp hqp).mpr he).mul_dvd_of_dvd_of_dvd hd hqk

/-- The Leibniz rule at a new prime factor. -/
def H1 : Prop := ∀ p u : ℕ, p.Prime → 0 < u → ¬ p ∣ u →
  arithDeriv (p*u) = u + p*arithDeriv u

/-- A counterexample after stripping its first active digit would have to
provide a nonsquarefree cofactor u and a primorial tail dividing u. -/
def H2 : Prop := ∀ i t u : ℕ, 0 < u → ¬ Squarefree u → ¬ Nat.nth Nat.Prime i ∣ u →
  u + Nat.nth Nat.Prime i*arithDeriv u = (∏ j ∈ Finset.range i, Nat.nth Nat.Prime j)*(1 + Nat.nth Nat.Prime i*t) →
  ¬ expAux t (i+1) t ∣ u

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392873.main := by
  intro hLeib tail k hns hle hdiv
  have hk : 1 < k := by
    by_contra! hsmall
    interval_cases k <;> simp [a327859, primExp, arithDeriv, expAux] at *
  let D := arithDeriv k
  obtain ⟨i,b,t,_,hb,hbp,he,hcode⟩ := split_digits D 0 D (deriv_pos hk) le_rfl
  let p := Nat.nth Nat.Prime i
  have hp := primeAt i
  have hx : D = (∏ j ∈ Finset.range i, Nat.nth Nat.Prime j)*(b+p*t) := by simpa using he
  have missing : ¬p ∣ D := by
    intro hd
    rw [hx] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact not_dvd_place i h
    · have hpb : p ∣ b := (Nat.dvd_add_iff_left (dvd_mul_right p t)).mpr h
      exact (not_le_of_gt hbp) (Nat.le_of_dvd hb hpb)
  change expAux D 0 D ∣ k at hdiv
  rw [hcode] at hdiv
  have hd : p^b ∣ k := dvd_trans (dvd_mul_right _ _) hdiv
  have hpk : p ∣ k := dvd_trans (dvd_pow_self p hb.ne') hd
  have no_square : ¬p*p ∣ k := fun h => missing (square_dvd_deriv hp h)
  have hb1 : b=1 := by
    by_contra! hne
    have h2 : 2 ≤ b := by omega
    exact no_square (by simpa [pow_two] using (pow_dvd_pow p h2).trans hd)
  subst b
  obtain ⟨u,hu⟩ := hpk
  have hpu : ¬p ∣ u := fun hv => no_square (hu ▸ Nat.mul_dvd_mul_left p hv)
  have hpos : 0 < u := by by_contra! hh; have := Nat.eq_zero_of_le_zero hh; simp_all
  have huns : ¬Squarefree u := fun hs => hns (hu ▸ (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hpu)).mpr ⟨hp.squarefree,hs⟩)
  have equation : u+p*arithDeriv u=(∏ j ∈ Finset.range i, Nat.nth Nat.Prime j)*(1+p*t) := by
    rw [← hLeib p u hp hpos hpu, ← hu]
    exact hx
  apply tail i t u hpos huns hpu equation
  rw [hu, pow_one] at hdiv
  exact (Nat.dvd_of_mul_dvd_mul_left hp.pos hdiv)

end OMA.R_oeis_a392873_R1
