import OMAReductions.R_oeis_a066023_R1_H2_R1_H1_R1_H2_R1
import Mathlib


namespace LittleMimir.A066023.LowTriple

private def cyclo (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private def product012 (n m : ℤ) : ℤ := (m+1)*(m-n)*(m+n^2)
private def product013 (n m : ℤ) : ℤ := (m+1)*(m-n)*(n^3-m)
private def product023 (n m : ℤ) : ℤ := (m+1)*(m+n^2)*(n^3-m)
private def product123 (n m : ℤ) : ℤ := (m-n)*(m+n^2)*(n^3-m)

private def norm3 (j : ℤ) : ℤ := 343*j^6-343*j^5+147*j^4+49*j^3+119*j^2+21*j+1

private theorem cyclo_lower {n : ℤ} (hn : 28≤n) : (n-1)*n^5<cyclo n := by
  obtain ⟨k,hk,rfl⟩ : ∃ k : ℤ, 0≤k ∧ n=28+k := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem cyclo_pos {n : ℤ} (hn : 28≤n) : 0<cyclo n := by
  exact (mul_nonneg (by omega : 0≤n-1) (by positivity : 0≤n^5)).trans_lt (cyclo_lower hn)

private theorem product_mono {n m M : ℤ} (hn : 0≤n) (hm : n ≤ m) (hM : m ≤ M) :
    product012 n m≤product012 n M := by
  unfold product012
  have h1 : m+1 ≤ M+1 := by linarith only [hM]
  have h2 : m-n ≤ M-n := by linarith only [hM]
  have h3 : m+n^2 ≤ M+n^2 := by linarith only [hM]
  have h0 : 0 ≤ m+1 := by linarith only [hn,hm]
  have hs : 0 ≤ m+n^2 := by nlinarith only [hn,hm,sq_nonneg n]
  exact mul_le_mul (mul_le_mul h1 h2 (sub_nonneg.mpr hm) (by omega)) h3 hs
    (mul_nonneg (by omega) (by omega))

private theorem no_integer_in_bracket {n m j L : ℤ} (hn : 0≤n) (hm : n ≤ m)
    (hL : n≤L) (hl : product012 n L<cyclo n*j) (hh : cyclo n*j<product012 n (L+1)) :
    product012 n m≠cyclo n*j := by
  intro hEq
  by_cases hmL : m≤L
  · exact (not_lt_of_ge (hEq ▸ product_mono hn hm hmL)) hl
  · have hLm : L+1 ≤ m := by omega
    have hSeq := product_mono hn (show n≤L+1 by omega) hLm
    exact (not_lt_of_ge (hEq ▸ hSeq)) hh

/-- The initial three witnesses force a bounded integer coefficient whenever
the original numerator lies below a fixed multiple of the square. -/
private theorem cofactor_height {n m j B : ℤ} (hn : 28≤n) (hm : n < m) (hB : 1≤B)
    (hmB : m≤B*n^2) (hj : 0<j) (hE : product012 n m=cyclo n*j) :
    27*j<28*(B^2*(B+1)) := by
  have hn0 : 0<n := by omega
  have h0 : 0<B*n^2 := by positivity
  have h1 : (B*n^2+1)*(B*n^2-n)<(B*n^2)^2 := by
    nlinarith only [mul_nonneg h0.le (show 0≤n-1 by omega),hn0]
  have h2 : 0<B*n^2+n^2 := by positivity
  have hSupp := mul_lt_mul_of_pos_right h1 h2
  have hM := product_mono (by omega : 0≤n) hm.le hmB
  have hTop : product012 n m < B^2*(B+1)*n^6 := by
    unfold product012 at hM ⊢
    nlinarith only [hM,hSupp]
  have hnP : 0<n^5 := by positivity
  have hL : 27*n^6≤28*((n-1)*n^5) := by
    nlinarith only [mul_nonneg hnP.le (show 0≤n-28 by omega)]
  have hC := mul_lt_mul_of_pos_right (cyclo_lower hn) hj
  have hL' := mul_le_mul_of_nonneg_right hL hj.le
  apply lt_of_mul_lt_mul_right _ (show 0≤n^6 by positivity)
  nlinarith only [hL',hC,hTop,hE]

/-- The all-low support 0,1,2 is impossible at or below the original square. -/
private theorem exclude012_below_square {n m g u c : ℤ} (hn : 28≤n) (hu : 29≤u) (hg : 0<g)
    (hc : 0<c) (hm : n < m) (hmU : m≤n^2) (hN : n+1=g*u)
    (hE : product012 n m=cyclo n*(g^3*c)) (hNorm : u∣norm3 (g^3*c)) : False := by
  have hp := product_mono (by omega : 0≤n) hm.le hmU
  have hgap : product012 n (n^2)=2*cyclo n-2*(n^2-n+1) := by unfold product012 cyclo; ring
  have hz : 0<n^2-n+1 := by nlinarith only [mul_nonneg (show 0≤n by omega) (show 0≤n-1 by omega)]
  have htop : g^3*c<2 := by
    apply lt_of_mul_lt_mul_left _ (cyclo_pos hn).le
    nlinarith only [hp,hgap,hz,hE]
  have he : g^3*c=1 := by
    have hPositive : 0<g^3*c := by positivity
    omega
  have hg3 : g≤g^3 := by
    nlinarith only [mul_nonneg (show 0≤g^2+g by positivity) (show 0≤g-1 by omega),
      mul_nonneg hg.le (show 0≤g-1 by omega)]
  have hg1 : g=1 := by
    have hGG := mul_le_mul_of_nonneg_left (show 1≤c by omega) (show 0≤g^3 by positivity)
    omega
  rw [he,show norm3 1=337 by norm_num [norm3]] at hNorm
  have hU' : u.toNat∣337 := by
    exact_mod_cast (show (u.toNat:ℤ)∣(337:ℤ) by simpa [Int.toNat_of_nonneg (show 0≤u by omega)] using hNorm)
  have hU : u.toNat=337 := Nat.dvd_prime_two_le (by norm_num : Nat.Prime 337) (by omega) |>.mp hU'
  have hn336 : n=336 := by
    have hCast : (u.toNat:ℤ)=u := Int.toNat_of_nonneg (by omega)
    rw [hU] at hCast
    rw [hg1] at hN
    omega
  rw [he,hn336,mul_one] at hE
  have H := no_integer_in_bracket (n:=336) (m:=m) (j:=1) (L:=85256)
    (by decide) (by omega) (by decide) (by decide) (by decide)
  exact H (by simpa only [mul_one] using hE)

end LittleMimir.A066023.LowTriple

open scoped BigOperators

namespace OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H2_R1_H1_R1

open LittleMimir.A066023.LowTriple

/-- The cyclotomic polynomial in the coordinate m+1. -/
private def shiftedCyclo (x : ℤ) : ℤ := x^6-7*x^5+21*x^4-35*x^3+35*x^2-21*x+7

private def homogeneous (h x a b c d e f : ℤ) : ℤ :=
  a*h^5+b*h^4*x+c*h^3*x^2+d*h^2*x^3+e*h*x^4+f*x^5

private def phaseDenominator : ℕ → ℤ
  | 3 => 5461
  | 4 => 36163
  | 5 => 23622901
  | 6 => 158369
  | 7 => 39904
  | _ => 1

private def phaseInverse (k : ℕ) (h j : ℤ) : ℤ :=
  match k with
  | 3 => homogeneous h j (-16632) (-209188) (-74956) (-320852) 688156 (-641753)
  | 4 => homogeneous h j 3968 (-375942) (-488467) (-56784) 69972 (-93492)
  | 5 => homogeneous h j 29570100 (-366807784) (-488045152) (-133818517) 15250480 (-14384580)
  | 6 => homogeneous h j (-187967) 4400839 2449661 981761 (-16447) 17267
  | 7 => homogeneous h j 15015 589557 (-3306) 58986 (-13) 241
  | _ => 0

private def cyclo (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private def witness (n u v : ℤ) (i : Fin 7) : ℤ :=
  ![v,v-u,v+(n-1)*u,(n^2-n+1)*u-v,(n^3-n^2+n-1)*u+v,n^2*v-(n-1)*u,n*v-u] i

private def orientation (i : Fin 7) : ℤ := if i.val=3 ∨ i.val=6 then -1 else 1

private def supportNorm (k : ℕ) (j : ℤ) : ℤ :=
  match k with
  | 1 => 16807*j^6-16807*j^5+7203*j^4-1715*j^3+245*j^2-21*j+1
  | 2 => 2401*j^6-2401*j^5+1029*j^4-245*j^3+49*j^2+7*j+1
  | 3 => 343*j^6-343*j^5+147*j^4+49*j^3+119*j^2+21*j+1
  | 4 => 49*j^6-49*j^5+49*j^4+231*j^3+161*j^2+7*j+1
  | 5 => 7*j^6-7*j^5+63*j^4+245*j^3+175*j^2-21*j+1
  | 6 => j^6-j^5+57*j^4+139*j^3+253*j^2-29*j+1
  | 7 => j^6+245*j^4+2499*j^2+7
  | _ => 1

private def support (q : Fin 7 → ℤ) : Finset (Fin 7) :=
  Finset.univ.filter fun i => q i ≠ 1

private def chart (n m g u v c : ℤ) (q : Fin 7 → ℤ) : Prop :=
  28≤n ∧ 0<g ∧ n+1=g*u ∧ m+1=g*v ∧
  29≤u ∧ u<v ∧ v<(n^2-n+1)*u ∧
  (∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ cyclo n → (p:ℤ)^e < 2*n^4) ∧
  IsCoprime u v ∧ IsCoprime u (g*cyclo n) ∧ IsCoprime (7:ℤ) (g*cyclo n) ∧
  (∀ p : ℕ, p.Prime → (p:ℤ) ∣ u → p%14=1) ∧
  u∣cyclo m ∧ cyclo n∣v*cyclo m ∧
  (∀ i, 0<q i) ∧ (∀ i, q i∣witness n u v i) ∧ (∏ i, q i)=cyclo n ∧
  (∀ i k, i≠k → IsCoprime (q i) (witness n u v k)) ∧
  0<c ∧ (∏ i ∈ support q, witness n u v i)=cyclo n*c ∧ IsCoprime u c ∧
  ((g*v)^(support q).card ≡ 7*(∏ i ∈ support q, orientation i)*g^(support q).card*c [ZMOD u]) ∧
  u∣supportNorm (support q).card ((∏ i ∈ support q, orientation i)*g^(support q).card*c)

private def signedCofactor (g c : ℤ) (q : Fin 7 → ℤ) : ℤ :=
  (∏ i ∈ support q, orientation i)*g^(support q).card*c

private def phaseData (k : ℕ) (u x j : ℤ) : Prop :=
  u∣shiftedCyclo x ∧
  (phaseDenominator k*x ≡ phaseInverse k 1 j [ZMOD u]) ∧
  (IsCoprime u (phaseDenominator k) → ∀ y : ℤ, u∣shiftedCyclo y →
    (y^k ≡ 7*j [ZMOD u]) → x ≡ y [ZMOD u]) ∧
  (∀ (p : ℤ) (a : ℕ), Prime p → 0<a → p^a∣u → (¬p^a∣phaseDenominator k) →
    ∀ y : ℤ, p^a∣shiftedCyclo y → (y^k ≡ 7*j [ZMOD p^a]) → p^a∣x-y) ∧
  (k=4 → (841:ℤ)∣u → ∀ y : ℤ, (841:ℤ)∣shiftedCyclo y →
    (y^4 ≡ 7*j [ZMOD 841]) → x ≡ y [ZMOD 841])

private def tripleData (p a b r u x j : ℤ) : Prop :=
  p∣u → ∀ y : ℤ, p∣shiftedCyclo y → (y^3 ≡ 7*j [ZMOD p]) →
    (x ≡ y [ZMOD p]) ∨ ((j ≡ r [ZMOD p]) ∧
      (((x ≡ a [ZMOD p]) ∧ (y ≡ b [ZMOD p])) ∨
        ((x ≡ b [ZMOD p]) ∧ (y ≡ a [ZMOD p]))))

/-- The first three witnesses force the original numerator above its square
and bound the scaled cofactor below every fixed multiple of that square. -/
def H1 : Prop :=
  ∀ (n m g u v c : ℤ) (q : Fin 7 → ℤ), chart n m g u v c q → (support q).card=3 →
    support q={0,1,2} → phaseData 3 u (g*v) (signedCofactor g c q) →
    tripleData 43 9 23 12 u (g*v) (signedCofactor g c q) →
    tripleData 127 96 112 44 u (g*v) (signedCofactor g c q) → n^2 < m →
    (∀ B : ℤ, 1≤B → m≤B*n^2 → 27*(g^3*c)<28*(B^2*(B+1))) → False

/-- The other three-witness supports retain the original chart and phase. -/
def H2 : Prop :=
  ∀ (n m g u v c : ℤ) (q : Fin 7 → ℤ), chart n m g u v c q → (support q).card=3 →
    support q≠{0,1,2} → phaseData 3 u (g*v) (signedCofactor g c q) →
    tripleData 43 9 23 12 u (g*v) (signedCofactor g c q) →
    tripleData 127 96 112 44 u (g*v) (signedCofactor g c q) → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro initial other
  unfold OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H2_R1.H1
  intro n m g u v c q hChart hCard hPhase h43 h127
  change chart n m g u v c q at hChart
  change (support q).card=3 at hCard
  change phaseData 3 u (g*v) (signedCofactor g c q) at hPhase
  change tripleData 43 9 23 12 u (g*v) (signedCofactor g c q) at h43
  change tripleData 127 96 112 44 u (g*v) (signedCofactor g c q) at h127
  by_cases hS : support q={0,1,2}
  · have hData := hChart
    rcases hData with ⟨hn,hg,hN,hM,hu,huv,_,_,_,_,_,_,_,_,_,_,_,_,hc,hProd,_,_,hNorm⟩
    have hm : n < m := by
      nlinarith only [hN,hM,mul_lt_mul_of_pos_left huv hg]
    rw [hS,Finset.prod_insert (by decide),Finset.prod_insert (by decide),
      Finset.prod_singleton] at hProd
    have hW0 : g*witness n u v 0=m+1 := hM.symm
    have hW1 : g*witness n u v 1=m-n := by
      change g*(v-u)=m-n
      linear_combination hN-hM
    have hW2 : g*witness n u v 2=m+n^2 := by
      change g*(v+(n-1)*u)=m+n^2
      linear_combination -(n-1)*hN-hM
    have hExact : product012 n m=cyclo n*(g^3*c) := by
      unfold product012
      rw [←hW0,←hW1,←hW2]
      linear_combination g^3*hProd
    have hN3 : u∣norm3 (g^3*c) := by
      rw [hCard,hS,Finset.prod_insert (by decide),Finset.prod_insert (by decide),
        Finset.prod_singleton] at hNorm
      norm_num [orientation,supportNorm,norm3] at hNorm ⊢
      exact hNorm
    have hHigh : n^2 < m := by
      by_contra! hLow
      exact exclude012_below_square hn hu hg hc hm hLow hN hExact hN3
    exact initial n m g u v c q hChart hCard hS hPhase h43 h127 hHigh
      (fun B hB hMB => cofactor_height hn hm hB hMB (by positivity) hExact)
  · exact other n m g u v c q hChart hCard hS hPhase h43 h127

end OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H2_R1_H1_R1
