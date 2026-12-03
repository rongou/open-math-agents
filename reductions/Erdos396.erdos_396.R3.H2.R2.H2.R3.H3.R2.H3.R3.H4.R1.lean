import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3

/-! # Carry tests for the complementary cofactor in the factorial progression

Remove the full power p^e from n-i. If the offset is below p/2 then twice the
cofactor must exceed p^e, and the interval ending just before p^e+p automatically
supplies all e carries. The remaining finite list of tests uses the smaller cofactor. -/
-- Credit: @Aranduil
open Finset
namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3_H4_R1

/-- Explicit witnesses for the starting values of k, with the required factorial congruence. -/
def H1 : Prop := ∀ k : ℕ, k≤6 → ∃ t : ℕ, 0<t ∧
    let n := t*(k+1).factorial^(k+1)-1
    k<n ∧ ∀ p : ℕ,p.Prime → k+1<p → ∀ i≤k,p∣n-i →
      padicValNat p (n-i)≤((Icc 1 (Nat.log p (2*n))).filter (fun j => p^j≤2*(n%p^j))).card

/-- Sharp prime-power criterion, including the boundary primes with p≤2i.
Use a one-bit incoming carry when the offset reaches halfway through its block. -/
def H2 : Prop := ∀ p e u i : ℕ, 1<p → Odd p → 0<e → 0<u → i<p →
    let n := p^e*u+i
    let c := 2*i/p^e
    let positions := (Icc 1 (Nat.log p (2*u+c))).filter (fun j => p^j≤2*(u%p^j)+c)
    (e≤((Icc 1 (Nat.log p (2*n))).filter (fun j => p^j≤2*(n%p^j))).card ↔
      (2*i<p → p^e<2*u) ∧ (p≤2*i ∨ p^e+p≤2*u →
        e≤(if p≤2*i then 1 else 0)+positions.card))

/-- The outstanding existence problem tests the cofactor only beyond the automatic interval.
The exact prime powers come from the individual integers of the descending block. -/
def H3 : Prop := ∀ k : ℕ, 6<k → ∃ t : ℕ, 0<t ∧
    let n := t*(k+1).factorial^(k+1)-1
    k<n ∧ ∀ i≤k, ∀ p : ℕ,p.Prime → k+1<p → p∣n-i →
      let e := padicValNat p (n-i)
      let u := Nat.divMaxPow (n-i) p
      let c := 2*i/p^e
      (2*i<p → p^e<2*u) ∧ (p≤2*i ∨ p^e+p≤2*u →
        e≤(if p≤2*i then 1 else 0)+((Icc 1 (Nat.log p (2*u+c))).filter
          (fun j => p^j≤2*(u%p^j)+c)).card)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3.H4 := by
  intro small transfer tail k
  by_cases h : k≤6
  · exact small k h
  · obtain ⟨t,tp,kn,good⟩ := tail k (by omega)
    let n := t*(k+1).factorial^(k+1)-1
    refine ⟨t,tp,kn,?_⟩
    intro p hp lp i hi dvd
    change p∣n-i at dvd
    change k<n at kn
    let e := padicValNat p (n-i)
    let u := Nat.divMaxPow (n-i) p
    have nonzero : n-i≠0 := by omega
    have pos : 0<e := by
      simpa only [e,← Nat.factorization_def _ hp] using hp.factorization_pos_of_dvd nonzero dvd
    have exactPower : p^e*u=n-i := Nat.pow_padicValNat_mul_divMaxPow _ _
    have up : 0<u := by
      by_contra! hz
      have := Nat.eq_zero_of_le_zero hz
      rw [this,mul_zero] at exactPower
      omega
    have form : p^e*u+i=n := by omega
    have cert := (transfer p e u i hp.one_lt (hp.odd_of_ne_two (by omega)) pos up (by omega)).mpr
      (good i hi p hp lp dvd)
    change e ≤ ((Icc 1 (Nat.log p (2*(p^e*u+i)))).filter (fun j => p^j≤2*((p^e*u+i)%p^j))).card at cert
    rwa [form] at cert

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3_H4_R1
