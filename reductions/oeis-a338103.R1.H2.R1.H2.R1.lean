import OMAReductions.R_oeis_a338103_R1_H2_R1

-- Credit: @mrcoven94

namespace OMA.R_oeis_a338103_R1_H2_R1_H2_R1

/-- The offsets x²+y²+z² on the two planes with linear sum 4 or 16. -/
private def offsets : List ℕ := [2, 4, 5, 16, 19, 20, 21, 22, 24, 26, 29, 32, 35, 38, 42, 44, 52, 53, 58, 59, 61, 64, 69, 80, 86, 104, 109, 123, 148, 170, 197, 256]

private def SmallPlane (n : ℕ) : Prop := ∃ d ∈ offsets, ∃ w : ℕ, n = d + w^2

private def Represented (n : ℕ) : Prop :=
  ∃ x y z w k : ℕ, 1 ≤ k ∧ n = x^2+y^2+z^2+w^2 ∧ x+2*y+3*z=4^k

private theorem smallPlane_sound {n : ℕ} (h : SmallPlane n) : Represented n := by
  obtain ⟨d, hd, w, rfl⟩ := h
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,0,1,w,1,by decide,rfl,rfl⟩
  · exact ⟨0,2,0,w,1,by decide,rfl,rfl⟩
  · exact ⟨2,1,0,w,1,by decide,rfl,rfl⟩
  · exact ⟨4,0,0,w,1,by decide,rfl,rfl⟩
  · exact ⟨1,3,3,w,2,by decide,rfl,rfl⟩
  · exact ⟨0,2,4,w,2,by decide,rfl,rfl⟩
  · exact ⟨2,1,4,w,2,by decide,rfl,rfl⟩
  · exact ⟨3,2,3,w,2,by decide,rfl,rfl⟩
  · exact ⟨2,4,2,w,2,by decide,rfl,rfl⟩
  · exact ⟨1,0,5,w,2,by decide,rfl,rfl⟩
  · exact ⟨4,3,2,w,2,by decide,rfl,rfl⟩
  · exact ⟨4,0,4,w,2,by decide,rfl,rfl⟩
  · exact ⟨3,5,1,w,2,by decide,rfl,rfl⟩
  · exact ⟨1,6,1,w,2,by decide,rfl,rfl⟩
  · exact ⟨5,4,1,w,2,by decide,rfl,rfl⟩
  · exact ⟨6,2,2,w,2,by decide,rfl,rfl⟩
  · exact ⟨4,6,0,w,2,by decide,rfl,rfl⟩
  · exact ⟨2,7,0,w,2,by decide,rfl,rfl⟩
  · exact ⟨7,0,3,w,2,by decide,rfl,rfl⟩
  · exact ⟨7,3,1,w,2,by decide,rfl,rfl⟩
  · exact ⟨6,5,0,w,2,by decide,rfl,rfl⟩
  · exact ⟨0,8,0,w,2,by decide,rfl,rfl⟩
  · exact ⟨8,1,2,w,2,by decide,rfl,rfl⟩
  · exact ⟨8,4,0,w,2,by decide,rfl,rfl⟩
  · exact ⟨9,2,1,w,2,by decide,rfl,rfl⟩
  · exact ⟨10,0,2,w,2,by decide,rfl,rfl⟩
  · exact ⟨10,3,0,w,2,by decide,rfl,rfl⟩
  · exact ⟨11,1,1,w,2,by decide,rfl,rfl⟩
  · exact ⟨12,2,0,w,2,by decide,rfl,rfl⟩
  · exact ⟨13,0,1,w,2,by decide,rfl,rfl⟩
  · exact ⟨14,1,0,w,2,by decide,rfl,rfl⟩
  · exact ⟨16,0,0,w,2,by decide,rfl,rfl⟩

/-- The finite interval below the OEIS search cutoff. Only k = 3,4,5,6
remain: Cauchy-Schwarz gives (x+2y+3z)² ≤ 14n. For each y,z, the square
root test determines w. -/
def H1 : Prop := ∀ n : ℕ, 10000 < n → n < 5000000 → n%8 ≠ 0 → n%8 ≠ 2 →
  ¬ SmallPlane n → ∃ k y z : ℕ, 3 ≤ k ∧ k ≤ 6 ∧ 2*y+3*z ≤ 4^k ∧
    let x := 4^k - (2*y+3*z)
    let b := x^2+y^2+z^2
    n = b + (n-b).sqrt^2

/-- A representation of the residual by u²+5w². The two inequalities
ensure that the inverse coordinates are nonnegative. One congruence
modulo five makes both coordinates integral. -/
def H2 : Prop := ∀ n : ℕ, 5000000 ≤ n → n%8 ≠ 0 → n%8 ≠ 2 → ¬ SmallPlane n →
  ∃ (k z w : ℕ) (u : ℤ), 3 ≤ k ∧
    let s : ℤ := 4^k - 3*(z:ℤ)
    0 ≤ s+2*u ∧ u ≤ 2*s ∧ 5 ∣ s+2*u ∧
      5*(n:ℤ) = s^2 + u^2 + 5*(z:ℤ)^2 + 5*(w:ℤ)^2

private theorem norm_sound {n k z w : ℕ} {u : ℤ} (hk : 3 ≤ k)
    (s : ℤ) (hs : s = 4^k - 3*(z:ℤ)) (ha : 0 ≤ s+2*u)
    (hb : u ≤ 2*s) (hc : 5 ∣ s+2*u)
    (hn : 5*(n:ℤ) = s^2+u^2+5*(z:ℤ)^2+5*(w:ℤ)^2) : Represented n := by
  obtain ⟨a, he⟩ := hc
  let b := 2*a-u
  have hxy : a+2*b = s := by dsimp [b]; omega
  have hu : 2*a-b = u := by dsimp [b]; ring
  have ha' : 0 ≤ a := by omega
  have hb' : 0 ≤ b := by omega
  have hsum : (n:ℤ) = a^2+b^2+(z:ℤ)^2+(w:ℤ)^2 := by
    rw [← hxy, ← hu] at hn
    linarith only [show 5*(n:ℤ) = 5*(a^2+b^2+(z:ℤ)^2+(w:ℤ)^2) by
      calc
        _ = _ := hn
        _ = _ := by ring]
  refine ⟨a.toNat,b.toNat,z,w,k,by omega,?_,?_⟩
  · zify
    simpa only [Int.toNat_of_nonneg ha', Int.toNat_of_nonneg hb'] using hsum
  · have hlin : a+2*b+3*(z:ℤ) = 4^k := by omega
    zify
    simpa only [Int.toNat_of_nonneg ha', Int.toNat_of_nonneg hb'] using hlin

theorem main : H1 → H2 → OMA.R_oeis_a338103_R1_H2_R1.H2 := by
  intro hfin hinf n hn hlo
  obtain ⟨_, h0, h2, hbad⟩ := hn
  exfalso
  apply hbad
  by_cases hsmall : SmallPlane n
  · exact smallPlane_sound hsmall
  by_cases hcut : n < 5000000
  · obtain ⟨k,y,z,hk,_,hbound,he⟩ := hfin n hlo hcut h0 h2 hsmall
    let x := 4^k-(2*y+3*z)
    let b := x^2+y^2+z^2
    refine ⟨x,y,z,(n-b).sqrt,k,by omega,he,?_⟩
    dsimp [x]
    omega
  · obtain ⟨k,z,w,u,hk,ha,hb,hc,hnorm⟩ := hinf n (by omega) h0 h2 hsmall
    exact norm_sound hk _ rfl ha hb hc hnorm

end OMA.R_oeis_a338103_R1_H2_R1_H2_R1
