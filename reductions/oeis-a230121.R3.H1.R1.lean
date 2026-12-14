import OMAReductions.R_oeis_a230121_R3

/-!
Quadratic parametrizations for the exceptional triangular family in A230121.
Credit: @damred

Write k = p*s + r. Searching for quadratics X, Y, Z, T with
X² + Y² + Z² − T² = 2 and X + Y + Z = k(k+1) − 3 gives candidate odd
coordinates. Subtract one from each to get the even polynomials in `family`.
Shifting s by two ensures that the coefficients are nonnegative and Z is largest.
H1 through H3 are independent constructions that do not need primality.
The modulus 35 construction and the small cases are proved here.

Before imposing primality, the two classes modulo 15 give 107198 residues
modulo 803985 = lcm(15,13,19,31,35). The restrictions in H4 retain
5 * 3 * 9 * 10 = 1350 of them by the Chinese remainder theorem.
-/

namespace OMA.R_oeis_a230121_R3_H1_R1

def H1 : Prop := ∀ n k : ℕ, 70 ≤ k → k*(k+1) = 2*(n+3) →
    ¬ (k % 13 = 1 ∨ k % 13 = 6 ∨ k % 13 = 11) →
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2

def H2 : Prop := ∀ n k : ℕ, 70 ≤ k → k*(k+1) = 2*(n+3) →
    ¬ (k % 19 = 0 ∨ k % 19 = 4 ∨ k % 19 = 5 ∨ k % 19 = 8 ∨ k % 19 = 9 ∨
      k % 19 = 10 ∨ k % 19 = 13 ∨ k % 19 = 14 ∨ k % 19 = 18) →
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2

def H3 : Prop := ∀ n k : ℕ, 70 ≤ k → k*(k+1) = 2*(n+3) →
    ¬ (k % 31 = 4 ∨ k % 31 = 5 ∨ k % 31 = 10 ∨ k % 31 = 11 ∨ k % 31 = 14 ∨
      k % 31 = 16 ∨ k % 31 = 19 ∨ k % 31 = 20 ∨ k % 31 = 25 ∨ k % 31 = 26) →
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2

def H4 : Prop := ∀ n k : ℕ, 70 ≤ k → (k % 15 = 4 ∨ k % 15 = 10) →
    k*(k+1) = 2*(n+3) → (4*n+13).Prime →
    (k % 13 = 1 ∨ k % 13 = 6 ∨ k % 13 = 11) →
    (k % 19 = 0 ∨ k % 19 = 4 ∨ k % 19 = 5 ∨ k % 19 = 8 ∨ k % 19 = 9 ∨
      k % 19 = 10 ∨ k % 19 = 13 ∨ k % 19 = 14 ∨ k % 19 = 18) →
    (k % 31 = 4 ∨ k % 31 = 5 ∨ k % 31 = 10 ∨ k % 31 = 11 ∨ k % 31 = 14 ∨
      k % 31 = 16 ∨ k % 31 = 19 ∨ k % 31 = 20 ∨ k % 31 = 25 ∨ k % 31 = 26) →
    (k % 35 = 0 ∨ k % 35 = 5 ∨ k % 35 = 15 ∨ k % 35 = 19 ∨ k % 35 = 29) →
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2

theorem evenQuad (a b c s : ℕ) (h : (a+b)%2 = 0) (hc : c%2 = 0) :
    ∃ x : ℕ, a*s*s + b*s + c = 2*x := by
  refine ⟨(a*s*s + b*s + c)/2, ?_⟩
  have hm : (a*s*s + b*s + c)%2 = 0 := by
    rw [Nat.add_mod, hc, Nat.add_zero, Nat.mod_mod, ← Nat.add_mul, Nat.mul_mod]
    have hs : s%2 = 0 ∨ s%2 = 1 := by omega
    rcases hs with hs | hs
    · rw [hs, Nat.mul_zero]
    · rw [hs, Nat.mul_one, Nat.mod_mod, Nat.add_mod, Nat.mul_mod, hs, Nat.mul_one,
          Nat.mod_mod, ← Nat.add_mod, h]
  omega

theorem twiceTri (x : ℕ) : x*(x+1)/2 * 2 = x*(x+1) := by
  have h : x*(x+1)%2 = 0 := by
    rw [Nat.mul_mod, Nat.add_mod]
    have hx : x%2 = 0 ∨ x%2 = 1 := by omega
    rcases hx with hx | hx <;> rw [hx] <;> decide
  omega

theorem quadLe (a b c d e f s : ℕ) (ha : a ≤ d) (hb : b ≤ e) (hc : c ≤ f) :
    a*s*s + b*s + c ≤ d*s*s + e*s + f :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right s (Nat.mul_le_mul_right s ha))
    (Nat.mul_le_mul_right s hb)) hc

/- Each row gives the coefficients, in descending order, of twice each of
the four witnesses. Check parity, order and the three plus five coefficients
of the sum and triangular sum identities. -/
set_option maxHeartbeats 2000000 in
theorem family (n s p r a b c d e f g h i u v w : ℕ)
    (hk : (p*s+r)*(p*s+r+1) = 2*(n+3))
    (cert : (a+b)%2 = 0 ∧ c%2 = 0 ∧ (d+e)%2 = 0 ∧ f%2 = 0 ∧
      (g+h)%2 = 0 ∧ i%2 = 0 ∧ (u+v)%2 = 0 ∧ w%2 = 0 ∧
      0 < c ∧ 0 < f ∧ a ≤ g ∧ b ≤ h ∧ c ≤ i ∧ d ≤ g ∧ e ≤ h ∧ f ≤ i ∧
      a+d+g = p*p ∧ b+e+h = p*(2*r+1) ∧ c+f+i+6 = r*(r+1) ∧
      a*a+d*d+g*g = u*u ∧ a*b+d*e+g*h = u*v ∧
      (b*b+2*a*(c+1))+(e*e+2*d*(f+1))+(h*h+2*g*(i+1)) = v*v+2*u*(w+1) ∧
      b*(c+1)+e*(f+1)+h*(i+1) = v*(w+1) ∧ c*(c+2)+f*(f+2)+i*(i+2) = w*(w+2)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  obtain ⟨hab, hc, hde, hf, hgh, hi, huv, hw, hpos, hposy, hag, hbh, hci, hdg, heh, hfi,
    hs₂, hs₁, hs₀, ht₄, ht₃, ht₂, ht₁, ht₀⟩ := cert
  obtain ⟨x, hx⟩ := evenQuad a b c s hab hc
  obtain ⟨y, hy⟩ := evenQuad d e f s hde hf
  obtain ⟨z, hz⟩ := evenQuad g h i s hgh hi
  obtain ⟨t, ht⟩ := evenQuad u v w s huv hw
  have hxz := quadLe a b c g h i s hag hbh hci
  have hyz := quadLe d e f g h i s hdg heh hfi
  have hsum : 2*x + 2*y + 2*z + 6 = 2*(n+3) := by
    rw [← hx, ← hy, ← hz, ← hk]
    calc
      _ = (a+d+g)*s^2 + (b+e+h)*s + (c+f+i+6) := by grind only
      _ = _ := by rw [hs₂, hs₁, hs₀]; grind only
  have htri : x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
    have heq : (2*x)*(2*x+2) + (2*y)*(2*y+2) + (2*z)*(2*z+2) = (2*t)*(2*t+2) := by
      rw [← hx, ← hy, ← hz, ← ht]
      calc
        _ = (a*a+d*d+g*g)*s^4 + 2*(a*b+d*e+g*h)*s^3 +
            ((b*b+2*a*(c+1))+(e*e+2*d*(f+1))+(h*h+2*g*(i+1)))*s^2 +
            2*(b*(c+1)+e*(f+1)+h*(i+1))*s + (c*(c+2)+f*(f+2)+i*(i+2)) := by grind only
        _ = _ := by rw [ht₄, ht₃, ht₂, ht₁, ht₀]; grind only
    have hu : x*(x+1) + y*(y+1) + z*(z+1) = t*(t+1) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      calc
        _ = (2*x)*(2*x+2) + (2*y)*(2*y+2) + (2*z)*(2*z+2) := by grind only
        _ = _ := by rw [heq]; grind only
    have hx' := twiceTri x
    have hy' := twiceTri y
    have hz' := twiceTri z
    have ht' := twiceTri t
    omega
  rcases Nat.le_total x y with hxy | hyx
  · exact ⟨x, y, z, t, by omega, hxy, by omega, by omega, htri⟩
  · exact ⟨y, x, z, t, by omega, hyx, by omega, by omega, by omega⟩

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a230121_R3.H1 := by
  intro h₁ h₂ h₃ h₄ n k hn h15 hk hp
  by_cases hlarge : 70 ≤ k
  case neg =>
    have hsmall : k = 4 ∨ k = 10 ∨ k = 19 ∨ k = 25 ∨ k = 34 ∨ k = 40 ∨
        k = 49 ∨ k = 55 ∨ k = 64 := by omega
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · have h : n = 52 := by omega
      subst n
      exact ⟨3, 8, 41, 42, by decide⟩
    · have h : n = 187 := by omega
      subst n
      exact ⟨12, 70, 105, 127, by decide⟩
    · have h : n = 322 := by omega
      subst n
      exact ⟨3, 125, 194, 231, by decide⟩
    · have h : n = 592 := by omega
      subst n
      exact ⟨3, 78, 511, 517, by decide⟩
    · have h : n = 817 := by omega
      subst n
      exact ⟨3, 330, 484, 586, by decide⟩
    · have h : n = 1222 := by omega
      subst n
      exact ⟨8, 294, 920, 966, by decide⟩
    · have h : n = 1537 := by omega
      subst n
      exact ⟨5, 212, 1320, 1337, by decide⟩
    · have h : n = 2077 := by omega
      subst n
      exact ⟨3, 425, 1649, 1703, by decide⟩
  by_cases h13 : k % 13 = 1 ∨ k % 13 = 6 ∨ k % 13 = 11
  case neg => exact h₁ n k hlarge hk h13
  by_cases h19 : k % 19 = 0 ∨ k % 19 = 4 ∨ k % 19 = 5 ∨ k % 19 = 8 ∨ k % 19 = 9 ∨
      k % 19 = 10 ∨ k % 19 = 13 ∨ k % 19 = 14 ∨ k % 19 = 18
  case neg => exact h₂ n k hlarge hk h19
  by_cases h31 : k % 31 = 4 ∨ k % 31 = 5 ∨ k % 31 = 10 ∨ k % 31 = 11 ∨ k % 31 = 14 ∨
      k % 31 = 16 ∨ k % 31 = 19 ∨ k % 31 = 20 ∨ k % 31 = 25 ∨ k % 31 = 26
  case neg => exact h₃ n k hlarge hk h31
  by_cases h35 : k % 35 = 0 ∨ k % 35 = 5 ∨ k % 35 = 15 ∨ k % 35 = 19 ∨ k % 35 = 29
  · exact h₄ n k hlarge h15 hk hp h13 h19 h31 h35
  clear h13 h19 h31
  have h5 : k % 35 % 5 = 0 ∨ k % 35 % 5 = 4 := by
    rw [Nat.mod_mod_of_dvd k (by decide : 5 ∣ 35)]
    rw [← Nat.mod_mod_of_dvd k (by decide : 5 ∣ 15)]
    rcases h15 with ha | ha <;> rw [ha] <;> decide
  clear h15
  have hr : k % 35 = 4 ∨ k % 35 = 9 ∨ k % 35 = 10 ∨ k % 35 = 14 ∨ k % 35 = 20 ∨
      k % 35 = 24 ∨ k % 35 = 25 ∨ k % 35 = 30 ∨ k % 35 = 34 := by omega
  have he : k = 35*(k/35-2) + (2*35 + k%35) := by omega
  rw [he] at hk
  generalize k % 35 = r at hr hk
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact family n (k/35-2) 35 74 157 667 706 202 844 880 866 3704 3958 903 3857 4116 hk (by decide)
  · exact family n (k/35-2) 35 79 0 70 156 525 2355 2638 700 3140 3520 875 3925 4402 hk (by decide)
  · exact family n (k/35-2) 35 80 28 146 186 168 778 900 1029 4711 5388 1043 4777 5466 hk (by decide)
  · exact family n (k/35-2) 35 84 168 794 936 273 1327 1610 784 3794 4588 847 4097 4952 hk (by decide)
  · exact family n (k/35-2) 35 90 0 70 178 525 2685 3430 700 3580 4576 875 4475 5722 hk (by decide)
  · exact family n (k/35-2) 35 94 28 134 156 168 902 1210 1029 5579 7558 1043 5653 7656 hk (by decide)
  · exact family n (k/35-2) 35 95 37 217 316 182 980 1318 1006 5488 7480 1023 5579 7602 hk (by decide)
  · exact family n (k/35-2) 35 100 0 70 198 525 2985 4240 700 3980 5656 875 4975 7072 hk (by decide)
  · exact family n (k/35-2) 35 104 0 70 206 525 3105 4588 700 4140 6120 875 5175 7652 hk (by decide)

end OMA.R_oeis_a230121_R3_H1_R1
