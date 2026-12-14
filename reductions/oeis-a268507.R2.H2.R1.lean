import OMAReductions.R_oeis_a268507_R2

-- Reduction oeis-a268507.R2.H2.R1 of step oeis-a268507.R2.H2
-- Credit: @pRizz

/-! Check the finite range through 815. Above it, use a sufficient
spherical cap criterion through the two-square test on the residual. -/

namespace OMA.R_oeis_a268507_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 815 < n → Squarefree n → n % 24 = 7 →
    ∃ c : ℕ, c ^ 2 ≤ 3*n ∧ 12*n ≤ 5*c^2 ∧
      ∀ q ∈ (3*n-c^2).primeFactors, q % 4 = 3 →
        Even (padicValNat q (3*n-c^2))

def H2 : Prop :=
  ∀ n : ℕ, 815 < n → Squarefree n → n % 24 = 23 →
    ∃ c : ℕ, c ^ 2 ≤ 3*n ∧ 12*n ≤ 5*c^2 ∧
      ∀ q ∈ (3*n-c^2).primeFactors, q % 4 = 3 →
        Even (padicValNat q (3*n-c^2))

theorem main : H1 → H2 → OMA.R_oeis_a268507_R2.H2 := by
  intro firstClass secondClass

  let Cone (n : ℕ) : Prop :=
    ∃ a b c : ℕ, a ≤ b ∧ 2*b ≤ c ∧
      a%3 ≠ 0 ∧ b%3 ≠ 0 ∧ c%3 ≠ 0 ∧ a^2+b^2+c^2 = 3*n

  have sq_mod_three (x : ℕ) : x^2%3 = if x%3=0 then 0 else 1 := by
    rw [Nat.pow_mod]
    have hx := Nat.mod_lt x (by decide : (0:ℕ)<3)
    interval_cases h : x%3 <;> decide

  have nonzero_coords_of_three_square {n a b c : ℕ} (hn : n%3≠0)
      (he : a^2+b^2+c^2 = 3*n) : a%3≠0 ∧ b%3≠0 ∧ c%3≠0 := by
    have hmod : ((a^2%3)+(b^2%3)+(c^2%3))%3 = 0 := by omega
    rw [sq_mod_three,sq_mod_three,sq_mod_three] at hmod
    have impossible (ha : a%3=0) (hb : b%3=0) (hc : c%3=0) : False := by
      have ha9 : a^2%9=0 := Nat.dvd_iff_mod_eq_zero.mp
        (pow_dvd_pow_of_dvd (Nat.dvd_iff_mod_eq_zero.mpr ha) 2)
      have hb9 : b^2%9=0 := Nat.dvd_iff_mod_eq_zero.mp
        (pow_dvd_pow_of_dvd (Nat.dvd_iff_mod_eq_zero.mpr hb) 2)
      have hc9 : c^2%9=0 := Nat.dvd_iff_mod_eq_zero.mp
        (pow_dvd_pow_of_dvd (Nat.dvd_iff_mod_eq_zero.mpr hc) 2)
      omega
    by_cases ha : a%3=0 <;> by_cases hb : b%3=0 <;> by_cases hc : c%3=0
    all_goals simp [ha,hb,hc] at hmod ⊢
    exact impossible ha hb hc

  have cone_of_residual {n c : ℕ} (hn : n%3≠0) (hc : c^2 ≤ 3*n)
      (hcap : 12*n ≤ 5*c^2)
      (hp : ∀ q∈(3*n-c^2).primeFactors, q%4=3 → Even (padicValNat q (3*n-c^2))) :
      Cone n := by
    obtain ⟨x,y,hxy⟩ := Nat.eq_sq_add_sq_iff.mpr hp
    have hs : x^2+y^2+c^2=3*n := by omega
    have hcross (v : ℕ) (hv : v^2 ≤ x^2+y^2) : 2*v ≤ c := by
      have hz : (2*v)^2 = 4*v^2 := by ring
      apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (2:ℕ)≠0)).mp
      rw [hz]
      omega
    rcases nonzero_coords_of_three_square hn hs with ⟨hx,hy,hc3⟩
    rcases le_total x y with h | h
    · exact ⟨x,y,c,h,hcross y (by omega),hx,hy,hc3,hs⟩
    · exact ⟨y,x,c,h,hcross x (by omega),hy,hx,hc3,by rwa [Nat.add_comm (y^2)]⟩

  let lowCertificate (k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
    match k with
    | 0 => (0, 1, 2, 4)
    | 2 => (0, 1, 2, 8)
    | 5 => (0, 2, 4, 11)
    | 8 => (0, 1, 4, 14)
    | 9 => (0, 4, 5, 14)
    | 11 => (0, 2, 5, 16)
    | 12 => (0, 2, 4, 17)
    | 14 => (0, 2, 8, 17)
    | 15 => (0, 2, 4, 19)
    | 17 => (0, 2, 5, 20)
    | 18 => (0, 2, 7, 20)
    | 20 => (0, 1, 4, 22)
    | 21 => (5, 0, 0, 0)
    | 23 => (0, 5, 8, 22)
    | 24 => (0, 2, 8, 23)
    | 26 => (0, 2, 4, 25)
    | 27 => (0, 8, 11, 22)
    | 29 => (0, 4, 5, 26)
    | 30 => (0, 4, 7, 26)
    | 32 => (0, 1, 2, 28)
    | 33 => (0, 2, 5, 28)
    | 35 => (0, 2, 4, 29)
    | 36 => (0, 1, 10, 28)
    | 38 => (0, 7, 10, 28)
    | 39 => (0, 4, 10, 29)
    | 41 => (0, 8, 10, 29)
    | 42 => (7, 0, 0, 0)
    | 44 => (0, 2, 7, 32)
    | 45 => (0, 8, 14, 29)
    | 47 => (0, 5, 10, 32)
    | 48 => (0, 1, 4, 34)
    | 50 => (0, 4, 7, 34)
    | 51 => (0, 2, 4, 35)
    | 53 => (0, 2, 8, 35)
    | 57 => (0, 2, 4, 37)
    | 59 => (0, 2, 8, 37)
    | 60 => (0, 1, 4, 38)
    | 62 => (0, 4, 7, 38)
    | 63 => (0, 5, 8, 38)
    | 65 => (0, 4, 11, 38)
    | 66 => (0, 1, 2, 40)
    | 68 => (0, 2, 7, 40)
    | 69 => (0, 8, 13, 38)
    | 71 => (5, 0, 0, 0)
    | 72 => (0, 2, 8, 41)
    | 74 => (0, 4, 10, 41)
    | 75 => (0, 10, 11, 40)
    | 77 => (0, 2, 4, 43)
    | 78 => (0, 4, 14, 41)
    | 80 => (0, 1, 2, 44)
    | 81 => (0, 2, 5, 44)
    | 83 => (0, 8, 10, 43)
    | 84 => (0, 1, 10, 44)
    | 86 => (0, 7, 10, 44)
    | 87 => (0, 2, 13, 44)
    | 89 => (0, 4, 5, 46)
    | 90 => (0, 4, 7, 46)
    | 92 => (0, 2, 4, 47)
    | 93 => (0, 4, 11, 46)
    | 95 => (0, 8, 11, 46)
    | 96 => (5, 0, 0, 0)
    | 98 => (0, 8, 10, 47)
    | 99 => (0, 5, 16, 46)
    | 101 => (0, 5, 22, 44)
    | _ => (0, 0, 0, 0)

  have lowChecked : ∀ k : Fin 102,
      let n := 8*(k:ℕ)+7
      let (d,a,b,c) := lowCertificate k
      n%3 ≠ 0 → n ≠ 31 → n ≠ 55 → n ≠ 439 → n ≠ 455 →
      (1<d ∧ d*d ∣ n) ∨
        (a ≤ b ∧ 2*b ≤ c ∧ a%3 ≠ 0 ∧ b%3 ≠ 0 ∧ c%3 ≠ 0 ∧ a^2+b^2+c^2=3*n) := by
    decide

  have cone_low {n : ℕ} (hb : n ≤ 815) (hsf : Squarefree n) (h8 : n%8=7)
      (h3 : n%3≠0) (h31 : n≠31) (h55 : n≠55) (h439 : n≠439) (h455 : n≠455) :
      Cone n := by
    let k : Fin 102 := ⟨n/8,by omega⟩
    have hn : 8*(k:ℕ)+7 = n := by dsimp [k]; omega
    have hc := lowChecked k
    rw [hn] at hc
    generalize ht : lowCertificate (k:ℕ) = t at hc
    rcases t with ⟨d,a,b,c⟩
    change n%3≠0 → n≠31 → n≠55 → n≠439 → n≠455 →
      (1<d ∧ d*d∣n) ∨ (a≤b ∧ 2*b≤c ∧ a%3≠0 ∧ b%3≠0 ∧ c%3≠0 ∧ a^2+b^2+c^2=3*n) at hc
    rcases hc h3 h31 h55 h439 h455 with ⟨hgt,hd⟩ | hw
    · exact (Nat.ne_of_gt hgt (Nat.isUnit_iff.mp (hsf d hd))).elim
    · exact ⟨a,b,c,hw⟩

  intro n hsf h8 h3 h31 h55 h439 h455
  by_cases hb : n ≤ 815
  · exact cone_low hb hsf h8 h3 h31 h55 h439 h455
  · have hn : 815 < n := by omega
    have hclasses : n%24=7 ∨ n%24=23 := by omega
    rcases hclasses with h7 | h23
    · obtain ⟨c,hc,hcap,hp⟩ := firstClass n hn hsf h7
      exact cone_of_residual h3 hc hcap hp
    · obtain ⟨c,hc,hcap,hp⟩ := secondClass n hn hsf h23
      exact cone_of_residual h3 hc hcap hp

end OMA.R_oeis_a268507_R2_H2_R1
