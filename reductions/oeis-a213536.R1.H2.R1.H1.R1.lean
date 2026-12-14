import OMAReductions.R_oeis_a213536_R1_H2_R1

/- A slope-two tail gives a finite gcd walk of period divisible by 30.
The barriers used here bound a(n)-n if either 3 or 5 is missing from the period. -/
-- Credit: @gearashi
namespace OMA.R_oeis_a213536_R1_H2_R1_H1_R1
open OMA.S_oeis_a213536

private theorem next (n : ℕ) (hn : 1 ≤ n) :
    a (n+1) = a n + Nat.gcd (n + (if (n+1)%2=0 then 6 else 2)) (a n) := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1, by omega⟩
  rw [a]
  split <;> rfl

private theorem lower_parity (n : ℕ) (hn : 1 ≤ n) :
    2*n+12 ≤ a n ∧ (a n)%2 = (n+1)%2 := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    let c := if (n+1)%2=0 then 6 else 2
    let g := Nat.gcd (n+c) (a n)
    have hl : g ∣ n+c := Nat.gcd_dvd_left _ _
    have hr : g ∣ a n := Nat.gcd_dvd_right _ _
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    have odd : g%2 = 1 := by
      by_contra h
      have htwo : 2 ∣ g := by omega
      have e₁ := htwo.trans hl
      have e₂ := htwo.trans hr
      dsimp [c] at e₁
      split at e₁ <;> omega
    have step : a (n+1) = a n+g := next n hn
    by_cases eq : a n = 2*n+12
    · have he : (n+1)%2=0 := by omega
      have G : g=n+6 := by
        simp only [g,c,if_pos he,eq,show 2*n+12=(n+6)*2 by omega,Nat.gcd_mul_right_right]
      omega
    · omega

private theorem jump_dvd_period {N T : ℕ} (hN : 2 ≤ N) (hT : Even T)
    (tail : ∀ n, N ≤ n → a (n+T)=a n+2*T) (n : ℕ) (hn : N ≤ n) :
    Nat.gcd (n + (if (n+1)%2=0 then 6 else 2)) (a n) ∣ T := by
  let c := if (n+1)%2=0 then 6 else 2
  have ep := Nat.even_iff.mp hT
  have shift : (n+T+1)%2 = (n+1)%2 := by omega
  have s₁ := next n (by omega)
  have s₂ := next (n+T) (by omega)
  rw [shift,show n+T+1=n+1+T by omega,tail (n+1) (by omega),tail n hn,s₁] at s₂
  have eq : Nat.gcd (n+c) (a n)=Nat.gcd (n+T+c) (a n+2*T) := by simpa only [c] using (by omega :
    Nat.gcd (n + (if (n+1)%2=0 then 6 else 2)) (a n)=
    Nat.gcd (n+T + (if (n+1)%2=0 then 6 else 2)) (a n+2*T))
  have h₁ := Nat.gcd_dvd_left (n+c) (a n)
  have h₂ := Nat.gcd_dvd_left (n+T+c) (a n+2*T)
  rw [← eq] at h₂
  simpa only [show n+T+c-(n+c)=T by omega] using Nat.dvd_sub h₂ h₁

private theorem residue_even {z g : ℕ} (hg : g%2=1)
    (hz : ((z=0 ∨ z=4) ∧ g≠3) ∨ ((z=2 ∨ z=6) ∧ g≠5)) :
    (z%g)%2=0 := by
  by_cases large : 6<g
  · have h : z < g := by rcases hz with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
    rw [Nat.mod_eq_of_lt h]
    rcases hz with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  · have small : g≤6 := by omega
    interval_cases g <;> rcases hz with ⟨h,_⟩ | ⟨h,_⟩ <;> rcases h with rfl | rfl <;> omega

private theorem barrier {N T B : ℕ} (hN : 2 ≤ N) (pos : 0<T) (he : Even T)
    (alternative : (B=6 ∧ ¬3∣T) ∨ (B=8 ∧ ¬5∣T))
    (tail : ∀ n, N ≤ n → a (n+T)=a n+2*T) : False := by
  let M := T * (2*a N)
  have hM : T∣M := dvd_mul_right _ _
  have eM : M%2=0 := by
    obtain ⟨t,ht⟩ := he
    exact Nat.even_iff.mp (show Even M from ⟨t*(2*a N),by dsimp [M]; rw [ht,add_mul]⟩)
  have start : a N ≤ M := by dsimp [M]; nlinarith
  have bound (n : ℕ) (hn : N≤n) : a n<n+B+M := by
    induction n, hn using Nat.le_induction with
    | base => omega
    | succ n hn ih =>
      let c := if (n+1)%2=0 then 6 else 2
      let g := Nat.gcd (n+c) (a n)
      have hc : c=6 ∨ c=2 := by dsimp [c]; split <;> simp_all
      have gT : g∣T := jump_dvd_period hN he tail n hn
      have gM := gT.trans hM
      have gp := (lower_parity n (by omega)).2
      have gn := (lower_parity (n+1) (by omega)).2
      have step : a (n+1)=a n+g := next n (by omega)
      have odd : g%2=1 := by omega
      obtain ⟨u,hu⟩ : ∃ u, a n+u=n+B+M := ⟨n+B+M-a n,by omega⟩
      have ou : u%2=1 := by rcases alternative with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
      let z := B-c
      have hz : ((z=0 ∨ z=4) ∧ g≠3) ∨ ((z=2 ∨ z=6) ∧ g≠5) := by
        dsimp [z]
        rcases alternative with ⟨rfl,nd⟩ | ⟨rfl,nd⟩
        · exact Or.inl ⟨by omega, fun h => nd (h ▸ gT)⟩
        · exact Or.inr ⟨by omega, fun h => nd (h ▸ gT)⟩
      have ha : a n ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hc' : n+c ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left _ _)
      have hm : M ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.mpr gM
      have right := (hc'.add_right z).add hm
      have left := ha.add_right u
      have identity : n+c+z+M=a n+u := by dsimp [z]; omega
      rw [identity] at right
      simp only [zero_add,add_zero] at right left
      have same : u%g=z%g := left.symm.trans right
      have le : g≤u := by
        by_contra! h
        rw [Nat.mod_eq_of_lt h] at same
        have := residue_even odd hz
        omega
      omega
  have upper := bound (N+B+M) (by omega)
  have lower := (lower_parity (N+B+M) (by omega)).1
  omega

private theorem period_multiple {N T : ℕ} (hN : 2 ≤ N) (pos : 0<T) (he : Even T)
    (tail : ∀ n, N ≤ n → a (n+T)=a n+2*T) : 30∣T := by
  have h₂ := Nat.even_iff.mp he
  have h₃ : 3∣T := by by_contra h; exact barrier hN pos he (Or.inl ⟨rfl,h⟩) tail
  have h₅ : 5∣T := by by_contra h; exact barrier hN pos he (Or.inr ⟨rfl,h⟩) tail
  omega

/-- A period of the truncated arithmetic walk with only prime or unit increments. -/
def H1 : Prop := ∀ T : ℕ, 0 < T → 30 ∣ T → ∀ x : Fin T, x.val % 2 = 1 →
  let f := fun k : ℕ => (List.range k).foldl (fun v i =>
    v + Nat.gcd (Nat.gcd (i + (if (i+1)%2=0 then 6 else 2)) T) v) x.val
  (∀ i < T, f (i+1)-f i = 1 ∨ (f (i+1)-f i).Prime) → f T ≠ x.val + 2*T

/-- A period of the same finite walk containing a composite increment. -/
def H2 : Prop := ∀ T : ℕ, 0 < T → 30 ∣ T → ∀ x : Fin T, x.val % 2 = 1 →
  let f := fun k : ℕ => (List.range k).foldl (fun v i =>
    v + Nat.gcd (Nat.gcd (i + (if (i+1)%2=0 then 6 else 2)) T) v) x.val
  (∃ i < T, 1 < f (i+1)-f i ∧ ¬(f (i+1)-f i).Prime) → f T ≠ x.val + 2*T

theorem main : H1 → H2 → OMA.R_oeis_a213536_R1_H2_R1.H1 := by
  rintro simple composite N T S hN pos he rfl tail _
  have h30 := period_multiple hN pos he tail
  let A := N*T
  have hA : N≤A := by dsimp [A]; nlinarith
  have hAT : T∣A := dvd_mul_left _ _
  have evenA : A%2=0 := by
    have h := (even_iff_two_dvd.mp he).trans hAT
    omega
  let x : Fin T := ⟨a A%T, Nat.mod_lt _ pos⟩
  let C := T * (a A / T)
  have hC : T∣C := dvd_mul_right _ _
  have hx : x.val+C=a A := Nat.mod_add_div _ _
  have xo : x.val%2=1 := by
    have := (lower_parity A (by omega)).2
    have e := (even_iff_two_dvd.mp he).trans hC
    omega
  let update := fun (v i : ℕ) => v+Nat.gcd (Nat.gcd (i+(if (i+1)%2=0 then 6 else 2)) T) v
  let f := fun k : ℕ => (List.range k).foldl update x.val
  have step (i : ℕ) : f (i+1)=update (f i) i := by simp [f,List.range_succ]
  have model (i : ℕ) : a (A+i)=f i+C := by
    induction i with
    | zero => simpa [f] using hx.symm
    | succ i ih =>
      have pw : (A+i+1)%2=(i+1)%2 := by omega
      let c := if (i+1)%2=0 then 6 else 2
      have dT := jump_dvd_period hN he tail (A+i) (by omega)
      rw [pw] at dT
      have trunc : Nat.gcd (A+i+c) (a (A+i)) = Nat.gcd (Nat.gcd (i+c) T) (f i) := by
        have trunc' := (Nat.gcd_eq_left dT).symm
        calc
          _ = Nat.gcd (Nat.gcd (A+i+c) (a (A+i))) T := trunc'
          _ = Nat.gcd (Nat.gcd (A+(i+c)) T) (a (A+i)) := by
            rw [Nat.add_assoc A i c,Nat.gcd_assoc,Nat.gcd_assoc,Nat.gcd_comm (a (A+i)) T]
          _ = _ := by
            rw [Nat.gcd_add_left_left_of_dvd _ hAT,ih,
                Nat.gcd_add_right_right_of_dvd _ ((Nat.gcd_dvd_right _ _).trans hC)]
      rw [show A+(i+1)=A+i+1 by omega, next (A+i) (by omega),pw,step]
      change a (A+i) + Nat.gcd (A+i+c) (a (A+i)) =
        (f i + Nat.gcd (Nat.gcd (i+c) T) (f i))+C
      rw [trunc,ih]
      omega
  have finish : f T=x.val+2*T := by
    have h := model T
    rw [tail A hA,←hx] at h
    omega
  have grows (i : ℕ) : 0<f (i+1)-f i := by
    rw [step]
    dsimp [update]
    have cpos : 0 < i + (if (i+1)%2=0 then 6 else 2) := by split <;> omega
    have h := Nat.gcd_pos_of_pos_left (f i) (Nat.gcd_pos_of_pos_left T cpos)
    omega
  by_cases hp : ∀ i < T, f (i+1)-f i = 1 ∨ (f (i+1)-f i).Prime
  · exact simple T pos h30 x xo hp finish
  · push Not at hp
    obtain ⟨i,hi,hn,hc⟩ := hp
    have big : 1 < f (i+1)-f i := by have := grows i; omega
    exact composite T pos h30 x xo ⟨i,hi,big,hc⟩ finish

end OMA.R_oeis_a213536_R1_H2_R1_H1_R1
