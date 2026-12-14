import OMAReductions.R_oeis_a213536_R1_H2_R1_H1_R1

/- The moving barrier traps every walk whose increments are all prime or one. -/
-- Credit: @gearashi

private theorem trap {n M v u c g : ℕ}
    (coord : v+u=n+M+4) (evenGap : u%2=0)
    (guard : u=2 → n%2=0 ∧ 3∣n+2)
    (clock : c=if (n+1)%2=0 then 6 else 2)
    (hm : g∣M) (ha : g∣n+c) (hv : g∣v) (od : g%2=1)
    (mid : 3∣n+c → 3∣v → 3∣g) (three : 3∣M)
    (nocomp : 3∣g → g=3) :
    g≤u+1 ∧ (u+1-g=2 → (n+1)%2=0 ∧ 3∣(n+1)+2) := by
  have zi : (g:ℤ) ∣ (n:ℤ)+c := by exact_mod_cast ha
  have zm : (g:ℤ) ∣ (M:ℤ) := by exact_mod_cast hm
  have zv : (g:ℤ) ∣ (v:ℤ) := by exact_mod_cast hv
  have h := (zi.add zm).sub zv
  have eq : (u:ℤ)+c-4=(n:ℤ)+c+M-v := by omega
  rw [←eq] at h
  have z (s : ℕ) (hs : s+4=u+c ∨ s+u+c=4) : g∣s := by
    have : (g:ℤ) ∣ (s:ℤ) := by
      rcases hs with hs|hs
      · rwa [show (u:ℤ)+c-4=s by omega] at h
      · have neg := dvd_neg.mpr h
        rwa [show -((u:ℤ)+c-4)=s by omega] at neg
    exact_mod_cast this
  by_cases u0 : u=0
  · have ch : c=6 ∨ c=2 := by rw [clock]; split <;> simp
    have small := Nat.le_of_dvd (by decide : 0<2) (z 2 (by omega))
    omega
  by_cases u2 : u=2
  · obtain ⟨en,dn⟩ := guard u2
    have co : c=2 := by rw [clock,if_neg (by omega)]
    have div : 3∣v := by omega
    have eq := nocomp (mid (by rwa [co]) div)
    omega
  by_cases phase : (n+1)%2=0
  · have co : c=6 := by simp [clock,phase]
    have divides := z (u+2) (by omega)
    have small := Nat.le_of_dvd (by omega : 0<u+2) divides
    constructor
    · omega
    · intro hit
      have e : u+2=g+3 := by omega
      rw [e] at divides
      have div3 : g∣3 := by simpa using divides
      have small' := Nat.le_of_dvd (by decide : 0<3) div3
      have eq : g=3 := by omega
      rw [eq,co] at ha
      exact ⟨phase,by omega⟩
  · have co : c=2 := by simp [clock,phase]
    have small := Nat.le_of_dvd (by omega : 0<u-2) (z (u-2) (by omega))
    omega

private theorem prime_cycle {T x : ℕ} (pos : 0<T) (thirty : 30∣T) (xo : x%2=1)
    (f : ℕ → ℕ) (zero : f 0=x)
    (step : ∀ i, f (i+1)=f i+Nat.gcd (Nat.gcd (i+(if (i+1)%2=0 then 6 else 2)) T) (f i))
    (simple : ∀ i<T, f (i+1)-f i=1 ∨ (f (i+1)-f i).Prime)
    (finish : f T=x+2*T) : False := by
  have hT : T%2=0 := by omega
  have three : 3∣T := by omega
  have shift (i : ℕ) : f (i+T)=f i+2*T := by
    induction i with
    | zero => simpa [zero] using finish
    | succ i ih =>
      have eq : (i+T+1)%2=(i+1)%2 := by omega
      let c := if (i+1)%2=0 then 6 else 2
      rw [show i+1+T=i+T+1 by omega,step (i+T),eq,ih,step i]
      change (f i+2*T)+Nat.gcd (Nat.gcd (i+T+c) T) (f i+2*T) =
        f i+Nat.gcd (Nat.gcd (i+c) T) (f i)+2*T
      rw [show i+T+c=i+c+T by omega,Nat.gcd_add_self_left,
        Nat.gcd_add_right_right_of_dvd _ ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _))]
      omega
  have mods (i : ℕ) : f (i+1)-f i=1 ∨ (f (i+1)-f i).Prime := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i<T
      · exact simple i hi
      · have j := ih (i-T) (by omega)
        have s := shift (i-T)
        have s' := shift (i-T+1)
        rw [show i-T+T=i by omega] at s
        rw [show i-T+1+T=i+1 by omega] at s'
        rwa [s,s',Nat.add_sub_add_right]
  have parity (i : ℕ) : (f i)%2=(i+1)%2 := by
    induction i with
    | zero => simpa [zero] using xo
    | succ i ih =>
      let c := if (i+1)%2=0 then 6 else 2
      let g := Nat.gcd (Nat.gcd (i+c) T) (f i)
      have eq : f (i+1)=f i+g := step i
      have eo : g%2=1 := by
        by_contra bad
        have d : 2∣g := by omega
        have h₁ := d.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left (i+c) T))
        have h₂ := d.trans (Nat.gcd_dvd_right _ (f i))
        dsimp [c] at h₁
        split at h₁ <;> omega
      omega
  obtain ⟨k,m,mo,hm⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : T≠0)
  let M := m*(2*x+11)
  have oddM : M%2=1 := Nat.odd_iff.mp (mo.mul (by exact ⟨x+5, by omega⟩))
  have divisors {d : ℕ} (h : d∣T) (o : d%2=1) : d∣M := by
    have cop := ((Nat.odd_iff.mpr o).coprime_two_right).pow_right k
    rw [hm] at h
    exact (cop.dvd_of_dvd_mul_left h).trans (dvd_mul_right _ _)
  have threeM : 3∣M := divisors three (by decide)
  have init : x+4≤M := by
    have pm : 0 < m := by have := Nat.odd_iff.mp mo; omega
    dsimp [M]
    nlinarith
  have always (n : ℕ) : f n≤n+M+4 ∧ (n+M+4-f n=2 → n%2=0 ∧ 3∣n+2) := by
    induction n with
    | zero => simp only [zero_add,zero]; omega
    | succ n ih =>
      let c := if (n+1)%2=0 then 6 else 2
      let g := Nat.gcd (Nat.gcd (n+c) T) (f n)
      let u := n+M+4-f n
      have eq : f (n+1)=f n+g := step n
      have sub : f (n+1)-f n=g := by omega
      have pg := parity n
      have pg' := parity (n+1)
      have od : g%2=1 := by omega
      have gT := (Nat.gcd_dvd_left (Nat.gcd (n+c) T) (f n)).trans (Nat.gcd_dvd_right _ _)
      have ga := (Nat.gcd_dvd_left (Nat.gcd (n+c) T) (f n)).trans (Nat.gcd_dvd_left _ _)
      have gv := Nat.gcd_dvd_right (Nat.gcd (n+c) T) (f n)
      have hv : f n+u=n+M+4 := by dsimp [u]; omega
      have hsimple := mods n
      rw [sub] at hsimple
      have nd : 3∣g → g=3 := by
        intro hg
        rcases hsimple with one|prime
        · omega
        · exact ((Nat.dvd_prime_two_le prime (by decide : 2 ≤ 3)).mp hg).symm
      have hh := trap hv (by omega) ih.2 (show c=_ from rfl)
        (divisors gT od) ga gv od (fun h₁ h₂ => Nat.dvd_gcd (Nat.dvd_gcd h₁ three) h₂) threeM nd
      refine ⟨by omega,fun hit => hh.2 (by omega)⟩
  have iter (j : ℕ) : f (j*T)=x+2*(j*T) := by
    induction j with
    | zero => simp [zero]
    | succ j ih => rw [Nat.succ_mul,shift,ih]; omega
  have b := (always ((M+8)*T)).1
  rw [iter] at b
  nlinarith

theorem OMA.solution : OMA.R_oeis_a213536_R1_H2_R1_H1_R1.H1 := by
  intro T pos h30 x xo
  let update := fun (v i : ℕ) => v + Nat.gcd (Nat.gcd (i+(if (i+1)%2=0 then 6 else 2)) T) v
  let f := fun k : ℕ => (List.range k).foldl update x.val
  change (∀ i < T, f (i+1)-f i=1 ∨ (f (i+1)-f i).Prime) → f T ≠ x.val+2*T
  intro hp hf
  apply prime_cycle pos h30 xo f rfl _ hp hf
  intro i
  simp [f,update,List.range_succ]

