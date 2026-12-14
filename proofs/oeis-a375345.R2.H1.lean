import OMAReductions.R_oeis_a375345_R2

open OMA.S_oeis_a375345

theorem oma_a375345_bstep (n m : ℕ) :
    b n (m+1) = b n m + Nat.gcd (b n m) (n-(m+1)) := by
  rw [b]

theorem oma_a375345_key (n : ℕ) (hn : 2 ≤ n) :
    ∀ m : ℕ, m ≤ n-1 → 2*m ≤ (2*n-1).minFac → b n m = n+m := by
  intro m
  induction m with
  | zero => intro _ _; simp [b]
  | succ m ih =>
    intro h1 h2
    have hm := ih (by omega) (by omega)
    rw [oma_a375345_bstep, hm]
    have hg : Nat.gcd (n+m) (n-(m+1)) = 1 := by
      by_contra hne
      have dsum : Nat.gcd (n+m) (n-(m+1)) ∣ 2*n-1 := by
        have := Nat.dvd_add (Nat.gcd_dvd_left (n+m) (n-(m+1)))
          (Nat.gcd_dvd_right (n+m) (n-(m+1)))
        have e : n+m + (n-(m+1)) = 2*n-1 := by omega
        rw [e] at this
        exact this
      have ddif : Nat.gcd (n+m) (n-(m+1)) ∣ 2*m+1 := by
        have := Nat.dvd_sub (Nat.gcd_dvd_left (n+m) (n-(m+1)))
          (Nat.gcd_dvd_right (n+m) (n-(m+1)))
        have e : n+m - (n-(m+1)) = 2*m+1 := by omega
        rw [e] at this
        exact this
      have gle : Nat.gcd (n+m) (n-(m+1)) ≤ 2*m+1 := Nat.le_of_dvd (by omega) ddif
      have gpos : 0 < Nat.gcd (n+m) (n-(m+1)) := Nat.pos_of_dvd_of_pos ddif (by omega)
      have hle := Nat.minFac_le_of_dvd (by omega : 2 ≤ Nat.gcd (n+m) (n-(m+1))) dsum
      omega
    omega

theorem oma_a375345_prime (n : ℕ) (hn : 2 ≤ n) (ht : (2*n-1).Prime) :
    b n (n-1) = 2*n-1 := by
  have hm := oma_a375345_key n hn (n-1) le_rfl (by rw [ht.minFac_eq]; omega)
  omega

theorem oma_a375345_comp (n p : ℕ) (hn : 2 ≤ n) (hp : (2*n-1).minFac = p)
    (ht : ¬ (2*n-1).Prime) :
    (p-1)/2+1 ≤ n-1 ∧ b n ((p-1)/2+1) = n+(p-1)/2+p := by
  have hpt : p ∣ 2*n-1 := by rw [← hp]; exact Nat.minFac_dvd _
  have pp : p.Prime := by rw [← hp]; exact Nat.minFac_prime (by omega)
  have hsq : p^2 ≤ 2*n-1 := by rw [← hp]; exact Nat.minFac_sq_le_self (by omega) ht
  have hkey := oma_a375345_key n hn
  rw [hp] at hkey
  have hodd : p % 2 = 1 := by
    rcases pp.eq_two_or_odd with h | h
    · exfalso
      rw [h] at hpt
      obtain ⟨k, hk⟩ := hpt
      omega
    · exact h
  have p2 := pp.two_le
  have p3 : 3 ≤ p := by omega
  have hpp : 3*p ≤ p*p := Nat.mul_le_mul_right p p3
  have hsq' : p*p ≤ 2*n-1 := by rw [← pow_two]; exact hsq
  have hj : 2*((p-1)/2)+1 = p := by omega
  have hle : (p-1)/2+1 ≤ n-1 := by omega
  refine ⟨hle, ?_⟩
  have hb := hkey ((p-1)/2) (by omega) (by omega)
  rw [oma_a375345_bstep, hb]
  have hg : Nat.gcd (n+(p-1)/2) (n-((p-1)/2+1)) = p := by
    apply Nat.dvd_antisymm
    · have := Nat.dvd_sub (Nat.gcd_dvd_left (n+(p-1)/2) (n-((p-1)/2+1)))
        (Nat.gcd_dvd_right (n+(p-1)/2) (n-((p-1)/2+1)))
      have e : n+(p-1)/2 - (n-((p-1)/2+1)) = p := by omega
      rw [e] at this
      exact this
    · apply Nat.dvd_gcd
      · have h2 : p ∣ 2*(n+(p-1)/2) := by
          have e : 2*(n+(p-1)/2) = (2*n-1) + p := by omega
          rw [e]
          exact Nat.dvd_add hpt (dvd_refl p)
        rcases (Nat.Prime.dvd_mul pp).mp h2 with h | h
        · have := Nat.le_of_dvd (by norm_num) h
          omega
        · exact h
      · have h2 : p ∣ 2*(n-((p-1)/2+1)) := by
          have e : 2*(n-((p-1)/2+1)) = (2*n-1) - p := by omega
          rw [e]
          exact Nat.dvd_sub hpt (dvd_refl p)
        rcases (Nat.Prime.dvd_mul pp).mp h2 with h | h
        · have := Nat.le_of_dvd (by norm_num) h
          omega
        · exact h
  omega

theorem OMA.solution : OMA.R_oeis_a375345_R2.H1 := by
  intro n hn t p j
  exact ⟨fun ht => oma_a375345_prime n hn ht, fun ht => oma_a375345_comp n p hn rfl ht⟩
