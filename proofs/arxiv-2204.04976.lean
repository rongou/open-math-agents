import OMAStatements.S_arxiv_2204_04976
import Mathlib

private lemma parAux {m a : ℕ} (h : m.Coprime a) : ¬ (m % 2 = 0 ∧ a % 2 = 0) := by
  rintro ⟨hm, ha⟩
  have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hm) (Nat.dvd_of_mod_eq_zero ha)
  rw [h.gcd_eq_one] at hd
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_04976.main := by
  intro c m n a b hc hm hn hma hnb hmn he
  have he' : c*m*n = m*b+n*a+2 := by zify; linarith
  have hp := congrArg (fun x : ℕ => x % 2) he'
  rw [Nat.mul_mod (c*m) n, Nat.mul_mod c m, Nat.add_mod (m*b+n*a) 2, Nat.add_mod (m*b) (n*a), Nat.mul_mod m b, Nat.mul_mod n a] at hp
  have pa := parAux hma
  have pb := parAux hnb
  have hev : Even (m+n) := by
    rw [even_iff_two_dvd]
    by_contra h
    rcases Nat.mod_two_eq_zero_or_one m with h1|h1 <;> rcases Nat.mod_two_eq_zero_or_one n with h2|h2 <;> rcases Nat.mod_two_eq_zero_or_one a with h3|h3 <;> rcases Nat.mod_two_eq_zero_or_one b with h4|h4 <;> simp [h1,h2,h3,h4] at hp <;> omega
  refine ⟨hev, ?_, ?_, ?_⟩
  · rintro rfl rfl
    simp at he'
    omega
  · rintro rfl h
    have : a = 1 := by omega
    subst a
    simp at he'
    have hc' : c = 2 := by
      by_contra hh
      rcases lt_or_gt_of_ne hh with h1|h1
      · have : c = 1 := by omega
        rw [this, one_mul] at he'
        omega
      · have hh' := Nat.mul_le_mul_right n (show 3 ≤ c by omega)
        omega
    subst c
    refine ⟨rfl, n/2, ?_⟩
    rcases hev with ⟨k,hk⟩
    omega
  · intro hm1
    have hc' : c = 1 := by
      by_contra hh
      have hcc : 2 ≤ c := by omega
      have hma' : a+1 ≤ m := by omega
      have hnb' : b+1 ≤ n := by omega
      nlinarith [Nat.mul_le_mul_right n (Nat.mul_le_mul_right m hcc), Nat.mul_le_mul_left m hnb', Nat.mul_le_mul_left n hma']
    exact hc'
