import OMAReductions.R_oeis_a248035_R1
import Mathlib

-- Source: reductions/oeis-a248035.R1.lean
namespace OMA.R_oeis_a248035_R1_H1_R1

private def Hit (n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ n ^ 2 ∧ m + n ∣ Nat.totient m ^ 2 + Nat.totient n ^ 2

private def NoPrimeHit (n : ℕ) : Prop :=
  ∀ m : ℕ, m.Prime → m ≤ n^2 → ¬m+n ∣ 2*(n^2+1)

private lemma direct {m n : ℕ} (hp : m.Prime) (hq : n.Prime) (bd : m ≤ n^2)
    (hd : m+n ∣ 2*(n^2+1)) : Hit n := by
  refine ⟨m, hp.pos, bd, ?_⟩
  rw [Nat.totient_prime hp, Nat.totient_prime hq]
  have a := hp.two_le
  have b := hq.two_le
  have eq : (m-1)^2+(n-1)^2 + (m+n)*(2*n) =
      2*(n^2+1) + (m+n)*(m+n-2) := by
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le a
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le b
    rw [hx,hy,show 2+x-1 = x+1 by omega,show 2+y-1 = y+1 by omega,
      show 2+x+(2+y)-2 = x+y+2 by omega]
    ring
  have sum := dvd_add hd (dvd_mul_right (m+n) (m+n-2))
  rw [← eq] at sum
  exact (Nat.dvd_add_iff_left (dvd_mul_right (m+n) (2*n))).mpr sum

def H1 : Prop := ∀ n : ℕ, 33 < n → n.Prime → NoPrimeHit n → n % 4 = 1 → Hit n

def H2 : Prop := ∀ n : ℕ, 33 < n → n.Prime → NoPrimeHit n → n % 4 = 3 → Hit n

theorem main : H1 → H2 → OMA.R_oeis_a248035_R1.H1 := by
  intro one three n hn hp
  by_cases miss : NoPrimeHit n
  · have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    by_cases r : n % 4 = 1
    · exact one n hn hp miss r
    · exact three n hn hp miss (by omega)
  · unfold NoPrimeHit at miss
    push Not at miss
    obtain ⟨m,hm,hb,hd⟩ := miss
    exact direct hm hp hb hd

end OMA.R_oeis_a248035_R1_H1_R1
