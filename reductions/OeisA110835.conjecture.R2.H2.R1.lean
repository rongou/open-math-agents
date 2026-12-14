import OMAReductions.R_OeisA110835_conjecture_R2

/-!
# Separate the uniform prime window from the near-diagonal grid intervals

A product just above x can be written as the difference of two squares,
using a center close to the natural square root of x. The original grid
statement applied to those two factors gives a uniform prime window of
length sqrt x plus an explicit fourth-root correction.

Conversely, the arithmetic-geometric mean inequality puts that uniform
window inside the grid interval whenever n exceeds m by at least
nine times the successor of the natural square root of n plus six.
The second hypothesis covers the remaining strip. The two hypotheses
are also consequences of the original step.
-/

namespace OMA.R_OeisA110835_conjecture_R2_H2_R1

/-- An admissible product just above x from two near-balanced factors. -/
private theorem product_above (x : ℕ) (hx : 256 ≤ x) :
    ∃ n m : ℕ, 8 ≤ m ∧ m < n ∧ x < n*m ∧
      n*(m+1) ≤ x+x.sqrt+3+3*(2*x.sqrt+3).sqrt := by
  let s := x.sqrt
  let A := if x+1 = (s+1)^2 then s+2 else s+1
  let D := A^2-x
  let r := (D-1).sqrt
  have hs : 16 ≤ s := Nat.le_sqrt'.mpr (by simpa using hx)
  have hxlo : s^2 ≤ x := Nat.sqrt_le' x
  have hxhi : x < (s+1)^2 := Nat.lt_succ_sqrt' x
  have hAlow : s+1 ≤ A := by dsimp [A]; split <;> omega
  have hAhigh : A ≤ s+2 := by dsimp [A]; split <;> omega
  have hAlo : (s+1)^2 ≤ A^2 := Nat.pow_le_pow_left hAlow 2
  have hsum : x+D = A^2 := Nat.add_sub_of_le (hxhi.le.trans hAlo)
  have hsexpand : (s+1)^2 = s^2+2*s+1 := by ring
  have hexpand : (s+2)^2 = s^2+4*s+4 := by ring
  have hD : 2 ≤ D ∧ D ≤ 2*s+4 := by
    by_cases h : x+1 = (s+1)^2
    · have he : A = s+2 := if_pos h
      rw [he, hexpand] at hsum
      rw [hsexpand] at h
      omega
    · have he : A = s+1 := if_neg h
      rw [he, hsexpand] at hsum
      rw [hsexpand] at h hxhi
      omega
  have hrpos : 0 < r := Nat.sqrt_pos.mpr (by omega : 0 < D-1)
  have hrbound : r ≤ (2*s+3).sqrt := Nat.sqrt_le_sqrt (by omega)
  have hsqbound : 2*s+3 ≤ (s-7)^2 := by
    let b := s-16
    have he : s = b+16 := by dsimp [b]; omega
    rw [he,show b+16-7 = b+9 by omega]
    nlinarith
  have hr8 : r ≤ s-7 := hrbound.trans
    ((Nat.sqrt_le_sqrt hsqbound).trans_eq (Nat.sqrt_eq' _))
  let n := A+r
  let m := A-r
  have hm8 : 8 ≤ m := by dsimp only [m]; omega
  have hmn : m < n := by dsimp [m,n]; omega
  have hmA : m+r = A := Nat.sub_add_cancel (by omega)
  have hfactor : n*m+r^2 = A^2 := calc
    _ = (m+r+r)*m+r^2 := by rw [hmA]
    _ = (m+r)^2 := by ring
    _ = _ := by rw [hmA]
  have hrlo : r^2 ≤ D-1 := Nat.sqrt_le' (D-1)
  have hrhi : D-1 < (r+1)^2 := Nat.lt_succ_sqrt' (D-1)
  have hrexpand : (r+1)^2 = r^2+2*r+1 := by ring
  rw [hrexpand] at hrhi
  have hnext : n*(m+1) = n*m+(A+r) := by dsimp only [n]; rw [Nat.mul_add,mul_one]
  refine ⟨n,m,hm8,hmn,by omega,?_⟩
  rw [hnext]
  change n*m+(A+r) ≤ x+s+3+3*(2*s+3).sqrt
  omega

private theorem double_sqrt_mul_le_add (n m : ℕ) : 2*(n*m).sqrt ≤ n+m := by
  have hfour : 4*(n*m) ≤ (n+m)^2 := by
    have hsq := sq_nonneg ((n:ℤ)-(m:ℤ))
    exact_mod_cast (show 4*((n:ℤ)*(m:ℤ)) ≤ ((n:ℤ)+(m:ℤ))^2 by nlinarith only [hsq])
  have hsq : (2*(n*m).sqrt)^2 ≤ (n+m)^2 := calc
    _ = 4*((n*m).sqrt)^2 := by ring
    _ ≤ 4*(n*m) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
    _ ≤ _ := hfour
  by_contra! h
  exact (not_lt_of_ge hsq) (Nat.pow_lt_pow_left h (by decide))

private theorem twice_sqrt_two_add_three (n : ℕ) (hn : 1 ≤ n.sqrt) :
    2*(2*n+3).sqrt ≤ 3*(n.sqrt+1) := by
  have h : n < (n.sqrt+1)^2 := Nat.lt_succ_sqrt' n
  have ht : 4 ≤ (n.sqrt+1)^2 :=
    Nat.pow_le_pow_left (show 2 ≤ n.sqrt+1 by omega) 2
  have hsq : (2*(2*n+3).sqrt)^2 ≤ (3*(n.sqrt+1))^2 := calc
    _ = 4*((2*n+3).sqrt)^2 := by ring
    _ ≤ 4*(2*n+3) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
    _ ≤ 9*(n.sqrt+1)^2 := by omega
    _ = _ := by ring
  by_contra! hbad
  exact (not_lt_of_ge hsq) (Nat.pow_lt_pow_left hbad (by decide))

private theorem window_fits {n m : ℕ} (hfar : m+9*(n.sqrt+1)+6 ≤ n) :
    (n*m).sqrt+3+3*(2*(n*m).sqrt+3).sqrt ≤ n := by
  have hn : 1 ≤ n.sqrt := Nat.le_sqrt'.mpr (show 1^2 ≤ n by omega)
  have ht := double_sqrt_mul_le_add n m
  have htn : (n*m).sqrt ≤ n := by omega
  have hr := Nat.sqrt_le_sqrt (show 2*(n*m).sqrt+3 ≤ 2*n+3 by omega)
  have hnroot := twice_sqrt_two_add_three n hn
  omega

/-- A uniform square-root window, with a fourth-root correction. -/
def H1 : Prop := ∀ x : ℕ, 256 ≤ x →
  ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+x.sqrt+3+3*(2*x.sqrt+3).sqrt

/-- The grid intervals in a strip of width nine times the square root plus a constant. -/
def H2 : Prop := ∀ n m : ℕ, 8 ≤ m → m < n → n < m+9*(n.sqrt+1)+6 →
  ∃ p : ℕ, p.Prime ∧ n*m ≤ p ∧ p ≤ n*(m+1)

theorem main : H1 → H2 → OMA.R_OeisA110835_conjecture_R2.H2 := by
  intro uniform near n m hm hmn
  by_cases hnear : n < m+9*(n.sqrt+1)+6
  · exact near n m hm hmn hnear
  · have hfar : m+9*(n.sqrt+1)+6 ≤ n := by omega
    have hs3 : 3 ≤ n.sqrt := Nat.le_sqrt'.mpr (show 3^2 ≤ n by omega)
    have hn32 : 32 ≤ n := by omega
    have hnm : 256 ≤ n*m :=
      (show 256 ≤ 32*8 by decide).trans (Nat.mul_le_mul hn32 hm)
    obtain ⟨p,hp,hpl,hpu⟩ := uniform (n*m) hnm
    have hf := window_fits hfar
    refine ⟨p,hp,hpl.le,?_⟩
    rw [Nat.mul_add,mul_one]
    omega

/-- The uniform window and the restricted grid claim are both necessary. -/
theorem components_of_target (h : OMA.R_OeisA110835_conjecture_R2.H2) : H1 ∧ H2 := by
  refine ⟨?_,fun n m hm hmn _ => h n m hm hmn⟩
  intro x hx
  obtain ⟨n,m,hm,hmn,hlo,hhi⟩ := product_above x hx
  obtain ⟨p,hp,hpLo,hpHi⟩ := h n m hm hmn
  exact ⟨p,hp,hlo.trans_le hpLo,hpHi.trans hhi⟩

end OMA.R_OeisA110835_conjecture_R2_H2_R1
