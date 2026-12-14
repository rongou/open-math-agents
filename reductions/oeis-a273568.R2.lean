import OMAStatements.S_oeis_a273568
import Mathlib.Data.Int.ModEq
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
For a representation with linear form equal to c times a nonnegative cube,
doubling the four coordinates cycles the coefficients 1 → 2 → 4 → 1.
The last transition also doubles the cube root. At an even starting norm
all three transitions are reversible, since a sum of four integer squares
divisible by eight has four even coordinates.
-/

namespace OMA.R_oeis_a273568_R2

private theorem square_mod_eight (a : ℤ) :
    a ^ 2 % 8 = 0 ∧ a % 2 = 0 ∨ a ^ 2 % 8 = 4 ∧ a % 2 = 0 ∨ a ^ 2 % 8 = 1 ∧ a % 2 = 1 := by
  have hrs : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨
      a % 8 = 4 ∨ a % 8 = 5 ∨ a % 8 = 6 ∨ a % 8 = 7 := by omega
  have hsq : a ^ 2 % 8 = (a % 8)^2 % 8 := ((Int.mod_modEq a 8).symm.pow 2)
  rcases hrs with h|h|h|h|h|h|h|h <;> rw [h] at hsq <;> norm_num at hsq <;> omega

private theorem halve_coordinates {n : ℕ} (he : 2 ∣ n) {w x y z : ℤ}
    (hs : w^2 + x^2 + y^2 + z^2 = (4 * n : ℕ)) :
    ∃ a b c d : ℤ, w = 2*a ∧ x = 2*b ∧ y = 2*c ∧ z = 2*d := by
  obtain ⟨k, rfl⟩ := he
  push_cast at hs
  have hw := square_mod_eight w
  have hx := square_mod_eight x
  have hy := square_mod_eight y
  have hz := square_mod_eight z
  exact ⟨w/2, x/2, y/2, z/2, by omega⟩

/-- For every even n, scaling the four coordinates by eight is a bijection
between the ordered representations counted by A273568 at n and 64*n.
In particular the sequence values agree, including their multiplicities. -/
theorem count_at_sixty_four_mul (n : ℕ) (he : 2 ∣ n) :
    let T := fun (t : ℕ) => {q : ℤ × ℤ × ℤ × ℤ //
      q.1^2 + q.2.1^2 + q.2.2.1^2 + q.2.2.2^2 = (t : ℤ) ∧
      0 ≤ q.2.1 ∧ 0 ≤ q.2.2.1 ∧ 0 ≤ q.2.2.2 ∧
      ∃ m : ℕ, q.1 + q.2.1 + 2*q.2.2.1 - 4*q.2.2.2 = 2*(m : ℤ)^3}
    Nat.card (T n) = Nat.card (T (64*n)) := by
  intro T
  let scale : T n → T (64*n) := fun q =>
    ⟨⟨8*q.val.1, 8*q.val.2.1, 8*q.val.2.2.1, 8*q.val.2.2.2⟩, by
      obtain ⟨⟨w,x,y,z⟩,hs,hx,hy,hz,m,hm⟩ := q
      dsimp at *
      exact ⟨by linarith only [hs], mul_nonneg (by decide) hx,
        mul_nonneg (by decide) hy, mul_nonneg (by decide) hz, 2*m,
        by push_cast; linarith only [hm]⟩⟩
  apply Nat.card_congr (Equiv.ofBijective scale ?_)
  constructor
  · rintro ⟨⟨a,b,c,d⟩,ha⟩ ⟨⟨w,x,y,z⟩,hw⟩ h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    change (8*a,8*b,8*c,8*d) = (8*w,8*x,8*y,8*z) at h'
    simpa [Prod.mk.injEq] using h'
  · rintro ⟨⟨w,x,y,z⟩,hs,hx,hy,hz,m,hm⟩
    dsimp at hs hx hy hz hm
    have peel (k : ℕ) (hk : 2 ∣ k) {a b c d : ℤ}
        (h : a^2 + b^2 + c^2 + d^2 = 4*(k : ℤ)) :
        ∃ i j u v : ℤ, a = 2*i ∧ b = 2*j ∧ c = 2*u ∧ d = 2*v ∧
          i^2 + j^2 + u^2 + v^2 = (k : ℤ) := by
      obtain ⟨i,j,u,v,rfl,rfl,rfl,rfl⟩ := halve_coordinates hk (by push_cast; exact h)
      exact ⟨i,j,u,v,rfl,rfl,rfl,rfl,by linarith only [h]⟩
    obtain ⟨a,b,c,d,rfl,rfl,rfl,rfl,ha⟩ := peel (16*n) (by omega)
      (by push_cast at hs ⊢; linarith only [hs] : w^2 + x^2 + y^2 + z^2 = _)
    obtain ⟨i,j,u,v,rfl,rfl,rfl,rfl,hi⟩ := peel (4*n) (by omega)
      (by push_cast at ha ⊢; linarith only [ha] : a^2 + b^2 + c^2 + d^2 = _)
    obtain ⟨w,x,y,z,rfl,rfl,rfl,rfl,hs'⟩ := peel n he
      (by push_cast at hi; exact hi : i^2 + j^2 + u^2 + v^2 = _)
    have hme : 2 ∣ m := by
      by_contra h
      have hodd : (m : ℤ) % 2 = 1 := by omega
      have hp : (m : ℤ)^3 % 2 = ((m : ℤ) % 2)^3 % 2 := (Int.mod_modEq _ 2).symm.pow 3
      rw [hodd] at hp
      norm_num at hp
      omega
    obtain ⟨k,rfl⟩ := hme
    refine ⟨⟨⟨w,x,y,z⟩,hs',by dsimp; omega,by dsimp; omega,by dsimp; omega,k,?_⟩,?_⟩
    · dsimp
      push_cast at hm
      linarith only [hm]
    · apply Subtype.ext
      change (8*w,8*x,8*y,8*z) = _
      simp [← mul_assoc]

/-- For an even prescribed linear form, ordering the first two coordinates
gives a ternary equation with explicit inequalities for the three signs. -/
theorem even_linear_form_iff (n k : ℤ) :
    (∃ w x y z : ℤ, w^2 + x^2 + y^2 + z^2 = n ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ w + x + 2*y - 4*z = 2*k) ↔
    ∃ a b v : ℤ, 0 ≤ b ∧ 0 ≤ v ∧ -b ≤ a ∧ a ≤ k+b+v ∧
      2*v^2 + 2*(k+b-a)^2 + (a+b)^2 + b^2 = n := by
  constructor
  · rintro ⟨w,x,y,z,hn,hx,hy,hz,hL⟩
    have hw : w = 2*k-x-2*y+4*z := by omega
    subst w
    by_cases h : 0 ≤ x-k+y-2*z
    · exact ⟨y-z,z,x-k+y-2*z,hz,h,by omega,by omega,by linarith only [hn]⟩
    · exact ⟨y-z,z,-(x-k+y-2*z),hz,by omega,by omega,by omega,by linarith only [hn]⟩
  · rintro ⟨a,b,v,hb,hv,hl,hr,hn⟩
    exact ⟨k+b-a-v,k+b-a+v,a+b,b,by linarith only [hn],by omega,by omega,hb,by omega⟩

/-- The original constraint at norms outside the descent. -/
def H1 : Prop := ∀ n : ℕ, ¬ 8 ∣ n →
  ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
    0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = 2*(m : ℤ)^3

/-- The two companion constraints needed at the bottom of an even descent. -/
def H2 : Prop := ∀ n : ℕ, 2 ∣ n → ¬ 8 ∣ n → ∀ c : ℤ, c = 1 ∨ c = 4 →
  ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
    0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2*y - 4*z = c*(m : ℤ)^3

/-- Exact change of cube coefficient when the norm is multiplied by four. -/
theorem coefficient_cycle (n : ℕ) (he : 2 ∣ n) :
    let R := fun (t : ℕ) (s : ℤ) => ∃ w x y z : ℤ,
      w^2 + x^2 + y^2 + z^2 = (t : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
        ∃ m : ℕ, w + x + 2*y - 4*z = s*(m : ℤ)^3
    (R (4*n) 2 ↔ R n 1) ∧ (R (4*n) 4 ↔ R n 2) ∧ (R (4*n) 1 ↔ R n 4) := by
  dsimp only
  constructor
  · constructor
    · rintro ⟨w,x,y,z,hs,hx,hy,hz,m,hm⟩
      obtain ⟨a,b,c,d,rfl,rfl,rfl,rfl⟩ := halve_coordinates he hs
      push_cast at hs
      exact ⟨a,b,c,d,by linarith only [hs],by omega,by omega,by omega,m,by linarith only [hm]⟩
    · rintro ⟨w,x,y,z,hs,hx,hy,hz,m,hm⟩
      exact ⟨2*w,2*x,2*y,2*z,by push_cast; linarith only [hs],by omega,by omega,by omega,m,
        by linarith only [hm]⟩
  constructor
  · constructor
    · rintro ⟨w,x,y,z,hs,hx,hy,hz,m,hm⟩
      obtain ⟨a,b,c,d,rfl,rfl,rfl,rfl⟩ := halve_coordinates he hs
      push_cast at hs
      exact ⟨a,b,c,d,by linarith only [hs],by omega,by omega,by omega,m,by linarith only [hm]⟩
    · rintro ⟨w,x,y,z,hs,hx,hy,hz,m,hm⟩
      exact ⟨2*w,2*x,2*y,2*z,by push_cast; linarith only [hs],by omega,by omega,by omega,m,
        by linarith only [hm]⟩
  · constructor
    · rintro ⟨w,x,y,z,hs,hx,hy,hz,m,hm⟩
      obtain ⟨a,b,c,d,rfl,rfl,rfl,rfl⟩ := halve_coordinates he hs
      have hm2 : (m : ℤ)^3 % 2 = ((m : ℤ) % 2)^3 % 2 := ((Int.mod_modEq (m : ℤ) 2).symm.pow 3)
      have hme : 2 ∣ m := by
        by_contra h
        have hodd : (m : ℤ) % 2 = 1 := by omega
        rw [hodd] at hm2
        norm_num at hm2
        omega
      obtain ⟨j,rfl⟩ := hme
      push_cast at hs hm
      exact ⟨a,b,c,d,by linarith only [hs],by omega,by omega,by omega,j,by linarith only [hm]⟩
    · rintro ⟨w,x,y,z,hs,hx,hy,hz,m,hm⟩
      exact ⟨2*w,2*x,2*y,2*z,by push_cast; linarith only [hs],by omega,by omega,by omega,2*m,
        by push_cast; linarith only [hm]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273568.main := by
  intro hbase hcomp
  let R := fun (t : ℕ) (s : ℤ) => ∃ w x y z : ℤ,
    w^2 + x^2 + y^2 + z^2 = (t : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      ∃ m : ℕ, w + x + 2*y - 4*z = s*(m : ℤ)^3
  have allEven (n : ℕ) (he : 2 ∣ n) : R n 1 ∧ R n 2 ∧ R n 4 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · subst n
        have origin (s : ℤ) : R 0 s := ⟨0,0,0,0,by norm_num,by decide,by decide,by decide,0,by simp⟩
        exact ⟨origin 1, origin 2, origin 4⟩
      by_cases h8 : 8 ∣ n
      · obtain ⟨k,rfl⟩ := h8
        have he' : 2 ∣ 2*k := dvd_mul_right 2 k
        obtain ⟨a,b,c⟩ := ih (2*k) (by omega) he'
        obtain ⟨d,e,f⟩ := coefficient_cycle (2*k) he'
        have heq : 8*k = 4*(2*k) := by omega
        rw [heq]
        exact ⟨f.mpr c, d.mpr a, e.mpr b⟩
      · exact ⟨hcomp n he h8 1 (Or.inl rfl), hbase n h8, hcomp n he h8 4 (Or.inr rfl)⟩
  intro n
  by_cases he : 2 ∣ n
  · exact (allEven n he).2.1
  · exact hbase n (by omega)

/-- Necessity of both base families, including both companion coefficients. -/
theorem necessary (h : type_of% @OMA.S_oeis_a273568.main) : H1 ∧ H2 := by
  refine ⟨fun n _ => h n, ?_⟩
  intro n he _ c hc
  obtain ⟨d,_,f⟩ := coefficient_cycle n he
  rcases hc with rfl | rfl
  · exact d.mp (h (4*n))
  · have he' : 2 ∣ 4*n := by omega
    exact f.mp ((coefficient_cycle (4*n) he').1.mp (h (4*(4*n))))

end OMA.R_oeis_a273568_R2
