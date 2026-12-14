import OMAStatements.S_oeis_a273875

/-!
A dyadic descent for Zhi-Wei Sun's conjecture on w²+x²+y²+z² with
xy+2yz+4zx a cube (OEIS A273875, part (i)). The count is unchanged
under multiplication of the norm by 64. The two intermediate scalings
require twice a cube and four times a cube on the smaller norm.
Source: https://oeis.org/A273875
-/

namespace OMA.R_oeis_a273875_R2
open OMA.S_oeis_a273875

private theorem sq_mod_four (t : ℤ) : t^2 % 4 = t % 2 := by
  rw [sq, Int.mul_emod]
  have lo := Int.emod_nonneg t (by decide : (4:ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos t (by decide : (0:ℤ) < 4)
  interval_cases h : t % 4 <;> norm_num <;> omega

private theorem odd_sq_mod_eight (t : ℤ) (ht : t%2=1) : t^2%8 = 1 := by
  rw [sq, Int.mul_emod]
  have lo := Int.emod_nonneg t (by decide : (8:ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos t (by decide : (0:ℤ) < 8)
  interval_cases h : t % 8 <;> norm_num <;> omega

private theorem even_coordinates {w x y z : ℤ}
    (h : (w^2+x^2+y^2+z^2)%8=0 ∨
      ((w^2+x^2+y^2+z^2)%4=0 ∧ (x*y+2*(y*z)+4*(z*x))%2=0)) :
    2 ∣ w ∧ 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have hw := sq_mod_four w
  have hx := sq_mod_four x
  have hy := sq_mod_four y
  have hz := sq_mod_four z
  by_cases hw0 : w%2=0
  · omega
  · have hw1 : w%2=1 := by omega
    have hx1 : x%2=1 := by omega
    have hy1 : y%2=1 := by omega
    have hz1 : z%2=1 := by omega
    have hxy : (x*y)%2=1 := by rw [Int.mul_emod, hx1, hy1]; decide
    have := odd_sq_mod_eight w hw1
    have := odd_sq_mod_eight x hx1
    have := odd_sq_mod_eight y hy1
    have := odd_sq_mod_eight z hz1
    omega

private theorem even_cube_root {c : ℕ} (h : 2 ∣ (c:ℤ)^3) : ∃ k : ℕ, c=2*k := by
  rcases Nat.even_or_odd c with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact ⟨k,by omega⟩
  · rw [hk] at h
    push_cast at h
    ring_nf at h
    omega

private theorem shrink {n : ℕ} {w x y z : ℤ} (h : P (64*n) w x y z) :
    ∃ W X Y Z : ℤ, P n W X Y Z ∧
      (8*W,8*X,8*Y,8*Z) = (w,x,y,z) := by
  obtain ⟨hw, hx, ⟨c, hc⟩, hn⟩ := h
  push_cast at hn
  obtain ⟨⟨w,rfl⟩,⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩ :=
    even_coordinates (w:=w) (x:=x) (y:=y) (z:=z) (Or.inl (by rw [hn]; omega))
  have hn₁ : w^2+x^2+y^2+z^2 = 16*(n:ℤ) := by linarith only [hn]
  obtain ⟨k, rfl⟩ := even_cube_root (c:=c) (by rw [←hc]; ring_nf; omega)
  push_cast at hc
  have hc₁ : x*y+2*y*z+4*z*x = 2*(k:ℤ)^3 := by linarith only [hc]
  obtain ⟨⟨w,rfl⟩,⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩ :=
    even_coordinates (w:=w) (x:=x) (y:=y) (z:=z) (Or.inl (by rw [hn₁]; omega))
  have hn₂ : w^2+x^2+y^2+z^2 = 4*(n:ℤ) := by linarith only [hn₁]
  obtain ⟨k, rfl⟩ := even_cube_root (c:=k) (by ring_nf at hc₁; omega)
  push_cast at hc₁
  have hc₂ : x*y+2*(y*z)+4*(z*x) = 4*(k:ℤ)^3 := by linarith only [hc₁]
  obtain ⟨⟨w,rfl⟩,⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩ :=
    even_coordinates (w:=w) (x:=x) (y:=y) (z:=z)
      (Or.inr ⟨by rw [hn₂]; omega,by rw [hc₂]; omega⟩)
  exact ⟨w,x,y,z,⟨by omega,by omega,⟨k,by linarith only [hc₂]⟩,
    by linarith only [hn₂]⟩, by simp only [Prod.mk.injEq]; exact ⟨by ring,by ring,by ring,by ring⟩⟩

/-- Multiplying every coordinate by eight gives a bijection of representations.
For the converse the first two halvings use the norm modulo eight. At the
third halving the norm is zero modulo four, and the rescaled cubic condition
rules out four odd coordinates. -/
theorem count_sixty_four_mul (n : ℕ) : a (64*n) = a n := by
  symm
  unfold a
  apply Set.ncard_congr (fun t _ => (8*t.1, 8*t.2.1, 8*t.2.2.1, 8*t.2.2.2))
  · rintro ⟨w,x,y,z⟩ ⟨hw,hx,⟨c,hc⟩,hn⟩
    dsimp at hw hx hc hn
    refine ⟨by dsimp; omega,by dsimp; omega,⟨4*c,?_⟩,?_⟩
    · dsimp; linear_combination 64*hc
    · dsimp; linear_combination 64*hn
  · rintro ⟨w,x,y,z⟩ ⟨W,X,Y,Z⟩ _ _ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨hw,hx,hy,hz⟩ := h
    exact ⟨by omega,by omega,by omega,by omega⟩
  · rintro ⟨w,x,y,z⟩ h
    obtain ⟨W,X,Y,Z,H,eq⟩ := shrink h
    exact ⟨(W,X,Y,Z),H,eq⟩

private theorem count_pos {n : ℕ} {w x y z : ℤ} (h : P n w x y z) : 0 < a n := by
  unfold a
  apply (Set.ncard_pos ?_).mpr ⟨(w,x,y,z),h⟩
  apply (Set.Finite.prod (Set.finite_Icc (-(n:ℤ)-1) (n+1))
    ((Set.finite_Icc (-(n:ℤ)-1) (n+1)).prod
      ((Set.finite_Icc (-(n:ℤ)-1) (n+1)).prod (Set.finite_Icc (-(n:ℤ)-1) (n+1))))).subset
  rintro ⟨W,X,Y,Z⟩ ⟨_,_,_,he⟩
  have bounds (v : ℤ) (hv : v^2 ≤ (n:ℤ)) : -(n:ℤ)-1 ≤ v ∧ v ≤ n+1 := by
    constructor <;> nlinarith [sq_nonneg (v+1), sq_nonneg (v-1), sq_nonneg v]
  dsimp at he ⊢
  refine ⟨bounds W ?_,bounds X ?_,bounds Y ?_,bounds Z ?_⟩ <;>
    nlinarith [sq_nonneg W,sq_nonneg X,sq_nonneg Y,sq_nonneg Z]

/-- The ordinary cube problem outside multiples of eight. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ¬8 ∣ n → 0 < a n

/-- A twice-cube condition for even norms that are not multiples of eight. -/
def H2 : Prop := ∀ m : ℕ, 2 ∣ m → ¬8 ∣ m → ∃ w x y z : ℤ, ∃ c : ℕ,
  0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3

/-- The four-times-cube condition at primitive norms congruent to two modulo four. -/
def H3 : Prop := ∀ m : ℕ, m%4=2 → ∃ w x y z : ℤ, ∃ c : ℕ,
  0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a273875.main := by
  intro h₁ h₂ h₃ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h64 : 64 ∣ n
    · obtain ⟨m,rfl⟩ := h64
      rw [count_sixty_four_mul]
      exact ih m (by omega) (by omega)
    by_cases h32 : 32 ∣ n
    · let m := n/16
      have hm : m%4=2 := by dsimp [m]; omega
      have hnm : n=16*m := by dsimp [m]; omega
      obtain ⟨w,x,y,z,c,hw,hx,hs,hc⟩ := h₃ m hm
      rw [hnm]
      apply count_pos (w:=4*w) (x:=4*x) (y:=4*y) (z:=4*z)
      exact ⟨by omega,by omega,⟨4*c,by push_cast; linear_combination 16*hc⟩,
        by push_cast; linear_combination 16*hs⟩
    by_cases h8 : 8 ∣ n
    · let m := n/4
      have hm : 2 ∣ m ∧ ¬8 ∣ m := by dsimp [m]; omega
      have hnm : n=4*m := by dsimp [m]; omega
      obtain ⟨w,x,y,z,c,hw,hx,hs,hc⟩ := h₂ m hm.1 hm.2
      rw [hnm]
      apply count_pos (w:=2*w) (x:=2*x) (y:=2*y) (z:=2*z)
      exact ⟨by omega,by omega,⟨2*c,by push_cast; linear_combination 4*hc⟩,
        by push_cast; linear_combination 4*hs⟩
    exact h₁ n hn h8

end OMA.R_oeis_a273875_R2
