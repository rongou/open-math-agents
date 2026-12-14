import OMAStatements.S_oeis_a262357

namespace OMA.R_oeis_a262357_R2


lemma square_mod4 (n : ℕ) : n^2 % 4 = if n % 2 = 0 then 0 else 1 := by
  have hn : n % 4 < 4 := Nat.mod_lt _ (by decide)
  have hn2 : n % 2 = (n % 4) % 2 := by omega
  have hs : n^2 % 4 = (n%4)^2 % 4 := by simp [Nat.pow_mod]
  rw [hn2, hs]
  interval_cases h : n % 4 <;> norm_num [h]

lemma odd_square_mod8 (n : ℕ) (h : n % 2 = 1) : n^2 % 8 = 1 := by
  have hn : n % 8 < 8 := Nat.mod_lt _ (by decide)
  have hs : n^2 % 8 = (n%8)^2 % 8 := by simp [Nat.pow_mod]
  have hp : (n % 8) % 2 = 1 := by omega
  rw [hs]
  interval_cases h' : n % 8 <;> norm_num [h'] at *

lemma square_not_two_mod8 (n : ℕ) : n^2 % 8 ≠ 2 := by
  have hn : n % 8 < 8 := Nat.mod_lt _ (by decide)
  have hs : n^2 % 8 = (n%8)^2 % 8 := by simp [Nat.pow_mod]
  rw [hs]
  interval_cases h : n % 8 <;> norm_num [h]

theorem even_coordinates (w x y z : ℕ)
    (hsum : (w^2 + x^2 + y^2 + z^2) % 4 = 0)
    (hQ : IsSquare (w^2*x^2 + 5*x^2*y^2 + 80*y^2*z^2 + 20*z^2*w^2)) :
    w % 2 = 0 ∧ x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0 := by
  have hw := square_mod4 w
  have hx := square_mod4 x
  have hy := square_mod4 y
  have hz := square_mod4 z
  have hw' := Nat.mod_lt w (by decide : 0 < 2)
  have hx' := Nat.mod_lt x (by decide : 0 < 2)
  have hy' := Nat.mod_lt y (by decide : 0 < 2)
  have hz' := Nat.mod_lt z (by decide : 0 < 2)
  by_cases h : w % 2 = 0
  · split_ifs at hw hx hy hz <;> omega
  · have ho : w % 2 = 1 ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 := by
      split_ifs at hw hx hy hz <;> omega
    have hw8 := odd_square_mod8 w ho.1
    have hx8 := odd_square_mod8 x ho.2.1
    have hy8 := odd_square_mod8 y ho.2.2.1
    have hz8 := odd_square_mod8 z ho.2.2.2
    have h1 : w^2*x^2 % 8 = 1 := by rw [Nat.mul_mod, hw8, hx8]
    have h2 : x^2*y^2 % 8 = 1 := by rw [Nat.mul_mod, hx8, hy8]
    have h3 : z^2*w^2 % 8 = 1 := by rw [Nat.mul_mod, hz8, hw8]
    obtain ⟨r, hr⟩ := hQ
    have hq : (w^2*x^2 + 5*x^2*y^2 + 80*y^2*z^2 + 20*z^2*w^2) % 8 = 2 := by
      have hp1 : 5*x^2*y^2 = 5*(x^2*y^2) := by ring
      have hp2 : 80*y^2*z^2 = 80*(y^2*z^2) := by ring
      have hp3 : 20*z^2*w^2 = 20*(z^2*w^2) := by ring
      rw [hp1, hp2, hp3]
      omega
    have hr' : r^2 % 8 = 2 := by
      rw [pow_two]
      rw [← hr]
      exact hq
    exact False.elim (square_not_two_mod8 r hr')

lemma square_sixteen_iff (n : ℕ) : IsSquare (16*n) ↔ IsSquare n := by
  constructor
  · rintro ⟨r, hr⟩
    have h16 : r^2 % 16 = 0 := by rw [pow_two, ← hr]; omega
    have hn : r % 16 < 16 := Nat.mod_lt _ (by decide)
    have heq : r^2 % 16 = (r%16)^2 % 16 := by simp [Nat.pow_mod]
    rw [heq] at h16
    have h4 : r % 4 = 0 := by
      have hmod : (r%16)%4 = r%4 := by omega
      interval_cases h : r % 16 <;> norm_num [h] at * <;> omega
    have hd : 4 ∣ r := Nat.dvd_of_mod_eq_zero h4
    obtain ⟨u, hu⟩ := hd
    refine ⟨u, ?_⟩
    rw [hu] at hr
    nlinarith
  · rintro ⟨r, rfl⟩
    exact ⟨4*r, by ring⟩

theorem rep_double_iff (n w x y z : ℕ) :
    OMA.S_oeis_a262357.P (4*n) (2*w) (2*x) (2*y) (2*z) ↔ OMA.S_oeis_a262357.P n w x y z := by
  unfold OMA.S_oeis_a262357.P
  have hs : (2*w)^2+(2*x)^2+(2*y)^2+(2*z)^2 = 4*(w^2+x^2+y^2+z^2) := by ring
  have hq : (2*w)^2*(2*x)^2 + 5*(2*x)^2*(2*y)^2 + 80*(2*y)^2*(2*z)^2 +
      20*(2*z)^2*(2*w)^2 = 16*(w^2*x^2+5*x^2*y^2+80*y^2*z^2+20*z^2*w^2) := by ring
  rw [hs, hq, square_sixteen_iff]
  constructor <;> rintro ⟨hw, hsum, hsq⟩ <;> refine ⟨?_, ?_, hsq⟩ <;> omega

theorem doubleTuple_injective : Function.Injective (fun t : ℕ × ℕ × ℕ × ℕ => (2*t.1, 2*t.2.1, 2*t.2.2.1, 2*t.2.2.2)) := by
  rintro ⟨a,b,c,d⟩ ⟨w,x,y,z⟩ h
  simp only [Prod.mk.injEq] at h ⊢
  omega

theorem reps_four_eq_image (n : ℕ) : ({t : ℕ × ℕ × ℕ × ℕ | OMA.S_oeis_a262357.P (4*n) t.1 t.2.1 t.2.2.1 t.2.2.2} : Set (ℕ × ℕ × ℕ × ℕ)) = (fun t : ℕ × ℕ × ℕ × ℕ => (2*t.1, 2*t.2.1, 2*t.2.2.1, 2*t.2.2.2)) '' ({t : ℕ × ℕ × ℕ × ℕ | OMA.S_oeis_a262357.P n t.1 t.2.1 t.2.2.1 t.2.2.2} : Set (ℕ × ℕ × ℕ × ℕ)) := by
  ext t
  constructor
  · rintro ⟨hw, hsum, hsq⟩
    obtain ⟨w,x,y,z⟩ := t
    have hs : (w^2+x^2+y^2+z^2)%4 = 0 := by rw [hsum]; omega
    obtain ⟨hw2,hx2,hy2,hz2⟩ := even_coordinates w x y z hs hsq
    have ew : 2*(w/2)=w := by omega
    have ex : 2*(x/2)=x := by omega
    have ey : 2*(y/2)=y := by omega
    have ez : 2*(z/2)=z := by omega
    refine ⟨(w/2,x/2,y/2,z/2), ?_, ?_⟩
    · change OMA.S_oeis_a262357.P n (w/2) (x/2) (y/2) (z/2)
      apply (rep_double_iff n _ _ _ _).mp
      rw [ew,ex,ey,ez]
      exact ⟨hw,hsum,hsq⟩
    · simp [ew, ex, ey, ez]
  · rintro ⟨⟨w,x,y,z⟩, ht, rfl⟩
    exact (rep_double_iff n w x y z).mpr ht

theorem representation_count_four (n : ℕ) : (({t : ℕ × ℕ × ℕ × ℕ | OMA.S_oeis_a262357.P (4*n) t.1 t.2.1 t.2.2.1 t.2.2.2} : Set (ℕ × ℕ × ℕ × ℕ))).ncard = (({t : ℕ × ℕ × ℕ × ℕ | OMA.S_oeis_a262357.P n t.1 t.2.1 t.2.2.1 t.2.2.2} : Set (ℕ × ℕ × ℕ × ℕ))).ncard := by
  rw [reps_four_eq_image]
  exact Set.ncard_image_of_injective _ doubleTuple_injective

theorem conjecture_from_primitive
    (hpos : ∀ n : ℕ, 0 < n → n % 4 ≠ 0 → 0 < OMA.S_oeis_a262357.a n)
    (hone : ∀ n : ℕ, 0 < n → n % 4 ≠ 0 → OMA.S_oeis_a262357.a n = 1 → n ∈ ({1, 3, 11, 43, 547, 763, 1739, 6783} : Finset ℕ)) :
    ∀ n : ℕ, 0 < n → 0 < OMA.S_oeis_a262357.a n ∧
      (OMA.S_oeis_a262357.a n = 1 → ∃ k m : ℕ, m ∈ ({1, 3, 11, 43, 547, 763, 1739, 6783} : Finset ℕ) ∧ n = 4 ^ k * m) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hd : n % 4 = 0
    · have hq : n / 4 < n := by omega
      have hp : 0 < n / 4 := by omega
      have heq : 4 * (n / 4) = n := by omega
      have hc : OMA.S_oeis_a262357.a n = OMA.S_oeis_a262357.a (n / 4) := by
        calc
          OMA.S_oeis_a262357.a n = OMA.S_oeis_a262357.a (4 * (n / 4)) := congrArg OMA.S_oeis_a262357.a heq.symm
          _ = OMA.S_oeis_a262357.a (n / 4) := representation_count_four _
      obtain ⟨hpos', hone'⟩ := ih (n / 4) hq hp
      refine ⟨by omega, ?_⟩
      intro hs
      obtain ⟨k,m,hm,hkm⟩ := hone' (by omega)
      refine ⟨k+1,m,hm,?_⟩
      rw [pow_succ]
      nlinarith
    · refine ⟨hpos n hn hd, ?_⟩
      intro hs
      refine ⟨0,n,hone n hn hd hs,?_⟩
      simp


def H1 : Prop := ∀ n : ℕ, 0 < n → n % 4 ≠ 0 → 0 < OMA.S_oeis_a262357.a n

def H2 : Prop := ∀ n : ℕ, 0 < n → n % 4 ≠ 0 →
  OMA.S_oeis_a262357.a n = 1 → n ∈ ({1, 3, 11, 43, 547, 763, 1739, 6783} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262357.main := by
  intro h1 h2
  exact conjecture_from_primitive h1 h2

end OMA.R_oeis_a262357_R2
