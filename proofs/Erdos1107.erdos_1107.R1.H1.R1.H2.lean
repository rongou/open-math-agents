import OMAReductions.R_Erdos1107_erdos_1107_R1_H1_R1

-- Credit: @longvvy
/-!
# Large square multiples of a squarefree kernel

The three-square theorem, quaternion rotation and residue certificate below are adapted
from @apullin's proof of Erdos940.erdos_940.variants.three_powerful.R2.H2
(blob 5e735715dc8ee838205a0125519382ae94c57e94). We use lists throughout.

The rotation requires only a sufficiently large odd norm prime to 5. When neither
4 nor 25 divides the multiplier, removing one factor each of 2 and 5 as needed
leaves such a norm. Otherwise, for a kernel s congruent to 7 modulo 8, the
identities 16s = 8(2s) and 625s = 125(5s) give direct three-square constructions.
-/

/-! Square-full triples and diagonal forms. -/

namespace SquareFullTriples

abbrev Representable := Erdos1107.SumOfRPowerful 2

theorem full_pow {x k : ℕ} (hk : 2 ≤ k) : Nat.Full 2 (x ^ k) := by
  intro p hp
  obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
  exact (pow_dvd_pow p hk).trans (pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow hdiv) k)

theorem full_mul {x y : ℕ} (hx : Nat.Full 2 x) (hy : Nat.Full 2 y) :
    Nat.Full 2 (x * y) := by
  intro p hp
  obtain ⟨hprime, hdiv, hne⟩ := Nat.mem_primeFactors.mp hp
  rcases hprime.dvd_mul.mp hdiv with h | h
  · exact dvd_mul_of_dvd_left (hx p (Nat.mem_primeFactors.mpr ⟨hprime, h, left_ne_zero_of_mul hne⟩)) _
  · exact dvd_mul_of_dvd_right (hy p (Nat.mem_primeFactors.mpr ⟨hprime, h, right_ne_zero_of_mul hne⟩)) _

theorem representable_add_add {x y z : ℕ} (hx : Nat.Full 2 x) (hy : Nat.Full 2 y)
    (hz : Nat.Full 2 z) : Representable (x + y + z) := by
  refine ⟨[x, y, z], by simp, ?_, by simp [add_assoc]⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hz

theorem representable_diagonal {a b c x y z : ℕ} (ha : Nat.Full 2 a)
    (hb : Nat.Full 2 b) (hc : Nat.Full 2 c) :
    Representable (a * x ^ 2 + b * y ^ 2 + c * z ^ 2) :=
  representable_add_add (full_mul ha (full_pow le_rfl)) (full_mul hb (full_pow le_rfl))
    (full_mul hc (full_pow le_rfl))

theorem representable_of_int_diagonal {n : ℕ} {a b c : ℕ} {x y z : ℤ}
    (ha : Nat.Full 2 a) (hb : Nat.Full 2 b) (hc : Nat.Full 2 c)
    (h : (n : ℤ) = a * x ^ 2 + b * y ^ 2 + c * z ^ 2) : Representable n := by
  have h' : n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z.natAbs ^ 2 := by
    apply Int.ofNat_inj.mp
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq] using h
  rw [h']
  exact representable_diagonal ha hb hc

end SquareFullTriples

/-! Reduction of an integral positive ternary form of determinant one. -/

namespace ThreeSquaresDirichlet

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ
  f : ℤ
  g : ℤ

namespace Form

def eval (F : Form) (x y z : ℤ) : ℤ :=
  F.a*x^2 + F.b*y^2 + F.c*z^2 + 2*F.e*x*y + 2*F.f*x*z + 2*F.g*y*z

def determinant (F : Form) : ℤ :=
  F.a*F.b*F.c - F.a*F.g^2 - F.b*F.f^2 - F.c*F.e^2 + 2*F.e*F.f*F.g

def trace (F : Form) : ℤ := F.a + F.b + F.c

def Valid (n : ℤ) (F : Form) : Prop :=
  F.determinant = 1 ∧
  (∀ x y z : ℤ, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 → 0 < F.eval x y z) ∧
  ∃ x y z : ℤ, n = F.eval x y z

theorem valid_pos {n : ℤ} {F : Form} (h : F.Valid n) : 0 < F.a ∧ 0 < F.b ∧ 0 < F.c := by
  have h₁ := h.2.1 1 0 0 (by simp)
  have h₂ := h.2.1 0 1 0 (by simp)
  have h₃ := h.2.1 0 0 1 (by simp)
  simpa [eval] using And.intro h₁ (And.intro h₂ h₃)

def swap12 (F : Form) : Form := ⟨F.b,F.a,F.c,F.e,F.g,F.f⟩
def swap23 (F : Form) : Form := ⟨F.a,F.c,F.b,F.f,F.e,F.g⟩

def shear (F : Form) (u v : ℤ) : Form :=
  ⟨F.a,F.b,F.eval u v 1,F.e,F.f+F.a*u+F.e*v,F.g+F.e*u+F.b*v⟩

theorem swap12_valid {n : ℤ} {F : Form} (h : F.Valid n) : F.swap12.Valid n := by
  have he (x y z : ℤ) : F.swap12.eval x y z = F.eval y x z := by simp [swap12,eval]; ring
  refine ⟨?_, ?_, ?_⟩
  · calc
      F.swap12.determinant = F.determinant := by simp [swap12,determinant]; ring
      _ = 1 := h.1
  · intro x y z hxyz
    rw [he]
    apply h.2.1
    tauto
  · obtain ⟨x,y,z,heq⟩ := h.2.2
    exact ⟨y,x,z,by simpa only [he] using heq⟩

theorem swap23_valid {n : ℤ} {F : Form} (h : F.Valid n) : F.swap23.Valid n := by
  have he (x y z : ℤ) : F.swap23.eval x y z = F.eval x z y := by simp [swap23,eval]; ring
  refine ⟨?_, ?_, ?_⟩
  · calc
      F.swap23.determinant = F.determinant := by simp [swap23,determinant]; ring
      _ = 1 := h.1
  · intro x y z hxyz
    rw [he]
    apply h.2.1
    tauto
  · obtain ⟨x,y,z,heq⟩ := h.2.2
    exact ⟨x,z,y,by simpa only [he] using heq⟩

theorem shear_valid {n : ℤ} {F : Form} (h : F.Valid n) (u v : ℤ) : (F.shear u v).Valid n := by
  have he (x y z : ℤ) : (F.shear u v).eval x y z = F.eval (x + u*z) (y + v*z) z := by
    simp [shear,eval]
    ring
  refine ⟨?_, ?_, ?_⟩
  · calc
      (F.shear u v).determinant = F.determinant := by simp [shear,determinant,eval]; ring
      _ = 1 := h.1
  · intro x y z hxyz
    rw [he]
    apply h.2.1
    by_cases hz : z = 0
    · simpa [hz] using hxyz
    · exact Or.inr (Or.inr hz)
  · obtain ⟨x,y,z,heq⟩ := h.2.2
    refine ⟨x-u*z,y-v*z,z,?_⟩
    simpa only [he, sub_add_cancel] using heq

def Minimal (n : ℤ) (F : Form) : Prop := F.Valid n ∧ ∀ G : Form, G.Valid n → F.trace ≤ G.trace

theorem exists_minimal {n : ℤ} {F : Form} (h : F.Valid n) : ∃ G : Form, G.Minimal n := by
  classical
  let P (k : ℕ) := ∃ G : Form, G.Valid n ∧ G.trace.toNat = k
  have hP : ∃ k, P k := ⟨F.trace.toNat,F,h,rfl⟩
  obtain ⟨G,hG,hgt⟩ := Nat.find_spec hP
  refine ⟨G,hG,fun K hK => ?_⟩
  have hk : Nat.find hP ≤ K.trace.toNat := Nat.find_min' hP ⟨K,hK,rfl⟩
  rw [← hgt] at hk
  have hGp := valid_pos hG
  have hKp := valid_pos hK
  unfold trace at *
  omega

theorem minimal_swap12 {n : ℤ} {F : Form} (h : F.Minimal n) : F.swap12.Minimal n := by
  refine ⟨swap12_valid h.1,fun G hG => ?_⟩
  simpa [trace,swap12,add_comm F.b F.a] using h.2 G hG

theorem minimal_swap23 {n : ℤ} {F : Form} (h : F.Minimal n) : F.swap23.Minimal n := by
  refine ⟨swap23_valid h.1,fun G hG => ?_⟩
  simpa [trace,swap23,add_right_comm F.a F.c F.b] using h.2 G hG

theorem exists_ordered_minimal {n : ℤ} {F : Form} (h : F.Minimal n) :
    ∃ G : Form, G.Minimal n ∧ G.a ≤ G.b ∧ G.b ≤ G.c := by
  by_cases hab : F.a ≤ F.b
  · by_cases hbc : F.b ≤ F.c
    · exact ⟨F,h,hab,hbc⟩
    by_cases hac : F.a ≤ F.c
    · exact ⟨F.swap23,minimal_swap23 h,hac,by exact le_of_not_ge hbc⟩
    · exact ⟨F.swap23.swap12,minimal_swap12 (minimal_swap23 h),by exact le_of_not_ge hac,hab⟩
  · by_cases hac : F.a ≤ F.c
    · exact ⟨F.swap12,minimal_swap12 h,by exact le_of_not_ge hab,hac⟩
    by_cases hbc : F.b ≤ F.c
    · exact ⟨F.swap12.swap23,minimal_swap23 (minimal_swap12 h),hbc,by exact le_of_not_ge hac⟩
    · exact ⟨F.swap12.swap23.swap12,minimal_swap12 (minimal_swap23 (minimal_swap12 h)),
        by exact le_of_not_ge hbc,by exact le_of_not_ge hab⟩

theorem minimal_shear {n : ℤ} {F : Form} (h : F.Minimal n) (u v : ℤ) :
    0 ≤ F.a*u^2 + F.b*v^2 + 2*F.e*u*v + 2*F.f*u + 2*F.g*v := by
  have hl := h.2 (F.shear u v) (shear_valid h.1 u v)
  simp only [trace,shear,eval,mul_one] at hl
  linarith

theorem minor_bounds {n : ℤ} {F : Form} (h : F.Minimal n) :
    2*|F.e| ≤ F.a ∧ 2*|F.f| ≤ F.a ∧ 2*|F.g| ≤ F.b := by
  have hf {G : Form} (hG : G.Minimal n) : 2*|G.f| ≤ G.a := by
    have hp := minimal_shear hG 1 0
    have hm := minimal_shear hG (-1) 0
    simp at hp hm
    rcases le_total 0 G.f with hsg | hsg
    · rw [abs_of_nonneg hsg]; linarith
    · rw [abs_of_nonpos hsg]; linarith
  have hg := minimal_shear h 0 1
  have hg' := minimal_shear h 0 (-1)
  refine ⟨hf (minimal_swap23 h), hf h, ?_⟩
  simp at hg hg'
  rcases le_total 0 F.g with hsg | hsg
  · rw [abs_of_nonneg hsg]; linarith
  · rw [abs_of_nonpos hsg]; linarith

theorem negative_cross_bound {n : ℤ} {F : Form} (h : F.Minimal n)
    (hst : F.e*F.f*F.g < 0) : 2*(|F.e|+|F.f|+|F.g|) ≤ F.a+F.b := by
  rcases le_total 0 F.f with hf | hf <;> rcases le_total 0 F.g with hg | hg
  · have he : F.e ≤ 0 := by
      by_contra! hh
      exact hst.not_ge (mul_nonneg (mul_nonneg hh.le hf) hg)
    have hx := minimal_shear h (-1) (-1)
    rw [abs_of_nonpos he,abs_of_nonneg hf,abs_of_nonneg hg]
    norm_num at hx
    linarith
  · have he : 0 ≤ F.e := by
      by_contra! hh
      exact hst.not_ge (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hh.le hf) hg)
    have hx := minimal_shear h (-1) 1
    rw [abs_of_nonneg he,abs_of_nonneg hf,abs_of_nonpos hg]
    norm_num at hx
    linarith
  · have he : 0 ≤ F.e := by
      by_contra! hh
      exact hst.not_ge (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hh.le hf) hg)
    have hx := minimal_shear h 1 (-1)
    rw [abs_of_nonneg he,abs_of_nonpos hf,abs_of_nonneg hg]
    norm_num at hx
    linarith
  · have he : F.e ≤ 0 := by
      by_contra! hh
      exact hst.not_ge (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hh.le hf) hg)
    have hx := minimal_shear h 1 1
    rw [abs_of_nonpos he,abs_of_nonpos hf,abs_of_nonpos hg]
    norm_num at hx
    linarith

theorem determinant_lower {n : ℤ} {F : Form} (h : F.Minimal n) (hab : F.a ≤ F.b)
    (hbc : F.b ≤ F.c) : F.a*F.b*F.c ≤ 4*F.determinant := by
  obtain ⟨ha,hb,hc⟩ := valid_pos h.1
  obtain ⟨he,hf,hg⟩ := minor_bounds h
  generalize hea : |F.e| = E at he
  generalize hfa : |F.f| = D at hf
  generalize hga : |F.g| = C at hg
  have hE : 0 ≤ E := hea ▸ abs_nonneg _
  have hD : 0 ≤ D := hfa ▸ abs_nonneg _
  have hC : 0 ≤ C := hga ▸ abs_nonneg _
  have he2 : E^2 = F.e^2 := by rw [← hea, sq_abs]
  have hf2 : D^2 = F.f^2 := by rw [← hfa, sq_abs]
  have hg2 : C^2 = F.g^2 := by rw [← hga, sq_abs]
  by_cases hsg : 0 ≤ F.e*F.f*F.g
  · have hE' := mul_le_mul_of_nonneg_right he (mul_nonneg hE hc.le)
    have hD' := mul_le_mul_of_nonneg_right hf (mul_nonneg hD hb.le)
    have hC' := mul_le_mul_of_nonneg_right hg (mul_nonneg hC ha.le)
    have hEe := mul_le_mul_of_nonneg_right (he.trans hab) (mul_nonneg ha.le hc.le)
    have hDd := mul_le_mul_of_nonneg_right (hf.trans (hab.trans hbc)) (mul_nonneg ha.le hb.le)
    have hCc := mul_le_mul_of_nonneg_right (hg.trans hbc) (mul_nonneg ha.le hb.le)
    dsimp [determinant]
    nlinarith only [hE',hD',hC',hEe,hDd,hCc,he2,hf2,hg2,
      congrArg (F.c * ·) he2,congrArg (F.b * ·) hf2,congrArg (F.a * ·) hg2,hsg]
  · have ht := negative_cross_bound h (lt_of_not_ge hsg)
    rw [hea,hfa,hga] at ht
    have hs : E*D*C = -(F.e*F.f*F.g) := by rw [← hea, ← hfa, ← hga, ← abs_mul, ← abs_mul, abs_of_neg (lt_of_not_ge hsg)]
    have h₁ := mul_le_mul_of_nonneg_right he (mul_nonneg hE hc.le)
    have h₂ := mul_le_mul_of_nonneg_right hf (mul_nonneg hD hb.le)
    have h₂' := mul_le_mul_of_nonneg_right hbc (mul_nonneg ha.le hD)
    have h₃ := mul_le_mul_of_nonneg_right hg (mul_nonneg hC ha.le)
    have h₄ := mul_le_mul_of_nonneg_right he (mul_nonneg hD hC)
    have h₅ := mul_le_mul_of_nonneg_right hf (mul_nonneg ha.le hC)
    have h₆ := mul_le_mul_of_nonneg_right hab (mul_nonneg ha.le hC)
    have h₇ := mul_le_mul_of_nonneg_right hbc (mul_nonneg ha.le hC)
    have h₈ := mul_le_mul_of_nonneg_right ht (mul_nonneg ha.le hc.le)
    have h₉ := mul_le_mul_of_nonneg_right hg (mul_nonneg ha.le hc.le)
    have h₁₀ := mul_le_mul_of_nonneg_right hab (mul_nonneg ha.le hc.le)
    dsimp [determinant]
    nlinarith only [h₁,h₂,h₂',h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,hs,
      congrArg (F.c * ·) he2,congrArg (F.b * ·) hf2,congrArg (F.a * ·) hg2]

theorem three_squares_of_valid {n : ℤ} {F : Form} (h : F.Valid n) :
    ∃ x y z : ℤ, n = x^2 + y^2 + z^2 := by
  obtain ⟨F', hF'⟩ := exists_minimal h
  obtain ⟨G, hG, hab, hbc⟩ := exists_ordered_minimal hF'
  have hD := determinant_lower hG hab hbc
  rw [hG.1.1] at hD
  obtain ⟨ha,hb,hc⟩ := valid_pos hG.1
  have ha1 : G.a = 1 := by
    by_contra! hna
    have ha2 : 2 ≤ G.a := by omega
    have ht := mul_le_mul (mul_le_mul ha2 (ha2.trans hab) (by decide) ha.le)
      (ha2.trans (hab.trans hbc)) (by decide) (mul_nonneg ha.le hb.le)
    norm_num at ht hD
    linarith
  obtain ⟨he,hf,hg⟩ := minor_bounds hG
  have he0 : G.e = 0 := by rw [ha1] at he; exact abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _))
  have hf0 : G.f = 0 := by rw [ha1] at hf; exact abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _))
  have hd : G.b*G.c-G.g^2 = 1 := by simpa [determinant,ha1,he0,hf0] using hG.1.1
  have hb1 : G.b = 1 := by
    by_contra! hnb
    have hb2 : 2 ≤ G.b := by omega
    have hbc4 : 4 ≤ G.b*G.c := by
      simpa using mul_le_mul hb2 (hb2.trans hbc) (by decide : 0 ≤ (2:ℤ)) hb.le
    have hsq := mul_le_mul (hg.trans hbc) hg (by positivity : 0 ≤ 2*|G.g|) hc.le
    rw [mul_comm G.c G.b] at hsq
    have hsq' : (2*|G.g|)*(2*|G.g|) = 4*G.g^2 := by
      calc
        _ = 4*|G.g|^2 := by ring
        _ = _ := by rw [sq_abs]
    rw [hsq'] at hsq
    linarith
  have hg0 : G.g = 0 := by rw [hb1] at hg; exact abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _))
  have hc1 : G.c = 1 := by simpa [hb1,hg0] using hd
  obtain ⟨x,y,z,hxyz⟩ := hG.1.2.2
  exact ⟨x,y,z,by simpa [eval,ha1,hb1,hc1,he0,hf0,hg0] using hxyz⟩

end Form

end ThreeSquaresDirichlet

/-! Dirichlet's construction of a determinant-one form, following Pollack and Schorn,
    Dirichlet’s proof of the three-square theorem: An algorithmic perspective,
    Math. Comp. 88 (2019), 1007–1019, section 2.2. -/

namespace ThreeSquaresDirichlet

open scoped NumberTheorySymbols

private theorem prime_progression {a n m : ℕ} (hn : 0 < n) (hm : m = 4 ∨ m = 8)
    (ha : Odd a) (han : IsCoprime (a : ℤ) n) (halt : a < m*n) :
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD m] ∧ p = a + m*n*(p/(m*n)) := by
  have hc : a.Coprime m := by
    rcases hm with rfl | rfl
    · exact ha.coprime_two_right.pow_right 2
    · exact ha.coprime_two_right.pow_right 3
  have hm0 : 0 < m := by omega
  obtain ⟨p,_,hpp,hp⟩ := Nat.forall_exists_prime_gt_and_modEq 2
    (mul_pos hm0 hn).ne' (hc.mul_right han.natCoprime)
  refine ⟨p,hpp,hp.of_dvd (dvd_mul_right m n),?_⟩
  have hm' : p % (m*n) = a := (show p % (m*n) = a % (m*n) from hp).trans (Nat.mod_eq_of_lt halt)
  simpa only [hm'] using (Nat.mod_add_div p (m*n)).symm

private theorem prime_root {p d : ℕ} (hp : p.Prime) (h : J(-(d : ℤ) | p) = 1) :
    ∃ e : ℤ, (p : ℤ) ∣ e^2 + d := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨e, rfl⟩ := ZMod.intCast_surjective x
  refine ⟨e,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast at hx ⊢
  linear_combination -hx

private theorem jacobi_congr_neg_one {a b : ℕ} (h : (b : ℤ) ∣ (a : ℤ) + 1) :
    J(a | b) = J(-1 | b) := by
  apply jacobiSym.mod_left'
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  simpa only [sub_neg_eq_add] using h

private theorem choose_d12 {n : ℕ} (h₄ : n % 4 = 1 ∨ n % 4 = 2) :
    ∃ D : ℕ, 0 < D ∧ 0 < (D : ℤ)*n-1 ∧ ∃ E : ℤ, (D : ℤ)*n-1 ∣ E^2 + D := by
  have hn : 0 < n := by omega
  let a := 2*n-1
  have ha : Odd a := by rw [Nat.odd_iff]; dsimp [a]; omega
  have hea : (a : ℤ) = 2*(n : ℤ)-1 := by dsimp [a]; omega
  have han : IsCoprime (a : ℤ) n := ⟨-1,2,by linarith⟩
  obtain ⟨p,hpp,hp8,hpsum⟩ := prime_progression hn (m := 8) (by decide) ha han (by dsimp [a]; omega)
  let e := 1 + 4*(p/(8*n))
  have he4 : e % 4 = 1 := by dsimp [e]; omega
  have heodd : Odd e := by rw [Nat.odd_iff]; omega
  have hp83 : p % 8 = 1 ∨ p % 8 = 3 := by
    change p % 8 = a % 8 at hp8
    dsimp [a] at hp8
    omega
  have hpodd : Odd p := by rw [Nat.odd_iff]; omega
  have hrel : (p : ℤ) + 1 = (2 * (e : ℤ)) * n := by
    have hh : (p : ℤ) = (a : ℤ) + 8*(n : ℤ)*(p/(8*n) : ℕ) := by exact_mod_cast hpsum
    rw [hh, hea]
    dsimp [e]
    ring
  have hj : J(e | p) = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four he4 hpodd, jacobi_congr_neg_one,
      jacobiSym.at_neg_one heodd, ZMod.χ₄_nat_one_mod_four he4]
    exact ⟨2*n, by linarith⟩
  have hneg : J(-2 | p) = 1 := by
    rw [jacobiSym.at_neg_two hpodd, ZMod.χ₈'_nat_eq_if_mod_eight]
    rcases hp83 with ha' | ha' <;> simp [ha', Nat.odd_iff.mp hpodd]
  have hfin : J(-((2*e : ℕ) : ℤ) | p) = 1 := by
    push_cast
    rw [← neg_mul, jacobiSym.mul_left, hneg, hj, one_mul]
  obtain ⟨z,hz⟩ := prime_root hpp hfin
  have hsub : (2 * (e : ℤ))*n-1 = p := by linarith
  refine ⟨2*e,by dsimp [e]; omega, ?_, z, ?_⟩
  · push_cast
    rw [hsub]
    exact_mod_cast hpp.pos
  · push_cast at hz ⊢
    simpa only [hsub] using hz

private theorem choose_d3 {n : ℕ} (h₈ : n % 8 = 3) :
    ∃ D : ℕ, 0 < D ∧ 0 < (D : ℤ)*n-1 ∧ ∃ E : ℤ, (D : ℤ)*n-1 ∣ E^2 + D := by
  have hn : 0 < n := by omega
  let a := (5*n-1)/2
  have ha : Odd a := by rw [Nat.odd_iff]; dsimp [a]; omega
  have hea : 2*(a : ℤ) = 5*(n : ℤ)-1 := by dsimp [a]; omega
  have han : IsCoprime (a : ℤ) n := ⟨-2,5,by linarith⟩
  obtain ⟨p,hpp,hp4,hpsum⟩ := prime_progression hn (m := 4) (by decide) ha han (by dsimp [a]; omega)
  let k := p/(4*n)
  let d := 5 + 8*k
  have hd8 : d % 8 = 5 := by dsimp [d]; omega
  have hd4 : d % 4 = 1 := by omega
  have hdodd : Odd d := by rw [Nat.odd_iff]; omega
  have hp4' : p % 4 = 3 := by
    change p % 4 = a % 4 at hp4
    dsimp [a] at hp4
    omega
  have hpodd : Odd p := by rw [Nat.odd_iff]; omega
  have hrel : 2*(p : ℤ) + 1 = (d : ℤ) * n := by
    have hh : (p : ℤ) = (a : ℤ) + 4*(n : ℤ)*(k : ℤ) := by exact_mod_cast hpsum
    have hd' : (d : ℤ) = 5+8*(k : ℤ) := by exact_mod_cast (show d = 5+8*k from rfl)
    rw [hd']
    conv_lhs => rw [hh]
    nlinarith only [hea]
  have hneg : J(-1 | d) = 1 := by rw [jacobiSym.at_neg_one hdodd,ZMod.χ₄_nat_one_mod_four hd4]
  have htwo : J(2 | d) = -1 := by
    rw [jacobiSym.at_two hdodd,ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hd8, Nat.odd_iff.mp hdodd]
  have hj : J(d | p) = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four hd4 hpodd]
    have eq := jacobi_congr_neg_one (a := 2*p) (b := d) ⟨n,by push_cast; exact hrel⟩
    rw [Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left, htwo, hneg] at eq
    linarith
  have hfin : J(-(d : ℤ) | p) = 1 := by
    rw [jacobiSym.neg _ hpodd,ZMod.χ₄_nat_three_mod_four hp4',hj]
    norm_num
  obtain ⟨z,hz⟩ := prime_root hpp hfin
  let z' := if z % 2 = 1 then z else z+p
  have hzo : z' % 2 = 1 := by
    have hpo : p % 2 = 1 := by omega
    dsimp [z']
    split <;> omega
  have h2 : (2 : ℤ) ∣ z'^2 + d := by
    apply Int.dvd_iff_emod_eq_zero.mpr
    have hdo : ((d : ℤ) % 2) = 1 := by omega
    rw [Int.add_emod, pow_two, Int.mul_emod, hzo, hdo]
    decide
  have hpz : (z' : ZMod p) = z := by dsimp [z']; split <;> simp
  have hpdiv : (p : ℤ) ∣ z'^2 + d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hz ⊢
    push_cast at hz ⊢
    rwa [hpz]
  have hcp : IsCoprime (2 : ℤ) p := hpodd.coprime_two_right.symm.isCoprime
  have hsub : (d : ℤ)*n-1 = 2*p := by linarith
  refine ⟨d,by dsimp [d]; omega,?_,z',?_⟩
  · rw [hsub]
    exact mul_pos (by decide) (by exact_mod_cast hpp.pos)
  · rw [hsub]
    exact hcp.mul_dvd h2 hpdiv

private theorem valid_of_root {n d : ℕ} (hd : 0 < d) (hb : 0 < (d : ℤ)*n-1)
    {e : ℤ} (he : (d : ℤ)*n-1 ∣ e^2 + d) : ∃ F : Form, F.Valid n := by
  let b : ℤ := (d : ℤ)*n-1
  obtain ⟨a,hab'⟩ := he
  have hb' : 0 < b := hb
  have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
  have hab : a*b-e^2 = d := by change e^2 + (d : ℤ) = b*a at hab'; nlinarith only [hab']
  have ha : 0 < a := by
    by_contra! ha'
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg ha' hb'.le,sq_nonneg e,hab,hd']
  let F : Form := ⟨a,b,n,e,1,0⟩
  have hbdef : b = (d : ℤ)*n-1 := rfl
  have hdet : F.determinant = 1 := by
    calc
      F.determinant = (a*b-e^2)*n-b := by dsimp [F,Form.determinant]; ring
      _ = 1 := by rw [hab,hbdef]; ring
  refine ⟨F,hdet,?_,0,0,1,by simp [F,Form.eval]⟩
  intro x y z hnz
  have heval : a*(d : ℤ)*F.eval x y z =
      (d : ℤ)*(a*x+e*y+z)^2 + ((d : ℤ)*y-e*z)^2 + a*z^2 := by
    dsimp [F, Form.eval]
    linear_combination ((d : ℤ)*y^2 + z^2)*hab + a*(d : ℤ)*z^2*hbdef
  have hpos : 0 < (d : ℤ)*(a*x+e*y+z)^2 + ((d : ℤ)*y-e*z)^2 + a*z^2 := by
    by_cases hz : z = 0
    · subst z
      by_cases hy : y = 0
      · subst y
        have hx : x ≠ 0 := by tauto
        simp only [mul_zero,add_zero,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
        exact mul_pos hd' (sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx))
      · have hpos := sq_pos_of_ne_zero (mul_ne_zero hd'.ne' hy)
        have hnon := mul_nonneg hd'.le (sq_nonneg (a*x+e*y))
        simp at ⊢
        linarith
    · have hpos := mul_pos ha (sq_pos_of_ne_zero hz)
      have hnon := mul_nonneg hd'.le (sq_nonneg (a*x+e*y+z))
      linarith [sq_nonneg ((d : ℤ)*y-e*z)]
  rw [← heval] at hpos
  by_contra! hv
  exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha.le hd'.le) hv)

theorem three_squares {n : ℕ} (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
    ∃ x y z : ℤ, (n : ℤ) = x^2 + y^2 + z^2 := by
  have h : ∃ D : ℕ, 0 < D ∧ 0 < (D : ℤ)*n-1 ∧ ∃ E : ℤ, (D : ℤ)*n-1 ∣ E^2 + D := by
    by_cases h' : n % 8 = 3
    · exact choose_d3 h'
    · exact choose_d12 (by omega)
  obtain ⟨D,hd,hB,E,he⟩ := h
  obtain ⟨F,hF⟩ := valid_of_root hd hB he
  exact Form.three_squares_of_valid hF

end ThreeSquaresDirichlet

/-! An integral rotation and its finite residue certificate. -/

namespace Erdos940Rotation

abbrev Vec (R : Type*) := R × R × R
abbrev Quat (R : Type*) := R × R × R × R

def vnorm {R : Type*} [CommRing R] (v : Vec R) : R :=
  v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2

def qnorm {R : Type*} [CommRing R] (q : Quat R) : R :=
  q.1 ^ 2 + vnorm q.2

def vmap {R S : Type*} (f : R → S) (v : Vec R) : Vec S := (f v.1, f v.2.1, f v.2.2)
def qmap {R S : Type*} (f : R → S) (q : Quat R) : Quat S := (f q.1, vmap f q.2)

def rotation {R : Type*} [CommRing R] (q : Quat R) (t : Vec R) : Vec R :=
  let (a,b,c,d) := q
  let (x,y,z) := t
  ((a^2+b^2-c^2-d^2)*x + 2*(b*c-a*d)*y + 2*(b*d+a*c)*z,
   2*(b*c+a*d)*x + (a^2-b^2+c^2-d^2)*y + 2*(c*d-a*b)*z,
   2*(b*d-a*c)*x + 2*(c*d+a*b)*y + (a^2-b^2-c^2+d^2)*z)

theorem rotation_norm {R : Type*} [CommRing R] (q : Quat R) (v : Vec R) :
    vnorm (rotation q v) = qnorm q ^ 2 * vnorm v := by
  rcases q with ⟨a,b,c,d⟩
  rcases v with ⟨x,y,z⟩
  simp only [rotation, qnorm, vnorm]
  ring

theorem rotation_scale {R : Type*} [CommRing R] (q : Quat R) (v : Vec R) (r : R) :
    rotation q (vmap (r * ·) v) = vmap (r * ·) (rotation q v) := by
  rcases q with ⟨a,b,c,d⟩
  rcases v with ⟨x,y,z⟩
  simp only [rotation, vmap, Prod.mk.injEq]
  constructor <;> [ring; constructor <;> ring]

def vp {R : Type*} (v : Vec R) (i : Fin 6) : Vec R :=
  let (x,y,z) := v
  match i.val with
  | 0 => (x,y,z) | 1 => (x,z,y) | 2 => (y,x,z) | 3 => (y,z,x) | 4 => (z,x,y) | _ => (z,y,x)

def qi {R : Type*} (x : R) (v : Vec R) (i : Fin 4) : Quat R :=
  let (a,b,c) := v
  match i.val with
  | 0 => (x,a,b,c) | 1 => (a,x,b,c) | 2 => (a,b,x,c) | _ => (a,b,c,x)

def vs {R : Type*} [Neg R] (v : Vec R) (b : Fin 8) : Vec R :=
  (if b.val % 2 = 0 then v.1 else -v.1,
   if b.val / 2 % 2 = 0 then v.2.1 else -v.2.1,
   if b.val / 4 = 0 then v.2.2 else -v.2.2)

def twist {R : Type*} [Neg R] (x : R) (v : Vec R) (i : Fin 4) (j : Fin 6) (b : Fin 8) : Quat R :=
  let q := qi x (vp v j) i
  (q.1, vs q.2 b)

theorem vp_norm {R : Type*} [CommRing R] (v : Vec R) (i : Fin 6) : vnorm (vp v i) = vnorm v := by
  rcases v with ⟨a,b,c⟩
  fin_cases i <;> simp [vp,vnorm] <;> ring

theorem qi_norm {R : Type*} [CommRing R] (x : R) (v : Vec R) (i : Fin 4) :
    qnorm (qi x v i) = x^2 + vnorm v := by
  rcases v with ⟨a,b,c⟩
  fin_cases i <;> simp [qi,qnorm,vnorm] <;> ring

theorem vs_norm {R : Type*} [CommRing R] (v : Vec R) (b : Fin 8) : vnorm (vs v b) = vnorm v := by
  simp only [vs,vnorm,apply_ite (· ^ (2 : ℕ)),neg_sq,ite_self]

theorem twist_norm {R : Type*} [CommRing R] (x : R) (v : Vec R) (i : Fin 4) (j : Fin 6) (b : Fin 8) :
    qnorm (twist x v i j b) = x^2 + vnorm v := by
  have hx : qnorm (twist x v i j b) = qnorm (qi x (vp v j) i) := by
    simp only [twist,qnorm,vs_norm]
  rw [hx,qi_norm,vp_norm]

theorem vp_map {R S : Type*} (f : R → S) (v : Vec R) (i : Fin 6) :
    vmap f (vp v i) = vp (vmap f v) i := by
  rcases v with ⟨a,b,c⟩
  fin_cases i <;> rfl

theorem qi_map {R S : Type*} (f : R → S) (x : R) (v : Vec R) (i : Fin 4) :
    qmap f (qi x v i) = qi (f x) (vmap f v) i := by
  rcases v with ⟨a,b,c⟩
  fin_cases i <;> rfl

theorem vs_map {R S : Type*} [Neg R] [Neg S] (f : R → S) (hf : ∀ a, f (-a) = -f a)
    (v : Vec R) (b : Fin 8) : vmap f (vs v b) = vs (vmap f v) b := by
  simp only [vs,vmap,apply_ite f,hf]

theorem twist_map {R S : Type*} [Neg R] [Neg S] (f : R → S) (hf : ∀ a, f (-a) = -f a)
    (x : R) (v : Vec R) (i : Fin 4) (j : Fin 6) (b : Fin 8) :
    qmap f (twist x v i j b) = twist (f x) (vmap f v) i j b := by
  unfold twist
  rw [← vp_map, ← qi_map]
  rcases qi x (vp v j) i with ⟨w,a⟩
  simp [qmap,vs_map f hf]

theorem rotation_cast {m : ℕ} (q : Quat ℤ) (v : Vec ℤ) :
    vmap (Int.cast : ℤ → ZMod m) (rotation q v) =
      rotation (qmap (Int.cast : ℤ → ZMod m) q) (vmap (Int.cast : ℤ → ZMod m) v) := by
  rcases q with ⟨a,b,c,d⟩
  rcases v with ⟨x,y,z⟩
  simp [rotation,qmap,vmap]

/-- Representatives for norms divisible by five, with no coordinate zero modulo 25,
    up to permutation, signs and scalar multiplication. -/
def key (i : Fin 7) : Vec (ZMod 25) :=
  match i.val with
  | 0 => (5,1,2) | 1 => (5,1,7) | 2 => (5,1,12) | 3 => (5,1,17) | 4 => (5,1,22)
  | 5 => (5,5,5) | _ => (5,5,10)

def dist (x : ZMod 25) : ℕ := min x.val (25 - x.val)

def vdist (v : Vec (ZMod 25)) : Vec ℕ := vmap dist v

def orientCheck (a b c : Fin 13) : Bool :=
  (List.finRange 7).any fun i => (List.finRange 13).any fun r =>
    r.val % 5 != 0 && (List.finRange 6).any fun j =>
      decide (vdist (vmap ((r.val : ZMod 25) * ·) (key i)) = vp (a.val,b.val,c.val) j)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem orient_complete (a b c : Fin 13) (ha : 0 < a.val) (hab : a ≤ b) (hbc : b ≤ c)
    (h : (a.val^2 + b.val^2 + c.val^2) % 5 = 0) : orientCheck a b c = true := by
  revert b c ha
  fin_cases a <;> decide +kernel

/-- A prescribed quaternion coordinate, indexed by the vector class and the quaternion norm.
    Columns are the residues prime to five, in increasing order. -/
def chosen (i : Fin 7) (p : Fin 25) : ℕ :=
  let j := (p.val / 5) * 4 + p.val % 5 - 1
  match i.val with
  | 0 | 4 => [2,2,2,4,3,1,1,1,1,4,1,2,1,1,2,1,1,1,1,1][j]!
  | 1 => [2,2,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1][j]!
  | 2 => [2,2,6,3,1,3,3,1,1,1,1,5,3,2,1,1,2,1,1,1][j]!
  | 3 => [2,2,1,3,1,1,1,4,7,1,1,1,1,3,5,1,2,1,2,1][j]!
  | _ => [4,2,1,3,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2][j]!

theorem chosen_le (i : Fin 7) (p : Fin 25) : chosen i p ≤ 12 := by
  revert p
  fin_cases i <;> decide +kernel

def zeroCoord {R : Type*} [Zero R] (v : Vec R) : Prop := v.1 = 0 ∨ v.2.1 = 0 ∨ v.2.2 = 0

def goodCheck (d : ℕ) (w : Vec (ZMod 25)) (v : Vec (ZMod 25)) : Bool :=
  (List.finRange 4).any fun i => (List.finRange 6).any fun j => (List.finRange 8).any fun b =>
    let u := rotation (twist (d : ZMod 25) w i j b) v
    u.1 == 0 || u.2.1 == 0 || u.2.2 == 0

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem good_complete (k : Fin 7) (p : Fin 25) (a b c : Fin 13) (hp : p.val % 5 ≠ 0)
    (hab : a ≤ b) (hbc : b ≤ c)
    (hn : ((chosen k p)^2 + a.val^2 + b.val^2 + c.val^2) % 25 = p.val) :
    goodCheck (chosen k p) (a.val,b.val,c.val) (key k) = true := by
  revert a b c
  fin_cases k <;> fin_cases p <;> decide +kernel

end Erdos940Rotation

/-! From the finite certificate to rotations of integral vectors. -/

namespace Erdos940Rotation

abbrev res (v : Vec ℤ) := vmap (Int.cast : ℤ → ZMod 25) v
abbrev natRes (v : Vec ℕ) := vmap (Nat.cast : ℕ → ZMod 25) v

theorem dist_le (x : ZMod 25) : dist x < 13 := by
  revert x
  decide +kernel

theorem dist_sign (x : ZMod 25) : x = (dist x : ZMod 25) ∨ -x = (dist x : ZMod 25) := by
  revert x
  decide +kernel

theorem sorted3 (v : Vec ℕ) : ∃ j : Fin 6,
    (vp v j).1 ≤ (vp v j).2.1 ∧ (vp v j).2.1 ≤ (vp v j).2.2 := by
  rcases v with ⟨a,b,c⟩
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · exact ⟨0,hab,hbc⟩
    by_cases hac : a ≤ c
    · exact ⟨1,hac,by change c ≤ b; omega⟩
    · exact ⟨4,by change c ≤ a; omega,hab⟩
  · by_cases hac : a ≤ c
    · exact ⟨2,by change b ≤ a; omega,hac⟩
    by_cases hbc : b ≤ c
    · exact ⟨3,hbc,by change c ≤ a; omega⟩
    · exact ⟨5,by change c ≤ b; omega,by change b ≤ a; omega⟩

private theorem lift_dist (x : ℤ) : ∃ y : ℤ, y^2 = x^2 ∧
    (y : ZMod 25) = (dist (x : ZMod 25) : ZMod 25) := by
  rcases dist_sign (x : ZMod 25) with h | h
  · exact ⟨x,rfl,h⟩
  · exact ⟨-x,neg_sq _,by simpa only [Int.cast_neg] using h⟩

theorem sorted_residues (v : Vec ℤ) : ∃ (w : Vec ℤ) (a b c : Fin 13),
    vnorm w = vnorm v ∧ a ≤ b ∧ b ≤ c ∧ res w = natRes (a.val,b.val,c.val) := by
  rcases v with ⟨x,y,z⟩
  obtain ⟨x',hx,hxc⟩ := lift_dist x
  obtain ⟨y',hy,hyc⟩ := lift_dist y
  obtain ⟨z',hz,hzc⟩ := lift_dist z
  let w : Vec ℤ := (x',y',z')
  let t : Vec ℕ := (dist (x : ZMod 25), dist (y : ZMod 25), dist (z : ZMod 25))
  have hvt : res w = natRes t := by simp [w,t,vmap,hxc,hyc,hzc]
  have hvn : vnorm w = vnorm (x,y,z) := by simp [w,vnorm,hx,hy,hz]
  obtain ⟨j, hab, hbc⟩ := sorted3 t
  let t' := vp t j
  have hh : t'.1 < 13 ∧ t'.2.1 < 13 ∧ t'.2.2 < 13 := by
    fin_cases j <;> simp [t', t, vp, dist_le]
  refine ⟨vp w j,⟨t'.1,hh.1⟩,⟨t'.2.1,hh.2.1⟩,⟨t'.2.2,hh.2.2⟩,?_,hab,hbc,?_⟩
  · rw [vp_norm,hvn]
  · simp only [vp_map,hvt]
    rw [← vp_map]

private theorem align_dist (x : ℤ) (y : ZMod 25) (h : (x : ZMod 25) = (dist y : ZMod 25)) :
    ∃ t : ℤ, t^2 = x^2 ∧ (t : ZMod 25) = y := by
  rcases dist_sign y with hy | hy
  · exact ⟨x,rfl,h.trans hy.symm⟩
  · refine ⟨-x,neg_sq _,?_⟩
    rw [Int.cast_neg,h,← hy,neg_neg]

theorem align_vector (w : Vec ℤ) (t : Vec (ZMod 25)) (h : res w = natRes (vdist t)) :
    ∃ w' : Vec ℤ, vnorm w' = vnorm w ∧ res w' = t := by
  rcases w with ⟨x,y,z⟩
  rcases t with ⟨a,b,c⟩
  simp only [vmap, vdist, Prod.mk.injEq] at h
  obtain ⟨x', hx, hx'⟩ := align_dist x a h.1
  obtain ⟨y', hy, hy'⟩ := align_dist y b h.2.1
  obtain ⟨z', hz, hz'⟩ := align_dist z c h.2.2
  exact ⟨(x',y',z'),by simp [vnorm,hx,hy,hz],by simp [vmap,hx',hy',hz']⟩

theorem vnorm_cast {m : ℕ} (w : Vec ℤ) : ((vnorm w : ℤ) : ZMod m) =
    vnorm (vmap (Int.cast : ℤ → ZMod m) w) := by
  rcases w with ⟨x,y,z⟩
  simp [vnorm,vmap]

theorem vnorm_natCast {m : ℕ} (a b c : ℕ) : ((a^2+b^2+c^2 : ℕ) : ZMod m) =
    vnorm (vmap (Nat.cast : ℕ → ZMod m) (a,b,c)) := by
  simp [vnorm,vmap]

theorem orient_exists {s : ℕ} {w : Vec ℤ} (hw : vnorm w = 5*(s : ℤ))
    {a b c : Fin 13} (ha : 0 < a.val) (hab : a ≤ b) (hbc : b ≤ c)
    (hr : res w = natRes (a.val,b.val,c.val)) :
    ∃ (w' : Vec ℤ) (k : Fin 7) (r : ZMod 25),
      vnorm w' = vnorm w ∧ res w' = vmap (r * ·) (key k) := by
  have hcast : (((a.val^2+b.val^2+c.val^2 : ℕ) : ZMod 25)) = ((5*s : ℕ) : ZMod 25) := by
    calc
      _ = vnorm (natRes (a.val,b.val,c.val)) := vnorm_natCast _ _ _
      _ = vnorm (res w) := congrArg vnorm hr.symm
      _ = ((vnorm w : ℤ) : ZMod 25) := (vnorm_cast w).symm
      _ = _ := by rw [hw]; push_cast; rfl
  have h5 := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcast).of_dvd (by decide : 5 ∣ 25)
  change (a.val^2+b.val^2+c.val^2)%5 = (5*s)%5 at h5
  rw [Nat.mul_mod_right] at h5
  have ht := orient_complete a b c ha hab hbc h5
  simp only [orientCheck,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
    decide_eq_true_eq] at ht
  obtain ⟨k,r,_,j,hj⟩ := ht
  let target := vmap ((r.val : ZMod 25) * ·) (key k)
  have hvp : res (vp w j) = natRes (vdist target) := by
    change vdist target = vp (a.val,b.val,c.val) j at hj
    rw [hj]
    exact (vp_map (Int.cast : ℤ → ZMod 25) w j).trans
      ((congrArg (fun w => vp w j) hr).trans (vp_map (Nat.cast : ℕ → ZMod 25) _ j).symm)
  obtain ⟨w',hw',hw'c⟩ := align_vector (vp w j) target hvp
  exact ⟨w',k,r.val,hw'.trans (vp_norm w j),hw'c⟩

theorem lift_exponent {d p : ℕ} (hd : d ≤ 12) (hp : p % 2 = 1) (hlarge : 7569 < p) :
    ∃ D : ℕ, D^2 ≤ p ∧ D ≡ d [MOD 25] ∧ (p-D^2)%4 ≠ 0 ∧ (p-D^2)%8 ≠ 7 := by
  let k := if p%8 = 7 then (1+d)%2 else (4-d%4)%4
  let D := d + 25*k
  have hk : k ≤ 3 := by dsimp [k]; split <;> omega
  have hD : D ≤ 87 := by dsimp [D]; omega
  have hD2 : D^2 ≤ p := le_trans (Nat.pow_le_pow_left hD 2) (by norm_num; omega)
  have hsum := Nat.sub_add_cancel hD2
  have hre : (((p-D^2)%8)+(D^2%8))%8 = p%8 := by rw [← Nat.add_mod, hsum]
  refine ⟨D,hD2,by show D%25=d%25; dsimp [D]; omega,?_⟩
  by_cases hp7 : p%8 = 7
  · have hDodd : D%2 = 1 := by dsimp [D,k]; simp [hp7]; omega
    have hDs : D^2%8 = 1 := by
      rw [Nat.pow_mod]
      have h : D%8 = 1 ∨ D%8 = 3 ∨ D%8 = 5 ∨ D%8 = 7 := by omega
      rcases h with h | h | h | h <;> norm_num [h]
    rw [hDs, hp7] at hre
    omega
  · have hD4 : D%4 = 0 := by dsimp [D,k]; simp [hp7]; omega
    have hDs : D^2%8 = 0 := by
      rw [Nat.pow_mod]
      have h : D%8 = 0 ∨ D%8 = 4 := by omega
      rcases h with h | h <;> norm_num [h]
    rw [hDs, add_zero, Nat.mod_mod] at hre
    omega

theorem zero_scaled (v : Vec (ZMod 25)) (r : ZMod 25) (h : zeroCoord v) :
    zeroCoord (vmap (r * ·) v) := by
  rcases h with h | h | h
  · exact Or.inl (by simp [vmap,h])
  · exact Or.inr (Or.inl (by simp [vmap,h]))
  · exact Or.inr (Or.inr (by simp [vmap,h]))

theorem rotated_vector
    (three : ∀ n : ℕ, n%4 ≠ 0 → n%8 ≠ 7 → ∃ x y z : ℤ, (n : ℤ) = x^2+y^2+z^2)
    {s p : ℕ} (hp : p%2 = 1) (hp5 : p%5 ≠ 0) (hlarge : 7569 < p)
    (v : Vec ℤ) (hv : vnorm v = 5*(s : ℤ)) :
    ∃ w : Vec ℤ, vnorm w = 5*((s*p^2 : ℕ) : ℤ) ∧ zeroCoord (res w) := by
  obtain ⟨u,a,b,c,hu,hab,hbc,hur⟩ := sorted_residues v
  rw [hv] at hu
  by_cases hz : zeroCoord (res u)
  · let w := vmap ((p : ℤ) * ·) u
    refine ⟨w,?_,?_⟩
    · calc
        vnorm w = (p : ℤ)^2 * vnorm u := by simp only [vnorm,vmap,w]; ring
        _ = _ := by rw [hu]; push_cast; ring
    · have hr : res w = vmap ((p : ZMod 25) * ·) (res u) := by
        simp [w,vmap]
      rw [hr]
      exact zero_scaled _ _ hz
  have ha : 0 < a.val := by
    by_contra! hn
    have hae : a.val = 0 := by omega
    apply hz
    exact Or.inl (by simp [hur,vmap,hae])
  obtain ⟨u',i,r,hu',hu'r⟩ := orient_exists hu ha hab hbc hur
  let p' : Fin 25 := ⟨p%25, Nat.mod_lt _ (by decide)⟩
  let d := chosen i p'
  have hd : d ≤ 12 := chosen_le i p'
  obtain ⟨D,hD,hD25,hrem4,hrem8⟩ := lift_exponent hd hp hlarge
  obtain ⟨x,y,z,hxyz⟩ := three (p-D^2) hrem4 hrem8
  obtain ⟨W,a',b',c',hW,hab',hbc',hWr⟩ := sorted_residues (x,y,z)
  have hWn : vnorm W = ((p-D^2 : ℕ) : ℤ) := hW.trans hxyz.symm
  have hpc : (d : ZMod 25) = (D : ZMod 25) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hD25.symm
  have hqn : (D : ℤ)^2 + vnorm W = p := by rw [hWn]; push_cast [Nat.cast_sub hD]; ring
  have hmod : (d^2+a'.val^2+b'.val^2+c'.val^2)%25 = p'.val := by
    change _ = p%25
    apply (ZMod.natCast_eq_natCast_iff' _ _ 25).mp
    simp only [Nat.cast_add, Nat.cast_pow]
    rw [hpc]
    have h : ((vnorm W : ℤ) : ZMod 25) = vnorm (natRes (a'.val,b'.val,c'.val)) :=
      (vnorm_cast W).trans (congrArg vnorm hWr)
    have hh := congrArg (fun n : ℤ => (n : ZMod 25)) hqn
    push_cast at hh
    change ((vnorm W : ℤ) : ZMod 25) = (a'.val : ZMod 25)^2 + (b'.val : ZMod 25)^2 +
      (c'.val : ZMod 25)^2 at h
    linear_combination hh - h
  have hpu : p'.val % 5 ≠ 0 := by dsimp [p']; omega
  have hgood := good_complete i p' a' b' c' hpu hab' hbc' hmod
  simp only [goodCheck,List.any_eq_true,List.mem_finRange,true_and,Bool.or_eq_true,beq_iff_eq] at hgood
  obtain ⟨j,k,e,he⟩ := hgood
  let q := twist (D : ℤ) W j k e
  let q' := twist (d : ZMod 25) (natRes (a'.val,b'.val,c'.val)) j k e
  have hz' : zeroCoord (rotation q' (key i)) := by
    simpa only [zeroCoord,or_assoc,q',d,natRes,vmap] using he
  have hqc : qmap (Int.cast : ℤ → ZMod 25) q = q' := by
    dsimp only [q,q']
    rw [twist_map (Int.cast : ℤ → ZMod 25) (fun x => Int.cast_neg x),Int.cast_natCast]
    change twist (D : ZMod 25) (res W) j k e = _
    rw [hWr,← hpc]
  refine ⟨rotation q u',?_,?_⟩
  · rw [rotation_norm,twist_norm,hqn,hu',hu]
    push_cast
    ring
  · have hcc : res (rotation q u') = rotation (qmap (Int.cast : ℤ → ZMod 25) q) (res u') :=
      rotation_cast q u'
    rw [hcc,hqc,hu'r,rotation_scale]
    exact zero_scaled _ _ hz'

end Erdos940Rotation

/-! Recover three powerful summands from the rotated vector. -/

namespace SquareFullTriples

open Erdos940Rotation

theorem representable_of_five_norm {n : ℕ} {x y z : ℤ}
    (hn : x^2+y^2+z^2 = 5*(n : ℤ)) (hz : (z : ZMod 25) = 0) : Representable n := by
  obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 25).mp hz
  have hnc := congrArg (fun a : ℤ => (a : ZMod 5)) hn
  rw [hw] at hnc
  push_cast at hnc
  have h0 : (x : ZMod 5)^2+(y : ZMod 5)^2 = 0 := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    have h25 : (25 : ZMod 5) = 0 := by decide
    simpa only [h25, h5, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using hnc
  have hm : ((x : ZMod 5)+2*(y : ZMod 5))*((x : ZMod 5)-2*(y : ZMod 5)) = 0 := by
    calc
      _ = (x : ZMod 5)^2-4*(y : ZMod 5)^2 := by ring
      _ = (x : ZMod 5)^2+(y : ZMod 5)^2 := by rw [show (4 : ZMod 5) = -1 by decide]; ring
      _ = 0 := h0
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hy : ∃ Y : ℤ, Y^2=y^2 ∧ ((x : ZMod 5)+2*(Y : ZMod 5))=0 := by
    rcases mul_eq_zero.mp hm with h | h
    · exact ⟨y,rfl,h⟩
    · exact ⟨-y,neg_sq _,by simpa only [Int.cast_neg,mul_neg,← sub_eq_add_neg] using h⟩
  obtain ⟨Y,hY,hYc⟩ := hy
  have hAdiv : (5 : ℤ) ∣ x+2*Y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (x+2*Y) 5).mp
    push_cast
    exact hYc
  obtain ⟨a,ha⟩ := hAdiv
  let b := 2*a-Y
  have hb : 2*x-Y=5*b := by dsimp [b]; linarith only [ha]
  have heq : 25*(a^2+b^2)=5*(x^2+Y^2) := by
    calc
      _ = (5*a)^2+(5*b)^2 := by ring
      _ = _ := by rw [← ha,← hb]; ring
  have hn' : (n : ℤ) = a^2+b^2+125*w^2 := by
    rw [hw] at hn
    push_cast at hn
    nlinarith only [heq,hn,hY]
  exact representable_of_int_diagonal (Nat.Full.one_right 2) (Nat.Full.one_right 2)
    (full_pow (x := 5) (k := 3) (by decide)) (by simpa using hn')

theorem representable_of_zero_coord {n : ℕ} {v : Vec ℤ} (hv : vnorm v = 5*(n : ℤ))
    (hz : zeroCoord (res v)) : Representable n := by
  rcases v with ⟨x,y,z⟩
  change x^2+y^2+z^2 = 5*(n : ℤ) at hv
  rcases hz with hx | hy | hz
  · exact representable_of_five_norm (x := y) (y := z) (by linarith only [hv]) hx
  · exact representable_of_five_norm (x := x) (y := z) (by linarith only [hv]) hy
  · exact representable_of_five_norm hv hz

end SquareFullTriples

namespace Erdos1107SquareMultiples

open SquareFullTriples Erdos940Rotation
open OMA.R_Erdos1107_erdos_1107_R1_H1_R1

/-- A square-full coefficient turns a sum of three squares into a suitable list. -/
private theorem scaled_three_squares {c n : ℕ} (hc : Nat.Full 2 c)
    (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) : Representable (c * n) := by
  obtain ⟨x, y, z, h⟩ := ThreeSquaresDirichlet.three_squares h4 h8
  apply representable_of_int_diagonal (x := x) (y := y) (z := z) hc hc hc
  rw [Nat.cast_mul, h]
  ring

private theorem strip_factors {t : ℕ} (h4 : ¬ 4 ∣ t) (h25 : ¬ 25 ∣ t) :
    ∃ d m : ℕ, t = d * m ∧ d ≤ 10 ∧ m % 2 = 1 ∧ m % 5 ≠ 0 := by
  obtain ⟨a, u, ha, hsmall, hodd⟩ :
      ∃ a u : ℕ, t = a * u ∧ a ≤ 2 ∧ u % 2 = 1 := by
    by_cases ht : 2 ∣ t
    · obtain ⟨u, rfl⟩ := ht
      exact ⟨2, u, rfl, le_rfl, by omega⟩
    · exact ⟨1, t, (one_mul t).symm, by decide, by omega⟩
  have hu : ¬ 25 ∣ u := by
    rw [ha] at h25
    exact fun h => h25 (dvd_mul_of_dvd_right h a)
  by_cases h5 : 5 ∣ u
  · obtain ⟨m, rfl⟩ := h5
    exact ⟨a * 5, m, ha.trans (mul_assoc a 5 m).symm, by omega, by omega, by omega⟩
  · exact ⟨a, u, ha, by omega, hodd, fun h => h5 (Nat.dvd_of_mod_eq_zero h)⟩

theorem large_square_multiple {s t : ℕ} (hs : Squarefree s) (ht : 75700 ≤ t) :
    Erdos1107.SumOfRPowerful 2 (t ^ 2 * s) := by
  by_cases h7 : s % 8 = 7
  · by_cases h4 : 4 ∣ t
    · obtain ⟨d, rfl⟩ := h4
      rw [show (4 * d) ^ 2 * s = d ^ 2 * (2 ^ 3 * (2 * s)) by ring]
      exact scale_sum d _ (scaled_three_squares (full_pow (k := 3) (by decide)) (by omega) (by omega))
    by_cases h25 : 25 ∣ t
    · obtain ⟨d, rfl⟩ := h25
      rw [show (25 * d) ^ 2 * s = d ^ 2 * (5 ^ 3 * (5 * s)) by ring]
      exact scale_sum d _ (scaled_three_squares (full_pow (k := 3) (by decide)) (by omega) (by omega))
    obtain ⟨d, m, hdm, hd, hodd, h5⟩ := strip_factors h4 h25
    have hm : 7569 < m := by
      have := Nat.mul_le_mul_right m hd
      omega
    obtain ⟨x, y, z, hxyz⟩ := ThreeSquaresDirichlet.three_squares (n := 5 * s)
      (by omega) (by omega)
    have hv : vnorm (x, y, z) = 5 * (s : ℤ) := by
      simpa only [vnorm, Nat.cast_mul, Nat.cast_ofNat] using hxyz.symm
    obtain ⟨v, hn, hz⟩ := rotated_vector (fun _ => ThreeSquaresDirichlet.three_squares)
      hodd h5 hm (x, y, z) hv
    rw [hdm, show (d * m) ^ 2 * s = d ^ 2 * (s * m ^ 2) by ring]
    exact scale_sum d _ (representable_of_zero_coord hn hz)
  · have h4 : s % 4 ≠ 0 := fun h =>
      (Nat.squarefree_iff_prime_squarefree.mp hs) 2 Nat.prime_two (Nat.dvd_of_mod_eq_zero h)
    apply scale_sum
    simpa using scaled_three_squares (Nat.Full.one_right 2) h4 h7

end Erdos1107SquareMultiples

theorem OMA.solution : OMA.R_Erdos1107_erdos_1107_R1_H1_R1.H2 := by
  intro s _ hs _
  exact Filter.eventually_atTop.mpr ⟨75700, fun _ ht =>
    Erdos1107SquareMultiples.large_square_multiple hs ht⟩
