import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R2_H2_R1

/-!
# Two and three fractional coefficients

We exclude normalized nonnegative factors of a binary polynomial when
one factor has three coefficients outside {0,1} and the other has at most two.
The argument allows arbitrarily many integer coefficients and arbitrary degrees.

For the two-by-three case the six sums of fractional exponents form one
of five collision patterns. The extreme coefficients of the product restrict
the five fractional values to twelve one-parameter families up to reversal.
On each family, explicit polynomial identities eliminate all but one cubic
possibility. Comparing rational coefficients in the cubic number field
gives an impossible coefficient in the square of a binomial.
-/

/- A factor with one fractional coefficient excludes three fractional coefficients
in its partner, once the complementary end coefficients have been identified. -/

open Finset Polynomial
open scoped Polynomial

namespace Collision

theorem disjoint_positive_at_unit {P Q : ℝ[X]} {k : ℕ} (hk : 0 < k)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i)
    (hbin : ∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1)
    (qpos : 0 < Q.coeff k) : P.coeff k ≠ 1 := by
  intro pone
  let f (v : ℕ × ℕ) := P.coeff v.1 * Q.coeff v.2
  have sub : ({(0,k),(k,0)} : Finset (ℕ × ℕ)) ⊆ antidiagonal k := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  have le := sum_le_sum_of_subset_of_nonneg (f := f) sub
    (fun i _ _ => mul_nonneg (pn i.1) (qn i.2))
  change (∑ i ∈ ({(0,k),(k,0)} : Finset (ℕ × ℕ)), f i) ≤ _ at le
  have ne : (0,k) ≠ (k,0) := by intro eq; exact (Nat.ne_of_gt hk) (congrArg Prod.fst eq).symm
  simp only [Finset.sum_insert (by simpa using ne : (0,k) ∉ ({(k,0)} : Finset (ℕ × ℕ))),
    Finset.sum_singleton, f, p0, q0, pone, one_mul, mul_one] at le
  have eq : (∑ x ∈ antidiagonal k, f x) = (P*Q).coeff k := (coeff_mul P Q k).symm
  rw [eq] at le
  rcases hbin k with hz | ho <;> linarith

theorem one_three_impossible {P Q : ℝ[X]} {r k t : ℕ} (rk : r < k) (kt : k < t)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i)
    (pbits : ∀ i, i ≠ r → P.coeff i = 0 ∨ P.coeff i = 1)
    (qbits : ∀ j, j ≠ r → j ≠ k → j ≠ t → Q.coeff j = 0 ∨ Q.coeff j = 1)
    (pr : 0 < P.coeff r) (pr' : P.coeff r < 1)
    (bk : 0 < Q.coeff k) (bk' : Q.coeff k < 1) (qt : Q.coeff t = 1 - P.coeff r)
    (hbin : ∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1) : False := by
  classical
  let S := antidiagonal (r+k)
  let E := S.erase (r,k)
  let f (x : ℕ × ℕ) := P.coeff x.1 * Q.coeff x.2
  have mark : (r,k) ∈ S := mem_antidiagonal.mpr rfl
  have eq : (∑ x ∈ E, f x) + P.coeff r * Q.coeff k = (P*Q).coeff (r+k) :=
    (sum_erase_add S f mark).trans (coeff_mul P Q _).symm
  have pos := mul_pos pr bk
  have nn : 0 ≤ ∑ x ∈ E, f x := sum_nonneg fun x _ => mul_nonneg (pn _) (qn _)
  have one : (P*Q).coeff (r+k) = 1 := by
    rcases hbin (r+k) with h | h <;> linarith
  have nz (x : ℕ × ℕ) (hx : x ∈ E) (hn : f x ≠ 0) :
      x.2 = t ∧ f x = Q.coeff t := by
    obtain ⟨ne, hs⟩ := mem_erase.mp hx
    have pair : x.1 + x.2 = r+k := mem_antidiagonal.mp hs
    have xr : x.1 ≠ r := by intro e; exact ne (Prod.ext e (by omega))
    have xk : x.2 ≠ k := by intro e; exact ne (Prod.ext (by omega) e)
    have punit : P.coeff x.1 = 1 := (pbits _ xr).resolve_left (fun e => hn (by simp [f,e]))
    have yr : x.2 ≠ r := by
      intro e
      have xeq : x.1 = k := by omega
      rw [xeq] at punit
      exact disjoint_positive_at_unit (by omega : 0 < k) p0 q0 pn qn hbin bk punit
    have le : f x ≤ ∑ j ∈ E, f j :=
      single_le_sum (fun y _ => mul_nonneg (pn y.1) (qn y.2)) hx
    have small : f x < 1 := by linarith
    have yterm : x.2 = t := by
      by_contra yt
      rcases qbits _ yr xk yt with e | e
      · exact hn (by simp [f,e])
      · simpa [f,punit,e] using small
    exact ⟨yterm,by simp [f,punit,yterm]⟩
  by_cases existsTerm : ∃ x ∈ E, f x ≠ 0
  · obtain ⟨x,hx,hn⟩ := existsTerm
    have sum := sum_eq_single_of_mem x hx (f := f) (by
      intro y hy ne
      by_contra hypos
      have xt := (nz x hx hn).1
      have yt := (nz y hy hypos).1
      have xx : x.1 + x.2 = r+k := mem_antidiagonal.mp (mem_erase.mp hx).2
      have yy : y.1 + y.2 = r+k := mem_antidiagonal.mp (mem_erase.mp hy).2
      exact ne (Prod.ext (by omega) (by omega)))
    rw [sum, (nz x hx hn).2, qt, one] at eq
    nlinarith [mul_pos pr (sub_pos.mpr bk')]
  · have z : (∑ x ∈ E, f x) = 0 := sum_eq_zero (fun x hx => by
      by_contra h
      exact existsTerm ⟨x,hx,h⟩)
    rw [z, one] at eq
    nlinarith [mul_lt_mul_of_pos_left bk' pr]

end Collision

/- Positive fractional pairs force each convolution coefficient to split into their
products and two subsets of the remaining individual fractional coefficients. -/

open Polynomial Finset
open scoped Polynomial

namespace CollisionFiber

private lemma digit {P : ℝ[X]} (h : Mathoverflow339137.IsZeroOne P) (i : ℕ) :
    P.coeff i = 0 ∨ P.coeff i = 1 := by
  by_cases hz : P.coeff i = 0
  · exact Or.inl hz
  · exact Or.inr (Finset.mem_singleton.mp (h (coeff_mem_coeffs hz)))

/-- A unit-unit pair excludes any other positive pair at the same convolution degree. -/
lemma unique_of_units {P Q : ℝ[X]} (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i)
    (prod : Mathoverflow339137.IsZeroOne (P*Q)) {i j a b : ℕ} (hi : P.coeff i = 1)
    (hj : Q.coeff j = 1) (ha : P.coeff a ≠ 0) (hb : Q.coeff b ≠ 0) (he : a+b=i+j) : a=i := by
  by_contra ne
  let s := antidiagonal (i+j)
  let f := fun t : ℕ × ℕ => P.coeff t.1 * Q.coeff t.2
  have hij : (i,j) ∈ s := mem_antidiagonal.mpr rfl
  have hab : (a,b) ∈ s.erase (i,j) :=
    mem_erase.mpr ⟨fun h => ne (congrArg Prod.fst h), mem_antidiagonal.mpr he⟩
  have pos : 0 < f (a,b) := mul_pos (lt_of_le_of_ne (pn _) ha.symm) (lt_of_le_of_ne (qn _) hb.symm)
  have le := single_le_sum (f := f) (fun t _ => mul_nonneg (pn _) (qn _)) hab
  have unit : f (i,j) = 1 := by simp [f,hi,hj]
  have split := sum_erase_add s f hij
  have eq : (∑ x ∈ s, f x) = (P*Q).coeff (i+j) := (coeff_mul ..).symm
  rcases digit prod (i+j) with z | z <;> linarith

/-- With unit constants, a positive coefficient at a positive exponent on the right
forbids a unit coefficient at the same exponent on the left. -/
lemma forbid_lower_unit {P Q : ℝ[X]} (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i) (prod : Mathoverflow339137.IsZeroOne (P*Q))
    {k : ℕ} (hk : 0 < k) (pos : Q.coeff k ≠ 0) : P.coeff k ≠ 1 := by
  intro unit
  have h := unique_of_units pn qn prod unit q0 (show P.coeff 0 ≠ 0 by simp [p0]) pos
    (show 0+k=k+0 by omega)
  omega

/-- Reflected version of the lower-end exclusion, with both degree shifts written explicitly. -/
lemma forbid_upper_unit {P Q : ℝ[X]} (pm : P.Monic) (qm : Q.Monic)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i) (prod : Mathoverflow339137.IsZeroOne (P*Q))
    {u v : ℕ} (lt : u < P.natDegree) (offset : P.natDegree+v=u+Q.natDegree) (pos : Q.coeff v ≠ 0) :
    P.coeff u ≠ 1 := by
  intro unit
  have h := unique_of_units pn qn prod unit qm.coeff_natDegree
    (show P.coeff P.natDegree ≠ 0 by simp [pm.coeff_natDegree]) pos offset
  omega

/-- If (r,k) is a mandatory pair, the right coefficient at the common lower
endpoint r cannot also contribute alone when k is positive. -/
lemma exclude_lower_singleton {P Q : ℝ[X]} {R : Finset ℕ} {n r k : ℕ}
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i) (prod : Mathoverflow339137.IsZeroOne (P*Q))
    (selected : ∀ j ∈ R, P.coeff (n-j) = 1) (sum : r+k=n) (hk : 0 < k)
    (pos : Q.coeff k ≠ 0) : r ∉ R := by
  intro h
  have unit := selected r h
  rw [show n-r=k by omega] at unit
  exact forbid_lower_unit p0 q0 pn qn prod hk pos unit

/-- If the last fractional indices s,t have equal distance from their respective
degrees, a pair (s,k) with k<t excludes the right singleton at t. -/
lemma exclude_upper_singleton {P Q : ℝ[X]} {R : Finset ℕ} {n s t k : ℕ}
    (pm : P.Monic) (qm : Q.Monic) (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i)
    (prod : Mathoverflow339137.IsZeroOne (P*Q)) (selected : ∀ j ∈ R, j ≤ n ∧ P.coeff (n-j) = 1)
    (sdeg : s ≤ P.natDegree) (tdeg : t ≤ Q.natDegree) (mirror : P.natDegree-s = Q.natDegree-t)
    (sum : s+k=n) (hk : k<t) (pos : Q.coeff k ≠ 0) : t ∉ R := by
  intro h
  obtain ⟨tle,unit⟩ := selected t h
  exact forbid_upper_unit pm qm pn qn prod (u:=n-t) (v:=k) (by omega) (by omega) pos unit

/-- At degree n, the nonbinary-nonbinary fiber M is mandatory. Every remaining
nonzero contribution is a single nonbinary coefficient, and its complementary
index is occupied by a unit, hence cannot occur in M. -/
lemma decompose {P Q : ℝ[X]} {A B : Finset ℕ} {n : ℕ}
    (hA : ∀ i, i ∈ A ↔ P.coeff i ≠ 0 ∧ P.coeff i ≠ 1)
    (hB : ∀ i, i ∈ B ↔ Q.coeff i ≠ 0 ∧ Q.coeff i ≠ 1)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i)
    (prod : Mathoverflow339137.IsZeroOne (P*Q))
    (hit : ∃ a ∈ A, ∃ b ∈ B, a+b=n) :
    ∃ L ⊆ A, ∃ R ⊆ B,
      (∀ i ∈ L, i ≤ n ∧ Q.coeff (n-i) = 1 ∧ n-i ∉ B) ∧
      (∀ j ∈ R, j ≤ n ∧ P.coeff (n-j) = 1 ∧ n-j ∉ A) ∧
      (∑ z ∈ (A ×ˢ B).filter (fun z => z.1+z.2=n), P.coeff z.1 * Q.coeff z.2) +
        (∑ i ∈ L, P.coeff i) + (∑ j ∈ R, Q.coeff j) = 1 := by
  classical
  obtain ⟨a, ha, b, hb, he⟩ := hit
  have fa := (hA a).mp ha
  have fb := (hB b).mp hb
  let D := antidiagonal n
  let f := fun z : ℕ × ℕ => P.coeff z.1 * Q.coeff z.2
  let M := D.filter (fun z => z.1 ∈ A ∧ z.2 ∈ B)
  let U := D.filter (fun z => z.1 ∈ A ∧ Q.coeff z.2 = 1)
  let V := D.filter (fun z => P.coeff z.1 = 1 ∧ z.2 ∈ B)
  have hD (z : ℕ × ℕ) (hz : z ∈ D) : z.1+z.2=n := mem_antidiagonal.mp hz
  have ab : (a,b) ∈ D := mem_antidiagonal.mpr he
  have pos : 0 < f (a,b) := mul_pos (lt_of_le_of_ne (pn _) fa.1.symm) (lt_of_le_of_ne (qn _) fb.1.symm)
  have lower := single_le_sum (f := f) (fun z _ => mul_nonneg (pn _) (qn _)) ab
  have digitOne : ∑ z ∈ D, f z = 1 := by
    have eq : (∑ z ∈ D, f z) = (P*Q).coeff n := (coeff_mul ..).symm
    rcases digit prod n with z | z <;> linarith
  have noUnit (z : ℕ × ℕ) (hz : z ∈ D) (p : P.coeff z.1=1) (q : Q.coeff z.2=1) : False := by
    have h := unique_of_units pn qn prod p q fa.1 fb.1 (he.trans (hD z hz).symm)
    exact fa.2 (by simpa only [h] using p)
  have split : (∑ z ∈ M, f z) + (∑ z ∈ U, P.coeff z.1) + (∑ z ∈ V, Q.coeff z.2) = 1 := by
    rw [← digitOne]
    change (∑ z ∈ D.filter _, f z) + (∑ z ∈ D.filter _, P.coeff z.1) +
      (∑ z ∈ D.filter _, Q.coeff z.2) = ∑ z ∈ D, f z
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro z hz
    by_cases i : z.1 ∈ A
    · obtain ⟨_, i1⟩ := (hA _).mp i
      by_cases j : z.2 ∈ B
      · obtain ⟨_, j1⟩ := (hB _).mp j
        simp [i,j,i1,j1,f]
      · have dj : Q.coeff z.2 = 0 ∨ Q.coeff z.2 = 1 := by have := hB z.2; tauto
        rcases dj with z0 | z1
        · simp [i,j,i1,z0,f]
        · simp [i,j,i1,z1,f]
    · have di : P.coeff z.1 = 0 ∨ P.coeff z.1 = 1 := by have := hA z.1; tauto
      rcases di with z0 | z1
      · simp [i,z0,f]
      · by_cases j : z.2 ∈ B
        · simp [i,j,z1,f]
        · have dj : Q.coeff z.2 = 0 ∨ Q.coeff z.2 = 1 := by have := hB z.2; tauto
          rcases dj with y0 | y1
          · simp [i,j,z1,y0,f]
          · exact (noUnit z hz z1 y1).elim
  have same : (A ×ˢ B).filter (fun z => z.1+z.2=n) = M := by
    ext z
    simp only [M,D,mem_filter,mem_product,Finset.HasAntidiagonal.mem_antidiagonal]
    tauto
  refine ⟨U.image Prod.fst, ?_, V.image Prod.snd, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hz).2.1
  · intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp hz).2.2
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨zd,_,unit⟩ := mem_filter.mp hz
    have h := hD z zd
    have eq : n-z.1=z.2 := by omega
    rw [eq]
    exact ⟨by omega, unit, fun hh => ((hB _).mp hh).2 unit⟩
  · intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    obtain ⟨zd,unit,_⟩ := mem_filter.mp hz
    have h := hD z zd
    have eq : n-z.2=z.1 := by omega
    rw [eq]
    exact ⟨by omega, unit, fun hh => ((hA _).mp hh).2 unit⟩
  · rw [same, sum_image, sum_image]
    · exact split
    · intro z hz w hw heq
      have sz := hD z (mem_filter.mp hz).1
      have sw := hD w (mem_filter.mp hw).1
      exact Prod.ext (by change z.1 = w.1; change z.2 = w.2 at heq; omega) heq
    · intro z hz w hw heq
      have sz := hD z (mem_filter.mp hz).1
      have sw := hD w (mem_filter.mp hw).1
      exact Prod.ext heq (by change z.2 = w.2; change z.1 = w.1 at heq; omega)

/-- Write a chosen subset as independent zero-one choices over the fixed ambient index set. -/
lemma subset_sum_choices {A L : Finset ℕ} (sub : L ⊆ A) (f : ℕ → ℝ) :
    (∑ i ∈ L, f i) = ∑ i ∈ A, if i ∈ L then f i else 0 := by
  rw [← sum_filter]
  have eq : A.filter (· ∈ L) = L := by
    ext i
    exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨sub h,h⟩⟩
  rw [eq]

end CollisionFiber

namespace FourTermsModel


def exceptionalRoot (x : ℝ) := x^3-x^2+2*x-1

def fiber0_0 (a c b : ℝ) := (a*(1-a) - 1) * (a*(1-a) + (1-c) - 1) * (a*(1-a) + b - 1) * (a*(1-a) + b + (1-c) - 1) * (a*(1-a) + c - 1) * (a*(1-a) + c + (1-c) - 1) * (a*(1-a) + c + b - 1) * (a*(1-a) + c + b + (1-c) - 1)

def fiber0_1 (a c b : ℝ) := (a*b - 1) * (a*b + (1-c) - 1) * (a*b + c - 1) * (a*b + c + (1-c) - 1)

def fiber0_2 (a c b : ℝ) := (a*(1-c) - 1) * (a*(1-c) + b - 1)

def fiber0_3 (a c b : ℝ) := (c*(1-a) - 1) * (c*(1-a) + b - 1)

def fiber0_4 (a c b : ℝ) := (c*b - 1) * (c*b + (1-a) - 1) * (c*b + a - 1) * (c*b + a + (1-a) - 1)

def fiber0_5 (a c b : ℝ) := (c*(1-c) - 1) * (c*(1-c) + b - 1) * (c*(1-c) + (1-a) - 1) * (c*(1-c) + (1-a) + b - 1) * (c*(1-c) + a - 1) * (c*(1-c) + a + b - 1) * (c*(1-c) + a + (1-a) - 1) * (c*(1-c) + a + (1-a) + b - 1)

def rows0 (a c b : ℝ) : Prop := fiber0_0 a c b = 0 ∧ fiber0_1 a c b = 0 ∧ fiber0_2 a c b = 0 ∧ fiber0_3 a c b = 0 ∧ fiber0_4 a c b = 0 ∧ fiber0_5 a c b = 0

def fiber1_0 (a c b : ℝ) := (a*(1-a) - 1) * (a*(1-a) + (1-c) - 1) * (a*(1-a) + b - 1) * (a*(1-a) + b + (1-c) - 1) * (a*(1-a) + c - 1) * (a*(1-a) + c + (1-c) - 1) * (a*(1-a) + c + b - 1) * (a*(1-a) + c + b + (1-c) - 1)

def fiber1_1 (a c b : ℝ) := (a*b + c*(1-a) - 1)

def fiber1_2 (a c b : ℝ) := (a*(1-c) - 1) * (a*(1-c) + b - 1)

def fiber1_3 (a c b : ℝ) := (c*b - 1) * (c*b + (1-a) - 1) * (c*b + a - 1) * (c*b + a + (1-a) - 1)

def fiber1_4 (a c b : ℝ) := (c*(1-c) - 1) * (c*(1-c) + b - 1) * (c*(1-c) + (1-a) - 1) * (c*(1-c) + (1-a) + b - 1) * (c*(1-c) + a - 1) * (c*(1-c) + a + b - 1) * (c*(1-c) + a + (1-a) - 1) * (c*(1-c) + a + (1-a) + b - 1)

def rows1 (a c b : ℝ) : Prop := fiber1_0 a c b = 0 ∧ fiber1_1 a c b = 0 ∧ fiber1_2 a c b = 0 ∧ fiber1_3 a c b = 0 ∧ fiber1_4 a c b = 0

def fiber2_0 (a c b : ℝ) := (a*(1-a) - 1) * (a*(1-a) + (1-c) - 1) * (a*(1-a) + b - 1) * (a*(1-a) + b + (1-c) - 1) * (a*(1-a) + c - 1) * (a*(1-a) + c + (1-c) - 1) * (a*(1-a) + c + b - 1) * (a*(1-a) + c + b + (1-c) - 1)

def fiber2_1 (a c b : ℝ) := (a*b - 1) * (a*b + (1-c) - 1) * (a*b + c - 1) * (a*b + c + (1-c) - 1)

def fiber2_2 (a c b : ℝ) := (a*(1-c) + c*b - 1)

def fiber2_3 (a c b : ℝ) := (c*(1-a) - 1) * (c*(1-a) + b - 1)

def fiber2_4 (a c b : ℝ) := (c*(1-c) - 1) * (c*(1-c) + b - 1) * (c*(1-c) + (1-a) - 1) * (c*(1-c) + (1-a) + b - 1) * (c*(1-c) + a - 1) * (c*(1-c) + a + b - 1) * (c*(1-c) + a + (1-a) - 1) * (c*(1-c) + a + (1-a) + b - 1)

def rows2 (a c b : ℝ) : Prop := fiber2_0 a c b = 0 ∧ fiber2_1 a c b = 0 ∧ fiber2_2 a c b = 0 ∧ fiber2_3 a c b = 0 ∧ fiber2_4 a c b = 0

def fiber3_0 (a c b : ℝ) := (a*(1-a) - 1) * (a*(1-a) + (1-c) - 1) * (a*(1-a) + b - 1) * (a*(1-a) + b + (1-c) - 1) * (a*(1-a) + c - 1) * (a*(1-a) + c + (1-c) - 1) * (a*(1-a) + c + b - 1) * (a*(1-a) + c + b + (1-c) - 1)

def fiber3_1 (a c b : ℝ) := (a*b + c*(1-a) - 1)

def fiber3_2 (a c b : ℝ) := (a*(1-c) + c*b - 1)

def fiber3_3 (a c b : ℝ) := (c*(1-c) - 1) * (c*(1-c) + b - 1) * (c*(1-c) + (1-a) - 1) * (c*(1-c) + (1-a) + b - 1) * (c*(1-c) + a - 1) * (c*(1-c) + a + b - 1) * (c*(1-c) + a + (1-a) - 1) * (c*(1-c) + a + (1-a) + b - 1)

def rows3 (a c b : ℝ) : Prop := fiber3_0 a c b = 0 ∧ fiber3_1 a c b = 0 ∧ fiber3_2 a c b = 0 ∧ fiber3_3 a c b = 0

def fiber4_0 (a c b : ℝ) := (a*(1-a) - 1) * (a*(1-a) + (1-c) - 1) * (a*(1-a) + b - 1) * (a*(1-a) + b + (1-c) - 1) * (a*(1-a) + c - 1) * (a*(1-a) + c + (1-c) - 1) * (a*(1-a) + c + b - 1) * (a*(1-a) + c + b + (1-c) - 1)

def fiber4_1 (a c b : ℝ) := (a*b - 1) * (a*b + (1-c) - 1) * (a*b + c - 1) * (a*b + c + (1-c) - 1)

def fiber4_2 (a c b : ℝ) := (a*(1-c) + c*(1-a) - 1) * (a*(1-c) + c*(1-a) + b - 1)

def fiber4_3 (a c b : ℝ) := (c*b - 1) * (c*b + (1-a) - 1) * (c*b + a - 1) * (c*b + a + (1-a) - 1)

def fiber4_4 (a c b : ℝ) := (c*(1-c) - 1) * (c*(1-c) + b - 1) * (c*(1-c) + (1-a) - 1) * (c*(1-c) + (1-a) + b - 1) * (c*(1-c) + a - 1) * (c*(1-c) + a + b - 1) * (c*(1-c) + a + (1-a) - 1) * (c*(1-c) + a + (1-a) + b - 1)

def rows4 (a c b : ℝ) : Prop := fiber4_0 a c b = 0 ∧ fiber4_1 a c b = 0 ∧ fiber4_2 a c b = 0 ∧ fiber4_3 a c b = 0 ∧ fiber4_4 a c b = 0

set_option maxHeartbeats 15000000 in
theorem family0_pattern0 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows0 x (x) (1 - x + x^2)) : exceptionalRoot x = 0 := by
  obtain ⟨_, _, _, _, h4, _⟩ := h
  have hz : x^3 * (x-1)^2 * (exceptionalRoot x) * (1-x+x^2) * (1+x^2) = 0 := by
    unfold fiber0_4 at h4
    unfold exceptionalRoot
    linear_combination (1) * h4
  have hleft : x - 1 ≠ 0 := by linarith
  have hquad : 1-x+x^2 ≠ 0 := by nlinarith [sq_nonneg x]
  have hpos : 1+x^2 ≠ 0 := by positivity
  simpa [mul_eq_zero, hx.ne', hleft, hquad, hpos] using hz

set_option maxHeartbeats 15000000 in
theorem family0_pattern1 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows1 x (x) (1 - x + x^2)) : False := by
  obtain ⟨_, h1, _, _, _⟩ := h
  have hz : (x-1) * (1-x+x^2) = 0 := by
    unfold fiber1_1 at h1
    linear_combination (1) * h1
  have hleft : x - 1 ≠ 0 := by linarith
  have hquad : 1-x+x^2 ≠ 0 := by nlinarith [sq_nonneg x]
  simp [mul_eq_zero, hx.ne', hleft, hquad] at hz

set_option maxHeartbeats 15000000 in
theorem family0_pattern2 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows2 x (x) (1 - x + x^2)) : False := by
  obtain ⟨_, _, h2, _, _⟩ := h
  have hz : (x-1) * (1-x+x^2) = 0 := by
    unfold fiber2_2 at h2
    linear_combination (1) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  have hquad : 1-x+x^2 ≠ 0 := by nlinarith [sq_nonneg x]
  simp [mul_eq_zero, hx.ne', hleft, hquad] at hz

set_option maxHeartbeats 15000000 in
theorem family0_pattern3 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows3 x (x) (1 - x + x^2)) : False := by
  obtain ⟨_, _, h2, _⟩ := h
  have hz : (x-1) * (1-x+x^2) = 0 := by
    unfold fiber3_2 at h2
    linear_combination (1) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  have hquad : 1-x+x^2 ≠ 0 := by nlinarith [sq_nonneg x]
  simp [mul_eq_zero, hx.ne', hleft, hquad] at hz

set_option maxHeartbeats 15000000 in
theorem family0_pattern4 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows4 x (x) (1 - x + x^2)) : False := by
  obtain ⟨_, _, h2, h3, _⟩ := h
  have hz : 5 * x * (x-1) = 0 := by
    unfold fiber4_3 at h3
    unfold fiber4_2 at h2
    linear_combination (32) * h3 + (5 + 10 * x - 22 * x^2 + 64 * x^3 - 84 * x^4 + 88 * x^5 - 72 * x^6 + 32 * x^7 - 16 * x^8) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family1_pattern0 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows0 x (x) (1 - 2 * x + x^2)) : False := by
  obtain ⟨_, _, _, h3, _, _⟩ := h
  have hz : x * (1-x+x^2) = 0 := by
    unfold fiber0_3 at h3
    linear_combination (1) * h3
  have hquad : 1-x+x^2 ≠ 0 := by nlinarith [sq_nonneg x]
  simp [mul_eq_zero, hx.ne', hquad] at hz

set_option maxHeartbeats 15000000 in
theorem family1_pattern1 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows1 x (x) (1 - 2 * x + x^2)) : False := by
  obtain ⟨_, h1, h2, _, _⟩ := h
  have hz : (1:ℝ) = 0 := by
    unfold fiber1_1 at h1
    unfold fiber1_2 at h2
    linear_combination (-1 + 2 * x - x^2) * h1 + (4 - 4 * x + x^2) * h2
  simp [mul_eq_zero, hx.ne'] at hz

set_option maxHeartbeats 15000000 in
theorem family1_pattern2 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows2 x (x) (1 - 2 * x + x^2)) : False := by
  obtain ⟨_, _, h2, h3, _⟩ := h
  have hz : (1:ℝ) = 0 := by
    unfold fiber2_2 at h2
    unfold fiber2_3 at h3
    linear_combination (-1 + 2 * x - x^2) * h2 + (4 - 4 * x + x^2) * h3
  simp [mul_eq_zero, hx.ne'] at hz

set_option maxHeartbeats 15000000 in
theorem family1_pattern3 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows3 x (x) (1 - 2 * x + x^2)) : False := by
  obtain ⟨_, _, h2, _⟩ := h
  have hz : (-(1-x)^2-x^2*(2-x)) = 0 := by
    unfold fiber3_2 at h2
    linear_combination (1) * h2
  have hneg : -(1-x)^2-x^2*(2-x) ≠ 0 := by nlinarith [mul_pos (sq_pos_of_pos hx) (show 0 < 2-x by linarith), sq_nonneg (1-x)]
  simp [mul_eq_zero, hx.ne', hneg] at hz

set_option maxHeartbeats 15000000 in
theorem family1_pattern4 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows4 x (x) (1 - 2 * x + x^2)) : False := by
  obtain ⟨_, _, h2, h3, _⟩ := h
  have hz : 5 * x^2 = 0 := by
    unfold fiber4_3 at h3
    unfold fiber4_2 at h2
    linear_combination (32 - 64 * x) * h3 + (5 + 74 * x - 342 * x^2 + 864 * x^3 - 1460 * x^4 + 1720 * x^5 - 1416 * x^6 + 768 * x^7 - 240 * x^8 + 32 * x^9) * h2
  simp [mul_eq_zero, hx.ne'] at hz

set_option maxHeartbeats 15000000 in
theorem family2_pattern0 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows0 x (x) (x^2)) : False := by
  obtain ⟨_, _, _, h3, h4, _⟩ := h
  have hz : 6 * (x-1) = 0 := by
    unfold fiber0_4 at h4
    unfold fiber0_3 at h3
    linear_combination (-1 + x) * h4 + (-6 - 6 * x + 6 * x^3 + 5 * x^4 - 4 * x^6 - 3 * x^7 + x^9 + x^10) * h3
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family2_pattern1 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows1 x (x) (x^2)) : False := by
  obtain ⟨_, h1, h2, _, _⟩ := h
  have hz : (x-1) = 0 := by
    unfold fiber1_1 at h1
    unfold fiber1_2 at h2
    linear_combination (1 - x) * h1 + (-x) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family2_pattern2 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows2 x (x) (x^2)) : False := by
  obtain ⟨_, _, h2, h3, _⟩ := h
  have hz : (x-1) = 0 := by
    unfold fiber2_2 at h2
    unfold fiber2_3 at h3
    linear_combination (1 - x) * h2 + (-x) * h3
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family2_pattern3 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows3 x (x) (x^2)) : False := by
  obtain ⟨_, _, h2, _⟩ := h
  have hz : (x-1) * (1+x^2) = 0 := by
    unfold fiber3_2 at h2
    linear_combination (1) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  have hpos : 1+x^2 ≠ 0 := by positivity
  simp [mul_eq_zero, hx.ne', hleft, hpos] at hz

set_option maxHeartbeats 15000000 in
theorem family2_pattern4 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows4 x (x) (x^2)) : False := by
  obtain ⟨_, _, h2, h3, _⟩ := h
  have hz : 195 * (x-1)^2 = 0 := by
    unfold fiber4_3 at h3
    unfold fiber4_2 at h2
    linear_combination (288 - 64 * x) * h3 + (195 + 390 * x + 390 * x^2 - 492 * x^4 - 760 * x^5 - 600 * x^6 - 256 * x^7 - 48 * x^8 + 32 * x^9) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family3_pattern0 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows0 x (1 - x) (1 - x + x^2)) : False := by
  obtain ⟨_, h1, h2, _, _, _⟩ := h
  have hz : 60 * x * (x-1) = 0 := by
    unfold fiber0_1 at h1
    unfold fiber0_2 at h2
    linear_combination (2731 + 2730 * x) * h1 + (-60 - 60 * x + 2551 * x^2 - 5763 * x^3 + 10267 * x^4 - 12191 * x^5 + 11086 * x^6 - 7847 * x^7 + 3412 * x^8 - 1365 * x^9) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family3_pattern1 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows1 x (1 - x) (1 - x + x^2)) : False := by
  obtain ⟨_, h1, _, h3, _⟩ := h
  have hz : 420 * x * (x-1) = 0 := by
    unfold fiber1_1 at h1
    unfold fiber1_3 at h3
    linear_combination (420 - 418 * x + 404 * x^2 - 361 * x^3 + 281 * x^4 - 180 * x^5 + 90 * x^6 - 33 * x^7 + 8 * x^8 - x^9) * h1 + (1) * h3
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family3_pattern2 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows2 x (1 - x) (1 - x + x^2)) : False := by
  obtain ⟨_, h1, h2, _, _⟩ := h
  have hz : 420 * x * (x-1) = 0 := by
    unfold fiber2_1 at h1
    unfold fiber2_2 at h2
    linear_combination (1) * h1 + (210 + 105 * x + 52 * x^2 + 28 * x^3 + 10 * x^4 + 11 * x^5 - x^6 + 5 * x^7 - x^8 + x^9) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family3_pattern3 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows3 x (1 - x) (1 - x + x^2)) : False := by
  obtain ⟨_, h1, h2, _⟩ := h
  have hz : 3 * x * (x-1) = 0 := by
    unfold fiber3_1 at h1
    unfold fiber3_2 at h2
    linear_combination (1) * h1 + (1) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family3_pattern4 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows4 x (1 - x) (1 - x + x^2)) : False := by
  obtain ⟨_, h1, h2, _, _⟩ := h
  have hz : 364 * x * (x-1) = 0 := by
    unfold fiber4_1 at h1
    unfold fiber4_2 at h2
    linear_combination (486 + 7290 * x) * h1 + (182 + 546 * x + 849 * x^2 - 1764 * x^3 + 4797 * x^4 - 6561 * x^5 + 6507 * x^6 - 5508 * x^7 + 2349 * x^8 - 1215 * x^9) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family4_pattern0 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows0 x (1 - x) (x^2)) : False := by
  obtain ⟨_, _, h2, h3, _, _⟩ := h
  have hz : 42 * (x-1) = 0 := by
    unfold fiber0_2 at h2
    unfold fiber0_3 at h3
    linear_combination (-42 + 42 * x - 10 * x^2) * h2 + (-29 - 12 * x + 10 * x^2) * h3
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family4_pattern1 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows1 x (1 - x) (x^2)) : False := by
  obtain ⟨_, h1, h2, _, _⟩ := h
  have hz : 7 * (x-1) = 0 := by
    unfold fiber1_1 at h1
    unfold fiber1_2 at h2
    linear_combination (-5 + 8 * x + 6 * x^2) * h1 + (-7 - 3 * x) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family4_pattern2 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows2 x (1 - x) (x^2)) : False := by
  obtain ⟨_, _, h2, h3, _⟩ := h
  have hz : 2 * (x-1) = 0 := by
    unfold fiber2_2 at h2
    unfold fiber2_3 at h3
    linear_combination (2 - 2 * x) * h2 + (-1) * h3
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family4_pattern3 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows3 x (1 - x) (x^2)) : False := by
  obtain ⟨_, h1, h2, _⟩ := h
  have hz : 5 * (x-1) = 0 := by
    unfold fiber3_1 at h1
    unfold fiber3_2 at h2
    linear_combination (-4 + 3 * x) * h1 + (5 + 3 * x) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family4_pattern4 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows4 x (1 - x) (x^2)) : False := by
  obtain ⟨_, h1, h2, _, _⟩ := h
  have hz : 760 * x^2 * (x-1) = 0 := by
    unfold fiber4_1 at h1
    unfold fiber4_2 at h2
    linear_combination (39366) * h1 + (-190 - 285 * x + 9414 * x^2 + 14121 * x^3 + 11340 * x^4 - 2673 * x^5 - 13851 * x^6 - 10935 * x^7 - 6561 * x^8) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family5_pattern0 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows0 x (1 - x) (1 - 2 * x + x^2)) : False := by
  obtain ⟨_, _, h2, h3, _, _⟩ := h
  have hz : 42 * x = 0 := by
    unfold fiber0_2 at h2
    unfold fiber0_3 at h3
    linear_combination (31 + 8 * x - 10 * x^2) * h2 + (10 + 22 * x + 10 * x^2) * h3
  simp [mul_eq_zero, hx.ne'] at hz

set_option maxHeartbeats 15000000 in
theorem family5_pattern1 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows1 x (1 - x) (1 - 2 * x + x^2)) : False := by
  obtain ⟨_, h1, h2, _, _⟩ := h
  have hz : 2 * x = 0 := by
    unfold fiber1_1 at h1
    unfold fiber1_2 at h2
    linear_combination (-2 * x) * h1 + (1) * h2
  simp [mul_eq_zero, hx.ne'] at hz

set_option maxHeartbeats 15000000 in
theorem family5_pattern2 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows2 x (1 - x) (1 - 2 * x + x^2)) : False := by
  obtain ⟨_, _, h2, h3, _⟩ := h
  have hz : 7 * x = 0 := by
    unfold fiber2_2 at h2
    unfold fiber2_3 at h3
    linear_combination (-9 + 20 * x - 6 * x^2) * h2 + (10 - 3 * x) * h3
  simp [mul_eq_zero, hx.ne'] at hz

set_option maxHeartbeats 15000000 in
theorem family5_pattern3 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows3 x (1 - x) (1 - 2 * x + x^2)) : False := by
  obtain ⟨_, h1, h2, _⟩ := h
  have hz : 5 * x = 0 := by
    unfold fiber3_1 at h1
    unfold fiber3_2 at h2
    linear_combination (-8 + 3 * x) * h1 + (1 + 3 * x) * h2
  simp [mul_eq_zero, hx.ne'] at hz

set_option maxHeartbeats 15000000 in
theorem family5_pattern4 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows4 x (1 - x) (1 - 2 * x + x^2)) : False := by
  obtain ⟨_, h1, h2, _, _⟩ := h
  have hz : 3220 * x * (x-1)^2 = 0 := by
    unfold fiber4_1 at h1
    unfold fiber4_2 at h2
    linear_combination (-39366) * h1 + (-1610 - 4830 * x + 24876 * x^2 - 63153 * x^3 + 105786 * x^4 - 115668 * x^5 + 86022 * x^6 - 37179 * x^7 + 6561 * x^8) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family6_pattern0 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows0 x (x - x^2) (1 - x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, _, h2, h3, _, _⟩ := h
  have hz : x^2 * (x-1) = 0 := by
    unfold fiber0_2 at h2
    unfold fiber0_3 at h3
    linear_combination (1 + 3 * x - 2 * x^2) * h2 + (2 - x + 2 * x^2) * h3
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family6_pattern1 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows1 x (x - x^2) (1 - x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, h1, _, h3, _⟩ := h
  have hz : 20 * (x-1) * (1-x+x^2) = 0 := by
    unfold fiber1_1 at h1
    unfold fiber1_3 at h3
    linear_combination (20 - 20 * x^2 + 6 * x^3 - 9 * x^4 + 84 * x^5 - 222 * x^6 + 416 * x^7 - 717 * x^8 + 1151 * x^9 - 1622 * x^10 + 1980 * x^11 - 2147 * x^12 + 2095 * x^13 - 1786 * x^14 + 1257 * x^15 - 689 * x^16 + 278 * x^17 - 77 * x^18 + 13 * x^19 - x^20) * h1 + (-3 + x) * h3
  have hleft : x - 1 ≠ 0 := by linarith
  have hquad : 1-x+x^2 ≠ 0 := by nlinarith [sq_nonneg x]
  simp [mul_eq_zero, hx.ne', hleft, hquad] at hz

set_option maxHeartbeats 15000000 in
theorem family6_pattern2 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows2 x (x - x^2) (1 - x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, _, h2, h3, _⟩ := h
  have hz : (x-1) = 0 := by
    unfold fiber2_2 at h2
    unfold fiber2_3 at h3
    linear_combination (1 + x - x^2) * h2 + (1 - x) * h3
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family6_pattern3 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows3 x (x - x^2) (1 - x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, h1, h2, _⟩ := h
  have hz : (x-1) * (1-x+x^2) = 0 := by
    unfold fiber3_1 at h1
    unfold fiber3_2 at h2
    linear_combination (1 + x - x^2) * h1 + (-x) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  have hquad : 1-x+x^2 ≠ 0 := by nlinarith [sq_nonneg x]
  simp [mul_eq_zero, hx.ne', hleft, hquad] at hz

set_option maxHeartbeats 15000000 in
theorem family6_pattern4 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows4 x (x - x^2) (1 - x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, h1, h2, _, _⟩ := h
  have hz : 258720 * x * (x-1) = 0 := by
    unfold fiber4_1 at h1
    unfold fiber4_2 at h2
    linear_combination (-2774851 + 5553285 * x - 4327058 * x^2 + 56285 * x^3 + 5798066 * x^4) * h1 + (258720 + 517440 * x + 258720 * x^2 - 6325862 * x^3 + 20653654 * x^4 - 50808653 * x^5 + 105536024 * x^6 - 177074763 * x^7 + 255151803 * x^8 - 328324636 * x^9 + 370543988 * x^10 - 360263514 * x^11 + 303629954 * x^12 - 222478885 * x^13 + 135095860 * x^14 - 62157029 * x^15 + 18815572 * x^16 - 2899033 * x^17) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family7_pattern0 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows0 x (x - x^2) (1 - 2 * x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, _, h2, h3, _, _⟩ := h
  have hz : x = 0 := by
    unfold fiber0_2 at h2
    unfold fiber0_3 at h3
    linear_combination (3 - x + 4 * x^2 - 6 * x^3 + 2 * x^4) * h2 + (-2 + 5 * x - 4 * x^2 + 4 * x^3 - 2 * x^4) * h3
  simp [mul_eq_zero, hx.ne'] at hz

set_option maxHeartbeats 15000000 in
theorem family7_pattern1 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows1 x (x - x^2) (1 - 2 * x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, h1, h2, _, _⟩ := h
  have hz : (1:ℝ) = 0 := by
    unfold fiber1_1 at h1
    unfold fiber1_2 at h2
    linear_combination (-1 + 2 * x - 5 * x^2 + 5 * x^3 - 4 * x^4 + 3 * x^5 - x^6) * h1 + (4 - 5 * x + 4 * x^2 - 3 * x^3 + x^4) * h2
  simp [mul_eq_zero, hx.ne'] at hz

set_option maxHeartbeats 15000000 in
theorem family7_pattern2 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows2 x (x - x^2) (1 - 2 * x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, h1, h2, h3, _⟩ := h
  have hz : (1:ℝ) = 0 := by
    unfold fiber2_1 at h1
    unfold fiber2_2 at h2
    unfold fiber2_3 at h3
    linear_combination (-4 - 3 * x + 3 * x^2 + 8 * x^3 + 2 * x^4 - 9 * x^5 + 3 * x^6) * h1 + (-1 - x + x^2 + 8 * x^3 - 17 * x^4 + 27 * x^5 - 49 * x^6 + 73 * x^7 - 75 * x^8 + 46 * x^9 + 12 * x^10 - 110 * x^11 + 248 * x^12 - 375 * x^13 + 432 * x^14 - 403 * x^15 + 310 * x^16 - 191 * x^17 + 86 * x^18 - 24 * x^19 + 3 * x^20) * h2 + (1) * h3
  simp [mul_eq_zero, hx.ne'] at hz

set_option maxHeartbeats 15000000 in
theorem family7_pattern3 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows3 x (x - x^2) (1 - 2 * x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, h1, h2, _⟩ := h
  have hz : (1:ℝ) = 0 := by
    unfold fiber3_1 at h1
    unfold fiber3_2 at h2
    linear_combination (2 - 2 * x - x^3 - x^4 + x^5) * h1 + (-3 + x^4) * h2
  simp [mul_eq_zero, hx.ne'] at hz

set_option maxHeartbeats 15000000 in
theorem family7_pattern4 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows4 x (x - x^2) (1 - 2 * x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, h1, h2, _, _⟩ := h
  have hz : 16632 * x^2 * (x-1)^2 = 0 := by
    unfold fiber4_1 at h1
    unfold fiber4_2 at h2
    linear_combination (19457 - 257255 * x - 276698 * x^2) * h1 + (16632 + 19457 * x - 371172 * x^2 + 1268168 * x^3 - 3120241 * x^4 + 5927433 * x^5 - 9345846 * x^6 + 12437501 * x^7 - 14104393 * x^8 + 13805357 * x^9 - 11490809 * x^10 + 8132371 * x^11 - 4770466 * x^12 + 2232458 * x^13 - 770641 * x^14 + 138349 * x^15) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family8_pattern0 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows0 x (x - x^2) (2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, _, h2, h3, _, _⟩ := h
  have hz : 34 * (x-1) = 0 := by
    unfold fiber0_2 at h2
    unfold fiber0_3 at h3
    linear_combination (-13 - 46 * x + 32 * x^2 + 4 * x^3 - 29 * x^4 + 15 * x^5) * h2 + (-21 + 12 * x - 24 * x^2 - 20 * x^3 + 14 * x^4 - 15 * x^5) * h3
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family8_pattern1 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows1 x (x - x^2) (2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, h1, h2, _, _⟩ := h
  have hz : (x-1) = 0 := by
    unfold fiber1_1 at h1
    unfold fiber1_2 at h2
    linear_combination (1 - x + x^3 - x^4 + x^5) * h1 + (-x + x^2 - x^3) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family8_pattern2 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows2 x (x - x^2) (2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, _, h2, h3, _⟩ := h
  have hz : 7 * (x-1) = 0 := by
    unfold fiber2_2 at h2
    unfold fiber2_3 at h3
    linear_combination (7 - 3 * x + 2 * x^3 - 5 * x^4 + 2 * x^5) * h2 + (-3 * x + 4 * x^2 - 5 * x^3 + 2 * x^4) * h3
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family8_pattern3 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows3 x (x - x^2) (2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, h1, h2, _⟩ := h
  have hz : (x-1) = 0 := by
    unfold fiber3_1 at h1
    unfold fiber3_2 at h2
    linear_combination (x - 2 * x^2 + x^3) * h1 + (1 - x + x^2) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family8_pattern4 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows4 x (x - x^2) (2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, h1, h2, _, _⟩ := h
  have hz : 43529760 * (x-1) = 0 := by
    unfold fiber4_1 at h1
    unfold fiber4_2 at h2
    linear_combination (-4090118621 + 5548859176 * x - 11122305017 * x^2 + 2057617134 * x^3 - 598876579 * x^4 - 4960059342 * x^5) * h1 + (-43529760 - 130589280 * x - 174119040 * x^2 - 87059520 * x^3 - 8180237242 * x^4 + 2656302550 * x^5 + 122279701 * x^6 + 12607809518 * x^7 - 15595570347 * x^8 - 9664417589 * x^9 + 36828459426 * x^10 - 45221778396 * x^11 + 72466994400 * x^12 - 117032012018 * x^13 + 136765016935 * x^14 - 104160562288 * x^15 + 52205502731 * x^16 - 15820754572 * x^17 + 2480029671 * x^18) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family9_pattern0 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows0 x (1 - x + x^2) (1 - x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, _, h2, h3, _, _⟩ := h
  have hz : x * (x-1)^2 = 0 := by
    unfold fiber0_2 at h2
    unfold fiber0_3 at h3
    linear_combination (-3 + 3 * x - 2 * x^2) * h2 + (-2 - x + 2 * x^2) * h3
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family9_pattern1 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows1 x (1 - x + x^2) (1 - x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, h1, _, h3, _⟩ := h
  have hz : 245 * x * (x-1) = 0 := by
    unfold fiber1_1 at h1
    unfold fiber1_3 at h3
    linear_combination (245 + 1334 * x - 11953 * x^2 + 54874 * x^3 - 174591 * x^4 + 436574 * x^5 - 902458 * x^6 + 1588848 * x^7 - 2425201 * x^8 + 3245034 * x^9 - 3830090 * x^10 + 3997680 * x^11 - 3688429 * x^12 + 2997303 * x^13 - 2130563 * x^14 + 1310221 * x^15 - 685774 * x^16 + 297998 * x^17 - 103495 * x^18 + 26985 * x^19 - 4711 * x^20 + 414 * x^21) * h1 + (667 + 571 * x - 414 * x^2) * h3
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family9_pattern2 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows2 x (1 - x + x^2) (1 - x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, _, h2, h3, _⟩ := h
  have hz : 2 * x * (x-1) = 0 := by
    unfold fiber2_2 at h2
    unfold fiber2_3 at h3
    linear_combination (-2 + 5 * x - 2 * x^2 + x^4) * h2 + (3 + x + 2 * x^2 + x^3) * h3
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family9_pattern3 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows3 x (1 - x + x^2) (1 - x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, h1, h2, _⟩ := h
  have hz : x * (x-1) = 0 := by
    unfold fiber3_1 at h1
    unfold fiber3_2 at h2
    linear_combination (3 - 3 * x + 2 * x^2 - 2 * x^3) * h1 + (-1 + 2 * x^2) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family9_pattern4 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows4 x (1 - x + x^2) (1 - x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, h1, h2, _, _⟩ := h
  have hz : 991760 * x * (x-1) = 0 := by
    unfold fiber4_1 at h1
    unfold fiber4_2 at h2
    linear_combination (-32590037 + 75318128 * x - 101674843 * x^2 + 51315879 * x^3 - 8139526 * x^4) * h1 + (495880 + 1735580 * x + 2603370 * x^2 - 31908202 * x^3 + 86561369 * x^4 - 206609493 * x^5 + 403777519 * x^6 - 640654958 * x^7 + 890284733 * x^8 - 1103678716 * x^9 + 1189950938 * x^10 - 1100411754 * x^11 + 888433469 * x^12 - 616904545 * x^13 + 345972275 * x^14 - 140418289 * x^15 + 35832347 * x^16 - 4069763 * x^17) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family10_pattern0 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows0 x (1 - x + x^2) (1 - 2 * x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, _, h2, h3, _, _⟩ := h
  have hz : 34 * x = 0 := by
    unfold fiber0_2 at h2
    unfold fiber0_3 at h3
    linear_combination (54 - 115 * x + 150 * x^2 - 114 * x^3 + 61 * x^4 - 15 * x^5) * h2 + (37 - 11 * x - 20 * x^2 + 38 * x^3 - 46 * x^4 + 15 * x^5) * h3
  simp [mul_eq_zero, hx.ne'] at hz

set_option maxHeartbeats 15000000 in
theorem family10_pattern1 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows1 x (1 - x + x^2) (1 - 2 * x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, h1, h2, _, _⟩ := h
  have hz : x * (1-x+x^2) = 0 := by
    unfold fiber1_1 at h1
    unfold fiber1_2 at h2
    linear_combination (1 - 2 * x + x^2) * h1 + (1) * h2
  have hquad : 1-x+x^2 ≠ 0 := by nlinarith [sq_nonneg x]
  simp [mul_eq_zero, hx.ne', hquad] at hz

set_option maxHeartbeats 15000000 in
theorem family10_pattern2 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows2 x (1 - x + x^2) (1 - 2 * x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, _, h2, h3, _⟩ := h
  have hz : 95 * x = 0 := by
    unfold fiber2_2 at h2
    unfold fiber2_3 at h3
    linear_combination (-153 + 408 * x - 491 * x^2 + 358 * x^3 - 146 * x^4 + 26 * x^5) * h2 + (182 - 161 * x + 144 * x^2 - 94 * x^3 + 26 * x^4) * h3
  simp [mul_eq_zero, hx.ne'] at hz

set_option maxHeartbeats 15000000 in
theorem family10_pattern3 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows3 x (1 - x + x^2) (1 - 2 * x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, h1, h2, _⟩ := h
  have hz : x = 0 := by
    unfold fiber3_1 at h1
    unfold fiber3_2 at h2
    linear_combination (-7 + 9 * x - 9 * x^2 + 5 * x^3 - 3 * x^4) * h1 + (2 + x - 2 * x^2 + 3 * x^3) * h2
  simp [mul_eq_zero, hx.ne'] at hz

set_option maxHeartbeats 15000000 in
theorem family10_pattern4 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows4 x (1 - x + x^2) (1 - 2 * x + 2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, h1, h2, _, _⟩ := h
  have hz : 264132 * x * (1-x+x^2) = 0 := by
    unfold fiber4_1 at h1
    unfold fiber4_2 at h2
    linear_combination (-27110263 + 49947737 * x - 41027251 * x^2 + 9894542 * x^3) * h1 + (-132066 - 594297 * x + 11739224 * x^2 - 50209516 * x^3 + 136669418 * x^4 - 283357666 * x^5 + 484631162 * x^6 - 699467853 * x^7 + 863059980 * x^8 - 919583522 * x^9 + 844500654 * x^10 - 665372852 * x^11 + 443534161 * x^12 - 244396539 * x^13 + 107178376 * x^14 - 32881803 * x^15 + 4947271 * x^16) * h2
  have hquad : 1-x+x^2 ≠ 0 := by nlinarith [sq_nonneg x]
  simp [mul_eq_zero, hx.ne', hquad] at hz

set_option maxHeartbeats 15000000 in
theorem family11_pattern0 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows0 x (1 - x + x^2) (2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, _, h2, h3, _, _⟩ := h
  have hz : (x-1) = 0 := by
    unfold fiber0_2 at h2
    unfold fiber0_3 at h3
    linear_combination (-1 + x + 4 * x^2 - 4 * x^3 + 2 * x^4) * h2 + (-2 - 3 * x + 2 * x^2 + 2 * x^3 - 2 * x^4) * h3
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family11_pattern1 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows1 x (1 - x + x^2) (2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, h1, h2, _, _⟩ := h
  have hz : 3 * (x-1) = 0 := by
    unfold fiber1_1 at h1
    unfold fiber1_2 at h2
    linear_combination (-1 + 6 * x - 3 * x^2 - 4 * x^3 + 4 * x^4 - x^5) * h1 + (-3 + x + 2 * x^2 - x^3) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family11_pattern2 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows2 x (1 - x + x^2) (2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, _, h2, h3, _⟩ := h
  have hz : (x-1) = 0 := by
    unfold fiber2_2 at h2
    unfold fiber2_3 at h3
    linear_combination (1 - x + 3 * x^2 - x^4 + x^5) * h2 + (2 * x + x^2 + x^3 + x^4) * h3
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family11_pattern3 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows3 x (1 - x + x^2) (2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, h1, h2, _⟩ := h
  have hz : 8 * (x-1) = 0 := by
    unfold fiber3_1 at h1
    unfold fiber3_2 at h2
    linear_combination (-5 + 8 * x - 14 * x^2 + 7 * x^3 - 5 * x^4) * h1 + (8 + 2 * x - 2 * x^2 + 5 * x^3) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

set_option maxHeartbeats 15000000 in
theorem family11_pattern4 {x : ℝ} (hx : 0 < x) (h1x : x < 1) (h : rows4 x (1 - x + x^2) (2 * x^2 - 2 * x^3 + x^4)) : False := by
  obtain ⟨_, h1, h2, _, _⟩ := h
  have hz : 8185320 * x^2 * (x-1)^2 = 0 := by
    unfold fiber4_1 at h1
    unfold fiber4_2 at h2
    linear_combination (-7965127 + 3060195 * x + 461330 * x^2) * h1 + (2046330 + 4092660 * x + 621679 * x^2 + 617029 * x^3 + 2884299 * x^4 + 11969050 * x^5 + 6067155 * x^6 - 5996746 * x^7 + 8610604 * x^8 - 6194106 * x^9 + 22679749 * x^10 - 26398075 * x^11 + 19029355 * x^12 - 6366151 * x^13 + 953435 * x^14 + 230665 * x^15) * h2
  have hleft : x - 1 ≠ 0 := by linarith
  simp [mul_eq_zero, hx.ne', hleft] at hz

def endpointFamilies (a c b : ℝ) : Prop := (c = (a) ∧ b = (1 - a + a^2)) ∨ (c = (a) ∧ b = (1 - 2 * a + a^2)) ∨ (c = (a) ∧ b = (a^2)) ∨ (c = (1 - a) ∧ b = (1 - a + a^2)) ∨ (c = (1 - a) ∧ b = (a^2)) ∨ (c = (1 - a) ∧ b = (1 - 2 * a + a^2)) ∨ (c = (a - a^2) ∧ b = (1 - a + 2 * a^2 - 2 * a^3 + a^4)) ∨ (c = (a - a^2) ∧ b = (1 - 2 * a + 2 * a^2 - 2 * a^3 + a^4)) ∨ (c = (a - a^2) ∧ b = (2 * a^2 - 2 * a^3 + a^4)) ∨ (c = (1 - a + a^2) ∧ b = (1 - a + 2 * a^2 - 2 * a^3 + a^4)) ∨ (c = (1 - a + a^2) ∧ b = (1 - 2 * a + 2 * a^2 - 2 * a^3 + a^4)) ∨ (c = (1 - a + a^2) ∧ b = (2 * a^2 - 2 * a^3 + a^4))

def collisionPatterns (a c b : ℝ) : Prop := rows0 a c b ∨ rows1 a c b ∨ rows2 a c b ∨ rows3 a c b ∨ rows4 a c b

set_option maxHeartbeats 15000000 in
theorem eliminate {a c b : ℝ} (ha : 0 < a) (h1 : a < 1) (hf : endpointFamilies a c b) (hm : collisionPatterns a c b) : c = a ∧ b = 1-a+a^2 ∧ exceptionalRoot a = 0 := by
  rcases hf with hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf
  · obtain ⟨rfl, rfl⟩ := hf
    rcases hm with hm | hm | hm | hm | hm
    · exact ⟨rfl, by ring, family0_pattern0 ha h1 hm⟩
    · exact False.elim (family0_pattern1 ha h1 hm)
    · exact False.elim (family0_pattern2 ha h1 hm)
    · exact False.elim (family0_pattern3 ha h1 hm)
    · exact False.elim (family0_pattern4 ha h1 hm)
  · obtain ⟨rfl, rfl⟩ := hf
    rcases hm with hm | hm | hm | hm | hm
    · exact False.elim (family1_pattern0 ha h1 hm)
    · exact False.elim (family1_pattern1 ha h1 hm)
    · exact False.elim (family1_pattern2 ha h1 hm)
    · exact False.elim (family1_pattern3 ha h1 hm)
    · exact False.elim (family1_pattern4 ha h1 hm)
  · obtain ⟨rfl, rfl⟩ := hf
    rcases hm with hm | hm | hm | hm | hm
    · exact False.elim (family2_pattern0 ha h1 hm)
    · exact False.elim (family2_pattern1 ha h1 hm)
    · exact False.elim (family2_pattern2 ha h1 hm)
    · exact False.elim (family2_pattern3 ha h1 hm)
    · exact False.elim (family2_pattern4 ha h1 hm)
  · obtain ⟨rfl, rfl⟩ := hf
    rcases hm with hm | hm | hm | hm | hm
    · exact False.elim (family3_pattern0 ha h1 hm)
    · exact False.elim (family3_pattern1 ha h1 hm)
    · exact False.elim (family3_pattern2 ha h1 hm)
    · exact False.elim (family3_pattern3 ha h1 hm)
    · exact False.elim (family3_pattern4 ha h1 hm)
  · obtain ⟨rfl, rfl⟩ := hf
    rcases hm with hm | hm | hm | hm | hm
    · exact False.elim (family4_pattern0 ha h1 hm)
    · exact False.elim (family4_pattern1 ha h1 hm)
    · exact False.elim (family4_pattern2 ha h1 hm)
    · exact False.elim (family4_pattern3 ha h1 hm)
    · exact False.elim (family4_pattern4 ha h1 hm)
  · obtain ⟨rfl, rfl⟩ := hf
    rcases hm with hm | hm | hm | hm | hm
    · exact False.elim (family5_pattern0 ha h1 hm)
    · exact False.elim (family5_pattern1 ha h1 hm)
    · exact False.elim (family5_pattern2 ha h1 hm)
    · exact False.elim (family5_pattern3 ha h1 hm)
    · exact False.elim (family5_pattern4 ha h1 hm)
  · obtain ⟨rfl, rfl⟩ := hf
    rcases hm with hm | hm | hm | hm | hm
    · exact False.elim (family6_pattern0 ha h1 hm)
    · exact False.elim (family6_pattern1 ha h1 hm)
    · exact False.elim (family6_pattern2 ha h1 hm)
    · exact False.elim (family6_pattern3 ha h1 hm)
    · exact False.elim (family6_pattern4 ha h1 hm)
  · obtain ⟨rfl, rfl⟩ := hf
    rcases hm with hm | hm | hm | hm | hm
    · exact False.elim (family7_pattern0 ha h1 hm)
    · exact False.elim (family7_pattern1 ha h1 hm)
    · exact False.elim (family7_pattern2 ha h1 hm)
    · exact False.elim (family7_pattern3 ha h1 hm)
    · exact False.elim (family7_pattern4 ha h1 hm)
  · obtain ⟨rfl, rfl⟩ := hf
    rcases hm with hm | hm | hm | hm | hm
    · exact False.elim (family8_pattern0 ha h1 hm)
    · exact False.elim (family8_pattern1 ha h1 hm)
    · exact False.elim (family8_pattern2 ha h1 hm)
    · exact False.elim (family8_pattern3 ha h1 hm)
    · exact False.elim (family8_pattern4 ha h1 hm)
  · obtain ⟨rfl, rfl⟩ := hf
    rcases hm with hm | hm | hm | hm | hm
    · exact False.elim (family9_pattern0 ha h1 hm)
    · exact False.elim (family9_pattern1 ha h1 hm)
    · exact False.elim (family9_pattern2 ha h1 hm)
    · exact False.elim (family9_pattern3 ha h1 hm)
    · exact False.elim (family9_pattern4 ha h1 hm)
  · obtain ⟨rfl, rfl⟩ := hf
    rcases hm with hm | hm | hm | hm | hm
    · exact False.elim (family10_pattern0 ha h1 hm)
    · exact False.elim (family10_pattern1 ha h1 hm)
    · exact False.elim (family10_pattern2 ha h1 hm)
    · exact False.elim (family10_pattern3 ha h1 hm)
    · exact False.elim (family10_pattern4 ha h1 hm)
  · obtain ⟨rfl, rfl⟩ := hf
    rcases hm with hm | hm | hm | hm | hm
    · exact False.elim (family11_pattern0 ha h1 hm)
    · exact False.elim (family11_pattern1 ha h1 hm)
    · exact False.elim (family11_pattern2 ha h1 hm)
    · exact False.elim (family11_pattern3 ha h1 hm)
    · exact False.elim (family11_pattern4 ha h1 hm)
end FourTermsModel

namespace TwoThreeEndpoints

def edge (a c b : ℝ) : Prop :=
  ∃ f : ℝ, (f = 0 ∨ f = c ∨ f = 1-c) ∧
    (1-a*(1-a) = f ∨ 1-a*(1-a) = b+f)

private lemma complementary {a c : ℝ} (h : a*(1-a)=c*(1-c)) :
    c=a ∨ c=1-a := by
  have hh : (c-a)*(c-(1-a))=0 := by nlinarith
  rcases mul_eq_zero.mp hh with he | he
  · left; linarith
  · right; linarith

private lemma double {a c f g : ℝ} (ha : 0<a) (ha1 : a<1) (hc : 0<c) (hc1 : c<1)
    (hf : f=0 ∨ f=c ∨ f=1-c) (hg : g=0 ∨ g=a ∨ g=1-a)
    (he : a*(1-a)-c*(1-c)=g-f) : c=a ∨ c=1-a := by
  have hA := mul_pos ha (sub_pos.mpr ha1)
  have hC := mul_pos hc (sub_pos.mpr hc1)
  have hAa : a*(1-a)<a := by nlinarith [sq_pos_of_pos ha]
  have hAb : a*(1-a)<1-a := by nlinarith [sq_pos_of_pos (sub_pos.mpr ha1)]
  have hCc : c*(1-c)<c := by nlinarith [sq_pos_of_pos hc]
  have hCd : c*(1-c)<1-c := by nlinarith [sq_pos_of_pos (sub_pos.mpr hc1)]
  by_cases hf0 : f=0
  · rcases hg with hg0 | hg1 | hg2
    · apply complementary; linarith
    · exfalso; linarith
    · exfalso; linarith
  by_cases hg0 : g=0
  · rcases hf with hf' | hf' | hf' <;> (exfalso; first | exact hf0 hf' | linarith)
  have hf' := hf.resolve_left hf0
  have hg' := hg.resolve_left hg0
  have hfpos : 0<f := by rcases hf' with rfl | rfl <;> linarith
  have hgpos : 0<g := by rcases hg' with rfl | rfl <;> linarith
  have hfc : f*(1-f)=c*(1-c) := by rcases hf' with rfl | rfl <;> ring
  have hga : g*(1-g)=a*(1-a) := by rcases hg' with rfl | rfl <;> ring
  have hfac : (g-f)*(g+f)=0 := by nlinarith
  have hef : g=f := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (add_pos hgpos hfpos).ne')
  apply complementary
  rw [← hga, ← hfc, hef]

private lemma missing {a c f : ℝ} (ha : 0<a) (ha1 : a<1)
    (hf : f=0 ∨ f=c ∨ f=1-c) (he : 1-a*(1-a)=f) :
    c=a*(1-a) ∨ c=1-a*(1-a) := by
  rcases hf with h | h | h
  · exfalso; nlinarith [sq_nonneg a]
  · right; linarith
  · left; linarith

private lemma not_both_missing {a c : ℝ} (ha : 0<a) (ha1 : a<1)
    (hc : 0<c) (hc1 : c<1)
    (hac : c=a*(1-a) ∨ c=1-a*(1-a)) (hca : a=c*(1-c) ∨ a=1-c*(1-c)) : False := by
  let A := a*(1-a)
  let C := c*(1-c)
  have hA : 0<A := mul_pos ha (sub_pos.mpr ha1)
  have hC : 0<C := mul_pos hc (sub_pos.mpr hc1)
  have hAC : C=A*(1-A) := by
    change c*(1-c)=A*(1-A)
    change c=A ∨ c=1-A at hac
    rcases hac with h | h <;> rw [h] <;> ring
  have hCA : A=C*(1-C) := by
    change a*(1-a)=C*(1-C)
    change a=C ∨ a=1-C at hca
    rcases hca with h | h <;> rw [h] <;> ring
  nlinarith [sq_pos_of_pos hA,sq_pos_of_pos hC]

private lemma both_family {a c b f : ℝ} (hc : c=a ∨ c=1-a)
    (hf : f=0 ∨ f=c ∨ f=1-c) (hb : 1-a*(1-a)=b+f) :
    FourTermsModel.endpointFamilies a c b := by
  have hh : b=1-a*(1-a)-f := by linarith
  subst b
  unfold FourTermsModel.endpointFamilies
  rcases hc with rfl | rfl <;> rcases hf with rfl | rfl | rfl
  · exact Or.inl ⟨by ring, by ring⟩
  · exact Or.inr (Or.inl ⟨by ring, by ring⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by ring, by ring⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by ring, by ring⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ring, by ring⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ring, by ring⟩)))))

private lemma omitted_family {a c b g : ℝ} (hc : c=a*(1-a) ∨ c=1-a*(1-a))
    (hg : g=0 ∨ g=a ∨ g=1-a) (hb : 1-c*(1-c)=b+g) :
    FourTermsModel.endpointFamilies a c b := by
  have hh : b=1-c*(1-c)-g := by linarith
  subst b
  unfold FourTermsModel.endpointFamilies
  rcases hc with rfl | rfl <;> rcases hg with rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ring, by ring⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ring, by ring⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ring, by ring⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ring, by ring⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ring, by ring⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by ring, by ring⟩)))))))))))

theorem orient {a c b : ℝ} (ha : 0<a) (ha1 : a<1) (hc : 0<c) (hc1 : c<1)
    (hfirst : edge a c b) (hlast : edge c a b) :
    FourTermsModel.endpointFamilies a c b ∨ FourTermsModel.endpointFamilies c a b := by
  obtain ⟨f,hf,hlo⟩ := hfirst
  obtain ⟨g,hg,hhi⟩ := hlast
  rcases hlo with h0 | h1 <;> rcases hhi with k0 | k1
  · exact (not_both_missing ha ha1 hc hc1 (missing ha ha1 hf h0) (missing hc hc1 hg k0)).elim
  · exact Or.inl (omitted_family (missing ha ha1 hf h0) hg k1)
  · exact Or.inr (omitted_family (missing hc hc1 hg k0) hf h1)
  · exact Or.inl (both_family (double ha ha1 hc hc1 hf hg (by linarith)) hf h1)

theorem eliminate {a c b : ℝ} (ha : 0<a) (ha1 : a<1) (hc : 0<c) (hc1 : c<1)
    (hfirst : edge a c b) (hlast : edge c a b)
    (hforward : FourTermsModel.collisionPatterns a c b)
    (hbackward : FourTermsModel.collisionPatterns c a b) :
    c=a ∧ b=1-a+a^2 ∧ FourTermsModel.exceptionalRoot a=0 := by
  rcases orient ha ha1 hc hc1 hfirst hlast with h | h
  · exact FourTermsModel.eliminate ha ha1 h hforward
  · obtain ⟨he,hb,hm⟩ := FourTermsModel.eliminate hc hc1 h hbackward
    subst c
    exact ⟨rfl,hb,hm⟩

end TwoThreeEndpoints

namespace TwoThreeEndpoints

open FourTermsModel

private lemma edgeRow {a c b : ℝ} (ha : 0<a) (ha1 : a<1) (hb : 0≤b) (he : fiber0_0 a c b=0) : edge a c b := by
  have hp := mul_pos ha (sub_pos.mpr ha1)
  simp only [fiber0_0,mul_eq_zero,or_assoc] at he
  rcases he with h | h | h | h | h | h | h | h
  · exact ⟨0,Or.inl rfl,Or.inl (by linarith)⟩
  · exact ⟨1-c,Or.inr (Or.inr rfl),Or.inl (by linarith)⟩
  · exact ⟨0,Or.inl rfl,Or.inr (by linarith)⟩
  · exact ⟨1-c,Or.inr (Or.inr rfl),Or.inr (by linarith)⟩
  · exact ⟨c,Or.inr (Or.inl rfl),Or.inl (by linarith)⟩
  · exfalso; linarith
  · exact ⟨c,Or.inr (Or.inl rfl),Or.inr (by linarith)⟩
  · exfalso; linarith

theorem edge_of_model {a c b : ℝ} (ha : 0<a) (ha1 : a<1) (hb : 0≤b)
    (hf : collisionPatterns a c b) : edge a c b := by
  apply edgeRow ha ha1 hb
  rcases hf with hf | hf | hf | hf | hf <;> exact hf.1

private lemma reflect0 {a c b : ℝ} (h : rows0 a c b) : rows0 c a b := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · convert h5 using 1 <;> unfold fiber0_0 fiber0_5 <;> ac_rfl
  · convert h4 using 1 <;> unfold fiber0_1 fiber0_4 <;> ac_rfl
  · convert h3 using 1 <;> unfold fiber0_2 fiber0_3 <;> ac_rfl
  · convert h2 using 1 <;> unfold fiber0_3 fiber0_2 <;> ac_rfl
  · convert h1 using 1 <;> unfold fiber0_4 fiber0_1 <;> ac_rfl
  · convert h0 using 1 <;> unfold fiber0_5 fiber0_0 <;> ac_rfl

private lemma reflect1 {a c b : ℝ} (h : rows1 a c b) : rows2 c a b := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · convert h4 using 1 <;> unfold fiber2_0 fiber1_4 <;> ac_rfl
  · convert h3 using 1 <;> unfold fiber2_1 fiber1_3 <;> ac_rfl
  · convert h1 using 1 <;> unfold fiber2_2 fiber1_1 <;> ac_rfl
  · convert h2 using 1 <;> unfold fiber2_3 fiber1_2 <;> ac_rfl
  · convert h0 using 1 <;> unfold fiber2_4 fiber1_0 <;> ac_rfl

private lemma reflect2 {a c b : ℝ} (h : rows2 a c b) : rows1 c a b := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · convert h4 using 1 <;> unfold fiber1_0 fiber2_4 <;> ac_rfl
  · convert h2 using 1 <;> unfold fiber1_1 fiber2_2 <;> ac_rfl
  · convert h3 using 1 <;> unfold fiber1_2 fiber2_3 <;> ac_rfl
  · convert h1 using 1 <;> unfold fiber1_3 fiber2_1 <;> ac_rfl
  · convert h0 using 1 <;> unfold fiber1_4 fiber2_0 <;> ac_rfl

private lemma reflect3 {a c b : ℝ} (h : rows3 a c b) : rows3 c a b := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨?_ , ?_ , ?_ , ?_ ⟩
  · convert h3 using 1 <;> unfold fiber3_0 fiber3_3 <;> ac_rfl
  · convert h2 using 1 <;> unfold fiber3_1 fiber3_2 <;> ac_rfl
  · convert h1 using 1 <;> unfold fiber3_2 fiber3_1 <;> ac_rfl
  · convert h0 using 1 <;> unfold fiber3_3 fiber3_0 <;> ac_rfl

private lemma reflect4 {a c b : ℝ} (h : rows4 a c b) : rows4 c a b := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · convert h4 using 1 <;> unfold fiber4_0 fiber4_4 <;> ac_rfl
  · convert h3 using 1 <;> unfold fiber4_1 fiber4_3 <;> ac_rfl
  · convert h2 using 1 <;> unfold fiber4_2 <;> ac_rfl
  · convert h1 using 1 <;> unfold fiber4_3 fiber4_1 <;> ac_rfl
  · convert h0 using 1 <;> unfold fiber4_4 fiber4_0 <;> ac_rfl

theorem reflect {a c b : ℝ} (h : collisionPatterns a c b) : collisionPatterns c a b := by
  rcases h with h | h | h | h | h
  · exact Or.inl (reflect0 h)
  · exact Or.inr (Or.inr (Or.inl (reflect1 h)))
  · exact Or.inr (Or.inl (reflect2 h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (reflect3 h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (reflect4 h))))

theorem force_cubic {a c b : ℝ} (ha : 0<a) (ha1 : a<1) (hc : 0<c) (hc1 : c<1) (hb : 0≤b)
    (h : collisionPatterns a c b) :
    c=a ∧ b=1-a+a^2 ∧ exceptionalRoot a=0 := by
  have hr := reflect h
  exact eliminate ha ha1 hc hc1 (edge_of_model ha ha1 hb h) (edge_of_model hc hc1 hb hr) h hr

end TwoThreeEndpoints

/- The six fractional cross sums of a two-by-three coefficient configuration. -/

open Polynomial Finset Mathoverflow339137
open scoped Polynomial

namespace CollisionPatterns

private def Balanced (r s k t : ℕ) (a c b : ℝ) : Prop :=
  ∀ n, (r+r=n ∨ r+k=n ∨ r+t=n ∨ s+r=n ∨ s+k=n ∨ s+t=n) →
    ∃ x y u v w : ℝ,
      (x=0 ∨ x=a) ∧ (y=0 ∨ y=c) ∧ (u=0 ∨ u=1-a) ∧ (v=0 ∨ v=b) ∧ (w=0 ∨ w=1-c) ∧
      (r+r=n → x=0 ∧ u=0) ∧ (r+k=n → x=0 ∧ v=0 ∧ u=0) ∧
      (r+t=n → x=0 ∧ w=0 ∧ u=0 ∧ y=0) ∧ (s+r=n → y=0 ∧ u=0 ∧ x=0 ∧ w=0) ∧
      (s+k=n → y=0 ∧ v=0 ∧ w=0) ∧ (s+t=n → y=0 ∧ w=0) ∧
      (if r+r=n then a*(1-a) else 0) + (if r+k=n then a*b else 0) +
      (if r+t=n then a*(1-c) else 0) + (if s+r=n then c*(1-a) else 0) +
      (if s+k=n then c*b else 0) + (if s+t=n then c*(1-c) else 0) + x+y+u+v+w = 1

private lemma balance {P Q : ℝ[X]} {r s k t : ℕ} {a c b : ℝ}
    (pm : P.Monic) (qm : Q.Monic) (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i) (prod : IsZeroOne (P*Q))
    (rpos : 0 < r) (rs : r < s) (rk : r < k) (kt : k < t)
    (sd : s ≤ P.natDegree) (td : t ≤ Q.natDegree) (mirror : P.natDegree-s=Q.natDegree-t)
    (hA : ∀ i, i ∈ ({r,s} : Finset ℕ) ↔ P.coeff i ≠ 0 ∧ P.coeff i ≠ 1)
    (hB : ∀ j, j ∈ ({r,k,t} : Finset ℕ) ↔ Q.coeff j ≠ 0 ∧ Q.coeff j ≠ 1)
    (pr : P.coeff r=a) (ps : P.coeff s=c) (qr : Q.coeff r=1-a)
    (qk : Q.coeff k=b) (qt : Q.coeff t=1-c)
    : Balanced r s k t a c b := by
  intro n hit
  classical
  have ar : r ∈ ({r,s}:Finset ℕ) := by simp
  have as_ : s ∈ ({r,s}:Finset ℕ) := by simp
  have br : r ∈ ({r,k,t}:Finset ℕ) := by simp
  have bk : k ∈ ({r,k,t}:Finset ℕ) := by simp
  have bt : t ∈ ({r,k,t}:Finset ℕ) := by simp
  have nonempty : ∃ i ∈ ({r,s}:Finset ℕ), ∃ j ∈ ({r,k,t}:Finset ℕ), i+j=n := by
    rcases hit with h|h|h|h|h|h
    exacts [⟨r,ar,r,br,h⟩, ⟨r,ar,k,bk,h⟩, ⟨r,ar,t,bt,h⟩, ⟨s,as_,r,br,h⟩,
      ⟨s,as_,k,bk,h⟩, ⟨s,as_,t,bt,h⟩]
  obtain ⟨L,hL,R,hR,lInfo,rInfo,eq⟩ := CollisionFiber.decompose hA hB pn qn prod nonempty
  let l (i : ℕ) : ℝ := if i ∈ L then P.coeff i else 0
  let z (j : ℕ) : ℝ := if j ∈ R then Q.coeff j else 0
  have lChoice (i : ℕ) : l i=0 ∨ l i=P.coeff i := by by_cases h:i∈L <;> simp [l,h]
  have zChoice (j : ℕ) : z j=0 ∨ z j=Q.coeff j := by by_cases h:j∈R <;> simp [z,h]
  have occupied {i j : ℕ} (hi : i∈({r,s}:Finset ℕ)) (hj : j∈({r,k,t}:Finset ℕ))
      (e : i+j=n) : l i=0 ∧ z j=0 := by
    have left : i ∉ L := fun h => (lInfo i h).2.2 (by rwa [show n-i=j by omega])
    have right : j ∉ R := fun h => (rInfo j h).2.2 (by rwa [show n-j=i by omega])
    simp [l,z,left,right]
  have swapped : IsZeroOne (Q*P) := by rwa [mul_comm]
  have forbidLowerR {j : ℕ} (hj : j∈({r,k,t}:Finset ℕ)) (positive : 0 < j) (e : r+j=n) : z r=0 := by
    have notPicked := CollisionFiber.exclude_lower_singleton p0 q0 pn qn prod
      (fun j hj => (rInfo j hj).2.1) e positive ((hB j).mp hj).1
    simp [z,notPicked]
  have forbidLowerL {i : ℕ} (hi : i∈({r,s}:Finset ℕ)) (positive : 0 < i) (e : i+r=n) : l r=0 := by
    have notPicked := CollisionFiber.exclude_lower_singleton q0 p0 qn pn swapped
      (fun i hi => (lInfo i hi).2.1) (show r+i=n by omega) positive ((hA i).mp hi).1
    simp [l,notPicked]
  have forbidUpperR {j : ℕ} (hj : j∈({r,k,t}:Finset ℕ)) (lt : j < t) (e : s+j=n) : z t=0 := by
    have notPicked := CollisionFiber.exclude_upper_singleton pm qm pn qn prod
      (fun j hj => ⟨(rInfo j hj).1,(rInfo j hj).2.1⟩) sd td mirror e lt ((hB j).mp hj).1
    simp [z,notPicked]
  have forbidUpperL {i : ℕ} (hi : i∈({r,s}:Finset ℕ)) (lt : i < s) (e : i+t=n) : l s=0 := by
    have notPicked := CollisionFiber.exclude_upper_singleton qm pm qn pn swapped
      (fun i hi => ⟨(lInfo i hi).1,(lInfo i hi).2.1⟩) td sd mirror.symm (show t+i=n by omega) lt ((hA i).mp hi).1
    simp [l,notPicked]
  refine ⟨l r,l s,z r,z k,z t, by simpa only [pr] using lChoice r,
    by simpa only [ps] using lChoice s, by simpa only [qr] using zChoice r,
    by simpa only [qk] using zChoice k, by simpa only [qt] using zChoice t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact occupied ar br
  · intro e
    exact ⟨(occupied ar bk e).1,(occupied ar bk e).2,forbidLowerR bk (by omega) e⟩
  · intro e
    exact ⟨(occupied ar bt e).1,(occupied ar bt e).2,forbidLowerR bt (by omega) e,forbidUpperL ar rs e⟩
  · intro e
    exact ⟨(occupied as_ br e).1,(occupied as_ br e).2,forbidLowerL as_ (by omega) e,forbidUpperR br (by omega) e⟩
  · intro e
    exact ⟨(occupied as_ bk e).1,(occupied as_ bk e).2,forbidUpperR bk kt e⟩
  · exact occupied as_ bt
  · have ders : r ∉ ({s}:Finset ℕ) := by simpa using rs.ne
    have derk : r ∉ ({k,t}:Finset ℕ) := by simp [rk.ne,(rk.trans kt).ne]
    have dekt : k ∉ ({t}:Finset ℕ) := by simpa using kt.ne
    rw [CollisionFiber.subset_sum_choices hL, CollisionFiber.subset_sum_choices hR,
      sum_filter, sum_product] at eq
    simp only [sum_insert ders, sum_insert derk, sum_insert dekt, sum_singleton,
      pr,ps,qr,qk,qt] at eq
    dsimp only [l,z]
    rw [pr,ps,qr,qk,qt]
    linarith only [eq]

private lemma pattern0 {r s k t : ℕ} {a c b : ℝ}
    (rs : r<s) (rk : r<k) (kt : k<t)
    (shape0 : s≠k) (shape1 : s+k≠r+t) (shape2 : s≠t)
    (bal : Balanced r s k t a c b) : FourTermsModel.rows0 a c b := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (r+r) (by omega)
    have h0 : r+r = r+r := by omega
    have h1 : r+k ≠ r+r := by omega
    have h2 : r+t ≠ r+r := by omega
    have h3 : s+r ≠ r+r := by omega
    have h4 : s+k ≠ r+r := by omega
    have h5 : s+t ≠ r+r := by omega
    simp only [if_pos h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v0_x,v0_u⟩ := e0 h0
    rcases cy with cy | cy <;> rcases cv with cv | cv <;> rcases cw with cw | cw
    · have vanishes : a*(1-a) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber0_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber0_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + b - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber0_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + b + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber0_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber0_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber0_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c + b - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber0_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c + b + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber0_0, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (r+k) (by omega)
    have h0 : r+r ≠ r+k := by omega
    have h1 : r+k = r+k := by omega
    have h2 : r+t ≠ r+k := by omega
    have h3 : s+r ≠ r+k := by omega
    have h4 : s+k ≠ r+k := by omega
    have h5 : s+t ≠ r+k := by omega
    simp only [if_neg h0, if_pos h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v1_x,v1_v,v1_u⟩ := e1 h1
    rcases cy with cy | cy <;> rcases cw with cw | cw
    · have vanishes : a*b - 1 = 0 := by linarith only [eq,v1_x,cy,v1_u,v1_v,cw]
      simp only [FourTermsModel.fiber0_1, vanishes, mul_zero, zero_mul]
    · have vanishes : a*b + (1-c) - 1 = 0 := by linarith only [eq,v1_x,cy,v1_u,v1_v,cw]
      simp only [FourTermsModel.fiber0_1, vanishes, mul_zero, zero_mul]
    · have vanishes : a*b + c - 1 = 0 := by linarith only [eq,v1_x,cy,v1_u,v1_v,cw]
      simp only [FourTermsModel.fiber0_1, vanishes, mul_zero, zero_mul]
    · have vanishes : a*b + c + (1-c) - 1 = 0 := by linarith only [eq,v1_x,cy,v1_u,v1_v,cw]
      simp only [FourTermsModel.fiber0_1, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (r+t) (by omega)
    have h0 : r+r ≠ r+t := by omega
    have h1 : r+k ≠ r+t := by omega
    have h2 : r+t = r+t := by omega
    have h3 : s+r ≠ r+t := by omega
    have h4 : s+k ≠ r+t := by omega
    have h5 : s+t ≠ r+t := by omega
    simp only [if_neg h0, if_neg h1, if_pos h2, if_neg h3, if_neg h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v2_x,v2_w,v2_u,v2_y⟩ := e2 h2
    rcases cv with cv | cv
    · have vanishes : a*(1-c) - 1 = 0 := by linarith only [eq,v2_x,v2_y,v2_u,cv,v2_w]
      simp only [FourTermsModel.fiber0_2, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-c) + b - 1 = 0 := by linarith only [eq,v2_x,v2_y,v2_u,cv,v2_w]
      simp only [FourTermsModel.fiber0_2, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (s+r) (by omega)
    have h0 : r+r ≠ s+r := by omega
    have h1 : r+k ≠ s+r := by omega
    have h2 : r+t ≠ s+r := by omega
    have h3 : s+r = s+r := by omega
    have h4 : s+k ≠ s+r := by omega
    have h5 : s+t ≠ s+r := by omega
    simp only [if_neg h0, if_neg h1, if_neg h2, if_pos h3, if_neg h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v3_y,v3_u,v3_x,v3_w⟩ := e3 h3
    rcases cv with cv | cv
    · have vanishes : c*(1-a) - 1 = 0 := by linarith only [eq,v3_x,v3_y,v3_u,cv,v3_w]
      simp only [FourTermsModel.fiber0_3, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-a) + b - 1 = 0 := by linarith only [eq,v3_x,v3_y,v3_u,cv,v3_w]
      simp only [FourTermsModel.fiber0_3, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (s+k) (by omega)
    have h0 : r+r ≠ s+k := by omega
    have h1 : r+k ≠ s+k := by omega
    have h2 : r+t ≠ s+k := by omega
    have h3 : s+r ≠ s+k := by omega
    have h4 : s+k = s+k := by omega
    have h5 : s+t ≠ s+k := by omega
    simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v4_y,v4_v,v4_w⟩ := e4 h4
    rcases cx with cx | cx <;> rcases cu with cu | cu
    · have vanishes : c*b - 1 = 0 := by linarith only [eq,cx,v4_y,cu,v4_v,v4_w]
      simp only [FourTermsModel.fiber0_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*b + (1-a) - 1 = 0 := by linarith only [eq,cx,v4_y,cu,v4_v,v4_w]
      simp only [FourTermsModel.fiber0_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*b + a - 1 = 0 := by linarith only [eq,cx,v4_y,cu,v4_v,v4_w]
      simp only [FourTermsModel.fiber0_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*b + a + (1-a) - 1 = 0 := by linarith only [eq,cx,v4_y,cu,v4_v,v4_w]
      simp only [FourTermsModel.fiber0_4, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (s+t) (by omega)
    have h0 : r+r ≠ s+t := by omega
    have h1 : r+k ≠ s+t := by omega
    have h2 : r+t ≠ s+t := by omega
    have h3 : s+r ≠ s+t := by omega
    have h4 : s+k ≠ s+t := by omega
    have h5 : s+t = s+t := by omega
    simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v5_y,v5_w⟩ := e5 h5
    rcases cx with cx | cx <;> rcases cu with cu | cu <;> rcases cv with cv | cv
    · have vanishes : c*(1-c) - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber0_5, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber0_5, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + (1-a) - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber0_5, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + (1-a) + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber0_5, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber0_5, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber0_5, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a + (1-a) - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber0_5, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a + (1-a) + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber0_5, vanishes, mul_zero, zero_mul]

private lemma pattern1 {r s k t : ℕ} {a c b : ℝ}
    (rs : r<s) (rk : r<k) (kt : k<t)
    (shape0 : s=k) (shape1 : s+k≠r+t)
    (bal : Balanced r s k t a c b) : FourTermsModel.rows1 a c b := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (r+r) (by omega)
    have h0 : r+r = r+r := by omega
    have h1 : r+k ≠ r+r := by omega
    have h2 : r+t ≠ r+r := by omega
    have h3 : s+r ≠ r+r := by omega
    have h4 : s+k ≠ r+r := by omega
    have h5 : s+t ≠ r+r := by omega
    simp only [if_pos h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v0_x,v0_u⟩ := e0 h0
    rcases cy with cy | cy <;> rcases cv with cv | cv <;> rcases cw with cw | cw
    · have vanishes : a*(1-a) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber1_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber1_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + b - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber1_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + b + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber1_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber1_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber1_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c + b - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber1_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c + b + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber1_0, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (r+k) (by omega)
    have h0 : r+r ≠ r+k := by omega
    have h1 : r+k = r+k := by omega
    have h2 : r+t ≠ r+k := by omega
    have h3 : s+r = r+k := by omega
    have h4 : s+k ≠ r+k := by omega
    have h5 : s+t ≠ r+k := by omega
    simp only [if_neg h0, if_pos h1, if_neg h2, if_pos h3, if_neg h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v1_x,v1_v,v1_u⟩ := e1 h1
    obtain ⟨v3_y,v3_u,v3_x,v3_w⟩ := e3 h3
    have vanishes : a*b + c*(1-a) - 1 = 0 := by linarith only [eq,v3_x,v3_y,v3_u,v1_v,v3_w]
    simp only [FourTermsModel.fiber1_1, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (r+t) (by omega)
    have h0 : r+r ≠ r+t := by omega
    have h1 : r+k ≠ r+t := by omega
    have h2 : r+t = r+t := by omega
    have h3 : s+r ≠ r+t := by omega
    have h4 : s+k ≠ r+t := by omega
    have h5 : s+t ≠ r+t := by omega
    simp only [if_neg h0, if_neg h1, if_pos h2, if_neg h3, if_neg h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v2_x,v2_w,v2_u,v2_y⟩ := e2 h2
    rcases cv with cv | cv
    · have vanishes : a*(1-c) - 1 = 0 := by linarith only [eq,v2_x,v2_y,v2_u,cv,v2_w]
      simp only [FourTermsModel.fiber1_2, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-c) + b - 1 = 0 := by linarith only [eq,v2_x,v2_y,v2_u,cv,v2_w]
      simp only [FourTermsModel.fiber1_2, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (s+k) (by omega)
    have h0 : r+r ≠ s+k := by omega
    have h1 : r+k ≠ s+k := by omega
    have h2 : r+t ≠ s+k := by omega
    have h3 : s+r ≠ s+k := by omega
    have h4 : s+k = s+k := by omega
    have h5 : s+t ≠ s+k := by omega
    simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v4_y,v4_v,v4_w⟩ := e4 h4
    rcases cx with cx | cx <;> rcases cu with cu | cu
    · have vanishes : c*b - 1 = 0 := by linarith only [eq,cx,v4_y,cu,v4_v,v4_w]
      simp only [FourTermsModel.fiber1_3, vanishes, mul_zero, zero_mul]
    · have vanishes : c*b + (1-a) - 1 = 0 := by linarith only [eq,cx,v4_y,cu,v4_v,v4_w]
      simp only [FourTermsModel.fiber1_3, vanishes, mul_zero, zero_mul]
    · have vanishes : c*b + a - 1 = 0 := by linarith only [eq,cx,v4_y,cu,v4_v,v4_w]
      simp only [FourTermsModel.fiber1_3, vanishes, mul_zero, zero_mul]
    · have vanishes : c*b + a + (1-a) - 1 = 0 := by linarith only [eq,cx,v4_y,cu,v4_v,v4_w]
      simp only [FourTermsModel.fiber1_3, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (s+t) (by omega)
    have h0 : r+r ≠ s+t := by omega
    have h1 : r+k ≠ s+t := by omega
    have h2 : r+t ≠ s+t := by omega
    have h3 : s+r ≠ s+t := by omega
    have h4 : s+k ≠ s+t := by omega
    have h5 : s+t = s+t := by omega
    simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v5_y,v5_w⟩ := e5 h5
    rcases cx with cx | cx <;> rcases cu with cu | cu <;> rcases cv with cv | cv
    · have vanishes : c*(1-c) - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber1_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber1_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + (1-a) - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber1_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + (1-a) + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber1_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber1_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber1_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a + (1-a) - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber1_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a + (1-a) + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber1_4, vanishes, mul_zero, zero_mul]

private lemma pattern2 {r s k t : ℕ} {a c b : ℝ}
    (rs : r<s) (rk : r<k) (kt : k<t)
    (shape0 : s≠k) (shape1 : s+k=r+t)
    (bal : Balanced r s k t a c b) : FourTermsModel.rows2 a c b := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (r+r) (by omega)
    have h0 : r+r = r+r := by omega
    have h1 : r+k ≠ r+r := by omega
    have h2 : r+t ≠ r+r := by omega
    have h3 : s+r ≠ r+r := by omega
    have h4 : s+k ≠ r+r := by omega
    have h5 : s+t ≠ r+r := by omega
    simp only [if_pos h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v0_x,v0_u⟩ := e0 h0
    rcases cy with cy | cy <;> rcases cv with cv | cv <;> rcases cw with cw | cw
    · have vanishes : a*(1-a) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber2_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber2_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + b - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber2_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + b + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber2_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber2_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber2_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c + b - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber2_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c + b + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber2_0, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (r+k) (by omega)
    have h0 : r+r ≠ r+k := by omega
    have h1 : r+k = r+k := by omega
    have h2 : r+t ≠ r+k := by omega
    have h3 : s+r ≠ r+k := by omega
    have h4 : s+k ≠ r+k := by omega
    have h5 : s+t ≠ r+k := by omega
    simp only [if_neg h0, if_pos h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v1_x,v1_v,v1_u⟩ := e1 h1
    rcases cy with cy | cy <;> rcases cw with cw | cw
    · have vanishes : a*b - 1 = 0 := by linarith only [eq,v1_x,cy,v1_u,v1_v,cw]
      simp only [FourTermsModel.fiber2_1, vanishes, mul_zero, zero_mul]
    · have vanishes : a*b + (1-c) - 1 = 0 := by linarith only [eq,v1_x,cy,v1_u,v1_v,cw]
      simp only [FourTermsModel.fiber2_1, vanishes, mul_zero, zero_mul]
    · have vanishes : a*b + c - 1 = 0 := by linarith only [eq,v1_x,cy,v1_u,v1_v,cw]
      simp only [FourTermsModel.fiber2_1, vanishes, mul_zero, zero_mul]
    · have vanishes : a*b + c + (1-c) - 1 = 0 := by linarith only [eq,v1_x,cy,v1_u,v1_v,cw]
      simp only [FourTermsModel.fiber2_1, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (r+t) (by omega)
    have h0 : r+r ≠ r+t := by omega
    have h1 : r+k ≠ r+t := by omega
    have h2 : r+t = r+t := by omega
    have h3 : s+r ≠ r+t := by omega
    have h4 : s+k = r+t := by omega
    have h5 : s+t ≠ r+t := by omega
    simp only [if_neg h0, if_neg h1, if_pos h2, if_neg h3, if_pos h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v2_x,v2_w,v2_u,v2_y⟩ := e2 h2
    obtain ⟨v4_y,v4_v,v4_w⟩ := e4 h4
    have vanishes : a*(1-c) + c*b - 1 = 0 := by linarith only [eq,v2_x,v4_y,v2_u,v4_v,v4_w]
    simp only [FourTermsModel.fiber2_2, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (s+r) (by omega)
    have h0 : r+r ≠ s+r := by omega
    have h1 : r+k ≠ s+r := by omega
    have h2 : r+t ≠ s+r := by omega
    have h3 : s+r = s+r := by omega
    have h4 : s+k ≠ s+r := by omega
    have h5 : s+t ≠ s+r := by omega
    simp only [if_neg h0, if_neg h1, if_neg h2, if_pos h3, if_neg h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v3_y,v3_u,v3_x,v3_w⟩ := e3 h3
    rcases cv with cv | cv
    · have vanishes : c*(1-a) - 1 = 0 := by linarith only [eq,v3_x,v3_y,v3_u,cv,v3_w]
      simp only [FourTermsModel.fiber2_3, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-a) + b - 1 = 0 := by linarith only [eq,v3_x,v3_y,v3_u,cv,v3_w]
      simp only [FourTermsModel.fiber2_3, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (s+t) (by omega)
    have h0 : r+r ≠ s+t := by omega
    have h1 : r+k ≠ s+t := by omega
    have h2 : r+t ≠ s+t := by omega
    have h3 : s+r ≠ s+t := by omega
    have h4 : s+k ≠ s+t := by omega
    have h5 : s+t = s+t := by omega
    simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v5_y,v5_w⟩ := e5 h5
    rcases cx with cx | cx <;> rcases cu with cu | cu <;> rcases cv with cv | cv
    · have vanishes : c*(1-c) - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber2_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber2_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + (1-a) - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber2_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + (1-a) + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber2_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber2_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber2_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a + (1-a) - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber2_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a + (1-a) + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber2_4, vanishes, mul_zero, zero_mul]

private lemma pattern3 {r s k t : ℕ} {a c b : ℝ}
    (rs : r<s) (rk : r<k) (kt : k<t)
    (shape0 : s=k) (shape1 : s+k=r+t)
    (bal : Balanced r s k t a c b) : FourTermsModel.rows3 a c b := by
  refine ⟨?_ , ?_ , ?_ , ?_ ⟩
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (r+r) (by omega)
    have h0 : r+r = r+r := by omega
    have h1 : r+k ≠ r+r := by omega
    have h2 : r+t ≠ r+r := by omega
    have h3 : s+r ≠ r+r := by omega
    have h4 : s+k ≠ r+r := by omega
    have h5 : s+t ≠ r+r := by omega
    simp only [if_pos h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v0_x,v0_u⟩ := e0 h0
    rcases cy with cy | cy <;> rcases cv with cv | cv <;> rcases cw with cw | cw
    · have vanishes : a*(1-a) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber3_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber3_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + b - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber3_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + b + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber3_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber3_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber3_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c + b - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber3_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c + b + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber3_0, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (r+k) (by omega)
    have h0 : r+r ≠ r+k := by omega
    have h1 : r+k = r+k := by omega
    have h2 : r+t ≠ r+k := by omega
    have h3 : s+r = r+k := by omega
    have h4 : s+k ≠ r+k := by omega
    have h5 : s+t ≠ r+k := by omega
    simp only [if_neg h0, if_pos h1, if_neg h2, if_pos h3, if_neg h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v1_x,v1_v,v1_u⟩ := e1 h1
    obtain ⟨v3_y,v3_u,v3_x,v3_w⟩ := e3 h3
    have vanishes : a*b + c*(1-a) - 1 = 0 := by linarith only [eq,v3_x,v3_y,v3_u,v1_v,v3_w]
    simp only [FourTermsModel.fiber3_1, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (r+t) (by omega)
    have h0 : r+r ≠ r+t := by omega
    have h1 : r+k ≠ r+t := by omega
    have h2 : r+t = r+t := by omega
    have h3 : s+r ≠ r+t := by omega
    have h4 : s+k = r+t := by omega
    have h5 : s+t ≠ r+t := by omega
    simp only [if_neg h0, if_neg h1, if_pos h2, if_neg h3, if_pos h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v2_x,v2_w,v2_u,v2_y⟩ := e2 h2
    obtain ⟨v4_y,v4_v,v4_w⟩ := e4 h4
    have vanishes : a*(1-c) + c*b - 1 = 0 := by linarith only [eq,v2_x,v4_y,v2_u,v4_v,v4_w]
    simp only [FourTermsModel.fiber3_2, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (s+t) (by omega)
    have h0 : r+r ≠ s+t := by omega
    have h1 : r+k ≠ s+t := by omega
    have h2 : r+t ≠ s+t := by omega
    have h3 : s+r ≠ s+t := by omega
    have h4 : s+k ≠ s+t := by omega
    have h5 : s+t = s+t := by omega
    simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v5_y,v5_w⟩ := e5 h5
    rcases cx with cx | cx <;> rcases cu with cu | cu <;> rcases cv with cv | cv
    · have vanishes : c*(1-c) - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber3_3, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber3_3, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + (1-a) - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber3_3, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + (1-a) + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber3_3, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber3_3, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber3_3, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a + (1-a) - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber3_3, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a + (1-a) + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber3_3, vanishes, mul_zero, zero_mul]

private lemma pattern4 {r s k t : ℕ} {a c b : ℝ}
    (rs : r<s) (rk : r<k) (kt : k<t)
    (shape0 : s=t)
    (bal : Balanced r s k t a c b) : FourTermsModel.rows4 a c b := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (r+r) (by omega)
    have h0 : r+r = r+r := by omega
    have h1 : r+k ≠ r+r := by omega
    have h2 : r+t ≠ r+r := by omega
    have h3 : s+r ≠ r+r := by omega
    have h4 : s+k ≠ r+r := by omega
    have h5 : s+t ≠ r+r := by omega
    simp only [if_pos h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v0_x,v0_u⟩ := e0 h0
    rcases cy with cy | cy <;> rcases cv with cv | cv <;> rcases cw with cw | cw
    · have vanishes : a*(1-a) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber4_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber4_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + b - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber4_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + b + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber4_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber4_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber4_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c + b - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber4_0, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-a) + c + b + (1-c) - 1 = 0 := by linarith only [eq,v0_x,cy,v0_u,cv,cw]
      simp only [FourTermsModel.fiber4_0, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (r+k) (by omega)
    have h0 : r+r ≠ r+k := by omega
    have h1 : r+k = r+k := by omega
    have h2 : r+t ≠ r+k := by omega
    have h3 : s+r ≠ r+k := by omega
    have h4 : s+k ≠ r+k := by omega
    have h5 : s+t ≠ r+k := by omega
    simp only [if_neg h0, if_pos h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v1_x,v1_v,v1_u⟩ := e1 h1
    rcases cy with cy | cy <;> rcases cw with cw | cw
    · have vanishes : a*b - 1 = 0 := by linarith only [eq,v1_x,cy,v1_u,v1_v,cw]
      simp only [FourTermsModel.fiber4_1, vanishes, mul_zero, zero_mul]
    · have vanishes : a*b + (1-c) - 1 = 0 := by linarith only [eq,v1_x,cy,v1_u,v1_v,cw]
      simp only [FourTermsModel.fiber4_1, vanishes, mul_zero, zero_mul]
    · have vanishes : a*b + c - 1 = 0 := by linarith only [eq,v1_x,cy,v1_u,v1_v,cw]
      simp only [FourTermsModel.fiber4_1, vanishes, mul_zero, zero_mul]
    · have vanishes : a*b + c + (1-c) - 1 = 0 := by linarith only [eq,v1_x,cy,v1_u,v1_v,cw]
      simp only [FourTermsModel.fiber4_1, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (r+t) (by omega)
    have h0 : r+r ≠ r+t := by omega
    have h1 : r+k ≠ r+t := by omega
    have h2 : r+t = r+t := by omega
    have h3 : s+r = r+t := by omega
    have h4 : s+k ≠ r+t := by omega
    have h5 : s+t ≠ r+t := by omega
    simp only [if_neg h0, if_neg h1, if_pos h2, if_pos h3, if_neg h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v2_x,v2_w,v2_u,v2_y⟩ := e2 h2
    obtain ⟨v3_y,v3_u,v3_x,v3_w⟩ := e3 h3
    rcases cv with cv | cv
    · have vanishes : a*(1-c) + c*(1-a) - 1 = 0 := by linarith only [eq,v3_x,v3_y,v3_u,cv,v3_w]
      simp only [FourTermsModel.fiber4_2, vanishes, mul_zero, zero_mul]
    · have vanishes : a*(1-c) + c*(1-a) + b - 1 = 0 := by linarith only [eq,v3_x,v3_y,v3_u,cv,v3_w]
      simp only [FourTermsModel.fiber4_2, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (s+k) (by omega)
    have h0 : r+r ≠ s+k := by omega
    have h1 : r+k ≠ s+k := by omega
    have h2 : r+t ≠ s+k := by omega
    have h3 : s+r ≠ s+k := by omega
    have h4 : s+k = s+k := by omega
    have h5 : s+t ≠ s+k := by omega
    simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_neg h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v4_y,v4_v,v4_w⟩ := e4 h4
    rcases cx with cx | cx <;> rcases cu with cu | cu
    · have vanishes : c*b - 1 = 0 := by linarith only [eq,cx,v4_y,cu,v4_v,v4_w]
      simp only [FourTermsModel.fiber4_3, vanishes, mul_zero, zero_mul]
    · have vanishes : c*b + (1-a) - 1 = 0 := by linarith only [eq,cx,v4_y,cu,v4_v,v4_w]
      simp only [FourTermsModel.fiber4_3, vanishes, mul_zero, zero_mul]
    · have vanishes : c*b + a - 1 = 0 := by linarith only [eq,cx,v4_y,cu,v4_v,v4_w]
      simp only [FourTermsModel.fiber4_3, vanishes, mul_zero, zero_mul]
    · have vanishes : c*b + a + (1-a) - 1 = 0 := by linarith only [eq,cx,v4_y,cu,v4_v,v4_w]
      simp only [FourTermsModel.fiber4_3, vanishes, mul_zero, zero_mul]
  · obtain ⟨x,y,u,v,w,cx,cy,cu,cv,cw,e0,e1,e2,e3,e4,e5,eq⟩ := bal (s+t) (by omega)
    have h0 : r+r ≠ s+t := by omega
    have h1 : r+k ≠ s+t := by omega
    have h2 : r+t ≠ s+t := by omega
    have h3 : s+r ≠ s+t := by omega
    have h4 : s+k ≠ s+t := by omega
    have h5 : s+t = s+t := by omega
    simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5, if_true, if_false, zero_add, add_zero] at eq
    obtain ⟨v5_y,v5_w⟩ := e5 h5
    rcases cx with cx | cx <;> rcases cu with cu | cu <;> rcases cv with cv | cv
    · have vanishes : c*(1-c) - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber4_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber4_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + (1-a) - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber4_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + (1-a) + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber4_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber4_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber4_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a + (1-a) - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber4_4, vanishes, mul_zero, zero_mul]
    · have vanishes : c*(1-c) + a + (1-a) + b - 1 = 0 := by linarith only [eq,cx,v5_y,cu,cv,v5_w]
      simp only [FourTermsModel.fiber4_4, vanishes, mul_zero, zero_mul]

theorem of_polynomials {P Q : ℝ[X]} {r s k t : ℕ} {a c b : ℝ}
    (pm : P.Monic) (qm : Q.Monic) (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i) (prod : IsZeroOne (P*Q))
    (rpos : 0 < r) (rs : r < s) (rk : r < k) (kt : k < t)
    (sd : s ≤ P.natDegree) (td : t ≤ Q.natDegree) (mirror : P.natDegree-s=Q.natDegree-t)
    (hA : ∀ i, i ∈ ({r,s} : Finset ℕ) ↔ P.coeff i ≠ 0 ∧ P.coeff i ≠ 1)
    (hB : ∀ j, j ∈ ({r,k,t} : Finset ℕ) ↔ Q.coeff j ≠ 0 ∧ Q.coeff j ≠ 1)
    (pr : P.coeff r=a) (ps : P.coeff s=c) (qr : Q.coeff r=1-a)
    (qk : Q.coeff k=b) (qt : Q.coeff t=1-c)
    : FourTermsModel.collisionPatterns a c b := by
  have bal := balance pm qm p0 q0 pn qn prod rpos rs rk kt sd td mirror hA hB pr ps qr qk qt
  by_cases first : s=k
  · by_cases second : s+k=r+t
    · exact Or.inr (Or.inr (Or.inr (Or.inl (pattern3 rs rk kt first second bal))))
    · exact Or.inr (Or.inl (pattern1 rs rk kt first second bal))
  · by_cases second : s+k=r+t
    · exact Or.inr (Or.inr (Or.inl (pattern2 rs rk kt first second bal)))
    · by_cases third : s=t
      · exact Or.inr (Or.inr (Or.inr (Or.inr (pattern4 rs rk kt third bal))))
      · exact Or.inl (pattern0 rs rk kt first second third bal)

end CollisionPatterns

/- Exclude the residual irreducible cubic in the two-by-three nonbinary coefficient case. -/

open Polynomial
open scoped Polynomial
namespace Collision

theorem cubic_independent {a : ℝ} (cubic : a ^ 3 - a ^ 2 + 2 * a - 1 = 0) :
    ∀ q₀ q₁ q₂ : ℚ, (q₀ : ℝ) + a * q₁ + a^2 * q₂ = 0 → q₁=0 ∧ q₂=0 := by
  let F : ℤ[X] := X^3 - X^2 + 2*X - 1
  have mon : F.Monic := by dsimp [F]; monicity!
  have deg : F.natDegree = 3 := by dsimp [F]; compute_degree!
  have irr : Irreducible F := by
    apply (mon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2
    apply Multiset.eq_zero_of_forall_notMem
    intro z hz
    have ze : z^3-z^2+2*z-1 = 0 := by
      simpa [F, Polynomial.IsRoot] using (Polynomial.mem_roots mon.ne_zero).mp hz
    rcases le_or_gt z 0 with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) h]
    · nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ z-1 by omega)]
  let G := F.map (algebraMap ℤ ℚ)
  have hg : Irreducible G := (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp irr
  have eval : aeval a G = 0 := by simpa [G,F,map_ofNat] using cubic
  have heq := minpoly.eq_of_irreducible_of_monic hg eval (mon.map _)
  have hdeg : (minpoly ℚ a).natDegree = 3 := by rw [← heq, mon.natDegree_map,deg]
  intro q₀ q₁ q₂ hz
  let B : ℚ[X] := C q₀ + C q₁ * X + C q₂ * X^2
  have heval : aeval a B = 0 := by
    simp only [B, map_add, map_mul, map_pow, aeval_C, aeval_X, eq_ratCast]
    linarith only [hz]
  have vanish : B = 0 := by
    by_contra nz
    have hB : B.natDegree ≤ 2 := by dsimp [B]; compute_degree
    have hdvd := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ a heval) nz
    omega
  constructor
  · have h := congrArg (fun f : ℚ[X] => f.coeff 1) vanish
    simpa [B,coeff_C_mul,coeff_X_pow,coeff_X] using h
  · have h := congrArg (fun f : ℚ[X] => f.coeff 2) vanish
    simpa [B,coeff_C_mul,coeff_X_pow,coeff_X] using h

theorem cubic_polynomial_obstruction {a : ℝ} {U V S T R : ℚ[X]} {v : ℕ}
    (hs : S ≠ 0) (hv : V.coeff v = 0) (ht : ∀ i, 0 ≤ T.coeff i)
    (cubic : a ^ 3 - a ^ 2 + 2 * a - 1 = 0)
    (indep : ∀ q₀ q₁ q₂ : ℚ, (q₀ : ℝ) + a * q₁ + a^2 * q₂ = 0 → q₁=0 ∧ q₂=0)
    (hprod : (U.map (algebraMap ℚ ℝ) + C a * S.map (algebraMap ℚ ℝ)) *
        (V.map (algebraMap ℚ ℝ) + C (1-a) * T.map (algebraMap ℚ ℝ) +
          C (1-a+a^2) * X^v) = R.map (algebraMap ℚ ℝ)) : False := by
  let W : ℚ[X] := X^v
  let E₀ := U * (V + T + W) + S*W - R
  let E₁ := S * (V + T - W) - U * (T + W)
  let E₂ := U*W - S*T
  have hc : (C a : ℝ[X])^3 - (C a)^2 + 2*C a - 1 = 0 := by
    simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_zero] using
      congrArg (C : ℝ → ℝ[X]) cubic
  have expand : E₀.map (algebraMap ℚ ℝ) + C a * E₁.map (algebraMap ℚ ℝ) +
      C (a^2) * E₂.map (algebraMap ℚ ℝ) = 0 := by
    dsimp [E₀,E₁,E₂,W]
    simp only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,map_pow]
    simp only [map_add,map_sub,map_one,map_pow] at hprod
    linear_combination hprod - (S.map (algebraMap ℚ ℝ)*X^v)*hc
  have e (i : ℕ) : E₁.coeff i = 0 ∧ E₂.coeff i = 0 := by
    apply indep (E₀.coeff i) (E₁.coeff i) (E₂.coeff i)
    have := congrArg (fun f : ℝ[X] => f.coeff i) expand
    simpa only [coeff_add, coeff_C_mul, coeff_map, coeff_zero, eq_ratCast] using this
  have h₁ : E₁=0 := by ext i; simpa using (e i).1
  have h₂ : E₂=0 := by ext i; simpa using (e i).2
  change S * (V + T - W) - U * (T + W) = 0 at h₁
  change U*W-S*T = 0 at h₂
  have step : S*V = S*W+U*T := by linear_combination h₁ + h₂
  have hsq : S*(V*W) = S*(W^2+T^2) := by linear_combination W*step + T*h₂
  have hid := mul_left_cancel₀ hs hsq
  have atv := congrArg (fun f : ℚ[X] => f.coeff (v+v)) hid
  have hnonneg : 0 ≤ (T^2).coeff (v+v) := by
    rw [pow_two,coeff_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ht _) (ht _)
  change (V*X^v).coeff (v+v) = ((X^v)^2 + T^2).coeff (v+v) at atv
  rw [coeff_add,coeff_mul_X_pow, hv, pow_two, ← pow_add,coeff_X_pow_self] at atv
  linarith

private noncomputable def unitLift (P : ℝ[X]) : ℚ[X] := by
  classical
  exact ∑ n ∈ P.support.filter (fun i => P.coeff i = 1), monomial n 1

private lemma unitLift_coeff (P : ℝ[X]) (i : ℕ) :
    (unitLift P).coeff i = if P.coeff i = 1 then 1 else 0 := by
  classical
  by_cases h : P.coeff i = 1 <;>
    simp [unitLift, finsetSum_coeff, coeff_monomial, mem_support_iff, h]

private lemma unitLift_map_coeff (P : ℝ[X]) (i : ℕ) :
    ((unitLift P).map (algebraMap ℚ ℝ)).coeff i = if P.coeff i = 1 then 1 else 0 := by
  classical
  rw [coeff_map,unitLift_coeff]
  split <;> simp

theorem exclude_cubic_coefficients {P Q : ℝ[X]} {a : ℝ} {r s k t : ℕ}
    (ap : 0 < a) (ao : a < 1) (rs : r < s) (rk : r < k) (kt : k < t)
    (cubic : a ^ 3 - a ^ 2 + 2 * a - 1 = 0)
    (pfirst : P.coeff r = a) (plast : P.coeff s = a)
    (qfirst : Q.coeff r = 1-a) (qmid : Q.coeff k = 1-a+a^2) (qlast : Q.coeff t = 1-a)
    (pbinary : ∀ i, i ≠ r → i ≠ s → P.coeff i = 0 ∨ P.coeff i = 1)
    (qbinary : ∀ i, i ≠ r → i ≠ k → i ≠ t → Q.coeff i = 0 ∨ Q.coeff i = 1)
    (prodBinary : ∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1) : False := by
  classical
  let S : ℚ[X] := X^r+X^s
  let T : ℚ[X] := X^r+X^t
  have nrs : r ≠ s := by omega
  have nrk : r ≠ k := by omega
  have nkt : k ≠ t := by omega
  have nrt : r ≠ t := by omega
  have n1 : a ≠ 1 := ne_of_lt ao
  have nc : 1-a ≠ 1 := by linarith
  have ne : 1-a+a^2 ≠ 1 := by nlinarith [mul_pos ap (sub_pos.mpr ao)]
  have nS : S ≠ 0 := by
    intro h
    have hz := congrArg (fun f : ℚ[X] => f.coeff r) h
    simp [S,coeff_X_pow,nrs] at hz
  have hT (i : ℕ) : 0 ≤ T.coeff i := by
    simp [T, coeff_X_pow]
    split_ifs <;> norm_num
  have pval : (unitLift P).map (algebraMap ℚ ℝ) + C a * S.map (algebraMap ℚ ℝ) = P := by
    ext i
    simp only [S,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,coeff_C_mul,
      coeff_add,coeff_X_pow,unitLift_map_coeff]
    by_cases ir : i = r
    · subst i; simp [nrs,pfirst,n1]
    by_cases is' : i = s
    · subst i; simp [nrs.symm,plast,n1]
    rcases pbinary i ir is' with he | he <;> simp [ir,is',he]
  have qval : (unitLift Q).map (algebraMap ℚ ℝ) +
      C (1-a) * T.map (algebraMap ℚ ℝ) + C (1-a+a^2) * X^k = Q := by
    ext i
    simp only [T,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,coeff_C_mul,
      coeff_add,coeff_X_pow,unitLift_map_coeff]
    by_cases ir : i = r
    · subst i; simp [nrt,nrk,qfirst,nc]
    by_cases ik : i = k
    · subst i; simp [nrk.symm,nkt,qmid,ne]
    by_cases it : i = t
    · subst i; simp [nrt.symm,nkt.symm,qlast,nc]
    rcases qbinary i ir ik it with he | he <;> simp [ir,ik,it,he]
  apply cubic_polynomial_obstruction (R := unitLift (P*Q)) nS
    (by rw [unitLift_coeff,qmid,if_neg ne]) hT cubic (cubic_independent cubic)
  rw [pval,qval]
  ext i
  rw [unitLift_map_coeff]
  rcases prodBinary i with h | h <;> simp [h]

end Collision

open Polynomial Mathoverflow339137
open scoped Polynomial

namespace Collision

structure TwoThree (P Q : ℝ[X]) (r s k t : ℕ) : Prop where
  pm : P.Monic
  qm : Q.Monic
  p0 : P.coeff 0 = 1
  q0 : Q.coeff 0 = 1
  pn : ∀ i, 0 ≤ P.coeff i
  qn : ∀ i, 0 ≤ Q.coeff i
  binary : IsZeroOne (P*Q)
  hr : 0 < r
  hrs : r < s
  hrk : r < k
  hkt : k < t
  hsdeg : s ≤ P.natDegree
  htdeg : t ≤ Q.natDegree
  offset : P.natDegree-s = Q.natDegree-t
  Pbad : ∀ i, i ∈ ({r,s} : Finset ℕ) ↔ P.coeff i ≠ 0 ∧ P.coeff i ≠ 1
  Qbad : ∀ i, i ∈ ({r,k,t} : Finset ℕ) ↔ Q.coeff i ≠ 0 ∧ Q.coeff i ≠ 1
  apos : 0 < P.coeff r
  alt : P.coeff r < 1
  cpos : 0 < P.coeff s
  clt : P.coeff s < 1
  bpos : 0 < Q.coeff k
  blt : Q.coeff k < 1
  head : Q.coeff r = 1-P.coeff r
  tail : Q.coeff t = 1-P.coeff s

private lemma alignedMin {P Q : ℝ[X]}
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i)
    (binary : IsZeroOne (P*Q))
    (pne : (P.support.filter (fun i => P.coeff i ≠ 1)).Nonempty)
    (qne : (Q.support.filter (fun i => Q.coeff i ≠ 1)).Nonempty) :
    let A := P.support.filter (fun i => P.coeff i ≠ 1)
    let B := Q.support.filter (fun i => Q.coeff i ≠ 1)
    A.min' pne = B.min' qne ∧
    0 < P.coeff (A.min' pne) ∧ 0 < Q.coeff (B.min' qne) ∧
    P.coeff (A.min' pne) + Q.coeff (B.min' qne) = 1 := by
  classical
  let A := P.support.filter (fun i => P.coeff i ≠ 1)
  let B := Q.support.filter (fun i => Q.coeff i ≠ 1)
  obtain ⟨i, hi⟩ := pne
  obtain ⟨r, low, pr, qr, eq⟩ := first_pair p0 q0 pn qn ((digits_iff _).mp binary)
    ⟨i, Or.inl (mem_bad_iff.mp hi)⟩
  have hrA : r ∈ A := mem_bad_iff.mpr ⟨ne_of_gt pr, by linarith⟩
  have hrB : r ∈ B := mem_bad_iff.mpr ⟨ne_of_gt qr, by linarith⟩
  have hp : A.min' ⟨_,hi⟩ = r := by
    apply le_antisymm (Finset.min'_le _ _ hrA)
    by_contra! hl
    have m := mem_bad_iff.mp (Finset.min'_mem A ⟨_,hi⟩)
    rcases (low _ hl).1 with h | h <;> tauto
  have hq : B.min' qne = r := by
    apply le_antisymm (Finset.min'_le _ _ hrB)
    by_contra! hl
    have m := mem_bad_iff.mp (Finset.min'_mem B qne)
    rcases (low _ hl).2 with h | h <;> tauto
  change A.min' _ = B.min' _ ∧ _
  rw [hp,hq]
  exact ⟨rfl,pr,qr,eq⟩

private lemma coeff_bound_by_one {P Q : ℝ[X]} (q0 : Q.coeff 0=1)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ i, 0 ≤ Q.coeff i)
    (binary : IsZeroOne (P*Q)) (i : ℕ) : P.coeff i ≤ 1 := by
  have le := Finset.single_le_sum (s := antidiagonal i)
    (f := fun j : ℕ × ℕ => P.coeff j.1 * Q.coeff j.2)
    (fun j _ => mul_nonneg (pn _) (qn _))
    (show (i,0) ∈ antidiagonal i by simp)
  rw [← coeff_mul] at le
  simp only [q0,mul_one] at le
  rcases (digits_iff _).mp binary i with h | h <;> linarith

theorem h1_of_two_three (reject : ∀ (P Q : ℝ[X]) (r s k t : ℕ), TwoThree P Q r s k t → False) :
    OMA.R_Mathoverflow339137_mathoverflow_339137_R2_H2_R1.H1 := by
  classical
  intro Q P qm pm q0 p0 qn pn _ _ prod
  dsimp only
  intro r k t hr hk ht bounds rk _ kt triple double
  let A := P.support.filter (fun i => P.coeff i ≠ 1)
  let B := Q.support.filter (fun i => Q.coeff i ≠ 1)
  have bin : IsZeroOne (P*Q) := by rwa [mul_comm]
  have qne : B.Nonempty := ⟨r,hr⟩
  have pne : A.Nonempty := by
    obtain ⟨j, _, z, w, h⟩ := first_pair p0 q0 pn qn ((digits_iff _).mp bin)
      ⟨r,Or.inr (mem_bad_iff.mp hr)⟩
    exact ⟨j,mem_bad_iff.mpr ⟨ne_of_gt z,by linarith⟩⟩
  have qmin : B.min' qne = r := le_antisymm (Finset.min'_le _ _ hr) (bounds _ (Finset.min'_mem B _)).1
  have qmax : B.max' qne = t := le_antisymm (bounds _ (Finset.max'_mem B _)).2 (Finset.le_max' _ _ ht)
  let s := A.max' pne
  have am := alignedMin p0 q0 pn qn bin pne qne
  change A.min' _ = B.min' _ ∧ 0<P.coeff (A.min' _) ∧ 0<Q.coeff (B.min' _) ∧
    P.coeff (A.min' _) + Q.coeff (B.min' _) = 1 at am
  rw [qmin] at am
  obtain ⟨amin,ap,bp,head⟩ := am
  rw [amin] at ap head
  obtain ⟨_,pr0,_,prn⟩ := reverse_normalized pm p0 pn
  obtain ⟨_,qr0,_,qrn⟩ := reverse_normalized qm q0 qn
  obtain ⟨revEq, cp, dp, tail⟩ := alignedMin pr0 qr0 prn qrn (reverse_product_binary bin)
    (bad_reverse_nonempty pne) (bad_reverse_nonempty qne)
  rw [reverse_min_bad pne, reverse_min_bad qne, qmax] at revEq
  rw [reverse_min_bad_coeff pne] at cp tail
  rw [reverse_min_bad_coeff qne, qmax] at dp tail
  change 0 < P.coeff s at cp
  change P.coeff s + Q.coeff t = 1 at tail
  have hsr : r ≤ s := by rw [← amin]; exact Finset.min'_le_max' A pne
  have qset : ({r,k,t} : Finset ℕ) = B := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> assumption
    · change B.card = 3 at triple
      simp [triple, rk.ne, kt.ne, (rk.trans kt).ne]
  have qb (i : ℕ) : i ∈ ({r,k,t} : Finset ℕ) ↔ Q.coeff i ≠ 0 ∧ Q.coeff i ≠ 1 := by
    rw [qset]; exact mem_bad_iff
  have qb' (i : ℕ) (ir : i ≠ r) (ik : i ≠ k) (it : i ≠ t) : Q.coeff i = 0 ∨ Q.coeff i = 1 := by
    by_contra! fail
    have hh := (qb i).mpr fail
    simp [ir,ik,it] at hh
  have bk := lt_of_le_of_ne (qn k) (mem_bad_iff.mp hk).1.symm
  have bk' := lt_of_le_of_ne (coeff_bound_by_one p0 qn pn prod k) (mem_bad_iff.mp hk).2
  have hrA : r ∈ A := amin ▸ Finset.min'_mem A pne
  have hsA : s ∈ A := Finset.max'_mem A pne
  rcases lt_or_eq_of_le hsr with rs | rs
  · have pset : ({r,s} : Finset ℕ) = A := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> assumption
      · simpa [rs.ne] using double
    have pb (i : ℕ) : i ∈ ({r,s} : Finset ℕ) ↔ P.coeff i ≠ 0 ∧ P.coeff i ≠ 1 := by
      rw [pset]; exact mem_bad_iff
    have rp : 0 < r := by
      by_contra! h
      have rr : r=0 := by omega
      exact (mem_bad_iff.mp hrA).2 (rr ▸ p0)
    exact reject P Q r s k t ⟨pm,qm,p0,q0,pn,qn,bin,rp,rs,rk,kt,le_degree_of_mem_bad hsA,
      le_degree_of_mem_bad ht,revEq,pb,qb,ap,by linarith,cp,by linarith,bk,bk',by linarith,by linarith⟩
  · have pb (i : ℕ) (ir : i ≠ r) : P.coeff i = 0 ∨ P.coeff i = 1 := by
      by_contra! fail
      have hi : i ∈ A := mem_bad_iff.mpr fail
      have i1 := Finset.min'_le A i hi
      have i2 : i ≤ s := Finset.le_max' A i hi
      omega
    apply one_three_impossible rk kt p0 q0 pn qn pb qb' ap (by linarith) bk bk' _
      ((digits_iff _).mp bin)
    rw [rs]
    linarith

end Collision

open Polynomial Mathoverflow339137
open scoped Polynomial

namespace Collision

theorem exclude_two_three {P Q : ℝ[X]} {r s k t : ℕ} (h : TwoThree P Q r s k t) : False := by
  classical
  have model := CollisionPatterns.of_polynomials h.pm h.qm h.p0 h.q0 h.pn h.qn
    h.binary h.hr h.hrs h.hrk h.hkt h.hsdeg h.htdeg h.offset h.Pbad h.Qbad
    rfl rfl h.head rfl h.tail
  obtain ⟨hc,hb,hm⟩ := TwoThreeEndpoints.force_cubic h.apos h.alt h.cpos h.clt h.bpos.le model
  have pb (i) (ir : i ≠ r) (is' : i ≠ s) : P.coeff i=0 ∨ P.coeff i=1 := by
    by_contra! hn
    have := (h.Pbad i).mpr hn
    simpa [ir,is'] using this
  have qb (j) (jr : j ≠ r) (jk : j ≠ k) (jt : j ≠ t) : Q.coeff j=0 ∨ Q.coeff j=1 := by
    by_contra! hn
    have := (h.Qbad j).mpr hn
    simpa [jr,jk,jt] using this
  exact exclude_cubic_coefficients h.apos h.alt h.hrs h.hrk h.hkt hm
    rfl hc h.head hb (by simpa [hc] using h.tail) pb qb ((digits_iff _).mp h.binary)

end Collision

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R2_H2_R1.H1 :=
  Collision.h1_of_two_three fun _ _ _ _ _ _ h => Collision.exclude_two_three h
