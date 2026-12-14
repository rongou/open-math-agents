import OMAStatements.S_oeis_a283617

namespace OMA.R_oeis_a283617_R1

open OMA.S_oeis_a283617

/-- Test the listed coefficients only off the two-square locus and after removing
powers of sixteen. The six oriented pairs need the additional sign condition. -/
def H1 : Prop :=
  let A : Finset (ℕ × ℕ) := {(1,2),(1,8),(2,16),(4,23),(4,31),(5,9),(8,9),(8,225),(9,47),(25,88),(50,54)}
  let B : Finset (ℕ × ℕ) := {(1,8),(2,16),(8,1),(9,8),(88,25),(225,8)}
  ∀ a b : ℕ, (a,b) ∈ A ∪ B → ∀ n : ℕ, ¬ 16 ∣ n →
    (¬ ∃ u v : ℤ, u^2+v^2=n) → ∃ x y z w : ℤ, ((a,b) ∈ B → 0 ≤ x) ∧
      x^2+y^2+z^2+w^2=n ∧ IsSquare ((a:ℤ)*x^3+b*y^3)

/-- An unlisted pair passing the finite coefficient screens at 3 and 7
must have a counterexample. -/
def H2 : Prop := ∀ a b : ℕ, 0<a → a≤b → Squarefree (a.gcd b) →
  (a,b) ∉ ({(1,2),(1,8),(2,16),(4,23),(4,31),(5,9),(8,9),(8,225),(9,47),(25,88),(50,54)} : Finset (ℕ × ℕ)) →
  (∃ x y : ℤ, x^2≤1 ∧ y^2≤1 ∧ 0<x^2+y^2 ∧ IsSquare ((a:ℤ)*x^3+b*y^3)) →
  (∃ x y : ℤ, 0<x^2 ∧ 0<y^2 ∧ x^2+y^2≤7 ∧ IsSquare ((a:ℤ)*x^3+b*y^3)) →
  ∃ n : ℕ, ∀ x y z w : ℤ, x^2+y^2+z^2+w^2=n → ¬ IsSquare ((a:ℤ)*x^3+b*y^3)

/-- The classical Legendre three-square theorem, independent of the coefficients. -/
def H3 : Prop := ∀ m : ℕ, (∀ i j : ℕ, m ≠ 4^i*(8*j+7)) →
  ∃ a b c : ℤ, a^2+b^2+c^2=m

/-- The residual cubic representations in the exceptional progression, after
removing the two binary quadratic forms arising from explicit cubic identities. -/
def H4 : Prop := ∀ n : ℕ, n%16=14 →
  (¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) → (¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) →
  ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3

lemma small_square {t : ℤ} (h : t^2 ≤ 7) : t^2=0 ∨ t^2=1 ∨ t^2=4 := by
  have l : -2 ≤ t := by
    by_contra! bad
    have : t ≤ -3 := by omega
    nlinarith [sq_nonneg (t+2)]
  have u : t ≤ 2 := by
    by_contra! bad
    have : 3 ≤ t := by omega
    nlinarith [sq_nonneg (t-2)]
  interval_cases t <;> decide

lemma small_four {x y z w : ℤ} (h : x^2+y^2+z^2+w^2≤7) :
    (x^2=0 ∨ x^2=1 ∨ x^2=4) ∧ (y^2=0 ∨ y^2=1 ∨ y^2=4) ∧
    (z^2=0 ∨ z^2=1 ∨ z^2=4) ∧ (w^2=0 ∨ w^2=1 ∨ w^2=4) := by
  refine ⟨small_square ?_,small_square ?_,small_square ?_,small_square ?_⟩ <;>
    nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg w]

lemma square_screens {a b : ℤ} (h : Good a b) :
    (∃ x y : ℤ, x^2≤1 ∧ y^2≤1 ∧ 0<x^2+y^2 ∧ IsSquare (a*x^3+b*y^3)) ∧
    (∃ x y : ℤ, 0<x^2 ∧ 0<y^2 ∧ x^2+y^2≤7 ∧ IsSquare (a*x^3+b*y^3)) := by
  constructor
  · obtain ⟨x,y,z,w,e,sq⟩ := h 3
    norm_num at e
    obtain ⟨hx,hy,hz,hw⟩ := small_four (by omega : x^2+y^2+z^2+w^2≤7)
    exact ⟨x,y,by omega,by omega,by omega,sq⟩
  · obtain ⟨x,y,z,w,e,sq⟩ := h 7
    norm_num at e
    obtain ⟨hx,hy,hz,hw⟩ := small_four e.le
    exact ⟨x,y,by omega,by omega,by omega,sq⟩

lemma square_lift (a b : ℤ) (P : Prop)
    (primitive : ∀ n : ℕ, ¬16∣n → (¬ ∃ u v : ℤ, u^2+v^2=n) →
      ∃ x y z w : ℤ, (P → 0≤x) ∧ x^2+y^2+z^2+w^2=n ∧ IsSquare (a*x^3+b*y^3)) :
    ∀ n : ℕ, ∃ x y z w : ℤ, (P → 0≤x) ∧ x^2+y^2+z^2+w^2=n ∧ IsSquare (a*x^3+b*y^3) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases two : ∃ u v : ℤ, u^2+v^2=n
    · obtain ⟨u,v,e⟩ := two
      exact ⟨0,0,u,v,by simp,by simpa using e,by simp⟩
    by_cases hd : 16∣n
    · obtain ⟨m,rfl⟩ := hd
      have hm : m≠0 := by rintro rfl; exact two ⟨0,0,by norm_num⟩
      obtain ⟨x,y,z,w,pos,e,s,es⟩ := ih m (by omega)
      refine ⟨4*x,4*y,4*z,4*w,fun hp => by linarith [pos hp],?_,8*s,?_⟩
      · push_cast
        linarith only [show 16*(x^2+y^2+z^2+w^2)=16*(m:ℤ) by rw [e]]
      · linear_combination 64*es
    exact primitive n hd two

lemma parity_square (t : ℤ) : t^2%2=t%2 := by
  rw [pow_two,Int.mul_emod]
  rcases (show t%2=0 ∨ t%2=1 by omega) with h | h <;> rw [h] <;> decide

lemma half_pair (a b c n : ℤ) (e : a^2+b^2+c^2=2*n) (hc : c%2=0) (hab : a%2=b%2) :
    ∃ u v r : ℤ, u^2+v^2+2*r^2=n := by
  refine ⟨(a+b)/2,(a-b)/2,c/2,?_⟩
  have eu : 2*((a+b)/2)=a+b := by omega
  have ev : 2*((a-b)/2)=a-b := by omega
  have er : 2*(c/2)=c := by omega
  nlinarith only [e,congrArg (fun t : ℤ => t^2) eu,congrArg (fun t : ℤ => t^2) ev,
    congrArg (fun t : ℤ => t^2) er]

lemma split_three {n a b c : ℤ} (e : a^2+b^2+c^2=2*n) :
    ∃ u v r : ℤ, u^2+v^2+2*r^2=n := by
  have par := congrArg (fun t : ℤ => t%2) e
  change (a^2+b^2+c^2)%2=(2*n)%2 at par
  have ha := parity_square a
  have hb := parity_square b
  have hc := parity_square c
  by_cases c0 : c%2=0
  · exact half_pair a b c n e c0 (by omega)
  by_cases b0 : b%2=0
  · exact half_pair a c b n (by linarith only [e]) b0 (by omega)
  exact half_pair b c a n (by linarith only [e]) (by omega) (by omega)

lemma cubic_lift (three : H3) (exc : H4) : ∀ n : ℕ, 0<n →
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro pos
    by_cases hd : 4∣n
    · obtain ⟨m,rfl⟩ := hd
      obtain ⟨x,y,z,w,s,p,e,f⟩ := ih m (by omega) (by omega)
      refine ⟨2*x,2*y,2*z,2*w,2*s,by omega,?_,?_⟩
      · push_cast
        linear_combination 4*e
      · linear_combination 8*f
    by_cases bad : n%16=14
    · by_cases five : ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n
      · obtain ⟨t,w,p,e⟩ := five
        exact ⟨2*t,t,0,w,3*t,p,by linarith only [e],by ring⟩
      by_cases ten : ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n
      · obtain ⟨t,w,p,e⟩ := ten
        exact ⟨3*t,-t,0,w,2*t,p,by linarith only [e],by ring⟩
      exact exc n bad five ten
    have admissible : ∀ i j : ℕ, 2*n≠4^i*(8*j+7) := by
      rintro (_|_|i) j e
      · simp at e; omega
      · norm_num at e; omega
      · rw [pow_succ,pow_succ] at e
        have : 2*n=16*(4^i*(8*j+7)) := by rw [e]; ring
        omega
    obtain ⟨a,b,c,e⟩ := three (2*n) admissible
    push_cast at e
    obtain ⟨u,v,r,hu⟩ := split_three e
    by_cases hv : v=0
    · subst v
      by_cases h0 : u=0
      · subst u
        have hr : r≠0 := by rintro rfl; simp at hu; omega
        exact ⟨r,0,0,|r|,r,abs_pos.mpr hr,by rw [sq_abs]; linarith only [hu],by ring⟩
      exact ⟨0,r,-r,|u|,0,abs_pos.mpr h0,by rw [sq_abs]; linarith only [hu],by ring⟩
    exact ⟨u,r,-r,|v|,u,abs_pos.mpr hv,by rw [sq_abs]; linarith only [hu],by ring⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a283617.main := by
  intro listed unlisted three exc
  refine ⟨?_,?_,cubic_lift three exc⟩
  · intro a b pa ab sf
    constructor
    · intro good
      by_contra ha
      obtain ⟨s3,s7⟩ := square_screens good
      obtain ⟨n,hn⟩ := unlisted a b pa ab sf ha s3 s7
      obtain ⟨x,y,z,w,e,sq⟩ := good n
      exact hn x y z w e sq
    · intro ha n
      obtain ⟨x,y,z,w,_,e,sq⟩ := square_lift a b _ (listed a b (Finset.mem_union_left _ ha)) n
      exact ⟨x,y,z,w,e,sq⟩
  · intro a b hb n
    obtain ⟨x,y,z,w,p,e,sq⟩ := square_lift a b _ (listed a b (Finset.mem_union_right _ hb)) n
    exact ⟨x,y,z,w,p hb,e,sq⟩

end OMA.R_oeis_a283617_R1
