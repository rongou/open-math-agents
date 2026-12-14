import OMAStatements.S_mo_441345
import Mathlib

private noncomputable def makeGroup {G : Type*} [Nonempty G] [s : Semigroup G]
    (L : ∀ a b : G, ∃! x, a*x=b) (R : ∀ a b : G, ∃! x, x*a=b) : Group G := by
  classical
  let a : G := Classical.choice inferInstance
  let e := (R a a).exists.choose
  have he : e*a=a := (R a a).exists.choose_spec
  have hl (x : G) : e*x=x := by
    obtain ⟨y, rfl⟩ := (L a x).exists
    rw [← mul_assoc, he]
  have hr (x : G) : x*e=x := by
    apply (R a (x*a)).unique
    · rw [mul_assoc, he]
    · rfl
  exact { s with
    one := e
    mul_one := hr
    one_mul := hl
    inv := fun x => (R x e).exists.choose
    inv_mul_cancel := fun x => (R x e).exists.choose_spec }

theorem OMA.solution : type_of% @OMA.S_mo_441345.main := by
  classical
  intro G _ p
  constructor
  · rintro ⟨sub, divi⟩
    letI s : Semigroup G := { mul := fun a b => p [a,b], mul_assoc := by
                                intro a b c
                                exact (sub [] [a,b] [c] (by simp)).symm.trans (sub [a] [b,c] [] (by simp)) }
    have L (a b : G) : ∃! x, a*x=b := divi [a] [] b (by simp)
    have R (a b : G) : ∃! x, x*a=b := divi [] [a] b (by simp)
    letI g := makeGroup L R
    refine ⟨g, ?_⟩
    intro xs hx
    induction xs with
    | nil => contradiction
    | cons a xs ih =>
      cases xs with
      | nil =>
        simp only [List.prod_cons, List.prod_nil, mul_one]
        apply (L a (p [a,a])).unique
        · exact (sub [a] [a] [] (by simp)).symm
        · rfl
      | cons b bs =>
        calc
          p (a::b::bs) = p [a,p (b::bs)] := by simpa using sub [a] (b::bs) [] (by simp)
          _ = a * p (b::bs) := rfl
          _ = (a::b::bs).prod := by
            rw [ih (by simp)]
            simp [List.prod_cons, mul_assoc]
  · rintro ⟨g, hp⟩
    letI := g
    constructor
    · intro left block right hblock
      have h1 := hp (left ++ block ++ right) (by simp [hblock])
      have h2 := hp (left ++ [p block] ++ right) (by simp)
      rw [h1, h2, hp block hblock]
      simp [List.prod_append, mul_assoc]
    · intro left right target _
      refine ⟨left.prod⁻¹ * target * right.prod⁻¹, ?_, ?_⟩
      · have h := hp (left ++ (left.prod⁻¹ * target * right.prod⁻¹) :: right) (by simp)
        simp_all
      · intro x hx
        have h := hp (left ++ x :: right) (by simp)
        rw [h] at hx
        simp only [List.prod_append, List.prod_cons] at hx
        rw [← hx]
        simp [mul_assoc]
