import OMAStatements.S_oeis_a300360
import Mathlib

namespace OMA.R_oeis_a300360_R1

open OMA.S_oeis_a300360

private abbrev T := ℕ × ℕ × ℕ × ℕ
private def reps (n : ℕ) : Set T := {t | P n t.1 t.2.1 t.2.2.1 t.2.2.2}
private def enlarge (t : T) : T := (4*t.1,4*t.2.1,4*t.2.2.1,4*t.2.2.2)

private theorem finite_reps (n : ℕ) : (reps n).Finite := by
  have finite := (Set.finite_le_nat n).prod ((Set.finite_le_nat n).prod ((Set.finite_le_nat n).prod (Set.finite_le_nat n)))
  apply finite.subset
  rintro ⟨x,y,z,w⟩ ⟨eq,_,_,_⟩
  dsimp only at eq
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  have bound (a : ℕ) (ha : a^2 ≤ n^2) : a≤n := by nlinarith
  exact ⟨bound _ (by omega),bound _ (by omega),bound _ (by omega),bound _ (by omega)⟩

private theorem inj : Function.Injective enlarge := by
  rintro ⟨x,y,z,w⟩ ⟨b,c,d,e⟩ h
  simp [enlarge] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  rfl

private theorem lift_rep {n : ℕ} {t : T} (hh : t ∈ reps n) : enlarge t ∈ reps (4*n) := by
  rcases t with ⟨x,y,z,w⟩
  rcases hh with ⟨eq,hle,he,⟨j,hj⟩⟩
  dsimp only at eq hle he hj
  change P (4*n) (4*x) (4*y) (4*z) (4*w)
  refine ⟨by nlinarith,by omega,?_,j+1,?_⟩
  · rcases he with ⟨i,hi⟩ | ⟨i,hi⟩
    · exact Or.inl ⟨i+2,by rw [hi,pow_add]; ring⟩
    · exact Or.inr ⟨i+2,by rw [hi,pow_add]; ring⟩
  · rw [show 2*(j+1)+1 = (2*j+1)+2 by omega,pow_add,←hj]
    ring

private theorem grow (n : ℕ) : a n ≤ a (4*n) := by
  exact Set.ncard_le_ncard_of_injOn enlarge (fun t ht => lift_rep ht) inj.injOn (finite_reps _)

private theorem parity {x y z w r : ℕ} (eq : x^2+y^2+z^2+w^2 = (4*r)^2) :
    2∣x ∧ 2∣y ∧ 2∣z ∧ 2∣w := by
  have table : ∀ a b c d : Fin 8, (a.val^2+b.val^2+c.val^2+d.val^2)%8 = 0 →
      2∣a.val ∧ 2∣b.val ∧ 2∣c.val ∧ 2∣d.val := by decide
  let f (v : ℕ) : Fin 8 := ⟨v%8, Nat.mod_lt _ (by decide)⟩
  have eq8 : (x^2+y^2+z^2+w^2)%8=0 := by rw [eq,show (4*r)^2=8*(2*r^2) by ring]; simp
  have e := table (f x) (f y) (f z) (f w) (by
    dsimp [f]
    simpa only [Nat.add_mod,Nat.pow_mod,Nat.mod_mod] using eq8)
  dsimp [f] at e
  omega

/-- For even n, scaling all four coordinates by four is a bijection. -/
theorem even_scale {n : ℕ} (hn : Even n) : a (4*n) = a n := by
  apply Nat.le_antisymm _ (grow n)
  have him : reps (4*n) ⊆ enlarge '' reps n := by
    rintro ⟨x,y,z,w⟩ ⟨eq,hle,he,⟨j,hj⟩⟩
    dsimp only at eq hle he hj
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨l,rfl⟩,⟨s,rfl⟩⟩ := parity eq
    obtain ⟨b,hb⟩ := hn
    have eq2 : u^2+v^2+l^2+s^2=(4*b)^2 := by rw [hb] at eq; nlinarith
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨l,rfl⟩,⟨s,rfl⟩⟩ := parity eq2
    refine ⟨⟨u,v,l,s⟩,?_,by simp [enlarge]; omega⟩
    change P n u v l s
    have down {v i : ℕ} (h : 2*(2*v)=2^i) : ∃ r, v=2^r := by
      match i with
      | 0 => omega
      | 1 => omega
      | i+2 => refine ⟨i,?_⟩; rw [pow_add] at h; omega
    refine ⟨by nlinarith,by omega,he.imp (fun ⟨_,h⟩ => down h) (fun ⟨_,h⟩ => down h),?_⟩
    cases j with
    | zero => norm_num at hj; omega
    | succ j =>
      refine ⟨j,?_⟩
      rw [show 2*(j+1)+1 = (2*j+1)+2 by omega,pow_add] at hj
      omega
  have hh := Set.ncard_le_ncard him ((finite_reps n).image enlarge)
  rwa [Set.ncard_image_of_injective _ inj] at hh


private abbrev Cert := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private def points (c : Cert) : T := (c.1,c.2.1,c.2.2.1,c.2.2.2.1)
private def ok (n : ℕ) (c : Cert) : Prop :=
  let (x,y,z,w,i,j) := c
  x^2+y^2+z^2+w^2=n^2 ∧ z≤w ∧ (x=2^i ∨ y=2^i) ∧ x+63*y=2^(2*j+1)
private instance (n : ℕ) (c : Cert) : Decidable (ok n c) := by unfold ok; infer_instance
private lemma cert_rep {n : ℕ} {c : Cert} (ho : ok n c) : points c ∈ reps n := by
  rcases c with ⟨x,y,z,w,i,j⟩
  obtain ⟨a,b,c,d⟩ := ho
  exact ⟨a,b,c.imp (fun h => ⟨i,h⟩) (fun h => ⟨i,h⟩),j,d⟩
private lemma one_cert (n : ℕ) (c : Cert) (hh : ok n c) : 0<a n :=
  (Set.ncard_pos (finite_reps n)).mpr ⟨_,cert_rep hh⟩
private lemma two_cert (n : ℕ) (c d : Cert) (hc : ok n c) (hd : ok n d)
    (hne : points c ≠ points d) : 1<a n := by
  have sub : {points c, points d} ⊆ reps n := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hh
    · exact cert_rep hc
    · obtain rfl := Set.mem_singleton_iff.mp hh
      exact cert_rep hd
  have h := Set.ncard_le_ncard sub (finite_reps n)
  rw [Set.ncard_pair hne] at h
  exact h

private theorem odd_seed (n : ℕ) (hh : n ∈ ({5,13,25,29,59,61,79,91,95,101,103,1315} : Finset ℕ)) : 0 < a (n) := by
  fin_cases hh
  · exact one_cert _ ⟨2,2,1,4,1,3⟩ (by decide)
  · exact one_cert _ ⟨8,8,4,5,3,4⟩ (by decide)
  · exact one_cert _ ⟨2,2,16,19,1,3⟩ (by decide)
  · exact one_cert _ ⟨2,2,7,28,1,3⟩ (by decide)
  · exact one_cert _ ⟨32,32,8,37,5,5⟩ (by decide)
  · exact one_cert _ ⟨8,8,28,53,3,4⟩ (by decide)
  · exact one_cert _ ⟨8,8,28,73,3,4⟩ (by decide)
  · exact one_cert _ ⟨2,2,23,88,1,3⟩ (by decide)
  · exact one_cert _ ⟨32,32,44,71,5,5⟩ (by decide)
  · exact one_cert _ ⟨2,2,28,97,1,3⟩ (by decide)
  · exact one_cert _ ⟨2,2,20,101,1,3⟩ (by decide)
  · exact one_cert _ ⟨512,512,61,1096,9,7⟩ (by decide)

private theorem double_seed (n : ℕ) (hh : n ∈ ({1,3,5,7,11,15,19,23} : Finset ℕ)) : 0 < a (2*n) := by
  fin_cases hh
  · exact one_cert _ ⟨2,0,0,0,1,0⟩ (by decide)
  · exact one_cert _ ⟨2,0,4,4,1,0⟩ (by decide)
  · exact one_cert _ ⟨8,0,0,6,3,1⟩ (by decide)
  · exact one_cert _ ⟨8,8,2,8,3,4⟩ (by decide)
  · exact one_cert _ ⟨8,8,10,16,3,4⟩ (by decide)
  · exact one_cert _ ⟨8,8,14,24,3,4⟩ (by decide)
  · exact one_cert _ ⟨2,0,12,36,1,0⟩ (by decide)
  · exact one_cert _ ⟨32,32,2,8,5,5⟩ (by decide)

private theorem four_seed (n : ℕ) (hh : n ∈ ({5,13,25,29,59,61,79,91,95,101,103,1315} : Finset ℕ)) : 1 < a (4*n) := by
  fin_cases hh
  · exact two_cert _ ⟨2,2,14,14,1,3⟩ ⟨8,8,4,16,3,4⟩ (by decide) (by decide) (by decide)
  · exact two_cert _ ⟨2,2,14,50,1,3⟩ ⟨32,32,16,20,5,5⟩ (by decide) (by decide) (by decide)
  · exact two_cert _ ⟨2,2,34,94,1,3⟩ ⟨8,8,64,76,3,4⟩ (by decide) (by decide) (by decide)
  · exact two_cert _ ⟨2,2,62,98,1,3⟩ ⟨2,2,82,82,1,3⟩ (by decide) (by decide) (by decide)
  · exact two_cert _ ⟨2,2,122,202,1,3⟩ ⟨2,130,34,194,1,6⟩ (by decide) (by decide) (by decide)
  · exact two_cert _ ⟨32,32,112,212,5,5⟩ ⟨2,130,14,206,1,6⟩ (by decide) (by decide) (by decide)
  · exact two_cert _ ⟨32,32,112,292,5,5⟩ ⟨2,130,34,286,1,6⟩ (by decide) (by decide) (by decide)
  · exact two_cert _ ⟨2,2,38,362,1,3⟩ ⟨8,8,92,352,3,4⟩ (by decide) (by decide) (by decide)
  · exact two_cert _ ⟨2,2,214,314,1,3⟩ ⟨2,130,170,314,1,6⟩ (by decide) (by decide) (by decide)
  · exact two_cert _ ⟨386,2,46,110,1,4⟩ ⟨8,8,112,388,3,4⟩ (by decide) (by decide) (by decide)
  · exact two_cert _ ⟨2,2,70,406,1,3⟩ ⟨386,2,62,130,1,4⟩ (by decide) (by decide) (by decide)
  · exact two_cert _ ⟨2,2,3446,3974,1,3⟩ ⟨2,2,3514,3914,1,3⟩ (by decide) (by decide) (by decide)

private theorem pos_four : 0<a 4 := one_cert _ ⟨2,2,2,2,1,3⟩ (by decide)
/-- The odd indices away from the listed finite exceptions need two representations. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n →
    n ∉ ({5,13,25,29,59,61,79,91,95,101,103,1315} : Finset ℕ) → 1 < a n

/-- The other starting indices are twice an odd number outside eight explicit seeds. -/
def H2 : Prop := ∀ m : ℕ, Odd m →
    m ∉ ({1,3,5,7,11,15,19,23} : Finset ℕ) → 1 < a (2*m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300360.main := by
  intro ho ht n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h4 : 4∣n
    · obtain ⟨m,rfl⟩ := h4
      by_cases hm : m=1
      · subst m
        exact ⟨pos_four,fun _ => Or.inr (Or.inl ⟨2,by decide,by decide⟩)⟩
      have ⟨pos,case⟩ := ih m (by omega) (by omega)
      have le := grow m
      refine ⟨by omega, fun one => ?_⟩
      rcases case (by omega) with hsmall | ⟨k,hk,rfl⟩ | ⟨k,r,h,rfl⟩
      · have := four_seed m hsmall
        omega
      · exact Or.inr (Or.inl ⟨k+2,by omega,by rw [pow_add]; ring⟩)
      · exact Or.inr (Or.inr ⟨k+1,r,h,by rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]; ring⟩)
    · by_cases he : 2∣n
      · obtain ⟨m,rfl⟩ := he
        have odd : Odd m := by exact ⟨m/2,by omega⟩
        by_cases small : m ∈ ({1,3,5,7,11,15,19,23} : Finset ℕ)
        · refine ⟨double_seed m small, fun _ => Or.inr ?_⟩
          by_cases hm : m=1
          · subst m; exact Or.inl ⟨1,by decide,by decide⟩
          · refine Or.inr ⟨0,m,?_,by simp⟩
            simpa [hm] using small
        · have hh := ht m odd small
          exact ⟨by omega,by omega⟩
      · have odd : Odd n := ⟨n/2,by omega⟩
        by_cases small : n ∈ ({5,13,25,29,59,61,79,91,95,101,103,1315} : Finset ℕ)
        · exact ⟨odd_seed n small, fun _ => Or.inl small⟩
        · have hh := ho n hn odd small
          exact ⟨by omega,by omega⟩

end OMA.R_oeis_a300360_R1
