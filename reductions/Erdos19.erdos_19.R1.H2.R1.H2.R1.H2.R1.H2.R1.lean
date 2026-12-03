import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1

/-! Double-star spectral obstruction. Credit: @AmfixXx (Certyfikat),
parent @sanchan, accepted PR #25430.
In each star the mandatory disjointness edges form a factor-critical flower:
root--R_c--L_c, and root--R_i--L_i--L_c for all other i. Explicit matching
rotations expose any vertex. With different unmatched roots, a cross edge
would augment the matching, so all cross intersections have size one.
For a cluster C, write d_B = |B|-1. Its Gram quadratic form is
(sum w)^2 + sum d_B*w_B^2 - 2*sum_disjoint w_B*w_D.
Both clusters cannot admit nonnegative negative-energy vectors: normalize
both by their positive sums and subtract their incidence combinations.
H1 isolates this local result for arbitrary nonnegative incidence weights.
H2 is the residual augmentation problem with the necessary full weighted
flower budget. The helpers give its scalar energy, completion of squares,
and the cancellation obstruction. Neither hypothesis is a completed proof.
-/
namespace OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (n m : ℕ) (K : Finset (Finset (Fin n))) (L R : Fin m → Finset (Fin n)),
    (∀ A∈K,∀ B∈K,A≠ B → (A∩B).card≤1) →
    (∀ i,L i∈K) → (∀ i,R i∈K) → Function.Injective L → Function.Injective R →
    (∀ i j,L i≠ R j) → (∀ i,Disjoint (L i) (R i)) →
    (¬ ∃ l v : Fin (m+1) → Finset (Fin n),(∀ i,l i∈K) ∧ (∀ i,v i∈K) ∧ Function.Injective l ∧
      Function.Injective v ∧ (∀ i j,l i≠ v j) ∧ ∀ i,Disjoint (l i) (v i)) →
    ∀ (P Q : Finset (Fin m)) (i j : Fin m) (x y : Finset (Fin n)),
    Disjoint P Q → i∈P → j∈Q → 2≤ P.card → 2≤ Q.card →
    (∀ h∈P,h≠ i → Disjoint (L i) (L h)) → (∀ h∈Q,h≠ j → Disjoint (L j) (L h)) →
    x∈K → y∈K → (∀ h,L h≠ x ∧ R h≠ x ∧ L h≠ y ∧ R h≠ y) →
    (∀ h∈P,Disjoint x (R h)) → (∀ h∈Q,Disjoint y (R h)) → x≠ y →
    ∃ (S : Finset (Fin m)) (c : Fin m) (z : Finset (Fin n)),
      ((S=P ∧ c=i ∧ z=x) ∨ (S=Q ∧ c=j ∧ z=y)) ∧ c∈S ∧
      ∀ w : Finset (Fin n) → ℝ,(∀ A,0≤ w A) →
      2*(∑ h∈S,(w z+w (L h))*w (R h))+2*w (L c)*(∑ h∈S.erase c,w (L h)) ≤
        ((z.card:ℝ)-1)*w z^2+(∑ h∈S,((((L h).card:ℝ)-1)*w (L h)^2+(((R h).card:ℝ)-1)*w (R h)^2))

/-- The uniform-size energy of the mandatory flower, with integral weights. -/
lemma uniform_energy (h k : ℤ) :
    h*(2*(h*(h-1))^2+(2*(h-1))^2+2*(k-1)*h^2)-
      (4*(h*(h-1))*(2*(h-1))+4*(k-1)*(h*(h-1))*h+2*(k-1)*h^2) =
    2*h*(h-1)*((h-1)*(h^2-2)-(k-1)*h) := by ring

/-- At unit weights the necessary budget is 6k-2 in offset sizes. -/
lemma unit_budget (X Y Z k : ℤ)
    (h : 4*(1:ℤ)*1+4*(k-1)*1*1+2*(k-1)*1^2 ≤ 1^2*X+1^2*Y+1^2*Z) :
    6*k-2 ≤ X+Y+Z := by nlinarith only [h]

/-- Scaled cancellation avoids division when comparing two negative forms. -/
lemma scaled_cross_contradiction (s t A B : ℝ) (hs : 0<s) (ht : 0<t)
    (hA : A<s^2) (hB : B<t^2)
    (hGram : 0≤ t^2*A+s^2*B-2*s^2*t^2) : False := by
  have hp := mul_lt_mul_of_pos_left hA (show 0<t^2 by positivity)
  have hq := mul_lt_mul_of_pos_left hB (show 0<s^2 by positivity)
  nlinarith only [hp,hq,hGram]

/-- Completion of squares for the central length-two path. -/
lemma bridge_complete (d a b u : ℝ) (hd : d≠0) :
    d*u^2-2*(a+b)*u = d*(u-(a+b)/d)^2-(a+b)^2/d := by
  field_simp [hd] <;> ring

/-- Completion of squares for the two internal vertices of a leaf path. -/
lemma leaf_complete (p q a b u v : ℝ) (hp : p≠0) (hdet : p*q-1≠0) :
    p*u^2+q*v^2-2*u*v-2*a*u-2*b*v =
      p*(u-(a+v)/p)^2+(q-1/p)*(v-(a+p*b)/(p*q-1))^2-
      (q*a^2+2*a*b+p*b^2)/(p*q-1) := by
  field_simp [hp,hdet] <;> ring

def H2 : Prop :=
  ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), 3≤ r → r*r+r-1≤ n → n≤ r*((n-r)/(r-1)) →
    (∃ T∈K,T.card=r) → (∀ A∈K,r≤ A.card) → (∀ A∈K,∀ B∈K,A≠ B → (A∩B).card≤1) →
    (∀ T∈K,n≤((K.erase T).filter fun A => (T∩A).Nonempty).card) → 3≤(K.filter fun A => 3≤ A.card).card →
    (¬ ∃ e : Fin n ≃ Fin n,∀ A∈K.image (Finset.map e.toEmbedding),3≤ A.card → ∃ l v : Fin n,A=Finset.Icc l v) →
    (¬ ∃ P Q : Finset (Finset (Fin n)),P∪Q=K ∧ Disjoint P Q ∧
      (∀ A∈P,∀ B∈P,A≠ B → (A∩B).Nonempty) ∧ (∀ A∈Q,∀ B∈Q,A≠ B → (A∩B).Nonempty)) →
    (¬ ∃ T⊆K,T.card=3 ∧ ∀ A∈T,∀ B∈T,A≠ B → Disjoint A B) →
    ∀ (m : ℕ) (L R : Fin m → Finset (Fin n)) (U : Finset (Finset (Fin n))),
    (∀ i,L i∈K) → (∀ i,R i∈K) → Function.Injective L → Function.Injective R → (∀ i j,L i≠ R j) →
    (∀ i,Disjoint (L i) (R i)) → U⊆K → (∀ A∈U,∀ B∈U,¬ Disjoint A B) → (∀ i,∀ A∈U,¬ Disjoint (L i) A) →
    (∀ i,L i∉U) → (∀ i,R i∉U) → (K.card=U.card+2*m) → (n < U.card+m) → (4 * (r - 1) ≤ m) →
    (∃ g : (U∪univ.image L : Finset _) → ℝ,(∃ A,g A≠0) ∧ (∑ A,g A)=0 ∧
      (∀ A,A.val∈U → g A=0) ∧ ∀ i : Fin n,(∑ B,g B*(if i∈B.val then 1 else 0))=0) →
    ∀ (P Q : Finset (Fin m)) (i j : Fin m) (x y : Finset (Fin n)),
    Disjoint P Q → i∈P → j∈Q → r≤ P.card → r≤ Q.card →
    (∀ a∈P,a≠ i → Disjoint (L i) (L a)) → (∀ b∈Q,b≠ j → Disjoint (L j) (L b)) → x∈U → y∈U →
    (∀ a∈P,∀ v∈U,Disjoint v (R a) ↔ v=x) → (∀ b∈Q,∀ v∈U,Disjoint v (R b) ↔ v=y) →
    (x≠ y → ∀ a∈P,∀ b∈Q,¬ Disjoint (L a) (L b)) →
    (x≠ y → ∃ (S : Finset (Fin m)) (c : Fin m) (z : Finset (Fin n)),
      ((S=P ∧ c=i ∧ z=x) ∨ (S=Q ∧ c=j ∧ z=y)) ∧ c∈S ∧
      ∀ w : Finset (Fin n) → ℝ,(∀ A,0≤ w A) →
      2*(∑ h∈S,(w z+w (L h))*w (R h))+2*w (L c)*(∑ h∈S.erase c,w (L h)) ≤
        ((z.card:ℝ)-1)*w z^2+(∑ h∈S,((((L h).card:ℝ)-1)*w (L h)^2+(((R h).card:ℝ)-1)*w (R h)^2))) →
    ∃ l v : Fin (m+1) → Finset (Fin n),(∀ i,l i∈K) ∧ (∀ i,v i∈K) ∧ Function.Injective l ∧
      Function.Injective v ∧ (∀ i j,l i≠ v j) ∧ ∀ i,Disjoint (l i) (v i)

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 n r K hr gap pack witness size linear degree many disorder nonsplit tri
    m L R U lk rk il ir apart matched sub um lm lo ro count big band dep stars
  by_contra hn
  obtain ⟨P,Q,i,j,x,y,hPQ,hi,hj,hP,hQ,hstarP,hstarQ,hx,hy,hrootP,hrootQ,hcross⟩ := stars
  have h2P : 2 ≤ P.card := by omega
  have h2Q : 2 ≤ Q.card := by omega
  have hfresh : ∀ h,L h≠ x ∧ R h≠ x ∧ L h≠ y ∧ R h≠ y := by
    intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro he; exact lo h (he.symm ▸ hx)
    · intro he; exact ro h (he.symm ▸ hx)
    · intro he; exact lo h (he.symm ▸ hy)
    · intro he; exact ro h (he.symm ▸ hy)
  have hp : ∀ a∈P,Disjoint x (R a) := fun a ha => (hrootP a ha x hx).mpr rfl
  have hq : ∀ a∈Q,Disjoint y (R a) := fun a ha => (hrootQ a ha y hy).mpr rfl
  apply hn
  apply h2 n r K hr gap pack witness size linear degree many disorder nonsplit tri
    m L R U lk rk il ir apart matched sub um lm lo ro count big band dep
    P Q i j x y hPQ hi hj hP hQ hstarP hstarQ hx hy hrootP hrootQ hcross
  intro hxy
  obtain ⟨S,c,z,hsel,hc,hbudget⟩ := h1 n m K L R linear lk rk il ir apart matched hn
    P Q i j x y hPQ hi hj h2P h2Q hstarP hstarQ (sub hx) (sub hy) hfresh hp hq hxy
  exact ⟨S,c,z,hsel,hc,hbudget⟩

end OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H2_R1
