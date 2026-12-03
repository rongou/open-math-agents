import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1

/-! Deficiency-sensitive spectral reduction for the signed-incidence dead-mate case.
Credit: @AmfixXx (Certyfikat); parent by @sanchan, accepted PR #25430.
Let d = |U| + m - n. The fractional EFL theorem of Kahn and Seymour gives
fractional matching gap at least d. A maximal Tutte–Berge barrier then has
at least 2*d nontrivial odd factor-critical components. Rank of the incidence
Gram matrix forces exactly one exceptional component, of order 2*a+1;
b is the sum of the half-orders of the remaining components.
The normalized adjacency second and third moments give the witness in H1.
The arithmetic adapter below is unconditional. H2 is the residual signed
augmentation problem. H1 and H2 remain hypotheses of this reduction, not proofs.
-/
namespace OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (n r m d : ℕ) (K : Finset (Finset (Fin n))),
    3 ≤ r → 1 ≤ d → (∀ A ∈ K, r ≤ A.card) →
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
    (¬ ∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
    K.card = n + m + d →
    (∃ l v : Fin m → Finset (Fin n), (∀ i,l i∈K) ∧ (∀ i,v i∈K) ∧
      Function.Injective l ∧ Function.Injective v ∧ (∀ i j,l i≠v j) ∧ ∀ i,Disjoint (l i) (v i)) →
    (¬ ∃ l v : Fin (m+1) → Finset (Fin n), (∀ i,l i∈K) ∧ (∀ i,v i∈K) ∧
      Function.Injective l ∧ Function.Injective v ∧ (∀ i j,l i≠v j) ∧ ∀ i,Disjoint (l i) (v i)) →
    ∃ a b : ℤ, 2 ≤ a ∧ 4*(d : ℤ)-2 ≤ b ∧ a+b ≤ (m : ℤ) ∧ b+(d : ℤ)-1 < a ∧
      ((r : ℤ)-1)^2*(2*a+4*(b+(d : ℤ)-1)+11) < 2*(a^2+1)

/-- The arithmetic consequence of the spectral witness; no graph lemmas are assumed here. -/
lemma deficiency_bounds (D a b m d : ℤ) (hD : 4 ≤ D) (hd : 1 ≤ d)
    (ha : 2 ≤ a) (hb : 4*d-2 ≤ b) (hm : a+b ≤ m) (hc : b+d-1 < a)
    (htrace : D*(2*a+4*(b+d-1)+11) < 2*(a^2+1)) :
    9*d-4 ≤ m ∧ D*(m+6*d+1) ≤ (m-4*d+2)^2 := by
  have ha0 : 5*d-2 ≤ a := by omega
  have hm0 : 9*d-4 ≤ m := by omega
  let M := m-4*d+2
  have haM : a ≤ M := by dsimp [M]; omega
  have hdiff : 2*(a+10*d-1)+1 ≤ 2*a+4*(b+d-1)+11 := by omega
  have hdiff' := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ D by omega)
  have hbase : D*(a+10*d-1) ≤ a^2 := by nlinarith only [hdiff',htrace,hD]
  have hpos := mul_pos (show 0 < D by omega) (show 0 < 10*d-1 by omega)
  have hDa : D < a := by
    by_contra! h
    have hp := mul_nonneg (show 0 ≤ D-a by omega) (show 0 ≤ a by omega)
    nlinarith only [hbase,hpos,hp]
  have hshift := mul_nonneg (sub_nonneg.mpr haM) (show 0 ≤ M+a-D by omega)
  have hout : D*(M+10*d-1) ≤ M^2 := by nlinarith only [hbase,hshift]
  refine ⟨hm0, ?_⟩
  dsimp [M] at hout
  convert hout using 1 <;> ring

def H2 : Prop :=
  ∀ (n r m d : ℕ) (K U : Finset (Finset (Fin n))) (L R : Fin m → Finset (Fin n)),
    3 ≤ r → r*r+r-1 ≤ n → n ≤ r*((n-r)/(r-1)) → (∃ T∈K,T.card=r) → (∀ A∈K,r ≤ A.card) →
    (∀ A∈K,∀ B∈K,A≠B → (A∩B).card ≤ 1) → (∀ T∈K,n ≤ ((K.erase T).filter fun A => (T∩A).Nonempty).card) →
    (¬ ∃ e : Fin n ≃ Fin n,∀ A∈K.image (Finset.map e.toEmbedding),3 ≤ A.card → ∃ l r : Fin n,A=Finset.Icc l r) →
    (¬ ∃ P Q : Finset (Finset (Fin n)),P∪Q=K ∧ Disjoint P Q ∧ (∀ A∈P,∀ B∈P,A≠B → (A∩B).Nonempty) ∧
    (∀ A∈Q,∀ B∈Q,A≠B → (A∩B).Nonempty)) → (¬ ∃ T⊆K,T.card=3 ∧ ∀ A∈T,∀ B∈T,A≠B → Disjoint A B) →
    (∀ i,L i∈K) → (∀ i,R i∈K) → Function.Injective L → Function.Injective R → (∀ i j,L i≠R j) →
    (∀ i,Disjoint (L i) (R i)) → U⊆K → (∀ A∈U,∀ B∈U,¬ Disjoint A B) → (∀ i,∀ A∈U,¬ Disjoint (L i) A) →
    (∀ i,L i∉U) → (∀ i,R i∉U) → K.card=U.card+2*m → 1 ≤ d → n+d=U.card+m → 4*(r-1) ≤ m →
    (∃ g : (U ∪ univ.image L : Finset _) → ℝ,(∃ A,g A≠0) ∧ (∑ A,g A)=0 ∧
      (∀ A,A.val∈U → g A=0) ∧ ∀ i : Fin n,∑ B,g B*(if i∈B.val then 1 else 0)=0) →
    (∃ i j,i≠j ∧ Disjoint (L i) (L j) ∧ ∀ x∈U,¬ Disjoint x (R i)) →
    9*(d : ℤ)-4 ≤ (m : ℤ) → ((r : ℤ)-1)^2*((m : ℤ)+6*(d : ℤ)+1) ≤ ((m : ℤ)-4*(d : ℤ)+2)^2 →
    ∃ l v : Fin (m+1) → Finset (Fin n),(∀ i,l i∈K) ∧ (∀ i,v i∈K) ∧ Function.Injective l ∧
      Function.Injective v ∧ (∀ i j,l i≠v j) ∧ ∀ i,Disjoint (l i) (v i)

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2 n r K hr gap pack witness size linear degree many disorder nonsplit tri
    m L R U lk rk il ir apart matched sub um lm lo ro count big band dep dead
  by_contra hn
  let d := U.card+m-n
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hnd : n+d=U.card+m := by dsimp [d]; omega
  have hk : K.card=n+m+d := by omega
  obtain ⟨a,b,ha,hb,hab,hc,htrace⟩ :=
    h1 n r m d K hr hd size linear tri hk ⟨L,R,lk,rk,il,ir,apart,matched⟩ hn
  have hrI : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hD : 4 ≤ ((r : ℤ)-1)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (r : ℤ)-3 by omega) (show 0 ≤ (r : ℤ)+1 by omega)]
  have hdI : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  obtain ⟨hmlow,hgap⟩ := deficiency_bounds _ a b (m : ℤ) (d : ℤ) hD hdI ha hb hab hc htrace
  obtain ⟨S,i,j,hS,hi,hj,hij,hdis,hdead⟩ := dead
  exact hn (h2 n r m d K U L R hr gap pack witness size linear degree disorder nonsplit tri
    lk rk il ir apart matched sub um lm lo ro count hd hnd band dep ⟨i,j,hij,hdis,hdead⟩ hmlow hgap)

end OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H1_R1
