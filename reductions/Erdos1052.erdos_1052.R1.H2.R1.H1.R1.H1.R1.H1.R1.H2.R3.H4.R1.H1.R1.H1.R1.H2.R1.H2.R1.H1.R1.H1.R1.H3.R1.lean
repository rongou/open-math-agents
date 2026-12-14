import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin

/-! Four original frontier states suffice for the prime-127 child. TheBarLab
provided the registered recurrence, W43 and W36 developed the search, and W114
encoded the exact price rows. The 156 local states below use explicit proper factors
to certify every disallowed composite. The retained states preserve fuel,
multiplicity of three, scale and the full set of prime factors. -/

open Finset
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-- The exact level-41 witness at 383. -/
def H1 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 41 383 0 70368744177664 {13,43,47,61,127,151,383} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

/-- The exact level-41 witness at 191. -/
def H2 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 41 191 0 35184372088832 {13,43,47,61,127,151,191} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

/-- The exact level-41 witness at 257. -/
def H3 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 41 257 0 1099511627776 {13,47,61,127,151,257} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

/-- The exact level-41 witness at 281. -/
def H4 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 41 281 0 1099511627776 {13,43,61,127,151,281} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

section

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
    have fromFinite {m n : ℕ} (S : Finset (Finset ℕ))
        (P : Fin m → Fin n → Finset ℕ → Prop)
        (d : ∀ k j U, Decidable (P k j U))
        (empty : ((((Finset.univ : Finset (Fin m)).product
          (Finset.univ : Finset (Fin n))).product S).filter
            (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false)).card = 0) :
        ∀ k j U, U ∈ S → P k j U := by
      intro k j U member
      haveI : Decidable (P k j U) := d k j U
      by_cases good : P k j U
      · exact good
      · have failed : @decide (P k j U) (d k j U) = false := by simp [good]
        have found : ((k,j),U) ∈ (((Finset.univ : Finset (Fin m)).product
            (Finset.univ : Finset (Fin n))).product S).filter
              (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,member⟩,failed⟩
        exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr ⟨_,found⟩)) empty)
    let Family := ℕ → ℕ → ℕ → ℕ → Finset ℕ → Prop
    let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
    let step (W : Family) (l b c D : ℕ) (X : Finset ℕ) : Prop :=
      let K := 3^(c+1)*(∏f∈X,f)
      2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
      2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
      (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
      (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
      (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
       1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
      (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
       1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
       2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
      (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
       ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
      ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
       1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
       W l y (c-j.val) (D*2^k.val) (insert y (X \ U))
    let valid (W : Family) : Prop :=
      (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X → step W l b c D X
    let has : Family := fun l b c D X => ∃ W : Family, W l b c D X ∧ valid W
    have transport {A B : Family}
        (inside : ∀ l b c D X, A l b c D X → B l b c D X)
        {l b c D : ℕ} {X : Finset ℕ} (h : step A l b c D X) : step B l b c D X := by
      rcases h with ht | ⟨z,H,e,cost,rate,he,hH,hD,hr,hc,hm,hs,hp,hb,edges⟩
      · exact Or.inl ht
      · refine Or.inr ⟨z,H,e,cost,rate,he,hH,hD,hr,hc,hm,hs,hp,hb,?_⟩
        intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hprime hx
        exact inside _ _ _ _ _ (edges k j U hU hk hlo hhi hprime hx)
    have unfoldWitness {l b c D : ℕ} {X : Finset ℕ}
        (h : has (l+1) b c D X) : step has l b c D X := by
      obtain ⟨W, hw, hclosed⟩ := h
      exact transport (fun _ _ _ _ _ ht => ⟨W, ht, hclosed⟩) (hclosed.2 l b c D X hw)
    have extend {l b c D : ℕ} {X : Finset ℕ} (row : step has l b c D X) :
        has (l+1) b c D X := by
      let W : Family := fun t p j n S =>
        (t=l+1 ∧ p=b ∧ j=c ∧ n=D ∧ S=X) ∨ has t p j n S
      have includeOld : ∀ t p j n S, has t p j n S → W t p j n S :=
        fun _ _ _ _ _ h => Or.inr h
      refine ⟨W, Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩, ?_, ?_⟩
      · intro p j n S h
        rcases h with ⟨h,_,_,_,_⟩ | ⟨Q,hq,hz,_⟩
        · omega
        · exact hz p j n S hq
      · intro t p j n S h
        rcases h with ⟨ht,rfl,rfl,rfl,rfl⟩ | h
        · obtain rfl : t=l := by omega
          exact transport includeOld row
        · exact transport includeOld (unfoldWitness h)
    let composite (ds : List ℕ) (q : ℕ) : Bool :=
      ds.any fun d => decide (1<d ∧ d<q ∧ q%d=0)
    have soundFactor {ds : List ℕ} {q : ℕ} (h : composite ds q = true) : ¬q.Prime := by
      change (ds.any fun d => decide (1<d ∧ d<q ∧ q%d=0)) = true at h
      obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
      obtain ⟨big,small,divides⟩ : 1<d ∧ d<q ∧ q%d=0 := of_decide_eq_true hd
      intro prime
      have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero divides
      rcases (Nat.dvd_prime prime).1 hdq with h | h <;> omega
    have checked (l b c D : ℕ) (X : Finset ℕ) (z H e : ℕ) (cost : ℕ → ℚ)
        (rate : ℚ) (ds : List ℕ) (cs : Finset (ℕ × ℕ × ℕ × Finset ℕ))
        (scalars :
          2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2 ≤ 1 ∧
          2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
          (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
            ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2-1/(2:ℚ)^100)
        (mersenne : ∀ k : Fin e, let q := 2^k.val-1
          q < z ∨ q∈({23,137,547}:Finset ℕ) ∨ composite ds q = true)
        (special : ∀ _ : Fin 1, ∀ j : Fin (c+2), ∀ U∈X.powerset, let q := v 1 j U
          1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152≠1)
        (prices : ∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset,
          let q := v k j U
          1 ≤ k.val → z ≤ q → q ≤ H → j.val≠0 ∨ U.Nonempty →
          2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate + ∑f∈U,cost f ∨ composite ds q = true)
        (edges : ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset,
          let y := v k j U
          1 ≤ k.val → b < y → y < z → y∉({23,137,547}:Finset ℕ) →
          (y,c-j.val,D*2^k.val,insert y (X \ U)) ∈ cs ∨ composite ds y = true)
        (sub : ∀ t∈cs, has l t.1 t.2.1 t.2.2.1 t.2.2.2) :
        has (l+1) b c D X := by
      apply extend
      obtain ⟨he,hH,hD,hr,hc,hb⟩ := scalars
      refine Or.inr ⟨z,H,e,cost,rate,he,hH,hD,hr,hc,?_,?_,?_,hb,?_⟩
      · intro k
        rcases mersenne k with small | exc | bad
        · exact Or.inl small
        · exact Or.inr (Or.inr exc)
        · exact Or.inr (Or.inl (soundFactor bad))
      · intro j U hU
        dsimp only [v]
        intro hj hlo hhi eq1
        exact False.elim (special (0:Fin 1) j U hU hj hlo hhi eq1)
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi prime used
        rcases prices k j U hU hk hlo hhi used with paid | bad
        · exact paid
        · exact False.elim (soundFactor bad prime)
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi prime exc
        rcases edges k j U hU hk hlo hhi exc with member | bad
        · exact sub _ member
        · exact False.elim (soundFactor bad prime)
    change has 41 383 0 70368744177664 {13,43,47,61,127,151,383} →
      has 41 191 0 35184372088832 {13,43,47,61,127,151,191} →
      has 41 257 0 1099511627776 {13,47,61,127,151,257} →
      has 41 281 0 1099511627776 {13,43,61,127,151,281} →
      has 43 127 1 68719476736 {13,19,43,47,61,127}
    intro h1 h2 h3 h4
    have n369492 : has 40 751 1 281474976710656 {13,43,127,487,607,751} := by
      refine checked 39 751 1 281474976710656 {13,43,127,487,607,751} 752 4129 13
        (fun f => ((if f=13 then 79 else if f=43 then 64 else if f=127 then 87 else if f=607 then 109 else 32) : ℚ)/65536) (87/65536 : ℚ)
        [3,5,7,13,19,23] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369491 : has 41 607 1 17592186044416 {13,43,47,127,487,607} := by
      refine checked 40 607 1 17592186044416 {13,43,47,127,487,607} 752 1922 13
        (fun f => ((if f=13 then 40 else if f=127 then 44 else if f=607 then 55 else 35) : ℚ)/32768) (44/32768 : ℚ)
        [3,5,7,13,17,23,31,53] {(751,1,281474976710656,{13,43,127,487,607,751})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369492
    have n369490 : has 41 563 0 2199023255552 {13,19,43,127,487,563} := by
      refine checked 40 563 0 2199023255552 {13,19,43,127,487,563} 564 2037 13
        (fun f => ((if f=13 then 40 else if f=19 then 109 else 33) : ℚ)/32768) (33/32768 : ℚ)
        [3,5,7,17,23] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369489 : has 42 487 1 549755813888 {13,19,43,47,127,487} := by
      refine checked 41 487 1 549755813888 {13,19,43,47,127,487} 608 1656 13
        (fun f => ((if f=47 then 22 else if f=127 then 11 else 10) : ℚ)/8192) (11/8192 : ℚ)
        [3,5,7,13,17,23] {(563,0,2199023255552,{13,19,43,127,487,563}),(607,1,17592186044416,{13,43,47,127,487,607})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369490
        · exact n369491
    have n369488 : has 40 751 0 4503599627370496 {13,43,61,127,383,607,751} := by
      refine checked 39 751 0 4503599627370496 {13,43,61,127,383,607,751} 752 4995 13
        (fun f => ((if f=13 then 158 else if f=43 then 118 else if f=61 then 135 else if f=383 then 172 else if f=607 then 217 else 53) : ℚ)/131072) (53/131072 : ℚ)
        [3,5,7,17,19,23] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369487 : has 41 607 0 281474976710656 {13,43,47,61,127,383,607} := by
      refine checked 40 607 0 281474976710656 {13,43,47,61,127,383,607} 752 2080 13
        (fun f => ((if f=13 then 20 else if f=61 then 17 else if f=383 then 22 else if f=607 then 28 else 16) : ℚ)/16384) (16/16384 : ℚ)
        [3,5,7,17,23,31,53] {(751,0,4503599627370496,{13,43,61,127,383,607,751})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369488
    have n369486 : has 38 1213 0 72057594037927936 {13,43,127,383,487,751,1213} := by
      refine checked 37 1213 0 72057594037927936 {13,43,127,383,487,751,1213} 1214 7348 13
        (fun f => ((if f=13 then 40 else if f=43 then 12 else if f=383 then 43 else if f=751 then 11 else 9) : ℚ)/32768) (9/32768 : ℚ)
        [3,5,7,17,19,23,31,139] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369485 : has 38 1117 0 72057594037927936 {127,383,487,607,751,1117} := by
      refine checked 37 1117 0 72057594037927936 {127,383,487,607,751,1117} 1118 8930 13
        (fun f => ((if f=383 then 86 else if f=607 then 109 else if f=751 then 22 else 15) : ℚ)/65536) (15/65536 : ℚ)
        [3,5,7,17,19,23,31] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369484 : has 39 751 0 36028797018963968 {13,43,127,383,487,607,751} := by
      refine checked 38 751 0 36028797018963968 {13,43,127,383,487,607,751} 1214 4458 13
        (fun f => ((if f=13 then 40 else if f=383 then 43 else 15) : ℚ)/32768) (15/32768 : ℚ)
        [3,5,7,17,19,23] {(1117,0,72057594037927936,{127,383,487,607,751,1117}),(1213,0,72057594037927936,{13,43,127,383,487,751,1213})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369485
        · exact n369486
    have n369483 : has 40 607 0 2251799813685248 {13,43,47,127,383,487,607} := by
      refine checked 39 607 0 2251799813685248 {13,43,47,127,383,487,607} 752 5493 13
        (fun f => ((if f=13 then 79 else if f=43 then 59 else if f=383 then 86 else if f=607 then 109 else 24) : ℚ)/65536) (24/65536 : ℚ)
        [3,5,7,17,23,31,53] {(751,0,36028797018963968,{13,43,127,383,487,607,751})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369484
    have n369482 : has 41 487 0 70368744177664 {13,19,43,47,127,383,487} := by
      refine checked 40 487 0 70368744177664 {13,19,43,47,127,383,487} 608 3585 13
        (fun f => ((if f=13 then 79 else if f=43 then 59 else if f=47 then 175 else if f=383 then 86 else 37) : ℚ)/65536) (37/65536 : ℚ)
        [3,5,7,11,17,23,71,97,167] {(607,0,2251799813685248,{13,43,47,127,383,487,607})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369483
    have n369481 : has 42 383 0 8796093022208 {13,19,43,47,61,127,383} := by
      refine checked 41 383 0 8796093022208 {13,19,43,47,61,127,383} 608 1807 13
        (fun f => ((if f=13 then 40 else if f=47 then 88 else if f=383 then 43 else 37) : ℚ)/32768) (37/32768 : ℚ)
        [3,5,7,11,17,23,71,97,167] {(487,0,70368744177664,{13,19,43,47,127,383,487}),(607,0,281474976710656,{13,43,47,61,127,383,607})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369482
        · exact n369487
    have n369480 : has 41 487 0 4398046511104 {19,43,47,127,311,487} := by
      refine checked 40 487 0 4398046511104 {19,43,47,127,311,487} 488 6906 13
        (fun f => ((if f=19 then 217 else if f=43 then 24 else if f=47 then 175 else 19) : ℚ)/65536) (19/65536 : ℚ)
        [3,5,7,11,13,17,23] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369479 : has 42 311 0 549755813888 {19,43,47,61,127,311} := by
      refine checked 41 311 0 549755813888 {19,43,47,61,127,311} 488 2779 13
        (fun f => ((if f=19 then 55 else if f=47 then 44 else if f=61 then 17 else 12) : ℚ)/16384) (12/16384 : ℚ)
        [3,5,7,11,13,17,23] {(487,0,4398046511104,{19,43,47,127,311,487})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369480
    have n369478 : has 39 1117 0 70368744177664 {127,281,487,607,1117} := by
      refine checked 38 1117 0 70368744177664 {127,281,487,607,1117} 1118 6672 13
        (fun f => ((if f=281 then 117 else if f=607 then 109 else 20) : ℚ)/65536) (20/65536 : ℚ)
        [3,5,7,17,23,31] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369477 : has 40 607 0 35184372088832 {13,43,127,281,487,607} := by
      refine checked 39 607 0 35184372088832 {13,43,127,281,487,607} 1118 15230 13
        (fun f => ((if f=13 then 316 else if f=43 then 96 else if f=281 then 468 else if f=607 then 433 else 35) : ℚ)/262144) (35/262144 : ℚ)
        [3,5,7,17,23] {(1117,0,70368744177664,{127,281,487,607,1117})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369478
    have n369476 : has 41 487 0 1099511627776 {13,19,43,127,281,487} := by
      refine checked 40 487 0 1099511627776 {13,19,43,127,281,487} 608 2165 13
        (fun f => ((if f=13 then 40 else if f=281 then 59 else 31) : ℚ)/32768) (31/32768 : ℚ)
        [3,5,7,11,17,23,71,97,167] {(607,0,35184372088832,{13,43,127,281,487,607})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369477
    have n369475 : has 42 281 0 137438953472 {13,19,43,61,127,281} := by
      refine checked 41 281 0 137438953472 {13,19,43,61,127,281} 488 2870 13
        (fun f => ((if f=19 then 217 else if f=43 then 59 else if f=61 then 68 else if f=127 then 46 else if f=281 then 117 else 79) : ℚ)/65536) (46/65536 : ℚ)
        [3,5,7,17,23] {(487,0,1099511627776,{13,19,43,127,281,487})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369476
    have n369474 : has 40 751 0 70368744177664 {13,61,127,257,607,751} := by
      refine checked 39 751 0 70368744177664 {13,61,127,257,607,751} 752 3570 13
        (fun f => ((if f=13 then 79 else if f=61 then 68 else if f=607 then 109 else 37) : ℚ)/65536) (37/65536 : ℚ)
        [3,5,7,13,17,19,23] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369473 : has 41 607 0 4398046511104 {13,47,61,127,257,607} := by
      refine checked 40 607 0 4398046511104 {13,47,61,127,257,607} 752 2058 13
        (fun f => ((if f=13 then 10 else if f=61 then 9 else if f=607 then 14 else 8) : ℚ)/8192) (8/8192 : ℚ)
        [3,5,7,13,17,23,31,53] {(751,0,70368744177664,{13,61,127,257,607,751})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369474
    have n369472 : has 38 1213 0 1125899906842624 {13,127,257,487,751,1213} := by
      refine checked 37 1213 0 1125899906842624 {13,127,257,487,751,1213} 1214 8167 13
        (fun f => ((if f=13 then 158 else if f=257 then 64 else if f=751 then 44 else 33) : ℚ)/131072) (33/131072 : ℚ)
        [3,5,7,17,19,23,31,139] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369471 : has 39 751 0 562949953421312 {13,127,257,487,607,751} := by
      refine checked 38 751 0 562949953421312 {13,127,257,487,607,751} 1214 4394 13
        (fun f => ((if f=13 then 40 else if f=257 then 16 else 15) : ℚ)/32768) (15/32768 : ℚ)
        [3,5,7,13,17,19,23] {(1213,0,1125899906842624,{13,127,257,487,751,1213})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369472
    have n369470 : has 40 607 0 35184372088832 {13,47,127,257,487,607} := by
      refine checked 39 607 0 35184372088832 {13,47,127,257,487,607} 752 4057 13
        (fun f => ((if f=13 then 79 else if f=607 then 109 else 33) : ℚ)/65536) (33/65536 : ℚ)
        [3,5,7,13,17,23,31,53] {(751,0,562949953421312,{13,127,257,487,607,751})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369471
    have n369469 : has 41 487 0 1099511627776 {13,19,47,127,257,487} := by
      refine checked 40 487 0 1099511627776 {13,19,47,127,257,487} 608 3132 13
        (fun f => ((if f=13 then 40 else if f=47 then 88 else 21) : ℚ)/32768) (21/32768 : ℚ)
        [3,5,7,11,13,17,23,71,97,167] {(607,0,35184372088832,{13,47,127,257,487,607})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369470
    have n369468 : has 42 257 0 137438953472 {13,19,47,61,127,257} := by
      refine checked 41 257 0 137438953472 {13,19,47,61,127,257} 608 1791 13
        (fun f => ((if f=13 then 20 else if f=47 then 44 else 19) : ℚ)/16384) (19/16384 : ℚ)
        [3,5,7,11,13,17,23,71,97,167] {(487,0,1099511627776,{13,19,47,127,257,487}),(607,0,4398046511104,{13,47,61,127,257,607})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369469
        · exact n369473
    have n369467 : has 40 751 0 35184372088832 {13,43,127,227,487,751} := by
      refine checked 39 751 0 35184372088832 {13,43,127,227,487,751} 752 10095 13
        (fun f => ((if f=13 then 94 else if f=43 then 24 else if f=227 then 145 else if f=751 then 22 else 13) : ℚ)/65536) (13/65536 : ℚ)
        [3,5,7,17,19,23] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369466 : has 41 487 0 2199023255552 {13,43,47,127,227,487} := by
      refine checked 40 487 0 2199023255552 {13,43,47,127,227,487} 752 3604 13
        (fun f => ((if f=13 then 79 else if f=43 then 59 else if f=227 then 145 else 37) : ℚ)/65536) (37/65536 : ℚ)
        [3,5,7,17,23,31,53] {(751,0,35184372088832,{13,43,127,227,487,751})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369467
    have n369465 : has 42 227 0 274877906944 {13,43,47,61,127,227} := by
      refine checked 41 227 0 274877906944 {13,43,47,61,127,227} 488 18720 13
        (fun f => ((if f=43 then 470 else if f=47 then 1399 else if f=61 then 538 else if f=127 then 57 else if f=227 then 1158 else 631) : ℚ)/524288) (57/524288 : ℚ)
        [3,5,7,11,17,23] {(487,0,2199023255552,{13,43,47,127,227,487})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369466
    have n369464 : has 39 1213 0 4503599627370496 {13,43,61,127,191,751,1213} := by
      refine checked 38 1213 0 4503599627370496 {13,43,61,127,191,751,1213} 1214 10834 13
        (fun f => ((if f=13 then 158 else if f=43 then 48 else if f=61 then 135 else if f=751 then 44 else 25) : ℚ)/131072) (25/131072 : ℚ)
        [3,5,7,17,19,23,31,131,139] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369463 : has 39 1117 0 4503599627370496 {61,127,191,607,751,1117} := by
      refine checked 38 1117 0 4503599627370496 {61,127,191,607,751,1117} 1118 14666 13
        (fun f => ((if f=61 then 135 else if f=607 then 217 else if f=751 then 44 else 18) : ℚ)/131072) (18/131072 : ℚ)
        [3,5,7,17,19,23,31,131] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369462 : has 40 751 0 2251799813685248 {13,43,61,127,191,607,751} := by
      refine checked 39 751 0 2251799813685248 {13,43,61,127,191,607,751} 1214 5047 13
        (fun f => ((if f=13 then 40 else if f=61 then 34 else 13) : ℚ)/32768) (13/32768 : ℚ)
        [3,5,7,17,19,23,131] {(1117,0,4503599627370496,{61,127,191,607,751,1117}),(1213,0,4503599627370496,{13,43,61,127,191,751,1213})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369463
        · exact n369464
    have n369461 : has 41 607 0 140737488355328 {13,43,47,61,127,191,607} := by
      refine checked 40 607 0 140737488355328 {13,43,47,61,127,191,607} 752 7221 13
        (fun f => ((if f=13 then 158 else if f=43 then 118 else if f=61 then 135 else if f=607 then 217 else 37) : ℚ)/131072) (37/131072 : ℚ)
        [3,5,7,13,17,23,31,53] {(751,0,2251799813685248,{13,43,61,127,191,607,751})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369462
    have n369460 : has 37 1663 0 4611686018427387904 {43,127,191,487,751,1213,1663} := by
      refine checked 36 1663 0 4611686018427387904 {43,127,191,487,751,1213,1663} 1664 195769 13
        (fun f => ((if f=43 then 763 else if f=487 then 270 else if f=751 then 699 else 22) : ℚ)/2097152) (22/2097152 : ℚ)
        [3,5,7,17,23,31,53,131,139] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369459 : has 38 1213 0 36028797018963968 {13,43,127,191,487,751,1213} := by
      refine checked 37 1213 0 36028797018963968 {13,43,127,191,487,751,1213} 1664 113028 13
        (fun f => ((if f=43 then 1525 else if f=191 then 75 else if f=487 then 539 else if f=751 then 1397 else if f=1213 then 75 else 1272) : ℚ)/4194304) (75/4194304 : ℚ)
        [3,5,17,19,23,31,131,139] {(1663,0,4611686018427387904,{43,127,191,487,751,1213,1663})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369460
    have n369458 : has 37 1213 0 72057594037927936 {127,191,487,751,1117,1213} := by
      refine checked 36 1213 0 72057594037927936 {127,191,487,751,1117,1213} 1214 74879 13
        (fun f => ((if f=487 then 135 else if f=751 then 350 else 29) : ℚ)/1048576) (29/1048576 : ℚ)
        [3,5,7,17,19,23,31,131,139] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369457 : has 38 1117 0 36028797018963968 {127,191,487,607,751,1117} := by
      refine checked 37 1117 0 36028797018963968 {127,191,487,607,751,1117} 1214 9979 13
        (fun f => ((if f=751 then 44 else 27) : ℚ)/131072) (27/131072 : ℚ)
        [3,5,7,17,19,23,31,131] {(1213,0,72057594037927936,{127,191,487,751,1117,1213})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369458
    have n369456 : has 39 751 0 18014398509481984 {13,43,127,191,487,607,751} := by
      refine checked 38 751 0 18014398509481984 {13,43,127,191,487,607,751} 1214 26636 13
        (fun f => ((if f=13 then 631 else if f=43 then 191 else if f=487 then 68 else if f=607 then 54 else if f=751 then 175 else 40) : ℚ)/524288) (40/524288 : ℚ)
        [3,5,7,17,19,23,131] {(1117,0,36028797018963968,{127,191,487,607,751,1117}),(1213,0,36028797018963968,{13,43,127,191,487,751,1213})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369457
        · exact n369459
    have n369455 : has 40 607 0 1125899906842624 {13,43,47,127,191,487,607} := by
      refine checked 39 607 0 1125899906842624 {13,43,47,127,191,487,607} 752 137280 13
        (fun f => ((if f=13 then 2997 else if f=43 then 763 else if f=487 then 270 else if f=607 then 3461 else 31) : ℚ)/2097152) (31/2097152 : ℚ)
        [3,5,7,11,13,17,23,31,43,53,131] {(751,0,18014398509481984,{13,43,127,191,487,607,751})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369456
    have n369454 : has 41 487 0 35184372088832 {13,19,43,47,127,191,487} := by
      refine checked 40 487 0 35184372088832 {13,19,43,47,127,191,487} 608 17667 13
        (fun f => ((if f=13 then 158 else if f=43 then 118 else if f=47 then 350 else if f=487 then 17 else 15) : ℚ)/131072) (15/131072 : ℚ)
        [3,5,7,11,17,23,31,71,97,167,317] {(607,0,1125899906842624,{13,43,47,127,191,487,607})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369455
    have n369453 : has 42 191 0 4398046511104 {13,19,43,47,61,127,191} := by
      refine checked 41 191 0 4398046511104 {13,19,43,47,61,127,191} 608 4247 13
        (fun f => ((if f=13 then 79 else if f=43 then 59 else if f=47 then 175 else if f=61 then 68 else 31) : ℚ)/65536) (31/65536 : ℚ)
        [3,5,7,11,17,23,31,71,97,167] {(487,0,35184372088832,{13,19,43,47,127,191,487}),(607,0,140737488355328,{13,43,47,61,127,191,607})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369454
        · exact n369461
    have n369452 : has 40 1523 0 35184372088832 {13,43,61,151,751,1523} := by
      refine checked 39 1523 0 35184372088832 {13,43,61,151,751,1523} 1524 4948 13
        (fun f => ((if f=13 then 79 else if f=61 then 68 else if f=151 then 28 else 27) : ℚ)/65536) (27/65536 : ℚ)
        [3,23] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369451 : has 40 1117 1 17592186044416 {61,127,151,751,1117} := by
      refine checked 39 1117 1 17592186044416 {61,127,151,751,1117} 1118 5199 13
        (fun f => ((if f=61 then 135 else if f=127 then 87 else if f=151 then 73 else 51) : ℚ)/131072) (87/131072 : ℚ)
        [3,5,7,17,19,23,31] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369450 : has 40 1031 0 70368744177664 {13,61,127,151,751,1031} := by
      refine checked 39 1031 0 70368744177664 {13,61,127,151,751,1031} 1032 6447 13
        (fun f => ((if f=13 then 158 else if f=61 then 135 else if f=151 then 55 else if f=751 then 44 else 41) : ℚ)/131072) (41/131072 : ℚ)
        [3,5,7,17,19,23] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369449 : has 39 1663 0 2251799813685248 {43,61,151,751,761,1663} := by
      refine checked 38 1663 0 2251799813685248 {43,61,151,751,761,1663} 1664 7622 13
        (fun f => ((if f=43 then 48 else if f=61 then 135 else if f=151 then 55 else if f=751 then 44 else 35) : ℚ)/131072) (35/131072 : ℚ)
        [3,5,7,17,23,53,113] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369448 : has 39 1117 0 35184372088832 {61,151,751,761,1117} := by
      refine checked 38 1117 0 35184372088832 {61,151,751,761,1117} 1118 6766 13
        (fun f => ((if f=61 then 135 else if f=151 then 55 else if f=751 then 44 else 39) : ℚ)/131072) (39/131072 : ℚ)
        [3,5,7,17,19,23,31,113] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369447 : has 40 761 0 17592186044416 {13,43,61,151,751,761} := by
      refine checked 39 761 0 17592186044416 {13,43,61,151,751,761} 1664 4687 13
        (fun f => ((if f=61 then 17 else 7) : ℚ)/16384) (7/16384 : ℚ)
        [3,5,7,17,19,23,79,113] {(1117,0,35184372088832,{61,151,751,761,1117}),(1663,0,2251799813685248,{43,61,151,751,761,1663})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369448
        · exact n369449
    have n369446 : has 41 751 1 8796093022208 {13,43,61,127,151,751} := by
      refine checked 40 751 1 8796093022208 {13,43,61,127,151,751} 1524 5438 13
        (fun f => ((if f=13 then 158 else if f=43 then 64 else if f=61 then 135 else if f=151 then 73 else 49) : ℚ)/131072) (73/131072 : ℚ)
        [3,5,7,11,13,17,19,23,29,37] {(761,0,17592186044416,{13,43,61,151,751,761}),(1031,0,70368744177664,{13,61,127,151,751,1031}),(1117,1,17592186044416,{61,127,151,751,1117}),(1523,0,35184372088832,{13,43,61,151,751,1523})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl
        · exact n369447
        · exact n369450
        · exact n369451
        · exact n369452
    have n369445 : has 41 563 0 2199023255552 {13,43,61,127,151,563} := by
      refine checked 40 563 0 2199023255552 {13,43,61,127,151,563} 564 55826 13
        (fun f => ((if f=43 then 763 else if f=61 then 2151 else if f=127 then 76 else if f=151 then 869 else if f=563 then 1865 else 2997) : ℚ)/2097152) (76/2097152 : ℚ)
        [3,5,7,17,23] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369444 : has 40 761 0 8796093022208 {13,43,47,151,487,761} := by
      refine checked 39 761 0 8796093022208 {13,43,47,151,487,761} 762 17690 13
        (fun f => ((if f=13 then 375 else if f=43 then 96 else if f=151 then 109 else if f=487 then 34 else 30) : ℚ)/262144) (30/262144 : ℚ)
        [3,5,7,11,17,23,31,53,113] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369443 : has 39 1663 1 9007199254740992 {43,127,151,487,751,1663} := by
      refine checked 38 1663 1 9007199254740992 {43,127,151,487,751,1663} 1664 151998 13
        (fun f => ((if f=43 then 1525 else if f=151 then 1737 else if f=487 then 539 else if f=751 then 1397 else 56) : ℚ)/4194304) (2898/4194304 : ℚ)
        [3,5,7,17,23,53] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369442 : has 35 6007 0 1180591620717411303424 {487,1523,1663,4831,5503,6007} := by
      refine checked 34 6007 0 1180591620717411303424 {487,1523,1663,4831,5503,6007} 6008 75439 13
        (fun f => ((if f=487 then 68 else if f=1523 then 173 else if f=4831 then 109 else 14) : ℚ)/524288) (14/524288 : ℚ)
        [3,5,7,19,41,43,53] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369441 : has 36 5503 0 147573952589676412928 {487,751,1523,1663,4831,5503} := by
      refine checked 35 5503 0 147573952589676412928 {487,751,1523,1663,4831,5503} 6008 25423 13
        (fun f => ((if f=487 then 34 else if f=1523 then 87 else if f=4831 then 55 else 21) : ℚ)/262144) (21/262144 : ℚ)
        [3,5,7,29,43,53,97] {(6007,0,1180591620717411303424,{487,1523,1663,4831,5503,6007})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369442
    have n369440 : has 37 4831 0 1152921504606846976 {43,487,751,1523,1663,4831} := by
      refine checked 36 4831 0 1152921504606846976 {43,487,751,1523,1663,4831} 5504 42830 13
        (fun f => ((if f=487 then 135 else if f=751 then 350 else if f=1523 then 345 else if f=4831 then 218 else 49) : ℚ)/1048576) (49/1048576 : ℚ)
        [3,5,7,53,83] {(5503,0,147573952589676412928,{487,751,1523,1663,4831,5503})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369441
    have n369439 : has 38 1663 0 36028797018963968 {43,151,487,751,1523,1663} := by
      refine checked 37 1663 0 36028797018963968 {43,151,487,751,1523,1663} 4832 28443 13
        (fun f => ((if f=43 then 191 else if f=487 then 68 else if f=751 then 175 else if f=1523 then 173 else 37) : ℚ)/524288) (37/524288 : ℚ)
        [3,5,7,13,17,23,53] {(4831,0,1152921504606846976,{43,487,751,1523,1663,4831})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369440
    have n369438 : has 39 1523 0 281474976710656 {13,43,151,487,751,1523} := by
      refine checked 38 1523 0 281474976710656 {13,43,151,487,751,1523} 1664 9167 13
        (fun f => ((if f=43 then 48 else if f=151 then 55 else if f=751 then 44 else if f=1523 then 44 else 29) : ℚ)/131072) (29/131072 : ℚ)
        [3,5,11,17,23,79] {(1663,0,36028797018963968,{43,151,487,751,1523,1663})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369439
    have n369437 : has 35 6091 0 576460752303423488 {487,1117,4831,6007,6091} := by
      refine checked 34 6091 0 576460752303423488 {487,1117,4831,6007,6091} 6092 46534 13
        (fun f => ((if f=487 then 68 else if f=4831 then 109 else 23) : ℚ)/524288) (23/524288 : ℚ)
        [3,5,7,13,19,31,41] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369436 : has 36 6007 0 144115188075855872 {487,1117,1523,4831,6007} := by
      refine checked 35 6007 0 144115188075855872 {487,1117,1523,4831,6007} 6092 21179 13
        (fun f => ((if f=487 then 34 else if f=4831 then 55 else 25) : ℚ)/262144) (25/262144 : ℚ)
        [3,5,7,11,19,31,41] {(6091,0,576460752303423488,{487,1117,4831,6007,6091})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369437
    have n369435 : has 37 4831 0 18014398509481984 {487,751,1117,1523,4831} := by
      refine checked 36 4831 0 18014398509481984 {487,751,1117,1523,4831} 6008 30600 13
        (fun f => ((if f=487 then 68 else if f=1523 then 173 else if f=4831 then 109 else 35) : ℚ)/524288) (35/524288 : ℚ)
        [3,5,7,29,31,97] {(6007,0,144115188075855872,{487,1117,1523,4831,6007})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369436
    have n369434 : has 38 1523 0 562949953421312 {151,487,751,1117,1523} := by
      refine checked 37 1523 0 562949953421312 {151,487,751,1117,1523} 4832 19350 13
        (fun f => ((if f=487 then 68 else if f=751 then 175 else if f=1523 then 173 else 55) : ℚ)/524288) (55/524288 : ℚ)
        [3,5,7,13,17,23,31] {(4831,0,18014398509481984,{487,751,1117,1523,4831})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369435
    have n369433 : has 39 1117 1 140737488355328 {127,151,487,751,1117} := by
      refine checked 38 1117 1 140737488355328 {127,151,487,751,1117} 1524 43201 13
        (fun f => ((if f=151 then 580 else if f=487 then 135 else if f=751 then 350 else 49) : ℚ)/1048576) (580/1048576 : ℚ)
        [3,5,7,11,17,19,23,31,37] {(1523,0,562949953421312,{151,487,751,1117,1523})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369434
    have n369432 : has 38 1663 0 72057594037927936 {127,151,487,751,1031,1663} := by
      refine checked 37 1663 0 72057594037927936 {127,151,487,751,1031,1663} 1664 55609 13
        (fun f => ((if f=151 then 218 else if f=487 then 68 else if f=751 then 175 else 19) : ℚ)/524288) (19/524288 : ℚ)
        [3,5,7,17,23,53] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369431 : has 39 1031 0 562949953421312 {13,127,151,487,751,1031} := by
      refine checked 38 1031 0 562949953421312 {13,127,151,487,751,1031} 1664 19541 13
        (fun f => ((if f=151 then 218 else if f=487 then 68 else if f=751 then 175 else if f=1031 then 54 else 159) : ℚ)/524288) (54/524288 : ℚ)
        [3,5,7,17,19,23] {(1663,0,72057594037927936,{127,151,487,751,1031,1663})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369432
    have n369430 : has 36 6007 0 18446744073709551616 {151,487,761,1663,5503,6007} := by
      refine checked 35 6007 0 18446744073709551616 {151,487,761,1663,5503,6007} 6008 62319 13
        (fun f => ((if f=487 then 68 else 17) : ℚ)/524288) (17/524288 : ℚ)
        [3,5,7,13,17,19,41,43,53,113,419] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369429 : has 37 5503 0 2305843009213693952 {151,487,751,761,1663,5503} := by
      refine checked 36 5503 0 2305843009213693952 {151,487,751,761,1663,5503} 6008 31544 13
        (fun f => ((if f=487 then 34 else 17) : ℚ)/262144) (17/262144 : ℚ)
        [3,5,7,13,17,29,43,53,97,113,337,419] {(6007,0,18446744073709551616,{151,487,761,1663,5503,6007})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369430
    have n369428 : has 34 9661 0 75557863725914323419136 {43,487,761,1663,6007,8191,9661} := by
      refine checked 33 9661 0 75557863725914323419136 {43,487,761,1663,6007,8191,9661} 9662 103234 17
        (fun f => ((if f=487 then 135 else if f=8191 then 129 else 21) : ℚ)/1048576) (21/1048576 : ℚ)
        [3,5,7,11,17,19,41,53,71,83,113,139,173,359] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369427 : has 35 8191 0 37778931862957161709568 {43,487,761,1663,4831,6007,8191} := by
      refine checked 34 8191 0 37778931862957161709568 {43,487,761,1663,4831,6007,8191} 9662 51483 17
        (fun f => ((if f=487 then 68 else if f=8191 then 65 else 21) : ℚ)/524288) (21/524288 : ℚ)
        [3,5,7,11,17,19,41,53,83,113,359] {(9661,0,75557863725914323419136,{43,487,761,1663,6007,8191,9661})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369428
    have n369426 : has 36 6007 0 4611686018427387904 {43,487,761,1663,4831,6007} := by
      refine checked 35 6007 0 4611686018427387904 {43,487,761,1663,4831,6007} 8192 34915 17
        (fun f => ((if f=487 then 68 else if f=4831 then 109 else 31) : ℚ)/524288) (31/524288 : ℚ)
        [3,5,7,11,17,19,41,53,83,113,359] {(8191,0,37778931862957161709568,{43,487,761,1663,4831,6007,8191})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369427
    have n369425 : has 34 9661 0 1208925819614629174706176 {487,751,761,1663,5503,8191,9661} := by
      refine checked 33 9661 0 1208925819614629174706176 {487,751,761,1663,5503,8191,9661} 9662 121174 17
        (fun f => ((if f=487 then 135 else if f=8191 then 129 else 18) : ℚ)/1048576) (18/1048576 : ℚ)
        [3,5,7,17,29,43,53,71,97,113,139,173] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369424 : has 35 8191 0 604462909807314587353088 {487,751,761,1663,4831,5503,8191} := by
      refine checked 34 8191 0 604462909807314587353088 {487,751,761,1663,4831,5503,8191} 9662 55587 17
        (fun f => ((if f=487 then 68 else if f=8191 then 65 else 19) : ℚ)/524288) (19/524288 : ℚ)
        [3,5,7,17,29,43,53,97,113] {(9661,0,1208925819614629174706176,{487,751,761,1663,5503,8191,9661})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369425
    have n369423 : has 31 16381 0 618970019642690137449562112 {761,1663,5503,6007,9661,15583,16381} := by
      refine checked 30 16381 0 618970019642690137449562112 {761,1663,5503,6007,9661,15583,16381} 16382 319712 17
        (fun _ => (27/4194304 : ℚ)) (27/4194304 : ℚ)
        [3,5,7,17,19,31,37,43,71,113,139,173,181,233] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369422 : has 32 15583 0 309485009821345068724781056 {761,1663,5503,6007,8191,9661,15583} := by
      refine checked 31 15583 0 309485009821345068724781056 {761,1663,5503,6007,8191,9661,15583} 16382 138289 17
        (fun _ => (1/65536 : ℚ)) (1/65536 : ℚ)
        [3,5,7,17,19,43,71,113,139,173] {(16381,0,618970019642690137449562112,{761,1663,5503,6007,9661,15583,16381})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369423
    have n369421 : has 33 9661 0 9671406556917033397649408 {487,761,1663,5503,6007,8191,9661} := by
      refine checked 32 9661 0 9671406556917033397649408 {487,761,1663,5503,6007,8191,9661} 15584 256929 17
        (fun f => ((if f=8191 then 257 else 17) : ℚ)/2097152) (17/2097152 : ℚ)
        [3,5,7,11,17,19,23,41,43,47,53,71,113,139,173] {(15583,0,309485009821345068724781056,{761,1663,5503,6007,8191,9661,15583})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369422
    have n369420 : has 34 8191 0 4835703278458516698824704 {487,761,1663,4831,5503,6007,8191} := by
      refine checked 33 8191 0 4835703278458516698824704 {487,761,1663,4831,5503,6007,8191} 9662 719576 17
        (fun f => ((if f=487 then 1077 else if f=4831 then 109 else if f=8191 then 1025 else 24) : ℚ)/8388608) (24/8388608 : ℚ)
        [3,5,7,17,19,41,43,53,113] {(9661,0,9671406556917033397649408,{487,761,1663,5503,6007,8191,9661})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369421
    have n369419 : has 35 6007 0 590295810358705651712 {487,761,1663,4831,5503,6007} := by
      refine checked 34 6007 0 590295810358705651712 {487,761,1663,4831,5503,6007} 8192 137441 17
        (fun f => ((if f=487 then 270 else if f=4831 then 435 else 31) : ℚ)/2097152) (31/2097152 : ℚ)
        [3,5,7,17,19,41,43,53,113] {(8191,0,4835703278458516698824704,{487,761,1663,4831,5503,6007,8191})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369420
    have n369418 : has 36 5503 0 73786976294838206464 {487,751,761,1663,4831,5503} := by
      refine checked 35 5503 0 73786976294838206464 {487,751,761,1663,4831,5503} 8192 37245 17
        (fun f => ((if f=487 then 68 else if f=4831 then 109 else 29) : ℚ)/524288) (29/524288 : ℚ)
        [3,5,7,17,29,43,53,97,113] {(6007,0,590295810358705651712,{487,761,1663,4831,5503,6007}),(8191,0,604462909807314587353088,{487,751,761,1663,4831,5503,8191})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369419
        · exact n369424
    have n369417 : has 37 4831 0 576460752303423488 {43,487,751,761,1663,4831} := by
      refine checked 36 4831 0 576460752303423488 {43,487,751,761,1663,4831} 6008 81306 13
        (fun f => ((if f=487 then 68 else if f=4831 then 109 else 13) : ℚ)/524288) (13/524288 : ℚ)
        [3,5,7,11,17,19,29,53,83,97,113] {(5503,0,73786976294838206464,{487,751,761,1663,4831,5503}),(6007,0,4611686018427387904,{43,487,761,1663,4831,6007})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369418
        · exact n369426
    have n369416 : has 38 1663 0 18014398509481984 {43,151,487,751,761,1663} := by
      refine checked 37 1663 0 18014398509481984 {43,151,487,751,761,1663} 5504 45853 13
        (fun f => ((if f=487 then 68 else if f=751 then 175 else 23) : ℚ)/524288) (23/524288 : ℚ)
        [3,5,7,13,17,19,23,53,83,113,127,419] {(4831,0,576460752303423488,{43,487,751,761,1663,4831}),(5503,0,2305843009213693952,{151,487,751,761,1663,5503})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369417
        · exact n369429
    have n369415 : has 37 6007 0 2251799813685248 {151,487,761,1117,6007} := by
      refine checked 36 6007 0 2251799813685248 {151,487,761,1117,6007} 6008 145175 13
        (fun f => ((if f=487 then 135 else 15) : ℚ)/1048576) (15/1048576 : ℚ)
        [3,5,7,13,17,19,31,41,73,113,419] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369414 : has 34 15583 0 4722366482869645213696 {751,761,1117,8191,9661,15583} := by
      refine checked 33 15583 0 4722366482869645213696 {751,761,1117,8191,9661,15583} 15584 266259 17
        (fun f => ((if f=8191 then 129 else 8) : ℚ)/1048576) (8/1048576 : ℚ)
        [3,5,7,17,29,31,71,97,113,139,173,367] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369413 : has 35 9661 0 147573952589676412928 {487,751,761,1117,8191,9661} := by
      refine checked 34 9661 0 147573952589676412928 {487,751,761,1117,8191,9661} 15584 102104 17
        (fun f => ((if f=8191 then 129 else 21) : ℚ)/1048576) (21/1048576 : ℚ)
        [3,5,7,17,23,29,31,43,47,71,97,113,139,173] {(15583,0,4722366482869645213696,{751,761,1117,8191,9661,15583})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369414
    have n369412 : has 36 8191 0 73786976294838206464 {487,751,761,1117,4831,8191} := by
      refine checked 35 8191 0 73786976294838206464 {487,751,761,1117,4831,8191} 9662 107350 17
        (fun f => ((if f=487 then 135 else if f=8191 then 129 else 20) : ℚ)/1048576) (20/1048576 : ℚ)
        [3,5,7,17,29,31,97,113] {(9661,0,147573952589676412928,{487,751,761,1117,8191,9661})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369413
    have n369411 : has 35 9661 0 144115188075855872 {487,761,1117,6007,9661} := by
      refine checked 34 9661 0 144115188075855872 {487,761,1117,6007,9661} 9662 159064 17
        (fun f => ((if f=487 then 270 else 27) : ℚ)/2097152) (27/2097152 : ℚ)
        [3,5,7,17,19,31,41,71,113,139,173] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369410 : has 33 16381 0 37778931862957161709568 {761,1117,4831,6007,15583,16381} := by
      refine checked 32 16381 0 37778931862957161709568 {761,1117,4831,6007,15583,16381} 16382 423591 17
        (fun f => ((if f=4831 then 14 else 5) : ℚ)/1048576) (5/1048576 : ℚ)
        [3,5,7,17,19,31,37,113,181,233] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369409 : has 34 15583 0 18889465931478580854784 {761,1117,4831,6007,8191,15583} := by
      refine checked 33 15583 0 18889465931478580854784 {761,1117,4831,6007,8191,15583} 16382 128712 17
        (fun _ => (17/1048576 : ℚ)) (17/1048576 : ℚ)
        [3,5,7,17,19,31,113] {(16381,0,37778931862957161709568,{761,1117,4831,6007,15583,16381})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369410
    have n369408 : has 32 131071 0 309485009821345068724781056 {487,761,1117,6007,9661,16381,131071} := by
      refine checked 31 131071 0 309485009821345068724781056 {487,761,1117,6007,9661,16381,131071} 131072 4531120 19
        (fun f => ((if f=1117 then 118 else if f=131071 then 17 else 15) : ℚ)/33554432) (15/33554432 : ℚ)
        [3,5,7,11,13,17,19,23,31,37,47,71,79,173,233] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369407 : has 33 16381 0 2361183241434822606848 {487,761,1117,6007,9661,16381} := by
      refine checked 32 16381 0 2361183241434822606848 {487,761,1117,6007,9661,16381} 131072 1016646 19
        (fun f => ((if f=1117 then 30 else 17) : ℚ)/8388608) (17/8388608 : ℚ)
        [3,5,7,13,17,19,23,31,37,47,71,113,139,173,181,233] {(131071,0,309485009821345068724781056,{487,761,1117,6007,9661,16381,131071})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369408
    have n369406 : has 31 524221 0 2417851639229258349412352 {761,1117,6007,9661,15583,524221} := by
      refine checked 30 524221 0 2417851639229258349412352 {761,1117,6007,9661,15583,524221} 524222 11204013 19
        (fun f => ((if f=1117 then 59 else if f=15583 then 17 else 3) : ℚ)/16777216) (3/16777216 : ℚ)
        [3,5,7,13,17,29,37,41,71,79,1447] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369405 : has 32 262111 0 1208925819614629174706176 {761,1117,6007,9661,15583,262111} := by
      refine checked 31 262111 0 1208925819614629174706176 {761,1117,6007,9661,15583,262111} 524222 3204423 19
        (fun f => ((if f=1117 then 59 else if f=15583 then 17 else 11) : ℚ)/16777216) (11/16777216 : ℚ)
        [3,5,7,13,17,37,71,137,173,761] {(524221,0,2417851639229258349412352,{761,1117,6007,9661,15583,524221})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369406
    have n369404 : has 28 1048573 0 340282366920938463463374607431768211456 {761,6007,9661,15583,131071,571903,1048447,1048573} := by
      refine checked 27 1048573 0 340282366920938463463374607431768211456 {761,6007,9661,15583,131071,571903,1048447,1048573} 1048574 17732579 31
        (fun f => ((if f=15583 then 270 else if f=131071 then 129 else if f=1048447 then 257 else 31) : ℚ)/268435456) (31/268435456 : ℚ)
        [3,5,7,13,31,37,47,71,89,233] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369403 : has 29 1048447 0 170141183460469231731687303715884105728 {761,6007,9661,15583,131071,524287,571903,1048447} := by
      refine checked 28 1048447 0 170141183460469231731687303715884105728 {761,6007,9661,15583,131071,524287,571903,1048447} 1048574 6842255 31
        (fun f => ((if f=15583 then 68 else if f=131071 then 33 else if f=1048447 then 65 else 20) : ℚ)/67108864) (20/67108864 : ℚ)
        [3,5,7,13,31,37,47,71,89,233] {(1048573,0,340282366920938463463374607431768211456,{761,6007,9661,15583,131071,571903,1048447,1048573})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369404
    have n369402 : has 30 571903 0 1329227995784915872903807060280344576 {761,6007,8191,9661,15583,131071,524287,571903} := by
      refine checked 29 571903 0 1329227995784915872903807060280344576 {761,6007,8191,9661,15583,131071,524287,571903} 1048448 6841354 31
        (fun f => ((if f=15583 then 68 else if f=131071 then 33 else if f=524287 then 129 else 20) : ℚ)/67108864) (20/67108864 : ℚ)
        [3,5,7,11,13,17,31,37,47,71,89,233,1531] {(1048447,0,170141183460469231731687303715884105728,{761,6007,9661,15583,131071,524287,571903,1048447})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369403
    have n369401 : has 31 524287 0 2596148429267413814265248164610048 {761,1117,6007,8191,9661,15583,131071,524287} := by
      refine checked 30 524287 0 2596148429267413814265248164610048 {761,1117,6007,8191,9661,15583,131071,524287} 571904 6737758 31
        (fun f => ((if f=8191 then 129 else if f=15583 then 68 else if f=131071 then 33 else if f=524287 then 129 else 20) : ℚ)/67108864) (20/67108864 : ℚ)
        [3,5,7,13,17,31,37,47,71,233,1759,3359] {(571903,0,1329227995784915872903807060280344576,{761,6007,8191,9661,15583,131071,524287,571903})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369402
    have n369400 : has 30 571903 0 81129638414606681695789005144064 {761,6007,9661,15583,131071,262111,571903} := by
      refine checked 29 571903 0 81129638414606681695789005144064 {761,6007,9661,15583,131071,262111,571903} 571904 7481649 31
        (fun f => ((if f=15583 then 34 else if f=131071 then 17 else 9) : ℚ)/33554432) (9/33554432 : ℚ)
        [3,5,7,13,17,31,37,41,47,71,89,137,233,761] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369399 : has 29 1048573 0 166153499473114484112975882535043072 {761,1117,6007,9661,15583,131071,262111,1048573} := by
      refine checked 28 1048573 0 166153499473114484112975882535043072 {761,1117,6007,9661,15583,131071,262111,1048573} 1048574 28967881 31
        (fun f => ((if f=15583 then 270 else if f=131071 then 129 else 19) : ℚ)/268435456) (19/268435456 : ℚ)
        [3,5,7,13,31,37,41,47,71,137,233,761,1759,3359,5197] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369398 : has 27 4194271 0 174224571863520493293247799005065324265472 {761,6007,9661,262111,524287,571903,1994623,4194271} := by
      refine checked 26 4194271 0 174224571863520493293247799005065324265472 {761,6007,9661,262111,524287,571903,1994623,4194271} 4194272 39340632 31
        (fun f => ((if f=761 then 30 else if f=6007 then 30 else if f=524287 then 65 else if f=4194271 then 33 else 28) : ℚ)/536870912) (28/536870912 : ℚ)
        [3,5,7,13,31,37,41,47,89,137,233,761,5197] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369397 : has 28 1994623 0 5444517870735015415413993718908291383296 {761,6007,9661,131071,262111,524287,571903,1994623} := by
      refine checked 27 1994623 0 5444517870735015415413993718908291383296 {761,6007,9661,131071,262111,524287,571903,1994623} 4194272 24031173 31
        (fun f => ((if f=524287 then 33 else 23) : ℚ)/268435456) (23/268435456 : ℚ)
        [3,5,7,13,31,37,41,47,71,89,137,233,761,5197] {(4194271,0,174224571863520493293247799005065324265472,{761,6007,9661,262111,524287,571903,1994623,4194271})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369398
    have n369396 : has 25 49209343 0 178405961588244985132285746181186892047843328 {761,9661,15583,262111,571903,1048573,33554167,49209343} := by
      refine checked 24 49209343 0 178405961588244985132285746181186892047843328 {761,9661,15583,262111,571903,1048573,33554167,49209343} 49209344 1421796924 31
        (fun f => ((if f=571903 then 470 else if f=33554167 then 33 else 25) : ℚ)/17179869184) (25/17179869184 : ℚ)
        [3,5,7,13,17,23,31,41,71,73,79,89,101,173,233,271,389,607,5197] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369395 : has 26 33554167 0 21778071482940061661655974875633165533184 {761,6007,9661,15583,262111,571903,1048573,33554167} := by
      refine checked 25 33554167 0 21778071482940061661655974875633165533184 {761,6007,9661,15583,262111,571903,1048573,33554167} 49209344 12849839425 31
        (fun f => ((if f=761 then 173 else if f=6007 then 7487 else if f=571903 then 7510 else if f=1048573 then 257 else if f=33554167 then 513 else 43) : ℚ)/274877906944) (43/274877906944 : ℚ)
        [3,5,7,11,13,17,23,31,41,71,73,79,89,101,173,233,271,389,5197] {(49209343,0,178405961588244985132285746181186892047843328,{761,9661,15583,262111,571903,1048573,33554167,49209343})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369396
    have n369394 : has 25 49209343 0 89202980794122492566142873090593446023921664 {15583,262111,571903,1048573,4194271,29408083,49209343} := by
      refine checked 24 49209343 0 89202980794122492566142873090593446023921664 {15583,262111,571903,1048573,4194271,29408083,49209343} 49209344 1923515080 31
        (fun f => ((if f=571903 then 235 else 9) : ℚ)/8589934592) (9/8589934592 : ℚ)
        [3,5,7,13,31,41,43,71,89,229,233,607,2777,5197] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369393 : has 24 73203583 0 11150372599265311570767859136324180752990208 {6007,15583,262111,1048573,29408083,33554167,73203583} := by
      refine checked 23 73203583 0 11150372599265311570767859136324180752990208 {6007,15583,262111,1048573,29408083,33554167,73203583} 73203584 1600111089 31
        (fun f => ((if f=33554167 then 17 else if f=73203583 then 30 else 11) : ℚ)/8589934592) (11/8589934592 : ℚ)
        [3,5,7,13,23,31,41,53,71,83,89,131,233,1031,2777,5197,12437] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369392 : has 23 73203583 0 91343852333181432387730302044767688728495783936 {15583,262111,1048573,29408083,33554167,49209343,73203583} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n369391 : has 24 49209343 0 713623846352979940529142984724747568191373312 {15583,262111,571903,1048573,29408083,33554167,49209343} := by
      refine checked 23 49209343 0 713623846352979940529142984724747568191373312 {15583,262111,571903,1048573,29408083,33554167,49209343} 73203584 4399939134 31
        (fun f => ((if f=1048573 then 65 else if f=29408083 then 37 else if f=33554167 then 129 else 32) : ℚ)/68719476736) (32/68719476736 : ℚ)
        [3,5,7,13,17,41,47,71,89,131,137,233,607,1031,2777,5197] {(73203583,0,91343852333181432387730302044767688728495783936,{15583,262111,1048573,29408083,33554167,49209343,73203583})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369392
    have n369390 : has 25 33554167 0 87112285931760246646623899502532662132736 {6007,15583,262111,571903,1048573,29408083,33554167} := by
      refine checked 24 33554167 0 87112285931760246646623899502532662132736 {6007,15583,262111,571903,1048573,29408083,33554167} 73203584 581543473 31
        (fun _ => (15/4294967296 : ℚ)) (15/4294967296 : ℚ)
        [3,5,7,13,17,23,31,41,47,53,71,83,89,131,233,2777,5197,12437] {(49209343,0,713623846352979940529142984724747568191373312,{15583,262111,571903,1048573,29408083,33554167,49209343}),(73203583,0,11150372599265311570767859136324180752990208,{6007,15583,262111,1048573,29408083,33554167,73203583})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369391
        · exact n369393
    have n369389 : has 26 29408083 0 10889035741470030830827987437816582766592 {6007,15583,262111,571903,1048573,4194271,29408083} := by
      refine checked 25 29408083 0 10889035741470030830827987437816582766592 {6007,15583,262111,571903,1048573,4194271,29408083} 49209344 473101239 31
        (fun f => ((if f=571903 then 118 else 19) : ℚ)/4294967296) (19/4294967296 : ℚ)
        [3,5,7,13,23,31,41,43,53,71,83,89,139,229,233,761,2777,5197,12437] {(33554167,0,87112285931760246646623899502532662132736,{6007,15583,262111,571903,1048573,29408083,33554167}),(49209343,0,89202980794122492566142873090593446023921664,{15583,262111,571903,1048573,4194271,29408083,49209343})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369390
        · exact n369394
    have n369388 : has 24 585129823 0 2787593149816327892691964784081045188247552 {9661,15583,262111,571903,1048573,33554167,585129823} := by
      refine checked 23 585129823 0 2787593149816327892691964784081045188247552 {9661,15583,262111,571903,1048573,33554167,585129823} 585129824 4458772702 31
        (fun f => ((if f=1048573 then 65 else if f=33554167 then 129 else 31) : ℚ)/68719476736) (31/68719476736 : ℚ)
        [3,5,7,11,13,23,37,47,71,89,101,131,173,271,1031,15551,28627] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369387 : has 24 73203583 0 11150372599265311570767859136324180752990208 {9661,15583,262111,1048573,18285307,33554167,73203583} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n369386 : has 25 33554167 0 87112285931760246646623899502532662132736 {9661,15583,262111,571903,1048573,18285307,33554167} := by
      refine checked 24 33554167 0 87112285931760246646623899502532662132736 {9661,15583,262111,571903,1048573,18285307,33554167} 585129824 2670328953 31
        (fun f => ((if f=1048573 then 17 else if f=33554167 then 33 else 13) : ℚ)/17179869184) (13/17179869184 : ℚ)
        [3,5,7,13,17,23,31,37,41,47,71,79,89,101,131,173,229,233,271,1031,5197] {(73203583,0,11150372599265311570767859136324180752990208,{9661,15583,262111,1048573,18285307,33554167,73203583}),(585129823,0,2787593149816327892691964784081045188247552,{9661,15583,262111,571903,1048573,33554167,585129823})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369387
        · exact n369388
    have n369385 : has 26 18285307 0 10889035741470030830827987437816582766592 {9661,15583,262111,571903,1048573,4194271,18285307} := by
      refine checked 25 18285307 0 10889035741470030830827987437816582766592 {9661,15583,262111,571903,1048573,4194271,18285307} 33554168 25312497907 31
        (fun f => ((if f=571903 then 3755 else if f=1048573 then 129 else if f=18285307 then 470 else 11) : ℚ)/137438953472) (11/137438953472 : ℚ)
        [3,5,7,13,31,41,43,71,79,89,101,139,173,229,233,271,761,5197] {(33554167,0,87112285931760246646623899502532662132736,{9661,15583,262111,571903,1048573,18285307,33554167})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369386
    have n369384 : has 27 4194271 0 2722258935367507707706996859454145691648 {761,6007,9661,15583,262111,571903,1048573,4194271} := by
      refine checked 26 4194271 0 2722258935367507707706996859454145691648 {761,6007,9661,15583,262111,571903,1048573,4194271} 33554168 680683542 31
        (fun f => ((if f=6007 then 175 else if f=571903 then 118 else 13) : ℚ)/4294967296) (13/4294967296 : ℚ)
        [3,5,7,11,13,17,23,31,37,41,43,47,71,73,79,89,101,137,139,173,229,233,271,389,761,5197] {(18285307,0,10889035741470030830827987437816582766592,{9661,15583,262111,571903,1048573,4194271,18285307}),(29408083,0,10889035741470030830827987437816582766592,{6007,15583,262111,571903,1048573,4194271,29408083}),(33554167,0,21778071482940061661655974875633165533184,{761,6007,9661,15583,262111,571903,1048573,33554167})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n369385
        · exact n369389
        · exact n369395
    have n369383 : has 27 1994623 0 10889035741470030830827987437816582766592 {761,6007,9661,131071,262111,571903,1048573,1994623} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n369382 : has 28 1048573 0 85070591730234615865843651857942052864 {761,6007,9661,15583,131071,262111,571903,1048573} := by
      refine checked 27 1048573 0 85070591730234615865843651857942052864 {761,6007,9661,15583,131071,262111,571903,1048573} 4194272 72549533 31
        (fun f => ((if f=761 then 59 else if f=6007 then 59 else if f=9661 then 37 else if f=131071 then 33 else 30) : ℚ)/1073741824) (30/1073741824 : ℚ)
        [3,5,7,13,31,37,41,47,71,89,137,139,233,761,5197] {(1994623,0,10889035741470030830827987437816582766592,{761,6007,9661,131071,262111,571903,1048573,1994623}),(4194271,0,2722258935367507707706996859454145691648,{761,6007,9661,15583,262111,571903,1048573,4194271})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369383
        · exact n369384
    have n369381 : has 29 571903 0 42535295865117307932921825928971026432 {761,6007,9661,15583,131071,262111,524287,571903} := by
      refine checked 28 571903 0 42535295865117307932921825928971026432 {761,6007,9661,15583,131071,262111,524287,571903} 1994624 21104062 31
        (fun f => ((if f=131071 then 65 else if f=524287 then 17 else 13) : ℚ)/134217728) (13/134217728 : ℚ)
        [3,5,7,13,17,31,37,41,47,71,89,137,139,233,761,5197] {(1048573,0,85070591730234615865843651857942052864,{761,6007,9661,15583,131071,262111,571903,1048573}),(1994623,0,5444517870735015415413993718908291383296,{761,6007,9661,131071,262111,524287,571903,1994623})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369382
        · exact n369397
    have n369380 : has 30 524287 0 83076749736557242056487941267521536 {761,1117,6007,9661,15583,131071,262111,524287} := by
      refine checked 29 524287 0 83076749736557242056487941267521536 {761,1117,6007,9661,15583,131071,262111,524287} 1048574 9147540 31
        (fun f => ((if f=15583 then 68 else if f=131071 then 33 else 15) : ℚ)/67108864) (15/67108864 : ℚ)
        [3,5,7,13,17,31,37,41,47,71,137,233,761,1759,3359] {(571903,0,42535295865117307932921825928971026432,{761,6007,9661,15583,131071,262111,524287,571903}),(1048573,0,166153499473114484112975882535043072,{761,1117,6007,9661,15583,131071,262111,1048573})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369381
        · exact n369399
    have n369379 : has 28 1994623 0 20769187434139310514121985316880384 {761,6007,9661,131071,524221,571903,1994623} := by
      refine checked 27 1994623 0 20769187434139310514121985316880384 {761,6007,9661,131071,524221,571903,1994623} 1994624 83221052 31
        (fun f => ((if f=9661 then 37 else if f=131071 then 513 else if f=524221 then 26 else if f=571903 then 30 else if f=1994623 then 26 else 59) : ℚ)/1073741824) (26/1073741824 : ℚ)
        [3,5,7,13,17,29,31,37,41,43,47,89,233,1447] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369378 : has 29 571903 0 162259276829213363391578010288128 {761,6007,9661,15583,131071,524221,571903} := by
      refine checked 28 571903 0 162259276829213363391578010288128 {761,6007,9661,15583,131071,524221,571903} 1994624 17631965 31
        (fun f => ((if f=131071 then 65 else 16) : ℚ)/134217728) (16/134217728 : ℚ)
        [3,5,7,13,17,29,31,37,41,47,71,89,139,233,1447] {(1994623,0,20769187434139310514121985316880384,{761,6007,9661,131071,524221,571903,1994623})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369379
    have n369377 : has 27 4194271 0 680564733841876926926749214863536422912 {761,1117,6007,9661,524221,524287,1994623,4194271} := by
      refine checked 26 4194271 0 680564733841876926926749214863536422912 {761,1117,6007,9661,524221,524287,1994623,4194271} 4194272 1398294197 31
        (fun f => ((if f=1117 then 939 else if f=9661 then 2337 else if f=524221 then 99 else if f=524287 then 8193 else if f=1994623 then 539 else if f=4194271 then 4097 else 3759) : ℚ)/68719476736) (99/68719476736 : ℚ)
        [3,5,7,13,17,29,31,37,43,47,233,1447,3359] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369376 : has 28 1994623 0 21267647932558653966460912964485513216 {761,1117,6007,9661,131071,524221,524287,1994623} := by
      refine checked 27 1994623 0 21267647932558653966460912964485513216 {761,1117,6007,9661,131071,524221,524287,1994623} 4194272 32029148 31
        (fun f => ((if f=524287 then 33 else 17) : ℚ)/268435456) (17/268435456 : ℚ)
        [3,5,7,13,17,29,31,37,41,43,47,71,233,1447,1759,3359] {(4194271,0,680564733841876926926749214863536422912,{761,1117,6007,9661,524221,524287,1994623,4194271})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369377
    have n369375 : has 27 18285307 0 1329227995784915872903807060280344576 {1117,9661,15583,131071,524221,1048573,18285307} := by
      refine checked 26 18285307 0 1329227995784915872903807060280344576 {1117,9661,15583,131071,524221,1048573,18285307} 18285308 166609099 31
        (fun f => ((if f=1117 then 15 else if f=131071 then 33 else 13) : ℚ)/1073741824) (13/1073741824 : ℚ)
        [3,5,7,13,17,29,31,37,43,79,101,139,229,233,271] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369374 : has 27 4194271 0 10633823966279326983230456482242756608 {761,1117,6007,9661,15583,524221,1048573,4194271} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n369373 : has 27 1994623 0 42535295865117307932921825928971026432 {761,1117,6007,9661,131071,524221,1048573,1994623} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n369372 : has 28 1048573 0 332306998946228968225951765070086144 {761,1117,6007,9661,15583,131071,524221,1048573} := by
      refine checked 27 1048573 0 332306998946228968225951765070086144 {761,1117,6007,9661,15583,131071,524221,1048573} 18285308 1617086237 31
        (fun f => ((if f=1117 then 470 else if f=6007 then 1397 else if f=15583 then 247 else if f=131071 then 1025 else if f=524221 then 43 else if f=1048573 then 43 else 1169) : ℚ)/34359738368) (43/34359738368 : ℚ)
        [3,5,7,11,13,17,29,31,37,41,43,47,71,139,233,1447,1759,3359] {(1994623,0,42535295865117307932921825928971026432,{761,1117,6007,9661,131071,524221,1048573,1994623}),(4194271,0,10633823966279326983230456482242756608,{761,1117,6007,9661,15583,524221,1048573,4194271}),(18285307,0,1329227995784915872903807060280344576,{1117,9661,15583,131071,524221,1048573,18285307})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n369373
        · exact n369374
        · exact n369375
    have n369371 : has 28 571903 0 85070591730234615865843651857942052864 {761,6007,9661,15583,131071,524221,524287,571903} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n369370 : has 29 524287 0 166153499473114484112975882535043072 {761,1117,6007,9661,15583,131071,524221,524287} := by
      refine checked 28 524287 0 166153499473114484112975882535043072 {761,1117,6007,9661,15583,131071,524221,524287} 1994624 28644876 31
        (fun f => ((if f=131071 then 129 else if f=524287 then 33 else 19) : ℚ)/268435456) (19/268435456 : ℚ)
        [3,5,7,13,17,29,31,37,41,47,71,139,233,1447,1759,3359] {(571903,0,85070591730234615865843651857942052864,{761,6007,9661,15583,131071,524221,524287,571903}),(1048573,0,332306998946228968225951765070086144,{761,1117,6007,9661,15583,131071,524221,1048573}),(1994623,0,21267647932558653966460912964485513216,{761,1117,6007,9661,131071,524221,524287,1994623})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n369371
        · exact n369372
        · exact n369376
    have n369369 : has 30 524221 0 316912650057057350374175801344 {761,1117,6007,9661,15583,131071,524221} := by
      refine checked 29 524221 0 316912650057057350374175801344 {761,1117,6007,9661,15583,131071,524221} 571904 8425195 31
        (fun f => ((if f=15583 then 34 else if f=131071 then 17 else 8) : ℚ)/33554432) (8/33554432 : ℚ)
        [3,5,7,13,17,29,31,37,41,47,71,233,1447,1759,3359] {(524287,0,166153499473114484112975882535043072,{761,1117,6007,9661,15583,131071,524221,524287}),(571903,0,162259276829213363391578010288128,{761,6007,9661,15583,131071,524221,571903})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369370
        · exact n369378
    have n369368 : has 31 262111 0 158456325028528675187087900672 {761,1117,6007,9661,15583,131071,262111} := by
      refine checked 30 262111 0 158456325028528675187087900672 {761,1117,6007,9661,15583,131071,262111} 571904 3508432 31
        (fun f => ((if f=15583 then 17 else 10) : ℚ)/16777216) (10/16777216 : ℚ)
        [3,5,7,11,13,17,31,37,41,47,71,137,173,233,761,1759,3359] {(524221,0,316912650057057350374175801344,{761,1117,6007,9661,15583,131071,524221}),(524287,0,83076749736557242056487941267521536,{761,1117,6007,9661,15583,131071,262111,524287}),(571903,0,81129638414606681695789005144064,{761,6007,9661,15583,131071,262111,571903})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n369369
        · exact n369380
        · exact n369400
    have n369367 : has 32 131071 0 4951760157141521099596496896 {761,1117,6007,8191,9661,15583,131071} := by
      refine checked 31 131071 0 4951760157141521099596496896 {761,1117,6007,8191,9661,15583,131071} 524288 4188208 31
        (fun f => ((if f=1117 then 235 else if f=8191 then 129 else if f=15583 then 68 else 33) : ℚ)/67108864) (33/67108864 : ℚ)
        [3,5,7,11,13,17,19,31,37,47,71,79,173,233] {(262111,0,158456325028528675187087900672,{761,1117,6007,9661,15583,131071,262111}),(524287,0,2596148429267413814265248164610048,{761,1117,6007,8191,9661,15583,131071,524287})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369368
        · exact n369401
    have n369366 : has 32 16381 0 75557863725914323419136 {761,1117,6007,9661,15583,16381} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n369365 : has 33 15583 0 37778931862957161709568 {761,1117,6007,8191,9661,15583} := by
      refine checked 32 15583 0 37778931862957161709568 {761,1117,6007,8191,9661,15583} 262112 1568977 19
        (fun f => ((if f=1117 then 59 else if f=8191 then 33 else 22) : ℚ)/16777216) (22/16777216 : ℚ)
        [3,5,7,13,17,19,31,37,71,113,139,173] {(16381,0,75557863725914323419136,{761,1117,6007,9661,15583,16381}),(131071,0,4951760157141521099596496896,{761,1117,6007,8191,9661,15583,131071}),(262111,0,1208925819614629174706176,{761,1117,6007,9661,15583,262111})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n369366
        · exact n369367
        · exact n369405
    have n369364 : has 34 9661 0 1180591620717411303424 {487,761,1117,6007,8191,9661} := by
      refine checked 33 9661 0 1180591620717411303424 {487,761,1117,6007,8191,9661} 16382 213460 17
        (fun _ => (5/524288 : ℚ)) (5/524288 : ℚ)
        [3,5,7,17,19,23,31,41,47,71,113,139,173] {(15583,0,37778931862957161709568,{761,1117,6007,8191,9661,15583}),(16381,0,2361183241434822606848,{487,761,1117,6007,9661,16381})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369365
        · exact n369407
    have n369363 : has 35 8191 0 590295810358705651712 {487,761,1117,4831,6007,8191} := by
      refine checked 34 8191 0 590295810358705651712 {487,761,1117,4831,6007,8191} 15584 301604 17
        (fun f => ((if f=4831 then 14 else if f=8191 then 129 else 7) : ℚ)/1048576) (7/1048576 : ℚ)
        [3,5,7,17,19,23,31,41,47,113] {(9661,0,1180591620717411303424,{487,761,1117,6007,8191,9661}),(15583,0,18889465931478580854784,{761,1117,4831,6007,8191,15583})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369364
        · exact n369409
    have n369362 : has 36 6007 0 72057594037927936 {487,761,1117,4831,6007} := by
      refine checked 35 6007 0 72057594037927936 {487,761,1117,4831,6007} 9662 54171 17
        (fun f => ((if f=487 then 17 else 5) : ℚ)/131072) (5/131072 : ℚ)
        [3,5,7,17,19,31,41,113] {(8191,0,590295810358705651712,{487,761,1117,4831,6007,8191}),(9661,0,144115188075855872,{487,761,1117,6007,9661})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369363
        · exact n369411
    have n369361 : has 37 4831 0 9007199254740992 {487,751,761,1117,4831} := by
      refine checked 36 4831 0 9007199254740992 {487,751,761,1117,4831} 8192 54831 17
        (fun f => ((if f=487 then 135 else if f=4831 then 218 else 39) : ℚ)/1048576) (39/1048576 : ℚ)
        [3,5,7,17,29,31,97,113] {(6007,0,72057594037927936,{487,761,1117,4831,6007}),(8191,0,73786976294838206464,{487,751,761,1117,4831,8191})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369362
        · exact n369412
    have n369360 : has 38 1117 0 281474976710656 {151,487,751,761,1117} := by
      refine checked 37 1117 0 281474976710656 {151,487,751,761,1117} 6008 37794 13
        (fun f => ((if f=487 then 17 else 7) : ℚ)/131072) (7/131072 : ℚ)
        [3,5,7,13,17,19,23,29,31,73,97,113,337,419] {(4831,0,9007199254740992,{487,751,761,1117,4831}),(6007,0,2251799813685248,{151,487,761,1117,6007})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369361
        · exact n369415
    have n369359 : has 39 761 0 140737488355328 {13,43,151,487,751,761} := by
      refine checked 38 761 0 140737488355328 {13,43,151,487,751,761} 1664 520018 13
        (fun f => ((if f=43 then 3050 else if f=151 then 3474 else if f=487 then 1077 else if f=751 then 2794 else 33) : ℚ)/8388608) (33/8388608 : ℚ)
        [3,5,7,11,17,19,23,79,113] {(1117,0,281474976710656,{151,487,751,761,1117}),(1663,0,18014398509481984,{43,151,487,751,761,1663})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369360
        · exact n369416
    have n369358 : has 40 751 1 70368744177664 {13,43,127,151,487,751} := by
      refine checked 39 751 1 70368744177664 {13,43,127,151,487,751} 1664 78351 13
        (fun f => ((if f=43 then 1525 else if f=127 then 108 else if f=151 then 1737 else if f=487 then 539 else if f=751 then 1397 else 2519) : ℚ)/4194304) (2898/4194304 : ℚ)
        [3,5,7,13,17,19,23,29] {(761,0,140737488355328,{13,43,151,487,751,761}),(1031,0,562949953421312,{13,127,151,487,751,1031}),(1117,1,140737488355328,{127,151,487,751,1117}),(1523,0,281474976710656,{13,43,151,487,751,1523}),(1663,1,9007199254740992,{43,127,151,487,751,1663})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl | rfl
        · exact n369359
        · exact n369431
        · exact n369433
        · exact n369438
        · exact n369443
    have n369357 : has 39 2251 0 70368744177664 {13,43,127,151,487,2251} := by
      refine checked 38 2251 0 70368744177664 {13,43,127,151,487,2251} 2252 14768 13
        (fun f => ((if f=43 then 48 else if f=151 then 55 else if f=487 then 18 else if f=2251 then 18 else 40) : ℚ)/131072) (18/131072 : ℚ)
        [3,5,7,11,17] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369356 : has 38 2251 0 9007199254740992 {43,127,151,487,1663,2251} := by
      refine checked 37 2251 0 9007199254740992 {43,127,151,487,1663,2251} 2252 38546 13
        (fun f => ((if f=43 then 191 else if f=151 then 218 else if f=487 then 68 else 28) : ℚ)/524288) (28/524288 : ℚ)
        [3,5,7,11,17,53] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369355 : has 39 1663 0 2251799813685248 {43,127,151,487,563,1663} := by
      refine checked 38 1663 0 2251799813685248 {43,127,151,487,563,1663} 2252 12378 13
        (fun f => ((if f=43 then 96 else if f=151 then 109 else if f=563 then 59 else 43) : ℚ)/262144) (43/262144 : ℚ)
        [3,5,7,17,23,53] {(2251,0,9007199254740992,{43,127,151,487,1663,2251})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369356
    have n369354 : has 38 2251 0 140737488355328 {127,151,487,1117,2251} := by
      refine checked 37 2251 0 140737488355328 {127,151,487,1117,2251} 2252 27066 13
        (fun f => ((if f=151 then 109 else if f=487 then 34 else 20) : ℚ)/262144) (20/262144 : ℚ)
        [3,5,7,11,17,31] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369353 : has 39 1117 0 35184372088832 {127,151,487,563,1117} := by
      refine checked 38 1117 0 35184372088832 {127,151,487,563,1117} 2252 10891 13
        (fun f => ((if f=151 then 55 else if f=563 then 30 else 25) : ℚ)/131072) (25/131072 : ℚ)
        [3,5,7,17,23,31] {(2251,0,140737488355328,{127,151,487,1117,2251})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369354
    have n369352 : has 40 563 0 17592186044416 {13,43,127,151,487,563} := by
      refine checked 39 563 0 17592186044416 {13,43,127,151,487,563} 2252 6359 13
        (fun f => ((if f=43 then 24 else if f=151 then 28 else 21) : ℚ)/65536) (21/65536 : ℚ)
        [3,5,7,17,23] {(1117,0,35184372088832,{127,151,487,563,1117}),(1663,0,2251799813685248,{43,127,151,487,563,1663}),(2251,0,70368744177664,{13,43,127,151,487,2251})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n369353
        · exact n369355
        · exact n369357
    have n369351 : has 41 487 1 4398046511104 {13,43,47,127,151,487} := by
      refine checked 40 487 1 4398046511104 {13,43,47,127,151,487} 762 21709 13
        (fun f => ((if f=13 then 631 else if f=43 then 334 else if f=151 then 218 else if f=487 then 68 else 49) : ℚ)/524288) (685/524288 : ℚ)
        [3,5,7,11,13,17,23,31,43,53] {(563,0,17592186044416,{13,43,127,151,487,563}),(751,1,70368744177664,{13,43,127,151,487,751}),(761,0,8796093022208,{13,43,47,151,487,761})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n369352
        · exact n369358
        · exact n369444
    have n217266 : has 35 8191 0 604462909807314587353088 {127,311,1951,4831,5503,6007,8191} := by
      refine checked 34 8191 0 604462909807314587353088 {127,311,1951,4831,5503,6007,8191} 8192 139971 17
        (fun f => ((if f=1951 then 135 else if f=4831 then 218 else if f=8191 then 129 else 15) : ℚ)/1048576) (15/1048576 : ℚ)
        [3,5,7,13,17,19,23,31,41,43,163] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n217265 : has 36 6007 0 73786976294838206464 {127,311,1951,4831,5503,6007} := by
      refine checked 35 6007 0 73786976294838206464 {127,311,1951,4831,5503,6007} 8192 27885 17
        (fun f => ((if f=1951 then 34 else if f=4831 then 55 else 19) : ℚ)/262144) (19/262144 : ℚ)
        [3,5,7,13,17,19,23,31,41,43,163] {(8191,0,604462909807314587353088,{127,311,1951,4831,5503,6007,8191})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n217266
    have n217264 : has 37 5503 0 9223372036854775808 {127,311,751,1951,4831,5503} := by
      refine checked 36 5503 0 9223372036854775808 {127,311,751,1951,4831,5503} 6008 51233 13
        (fun f => ((if f=1951 then 68 else if f=4831 then 109 else 21) : ℚ)/524288) (21/524288 : ℚ)
        [3,5,7,13,23,31,43,97] {(6007,0,73786976294838206464,{127,311,1951,4831,5503,6007})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n217265
    have n217263 : has 38 4831 0 72057594037927936 {43,127,311,751,1951,4831} := by
      refine checked 37 4831 0 72057594037927936 {43,127,311,751,1951,4831} 5504 441272 13
        (fun f => ((if f=751 then 2794 else if f=1951 then 1076 else if f=4831 then 1737 else 39) : ℚ)/8388608) (39/8388608 : ℚ)
        [3,5,7,13,23,31,37,67,83,149] {(5503,0,9223372036854775808,{127,311,751,1951,4831,5503})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n217264
    have n217262 : has 39 1951 0 2251799813685248 {43,127,151,311,751,1951} := by
      refine checked 38 1951 0 2251799813685248 {43,127,151,311,751,1951} 4832 98492 13
        (fun f => ((if f=43 then 763 else if f=751 then 699 else if f=1951 then 269 else 43) : ℚ)/2097152) (43/2097152 : ℚ)
        [3,5,7,13,17,23,31,47] {(4831,0,72057594037927936,{43,127,311,751,1951,4831})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n217263
    have n217261 : has 40 751 0 70368744177664 {43,61,127,151,311,751} := by
      refine checked 39 751 0 70368744177664 {43,61,127,151,311,751} 1952 21948 13
        (fun f => ((if f=43 then 48 else if f=151 then 55 else if f=751 then 44 else 12) : ℚ)/131072) (12/131072 : ℚ)
        [3,5,11,13,17,19,23,31,37] {(1951,0,2251799813685248,{43,127,151,311,751,1951})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n217262
    have n217260 : has 37 8191 0 1180591620717411303424 {47,127,311,487,4831,5503,8191} := by
      refine checked 36 8191 0 1180591620717411303424 {47,127,311,487,4831,5503,8191} 8192 451505 17
        (fun f => ((if f=487 then 539 else if f=4831 then 869 else if f=8191 then 513 else 19) : ℚ)/4194304) (19/4194304 : ℚ)
        [3,5,7,11,13,17,23,31,43,53,163] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n217259 : has 38 5503 0 144115188075855872 {47,127,311,487,4831,5503} := by
      refine checked 37 5503 0 144115188075855872 {47,127,311,487,4831,5503} 8192 32328 17
        (fun f => ((if f=487 then 68 else if f=4831 then 109 else 33) : ℚ)/524288) (33/524288 : ℚ)
        [3,5,7,11,13,17,23,31,43,53] {(8191,0,1180591620717411303424,{47,127,311,487,4831,5503,8191})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n217260
    have n217258 : has 39 4831 0 1125899906842624 {43,47,127,311,487,4831} := by
      refine checked 38 4831 0 1125899906842624 {43,47,127,311,487,4831} 5504 61040 13
        (fun f => ((if f=487 then 135 else if f=4831 then 218 else 35) : ℚ)/1048576) (35/1048576 : ℚ)
        [3,5,7,11,13,17,23,31,37,43,53,59,67,83,149,211] {(5503,0,144115188075855872,{47,127,311,487,4831,5503})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n217259
    have n217257 : has 39 751 0 562949953421312 {43,127,151,311,487,751} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n217256 : has 40 487 0 35184372088832 {43,47,127,151,311,487} := by
      refine checked 39 487 0 35184372088832 {43,47,127,151,311,487} 4832 44838 13
        (fun f => ((if f=43 then 48 else if f=487 then 17 else 6) : ℚ)/131072) (6/131072 : ℚ)
        [3,5,7,11,13,17,23,31,53] {(751,0,562949953421312,{43,127,151,311,487,751}),(4831,0,1125899906842624,{43,47,127,311,487,4831})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n217257
        · exact n217258
    have n217255 : has 41 311 0 4398046511104 {43,47,61,127,151,311} := by
      refine checked 40 311 0 4398046511104 {43,47,61,127,151,311} 752 6891 13
        (fun f => ((if f=43 then 48 else if f=61 then 135 else if f=151 then 55 else 39) : ℚ)/131072) (39/131072 : ℚ)
        [3,5,7,11,13,17,23,31,43,53] {(487,0,35184372088832,{43,47,127,151,311,487}),(751,0,70368744177664,{43,61,127,151,311,751})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n217256
        · exact n217261
    have n176994 : has 42 151 1 549755813888 {13,43,47,61,127,151} := by
      refine checked 41 151 1 549755813888 {13,43,47,61,127,151} 752 58476 13
        (fun f => ((if f=13 then 1499 else if f=43 then 382 else if f=61 then 1076 else if f=151 then 435 else 36) : ℚ)/1048576) (2747/1048576 : ℚ)
        [3,5,7,11,17,23,31,53] {(191,0,35184372088832,{13,43,47,61,127,151,191}),(257,0,1099511627776,{13,47,61,127,151,257}),(281,0,1099511627776,{13,43,61,127,151,281}),(311,0,4398046511104,{43,47,61,127,151,311}),(383,0,70368744177664,{13,43,47,61,127,151,383}),(487,1,4398046511104,{13,43,47,127,151,487}),(563,0,2199023255552,{13,43,61,127,151,563}),(751,1,8796093022208,{13,43,61,127,151,751})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h2
        · exact h3
        · exact h4
        · exact n217255
        · exact h1
        · exact n369351
        · exact n369445
        · exact n369446
    have n176993 : has 43 127 1 68719476736 {13,19,43,47,61,127} := by
      refine checked 42 127 1 68719476736 {13,19,43,47,61,127} 488 1936 13
        (fun f => ((if f=13 then 40 else if f=19 then 109 else if f=47 then 88 else if f=127 then 44 else 34) : ℚ)/32768) (59/32768 : ℚ)
        [3,5,7,11,13,23] {(151,1,549755813888,{13,43,47,61,127,151}),(191,0,4398046511104,{13,19,43,47,61,127,191}),(227,0,274877906944,{13,43,47,61,127,227}),(257,0,137438953472,{13,19,47,61,127,257}),(281,0,137438953472,{13,19,43,61,127,281}),(311,0,549755813888,{19,43,47,61,127,311}),(383,0,8796093022208,{13,19,43,47,61,127,383}),(487,1,549755813888,{13,19,43,47,127,487})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact n176994
        · exact n369453
        · exact n369465
        · exact n369468
        · exact n369475
        · exact n369479
        · exact n369481
        · exact n369489
    exact n176993

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
