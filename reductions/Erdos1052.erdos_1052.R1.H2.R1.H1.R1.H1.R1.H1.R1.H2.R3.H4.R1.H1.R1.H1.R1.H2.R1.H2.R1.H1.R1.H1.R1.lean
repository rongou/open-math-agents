import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin

/-!
# Three explicit successors of the prime-61 witness

W43 and W36 developed the numerical trace. W114 encoded its exact rational
witnesses and traversal. TheBarLab supplied the registered finite-43 parent
in #94062. The three hypotheses preserve the original prime-103, prime-113
and prime-127 states, their levels, scales, factor sets and full witness formulas.
-/

open Finset
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-- The exact level-43 witness at 103. -/
def H1 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 43 103 1 4294967296 {19,43,47,61,103} ∧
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

/-- The exact level-43 witness at 113. -/
def H2 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 43 113 0 1073741824 {13,43,47,61,113} ∧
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

/-- The exact level-43 witness at 127. -/
def H3 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 43 127 1 68719476736 {13,19,43,47,61,127} ∧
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

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
    have fromFinite {m n : ℕ} (S : Finset (Finset ℕ))
        (P : Fin m → Fin n → Finset ℕ → Prop)
        (d : ∀ k j U, Decidable (P k j U))
        (empty : ((((Finset.univ : Finset (Fin m)).product
          (Finset.univ : Finset (Fin n))).product S).filter
            (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false)).card = 0) :
        ∀ k j U, U ∈ S → P k j U := by
      intro k j U member
      letI : Decidable (P k j U) := d k j U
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
    change (∃ W : Family, W 43 103 1 4294967296 {19,43,47,61,103} ∧ valid W) →
      (∃ W : Family, W 43 113 0 1073741824 {13,43,47,61,113} ∧ valid W) →
      (∃ W : Family, W 43 127 1 68719476736 {13,19,43,47,61,127} ∧ valid W) →
      (∃ W : Family, W 44 61 1 536870912 {13,19,43,47,61} ∧ valid W)
    rintro ⟨A,ha,za,sa⟩ ⟨B,hb,zb,sb⟩ ⟨C,hc,zc,sc⟩
    have step1 (W : Family)
        (h0 : W 43 103 1 4294967296 {19,43,47,61,103})
        (h1 : W 43 113 0 1073741824 {13,43,47,61,113})
        (h2 : W 43 127 1 68719476736 {13,19,43,47,61,127})
        (h3 : W 43 151 1 4294967296 {13,43,47,61,151})
        (h4 : W 43 191 0 34359738368 {13,19,43,47,61,191}) :
        step W 43 61 1 536870912 {13,19,43,47,61} := by
      refine Or.inr ⟨192,953,13,
        (fun f => if f=13 then (69/32768 : ℚ)
        else if f=19 then (109/32768 : ℚ)
        else if f=43 then (69/32768 : ℚ)
        else if f=47 then (88/32768 : ℚ)
        else (135/32768 : ℚ)),
        (188/32768 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j U hU
      dsimp only [v]
      intro hk hlo hhi hy hn
      have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=103 ∧ (1-j.val)=1 ∧
          (536870912*2^k.val)=4294967296 ∧
          insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,19,43,47,61} \ U)={19,43,47,61,103}) ∨
        (2^k.val*3^j.val*(∏f∈U,f)-1=113 ∧ (1-j.val)=0 ∧
          (536870912*2^k.val)=1073741824 ∧
          insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,19,43,47,61} \ U)={13,43,47,61,113}) ∨
        (2^k.val*3^j.val*(∏f∈U,f)-1=127 ∧ (1-j.val)=1 ∧
          (536870912*2^k.val)=68719476736 ∧
          insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,19,43,47,61} \ U)={13,19,43,47,61,127}) ∨
        (2^k.val*3^j.val*(∏f∈U,f)-1=151 ∧ (1-j.val)=1 ∧
          (536870912*2^k.val)=4294967296 ∧
          insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,19,43,47,61} \ U)={13,43,47,61,151}) ∨
        (2^k.val*3^j.val*(∏f∈U,f)-1=191 ∧ (1-j.val)=0 ∧
          (536870912*2^k.val)=34359738368 ∧
          insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,19,43,47,61} \ U)={13,19,43,47,61,191}) := by
        revert k j U hU hk hlo hhi hy hn
        refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      rcases hmem with ⟨hy,hc,hD,hX⟩ | ⟨hy,hc,hD,hX⟩ | ⟨hy,hc,hD,hX⟩ | ⟨hy,hc,hD,hX⟩ | ⟨hy,hc,hD,hX⟩
      · rw [hX,hy,hc,hD]
        exact h0
      · rw [hX,hy,hc,hD]
        exact h1
      · rw [hX,hy,hc,hD]
        exact h2
      · rw [hX,hy,hc,hD]
        exact h3
      · rw [hX,hy,hc,hD]
        exact h4
    have step369493 (W : Family)
        (h0 : W 42 191 0 274877906944 {13,43,47,61,151,191})
        (h1 : W 42 257 0 8589934592 {13,47,61,151,257})
        (h2 : W 42 281 0 8589934592 {13,43,61,151,281})
        (h3 : W 42 311 0 34359738368 {43,47,61,151,311})
        (h4 : W 42 383 0 549755813888 {13,43,47,61,151,383}) :
        step W 42 151 1 4294967296 {13,43,47,61,151} := by
      refine Or.inr ⟨384,1253,13,
        (fun f => if f=13 then (7/4096 : ℚ)
        else if f=43 then (7/4096 : ℚ)
        else if f=47 then (11/4096 : ℚ)
        else if f=61 then (17/4096 : ℚ)
        else (7/4096 : ℚ)),
        (7/4096 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j U hU
      dsimp only [v]
      intro hk hlo hhi hy hn
      have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=191 ∧ (1-j.val)=0 ∧
          (4294967296*2^k.val)=274877906944 ∧
          insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,43,47,61,151} \ U)={13,43,47,61,151,191}) ∨
        (2^k.val*3^j.val*(∏f∈U,f)-1=257 ∧ (1-j.val)=0 ∧
          (4294967296*2^k.val)=8589934592 ∧
          insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,43,47,61,151} \ U)={13,47,61,151,257}) ∨
        (2^k.val*3^j.val*(∏f∈U,f)-1=281 ∧ (1-j.val)=0 ∧
          (4294967296*2^k.val)=8589934592 ∧
          insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,43,47,61,151} \ U)={13,43,61,151,281}) ∨
        (2^k.val*3^j.val*(∏f∈U,f)-1=311 ∧ (1-j.val)=0 ∧
          (4294967296*2^k.val)=34359738368 ∧
          insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,43,47,61,151} \ U)={43,47,61,151,311}) ∨
        (2^k.val*3^j.val*(∏f∈U,f)-1=383 ∧ (1-j.val)=0 ∧
          (4294967296*2^k.val)=549755813888 ∧
          insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,43,47,61,151} \ U)={13,43,47,61,151,383}) := by
        revert k j U hU hk hlo hhi hy hn
        refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      rcases hmem with ⟨hy,hc,hD,hX⟩ | ⟨hy,hc,hD,hX⟩ | ⟨hy,hc,hD,hX⟩ | ⟨hy,hc,hD,hX⟩ | ⟨hy,hc,hD,hX⟩
      · rw [hX,hy,hc,hD]
        exact h0
      · rw [hX,hy,hc,hD]
        exact h1
      · rw [hX,hy,hc,hD]
        exact h2
      · rw [hX,hy,hc,hD]
        exact h3
      · rw [hX,hy,hc,hD]
        exact h4
    have step369494 (W : Family)
        (h0 : W 41 487 0 2199023255552 {13,43,47,151,191,487}) :
        step W 41 191 0 274877906944 {13,43,47,61,151,191} := by
      refine Or.inr ⟨488,1858,13,
        (fun f => if f=13 then (10/8192 : ℚ)
        else if f=43 then (9/8192 : ℚ)
        else if f=47 then (22/8192 : ℚ)
        else if f=61 then (9/8192 : ℚ)
        else if f=151 then (9/8192 : ℚ)
        else (9/8192 : ℚ)),
        (9/8192 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j U hU
      dsimp only [v]
      intro hk hlo hhi hy hn
      have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=487 ∧ (0-j.val)=0 ∧
          (274877906944*2^k.val)=2199023255552 ∧
          insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,43,47,61,151,191} \ U)={13,43,47,151,191,487}) := by
        revert k j U hU hk hlo hhi hy hn
        refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      rcases hmem with ⟨hy,hc,hD,hX⟩
      · rw [hX,hy,hc,hD]
        exact h0
    have step369495 (W : Family) :
        step W 40 487 0 2199023255552 {13,43,47,151,191,487} := by
      refine Or.inr ⟨488,3300,13,
        (fun f => if f=13 then (10/8192 : ℚ)
        else if f=43 then (5/8192 : ℚ)
        else if f=47 then (22/8192 : ℚ)
        else if f=151 then (5/8192 : ℚ)
        else if f=191 then (5/8192 : ℚ)
        else (5/8192 : ℚ)),
        (5/8192 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j U hU
      dsimp only [v]
      intro hk hlo hhi hy hn
      omega
    have step369496 (W : Family) :
        step W 41 257 0 8589934592 {13,47,61,151,257} := by
      refine Or.inr ⟨258,2317,13,
        (fun f => if f=13 then (40/32768 : ℚ)
        else if f=47 then (88/32768 : ℚ)
        else if f=61 then (135/32768 : ℚ)
        else if f=151 then (29/32768 : ℚ)
        else (29/32768 : ℚ)),
        (29/32768 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j U hU
      dsimp only [v]
      intro hk hlo hhi hy hn
      omega
    have step369497 (W : Family) :
        step W 41 281 0 8589934592 {13,43,61,151,281} := by
      refine Or.inr ⟨282,1516,13,
        (fun f => if f=13 then (11/8192 : ℚ)
        else if f=43 then (11/8192 : ℚ)
        else if f=61 then (34/8192 : ℚ)
        else if f=151 then (11/8192 : ℚ)
        else (15/8192 : ℚ)),
        (11/8192 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j U hU
      dsimp only [v]
      intro hk hlo hhi hy hn
      omega
    have step369498 (W : Family) :
        step W 41 311 0 34359738368 {43,47,61,151,311} := by
      refine Or.inr ⟨312,1737,13,
        (fun f => if f=43 then (5/4096 : ℚ)
        else if f=47 then (11/4096 : ℚ)
        else if f=61 then (17/4096 : ℚ)
        else if f=151 then (5/4096 : ℚ)
        else (5/4096 : ℚ)),
        (5/4096 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j U hU
      dsimp only [v]
      intro hk hlo hhi hy hn
      omega
    have step369499 (W : Family) :
        step W 41 383 0 549755813888 {13,43,47,61,151,383} := by
      refine Or.inr ⟨384,2374,13,
        (fun f => if f=13 then (10/8192 : ℚ)
        else if f=43 then (7/8192 : ℚ)
        else if f=47 then (22/8192 : ℚ)
        else if f=61 then (34/8192 : ℚ)
        else if f=151 then (7/8192 : ℚ)
        else (11/8192 : ℚ)),
        (7/8192 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j U hU
      dsimp only [v]
      intro hk hlo hhi hy hn
      omega
    have step369500 (W : Family) :
        step W 42 191 0 34359738368 {13,19,43,47,61,191} := by
      refine Or.inr ⟨192,1307,13,
        (fun f => if f=13 then (13/8192 : ℚ)
        else if f=19 then (28/8192 : ℚ)
        else if f=43 then (13/8192 : ℚ)
        else if f=47 then (22/8192 : ℚ)
        else if f=61 then (34/8192 : ℚ)
        else (13/8192 : ℚ)),
        (13/8192 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j U hU
      dsimp only [v]
      intro hk hlo hhi hy hn
      omega
    let Finite : Family := fun l b c D X =>
      (l=44 ∧ b=61 ∧ c=1 ∧ D=536870912 ∧ X={13,19,43,47,61}) ∨
      (l=43 ∧ b=151 ∧ c=1 ∧ D=4294967296 ∧ X={13,43,47,61,151}) ∨
      (l=42 ∧ b=191 ∧ c=0 ∧ D=274877906944 ∧ X={13,43,47,61,151,191}) ∨
      (l=41 ∧ b=487 ∧ c=0 ∧ D=2199023255552 ∧ X={13,43,47,151,191,487}) ∨
      (l=42 ∧ b=257 ∧ c=0 ∧ D=8589934592 ∧ X={13,47,61,151,257}) ∨
      (l=42 ∧ b=281 ∧ c=0 ∧ D=8589934592 ∧ X={13,43,61,151,281}) ∨
      (l=42 ∧ b=311 ∧ c=0 ∧ D=34359738368 ∧ X={43,47,61,151,311}) ∨
      (l=42 ∧ b=383 ∧ c=0 ∧ D=549755813888 ∧ X={13,43,47,61,151,383}) ∨
      (l=43 ∧ b=191 ∧ c=0 ∧ D=34359738368 ∧ X={13,19,43,47,61,191})
    let V : Family := fun l b c D X =>
      Finite l b c D X ∨ A l b c D X ∨ B l b c D X ∨ C l b c D X
    have liftStep (W : Family) (hin : ∀ l b c D X, W l b c D X → V l b c D X)
        (l b c D : ℕ) (X : Finset ℕ) (h : step W l b c D X) : step V l b c D X := by
      rcases h with h | ⟨z,H,e,cost,rate,he,hH,aff,base,hcost,hm,hs,hp,ht,hsub⟩
      · exact Or.inl h
      · refine Or.inr ⟨z,H,e,cost,rate,he,hH,aff,base,hcost,hm,hs,hp,ht,?_⟩
        intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hy hn
        exact hin _ _ _ _ _ (hsub k j U hU hk hlo hhi hy hn)
    refine ⟨V, Or.inl (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)), ?_, ?_⟩
    · intro b c D X h
      rcases h with h | h | h | h
      · simp [Finite] at h
      · exact za _ _ _ _ h
      · exact zb _ _ _ _ h
      · exact zc _ _ _ _ h
    · intro l b c D X h
      rcases h with h | h | h | h
      · dsimp only [Finite] at h
        rcases h with h | h | h | h | h | h | h | h | h
        · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
          obtain rfl : l=43 := by omega
          exact step1 V
            (Or.inr (Or.inl (ha)))
            (Or.inr (Or.inr (Or.inl (hb))))
            (Or.inr (Or.inr (Or.inr (hc))))
            (Or.inl (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))
            (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))))
        · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
          obtain rfl : l=42 := by omega
          exact step369493 V
            (Or.inl (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))))
            (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))))))
            (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))
            (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩)))))))))
            (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))))))
        · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
          obtain rfl : l=41 := by omega
          exact step369494 V
            (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,rfl⟩))))))
        · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
          obtain rfl : l=40 := by omega
          exact step369495 V
        · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
          obtain rfl : l=41 := by omega
          exact step369496 V
        · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
          obtain rfl : l=41 := by omega
          exact step369497 V
        · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
          obtain rfl : l=41 := by omega
          exact step369498 V
        · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
          obtain rfl : l=41 := by omega
          exact step369499 V
        · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
          obtain rfl : l=42 := by omega
          exact step369500 V
      · exact liftStep A (fun _ _ _ _ _ h => Or.inr (Or.inl (h))) _ _ _ _ _ (sa _ _ _ _ _ h)
      · exact liftStep B (fun _ _ _ _ _ h => Or.inr (Or.inr (Or.inl (h)))) _ _ _ _ _ (sb _ _ _ _ _ h)
      · exact liftStep C (fun _ _ _ _ _ h => Or.inr (Or.inr (Or.inr (h)))) _ _ _ _ _ (sc _ _ _ _ _ h)

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
