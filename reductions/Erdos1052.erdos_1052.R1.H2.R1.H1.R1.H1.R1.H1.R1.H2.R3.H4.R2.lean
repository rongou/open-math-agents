import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3
import Mathlib

/-! A local price test determines a least cutoff at each state. Its compulsory
edges give a graph independent of the certificate family. -/

open Finset
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R2

/-- Positive numerical slack along compulsory paths. Only states carrying
an exceptional seed prime require an explicit local price witness. -/
def H1 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  let K (c : ℕ) (X : Finset ℕ) := 3^(c+1)*(∏f∈X,f)
  let fit (b c D : ℕ) (X : Finset ℕ) (z : ℕ) := ∃ H e : ℕ, ∃ a : ℕ→ℚ, ∃ r : ℚ,
    2≤e ∧ 2≤H ∧ (D:ℚ)/K c X/2≤1 ∧ 2/((H:ℚ)-1)≤r ∧
    (∀ f∈X,2/((H:ℚ)-1)≤a f) ∧
    (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
    (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
     1≤j.val → min (b+1) z≤q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
    (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
     1≤k.val → z≤q → q≤H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1)≤(j.val:ℚ)*r+∑f∈U,a f) ∧
    (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
      ((c:ℚ)*r+∑f∈X,a f)<1-(D:ℚ)/K c X/2-1/(2:ℚ)^100
  let S := ℕ×ℕ×ℕ×ℕ×Finset ℕ
  let edge (s t : S) := let (n,b,c,D,X):=s
    ∃ k j : ℕ, ∃ U⊆X, let y:=v k j U
      0<n ∧ D<2*K c X ∧ 0<k ∧ j≤c ∧ b<y ∧ y.Prime ∧ y∉({23,137,547}:Finset ℕ) ∧
      (∀ z, fit b c D X z → y<z) ∧ t=(n-1,y,c-j,D*2^k,insert y (X\U))
  let reach := Relation.ReflTransGen edge (53,3,4,256,∅)
  ∀ l b c D X, reach (l+1,b,c,D,X) → D<2*K c X →
    0<1-(D:ℚ)/K c X/2-1/(2:ℚ)^100 ∧
    ((∃ j : Fin (c+2), ∃ U∈X.powerset, let q:=v 1 j U
      0<j.val ∧ b<q ∧ q%2097152=1 ∧ q.Prime) → ∃ z, fit b c D X z)

/-- No compulsory path uses all 53 edges allowed from the root. -/
def H2 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  let K (c : ℕ) (X : Finset ℕ) := 3^(c+1)*(∏f∈X,f)
  let fit (b c D : ℕ) (X : Finset ℕ) (z : ℕ) := ∃ H e : ℕ, ∃ a : ℕ→ℚ, ∃ r : ℚ,
    2≤e ∧ 2≤H ∧ (D:ℚ)/K c X/2≤1 ∧ 2/((H:ℚ)-1)≤r ∧
    (∀ f∈X,2/((H:ℚ)-1)≤a f) ∧
    (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
    (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
     1≤j.val → min (b+1) z≤q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
    (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
     1≤k.val → z≤q → q≤H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1)≤(j.val:ℚ)*r+∑f∈U,a f) ∧
    (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
      ((c:ℚ)*r+∑f∈X,a f)<1-(D:ℚ)/K c X/2-1/(2:ℚ)^100
  let S := ℕ×ℕ×ℕ×ℕ×Finset ℕ
  let edge (s t : S) := let (n,b,c,D,X):=s
    ∃ k j : ℕ, ∃ U⊆X, let y:=v k j U
      0<n ∧ D<2*K c X ∧ 0<k ∧ j≤c ∧ b<y ∧ y.Prime ∧ y∉({23,137,547}:Finset ℕ) ∧
      (∀ z, fit b c D X z → y<z) ∧ t=(n-1,y,c-j,D*2^k,insert y (X\U))
  let reach := Relation.ReflTransGen edge (53,3,4,256,∅)
  ∀ b c D X, ¬reach (0,b,c,D,X)

set_option maxHeartbeats 1800000 in
/-- With no exceptional seed, every positive gap admits a finite cutoff.
The construction uses constant prices and a horizon one below the cutoff. -/
theorem fit_of_gap (b c D : ℕ) (X : Finset ℕ) :
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  let K (c : ℕ) (X : Finset ℕ) := 3^(c+1)*(∏f∈X,f)
  let fit (b c D : ℕ) (X : Finset ℕ) (z : ℕ) := ∃ H e : ℕ, ∃ a : ℕ→ℚ, ∃ r : ℚ,
    2≤e ∧ 2≤H ∧ (D:ℚ)/K c X/2≤1 ∧ 2/((H:ℚ)-1)≤r ∧
    (∀ f∈X,2/((H:ℚ)-1)≤a f) ∧
    (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
    (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
     1≤j.val → min (b+1) z≤q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
    (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
     1≤k.val → z≤q → q≤H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1)≤(j.val:ℚ)*r+∑f∈U,a f) ∧
    (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
      ((c:ℚ)*r+∑f∈X,a f)<1-(D:ℚ)/K c X/2-1/(2:ℚ)^100
  0<1-(D:ℚ)/K c X/2-1/(2:ℚ)^100 →
  (¬∃ j : Fin (c+2), ∃ U∈X.powerset, let q:=v 1 j U
      0<j.val ∧ b<q ∧ q%2097152=1 ∧ q.Prime) → ∃ z, fit b c D X z := by
  classical
  intro v K fit small noSeed
  let d : ℚ := 1-(D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ)/2-1/2^100
  change 0<d at small
  let a : ℚ := 4+2*((c:ℚ)+X.card)
  obtain ⟨n, hn⟩ := exists_nat_gt (a/d)
  let B := max (n+2) (b+1)
  have hBn : n+2 ≤ B := le_max_left ..
  have hBb : b+1 ≤ B := le_max_right ..
  have hB : 2≤B := by omega
  have hBq : (n:ℚ)+2 ≤ B := by exact_mod_cast hBn
  have hd : (0:ℚ) < B-1 := by linarith [Nat.cast_nonneg (α:=ℚ) n]
  have hs : a/((B:ℚ)-1)<d := by
    apply (div_lt_iff₀ hd).2
    have hmul := (div_lt_iff₀ small).1 hn
    nlinarith [mul_pos (show 0<(B:ℚ)-1-n by linarith) small]
  let e := Nat.log 2 (B+1)+1
  have he : 2 ≤ e := by
    have := Nat.log_pos (b:=2) (n:=B+1) (by decide) (by omega)
    dsimp [e]; omega
  have hg : B+2 ≤ 2^e := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (B+1)
  have hgq : (B:ℚ)+2 ≤ 2^e := by exact_mod_cast hg
  refine ⟨B+1,B,e,fun _ => 2/((B:ℚ)-1),2/((B:ℚ)-1),he,hB,?_,le_rfl,
    fun _ _ => le_rfl,?_,?_,?_,?_⟩
  · dsimp [d] at small
    linarith [show (0:ℚ)<1/2^100 by norm_num]
  · intro k
    have hk : k.val ≤ Nat.log 2 (B+1) := by have := k.isLt; dsimp [e] at this; omega
    have hp : 2^k.val ≤ B+1 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans (Nat.pow_log_le_self 2 (by omega))
    exact Or.inl (by omega)
  · intro j U hU
    dsimp only
    intro hj lo hi mod prime
    apply noSeed
    refine ⟨j,U,hU,hj,?_,mod,prime⟩
    omega
  · intro k j U hU
    dsimp only
    intro hk lo hi
    omega
  · have hm : B ≤ max 2097153 (min B (6*(B+1)-1)) := by omega
    have hm' : (B:ℚ) ≤ (max 2097153 (min B (6*(B+1)-1)) : ℕ) := by exact_mod_cast hm
    have h1 : (1:ℚ)/(max 2097153 (min B (6*(B+1)-1)):ℕ) ≤ 1/((B:ℚ)-1) :=
      div_le_div_of_nonneg_left (by norm_num) hd (by linarith)
    have h2 : (8:ℚ)/(3*(2^e-2)) ≤ 3/((B:ℚ)-1) := by
      apply (div_le_div_iff₀ (by linarith : (0:ℚ)<3*(2^e-2)) hd).2
      linarith
    simp only [sum_const, nsmul_eq_mul]
    calc
      _ ≤ 1/((B:ℚ)-1)+3/((B:ℚ)-1)+
          ((c:ℚ)*(2/((B:ℚ)-1))+(X.card:ℚ)*(2/((B:ℚ)-1))) := by linarith
      _ = a/((B:ℚ)-1) := by dsimp only [a]; ring
      _ < _ := hs


theorem idx_bound {k j y B : ℕ} {U : Finset ℕ}
    (heq : y+1=2^k*3^j*(∏f∈U,f)) (hy : y≤B) :
    k < (B+1).log2+1 := by
  have hd : 2^k ∣ y+1 := ⟨3^j*(∏f∈U,f), by rw [heq]; ring⟩
  have hpow := Nat.le_of_dvd (Nat.succ_pos _) hd
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) (hpow.trans (by omega)))

set_option maxHeartbeats 2200000 in
/-- At a reachable nonterminal state choose its least feasible cutoff.
The children below it are exactly the compulsory children. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3.H4 := by
  classical
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  let K (c : ℕ) (X : Finset ℕ) := 3^(c+1)*(∏f∈X,f)
  let fit (b c D : ℕ) (X : Finset ℕ) (z : ℕ) := ∃ H e : ℕ, ∃ a : ℕ→ℚ, ∃ r : ℚ,
    2≤e ∧ 2≤H ∧ (D:ℚ)/K c X/2≤1 ∧ 2/((H:ℚ)-1)≤r ∧
    (∀ f∈X,2/((H:ℚ)-1)≤a f) ∧
    (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
    (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
     1≤j.val → min (b+1) z≤q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
    (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
     1≤k.val → z≤q → q≤H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1)≤(j.val:ℚ)*r+∑f∈U,a f) ∧
    (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
      ((c:ℚ)*r+∑f∈X,a f)<1-(D:ℚ)/K c X/2-1/(2:ℚ)^100
  let S := ℕ×ℕ×ℕ×ℕ×Finset ℕ
  let edge (s t : S) := let (n,b,c,D,X):=s
    ∃ k j : ℕ, ∃ U⊆X, let y:=v k j U
      0<n ∧ D<2*K c X ∧ 0<k ∧ j≤c ∧ b<y ∧ y.Prime ∧ y∉({23,137,547}:Finset ℕ) ∧
      (∀ z, fit b c D X z → y<z) ∧ t=(n-1,y,c-j,D*2^k,insert y (X\U))
  let reach := Relation.ReflTransGen edge (53,3,4,256,∅)
  intro gaps depth
  let W (l b c D : ℕ) (X : Finset ℕ) := reach (l,b,c,D,X)
  refine ⟨W, Relation.ReflTransGen.refl, depth, ?_⟩
  intro l b c D X path
  by_cases abundant : 2*K c X ≤ D
  · exact Or.inl abundant
  have short : D<2*K c X := Nat.lt_of_not_ge abundant
  obtain ⟨gap, exceptional⟩ := gaps l b c D X path short
  have possible : ∃ z, fit b c D X z := by
    by_cases bad : ∃ j : Fin (c+2), ∃ U∈X.powerset, let q:=v 1 j U
      0<j.val ∧ b<q ∧ q%2097152=1 ∧ q.Prime
    · exact exceptional bad
    · exact fit_of_gap b c D X gap bad
  let z := Nat.find possible
  obtain ⟨H,e,a,r,he,hH,hD,hr,ha,hm,hs,hc,budget⟩ := Nat.find_spec possible
  refine Or.inr ⟨z,H,e,a,r,he,hH,hD,hr,ha,hm,hs,hc,budget,?_⟩
  intro k j U hU
  dsimp only
  intro hk hb hz prime excl
  apply Relation.ReflTransGen.tail path
  refine ⟨k.val,j.val,U,mem_powerset.mp hU,by omega,short,hk,?_,hb,prime,excl,?_,rfl⟩
  · have := j.isLt
    omega
  · intro z' hfit
    exact lt_of_lt_of_le hz (Nat.find_min' possible hfit)

set_option maxHeartbeats 2200000 in
/-- Every certificate contains every compulsory path, so both conditions
also follow from the original statement. -/
theorem conditions_of_certificate (cert : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3.H4) : H1 ∧ H2 := by
  classical
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  let K (c : ℕ) (X : Finset ℕ) := 3^(c+1)*(∏f∈X,f)
  let fit (b c D : ℕ) (X : Finset ℕ) (z : ℕ) := ∃ H e : ℕ, ∃ a : ℕ→ℚ, ∃ r : ℚ,
    2≤e ∧ 2≤H ∧ (D:ℚ)/K c X/2≤1 ∧ 2/((H:ℚ)-1)≤r ∧
    (∀ f∈X,2/((H:ℚ)-1)≤a f) ∧
    (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
    (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
     1≤j.val → min (b+1) z≤q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
    (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
     1≤k.val → z≤q → q≤H → q.Prime → j.val≠0 ∨ U.Nonempty → 2/((q:ℚ)-1)≤(j.val:ℚ)*r+∑f∈U,a f) ∧
    (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
      ((c:ℚ)*r+∑f∈X,a f)<1-(D:ℚ)/K c X/2-1/(2:ℚ)^100
  let S := ℕ×ℕ×ℕ×ℕ×Finset ℕ
  let edge (s t : S) := let (n,b,c,D,X):=s
    ∃ k j : ℕ, ∃ U⊆X, let y:=v k j U
      0<n ∧ D<2*K c X ∧ 0<k ∧ j≤c ∧ b<y ∧ y.Prime ∧ y∉({23,137,547}:Finset ℕ) ∧
      (∀ z, fit b c D X z → y<z) ∧ t=(n-1,y,c-j,D*2^k,insert y (X\U))
  let reach := Relation.ReflTransGen edge (53,3,4,256,∅)
  obtain ⟨W,root,zero,step⟩ := cert
  let covered (s : S) := let (n,b,c,D,X):=s; W n b c D X
  have closed : ∀ {s t : S}, edge s t → covered s → covered t := by
    intro s t he hs
    obtain ⟨n,b,c,D,X⟩ := s
    obtain ⟨k,j,U,hU,hn,hD,hk,hj,hb,prime,excl,compulsory,ht⟩ := he
    subst t
    cases n with
    | zero => exact False.elim ((Nat.not_lt_zero _) hn)
    | succ n =>
      rcases step n b c D X hs with abundant |
        ⟨z,H,e,a,r,he,hH,hρ,hr,ha,hm,hseed,hc,hbudget,child⟩
      · exact False.elim ((not_le_of_gt hD) abundant)
      have hz := compulsory z ⟨H,e,a,r,he,hH,hρ,hr,ha,hm,hseed,hc,hbudget⟩
      have eq : v k j U+1 = 2^k*3^j*(∏f∈U,f) := by
        dsimp only [v] at hb ⊢
        omega
      exact child ⟨k,idx_bound eq hz.le⟩ ⟨j,by omega⟩ U (mem_powerset.mpr hU)
        hk hb hz prime excl
  have allCovered : ∀ {s : S}, reach s → covered s := by
    intro s path
    induction path with
    | refl => exact root
    | tail prior h ih => exact closed h ih
  constructor
  · intro l b c D X path short
    rcases step l b c D X (allCovered path) with abundant |
      ⟨z,H,e,a,r,he,hH,hρ,hr,ha,hm,hseed,hc,hbudget,_⟩
    · exact False.elim ((not_le_of_gt short) abundant)
    refine ⟨?_, fun _ => ⟨z,H,e,a,r,he,hH,hρ,hr,ha,hm,hseed,hc,hbudget⟩⟩
    have Hq : (1:ℚ)<H := by exact_mod_cast (show 1<H by omega)
    have den : (0:ℚ)<H-1 := by linarith
    have hr0 : 0≤r := le_trans (by positivity) hr
    have sum0 : 0≤∑f∈X,a f := sum_nonneg (fun f hf => le_trans (by positivity) (ha f hf))
    have power : (4:ℚ) ≤ 2^e := by
      exact_mod_cast (show (2:ℕ)^2 ≤ 2^e from Nat.pow_le_pow_right (by decide) he)
    have tailpos : (0:ℚ)<3*(2^e-2) := by linarith
    exact lt_of_le_of_lt (add_nonneg (add_nonneg (by positivity)
      (div_nonneg (by norm_num) tailpos.le)) (add_nonneg (by positivity) sum0)) hbudget
  · intro b c D X path
    exact zero b c D X (allCovered path)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R2
