import OMAStatements.S_arxiv_2610_22151

/-!
For the sign twist of the standard representation, a single edge controls
both Specht minima for every set of nonnegative rates. For the remaining
shapes it suffices to consider complete graphs with positive integer rates.
The passage to arbitrary rates uses uniform estimates on all normalized
edge energies, including when some rates tend to zero.

Source: Gil Alon, arXiv:2610.22151, Conjecture 1.5 and its sharp star example.
-/

namespace OMA.R_arxiv_2610_22151_R1

open OMA.S_arxiv_2610_22151
open private Rows Boxes Tabloid isPartition dominates polytabloid specht energy minEigenvalue from
  OMAStatements.S_arxiv_2610_22151
open scoped BigOperators

/-- Upper rounding at scale m changes any normalized edge energy by at
most four per edge. This estimate is uniform over the trial vectors. -/
private theorem integer_rates {E : Type*} [Fintype E]
    (S T : Set (E → ℝ)) (hs : S.Nonempty) (ht : T.Nonempty)
    (hs0 : ∀ c ∈ S, ∀ i, 0 ≤ c i) (ht0 : ∀ c ∈ T, ∀ i, 0 ≤ c i ∧ c i ≤ 2)
    (test : ∀ a : E → ℕ, (∀ i, 0 < a i) →
      (2/3:ℝ) * sInf ((fun c => ∑ i, (a i:ℝ) * c i) '' S) ≤
        sInf ((fun c => ∑ i, (a i:ℝ) * c i) '' T))
    (w : E → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (2/3:ℝ) * sInf ((fun c => ∑ i, w i * c i) '' S) ≤
      sInf ((fun c => ∑ i, w i * c i) '' T) := by
  classical
  let L := sInf ((fun c => ∑ i, w i * c i) '' S)
  have bl : BddBelow ((fun c => ∑ i, w i * c i) '' S) := by
    refine ⟨0,?_⟩
    rintro _ ⟨c,hc,rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw _) (hs0 _ hc _)
  apply le_csInf (ht.image _)
  rintro _ ⟨t,hT,rfl⟩
  change (2/3:ℝ) * L ≤ ∑ i,w i*t i
  by_contra! hgap
  let δ := (2/3:ℝ)*L - ∑ i,w i*t i
  have hδ : 0 < δ := sub_pos.mpr hgap
  obtain ⟨m,hm⟩ := exists_nat_gt (4*(Fintype.card E:ℝ)/δ)
  let a (i : E) := ⌈(m:ℝ)*w i⌉₊ + 1
  have ap (i : E) : 0 < a i := Nat.zero_lt_succ _
  have low (i : E) : (m:ℝ)*w i ≤ (a i:ℝ) := by
    dsimp [a]; push_cast; linarith [Nat.le_ceil ((m:ℝ)*w i)]
  have high (i : E) : (a i:ℝ) ≤ (m:ℝ)*w i+2 := by
    dsimp [a]; push_cast
    linarith [Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg m) (hw i))]
  have ll : (m:ℝ)*L ≤ sInf ((fun c => ∑ i,(a i:ℝ)*c i) '' S) := by
    apply le_csInf (hs.image _)
    rintro _ ⟨c,hc,rfl⟩
    have hL : L ≤ ∑ i,w i*c i := csInf_le bl ⟨c,hc,rfl⟩
    apply (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg m)).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (low i) (hs0 c hc i)
  have bt : BddBelow ((fun c => ∑ i,(a i:ℝ)*c i) '' T) := by
    refine ⟨0,?_⟩
    rintro _ ⟨c,hc,rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (ht0 _ hc _).1
  have tt : sInf ((fun c => ∑ i,(a i:ℝ)*c i) '' T) ≤ ∑ i,(a i:ℝ)*t i :=
    csInf_le bt ⟨t,hT,rfl⟩
  have ru : ∑ i,(a i:ℝ)*t i ≤ (m:ℝ)*(∑ i,w i*t i)+4*(Fintype.card E:ℝ) := by
    calc
      _ ≤ ∑ i, ((m:ℝ)*(w i*t i)+4) := by
        apply Finset.sum_le_sum
        intro i _
        have h := mul_le_mul_of_nonneg_right (high i) (ht0 t hT i).1
        linarith only [h,(ht0 t hT i).2]
      _ = _ := by simp [Finset.sum_add_distrib,←Finset.mul_sum]; ring
  have testr := test a ap
  have contra := (div_lt_iff₀ hδ).mp hm
  dsimp only [δ] at contra
  nlinarith only [contra,ru,tt,testr,ll]

/-- A tableau's own row tabloid has coefficient one in its polytabloid. -/
private theorem has_trial {n : ℕ} {s : Rows n} (hs : isPartition s) :
    ∃ x ∈ specht s, x ≠ 0 := by
  classical
  have bound (i : Fin n) : s i ≤ n := hs.2 ▸ Finset.single_le_sum (f := s)
    (fun k _ => Nat.zero_le _) (Finset.mem_univ i)
  let b : Boxes s ≃ (Σ i : Fin n, Fin (s i)) :=
    { toFun := fun z => ⟨z.val.1,⟨z.val.2.val,z.property⟩⟩
      invFun := fun z => ⟨(z.1,⟨z.2.val,lt_of_lt_of_le z.2.isLt (bound _)⟩),z.2.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let T : Boxes s ≃ Fin n := b.trans (Fintype.equivFinOfCardEq
    (by simpa only [Fintype.card_sigma,Fintype.card_fin] using hs.2))
  let row := fun i : Fin n => (T.symm i).val.1
  let col := fun i : Fin n => (T.symm i).val.2
  refine ⟨polytabloid T,Submodule.subset_span ⟨T,rfl⟩,?_⟩
  have one : polytabloid T row = 1 := by
    change (∑ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun g => ∀ k,col (g k)=col k),
      if row = (fun k => row (g.symm k)) then (((Equiv.Perm.sign g : ℤˣ):ℤ):ℝ) else 0) = 1
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · have h : row = (fun k => row ((1 : Equiv.Perm (Fin n)).symm k)) := by funext k; rfl
      rw [if_pos h]; simp
    · intro g hg hg1
      apply if_neg
      intro hr
      apply hg1
      apply Equiv.ext
      intro k
      change g k=k
      apply T.symm.injective
      apply Subtype.ext
      apply Prod.ext
      · simpa only [g.symm_apply_apply] using congrFun hr (g k)
      · exact (Finset.mem_filter.mp hg).2 k
    · simp
  intro hzero
  simp [hzero] at one

private theorem mass_pos {n : ℕ} {x : Tabloid n → ℝ} (hx : x ≠ 0) : 0 < ∑ t, (x t)^2 := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
  exact Finset.sum_pos' (fun t _=>sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

private theorem local_range {n : ℕ} (i j : Fin n) (x : Tabloid n → ℝ) :
    let Q := ∑ t, x t * (x t - x (t ∘ Equiv.swap i j))
    0 ≤ Q ∧ Q ≤ 2*∑ t, (x t)^2 := by
  classical
  let s : Equiv.Perm (Tabloid n) :=
    { toFun := fun t=>t ∘ Equiv.swap i j
      invFun := fun t=>t ∘ Equiv.swap i j
      left_inv := fun t=>by funext u; simp
      right_inv := fun t=>by funext u; simp }
  let y := fun t=>x (s t)
  have hy : ∑ t,y t^2 = ∑ t,x t^2 := Equiv.sum_comp s (fun t=>x t^2)
  have h₁ : 0 ≤ ∑ t,(x t+y t)^2 := Finset.sum_nonneg (fun t _=>sq_nonneg _)
  have h₂ : 0 ≤ ∑ t,(x t-y t)^2 := Finset.sum_nonneg (fun t _=>sq_nonneg _)
  have add (t) : (x t+y t)^2 = x t^2+y t^2+2*(x t*y t) := by ring
  have sub (t) : (x t-y t)^2 = x t^2+y t^2-2*(x t*y t) := by ring
  simp only [add,sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hy] at h₁ h₂
  change 0 ≤ ∑ t,x t*(x t-y t) ∧ (∑ t,x t*(x t-y t)) ≤ _
  simp_rw [mul_sub,←sq,Finset.sum_sub_distrib]
  constructor <;> linarith

private theorem extend_weights {n : ℕ} {σ τ : Rows n} (hs : isPartition σ) (ht : isPartition τ)
    (test : ∀ a : Fin n → Fin n → ℕ, (∀ i j, i < j → 0 < a i j) →
      (2/3:ℝ)*minEigenvalue σ (fun i j=>(a i j:ℝ)) ≤ minEigenvalue τ (fun i j=>(a i j:ℝ)))
    (w : Fin n → Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j) :
    (2/3:ℝ)*minEigenvalue σ w ≤ minEigenvalue τ w := by
  classical
  let E := Fin n × Fin n
  let Q (x : Tabloid n → ℝ) (e : E) : ℝ :=
    if e.1 < e.2 then (∑ t, x t*(x t-x (t ∘ Equiv.swap e.1 e.2))) / (∑ t,(x t)^2) else 0
  let profiles (s : Rows n) : Set (E→ℝ) := {q | ∃ x ∈ specht s, x ≠ 0 ∧ Q x = q}
  have ne {s : Rows n} (h : isPartition s) : (profiles s).Nonempty := by
    obtain ⟨x,hx,hxn⟩ := has_trial h
    exact ⟨Q x,x,hx,hxn,rfl⟩
  have box {s : Rows n} (q : E→ℝ) (h : q∈profiles s) (e : E) : 0 ≤ q e ∧ q e ≤ 2 := by
    rcases h with ⟨x,_,hxn,rfl⟩
    dsimp only [Q]
    split
    · have hm := mass_pos hxn
      have hE := local_range e.1 e.2 x
      exact ⟨div_nonneg hE.1 hm.le, (div_le_iff₀ hm).mpr hE.2⟩
    · norm_num
  have value (s : Rows n) (a : E → ℝ) :
      minEigenvalue s (fun i j=>a (i,j)) = sInf ((fun q=>∑ e,a e*q e) '' profiles s) := by
    unfold minEigenvalue
    congr 1
    have scalar (x : Tabloid n → ℝ) :
        (energy (fun i j=>a (i,j)) x)/(∑ t,x t^2) = ∑ e,a e*Q x e := by
      rw [Fintype.sum_prod_type]
      unfold energy
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_div,Finset.sum_filter]
      apply Finset.sum_congr rfl; intro j _
      dsimp only [Q]
      split <;> simp [mul_div_assoc]
    ext y
    constructor
    · rintro ⟨x,hx,hxn,rfl⟩
      exact ⟨Q x,⟨x,hx,hxn,rfl⟩,(scalar x).symm⟩
    · rintro ⟨_,⟨x,hx,hxn,rfl⟩,rfl⟩
      exact ⟨x,hx,hxn,(scalar x).symm⟩
  let w' (e : E) := if e.1<e.2 then w e.1 e.2 else 0
  have weight_eq (s : Rows n) : minEigenvalue s w = minEigenvalue s (fun i j=>w' (i,j)) := by
    unfold minEigenvalue
    have he (x : Tabloid n → ℝ) : energy w x = energy (fun i j=>w' (i,j)) x := by
      unfold energy
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j hj
      simp [w',(Finset.mem_filter.mp hj).2]
    simp only [he]
  rw [weight_eq σ,weight_eq τ,value,value]
  apply integer_rates (profiles σ) (profiles τ) (ne hs) (ne ht)
    (fun q h i=>(box q h i).1) (fun q h i=>box q h i)
  · intro a ha
    simpa only [← value] using test (fun i j=>a (i,j)) (fun i j _=>ha (i,j))
  · intro e; dsimp only [w']; split
    · exact hw _ _ (by assumption)
    · exact le_rfl

/-- A pivot edge bounds both energies when the lower shape is the
conjugate of the standard representation. Edges counted in the cap
have costs 0 at the pivot, 3 at incident edges and 4 otherwise. -/
def H1 : Prop :=
  ∀ (n : ℕ) (σ τ : Rows n), isPartition σ → isPartition τ → dominates σ τ →
    ∀ r : Fin n, τ r = 2 → (∀ k ≠ r, τ k ≤ 1) →
    ∀ w : Fin n → Fin n → ℝ, (∀ i j, i < j → 0 ≤ w i j) →
      ∃ p q : Fin n, p < q ∧
        let D := ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j *
          (if (i=p ∧ j=q) ∨ (i=q ∧ j=p) then (0:ℝ)
           else if i=p ∨ i=q ∨ j=p ∨ j=q then 3 else 4)
        2 * minEigenvalue σ w ≤ D ∧ D ≤ 3 * minEigenvalue τ w

/-- Integer rates suffice for the other shapes. Every unordered pair
has positive rate, so each tested graph has full support. -/
def H2 : Prop :=
  ∀ (n : ℕ) (σ τ : Rows n), isPartition σ → isPartition τ →
    (∃ i : Fin n, 0 < i.val ∧ 0 < σ i) → dominates σ τ →
    (∀ r : Fin n, τ r = 2 → ∃ k ≠ r, 2 ≤ τ k) →
    ∀ a : Fin n → Fin n → ℕ, (∀ i j, i < j → 0 < a i j) →
      (2/3 : ℝ) * minEigenvalue σ (fun i j => (a i j : ℝ)) ≤
        minEigenvalue τ (fun i j => (a i j : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_22151.main := by
  intro hone hother n σ τ hs ht hnon hd w hw
  by_cases hook : ∃ r : Fin n, τ r=2 ∧ ∀ k ≠ r,τ k ≤ 1
  · obtain ⟨r,hr,hthin⟩ := hook
    obtain ⟨p,q,_,h⟩ := hone n σ τ hs ht hd r hr hthin w hw
    have hσ := h.1
    have hτ := h.2
    linarith
  · have rest : ∀ r : Fin n, τ r=2 → ∃ k ≠ r, 2 ≤ τ k := by
      intro r hr; by_contra! ht
      exact hook ⟨r,hr,fun k hk=>by have := ht k hk; omega⟩
    exact extend_weights hs ht (hother n σ τ hs ht hnon hd rest) w hw
end OMA.R_arxiv_2610_22151_R1
