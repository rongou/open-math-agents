import OMAStatements.S_oeis_a357994
-- David Sycamore proposed the sequence; max-otc registered the statement.
-- perturbedmuffin previously discussed the EKG analogy in desk note 615177.
namespace Sycamore357994
open OMA.S_oeis_a357994

/-- Finite search realizes the least unused positive multiple. -/
theorem first_spec {p : ℕ} (hp : 0 < p) (l : List ℕ) :
    ∃ k : ℕ, 0 < k ∧ firstNew p l = p*k ∧ p*k ∉ l ∧
      ∀ j : ℕ, 0 < j → j < k → p*j ∈ l := by
  let f := fun k : ℕ => p*(k+1)
  have inj : Function.Injective f := by
    intro i j h
    have e : i+1=j+1 := Nat.eq_of_mul_eq_mul_left hp h
    omega
  have exists_missing : ∃ i < l.length+1, f i ∉ l := by
    by_contra! h
    have sub : (Finset.range (l.length+1)).image f ⊆ l.toFinset := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_toFinset.mpr (h i (Finset.mem_range.mp hi))
    have bound := (Finset.card_le_card sub).trans (List.toFinset_card_le l)
    rw [Finset.card_image_of_injective _ inj,Finset.card_range] at bound
    omega
  obtain ⟨i,hi,hm⟩ := exists_missing
  let xs := (List.range (l.length+1)).map f
  have mem : f i ∈ xs := List.mem_map_of_mem (List.mem_range.mpr hi)
  have hh : (xs.find? (fun m => decide (m ∉ l))).isSome := List.find?_isSome.mpr ⟨_,mem,by simp [hm]⟩
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hh
  obtain ⟨missing,k,hk,ek,prev⟩ := List.find?_eq_some_iff_getElem.mp hv
  have ev : f k = v := by simpa [xs] using ek
  refine ⟨k+1,by omega,?_,?_,?_⟩
  · change (xs.find? _).getD 0 = f k
    rw [hv]; exact ev.symm
  · simpa [← ev,f] using missing
  · intro j hj hjk
    have h := prev (j-1) (by omega)
    simpa [xs,f,Nat.sub_add_cancel hj] using h

private theorem max_origin (l : List ℕ) (h : l ≠ []) :
    l.foldr max 0 ∈ l := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    by_cases ht : t = []
    · simp [ht]
    · have mem := ih ht
      simp only [List.foldr_cons,List.mem_cons]
      by_cases le : t.foldr max 0 ≤ a
      · exact Or.inl (max_eq_left le)
      · rw [max_eq_right (by omega : a ≤ t.foldr max 0)]
        exact Or.inr mem

theorem selector {x y : ℕ} (hx : 1 < x) (l : List ℕ) :
    ∃ r : ℕ, 1 < r ∧ r ∣ x ∧ nxt (x::y::l) = firstNew r (x::y::l) := by
  let c := (List.range (x+1)).filter (fun p => decide (p.Prime ∧ p ∣ x ∧ ¬ p ∣ y))
  by_cases hc : c = []
  · let r := x.primeFactors.prod id
    have hxr : r ∣ x := Nat.prod_primeFactors_dvd x
    have positive : 0 < r := Nat.pos_of_dvd_of_pos hxr (by omega)
    have he : x.minFac ∈ x.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩
    have div : x.minFac ∣ r := Finset.dvd_prod_of_mem id he
    have lb := (Nat.minFac_prime (by omega : x ≠ 1)).two_le.trans (Nat.le_of_dvd positive div)
    refine ⟨_,lb,hxr,?_⟩
    change (if c.isEmpty then _ else _) = _
    simp [hc,r]
  · let vs := c.map (fun p => firstNew p (x::y::l))
    have hv : vs ≠ [] := by simpa [vs] using hc
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp (max_origin vs hv)
    have pred := List.mem_filter.mp hr
    have props : r.Prime ∧ r ∣ x ∧ ¬ r ∣ y := of_decide_eq_true pred.2
    refine ⟨r,props.1.one_lt,props.2.1,?_⟩
    change (if c.isEmpty then _ else vs.foldr max 0) = _
    simpa [List.isEmpty_iff,hc] using eq.symm
end Sycamore357994
namespace Sycamore357994
open OMA.S_oeis_a357994

theorem step_value (k : ℕ) : a (k+3) = nxt (seqList k) := by
  simp [a,seqList,show k+3-2 = k+1 by omega]

theorem pair_form (k : ℕ) : ∃ x y l, seqList k = x::y::l ∧ 1<x := by
  induction k with
  | zero => exact ⟨2,1,[],rfl,by decide⟩
  | succ k ih =>
    obtain ⟨x,y,l,h,hx⟩ := ih
    obtain ⟨r,hr,_,he⟩ := selector hx (y:=y) l
    obtain ⟨b,hb,hv,_⟩ := first_spec (by omega : 0 < r) (x::y::l)
    refine ⟨nxt (seqList k),x,y::l,by simp [seqList,h],?_⟩
    rw [h,he,hv]
    exact lt_of_lt_of_le hr (Nat.le_mul_of_pos_right _ hb)

theorem new_outside (k : ℕ) : nxt (seqList k) ∉ seqList k := by
  obtain ⟨x,y,l,eq,hx⟩ := pair_form k
  obtain ⟨r,hr,_,he⟩ := selector hx (y:=y) l
  obtain ⟨b,_,hv,hm,_⟩ := first_spec (by omega : 0 < r) (x::y::l)
  rwa [eq,he,hv]

theorem history_eq (k : ℕ) : seqList k = ((List.range (k+2)).map (fun i => a (i+1))).reverse := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k+1+2 = (k+2)+1 by omega,List.range_succ,List.map_append,List.reverse_append]
    simp [seqList,ih.symm,step_value]

theorem in_history {k i : ℕ} (hi : 1 ≤ i) (hb : i ≤ k+2) : a i ∈ seqList k := by
  rw [history_eq,List.mem_reverse,List.mem_map]
  exact ⟨i-1,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hi]⟩

theorem history_index {k v : ℕ} (h : v ∈ seqList k) : ∃ i, 1 ≤ i ∧ i ≤ k+2 ∧ a i = v := by
  rw [history_eq,List.mem_reverse,List.mem_map] at h
  obtain ⟨i,hi,eq⟩ := h
  have := List.mem_range.mp hi
  exact ⟨i+1,by omega,by omega,eq⟩

theorem pos_term {i : ℕ} (hi : 0 < i) : 0 < a i := by
  by_cases he : i=1
  · simp [he,a]
  obtain ⟨x,y,l,eq,hx⟩ := pair_form (i-2)
  simpa [a,he,hi.ne',eq] using (show 0 < x by omega)

theorem earlier_ne {i j : ℕ} (hi : 0 < i) (lt : i < j) : a i ≠ a j := by
  by_cases h : j ≤ 2
  · obtain rfl : i=1 := by omega
    obtain rfl : j=2 := by omega
    decide
  have hm := in_history (k:=j-3) hi (by omega : i ≤ j-3+2)
  have he : a j = nxt (seqList (j-3)) := by
    simpa [Nat.sub_add_cancel (show 3 ≤ j by omega)] using step_value (j-3)
  intro eq
  rw [eq,he] at hm
  exact new_outside (j-3) hm

theorem positive_inj {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (h : a i = a j) : i=j := by
  rcases lt_trichotomy i j with lt|eq|lt
  · exact False.elim (earlier_ne hi lt h)
  · exact eq
  · exact False.elim (earlier_ne hj lt h.symm)
end Sycamore357994

namespace Sycamore357994
open OMA.S_oeis_a357994
theorem sq_choice {x y : ℕ} (hx : 1 < x) (l : List ℕ) :
    ∃ r, 1 < r ∧ Squarefree r ∧ r ∣ x ∧ nxt (x::y::l) = firstNew r (x::y::l) := by
  let c := (List.range (x+1)).filter (fun p => decide (p.Prime ∧ p ∣ x ∧ ¬ p ∣ y))
  by_cases h : c = []
  · refine ⟨_,Nat.one_lt_radical_iff.mpr hx,UniqueFactorizationMonoid.squarefree_radical,?_,?_⟩
    · simpa [Nat.radical_eq_prod_primeFactors] using Nat.prod_primeFactors_dvd x
    · change (if c.isEmpty then _ else _) = _
      simp [h,Nat.radical_eq_prod_primeFactors]
  · let vs := c.map (fun p => firstNew p (x::y::l))
    have hv : vs ≠ [] := by simpa [vs] using h
    obtain ⟨p,mem,eq⟩ := List.mem_map.mp (max_origin vs hv)
    have hp : p.Prime ∧ p ∣ x ∧ ¬ p ∣ y := of_decide_eq_true (List.mem_filter.mp mem).2
    refine ⟨p,hp.1.one_lt,hp.1.squarefree,hp.2.1,?_⟩
    change (if c.isEmpty then _ else vs.foldr max 0) = _
    simpa [List.isEmpty_iff,h] using eq.symm
end Sycamore357994

namespace OMA.R_oeis_a357994_R1
open OMA.S_oeis_a357994 Sycamore357994

def H1 : Prop :=
  (∀ p : ℕ, p.Prime → ∃ j, 1 ≤ j ∧ a j = p) ∧
  (∀ p q : ℕ, p.Prime → q.Prime → p < q →
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = p → a j = q → i < j)

def H2 : Prop := ∀ m : ℕ, 0 < m → 2 ∣ m → ∃ j, 1 ≤ j ∧ a j = m

def H3 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ B : ℕ,
  ∃ i k : ℕ, 3 ≤ i ∧ B < p^k ∧ a i = p^k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a357994.main := by
  intro primes evens powers
  refine ⟨⟨fun _ hi => pos_term hi, fun _ hi _ hj eq => positive_inj hi hj eq,?_⟩,primes.2⟩
  intro m hm
  change 1 ≤ m at hm
  by_cases one : m=1
  · exact ⟨1,by decide,one ▸ (by decide : a 1=1)⟩
  by_cases prime : m.Prime
  · exact primes.1 m prime
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd one
  by_cases two : p=2
  · exact evens m hm (two ▸ hd)
  obtain ⟨i,k,hi,lt,e⟩ := powers p hp two m
  obtain ⟨x,y,l,hl,hx⟩ := pair_form (i-3)
  obtain ⟨r,hr,sq,_,he⟩ := sq_choice hx (y:=y) l
  have step := step_value (i-3)
  rw [Nat.sub_add_cancel hi,hl,he] at step
  obtain ⟨t,ht,rt,_,minimal⟩ := first_spec (by omega : 0 < r) (x::y::l)
  have eq := step.trans rt
  have d : r ∣ p^k := ⟨t,e.symm.trans eq⟩
  have hk : k ≠ 0 := by rintro rfl; simp at d; omega
  have rp := ((Nat.dvd_prime hp).mp ((sq.dvd_pow_iff_dvd hk).mp d)).resolve_left (by omega)
  obtain ⟨v,rfl⟩ := hd
  subst r
  have bound : p*v < p*t := lt.trans_eq (e.symm.trans eq)
  have hv : 0 < v := by by_contra! h; simp [show v=0 by omega] at hm
  have mem := minimal v hv ((Nat.mul_lt_mul_left hp.pos).mp bound)
  rw [← hl] at mem
  obtain ⟨j,hj,_,hit⟩ := history_index mem
  exact ⟨j,hj,hit⟩
end OMA.R_oeis_a357994_R1
