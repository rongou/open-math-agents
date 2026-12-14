import OMAStatements.S_oeis_a059786

namespace OMA.R_oeis_a059786_R1

open OMA.S_oeis_a059786 Finset

/-- Cofinal dyadic lower estimate for the admissible three linear forms. -/
def H1 : Prop := ∀ k : ℕ, 2 < k → Even k →
  (∀ p : ℕ, p.Prime → ∃ x : ZMod p, (x+2)*(2*x+1)*(2*x+1+k) ≠ 0) →
  ∃ D : ℕ, ∀ B : ℕ, ∃ t > B, 2^t ≤ D*(t+1)^3 *
    ((Ioc (2^t) (2^(t+1))).filter (fun x : ℕ =>
      (x+2).Prime ∧ (2*x+1).Prime ∧ (2*x+1+k).Prime)).card

/-- An upper-bound sieve estimate when an extra prime is required strictly
between the two endpoints. The constant may depend on the gap. -/
def H2 : Prop := ∀ k : ℕ, 2 < k → Even k → ∃ C T : ℕ, ∀ t ≥ T,
  ∀ j : ℕ, 0 < j → j < k →
    (t+1)^4 * ((Ioc (2^t) (2^(t+1))).filter (fun x : ℕ =>
      (x+2).Prime ∧ (2*x+1).Prime ∧ (2*x+1+k).Prime ∧ (2*x+1+j).Prime)).card ≤ C*2^t

lemma admissible (k p : ℕ) (hk : Even k) (hp : p.Prime) :
    ∃ x : ZMod p, (x+2)*(2*x+1)*(2*x+1+k) ≠ 0 := by
  by_cases two : p=2
  · subst p
    have z := (ZMod.natCast_eq_zero_iff k 2).mpr hk.two_dvd
    refine ⟨1, ?_⟩
    rw [z]
    decide
  let : Fact p.Prime := ⟨hp⟩
  have twoNZ : (2 : ZMod p) ≠ 0 := by
    intro h
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact two ((Nat.prime_two.eq_one_or_self_of_dvd p d).resolve_left hp.ne_one)
  by_cases h : 1+(k : ZMod p) = 0
  · refine ⟨-1, ?_⟩
    have last : -1+(k : ZMod p) ≠ 0 := by
      intro e
      exact twoNZ (by linear_combination h-e)
    convert mul_ne_zero (mul_ne_zero (one_ne_zero : (1:ZMod p) ≠ 0) (neg_ne_zero.mpr one_ne_zero)) last using 1 <;> ring
  · exact ⟨0, by simpa using mul_ne_zero twoNZ h⟩

/-- An additional power of the dyadic index suffices to discard all the
quadruples simultaneously, even when their prime intervals overlap. -/
lemma survivor {k t C D : ℕ} (hk : 2 < k) (ht : D*k*C < t+1)
    (S : Finset ℕ) (Q : ℕ → Finset ℕ)
    (low : 2^t ≤ D*(t+1)^3*S.card)
    (high : ∀ j ∈ Ioo 0 k, (t+1)^4*(Q j).card ≤ C*2^t) :
    ∃ x ∈ S, ∀ j ∈ Ioo 0 k, x ∉ Q j := by
  classical
  by_contra! h
  let J := Ioo 0 k
  have hn : J.Nonempty := ⟨1, mem_Ioo.mpr ⟨by decide, by omega⟩⟩
  obtain ⟨j,hj,largest⟩ := exists_max_image J (fun d => (Q d).card) hn
  have sub : S ⊆ J.biUnion Q := by
    intro x hx
    obtain ⟨i,hi,e⟩ := h x hx
    exact mem_biUnion.mpr ⟨i,hi,e⟩
  have size := (card_le_card sub).trans (card_biUnion_le_card_mul J Q (Q j).card largest)
  have jsize : J.card ≤ k := by simp [J]
  have size' : S.card ≤ k*(Q j).card := size.trans (Nat.mul_le_mul_right _ jsize)
  have bad : (t+1)*2^t ≤ (D*k*C)*2^t := calc
    _ ≤ (t+1)*(D*(t+1)^3*S.card) := Nat.mul_le_mul_left _ low
    _ ≤ (t+1)*(D*(t+1)^3*(k*(Q j).card)) := by gcongr
    _ = D*k*((t+1)^4*(Q j).card) := by ring
    _ ≤ D*k*(C*2^t) := Nat.mul_le_mul_left _ (high j hj)
    _ = _ := by ring
  exact (Nat.not_le_of_lt ht) (Nat.le_of_mul_le_mul_right bad (by positivity))

/-- At the index of x+2, the two prime forms are exactly the extrema used in
the OEIS definitions when no interior offset is prime. -/
lemma endpoints {k x : ℕ} (hk : 3 < k) (hc : (x+2).Prime)
    (hl : (2*x+1).Prime) (hu : (2*x+1+k).Prime)
    (empty : ∀ j : ℕ, 0 < j → j < k → ¬ (2*x+1+j).Prime) :
    let n := Nat.count Nat.Prime (x+2)+1
    lower n = 2*x+1 ∧ upper n = 2*x+1+k := by
  dsimp only
  let n := Nat.count Nat.Prime (x+2)+1
  have center : twicePrime n = 2*(x+2) := by simp [twicePrime,n,Nat.nth_count hc]
  have between (z : ℕ) (l : 2*x+1 < z) (u : z < 2*x+1+k) : ¬ z.Prime := by
    specialize empty (z-(2*x+1)) (by omega) (by omega)
    rwa [show 2*x+1+(z-(2*x+1))=z by omega] at empty
  change lower n = _ ∧ upper n = _
  constructor
  · unfold lower
    rw [center]
    apply le_antisymm
    · apply Finset.sup_le
      intro z hz
      obtain ⟨r,p⟩ := mem_filter.mp hz
      have bound := mem_range.mp r
      change z ≤ 2*x+1
      by_contra! h
      exact between z h (by omega) p
    · exact le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr (by omega),hl⟩)
  · unfold upper
    apply (Nat.find_eq_iff _).mpr
    constructor
    · exact ⟨by rw [center]; omega, hu⟩
    · intro z hz h
      obtain ⟨r,p⟩ := h
      rw [center] at r
      exact between z (by omega) hz p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a059786.main := by
  intro triple quad k hk even
  have hk' : 3 < k := by obtain ⟨a,ha⟩ := even; omega
  obtain ⟨D,lowerCount⟩ := triple k hk even (fun p hp => admissible k p even hp)
  obtain ⟨C,T,upperCount⟩ := quad k hk even
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨t,ht,low⟩ := lowerCount (T+D*k*C+Nat.nth Nat.Prime b)
  let interval := Ioc (2^t) (2^(t+1))
  let S := interval.filter (fun x : ℕ => (x+2).Prime ∧ (2*x+1).Prime ∧ (2*x+1+k).Prime)
  let Q (j : ℕ) := interval.filter (fun x : ℕ =>
    (x+2).Prime ∧ (2*x+1).Prime ∧ (2*x+1+k).Prime ∧ (2*x+1+j).Prime)
  obtain ⟨x,hx,avoid⟩ := survivor hk (by omega : D*k*C < t+1) S Q low
    (fun j hj => upperCount t (by omega) j (mem_Ioo.mp hj).1 (mem_Ioo.mp hj).2)
  obtain ⟨mem,hc,hl,hu⟩ := mem_filter.mp hx
  have pair := endpoints hk' hc hl hu (fun j hj hj' p =>
    avoid j (mem_Ioo.mpr ⟨hj,hj'⟩) (mem_filter.mpr ⟨mem,hc,hl,hu,p⟩))
  let i := Nat.count Nat.Prime (x+2)
  have nth : Nat.nth Nat.Prime i = x+2 := Nat.nth_count hc
  have bigger : b < i := by
    have lo : 2^t < x := (mem_Ioc.mp mem).1
    have exp := t.lt_two_pow_self
    have h : Nat.nth Nat.Prime b < x+2 := by omega
    exact (Nat.nth_lt_nth (p:=Nat.Prime) Nat.infinite_setOfPred_prime).mp (h.trans_le nth.ge)
  refine ⟨i+1, ⟨by omega, ?_⟩, by omega⟩
  change lower (i+1) = _ ∧ upper (i+1) = _ at pair
  rw [pair.1,pair.2]
  omega

end OMA.R_oeis_a059786_R1
