import OMAReductions.R_OeisA80101_conjecture_R1

/-!
# Prime-square windows and higher powers for the tail of A080101

A prime-free interval containing three composite prime powers contains three
consecutive members of that sparse sequence. If a member has exponent at least
three, the mixed-window test applies. Otherwise the three are squares of
primes, and the outer squares bound a window of three consecutive prime bases.
Both separator tests concern the same tail as the original statement.
-/
namespace OMA.R_OeisA80101_conjecture_R1_H2_R1

/-- Test the outer squares of each three consecutive primes. -/
def H1 : Prop :=
  let P := Nat.nth Nat.Prime
  ∀ j, P 100000 < (P j)^2 → ∃ t : ℕ, t.Prime ∧ (P j)^2 < t ∧ t < (P (j+2))^2

/-- Test only the consecutive composite-prime-power triples having an exponent of at least three. -/
def H2 : Prop :=
  let C := Nat.nth (fun x : ℕ => IsPrimePow x ∧ ¬x.Prime)
  let higher := fun x : ℕ => ∃ p k : ℕ, p.Prime ∧ 3 ≤ k ∧ p^k = x
  ∀ j, Nat.nth Nat.Prime 100000 < C j →
    (higher (C j) ∨ higher (C (j+1)) ∨ higher (C (j+2))) →
    ∃ t : ℕ, t.Prime ∧ C j < t ∧ t < C (j+2)

theorem main : H1 → H2 → OMA.R_OeisA80101_conjecture_R1.H2 := by
  intro squares mixed n hn
  let primeAt := Nat.nth Nat.Prime
  let CompositePrimePower := fun x : ℕ => IsPrimePow x ∧ ¬x.Prime
  let compositePowerAt := Nat.nth CompositePrimePower
  let HasHigherExponent := fun x : ℕ => ∃ p k : ℕ, p.Prime ∧ 3 ≤ k ∧ p^k = x
  have sq : ∀ j, primeAt 100000 < (primeAt j)^2 →
      ∃ t : ℕ, t.Prime ∧ (primeAt j)^2 < t ∧ t < (primeAt (j+2))^2 := squares
  have mix : ∀ j, primeAt 100000 < compositePowerAt j →
      (HasHigherExponent (compositePowerAt j) ∨ HasHigherExponent (compositePowerAt (j+1))
        ∨ HasHigherExponent (compositePowerAt (j+2))) →
      ∃ t : ℕ, t.Prime ∧ compositePowerAt j < t ∧ t < compositePowerAt (j+2) := mixed
  have infProper : (Set.ofPred CompositePrimePower).Infinite := by
    let f : ℕ → ℕ := fun k => 2^(k+2)
    have inj : Function.Injective f := by
      intro i j h
      have := Nat.pow_right_injective (by decide : 2 ≤ 2) h
      omega
    apply (Set.infinite_range_of_injective inj).mono
    rintro n ⟨k,rfl⟩
    exact ⟨(isPrimePow_nat_iff _).mpr ⟨2,k+2,Nat.prime_two,by omega,rfl⟩,
      Nat.Prime.not_prime_pow (by omega : 2 ≤ k+2)⟩
  have square_of_not_high {x : ℕ} (hx : CompositePrimePower x) (hn : ¬HasHigherExponent x) :
      ∃ p : ℕ, Nat.Prime p ∧ p^2 = x := by
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hx.1
    have h3 : ¬3 ≤ k := fun h => hn ⟨p,k,hp,h,rfl⟩
    have h1 : k ≠ 1 := by rintro rfl; exact hx.2 (by simpa using hp)
    exact ⟨p,hp,by rw [show k = 2 by omega]⟩
  have separate {x y z : ℕ} (hx : CompositePrimePower x)
      (hy : CompositePrimePower y) (hz : CompositePrimePower z) (hxy : x < y) (hyz : y < z)
      (cut : primeAt 100000 < x) : ∃ t : ℕ, t.Prime ∧ x < t ∧ t < z := by
    obtain ⟨a,rfl⟩ := Nat.subset_range_nth (p := CompositePrimePower) hx
    obtain ⟨b,rfl⟩ := Nat.subset_range_nth (p := CompositePrimePower) hy
    obtain ⟨c,rfl⟩ := Nat.subset_range_nth (p := CompositePrimePower) hz
    have hab := (Nat.nth_lt_nth infProper).mp hxy
    have hbc := (Nat.nth_lt_nth infProper).mp hyz
    have hend := (Nat.nth_monotone infProper) (show a+2 ≤ c by omega)
    suffices gap : ∃ t : ℕ, t.Prime ∧ compositePowerAt a < t ∧ t < compositePowerAt (a+2) by
      exact gap.imp fun t h => ⟨h.1,h.2.1,h.2.2.trans_le hend⟩
    by_cases h : HasHigherExponent (compositePowerAt a) ∨ HasHigherExponent (compositePowerAt (a+1)) ∨ HasHigherExponent (compositePowerAt (a+2))
    · exact mix a cut h
    push Not at h
    obtain ⟨p,hp,ep⟩ := square_of_not_high hx h.1
    obtain ⟨q,hq,eq'⟩ := square_of_not_high (Nat.nth_mem_of_infinite infProper (a+1)) h.2.1
    obtain ⟨r,hr,er⟩ := square_of_not_high (Nat.nth_mem_of_infinite infProper (a+2)) h.2.2
    have hpq : p < q := by
      by_contra! e
      have le := Nat.pow_le_pow_left e 2
      rw [ep,eq'] at le
      exact ((Nat.nth_strictMono infProper) (by omega : a < a+1)).not_ge le
    have hqr : q < r := by
      by_contra! e
      have le := Nat.pow_le_pow_left e 2
      rw [eq',er] at le
      exact ((Nat.nth_strictMono infProper) (by omega : a+1 < a+2)).not_ge le
    obtain ⟨i,rfl⟩ := Nat.subset_range_nth (p := Nat.Prime) hp
    obtain ⟨j,rfl⟩ := Nat.subset_range_nth (p := Nat.Prime) hq
    obtain ⟨k,rfl⟩ := Nat.subset_range_nth (p := Nat.Prime) hr
    have hij := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hpq
    have hjk := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hqr
    obtain ⟨t,ht,lo,hi⟩ := sq i (ep.symm ▸ cut)
    refine ⟨t,ht,lt_of_eq_of_lt ep.symm lo,?_⟩
    exact lt_of_lt_of_eq (hi.trans_le (Nat.pow_le_pow_left
      ((Nat.nth_monotone Nat.infinite_setOfPred_prime) (show i+2 ≤ k by omega)) 2)) er
  have sorted_three {s : Finset ℕ} (h : 2 < s.card) :
      ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, x < y ∧ y < z := by
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
    rcases lt_or_gt_of_ne hab with h|h <;> rcases lt_or_gt_of_ne hac with g|g <;>
      rcases lt_or_gt_of_ne hbc with f|f <;> first
      | exact ⟨a,ha,b,hb,c,hc,by omega,by omega⟩
      | exact ⟨a,ha,c,hc,b,hb,by omega,by omega⟩
      | exact ⟨b,hb,a,ha,c,hc,by omega,by omega⟩
      | exact ⟨b,hb,c,hc,a,ha,by omega,by omega⟩
      | exact ⟨c,hc,a,ha,b,hb,by omega,by omega⟩
      | exact ⟨c,hc,b,hb,a,ha,by omega,by omega⟩
  have card_bound {i : ℕ} (cut : 100000 ≤ i) :
      ((Finset.Ioo (primeAt i) (primeAt (i+1))).filter IsPrimePow).card ≤ 2 := by
    by_contra! h
    obtain ⟨x,hx,y,hy,z,hz,hxy,hyz⟩ := sorted_three h
    have prep : ∀ u ∈ (Finset.Ioo (primeAt i) (primeAt (i+1))).filter IsPrimePow,
        CompositePrimePower u ∧ primeAt i < u ∧ u < primeAt (i+1) := by
      intro u hu
      obtain ⟨hg,hw⟩ := Finset.mem_filter.mp hu
      obtain ⟨lo,hi⟩ := Finset.mem_Ioo.mp hg
      exact ⟨⟨hw,fun prime => lo.not_ge (Nat.le_nth_of_lt_nth_succ hi prime)⟩,lo,hi⟩
    obtain ⟨xp,xlo,_⟩ := prep _ hx
    obtain ⟨zp,_,zhi⟩ := prep _ hz
    obtain ⟨t,ht,lo,hi⟩ := separate xp (prep _ hy).1 zp hxy hyz
      (((Nat.nth_monotone Nat.infinite_setOfPred_prime) cut).trans_lt xlo)
    exact (xlo.trans lo).not_ge (Nat.le_nth_of_lt_nth_succ (hi.trans zhi) ht)
  cases n with
  | zero => omega
  | succ i =>
    simp only [OeisA80101.a, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
    exact card_bound (i := i) (by omega)

end OMA.R_OeisA80101_conjecture_R1_H2_R1
