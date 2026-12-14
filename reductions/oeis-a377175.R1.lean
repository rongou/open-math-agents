import OMAStatements.S_oeis_a377175

/-!
# Finite splitting densities and a middle range for the Artin sieve at -5/2

The factor at two is periodic modulo 40. At odd primes the sieve tests equal
powers of -5 and 2. For exponent k below the fourth root of the number of
primes, all exceptional primes divide the nonzero product of |(-5)^k-2^k|.
The remaining tail has both a large prime index divisor and a large exponent.
-/

-- Credit: @William7743
open Filter
namespace OMA.R_oeis_a377175_R1

private theorem multipliable_artin_factors :
    Multipliable (fun q : Nat.Primes ↦ (1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)))) := by
  have majorant : Summable (fun q : Nat.Primes ↦ 2 * (((q : ℕ) : ℝ) ^ 2)⁻¹) :=
    (((Real.summable_nat_pow_inv (p := 2)).mpr (by decide)).mul_left (2 : ℝ)).subtype Nat.Prime
  have h : Summable (fun q : Nat.Primes ↦ 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))) := by
    refine Summable.of_nonneg_of_le ?_ ?_ majorant
    · intro q
      have hq : (2 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.property.two_le
      exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    · intro q
      let x : ℝ := (q : ℕ)
      have hx : 2 ≤ x := by
        dsimp [x]
        exact_mod_cast q.property.two_le
      have hxpos : 0 < x := by linarith
      change 1 / (x * (x - 1)) ≤ 2 * (x ^ 2)⁻¹
      calc
        1 / (x * (x - 1)) ≤ 1 / (x ^ 2 / 2) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          nlinarith [mul_nonneg (sub_nonneg.mpr hx) (le_of_lt hxpos)]
        _ = 2 * (x ^ 2)⁻¹ := by field_simp
  simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable h.neg

/-- The finite Artin Euler products converge to the constant in the statement. -/
theorem tendsto_partialEuler :
    Tendsto (fun B : ℕ ↦ ∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime,
      (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))) atTop (nhds S_oeis_a377175.artin) := by
  let cut (B : ℕ) : Finset Nat.Primes := (Finset.range (B + 1)).subtype Nat.Prime
  have hcut : Tendsto cut atTop atTop := by
    apply tendsto_atTop.mpr
    intro s
    filter_upwards [eventually_ge_atTop (s.sup (fun p : Nat.Primes ↦ (p : ℕ)))] with B hB
    intro p hp
    apply Finset.mem_subtype.mpr
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Finset.le_sup hp) hB))
  have hprod := multipliable_artin_factors.hasProd
  change Tendsto (fun s : Finset Nat.Primes ↦
    ∏ q ∈ s, (1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)))) atTop (nhds S_oeis_a377175.artin) at hprod
  have h := hprod.comp hcut
  convert h using 1
  funext B

  let e : Nat.Primes ↪ ℕ := ⟨Subtype.val, Nat.Primes.coe_nat_injective⟩
  have he : (cut B).map e = (Finset.range (B + 1)).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Finset.mem_subtype.mp hp, p.property⟩
    · rintro ⟨hq, hp⟩
      exact ⟨⟨q, hp⟩, Finset.mem_subtype.mpr hq, rfl⟩
  rw [← he, Finset.prod_map]
  rfl

theorem tendsto_sieveRatio_of_joint_limits
    (base : ℕ → Prop) (Bad : ℕ → ℕ → Prop) (a : ℕ → ℝ) (U : Finset ℕ)
    (h : ∀ T ⊆ U, Tendsto
      (fun N => ({p : ℕ | p ≤ N ∧ base p ∧ ∀ q ∈ T, Bad q p}.ncard : ℝ) /
        (Nat.primeCounting N : ℝ))
      atTop (nhds (∏ q ∈ T, a q))) :
    Tendsto
      (fun N => ({p : ℕ | p ≤ N ∧ base p ∧ ∀ q ∈ U, ¬ Bad q p}.ncard : ℝ) /
        (Nat.primeCounting N : ℝ))
      atTop (nhds (∏ q ∈ U, (1 - a q))) := by
  classical
  let sieveSet (N : ℕ) (T S : Finset ℕ) : Set ℕ :=
    {p | p ≤ N ∧ base p ∧ (∀ q ∈ T, Bad q p) ∧ (∀ q ∈ S, ¬ Bad q p)}
  let sieveRatio (N : ℕ) (T S : Finset ℕ) : ℝ :=
    ((sieveSet N T S).ncard : ℝ) / (Nat.primeCounting N : ℝ)
  have sieveRatio_insert (N q : ℕ) (T S : Finset ℕ) :
      sieveRatio N T (insert q S) =
        sieveRatio N T S - sieveRatio N (insert q T) S := by
    have hfinite (U V : Finset ℕ) : (sieveSet N U V).Finite :=
      (Set.finite_Iic N).subset (fun _ hp => hp.1)
    have hunion : sieveSet N T (insert q S) ∪
        sieveSet N (insert q T) S = sieveSet N T S := by
      ext p
      simp only [sieveSet, Set.mem_union, Set.mem_ofPred_eq, Finset.forall_mem_insert]
      tauto
    have hdisj : Disjoint (sieveSet N T (insert q S))
        (sieveSet N (insert q T) S) := by
      rw [Set.disjoint_left]
      intro p hp hq
      exact hp.2.2.2 q (Finset.mem_insert_self q S)
        (hq.2.2.1 q (Finset.mem_insert_self q T))
    have hcard := Set.ncard_union_eq hdisj (hfinite T (insert q S))
      (hfinite (insert q T) S)
    rw [hunion] at hcard
    have hcardReal : ((sieveSet N T S).ncard : ℝ) =
        ((sieveSet N T (insert q S)).ncard : ℝ) +
          ((sieveSet N (insert q T) S).ncard : ℝ) := by
      exact_mod_cast hcard
    simp only [sieveRatio, hcardReal, add_div, add_sub_cancel_right]
  have aux (S : Finset ℕ) : S ⊆ U → ∀ T : Finset ℕ, T ⊆ U → Disjoint S T →
      Tendsto (fun N => sieveRatio N T S) atTop
        (nhds ((∏ q ∈ T, a q) * (∏ q ∈ S, (1 - a q)))) := by
    induction S using Finset.induction_on with
    | empty =>
      intro _ T hTU _
      simpa [sieveRatio, sieveSet] using h T hTU
    | @insert q S hqS ih =>
      intro hSU T hTU hST
      have hqU : q ∈ U := hSU (Finset.mem_insert_self q S)
      have hqT : q ∉ T := fun hqT =>
        Finset.disjoint_left.mp hST (Finset.mem_insert_self q S) hqT
      have hS : S ⊆ U := fun _ hp => hSU (Finset.mem_insert_of_mem hp)
      have hTi : insert q T ⊆ U := by
        simp [Finset.insert_subset_iff, hqU, hTU]
      have hST' : Disjoint S T := by
        exact Finset.disjoint_left.mpr fun _ hp hpT =>
          Finset.disjoint_left.mp hST (Finset.mem_insert_of_mem hp) hpT
      have hSTi : Disjoint S (insert q T) := by
        rw [Finset.disjoint_left]
        intro p hp hpT
        rcases Finset.mem_insert.mp hpT with rfl | hpT
        · exact hqS hp
        · exact Finset.disjoint_left.mp hST' hp hpT
      have hlim := (ih hS T hTU hST').sub (ih hS (insert q T) hTi hSTi)
      simp only [Finset.prod_insert hqS, Finset.prod_insert hqT] at hlim ⊢
      have heq : (∏ p ∈ T, a p) * (∏ p ∈ S, (1 - a p)) -
          a q * (∏ p ∈ T, a p) * (∏ p ∈ S, (1 - a p)) =
          (∏ p ∈ T, a p) * ((1 - a q) * (∏ p ∈ S, (1 - a p))) := by ring
      rw [heq] at hlim
      simpa only [sieveRatio_insert] using hlim
  simpa [sieveRatio, sieveSet] using
    aux U Finset.Subset.rfl ∅ (Finset.empty_subset U) (by simp)

theorem tendsto_of_approximation_with_eventual_error (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (e : ℕ → ℕ → ℝ)
    (d : ℕ → ℝ) (A : ℝ)
    (h_lower : ∀ B N, f N ≤ g B N)
    (h_upper : ∀ B N, g B N ≤ f N + e B N)
    (h_g : ∀ B, Tendsto (g B) atTop (nhds (d B)))
    (h_d : Tendsto d atTop (nhds A))
    (h_tail : ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ N in atTop, e B N ≤ ε) :
    Tendsto f atTop (nhds A) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h_third : 0 < ε / 3 := by linarith
  have hd_close := Metric.tendsto_nhds.mp h_d (ε / 3) h_third
  have h_joint : ∀ᶠ B in atTop,
      dist (d B) A < ε / 3 ∧ ∀ᶠ N in atTop, e B N ≤ ε / 3 :=
    hd_close.and (h_tail (ε / 3) h_third)
  obtain ⟨B, hdB, heB⟩ := h_joint.exists
  have hg_close := Metric.tendsto_nhds.mp (h_g B) (ε / 3) h_third
  filter_upwards [hg_close, heB] with N hgN heN
  rw [Real.dist_eq, abs_lt] at hdB hgN ⊢
  constructor
  · linarith [hdB.1, hgN.1, h_upper B N]
  · linarith [hdB.2, hgN.2, h_lower B N]

/-- Local factorization of the primitive-root predicate, including the character at two. -/
def H1 : Prop :=
  let admissible (r : ℕ) := r = 3 ∨ r = 17 ∨ r = 21 ∨ r = 27 ∨ r = 29 ∨ r = 31 ∨ r = 33 ∨ r = 39
  let bad (q p : ℕ) : Prop := if q = 2 then ¬ admissible (p % 40)
    else q ∣ p-1 ∧ (-5 : ZMod p)^((p-1)/q) = 2^((p-1)/q)
  ∀ p, S_oeis_a377175.T p ↔ (p.Prime ∧ p ≠ 2 ∧ p ≠ 5) ∧ ∀ q : ℕ, q.Prime → ¬ bad q p

/-- The primes admitting a power equality at a short exponent have density zero. -/
def H2 : Prop := Tendsto (fun N : ℕ =>
    (({p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ k : ℕ, 0 < k ∧ k ≤ (Nat.primeCounting N).sqrt.sqrt ∧
      (-5 : ZMod p)^k = 2^k}.ncard : ℝ) / (Nat.primeCounting N : ℝ))) atTop (nhds 0)

/-- Joint splitting densities over any fixed finite set of prime index divisors. -/
def H3 : Prop :=
  let admissible (r : ℕ) := r = 3 ∨ r = 17 ∨ r = 21 ∨ r = 27 ∨ r = 29 ∨ r = 31 ∨ r = 33 ∨ r = 39
  let bad (q p : ℕ) : Prop := if q = 2 then ¬ admissible (p % 40)
    else q ∣ p-1 ∧ (-5 : ZMod p)^((p-1)/q) = 2^((p-1)/q)
  ∀ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) →
    Tendsto (fun N : ℕ => ({p : ℕ | p ≤ N ∧ (p.Prime ∧ p ≠ 2 ∧ p ≠ 5) ∧
      ∀ q ∈ S, bad q p}.ncard : ℝ) / (Nat.primeCounting N : ℝ)) atTop
      (nhds (∏ q ∈ S, (1 / ((q:ℝ)*((q:ℝ)-1)))))

/-- The middle range, with both the prime divisor and complementary exponent large. -/
def H4 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
  ({p : ℕ | p ≤ N ∧ (p.Prime ∧ p ≠ 2 ∧ p ≠ 5) ∧ ∃ q : ℕ, q.Prime ∧ B < q ∧
    (q ∣ p-1 ∧ (-5 : ZMod p)^((p-1)/q) = 2^((p-1)/q)) ∧
    (Nat.primeCounting N).sqrt.sqrt < (p-1)/q}.ncard : ℝ) / (Nat.primeCounting N : ℝ) ≤ ε

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a377175.main := by
  intro hloc hshort hfinite hmid
  classical
  let base (p : ℕ) : Prop := p.Prime ∧ p ≠ 2 ∧ p ≠ 5

  let admissible (r : ℕ) : Prop :=
    r = 3 ∨ r = 17 ∨ r = 21 ∨ r = 27 ∨ r = 29 ∨ r = 31 ∨ r = 33 ∨ r = 39

  let bad (q p : ℕ) : Prop :=
    if q = 2 then ¬ admissible (p % 40)
    else q ∣ p-1 ∧ (-5 : ZMod p)^((p-1)/q) = 2^((p-1)/q)

  let cut (B : ℕ) := (Finset.range (B+1)).filter Nat.Prime

  let sifted (B p : ℕ) : Prop := base p ∧ ∀ q ∈ cut B, ¬ bad q p

  let tail (B p : ℕ) : Prop := base p ∧ ∃ q : ℕ, q.Prime ∧ B < q ∧ bad q p

  let sample (P : ℕ → Prop) (N : ℕ) : Set ℕ := {p | p ≤ N ∧ P p}

  let ratio (P : ℕ → Prop) (N : ℕ) : ℝ :=
    ((sample P N).ncard : ℝ) / (Nat.primeCounting N : ℝ)
  have sample_finite (P : ℕ → Prop) (N : ℕ) : (sample P N).Finite :=
    (Set.finite_Iic N).subset (fun _ h => h.1)
  change ∀ p, S_oeis_a377175.T p ↔ base p ∧ ∀ q : ℕ, q.Prime → ¬ bad q p at hloc
  have compare_sieve (B N : ℕ) :
      ratio S_oeis_a377175.T N ≤ ratio (sifted B) N ∧
      ratio (sifted B) N ≤ ratio S_oeis_a377175.T N + ratio (tail B) N := by
    have hsub : sample S_oeis_a377175.T N ⊆ sample (sifted B) N := by
      rintro p ⟨hpN,hp⟩
      obtain ⟨hb, hg⟩ := (hloc p).mp hp
      exact ⟨hpN,hb,fun q hq => hg q (Finset.mem_filter.mp hq).2⟩
    have hcover : sample (sifted B) N ⊆ sample S_oeis_a377175.T N ∪ sample (tail B) N := by
      classical
      rintro p ⟨hpN,hb,hcut⟩
      by_cases ht : S_oeis_a377175.T p
      · exact Or.inl ⟨hpN,ht⟩
      have he : ∃ q : ℕ, q.Prime ∧ bad q p := by
        by_contra! hn
        exact ht ((hloc p).mpr ⟨hb,hn⟩)
      obtain ⟨q,hq,hbad⟩ := he
      have hgt : B < q := by
        by_contra! hle
        exact hcut q (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hq⟩) hbad
      exact Or.inr ⟨hpN,hb,q,hq,hgt,hbad⟩
    have h₁ := Set.ncard_le_ncard hsub (sample_finite _ _)
    have h₂ := (Set.ncard_le_ncard hcover ((sample_finite _ _).union (sample_finite _ _))).trans
      (Set.ncard_union_le _ _)
    dsimp only [ratio]
    rw [← add_div]
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast h₁) (by positivity),
      div_le_div_of_nonneg_right (by exact_mod_cast h₂) (by positivity)⟩
  let medium (B m p : ℕ) : Prop :=
    base p ∧ ∃ q : ℕ, q.Prime ∧ B < q ∧ (q ∣ p-1 ∧ (-5 : ZMod p)^((p-1)/q) = 2^((p-1)/q)) ∧ m < (p-1)/q

  let shortExponent (m p : ℕ) : Prop :=
    p.Prime ∧ ∃ k : ℕ, 0 < k ∧ k ≤ m ∧ (-5 : ZMod p)^k = 2^k
  have split_tail (B m N : ℕ) (hB2 : 2 ≤ B) :
      ratio (tail B) N ≤ ratio (medium B m) N + ratio (shortExponent m) N := by
    have hcover : sample (tail B) N ⊆ sample (medium B m) N ∪ sample (shortExponent m) N := by
      rintro p ⟨hpN,hbase,q,hq,hB,hbad⟩
      have hne : q ≠ 2 := by omega
      obtain ⟨hd,he⟩ := (show q ∣ p-1 ∧ (-5 : ZMod p)^((p-1)/q) = 2^((p-1)/q) by simpa [bad, hne] using hbad)
      by_cases hm : m < (p-1)/q
      · exact Or.inl ⟨hpN,hbase,q,hq,hB,⟨hd,he⟩,hm⟩
      have hp1 : 0 < p-1 := by have := hbase.1.two_le; omega
      exact Or.inr ⟨hpN,hbase.1,(p-1)/q,Nat.div_pos (Nat.le_of_dvd hp1 hd) hq.pos,
        Nat.le_of_not_gt hm,he⟩
    have h := (Set.ncard_le_ncard hcover ((sample_finite _ _).union (sample_finite _ _))).trans
      (Set.ncard_union_le _ _)
    dsimp only [ratio]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  let exponentCut (N : ℕ) := (Nat.primeCounting N).sqrt.sqrt
  change Tendsto (fun N => ratio (shortExponent (exponentCut N)) N) atTop (nhds 0) at hshort
  change ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ N in atTop, ratio (medium B (exponentCut N)) N ≤ ε at hmid
  let d (B : ℕ) : ℝ := ∏ q ∈ cut B, (1 - 1 / ((q : ℝ) * ((q : ℝ)-1)))
  apply tendsto_of_approximation_with_eventual_error
    (ratio S_oeis_a377175.T) (fun B => ratio (sifted B)) (fun B => ratio (tail B))
    d S_oeis_a377175.artin
  · exact fun B N => (compare_sieve B N).1
  · exact fun B N => (compare_sieve B N).2
  · intro B
    exact tendsto_sieveRatio_of_joint_limits base bad (fun q => 1 / ((q:ℝ)*((q:ℝ)-1))) (cut B)
      (fun S hS => hfinite S (fun q hq => (Finset.mem_filter.mp (hS hq)).2))
  · exact tendsto_partialEuler
  · intro ε hε
    have half : 0 < ε/2 := by linarith
    have hs := (tendsto_order.mp hshort).2 _ half
    filter_upwards [eventually_ge_atTop 2, hmid _ half] with B hB hm
    filter_upwards [hm,hs] with N hN hsN
    have hc := split_tail B (exponentCut N) N hB
    change ratio (shortExponent (exponentCut N)) N < ε/2 at hsN
    linarith

end OMA.R_oeis_a377175_R1
