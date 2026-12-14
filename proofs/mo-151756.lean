import OMAStatements.S_mo_151756

namespace OMA.P_mo_151756

open OMA.S_mo_151756
open MeasureTheory

/-! ### Part 1: Pointwise optimality of `⌊x⌋` -/

private lemma floor_gap_identity (x : ℝ) (k n : ℤ) :
    (x - (1 / 2 : ℝ) - (n : ℝ)) ^ 2 - (x - (1 / 2 : ℝ) - (k : ℝ)) ^ 2 =
      ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) + 1 - 2 * (x - (k : ℝ))) := by
  ring

private lemma part1 (x : ℝ) (_hx : 1 ≤ x) (n : ℤ) :
    (x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ)) ^ 2 ≤ (x - (1 / 2 : ℝ) - (n : ℝ)) ^ 2 ∧
    ((⌊x⌋ : ℝ) < x → n ≠ ⌊x⌋ →
      (x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ)) ^ 2 < (x - (1 / 2 : ℝ) - (n : ℝ)) ^ 2) ∧
    (x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ)) ^ 2 ≤ 1 / 4 := by
  set k : ℤ := ⌊x⌋
  have hk1 : (k : ℝ) ≤ x := Int.floor_le x
  have hk2 : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  have hdiff := floor_gap_identity x k n
  refine ⟨?_, ?_, ?_⟩
  · rcases lt_trichotomy n k with hlt | rfl | hgt
    · have hnk : (n : ℝ) ≤ (k : ℝ) - 1 := by
        have : n ≤ k - 1 := Int.le_sub_one_of_lt hlt
        exact_mod_cast this
      have h1 : (n : ℝ) - (k : ℝ) ≤ -1 := by linarith
      have h2 : (n : ℝ) - (k : ℝ) + 1 - 2 * (x - (k : ℝ)) ≤ 0 := by linarith
      have hprod : 0 ≤ ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) + 1 - 2 * (x - (k : ℝ))) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) h2
      linarith
    · exact le_rfl
    · have hkn : (k : ℝ) + 1 ≤ (n : ℝ) := by
        have : k + 1 ≤ n := Int.add_one_le_of_lt hgt
        exact_mod_cast this
      have h1 : 1 ≤ (n : ℝ) - (k : ℝ) := by linarith
      have h2 : 0 < (n : ℝ) - (k : ℝ) + 1 - 2 * (x - (k : ℝ)) := by linarith
      have hprod : 0 < ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) + 1 - 2 * (x - (k : ℝ))) :=
        mul_pos (by linarith) h2
      linarith
  · intro hlt_x hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnk : (n : ℝ) ≤ (k : ℝ) - 1 := by
        have : n ≤ k - 1 := Int.le_sub_one_of_lt hlt
        exact_mod_cast this
      have h1 : (n : ℝ) - (k : ℝ) < 0 := by linarith
      have h2 : (n : ℝ) - (k : ℝ) + 1 - 2 * (x - (k : ℝ)) < 0 := by linarith
      have hprod : 0 < ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) + 1 - 2 * (x - (k : ℝ))) :=
        mul_pos_of_neg_of_neg h1 h2
      linarith
    · have hkn : (k : ℝ) + 1 ≤ (n : ℝ) := by
        have : k + 1 ≤ n := Int.add_one_le_of_lt hgt
        exact_mod_cast this
      have h1 : 0 < (n : ℝ) - (k : ℝ) := by linarith
      have h2 : 0 < (n : ℝ) - (k : ℝ) + 1 - 2 * (x - (k : ℝ)) := by linarith
      have hprod : 0 < ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) + 1 - 2 * (x - (k : ℝ))) :=
        mul_pos h1 h2
      linarith
  · nlinarith

/-! ### Part 2: Beurling systems, finiteness, and characterization of `primeSeq` -/

private lemma primeSeq_isBeurling : IsBeurlingSystem primeSeq := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    exact Nat.cast_lt.mpr (Nat.nth_strictMono Nat.infinite_setOfPred_prime hab)
  · simp [primeSeq, Nat.nth_prime_zero_eq_two]
  · intro B
    refine ⟨Nat.floor (max B 0) + 1, ?_⟩
    have h1 : B < (Nat.floor (max B 0) + 1 : ℝ) := by
      have := Nat.lt_floor_add_one (max B 0)
      linarith [le_max_left B 0]
    have h2 : Nat.floor (max B 0) + 1 ≤ Nat.nth Nat.Prime (Nat.floor (max B 0) + 1) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _
    have h2' : (Nat.floor (max B 0) + 1 : ℝ) ≤ primeSeq (Nat.floor (max B 0) + 1) := by
      unfold primeSeq
      exact_mod_cast h2
    linarith

private lemma beurling_ge_two {lam : ℕ → ℝ} (hlam : IsBeurlingSystem lam) (k : ℕ) :
    2 ≤ lam k := by
  have h0 : lam 0 ≤ lam k := hlam.1.monotone (Nat.zero_le k)
  linarith [hlam.2.1]

private lemma beurlingVal_ge_one {lam : ℕ → ℝ} (hlam : IsBeurlingSystem lam) (e : ℕ →₀ ℕ) :
    1 ≤ beurlingVal lam e := by
  unfold beurlingVal Finsupp.prod
  exact Finset.one_le_prod fun k _ => one_le_pow₀ (by linarith [beurling_ge_two hlam k])

private lemma beurlingVal_zero (lam : ℕ → ℝ) : beurlingVal lam 0 = 1 := by
  simp [beurlingVal]

private lemma beurlingVal_single (lam : ℕ → ℝ) (k m : ℕ) :
    beurlingVal lam (Finsupp.single k m) = (lam k) ^ m := by
  simp [beurlingVal, Finsupp.prod_single_index]

private lemma beurlingVal_add (lam : ℕ → ℝ) (e₁ e₂ : ℕ →₀ ℕ) :
    beurlingVal lam (e₁ + e₂) = beurlingVal lam e₁ * beurlingVal lam e₂ := by
  unfold beurlingVal
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private lemma pow_le_beurlingVal {lam : ℕ → ℝ} (hlam : IsBeurlingSystem lam)
    (e : ℕ →₀ ℕ) (k : ℕ) : (lam k) ^ (e k) ≤ beurlingVal lam e := by
  by_cases hk : k ∈ e.support
  · unfold beurlingVal Finsupp.prod
    rw [← Finset.mul_prod_erase e.support (fun i => (lam i) ^ (e i)) hk]
    have hge : ∀ i ∈ e.support.erase k, (1 : ℝ) ≤ (lam i) ^ (e i) := fun i _ =>
      one_le_pow₀ (by linarith [beurling_ge_two hlam i])
    exact le_mul_of_one_le_right (pow_nonneg (by linarith [beurling_ge_two hlam k]) _)
      (Finset.one_le_prod hge)
  · have hek : e k = 0 := Finsupp.notMem_support_iff.mp hk
    rw [hek, pow_zero]
    exact beurlingVal_ge_one hlam e

private lemma beurlingVal_le_finite {lam : ℕ → ℝ} (hlam : IsBeurlingSystem lam) (x : ℝ) :
    {e : ℕ →₀ ℕ | beurlingVal lam e ≤ x}.Finite := by
  obtain ⟨N, hN⟩ := hlam.2.2 (max x 1)
  set M : ℕ := Nat.floor (max x 1) + 1
  have hM : max x 1 < (M : ℝ) := by
    simpa [M] using Nat.lt_floor_add_one (max x 1)
  let f : (Fin N → Fin M) → (ℕ →₀ ℕ) := fun g =>
    Finsupp.equivFunOnFinite.symm (fun i : Fin N => (g i).1)
      |>.mapDomain (fun i : Fin N => i.1)
  have hsub : {e : ℕ →₀ ℕ | beurlingVal lam e ≤ x} ⊆ Set.range f := by
    intro e he
    have he' : beurlingVal lam e ≤ max x 1 := le_trans he (le_max_left x 1)
    have hsupp : ∀ k ∈ e.support, k < N := by
      intro k hk
      by_contra hge
      push Not at hge
      have hk_pos : 1 ≤ e k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
      have hlamk : max x 1 < lam k := lt_of_lt_of_le hN (hlam.1.monotone hge)
      have hpow : lam k ≤ (lam k) ^ (e k) :=
        le_self_pow₀ (by linarith [beurling_ge_two hlam k]) (Nat.ne_of_gt hk_pos)
      have hle : (lam k) ^ (e k) ≤ beurlingVal lam e := pow_le_beurlingVal hlam e k
      linarith
    have hval : ∀ k : ℕ, e k < M := by
      intro k
      have h1 : ((e k : ℕ) : ℝ) < (2 : ℝ) ^ (e k) := by
        exact_mod_cast Nat.lt_two_pow_self (n := e k)
      have h2 : (2 : ℝ) ^ (e k) ≤ (lam k) ^ (e k) :=
        pow_le_pow_left₀ (by norm_num) (beurling_ge_two hlam k) (e k)
      have h3 : (lam k) ^ (e k) ≤ beurlingVal lam e := pow_le_beurlingVal hlam e k
      have h4 : ((e k : ℕ) : ℝ) < (M : ℝ) := by linarith
      exact_mod_cast h4
    refine ⟨fun i : Fin N => ⟨e i.1, hval i.1⟩, ?_⟩
    ext k
    simp only [f]
    by_cases hk : k < N
    · have hinj : Function.Injective (fun i : Fin N => i.1) := Fin.val_injective
      have := Finsupp.mapDomain_apply hinj
        (Finsupp.equivFunOnFinite.symm (fun i : Fin N => e i.1)) ⟨k, hk⟩
      simpa using this
    · have hk0 : e k = 0 := by
        by_contra hne
        exact hk (hsupp k (Finsupp.mem_support_iff.mpr hne))
      rw [hk0]
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨⟨j, hj⟩, rfl⟩
      exact hk hj
  exact (Set.finite_range f).subset hsub

private noncomputable def natBeurlingVal (e : ℕ →₀ ℕ) : ℕ :=
  e.prod fun k m => (Nat.nth Nat.Prime k) ^ m

private lemma natBeurlingVal_cast (e : ℕ →₀ ℕ) :
    (natBeurlingVal e : ℝ) = beurlingVal primeSeq e := by
  unfold natBeurlingVal beurlingVal primeSeq Finsupp.prod
  push_cast
  rfl

private lemma natBeurlingVal_pos (e : ℕ →₀ ℕ) : 0 < natBeurlingVal e := by
  unfold natBeurlingVal Finsupp.prod
  exact Finset.prod_pos fun k _ =>
    pow_pos (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).pos _

private lemma natBeurlingVal_factorization (e : ℕ →₀ ℕ) :
    (natBeurlingVal e).factorization = e.mapDomain (Nat.nth Nat.Prime) := by
  unfold natBeurlingVal Finsupp.prod
  rw [Nat.factorization_prod (fun k _ =>
    pow_ne_zero _ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).ne_zero)]
  have hterm : ∀ k ∈ e.support,
      ((Nat.nth Nat.Prime k) ^ (e k)).factorization =
        Finsupp.single (Nat.nth Nat.Prime k) (e k) := fun k _ =>
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).factorization_pow
  rw [Finset.sum_congr rfl hterm]
  rw [Finsupp.mapDomain]
  rfl

private lemma natBeurlingVal_injective : Function.Injective natBeurlingVal := by
  intro e₁ e₂ h
  have hf : (natBeurlingVal e₁).factorization = (natBeurlingVal e₂).factorization := by rw [h]
  rw [natBeurlingVal_factorization, natBeurlingVal_factorization] at hf
  exact Finsupp.mapDomain_injective (Nat.nth_injective Nat.infinite_setOfPred_prime) hf

private lemma natBeurlingVal_surjective (n : ℕ) (hn : 1 ≤ n) :
    ∃ e : ℕ →₀ ℕ, natBeurlingVal e = n := by
  let e : ℕ →₀ ℕ := n.factorization.mapDomain (Nat.count Nat.Prime)
  refine ⟨e, ?_⟩
  have hmap : e.mapDomain (Nat.nth Nat.Prime) = n.factorization := by
    simp only [e]
    rw [← Finsupp.mapDomain_comp]
    have heq : n.factorization.mapDomain (Nat.nth Nat.Prime ∘ Nat.count Nat.Prime) =
        n.factorization.mapDomain id := by
      unfold Finsupp.mapDomain
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq' : Nat.Prime q := Nat.prime_of_mem_primeFactors (by simpa using hq)
      simp [Nat.nth_count hq']
    rw [heq, Finsupp.mapDomain_id]
  have hfac : (natBeurlingVal e).factorization = n.factorization := by
    rw [natBeurlingVal_factorization, hmap]
  exact Nat.eq_of_factorization_eq (Nat.ne_of_gt (natBeurlingVal_pos e)) (by omega)
    (fun p => congr_arg (fun f => f p) hfac)

private lemma beurlingCount_primeSeq (x : ℝ) (hx : 1 ≤ x) :
    beurlingCount primeSeq x = Nat.floor x := by
  unfold beurlingCount
  have himg : natBeurlingVal '' {e : ℕ →₀ ℕ | beurlingVal primeSeq e ≤ x} =
      (Finset.Icc 1 (Nat.floor x) : Set ℕ) := by
    ext n
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨e, he, rfl⟩
      refine ⟨natBeurlingVal_pos e, ?_⟩
      rw [Nat.le_floor_iff (by linarith)]
      rw [natBeurlingVal_cast]
      exact he
    · rintro ⟨hn1, hn2⟩
      obtain ⟨e, rfl⟩ := natBeurlingVal_surjective n hn1
      refine ⟨e, ?_, rfl⟩
      rw [← natBeurlingVal_cast]
      exact (Nat.le_floor_iff (by linarith)).mp hn2
  have hcard := Set.ncard_image_of_injective {e : ℕ →₀ ℕ | beurlingVal primeSeq e ≤ x}
    natBeurlingVal_injective
  rw [himg, Set.ncard_coe_finset, Nat.card_Icc] at hcard
  omega

private lemma beurlingVal_is_nat {lam : ℕ → ℝ} (hlam : IsBeurlingSystem lam)
    (hcount : ∀ x : ℝ, 1 ≤ x → beurlingCount lam x = Nat.floor x) (e : ℕ →₀ ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ beurlingVal lam e = (n : ℝ) := by
  set g := beurlingVal lam e
  have hg1 : 1 ≤ g := beurlingVal_ge_one hlam e
  set m : ℕ := Nat.floor g
  have hm1 : 1 ≤ m := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hg1)
  have hmg : (m : ℝ) ≤ g := Nat.floor_le (by linarith)
  refine ⟨m, hm1, ?_⟩
  by_contra hne
  have hlt : (m : ℝ) < g := lt_of_le_of_ne hmg (Ne.symm hne)
  have hsub : {e' : ℕ →₀ ℕ | beurlingVal lam e' ≤ (m : ℝ)} ⊂
      {e' : ℕ →₀ ℕ | beurlingVal lam e' ≤ g} := by
    refine ⟨fun e' he' => le_trans he' hmg, ?_⟩
    intro hle
    have hmem : e ∈ {e' : ℕ →₀ ℕ | beurlingVal lam e' ≤ (m : ℝ)} :=
      hle (show beurlingVal lam e ≤ g from le_rfl)
    exact not_le_of_gt hlt hmem
  have hlt_card : beurlingCount lam (m : ℝ) < beurlingCount lam g :=
    Set.ncard_lt_ncard hsub (beurlingVal_le_finite hlam g)
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  rw [hcount (m : ℝ) hm_real, hcount g hg1, Nat.floor_natCast] at hlt_card
  exact lt_irrefl m hlt_card

private lemma beurlingVal_exact_one {lam : ℕ → ℝ} (hlam : IsBeurlingSystem lam)
    (hcount : ∀ x : ℝ, 1 ≤ x → beurlingCount lam x = Nat.floor x)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃! e : ℕ →₀ ℕ, beurlingVal lam e = (n : ℝ) := by
  have hncard : {e : ℕ →₀ ℕ | beurlingVal lam e = (n : ℝ)}.ncard = 1 := by
    by_cases hn1 : n = 1
    · subst hn1
      push_cast
      have heq : {e : ℕ →₀ ℕ | beurlingVal lam e = (1 : ℝ)} =
          {e : ℕ →₀ ℕ | beurlingVal lam e ≤ (1 : ℝ)} := by
        ext e
        simp only [Set.mem_ofPred_eq]
        exact ⟨fun h => le_of_eq h, fun h => le_antisymm h (beurlingVal_ge_one hlam e)⟩
      rw [heq]
      have := hcount 1 le_rfl
      simpa [beurlingCount] using this
    · have hn2 : 2 ≤ n := by omega
      have hdisj : Disjoint {e : ℕ →₀ ℕ | beurlingVal lam e ≤ ((n - 1 : ℕ) : ℝ)}
          {e : ℕ →₀ ℕ | beurlingVal lam e = (n : ℝ)} := by
        rw [Set.disjoint_left]
        intro e he1 he2
        simp only [Set.mem_ofPred_eq] at he1 he2
        rw [he2] at he1
        have : n ≤ n - 1 := by exact_mod_cast he1
        omega
      have hunion : {e : ℕ →₀ ℕ | beurlingVal lam e ≤ (n : ℝ)} =
          {e : ℕ →₀ ℕ | beurlingVal lam e ≤ ((n - 1 : ℕ) : ℝ)} ∪
            {e : ℕ →₀ ℕ | beurlingVal lam e = (n : ℝ)} := by
        ext e
        simp only [Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · intro he
          obtain ⟨m, _, hm⟩ := beurlingVal_is_nat hlam hcount e
          rw [hm] at he ⊢
          have hmn : m ≤ n := by exact_mod_cast he
          rcases eq_or_lt_of_le hmn with rfl | hlt
          · exact Or.inr rfl
          · left
            have : m ≤ n - 1 := by omega
            exact_mod_cast this
        · rintro (he | he)
          · have hsub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast Nat.sub_le n 1
            exact le_trans he hsub
          · exact le_of_eq he
      have hfin1 := beurlingVal_le_finite hlam ((n - 1 : ℕ) : ℝ)
      have hfin2 : {e : ℕ →₀ ℕ | beurlingVal lam e = (n : ℝ)}.Finite :=
        (beurlingVal_le_finite hlam (n : ℝ)).subset fun _ h => le_of_eq h
      have hadd := Set.ncard_union_eq hdisj hfin1 hfin2
      rw [← hunion] at hadd
      have hc1 : beurlingCount lam (n : ℝ) = n := by
        rw [hcount (n : ℝ) (by exact_mod_cast hn), Nat.floor_natCast]
      have hc2 : beurlingCount lam ((n - 1 : ℕ) : ℝ) = n - 1 := by
        have hge : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
        rw [hcount _ hge, Nat.floor_natCast]
      unfold beurlingCount at hc1 hc2
      omega
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hncard
  refine ⟨e, ?_, ?_⟩
  · have : e ∈ ({e} : Set (ℕ →₀ ℕ)) := Set.mem_singleton e
    rw [← he] at this
    exact this
  · intro e' he'
    have : e' ∈ ({e} : Set (ℕ →₀ ℕ)) := by rw [← he]; exact he'
    exact Set.mem_singleton_iff.mp this

private lemma strictMono_range_eq_nth {q : ℕ → ℕ} (hq : StrictMono q)
    (hrange : Set.range q = {p : ℕ | Nat.Prime p}) : q = Nat.nth Nat.Prime := by
  funext k
  have hqk_prime : Nat.Prime (q k) := by
    have : q k ∈ Set.range q := ⟨k, rfl⟩
    rw [hrange] at this
    exact this
  have hcount : Nat.count Nat.Prime (q k) = k := by
    rw [Nat.count_eq_card_filter_range]
    have hbij : (Finset.range (q k)).filter Nat.Prime = (Finset.range k).image q := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hlt, hp⟩
        have : p ∈ Set.range q := by rw [hrange]; exact hp
        obtain ⟨j, rfl⟩ := this
        exact ⟨j, hq.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨hq hj, ?_⟩
        have : q j ∈ Set.range q := ⟨j, rfl⟩
        rw [hrange] at this
        exact this
    rw [hbij, Finset.card_image_of_injective _ hq.injective, Finset.card_range]
  calc q k = Nat.nth Nat.Prime (Nat.count Nat.Prime (q k)) := (Nat.nth_count hqk_prime).symm
    _ = Nat.nth Nat.Prime k := by rw [hcount]

private lemma beurlingCount_eq_floor_imp {lam : ℕ → ℝ} (hlam : IsBeurlingSystem lam)
    (hcount : ∀ x : ℝ, 1 ≤ x → beurlingCount lam x = Nat.floor x) :
    lam = primeSeq := by
  let q : ℕ → ℕ := fun k => Nat.floor (lam k)
  have hq_cast : ∀ k : ℕ, (q k : ℝ) = lam k := by
    intro k
    obtain ⟨n, _, hn⟩ := beurlingVal_is_nat hlam hcount (Finsupp.single k 1)
    rw [beurlingVal_single, pow_one] at hn
    simp only [q, hn, Nat.floor_natCast]
  have hq_mono : StrictMono q := by
    intro a b hab
    have : (q a : ℝ) < (q b : ℝ) := by rw [hq_cast, hq_cast]; exact hlam.1 hab
    exact_mod_cast this
  have hq_ge2 : ∀ k : ℕ, 2 ≤ q k := by
    intro k
    have : (2 : ℝ) ≤ (q k : ℝ) := by rw [hq_cast]; exact beurling_ge_two hlam k
    exact_mod_cast this
  have hq_prime : ∀ k : ℕ, Nat.Prime (q k) := by
    intro k
    rw [Nat.prime_def_lt']
    refine ⟨hq_ge2 k, fun d hd1 hd2 hdvd => ?_⟩
    obtain ⟨m, hm⟩ := hdvd
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl
      · have := hq_ge2 k; omega
      · omega
    obtain ⟨ed, hed, _⟩ := beurlingVal_exact_one hlam hcount d (by omega)
    obtain ⟨em, hem, _⟩ := beurlingVal_exact_one hlam hcount m (by omega)
    have hprod : beurlingVal lam (ed + em) = (q k : ℝ) := by
      rw [beurlingVal_add, hed, hem, hm, Nat.cast_mul]
    have hsing : beurlingVal lam (Finsupp.single k 1) = (q k : ℝ) := by
      rw [beurlingVal_single, pow_one, hq_cast]
    obtain ⟨_, _, huniq⟩ := beurlingVal_exact_one hlam hcount (q k) (by have := hq_ge2 k; omega)
    have heq : ed + em = Finsupp.single k 1 :=
      (huniq _ hprod).trans (huniq _ hsing).symm
    have hed_ne : ed ≠ 0 := by
      intro h0; rw [h0, beurlingVal_zero] at hed
      have : d = 1 := by exact_mod_cast hed.symm
      omega
    have hem_ne : em ≠ 0 := by
      intro h0; rw [h0, beurlingVal_zero] at hem
      have : m = 1 := by exact_mod_cast hem.symm
      omega
    have hsum1 : 1 ≤ ed.sum fun _ v => v := by
      obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hed_ne
      have hjpos : 1 ≤ ed j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      exact le_trans hjpos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)
    have hsum2 : 1 ≤ em.sum fun _ v => v := by
      obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hem_ne
      have hjpos : 1 ≤ em j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      exact le_trans hjpos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)
    have hsum_add : (ed + em).sum (fun _ v => v) =
        (ed.sum fun _ v => v) + (em.sum fun _ v => v) :=
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    have hsum_sing : (Finsupp.single k 1 : ℕ →₀ ℕ).sum (fun _ v => v) = 1 := by
      simp [Finsupp.sum_single_index]
    rw [heq, hsum_sing] at hsum_add
    omega
  have hrange : Set.range q = {p : ℕ | Nat.Prime p} := by
    ext p
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, rfl⟩
      exact hq_prime k
    · intro hp
      obtain ⟨e, he, _⟩ := beurlingVal_exact_one hlam hcount p hp.one_le
      have he_ne : e ≠ 0 := by
        intro h0; rw [h0, beurlingVal_zero] at he
        have : p = 1 := by exact_mod_cast he.symm
        exact hp.ne_one this
      obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr he_ne
      have hk1 : 1 ≤ e k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
      let e' : ℕ →₀ ℕ := e - Finsupp.single k 1
      have he_split : e = Finsupp.single k 1 + e' := by
        ext j
        by_cases hjk : j = k
        · subst hjk
          simp [e']
          omega
        · simp [e', Finsupp.single_apply, if_neg (Ne.symm hjk)]
      obtain ⟨m, _, hm⟩ := beurlingVal_is_nat hlam hcount e'
      have hmul : (p : ℝ) = (q k : ℝ) * (m : ℝ) := by
        rw [← he, he_split, beurlingVal_add, beurlingVal_single, pow_one, hq_cast, hm]
      have hmul_nat : p = q k * m := by exact_mod_cast hmul
      have hdvd : q k ∣ p := ⟨m, hmul_nat⟩
      rcases hp.eq_one_or_self_of_dvd (q k) hdvd with h1 | hself
      · have := hq_ge2 k; omega
      · exact ⟨k, hself⟩
  have hq_eq : q = Nat.nth Nat.Prime := strictMono_range_eq_nth hq_mono hrange
  funext k
  rw [← hq_cast k, hq_eq]
  rfl

/-! ### Part 3: Global minimality and uniqueness of `j2Criterion` -/

private lemma j2Criterion_primeSeq_pos (σ : ℝ) (hσ : 0 < σ) :
    0 < j2Criterion primeSeq σ := by
  unfold j2Criterion
  have hsub : Set.Ioo (1 : ℝ) (5 / 4) ⊆ Set.Ioi (1 : ℝ) := fun _ hx => hx.1
  have hmono1 :
      ∫⁻ x in Set.Ioo (1 : ℝ) (5 / 4),
          ENNReal.ofReal ((beurlingFrac primeSeq x) ^ 2 / x ^ (2 * σ + 1)) ≤
        ∫⁻ x in Set.Ioi (1 : ℝ),
          ENNReal.ofReal ((beurlingFrac primeSeq x) ^ 2 / x ^ (2 * σ + 1)) :=
    lintegral_mono_set hsub
  set c : ℝ := (1 / 16 : ℝ) / ((5 / 4 : ℝ) ^ (2 * σ + 1))
  have hc_pos : 0 < c := by
    apply div_pos (by norm_num)
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hpt : ∀ x ∈ Set.Ioo (1 : ℝ) (5 / 4),
      ENNReal.ofReal c ≤ ENNReal.ofReal ((beurlingFrac primeSeq x) ^ 2 / x ^ (2 * σ + 1)) := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    have hx1 : (1 : ℝ) ≤ x := le_of_lt hx.1
    have hfl : Nat.floor x = 1 :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by simpa using hx1, by norm_num; linarith [hx.2]⟩
    have hcnt : beurlingCount primeSeq x = 1 := by
      rw [beurlingCount_primeSeq x hx1, hfl]
    have hfrac : (1 / 16 : ℝ) ≤ (beurlingFrac primeSeq x) ^ 2 := by
      have : beurlingFrac primeSeq x = x - 3 / 2 := by
        unfold beurlingFrac; rw [hcnt]; push_cast; ring
      rw [this]
      nlinarith [hx.1, hx.2]
    have hpow_pos : 0 < x ^ (2 * σ + 1) := Real.rpow_pos_of_pos (by linarith [hx.1]) _
    have hpow_le : x ^ (2 * σ + 1) ≤ (5 / 4 : ℝ) ^ (2 * σ + 1) :=
      Real.rpow_le_rpow (by linarith [hx.1]) (le_of_lt hx.2) (by linarith)
    exact div_le_div₀ (sq_nonneg _) hfrac hpow_pos hpow_le
  have hmono2 :
      ∫⁻ _ in Set.Ioo (1 : ℝ) (5 / 4), ENNReal.ofReal c ≤
        ∫⁻ x in Set.Ioo (1 : ℝ) (5 / 4),
          ENNReal.ofReal ((beurlingFrac primeSeq x) ^ 2 / x ^ (2 * σ + 1)) :=
    setLIntegral_mono' measurableSet_Ioo hpt
  rw [setLIntegral_const, Real.volume_Ioo] at hmono2
  have hpos_const : 0 < ENNReal.ofReal c * ENNReal.ofReal (5 / 4 - 1) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  exact lt_of_lt_of_le hpos_const (le_trans hmono2 hmono1)

private lemma j2Criterion_primeSeq_lt_top (σ : ℝ) (hσ : 0 < σ) :
    j2Criterion primeSeq σ < ⊤ := by
  unfold j2Criterion
  have hcover : Set.Ioi (1 : ℝ) ⊆ ⋃ n : ℕ, Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) := by
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hex : ∃ n : ℕ, x ≤ (2 : ℝ) ^ (n + 1) := by
      obtain ⟨n, hn⟩ := exists_nat_gt x
      refine ⟨n, ?_⟩
      have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        have : n < 2 ^ (n + 1) := lt_trans Nat.lt_two_pow_self
          (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))
        exact_mod_cast le_of_lt this
      linarith
    classical
    set n := Nat.find hex with hn_def
    have hn_le : x ≤ (2 : ℝ) ^ (n + 1) := Nat.find_spec hex
    have hn_gt : (2 : ℝ) ^ n < x := by
      by_cases hn0 : n = 0
      · simpa [hn0] using hx
      · have hprev := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.one_pos)
        push Not at hprev
        have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)
        rw [← hn_def] at hprev
        simpa [hsub] using hprev
    exact Set.mem_iUnion.mpr ⟨n, hn_gt, hn_le⟩
  have hstep1 :
      ∫⁻ x in Set.Ioi (1 : ℝ),
          ENNReal.ofReal ((beurlingFrac primeSeq x) ^ 2 / x ^ (2 * σ + 1)) ≤
        ∑' n : ℕ, ∫⁻ x in Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
          ENNReal.ofReal ((beurlingFrac primeSeq x) ^ 2 / x ^ (2 * σ + 1)) :=
    le_trans (lintegral_mono_set hcover) (lintegral_iUnion_le _ _)
  set r : ℝ := (2 : ℝ) ^ (-(2 * σ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hterm : ∀ n : ℕ,
      ∫⁻ x in Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
          ENNReal.ofReal ((beurlingFrac primeSeq x) ^ 2 / x ^ (2 * σ + 1)) ≤
        ENNReal.ofReal (1 / 4) * (ENNReal.ofReal r) ^ n := by
    intro n
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hpt : ∀ x ∈ Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
        ENNReal.ofReal ((beurlingFrac primeSeq x) ^ 2 / x ^ (2 * σ + 1)) ≤
          ENNReal.ofReal ((1 / 4 : ℝ) / ((2 : ℝ) ^ n) ^ (2 * σ + 1)) := by
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      have hx1 : 1 ≤ x := by linarith [hx.1]
      have hcnt : beurlingCount primeSeq x = Nat.floor x := beurlingCount_primeSeq x hx1
      have hfl_eq : (Nat.floor x : ℝ) = (⌊x⌋ : ℝ) := by
        rw [Int.floor_eq_on_Ico (Nat.floor x) x ⟨by exact_mod_cast Nat.floor_le (by linarith),
          by exact_mod_cast Nat.lt_floor_add_one x⟩]
        simp
      have hfrac_le : (beurlingFrac primeSeq x) ^ 2 ≤ 1 / 4 := by
        unfold beurlingFrac
        rw [hcnt, hfl_eq]
        exact (part1 x hx1 0).2.2
      have hpow_le : ((2 : ℝ) ^ n) ^ (2 * σ + 1) ≤ x ^ (2 * σ + 1) :=
        Real.rpow_le_rpow (le_of_lt h2n_pos) (le_of_lt hx.1) (by linarith)
      exact div_le_div₀ (by norm_num) hfrac_le
        (Real.rpow_pos_of_pos h2n_pos _) hpow_le
    have hle := setLIntegral_mono' (μ := volume) measurableSet_Ioc hpt
    rw [setLIntegral_const, Real.volume_Ioc] at hle
    have hlen : (2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ n = (2 : ℝ) ^ n := by ring
    rw [hlen, ← ENNReal.ofReal_mul (by positivity)] at hle
    have halg : (1 / 4 : ℝ) / ((2 : ℝ) ^ n) ^ (2 * σ + 1) * (2 : ℝ) ^ n =
        (1 / 4 : ℝ) * r ^ n := by
      have hpow1 : ((2 : ℝ) ^ n) ^ (2 * σ + 1) = (2 : ℝ) ^ ((n : ℝ) * (2 * σ + 1)) := by
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num)]
      have hpow2 : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
      have hpow3 : r ^ n = (2 : ℝ) ^ ((n : ℝ) * (-(2 * σ))) := by
        simp only [r]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(2 * σ))) n, ← Real.rpow_mul (by norm_num), mul_comm]
      rw [hpow1, hpow2, hpow3, div_mul_eq_mul_div, mul_div_assoc,
        ← Real.rpow_sub (by norm_num)]
      congr 2
      ring
    rw [halg, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (le_of_lt hr_pos)] at hle
    exact hle
  have hsum := le_trans hstep1 (ENNReal.tsum_le_tsum hterm)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric] at hsum
  have hlt1 : ENNReal.ofReal r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hr_lt1
  have hinv_ne : (1 - ENNReal.ofReal r)⁻¹ ≠ ⊤ := by
    rw [ENNReal.inv_ne_top]
    exact ne_of_gt (tsub_pos_of_lt hlt1)
  have hfin : ENNReal.ofReal (1 / 4) * (1 - ENNReal.ofReal r)⁻¹ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hinv_ne)
  exact lt_of_le_of_lt hsum hfin

private lemma j2Criterion_le (σ : ℝ) (_hσ : 0 < σ) (lam : ℕ → ℝ) (_hlam : IsBeurlingSystem lam) :
    j2Criterion primeSeq σ ≤ j2Criterion lam σ := by
  unfold j2Criterion
  apply setLIntegral_mono' measurableSet_Ioi
  intro x hx
  have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (le_of_lt (Real.rpow_pos_of_pos (by linarith) _))
  unfold beurlingFrac
  rw [beurlingCount_primeSeq x hx1]
  have hfl_eq : (Nat.floor x : ℝ) = (⌊x⌋ : ℝ) := by
    rw [Int.floor_eq_on_Ico (Nat.floor x) x ⟨by exact_mod_cast Nat.floor_le (by linarith),
      by exact_mod_cast Nat.lt_floor_add_one x⟩]
    simp
  rw [hfl_eq]
  exact_mod_cast (part1 x hx1 (beurlingCount lam x : ℤ)).1

private lemma sq_gap_lower_bound (k m : ℕ) (a' b' x : ℝ) (hmk : m ≠ k)
    (hka : (k : ℝ) < a') (hb' : b' < (k : ℝ) + 1) (hx1 : a' < x) (hx2 : x < b') :
    (x - (1 / 2 : ℝ) - (k : ℝ)) ^ 2 +
        min (2 * ((k : ℝ) + 1 - b')) (2 * (a' - (k : ℝ))) ≤
      (x - (1 / 2 : ℝ) - (m : ℝ)) ^ 2 := by
  have hdiff : (x - (1 / 2 : ℝ) - (m : ℝ)) ^ 2 - (x - (1 / 2 : ℝ) - (k : ℝ)) ^ 2 =
      ((m : ℝ) - (k : ℝ)) * ((m : ℝ) - (k : ℝ) + 1 - 2 * (x - (k : ℝ))) := by
    ring
  rcases lt_or_gt_of_ne hmk with hlt | hgt
  · have hkm : (1 : ℝ) ≤ (k : ℝ) - (m : ℝ) := by
      have : m + 1 ≤ k := hlt
      have hcast : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have h2 : 2 * (a' - (k : ℝ)) ≤ 2 * (x - (k : ℝ)) - ((m : ℝ) - (k : ℝ)) - 1 := by
      linarith
    have hpos : 0 ≤ 2 * (a' - (k : ℝ)) := by linarith
    have hprod : 2 * (a' - (k : ℝ)) ≤
        ((m : ℝ) - (k : ℝ)) * ((m : ℝ) - (k : ℝ) + 1 - 2 * (x - (k : ℝ))) := by
      have hrew : ((m : ℝ) - (k : ℝ)) * ((m : ℝ) - (k : ℝ) + 1 - 2 * (x - (k : ℝ))) =
          ((k : ℝ) - (m : ℝ)) * (2 * (x - (k : ℝ)) - ((m : ℝ) - (k : ℝ)) - 1) := by ring
      rw [hrew]
      calc 2 * (a' - (k : ℝ)) = 1 * (2 * (a' - (k : ℝ))) := (one_mul _).symm
        _ ≤ ((k : ℝ) - (m : ℝ)) * (2 * (x - (k : ℝ)) - ((m : ℝ) - (k : ℝ)) - 1) :=
          mul_le_mul hkm h2 hpos (by linarith)
    have hmin : min (2 * ((k : ℝ) + 1 - b')) (2 * (a' - (k : ℝ))) ≤ 2 * (a' - (k : ℝ)) :=
      min_le_right _ _
    linarith
  · have hmk' : (1 : ℝ) ≤ (m : ℝ) - (k : ℝ) := by
      have : k + 1 ≤ m := hgt
      have hcast : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    have h2 : 2 * ((k : ℝ) + 1 - b') ≤ (m : ℝ) - (k : ℝ) + 1 - 2 * (x - (k : ℝ)) := by
      linarith
    have hpos : 0 ≤ 2 * ((k : ℝ) + 1 - b') := by linarith
    have hprod : 2 * ((k : ℝ) + 1 - b') ≤
        ((m : ℝ) - (k : ℝ)) * ((m : ℝ) - (k : ℝ) + 1 - 2 * (x - (k : ℝ))) := by
      calc 2 * ((k : ℝ) + 1 - b') = 1 * (2 * ((k : ℝ) + 1 - b')) := (one_mul _).symm
        _ ≤ ((m : ℝ) - (k : ℝ)) * ((m : ℝ) - (k : ℝ) + 1 - 2 * (x - (k : ℝ))) :=
          mul_le_mul hmk' h2 hpos (by linarith)
    have hmin : min (2 * ((k : ℝ) + 1 - b')) (2 * (a' - (k : ℝ))) ≤ 2 * ((k : ℝ) + 1 - b') :=
      min_le_left _ _
    linarith

private lemma j2Criterion_strict_lt (σ : ℝ) (hσ : 0 < σ) (lam : ℕ → ℝ)
    (hlam : IsBeurlingSystem lam) (hne : lam ≠ primeSeq) :
    j2Criterion primeSeq σ < j2Criterion lam σ := by
  have hex : ∃ x₀ : ℝ, 1 ≤ x₀ ∧ beurlingCount lam x₀ ≠ Nat.floor x₀ := by
    by_contra hall
    push Not at hall
    exact hne (beurlingCount_eq_floor_imp hlam hall)
  obtain ⟨x₀, hx₀, hne_cnt⟩ := hex
  have hfin_above : (beurlingVal lam '' {e : ℕ →₀ ℕ | x₀ < beurlingVal lam e ∧
      beurlingVal lam e ≤ x₀ + 1}).Finite :=
    ((beurlingVal_le_finite hlam (x₀ + 1)).subset fun _ h => h.2).image _
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ e : ℕ →₀ ℕ, ¬ (x₀ < beurlingVal lam e ∧ beurlingVal lam e < x₀ + ε) := by
    let S := hfin_above.toFinset
    by_cases hS : S.Nonempty
    · let y := S.min' hS
      have hy_mem : y ∈ S := Finset.min'_mem S hS
      rw [Set.Finite.mem_toFinset] at hy_mem
      obtain ⟨e₀, ⟨he₀_gt, he₀_le⟩, he₀_eq⟩ := hy_mem
      refine ⟨beurlingVal lam e₀ - x₀, by linarith, by linarith, ?_⟩
      intro e ⟨hgt, hlt⟩
      have hmem : beurlingVal lam e ∈ S := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨e, ⟨hgt, by linarith⟩, rfl⟩
      have hmin : y ≤ beurlingVal lam e := Finset.min'_le S _ hmem
      rw [← he₀_eq] at hmin
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨1, by norm_num, le_rfl, ?_⟩
      intro e ⟨hgt, hlt⟩
      have hmem : beurlingVal lam e ∈ S := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨e, ⟨hgt, le_of_lt hlt⟩, rfl⟩
      rw [hS] at hmem
      exact Finset.notMem_empty _ hmem
  obtain ⟨ε, hε_pos, _, hε_gap⟩ := hex_eps
  set k : ℕ := Nat.floor x₀
  set m : ℕ := beurlingCount lam x₀
  have hmk : m ≠ k := hne_cnt
  have hk_le : (k : ℝ) ≤ x₀ := Nat.floor_le (by linarith)
  have hk_lt : x₀ < (k : ℝ) + 1 := Nat.lt_floor_add_one x₀
  set δ : ℝ := min ε ((k : ℝ) + 1 - x₀)
  have hδ_pos : 0 < δ := lt_min hε_pos (by linarith)
  set a' : ℝ := x₀ + δ / 3 with ha'_def
  set b' : ℝ := x₀ + 2 * δ / 3 with hb'_def
  have hab : a' < b' := by linarith
  have ha'_gt1 : 1 < a' := by linarith
  have hb'_lt : b' < (k : ℝ) + 1 := by
    have : δ ≤ (k : ℝ) + 1 - x₀ := min_le_right _ _
    linarith
  have ha'_gt_k : (k : ℝ) < a' := by linarith
  set c_num : ℝ := min (2 * ((k : ℝ) + 1 - b')) (2 * (a' - (k : ℝ)))
  have hc_num_pos : 0 < c_num := lt_min (by linarith) (by linarith)
  have hb'_pos : 0 < b' := by linarith
  set c : ℝ := c_num / (b' ^ (2 * σ + 1))
  have hc_pos : 0 < c := div_pos hc_num_pos (Real.rpow_pos_of_pos hb'_pos _)
  set f : ℝ → ENNReal := fun x =>
    ENNReal.ofReal ((beurlingFrac primeSeq x) ^ 2 / x ^ (2 * σ + 1))
  set g : ℝ → ENNReal := fun x =>
    ENNReal.ofReal ((beurlingFrac lam x) ^ 2 / x ^ (2 * σ + 1))
  have hpt_all : ∀ x ∈ Set.Ioi (1 : ℝ), f x ≤ g x := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (le_of_lt (Real.rpow_pos_of_pos (by linarith) _))
    unfold beurlingFrac
    rw [beurlingCount_primeSeq x hx1]
    have hfl_eq : (Nat.floor x : ℝ) = (⌊x⌋ : ℝ) := by
      rw [Int.floor_eq_on_Ico (Nat.floor x) x ⟨by exact_mod_cast Nat.floor_le (by linarith),
        by exact_mod_cast Nat.lt_floor_add_one x⟩]
      simp
    rw [hfl_eq]
    exact_mod_cast (part1 x hx1 (beurlingCount lam x : ℤ)).1
  have hpt_gap : ∀ x ∈ Set.Ioo a' b', f x + ENNReal.ofReal c ≤ g x := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := by linarith [hx.1]
    have hx_gt : x₀ < x := by linarith [hx.1]
    have hx_lt_eps : x < x₀ + ε := by
      have : δ ≤ ε := min_le_left _ _
      linarith [hx.2]
    have hcnt_lam : beurlingCount lam x = m := by
      unfold beurlingCount
      congr 1
      ext e
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro he
        by_contra hgt
        push Not at hgt
        exact hε_gap e ⟨hgt, lt_of_le_of_lt he hx_lt_eps⟩
      · intro he
        exact le_trans he (le_of_lt hx_gt)
    have hfl_x : Nat.floor x = k :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hcnt_p : beurlingCount primeSeq x = k := by
      rw [beurlingCount_primeSeq x hx1, hfl_x]
    have hsq_gap : (beurlingFrac primeSeq x) ^ 2 + c_num ≤ (beurlingFrac lam x) ^ 2 := by
      unfold beurlingFrac
      rw [hcnt_p, hcnt_lam]
      exact sq_gap_lower_bound k m a' b' x hmk ha'_gt_k hb'_lt hx.1 hx.2
    have hpow_pos : 0 < x ^ (2 * σ + 1) := Real.rpow_pos_of_pos (by linarith) _
    have hpow_le : x ^ (2 * σ + 1) ≤ b' ^ (2 * σ + 1) :=
      Real.rpow_le_rpow (by linarith) (le_of_lt hx.2) (by linarith)
    have hc_le : c ≤ c_num / x ^ (2 * σ + 1) :=
      div_le_div_of_nonneg_left (le_of_lt hc_num_pos) hpow_pos hpow_le
    have hdiv_le : (beurlingFrac primeSeq x) ^ 2 / x ^ (2 * σ + 1) + c ≤
        (beurlingFrac lam x) ^ 2 / x ^ (2 * σ + 1) := by
      have h1 : (beurlingFrac primeSeq x) ^ 2 / x ^ (2 * σ + 1) + c_num / x ^ (2 * σ + 1) ≤
          (beurlingFrac lam x) ^ 2 / x ^ (2 * σ + 1) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right hsq_gap (le_of_lt hpow_pos)
      linarith
    rw [← ENNReal.ofReal_add (div_nonneg (sq_nonneg _) (le_of_lt hpow_pos)) (le_of_lt hc_pos)]
    exact ENNReal.ofReal_le_ofReal hdiv_le
  have hsub : Set.Ioo a' b' ⊆ Set.Ioi (1 : ℝ) := fun _ hx => lt_trans ha'_gt1 hx.1
  have hunion : Set.Ioi (1 : ℝ) = Set.Ioo a' b' ∪ (Set.Ioi (1 : ℝ) \ Set.Ioo a' b') :=
    (Set.union_sdiff_cancel hsub).symm
  have hdisj : Disjoint (Set.Ioo a' b') (Set.Ioi (1 : ℝ) \ Set.Ioo a' b') :=
    disjoint_sdiff_self_right
  have hmeas2 : MeasurableSet (Set.Ioi (1 : ℝ) \ Set.Ioo a' b') :=
    measurableSet_Ioi.diff measurableSet_Ioo
  have hsplit_f : j2Criterion primeSeq σ =
      (∫⁻ x in Set.Ioo a' b', f x) + (∫⁻ x in Set.Ioi (1 : ℝ) \ Set.Ioo a' b', f x) := by
    unfold j2Criterion
    conv_lhs => rw [hunion]
    exact lintegral_union hmeas2 hdisj
  have hsplit_g : j2Criterion lam σ =
      (∫⁻ x in Set.Ioo a' b', g x) + (∫⁻ x in Set.Ioi (1 : ℝ) \ Set.Ioo a' b', g x) := by
    unfold j2Criterion
    conv_lhs => rw [hunion]
    exact lintegral_union hmeas2 hdisj
  have hIoo : (∫⁻ x in Set.Ioo a' b', f x) + ENNReal.ofReal c * ENNReal.ofReal (b' - a') ≤
      ∫⁻ x in Set.Ioo a' b', g x := by
    have h1 := setLIntegral_mono' (μ := volume) measurableSet_Ioo hpt_gap
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo] at h1
    exact h1
  have hDiff : ∫⁻ x in Set.Ioi (1 : ℝ) \ Set.Ioo a' b', f x ≤
      ∫⁻ x in Set.Ioi (1 : ℝ) \ Set.Ioo a' b', g x :=
    setLIntegral_mono' hmeas2 fun x hx => hpt_all x hx.1
  have htotal : j2Criterion primeSeq σ + ENNReal.ofReal c * ENNReal.ofReal (b' - a') ≤
      j2Criterion lam σ := by
    rw [hsplit_f, hsplit_g]
    calc (∫⁻ x in Set.Ioo a' b', f x) + (∫⁻ x in Set.Ioi (1 : ℝ) \ Set.Ioo a' b', f x) +
          ENNReal.ofReal c * ENNReal.ofReal (b' - a')
        = ((∫⁻ x in Set.Ioo a' b', f x) + ENNReal.ofReal c * ENNReal.ofReal (b' - a')) +
          (∫⁻ x in Set.Ioi (1 : ℝ) \ Set.Ioo a' b', f x) := by ac_rfl
      _ ≤ (∫⁻ x in Set.Ioo a' b', g x) +
          (∫⁻ x in Set.Ioi (1 : ℝ) \ Set.Ioo a' b', g x) := add_le_add hIoo hDiff
  have hpos_add : 0 < ENNReal.ofReal c * ENNReal.ofReal (b' - a') :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne'
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hlt : j2Criterion primeSeq σ <
      j2Criterion primeSeq σ + ENNReal.ofReal c * ENNReal.ofReal (b' - a') :=
    ENNReal.lt_add_right (ne_of_lt (j2Criterion_primeSeq_lt_top σ hσ)) hpos_add.ne'
  exact lt_of_lt_of_le hlt htotal

end OMA.P_mo_151756

theorem OMA.solution : type_of% @OMA.S_mo_151756.main :=
  ⟨fun x hx n => OMA.P_mo_151756.part1 x hx n,
   ⟨OMA.P_mo_151756.primeSeq_isBeurling,
    fun _ hlam x => OMA.P_mo_151756.beurlingVal_le_finite hlam x,
    fun x hx => OMA.P_mo_151756.beurlingCount_primeSeq x hx,
    fun _ hlam =>
      ⟨fun hcount => OMA.P_mo_151756.beurlingCount_eq_floor_imp hlam hcount,
       fun h => h ▸ fun x hx => OMA.P_mo_151756.beurlingCount_primeSeq x hx⟩⟩,
   fun σ hσ =>
    ⟨OMA.P_mo_151756.j2Criterion_primeSeq_pos σ hσ,
     OMA.P_mo_151756.j2Criterion_primeSeq_lt_top σ hσ,
     fun lam hlam => OMA.P_mo_151756.j2Criterion_le σ hσ lam hlam,
     fun lam hlam =>
       ⟨fun heq => by
          by_contra hne
          exact ne_of_gt (OMA.P_mo_151756.j2Criterion_strict_lt σ hσ lam hlam hne) heq,
        fun h => h ▸ rfl⟩⟩⟩
