import OMAReductions.R_Erdos413_erdos_413_parts_i_R1_H2_R1

-- Reduction Erdos413.erdos_413.parts.i.R1.H2.R1.H2.R1 of step Erdos413.erdos_413.parts.i.R1.H2.R1.H2
-- Credit: @pRizz

/-!
Expand the exact tail average into squarefree moduli and split at the square
root of the block length. The hypotheses give separate bounds for the two
modulus ranges. The cutoff and residue exclusions are proved here.
-/

namespace OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R1_H2_R1

open Filter Finset
open scoped BigOperators Topology Nat

/-- The small-modulus part is eventually at most a quarter of the candidate count. -/
def H1 : Prop :=
  ∀ᶠ X : Nat in atTop,
    let k := 10 * Nat.log 2 (Nat.log 2 X) + 1
    let m := (Nat.factorial k)^2
    let U := m*(2*X)
    let cand := (Finset.Ico X (2*X)).filter fun t =>
      ∀ e ∈ Finset.Icc 1 k, Nat.Prime (m/e*t-1)
    let D := Finset.Ioc k (min (Nat.log 2 U) (Nat.log (k+1) U + Nat.log 2 (Nat.log 2 U)))
    let score := ∑ d ∈ D, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (d+1),
      let P := (Finset.range (U+1)).filter fun p => p.Prime ∧ k < p ∧ (d%p=0 ∨ k < d%p)
      ((d.primeFactors.filter (fun p => p ≤ k)).card.choose ij.1) *
        ∑ S ∈ (P.powersetCard ij.2).filter (fun S => (∏ p ∈ S, p)^2 ≤ X),
          ((cand.filter fun t => d ≤ Nat.log 2 (m*t) ∧ (∏ p ∈ S, p) ∣ m*t-d).card)
    4*score ≤ cand.card

/-- The large-modulus part has the same bound on arbitrarily large blocks. -/
def H2 : Prop :=
  ∀ Y : Nat, ∃ X : Nat,
    let k := 10 * Nat.log 2 (Nat.log 2 X) + 1
    let m := (Nat.factorial k)^2
    let U := m*(2*X)
    let cand := (Finset.Ico X (2*X)).filter fun t =>
      ∀ e ∈ Finset.Icc 1 k, Nat.Prime (m/e*t-1)
    let D := Finset.Ioc k (min (Nat.log 2 U) (Nat.log (k+1) U + Nat.log 2 (Nat.log 2 U)))
    let score := ∑ d ∈ D, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (d+1),
      let P := (Finset.range (U+1)).filter fun p => p.Prime ∧ k < p ∧ (d%p=0 ∨ k < d%p)
      ((d.primeFactors.filter (fun p => p ≤ k)).card.choose ij.1) *
        ∑ S ∈ (P.powersetCard ij.2).filter (fun S => ¬ (∏ p ∈ S, p)^2 ≤ X),
          ((cand.filter fun t => d ≤ Nat.log 2 (m*t) ∧ (∏ p ∈ S, p) ∣ m*t-d).card)
    Y ≤ X ∧ 4*score ≤ cand.card

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R1.H2 := by
  intro hsmall hlarge
  let factorialMod (k : Nat) : Nat := (Nat.factorial k)^2

  let ShortPrime (k t : Nat) : Prop :=
    ∀ e ∈ Icc 1 k, Nat.Prime (factorialMod k / e * t - 1)

  let large (k n : Nat) : Finset Nat := n.primeFactors.filter (fun p => k < p)

  have small_factors_eq {k t d : Nat} (hd0 : 0 < d) (hd : d < factorialMod k*t) :
      ((factorialMod k*t-d).primeFactors.filter (fun p => p ≤ k)) =
        (d.primeFactors.filter (fun p => p ≤ k)) := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors]
    have hdn : factorialMod k*t-d ≠ 0 := by omega
    constructor
    · rintro ⟨⟨hp,hdiff,_⟩,hle⟩
      have hm : p ∣ factorialMod k := by
        unfold factorialMod
        exact dvd_pow (Nat.dvd_factorial hp.pos hle) (by decide : (2:Nat) ≠ 0)
      have hn : p ∣ factorialMod k*t := hm.trans (dvd_mul_right _ _)
      have h := Nat.dvd_sub hn hdiff
      rw [Nat.sub_sub_self hd.le] at h
      exact ⟨⟨hp,h,hd0.ne'⟩,hle⟩
    · rintro ⟨⟨hp,hdiv,_⟩,hle⟩
      have hm : p ∣ factorialMod k := by
        unfold factorialMod
        exact dvd_pow (Nat.dvd_factorial hp.pos hle) (by decide : (2:Nat) ≠ 0)
      have hn : p ∣ factorialMod k*t := hm.trans (dvd_mul_right _ _)
      exact ⟨⟨hp,Nat.dvd_sub hn hdiv,hdn⟩,hle⟩

  have cardinal_split {k t d : Nat} (hd0 : 0 < d) (hd : d < factorialMod k*t) :
      (factorialMod k*t-d).primeFactors.card =
        ((d.primeFactors.filter (fun p => p ≤ k)).card) + (large k (factorialMod k*t-d)).card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (factorialMod k*t-d).primeFactors) (fun p => p ≤ k)
    rw [small_factors_eq hd0 hd] at h
    simpa only [large, not_le] using h.symm

  have large_card_le_log {k n : Nat} (hk : 1 ≤ k) (hn : 0 < n) :
      (large k n).card ≤ Nat.log (k+1) n := by
    have hle : (k+1)^((large k n).card) ≤ ∏ p ∈ large k n, p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod' fun p hp => (mem_filter.mp hp).2
    have hdiv : (∏ p ∈ large k n, p) ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
    exact Nat.le_log_of_pow_le (by omega) (hle.trans (Nat.le_of_dvd hn hdiv))

  have tail_card_bound {k t d : Nat} (hk : 1 ≤ k) (hd0 : 0 < d)
      (hd : d < factorialMod k*t) :
      (factorialMod k*t-d).primeFactors.card ≤
        (d.primeFactors.filter (fun p => p ≤ k)).card + Nat.log (k+1) (factorialMod k*t) := by
    rw [cardinal_split hd0 hd]
    have hlog : Nat.log (k+1) (factorialMod k*t-d) ≤ Nat.log (k+1) (factorialMod k*t) :=
      Nat.log_monotone (Nat.sub_le _ _)
    exact Nat.add_le_add_left ((large_card_le_log hk (by omega)).trans hlog) _

  have tail_choose_zero {k t d : Nat} (hk : 1 ≤ k) (hd0 : 0 < d)
      (hd : d < factorialMod k*t)
      (hcut : (d.primeFactors.filter (fun p => p ≤ k)).card + Nat.log (k+1) (factorialMod k*t) ≤ d) :
      (factorialMod k*t-d).primeFactors.card.choose (d+1) = 0 := by
    exact Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le ((tail_card_bound hk hd0 hd).trans hcut))

  have tail_vandermonde {k t d : Nat} (hd0 : 0 < d) (hd : d < factorialMod k*t) :
      (factorialMod k*t-d).primeFactors.card.choose (d+1) =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (d+1),
          ((d.primeFactors.filter (fun p => p ≤ k)).card.choose ij.1) *
            ((large k (factorialMod k*t-d)).card.choose ij.2) := by
    rw [cardinal_split hd0 hd, Nat.add_choose_eq]

  have short_mul_eq {k t e : Nat} (he : 1 ≤ e) (hek : e ≤ k) :
      e*(factorialMod k/e*t) = factorialMod k*t := by
    have hdiv : e ∣ factorialMod k := by
      unfold factorialMod
      exact dvd_pow (Nat.dvd_factorial he hek) (by decide : (2:Nat) ≠ 0)
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' hdiv]

  have square_lt_pow_two {n : Nat} (hn : 5 ≤ n) : n^2 < 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have hb : (n+1)^2 ≤ 2*n^2 := by
        have hnZ : (5:ℤ) ≤ (n:ℤ) := by exact_mod_cast hn
        have hx : ((n:ℤ)+1)^2 ≤ 2*(n:ℤ)^2 := by nlinarith only [hnZ, sq_nonneg ((n:ℤ)-2)]
        exact_mod_cast hx
      exact hb.trans_lt (by
        rw [pow_succ' (2:Nat) n]
        exact Nat.mul_lt_mul_of_pos_left ih (by decide : (0:Nat) < 2))

  have log_le_short_cofactor {k t e : Nat} (ht : 5 ≤ t) (he : 1 ≤ e) (hek : e ≤ k) :
      Nat.log 2 (factorialMod k*t) < factorialMod k/e*t := by
    let u := factorialMod k/e*t
    have heF : e ≤ Nat.factorial k := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial he hek)
    have heQ : e ≤ factorialMod k/e := by
      apply (Nat.le_div_iff_mul_le he).mpr
      unfold factorialMod
      simpa [pow_two] using Nat.mul_le_mul heF heF
    have hquo : 0 < factorialMod k/e := he.trans heQ
    have htu : t ≤ u := Nat.le_mul_of_pos_left _ hquo
    have hQu : factorialMod k/e ≤ u := Nat.le_mul_of_pos_right _ (by omega)
    have heu : e ≤ u := heQ.trans hQu
    have h5 : 5 ≤ u := ht.trans htu
    apply Nat.log_lt_of_lt_pow' (by omega : u ≠ 0)
    calc
      _ = e*u := (short_mul_eq he hek).symm
      _ ≤ u^2 := by simpa [pow_two] using Nat.mul_le_mul heu (le_refl u)
      _ < _ := square_lt_pow_two h5

  /- A large tail prime cannot share a short shift's nonzero residue. -/
  have no_short_collision {k t d e p : Nat} (ht : 5 ≤ t) (hshort : ShortPrime k t)
      (hd : d ≤ Nat.log 2 (factorialMod k*t)) (hkd : k < d)
      (he : 1 ≤ e) (hek : e ≤ k) (hp : p.Prime) (hkp : k < p)
      (hpd : p ∣ factorialMod k*t-d) : ¬ p ∣ d-e := by
    intro hcong
    have hnt : 0 < factorialMod k*t := by unfold factorialMod; positivity
    have hlogn : Nat.log 2 (factorialMod k*t) < factorialMod k*t := Nat.log_lt_self _ (by omega)
    have hpe : p ∣ factorialMod k*t-e := by
      have hh := Nat.dvd_add hpd hcong
      rwa [show (factorialMod k*t-d)+(d-e)=factorialMod k*t-e by omega] at hh
    let u := factorialMod k/e*t
    have hfac : factorialMod k*t-e = e*(u-1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, short_mul_eq he hek]
    rw [hfac] at hpe
    have hep : ¬p ∣ e := by
      intro hh
      have := Nat.le_of_dvd (by omega : 0 < e) hh
      omega
    have huP : (u-1).Prime := hshort e (mem_Icc.mpr ⟨he,hek⟩)
    have hp_eq : p=u-1 := (Nat.prime_dvd_prime_iff_eq hp huP).mp
      ((hp.dvd_mul.mp hpe).resolve_left hep)
    have hsmall : p ≤ d-e := Nat.le_of_dvd (by omega) hcong
    have hlarge : d < u := hd.trans_lt (log_le_short_cofactor ht he hek)
    omega

  have large_prime_residue {k t d p : Nat} (ht : 5 ≤ t) (hshort : ShortPrime k t)
      (hd : d ≤ Nat.log 2 (factorialMod k*t)) (hkd : k < d)
      (hp : p.Prime) (hkp : k < p) (hpd : p ∣ factorialMod k*t-d) :
      d % p = 0 ∨ k < d % p := by
    by_contra! h
    have he : 1 ≤ d % p := by omega
    have hdiv : p ∣ d-d%p := by
      rw [show d-d%p = p*(d/p) by have := Nat.mod_add_div d p; omega]
      exact dvd_mul_right _ _
    exact no_short_collision ht hshort hd hkd he h.2 hp hkp hpd hdiv

  let cutoff (X : Nat) := 10 * Nat.log 2 (Nat.log 2 X) + 1

  let blockMod (X : Nat) := factorialMod (cutoff X)

  let candidates (X : Nat) : Finset Nat :=
    (Ico X (2*X)).filter fun t =>
      ∀ d ∈ Icc 1 (cutoff X), Nat.Prime (blockMod X/d*t-1)

  let tailMoment (X t : Nat) : Nat :=
    ∑ d ∈ Ioc (cutoff X) (Nat.log 2 (blockMod X*t)),
      (blockMod X*t-d).primeFactors.card.choose (d+1)

  let allowed (k U d : Nat) : Finset Nat :=
    (range (U+1)).filter fun p => p.Prime ∧ k < p ∧ (d%p = 0 ∨ k < d%p)

  let smallCount (k d : Nat) := (d.primeFactors.filter (fun p => p ≤ k)).card

  have large_eq_allowed_filter {k t d U : Nat} (ht : 5 ≤ t) (hshort : ShortPrime k t)
      (hkd : k < d) (hd : d ≤ Nat.log 2 (factorialMod k*t)) (hu : factorialMod k*t ≤ U) :
      large k (factorialMod k*t-d) =
        (allowed k U d).filter (fun p => p ∣ factorialMod k*t-d) := by
    have ht0 : 0 < factorialMod k*t := by unfold factorialMod; positivity
    have hdV : d < factorialMod k*t := hd.trans_lt (Nat.log_lt_self _ ht0.ne')
    ext p
    simp only [large,allowed,mem_filter,mem_range,Nat.mem_primeFactors_of_ne_zero (show factorialMod k*t-d ≠ 0 by omega)]
    constructor
    · rintro ⟨⟨hprime,hdiv⟩,hkp⟩
      have hp := Nat.le_of_dvd (by omega : 0 < factorialMod k*t-d) hdiv
      exact ⟨⟨by omega,hprime,hkp,large_prime_residue ht hshort hd hkd hprime hkp hdiv⟩,hdiv⟩
    · rintro ⟨⟨_,hprime,hkp,_⟩,hdiv⟩
      exact ⟨⟨hprime,hdiv⟩,hkp⟩

  have allowed_powersets_eq {k U d m j : Nat} (hm : 0 < m) :
      ((allowed k U d).filter (fun p => p ∣ m)).powersetCard j =
        ((allowed k U d).powersetCard j).filter (fun S => (∏ p ∈ S, p) ∣ m) := by
    classical
    ext S
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨hsub,hcard⟩
      have hP : S ⊆ allowed k U d := hsub.trans (filter_subset _ _)
      have hP' : S ⊆ m.primeFactors := by
        intro p hp
        have hpp := (mem_filter.mp (mem_filter.mp (hsub hp)).1).2.1
        exact Nat.mem_primeFactors_of_ne_zero hm.ne' |>.mpr ⟨hpp,(mem_filter.mp (hsub hp)).2⟩
      exact ⟨⟨hP,hcard⟩,
        (Finset.prod_dvd_prod_of_subset _ _ id hP').trans (Nat.prod_primeFactors_dvd _)⟩
    · rintro ⟨⟨hsub,hcard⟩,hprod⟩
      exact ⟨fun p hp => mem_filter.mpr ⟨hsub hp,(dvd_prod_of_mem id hp).trans hprod⟩,hcard⟩

  have choose_large_eq_moduli {k U t d j : Nat} (ht : 5 ≤ t) (hshort : ShortPrime k t)
      (hkd : k < d) (hd : d ≤ Nat.log 2 (factorialMod k*t)) (hu : factorialMod k*t ≤ U) :
      (large k (factorialMod k*t-d)).card.choose j =
        ∑ S ∈ (allowed k U d).powersetCard j,
          if (∏ p ∈ S, p) ∣ factorialMod k*t-d then 1 else 0 := by
    have ht0 : 0 < factorialMod k*t := by unfold factorialMod; positivity
    have hdV : d < factorialMod k*t := hd.trans_lt (Nat.log_lt_self _ ht0.ne')
    rw [← card_powersetCard,large_eq_allowed_filter ht hshort hkd hd hu,
      allowed_powersets_eq (by omega),Finset.card_filter]

  have omega_le_log (n : Nat) (hn : 0 < n) : n.primeFactors.card ≤ Nat.log 2 n := by
    have hh : large 1 n = n.primeFactors := by
      apply filter_true_of_mem
      intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).one_lt
    simpa only [hh] using large_card_le_log (k := 1) le_rfl hn

  let blockUpper (X : Nat) := blockMod X*(2*X)

  let reducedUpper (X : Nat) :=
    Nat.log (cutoff X+1) (blockUpper X) + Nat.log 2 (Nat.log 2 (blockUpper X))

  have term_zero_above_reducedUpper {X t d : Nat} (ht : t ∈ candidates X)
      (hd0 : 0 < d) (hd : d ≤ Nat.log 2 (blockMod X*t)) (hlarge : reducedUpper X ≤ d) :
      (blockMod X*t-d).primeFactors.card.choose (d+1) = 0 := by
    have hkt : 1 ≤ cutoff X := by unfold cutoff; omega
    have hpos : 0 < blockMod X*t := by
      by_contra! h
      have hz : blockMod X*t = 0 := by omega
      simp [hz] at hd
      omega
    have hn := hd.trans_lt (Nat.log_lt_self _ hpos.ne')
    have htu : t ≤ 2*X := (mem_Ico.mp (mem_filter.mp ht).1).2.le
    have hmul : blockMod X*t ≤ blockUpper X := Nat.mul_le_mul_left _ htu
    have hd' : d ≤ Nat.log 2 (blockUpper X) := hd.trans (Nat.log_monotone hmul)
    apply tail_choose_zero hkt hd0 hn
    have hsmall : ((d.primeFactors.filter (fun p => p ≤ cutoff X)).card) ≤
        Nat.log 2 (Nat.log 2 (blockUpper X)) :=
      (card_filter_le _ _).trans ((omega_le_log d hd0).trans (Nat.log_monotone hd'))
    exact (Nat.add_le_add hsmall (Nat.log_monotone hmul)).trans (by simpa [reducedUpper, Nat.add_comm] using hlarge)

  let offsets (X : Nat) :=
    Ioc (cutoff X) (min (Nat.log 2 (blockUpper X)) (reducedUpper X))

  let blockSets (X d j : Nat) :=
    (allowed (cutoff X) (blockUpper X) d).powersetCard j

  let hitSet (X d : Nat) (S : Finset Nat) : Finset Nat :=
    (candidates X).filter fun t => (d ≤ Nat.log 2 (blockMod X*t)) ∧ (∏ p ∈ S, p) ∣ blockMod X*t-d

  let hits (X d : Nat) (S : Finset Nat) : Nat := (hitSet X d S).card

  let squarefreeAverage (X : Nat) : Nat :=
    ∑ d ∈ offsets X, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (d+1),
      (smallCount (cutoff X) d).choose ij.1 * ∑ S ∈ blockSets X d ij.2, hits X d S

  have window_properties {X t : Nat} (ht : t ∈ candidates X) :
      X ≤ t ∧ blockMod X*t ≤ blockUpper X ∧ ShortPrime (cutoff X) t := by
    obtain ⟨hI,hprime⟩ := mem_filter.mp ht
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hI
    exact ⟨hlo,Nat.mul_le_mul_left _ hhi.le,hprime⟩

  have trim {X t : Nat} (ht : t ∈ candidates X) :
      tailMoment X t =
        ∑ d ∈ offsets X, if (d ≤ Nat.log 2 (blockMod X*t)) then (blockMod X*t-d).primeFactors.card.choose (d+1) else 0 := by
    obtain ⟨_,hupper,_⟩ := window_properties ht
    have hlog : Nat.log 2 (blockMod X*t) ≤ Nat.log 2 (blockUpper X) := Nat.log_monotone hupper
    have hsub : (offsets X).filter (fun d => (d ≤ Nat.log 2 (blockMod X*t))) ⊆
        Ioc (cutoff X) (Nat.log 2 (blockMod X*t)) := by
      intro d hd
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp h₁).1,h₂⟩
    unfold tailMoment
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_subset hsub
    intro d hd hnot
    have ⟨hdk,hdl⟩ := mem_Ioc.mp hd
    have hlate : reducedUpper X ≤ d := by
      by_contra! h
      apply hnot
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hdk,le_min (hdl.trans hlog) h.le⟩,hdl⟩
    exact term_zero_above_reducedUpper ht (by omega) hdl hlate

  have expand_one {X t d : Nat} (hX : 5 ≤ X) (ht : t ∈ candidates X)
      (hkd : cutoff X < d) :
      (if (d ≤ Nat.log 2 (blockMod X*t)) then (blockMod X*t-d).primeFactors.card.choose (d+1) else 0) =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (d+1), ∑ S ∈ blockSets X d ij.2,
          if (d ≤ Nat.log 2 (blockMod X*t)) ∧ (∏ p ∈ S, p) ∣ blockMod X*t-d then
            (smallCount (cutoff X) d).choose ij.1 else 0 := by
    obtain ⟨hXt,hU,hshort⟩ := window_properties ht
    by_cases h : (d ≤ Nat.log 2 (blockMod X*t))
    · have hd : d ≤ Nat.log 2 (blockMod X*t) := h
      have ht0 : 0 < t := by omega
      have h0 : 0 < blockMod X*t := by unfold blockMod factorialMod; positivity
      have hdlt : d < blockMod X*t := hd.trans_lt (Nat.log_lt_self _ h0.ne')
      have hpos : 0 < d := by omega
      rw [if_pos h]
      change (factorialMod (cutoff X)*t-d).primeFactors.card.choose (d+1) = _
      rw [tail_vandermonde hpos hdlt]
      apply sum_congr rfl
      intro ij _
      change (smallCount (cutoff X) d).choose ij.1 *
        (large (cutoff X) (factorialMod (cutoff X)*t-d)).card.choose ij.2 = _
      rw [choose_large_eq_moduli (hX.trans hXt) hshort hkd hd hU,mul_sum]
      simp only [blockSets,h,true_and,blockMod,mul_ite,mul_one,mul_zero]
    · simp only [h,if_false,false_and,sum_const_zero]

  have exact_average (X : Nat) (hX : 5 ≤ X) :
      (∑ t ∈ candidates X, tailMoment X t) = squarefreeAverage X := by
    classical
    calc
      _ = ∑ t ∈ candidates X, ∑ d ∈ offsets X,
          if (d ≤ Nat.log 2 (blockMod X*t)) then (blockMod X*t-d).primeFactors.card.choose (d+1) else 0 := by
        apply sum_congr rfl
        intro t ht
        exact trim ht
      _ = _ := by
        unfold squarefreeAverage
        rw [sum_comm]
        apply sum_congr rfl
        intro d hd
        have hkd := (mem_Ioc.mp hd).1
        calc
          _ = ∑ t ∈ candidates X, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (d+1),
                ∑ S ∈ blockSets X d ij.2,
                  if (d ≤ Nat.log 2 (blockMod X*t)) ∧ (∏ p ∈ S, p) ∣ blockMod X*t-d then
                    (smallCount (cutoff X) d).choose ij.1 else 0 := by
            apply sum_congr rfl
            intro t ht
            exact expand_one hX ht hkd
          _ = _ := by
            rw [sum_comm]
            apply sum_congr rfl
            intro ij _
            rw [sum_comm, mul_sum]
            apply sum_congr rfl
            intro S _
            unfold hits hitSet
            rw [Finset.card_filter,mul_sum]
            simp only [mul_ite,mul_one,mul_zero]

  have assignment_iff_progression_average :
      OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R1.H2 ↔
        ∀ Y : Nat, ∃ X : Nat, max 5 Y ≤ X ∧ 2*squarefreeAverage X ≤ (candidates X).card := by
    change (∀ Y : Nat, ∃ X : Nat, Y ≤ X ∧
      2*(∑ t ∈ candidates X, tailMoment X t) ≤ (candidates X).card) ↔ _
    constructor
    · intro h Y
      obtain ⟨X,hX,havg⟩ := h (max 5 Y)
      exact ⟨X,hX,exact_average X ((le_max_left _ _).trans hX) ▸ havg⟩
    · intro h Y
      obtain ⟨X,hX,havg⟩ := h Y
      exact ⟨X,(le_max_right _ _).trans hX,(exact_average X ((le_max_left _ _).trans hX)).symm ▸ havg⟩

  let restrictedAverage (X : Nat) (P : Finset Nat → Prop) [DecidablePred P] : Nat :=
    ∑ d ∈ offsets X, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (d+1),
      (smallCount (cutoff X) d).choose ij.1 *
        ∑ S ∈ (blockSets X d ij.2).filter P, hits X d S

  have split_average (X : Nat) :
      squarefreeAverage X =
        restrictedAverage X (fun S => (∏ p ∈ S, p)^2 ≤ X) +
        restrictedAverage X (fun S => ¬ (∏ p ∈ S, p)^2 ≤ X) := by
    unfold squarefreeAverage restrictedAverage
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro ij _
    rw [← mul_add, sum_filter_add_sum_filter_not]

  have assignment_of_split
      (small : ∀ᶠ X : Nat in atTop,
        4*restrictedAverage X (fun S => (∏ p ∈ S, p)^2 ≤ X) ≤ (candidates X).card)
      (large : ∀ Y : Nat, ∃ X : Nat, Y ≤ X ∧
        4*restrictedAverage X (fun S => ¬ (∏ p ∈ S, p)^2 ≤ X) ≤ (candidates X).card) :
      OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R1.H2 := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp small
    apply assignment_iff_progression_average.mpr
    intro Y
    obtain ⟨X,hX,hlarge⟩ := large (max N (max 5 Y))
    have hsmall := hN X ((le_max_left _ _).trans hX)
    refine ⟨X,(le_max_right _ _).trans hX,?_⟩
    rw [split_average]
    omega
  exact assignment_of_split hsmall hlarge

end OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R1_H2_R1
