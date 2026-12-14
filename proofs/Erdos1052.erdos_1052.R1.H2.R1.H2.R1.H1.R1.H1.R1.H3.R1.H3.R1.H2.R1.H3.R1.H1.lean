import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

/-! Rank two in the higher dyadic branch. The initial Fermat-prime and rank-two size bounds
are due to BCtopics, PR #69530, commit 0a7fe8dae98f8ddd81687e01f368c066de90bbf4.
The forest mass bound, the unique binary carrier and the finite factor paths are given below. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R2

-- The Fermat membership proof adapts FermatKernel.mem_of_fermat_dvd from
-- the merged thin 8191/16381 branch, weakening its minimum-prime assumption.
theorem mem_of_fermat_dvd {n k t p : ℕ} {S : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 2622 ≤ z)
    (hk : 4 ≤ k) (ha : padicValNat 2 n = 2 ^ k * t) (ht : Odd t)
    (hp : p.Prime) (hmod : p % 3 = 2) (hF : p ∣ Nat.fermatNumber k) : p ∈ S := by
  have hn : n ≠ 0 := hu.2.ne'
  have hp2 : p ≠ 2 := fun e => (Nat.odd_fermatNumber k).not_two_dvd_nat (e ▸ hF)
  have hp5 : p ≠ 5 := by
    rintro rfl
    have hc := Nat.coprime_fermatNumber_fermatNumber (show 1 ≠ k by omega)
    have h1 := Nat.eq_one_of_dvd_coprimes hc (show 5 ∣ Nat.fermatNumber 1 by decide) hF
    omega
  have hdiv : p ∣ 1 + 2 ^ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two, ha, pow_mul, add_comm]
    exact hF.trans (by simpa [Nat.fermatNumber] using
      (Odd.nat_add_dvd_pow_add_pow (2 ^ 2 ^ k) 1 ht))
  let f (r : ℕ) := 1 + r ^ n.factorization r
  have balance : ∏ r ∈ n.primeFactors, f r = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu
  have hpn : p ∣ n := by
    have hfg := Finset.dvd_prod_of_mem f (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn⟩)
    rw [balance] at hfg
    exact (hp.dvd_mul.mp (hdiv.trans hfg)).resolve_left fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  by_contra hnot
  have hsimp (q : ℕ) (hq : q.Prime) (hneq : q ≠ 2) (hqn : q ∣ n) (hnotS : q ∉ S) :
      n.factorization q = 1 := by
    have hpos := hq.factorization_pos_of_dvd hn hqn
    have hle : ¬ 2 ≤ n.factorization q := fun e =>
      hnotS ((hS q).mpr ⟨hq, hneq, (hq.pow_dvd_iff_le_factorization hn).mpr e⟩)
    omega
  have h5not : 5 ∉ S := fun h => by have := hge 5 h; omega
  have hf5 : f 5 = 6 := by
    simp [f, hsimp 5 (by decide) (by decide) h5 h5not]
  have hfp : f p = 1 + p := by
    simp [f, hsimp p hp hp2 hpn hnot]
  have hsub : ({p, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
    · rw [Finset.mem_singleton.mp hq]
      exact Nat.mem_primeFactors.mpr ⟨by decide, h5, hn⟩
  have hpair := Finset.prod_dvd_prod_of_subset _ _ f hsub
  rw [Finset.prod_pair hp5, hfp, hf5, balance] at hpair
  have h9 : 9 ∣ 2 * n := (mul_dvd_mul (show 3 ∣ 1 + p by omega) (show 3 ∣ 6 by decide)).trans hpair
  have h9n : 9 ∣ n := (show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left h9
  have h3mem := (hS 3).mpr ⟨by decide, by decide, h9n⟩
  have := hge 3 h3mem
  omega


-- A prime factor of F_k has the form 1 + j * 2^(k+2).
-- The table covers all such integers up to the first new prime at 974849.
lemma small_factor_table :
    ∀ i : Fin 11, ∀ j : Fin (974848 / 2 ^ (i.val + 9) + 1),
      let k := i.val + 7
      let q := j.val * 2 ^ (i.val + 9) + 1
      2622 ≤ q → q ≤ 974848 → q % 3 = 2 → Nat.fermatNumber k % q = 0 →
        k = 12 ∧ q = 114689 := by
  decide +kernel

lemma small_factor {k q : ℕ} (hk : 7 ≤ k) (hp : q.Prime) (hlo : 2622 ≤ q)
    (hhi : q ≤ 974848) (h3 : q % 3 = 2) (hd : q ∣ Nat.fermatNumber k) :
    k = 12 ∧ q = 114689 := by
  obtain ⟨j, hj⟩ := Nat.fermat_primeFactors_one_lt k q (by omega) hp hd
  have hjpos : 1 ≤ j := by
    by_contra! h
    have : j = 0 := by omega
    simp [this] at hj
    omega
  have hkhi : k < 18 := by
    by_contra! h
    have hpow : 2 ^ 20 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hprod := Nat.mul_le_mul hjpos hpow
    norm_num at hprod
    omega
  let i : Fin 11 := ⟨k - 7, by omega⟩
  have hi : i.val + 7 = k := by dsimp [i]; omega
  have hi' : i.val + 9 = k + 2 := by omega
  have hjhi : j < 974848 / 2 ^ (i.val + 9) + 1 := by
    rw [hi']
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    omega
  have h := small_factor_table i ⟨j, hjhi⟩
  dsimp only at h
  rw [hi, hi', ← hj] at h
  exact h hlo hhi h3 (Nat.mod_eq_zero_of_dvd hd)

lemma large_factor_twelve :
    Nat.Prime 26017793 ∧ 26017793 % 3 = 2 ∧ 26017793 ∣ Nat.fermatNumber 12 := by
  exact ⟨by norm_num1, by decide, by decide +kernel⟩

lemma rank_two_min_bound {S : Finset ℕ} {z q : ℕ}
    (hcard : S.card = 2) (hz : z ∈ S) (hq : q ∈ S)
    (hzhi : z < 250100) (hqlo : 974849 ≤ q)
    (hmass : 2501 / 2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ))) :
    z ≤ 12662 := by
  have hne : z ≠ q := by omega
  have hsub : ({z, q} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hz
    · exact hq
  have hpair : ({z, q} : Finset ℕ) = S := Finset.eq_of_subset_of_card_le hsub (by simp [hcard, hne])
  rw [← hpair, Finset.prod_pair hne] at hmass
  by_contra! hzlo
  have hz' : (12663 : ℚ) ≤ z := by exact_mod_cast hzlo
  have hq' : (974849 : ℚ) ≤ q := by exact_mod_cast hqlo
  have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 5) (by norm_num) hz'
  have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 5) (by norm_num) hq'
  have hbound : (1 + 5 / (z : ℚ)) * (1 + 5 / (q : ℚ)) ≤
      (1 + 5 / 12663) * (1 + 5 / 974849) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  exact (not_lt_of_ge (hbound.trans (by norm_num : (1 + 5 / 12663 : ℚ) *
    (1 + 5 / 974849) ≤ 2501 / 2500))) hmass


-- Take a = 2^k t with t odd. A prime that is 2 mod 3 divides F_k, and all
-- such primes must occur in S. The only small possibility has k = 12,
-- when F_k also has the larger prime factor 26017793.
theorem large_fermat_prime {n : ℕ} {S : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n) (h5 : 5 ∣ n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 2622 ≤ z)
    (hpos : 0 < padicValNat 2 n) (h128 : 128 ∣ padicValNat 2 n) :
    ∃ q ∈ S, 974849 ≤ q ∧ q % 3 = 2 ∧ q ∣ 2 ^ padicValNat 2 n + 1 := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat hpos
  obtain ⟨k, t, ht, ha⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
  have hk : 7 ≤ k := by
    by_contra! h
    obtain ⟨u, hu'⟩ := ht
    interval_cases k <;> norm_num at ha <;> omega
  have hseed : Nat.fermatNumber k ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [ha, pow_mul]
    simpa [Nat.fermatNumber] using ht.nat_add_dvd_pow_add_pow (2 ^ 2 ^ k) 1
  have hmod : Nat.fermatNumber k % 3 = 2 := by
    obtain ⟨j, heq⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    rw [heq, Nat.fermatNumber, pow_add, pow_one, mul_comm, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨p, hp, hd, h3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ hmod
  have hm := mem_of_fermat_dvd hu h2 h5 hS hge (by omega : 4 ≤ k) ha ht hp h3 hd
  by_cases hbig : 974849 ≤ p
  · exact ⟨p, hm, hbig, h3, hd.trans hseed⟩
  obtain ⟨rfl, rfl⟩ := small_factor hk hp (hge p hm) (by omega) h3 hd
  obtain ⟨hl, hl3, hld⟩ := large_factor_twelve
  exact ⟨26017793, mem_of_fermat_dvd hu h2 h5 hS hge (by decide : 4 ≤ 12) ha ht hl hl3 hld,
    by decide, hl3, hld.trans hseed⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R2

/-! A dyadic prime leaf forced by a kernel consisting of one small minimum and one large prime. -/
namespace OMA.HigherPair
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

def First (z q : ℕ) : Prop :=
  q+1=2*z ∨ q+1=4*z ∨ (z<3200 ∧ q+1=8*z)

def weight (z u : ℕ) : ℚ :=
  if u=z then 1/9500 else if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)

theorem fiber_bound {z u : ℕ} (zlo : 2622≤z) (hu : 3≤u) (h3 : u%3≠0) (Q : Finset ℕ)
    (hQ : ∀q∈Q, ¬First z q ∧ (q+1)%3=2 ∧ ∃k, 1≤k ∧ q+1=2^k*u) :
    ∏q∈Q, (((q:ℚ)+1)/((q:ℚ)-1)) ≤ 1+weight z u := by
  by_cases e : u=z
  · subst u
    have shifted (j c : ℕ) (ec : 2^j=c) (clo : 12800≤c*z) (nc : (c*z)%3≠0)
        (skip : ∀ q∈Q, ∀ k, 1≤k → q+1=2^k*z → j<k) :
        (∏q∈Q, (((q:ℚ)+1)/((q:ℚ)-1))) ≤ 1+1/9500 := by
      have tail := fiber3 (u:=c*z) ((by decide : 3≤12800).trans clo) nc Q (by
        intro q hq
        obtain ⟨_,res,k,hk,eq⟩ := hQ q hq
        have jk := skip q hq k hk eq
        refine ⟨res,k-j,by omega,?_⟩
        calc q+1=2^((k-j)+j)*z := by rwa [show k-j+j=k by omega]
             _ = 2^(k-j)*(c*z) := by rw [pow_add,ec]; ring)
      refine tail.trans ?_
      have large : (12800:ℚ)≤((c*z:ℕ):ℚ) := by exact_mod_cast clo
      split_ifs
      · apply add_le_add_right
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      · apply add_le_add_right
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
    rw [weight,if_pos rfl]
    by_cases large : 3200≤z
    · apply shifted 2 4 (by decide) (by omega) (by omega)
      intro q hq k hk eq
      have no := (hQ q hq).1
      by_contra! small
      interval_cases k
      · exact no (Or.inl (by simpa using eq))
      · exact no (Or.inr (Or.inl (by simpa using eq)))
    · apply shifted 3 8 (by decide) (by omega) (by omega)
      intro q hq k hk eq
      have no := (hQ q hq).1
      by_contra! small
      interval_cases k
      · exact no (Or.inl (by simpa using eq))
      · exact no (Or.inr (Or.inl (by simpa using eq)))
      · exact no (Or.inr (Or.inr ⟨by omega,by simpa using eq⟩))
  · simpa [weight,e] using fiber3 hu h3 Q (fun q hq => (hQ q hq).2)

private theorem reciprocal_cap {z r : ℕ} (lo : 2622≤z) (hi : 974849≤r)
    (ne : z≠r) :
    (∏t∈({z,r}:Finset ℕ),((t:ℚ)/(t-1))) ≤ 1+1/(z:ℚ)+1/500000 := by
  rw [prod_pair ne]
  have zl : (2622:ℚ)≤z := by exact_mod_cast lo
  have rl : (974849:ℚ)≤r := by exact_mod_cast hi
  have zpos : 0<(z:ℚ) := by linarith
  have zden : 0<(z:ℚ)-1 := by linarith
  have rden : 0<(r:ℚ)-1 := by linarith
  have ez : (z:ℚ)/(z-1)=1+1/(z:ℚ)+1/(z*(z-1)) := by field_simp; ring
  have er : (r:ℚ)/(r-1)=1+1/((r:ℚ)-1) := by field_simp; ring
  have zcap : (z:ℚ)/(z-1)≤2622/2621 := by rw [div_le_iff₀ zden]; linarith
  have dr : 1/((r:ℚ)-1)≤1/974848 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have dz : 1/((z:ℚ)*(z-1))≤1/(2622*2621) := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact mul_le_mul zl (by linarith) (by norm_num) zpos.le
  have cross := mul_le_mul zcap dr (by positivity) (by norm_num : (0:ℚ)≤2622/2621)
  rw [er,mul_add,mul_one]
  linarith

theorem weighted_mass {z r : ℕ} (zp : z.Prime) (rp : r.Prime) (lo : 2622≤z) (zr : z<r)
    (hi : 974849≤r) (U : Finset ℕ)
    (smooth : ∀u∈U,u≠0 ∧ u≠1 ∧ ∀d,d.Prime → d∣u → d∈({z,r}:Finset ℕ)) :
    ∑u∈U,weight z u ≤ 1/9100 := by
  let T := U.erase z
  have only (u : ℕ) (hu : u∈T) : u≠z ∧ u∈U := mem_erase.mp hu
  have hpr : ∀d∈({z,r}:Finset ℕ),d.Prime ∧ 2622≤d := by
    intro d hd
    rcases mem_insert.mp hd with e|e
    · exact e ▸ ⟨zp,lo⟩
    · exact (mem_singleton.mp e) ▸ ⟨rp,lo.trans zr.le⟩
  have low (u : ℕ) (hu : u∈T) : 2622≤u := by
    obtain ⟨nz,one,fac⟩ := smooth u (only u hu).2
    exact (hpr _ (fac _ (Nat.minFac_prime one) (Nat.minFac_dvd u))).2.trans
      (Nat.minFac_le (Nat.pos_of_ne_zero nz))
  have one : 1∉T := fun h => (smooth 1 (only 1 h).2).2.1 rfl
  have absent : z∉T := by simp [T]
  have recips := smooth_recip ({z,r}:Finset ℕ) (fun d hd => (hpr d hd).1) (insert 1 (insert z T)) (by
    intro u hu
    rcases mem_insert.mp hu with rfl | rest
    · exact ⟨one_ne_zero,fun _ pp h => (pp.not_dvd_one h).elim⟩
    rcases mem_insert.mp rest with rfl | h
    · refine ⟨zp.ne_zero, fun d pp hits => ?_⟩
      exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pp zp).mp hits))
    · exact ⟨(smooth u (only u h).2).1,(smooth u (only u h).2).2.2⟩)
  have cap := reciprocal_cap lo hi zr.ne
  rw [sum_insert (by simp [one,show 1≠z by omega]), sum_insert absent] at recips
  norm_num only [Nat.cast_one,div_one] at recips
  have mass : (∑u∈T,1/(u:ℚ)) ≤ 1/500000 := by linarith
  have each : (∑u∈T,weight z u) ≤ ∑u∈T,4/3*(3*(2622:ℚ)/(3*2622-4))*(1/(u:ℚ)) := by
    apply sum_le_sum
    intro u hu
    rw [weight,if_neg (only u hu).1]
    exact xw_le (c:=2622) (by decide) (low u hu)
  rw [←mul_sum] at each
  have both : (∑u∈U,weight z u) ≤ 1/9500+∑u∈T,weight z u := by
    by_cases h : z∈U
    · rw [← Finset.add_sum_erase U (weight z) h]
      simp [weight,T]
    · simp [T,Finset.erase_eq_of_notMem h]
  linarith

end OMA.HigherPair

/-! The Graham path estimate of the registered C11 module, using the 7927-specific
fiber bound. The changed bound applies only to actual prime leaves. -/

namespace OMA.HigherPair
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

private theorem pair_leaf {z : ℕ} (zlo : 2622≤z) {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, weight z u ≤ D)
    (L : Finset ℕ) (avoid : ∀q∈L,¬First z q)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ weight z u := fun u hu' => by
    have huq : (3 : ℚ) ≤ u := by exact_mod_cast (h3 u hu').1
    unfold weight
    split_ifs
    · norm_num
    · exact div_nonneg (by norm_num) (by linarith)
    · exact div_nonneg (by norm_num) (by linarith)
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + weight z u)
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber_bound zlo (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨avoid q hqL, (hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => weight z u) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + weight z u) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, weight z u := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

theorem pair_master {z m K K' : ℕ} {N P : Finset ℕ} (zlo : 2622≤z) (avoid : ∀q∈P,¬First z q) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, weight z u ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine pair_leaf zlo (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _
      (fun q hq => avoid q (hLP _ (Finset.mem_filter.mp hq).1)) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    refine mersenne_bound11 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

end OMA.HigherPair

/-! Excluding two ordinary suppliers changes the Graham predecessor weights at 19 and 991.
The universal master inequality and the other fixed predecessor estimates are those of
the registered C7, C11 and C16 reductions. -/
namespace OMA.HigherPair
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

private theorem floor7927 {p : ℕ} (hp : p.Prime) (hd : 7927∣p+1)
    (hmin : ∀r : ℕ,r.Prime → r≠2 → r∣p+1 → 65≤r) : 1014655≤p := by
  obtain ⟨e,m,odd,form⟩ := split_odd hp (by intro eq; subst p; norm_num at hd) (by decide) hd
  have positive : 1≤2^e := Nat.one_le_two_pow
  by_contra! top
  by_cases unit : m=1
  · subst m
    rw [mul_one] at form
    have e6 : e<6 := by
      by_contra! more
      have pow := Nat.pow_le_pow_right (by decide : 0<2) more
      change 64≤2^e at pow
      clear * - form pow top
      omega
    have tab : ∀k∈Finset.range 6,∃d∈({3,5,29,83}:Finset ℕ),
        1<d ∧ d<15854*2^k-1 ∧ d∣15854*2^k-1 := by decide +kernel
    have eq : 15854*2^e-1=p := by clear * - form; omega
    have h:=tab e (Finset.mem_range.mpr e6)
    rw [eq] at h
    obtain ⟨d,_,lo,hi,hit⟩ := h
    rcases (Nat.dvd_prime hp).mp hit with h|h <;> omega
  · obtain ⟨r,k,rp,neq,rfl,hk⟩ := odd_prime_factor odd unit
    have hit : r∣p+1 := ⟨2*7927*2^e*k,by rw [form]; ring⟩
    have amin := hmin r rp neq hit
    have lower : r≤2^e*(r*k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ positive)
    generalize 2^e*(r*k)=j at form lower
    clear * - amin form lower top
    omega

theorem exclude {z m K K' : ℕ} {N P : Finset ℕ} (zlo : 2622≤z) (avoid : ∀q∈P,¬First z q) (hP : ∀p∈P,p.Prime ∧ p≠2)
    (large : ∀z∈N,z.Prime ∧ 2622≤z) (geom : ∀z∈N,N.card+3≤z)
    (mass : ∀ U : Finset ℕ, (∀u∈U,u≠0 ∧ u≠1 ∧ ∀d,d.Prime → d∣u → d∈N) →
      ∑u∈U,weight z u ≤ 1/9100)
    (hK : ∀c : ℕ,c.Prime → c∣K → c∈N) (hKr : (K':ℚ)/K≤1+1/(2097*2100))
    (E : (2^m+1)*K'*(∏p∈P,(p+1))=2^(m+1)*K*(∏p∈P,p)) (hm : 20 ≤ m)
    (T3 : ∀p∈P,3∣p+1 → p=5) (T5 : ∀p∈P,5∣p+1 → p=19)
    (T7 : ∀p∈P,7∣p+1 → p=223) (T31 : ∀p∈P,31∣p+1 → p=991)
    (T223 : ∀p∈P,223∣p+1 → p=1783) (h127 : 127∉P)
    (donor19 : ∀p∈P,19∣p+1 → 34959≤p)
     : False := by
  have hN : ∀z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z := fun z hz =>
    ⟨(large z hz).1,by have := (large z hz).2; omega,geom z hz⟩
  have hNb : ∀z∈N,2100≤z := fun z hz => le_trans (by decide) (large z hz).2
  obtain ⟨_,_,_,_,_,S4b,_,_⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) else
      if p = 5 then 6 / 5 * (20 / 19 * (34960 / 34958)) else
      if p = 19 then 20 / 19 * (34960 / 34958) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) else
      if p = 7927 then 7928 / 7927 * (1014656 / 1014654) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (34960 / 34958)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (34960 / 34958) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (1014656 / 1014654) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine pair_master zlo avoid hP hN hK hKr hNb (1/9100) (by norm_num) mass E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge := donor19 p hp hd
      rw [b19]
      exact step_ge (t := 34959) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      by_cases ep : p=7927
      · subst p
        rw [b991,b7927]
        norm_num
      · have hge := T991c (hP p hp).1 hd
          (S4b 991 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp)
          (fun r hr r2 hit => if mr : r∈N then (by decide : 991≤2622).trans (large r mr).2
            else hmin r hr r2 mr hit) ep
        rw [b991]
        exact step_ge (t:=126847) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7927 : c = 7927
    · subst e7927
      have hge := floor7927 (hP p hp).1 hd (fun r hr r2 hit =>
        if mr : r∈N then (by decide : 65≤2622).trans (large r mr).2
        else (by decide : 65≤7927).trans (hmin r hr r2 mr hit))
      rw [b7927]
      exact step_ge (t := 1014655) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num


end OMA.HigherPair

/-! The dyadic leaf occurs in the actual unitary-perfect support. -/
namespace OMA.HigherPair
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

theorem unavoidable {n z r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (pair : S=({z,r}:Finset ℕ)) (lo : 2622≤z) (zr : z<r) (hi : 974849≤r)
    (geom : ∀p∈S,S.card+3≤p)
    (adm : ∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ)))≤2101/2097)
    (hm : 20≤padicValNat 2 n)
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 →
      q∈([2,3,5,7,19,31,223,991,1783]:List ℕ))
    (known : ∀q∈([3,5,7,19,31,223,991,1783]:List ℕ),q∣n) :
    ∃q∈n.primeFactors,n.factorization q=1 ∧ First z q := by
  have zp := ((hS z).mp (pair ▸ (by simp : z∈({z,r}:Finset ℕ)))).1
  have rp := ((hS r).mp (pair ▸ (by simp : r∈({z,r}:Finset ℕ)))).1
  have big (q : ℕ) (hq : q∈S) : 2622≤q := by
    rw [pair] at hq
    rcases mem_insert.mp hq with eq|eq
    · exact eq ▸ lo
    · exact (mem_singleton.mp eq) ▸ lo.trans zr.le
  have large (q : ℕ) (hq : q∈S) := And.intro ((hS q).mp hq).1 (big q hq)
  have low (q : ℕ) (hq : q∈S) := (by decide : 2100≤2622).trans (big q hq)
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1≤20).trans hm)
  obtain ⟨K,K',P,pr,pK,_,ratio,E,mem⟩ := setup7 hn hS h2
  have ad (q : ℕ) (hq : q∈S) : q.Prime ∧ 128≤q ∧ S.card+3≤q :=
    ⟨(large q hq).1,(by decide : 128≤2622).trans (big q hq),geom q hq⟩
  have upper := ratio.trans (kk_bound subset_rfl low (adm_hY ad adm))
  have ns (q : ℕ) (hq : q<2100) : q∉S := fun h => (not_le_of_gt hq) (low q h)
  have inside {p : ℕ} (pp : p.Prime) (pd : p∣n) (lt : p<2100) (p2 : p≠2) : p∈P :=
    (mem p).mpr ⟨pp,p2,pd,ns p lt⟩
  obtain ⟨closure,_,uniq,_,_,nosquare,_,_⟩ := facts pr pK E
  have fixed (q t : ℕ) (qp : q.Prime) (tp : t.Prime) (q2 : q≠2) (t2 : t≠2)
      (ql : q<2100) (tl : t<2100) (tn : t∣n) (edge : q∣t+1) :
      ∀p∈P,q∣p+1 → p=t :=
    fun p hp h => uniq q qp q2 (ns q ql) p hp t (inside tp tn tl t2) h edge
  have t3 := fixed 3 5 (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (known 5 (by decide)) (by decide)
  have t5 := fixed 5 19 (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (known 19 (by decide)) (by decide)
  have t7 := fixed 7 223 (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (known 223 (by decide)) (by decide)
  have t31 := fixed 31 991 (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (known 991 (by decide)) (by decide)
  have t223 := fixed 223 1783 (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (known 1783 (by decide)) (by decide)
  have nt : 127∉P := fun h => (by decide : 127∉([2,3,5,7,19,31,223,991,1783]:List ℕ))
    (small 127 (pr _ h).1 ((mem _).mp h).2.2.1 (by decide))
  by_contra absent
  have avoid (q : ℕ) (hq : q∈P) : ¬First z q := by
    intro first
    obtain ⟨qp,q2,div,notS⟩ := (mem q).mp hq
    have pos := qp.factorization_pos_of_dvd hn.2.ne' div
    have no : ¬2≤n.factorization q := fun e =>
      notS ((hS q).mpr ⟨qp,q2,(qp.pow_dvd_iff_le_factorization hn.2.ne').mpr e⟩)
    exact absent ⟨q,qp.mem_primeFactors div hn.2.ne',by clear * - pos no; omega,first⟩
  apply exclude lo avoid pr large geom (by rw [pair]; exact weighted_mass zp rp lo zr hi) pK upper E hm t3 t5 t7 t31 t223 nt
  intro p hp hit
  have p1899 : 1899≤p := by
    by_contra! psmall
    have opt := small p (pr _ hp).1 ((mem p).mp hp).2.2.1 psmall
    clear * - opt hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at opt
    rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hit
  apply T19a (pr _ hp).1 hit (nosquare 19 (by decide) (by decide) (ns 19 (by decide)) p hp) _
    ((by decide : 152≤1899).trans p1899) (fun e => (by decide : ¬1899≤607) (e ▸ p1899))
  intro d dp d2 edge
  by_cases lb : 920≤d
  · exact Or.inr (Or.inr lb)
  have ds := Nat.lt_of_not_ge lb
  have dm := closure d dp d2 (ns _ (ds.trans (by decide : 920<2100))) p hp edge
  have opt := small d dp ((mem d).mp dm).2.2.1 (ds.trans (by decide : 920<1899))
  have different (c : ℕ) (lt : c<1899) (eq : p=c) : False :=
    (Nat.not_le_of_gt lt) (eq ▸ p1899)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opt
  rcases opt with e|e|e|e|e|e|e|e|e
  · exact (d2 e).elim
  · exact (different 5 (by decide) (t3 p hp (e ▸ edge))).elim
  · exact (different 19 (by decide) (t5 p hp (e ▸ edge))).elim
  · exact (different 223 (by decide) (t7 p hp (e ▸ edge))).elim
  · exact Or.inl e
  · exact (different 991 (by decide) (t31 p hp (e ▸ edge))).elim
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (e ▸ (by decide : 920≤991)))
  · exact Or.inr (Or.inr (e ▸ (by decide : 920≤1783)))

end OMA.HigherPair

/-! An actual simple prime of 2-adic successor exponent at most three for every rank-two H3 support.
The large Fermat prime and the earlier size window are due to @BCtopics, PR #69530. -/
namespace OMA.HigherPair
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R2 (large_fermat_prime rank_two_min_bound)

def Outcome (n z : ℕ) (S : Finset ℕ) : Prop :=
  ∃ r∈S, S=({z,r}:Finset ℕ) ∧ 974849≤r ∧ r%3=2 ∧ r∣2^padicValNat 2 n+1 ∧
    z≤12662 ∧ ∃q∈n.primeFactors, n.factorization q=1 ∧ First z q ∧
      (z%3=1 → q+1=2*z ∨ (z<3200 ∧ q+1=8*z)) ∧ (z%3=2 → q+1=4*z)

theorem registered_pair {n z : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (mz : z∈S)
    (lo : 2622≤z) (up : z<250100) (minz : ∀p∈S,z≤p) (paircard : S.card=2)
    (geo : ∀p∈S,128≤p ∧ S.card+3≤p)
    (adm : (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097)
    (thick : 2501/2500<(∏p∈S,(1+5/(p:ℚ)))) (h128 : 128∣padicValNat 2 n)
    (allN : ∀N : Finset ℕ,S⊆N → (∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏p∈N,(((p:ℚ)+1)/((p:ℚ)-2-N.card)))≤2101/2097 →
      (∃p∈N,p∣2^(padicValNat 2 n)+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p))
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 →
      q∈([2,3,5,7,19,31,223,991,1783]:List ℕ))
    (known : ∀q∈([3,5,7,19,31,223,991,1783]:List ℕ),q∣n) : Outcome n z S := by
  have pos : 0<padicValNat 2 n := by
    by_contra! no
    have az : padicValNat 2 n=0 := Nat.eq_zero_of_le_zero no
    obtain ⟨p,hp,hit,_⟩ := (allN S Subset.rfl (fun p hp => ⟨((hs p).mp hp).1,geo p hp⟩) adm).1
    rw [az] at hit
    have p2 : p≤2 := Nat.le_of_dvd (by decide : 0<2) hit
    have gp := (geo p hp).1
    clear * - gp p2
    omega
  have hm : 20≤padicValNat 2 n := (by decide : 20≤128).trans (Nat.le_of_dvd pos h128)
  obtain ⟨r,mr,large,rclass,root⟩ := large_fermat_prime hn (known 5 (by decide)) hs
    (fun p hp => lo.trans (minz p hp)) pos h128
  have zr : z<r := up.trans_le ((by decide : 250100≤974849).trans large)
  have eq : ({z,r}:Finset ℕ)=S := Finset.eq_of_subset_of_card_le
    (by intro p hp; rcases mem_insert.mp hp with e|e
        · exact e ▸ mz
        · exact (mem_singleton.mp e) ▸ mr) (by simp [zr.ne,paircard])
  have bound := rank_two_min_bound paircard mz mr up large thick
  obtain ⟨q,hq,one,first⟩ := unavoidable hn hs eq.symm lo zr large
    (fun p hp => (geo p hp).2) adm hm small known
  refine ⟨r,mr,eq.symm,large,rclass,root,bound,q,hq,one,first,?_⟩
  have qp := Nat.prime_of_mem_primeFactors hq
  have q3 : q≠3 := by
    rcases first with h|h|⟨_,h⟩ <;> clear * - z h lo <;> omega
  have non : ¬3∣q := fun h => q3 ((Nat.prime_dvd_prime_iff_eq (by decide) qp).mp h).symm
  rcases first with h|h|⟨cut,h⟩
  · refine ⟨fun _ => Or.inl h,fun hc => False.elim (non ?_)⟩
    clear * - h hc
    omega
  · refine ⟨fun hc => False.elim (non ?_),fun _ => h⟩
    clear * - h hc
    omega
  · refine ⟨fun _ => Or.inr ⟨cut,h⟩,fun hc => False.elim (non ?_)⟩
    clear * - h hc
    omega

end OMA.HigherPair

/-! Physical rules for checking finite divisibility paths in a rank-two support. -/
namespace OMA.HigherPair
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1 (block_dvd unique_supply binary_phase)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

def shell (z b : ℕ) := (z^(2^b)+1)/2

def Regular (z p : ℕ) : Prop :=
  p≠2 ∧ p≠z ∧ (p<974849 ∨ p%3≠2 ∨ ¬256∣p-1)
instance (z p : ℕ) : Decidable (Regular z p) := by unfold Regular; infer_instance

def fixed : List (ℕ×ℕ) := [(3,5),(5,19),(7,223),(31,991),(223,1783)]
def smallPrimes : List ℕ := [2,3,5,7,19,31,223,991,1783]

structure Ledger (n z b : ℕ) : Prop where
  root : shell z b ∣ n
  above : ∀p∈(shell z b).primeFactors,z<p
  small : ∀p,p.Prime → p∣n → p<1899 → p∈smallPrimes
  next : ∀ p c,p.Prime → p∣n → Regular z p → c.Prime → c≠2 → c∣p+1 → c∣n
  used : ∀ p c s,p.Prime → p∣n → Regular z p → c.Prime → s.Prime → (c,s)∈fixed →
    p≠s → c∣p+1 → False
  sq : ∀ p c,p.Prime → p∣n → Regular z p → c.Prime → c≠2 → c<1899 → c^2∣p+1 → False

theorem ledger {n z r b : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (pair : S=({z,r}:Finset ℕ)) (lo : 2622≤z) (hi : 974849≤r)
    (three : r%3=2) (phase : 256∣r-1)
    (small : ∀p,p.Prime → p∣n → p<1899 → p∈smallPrimes)
    (known : ∀p∈([3,5,7,19,31,223,991,1783]:List ℕ),p∣n)
    (md : shell z b∣n) (ab : ∀p∈(shell z b).primeFactors,z<p) : Ledger n z b := by
  have alone (p : ℕ) (pp : p.Prime) (div : p∣n) (reg : Regular z p) : n.factorization p=1 := by
    have neq : p≠r := by
      rintro rfl
      rcases reg.2.2 with h|h|h
      · exact (Nat.not_le_of_gt h) hi
      · exact h three
      · exact h phase
    have noMem : p∉S := by
      rw [pair]
      simp [reg.2.1,neq]
    have p2 (h : p^2∣n) : p=2 := by
      by_contra no
      exact noMem ((hs p).mpr ⟨pp,no,h⟩)
    have sq : ¬2≤n.factorization p := fun h => reg.1 (p2 ((pp.pow_dvd_iff_le_factorization hn.2.ne').mpr h))
    have pos := pp.factorization_pos_of_dvd hn.2.ne' div
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge sq)) pos
  have little (p : ℕ) (pp : p.Prime) (odd : p≠2) (pd : p∣n) (lt : p<1899) :
      n.factorization p=1 := alone p pp pd ⟨odd,by clear * - lo lt; omega, Or.inl (lt.trans (by decide))⟩
  have block (p : ℕ) (pp : p.Prime) (pd : p∣n) (reg : Regular z p) : p+1∣2*n := by
    have dv := Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q)
      (pp.mem_primeFactors pd hn.2.ne')
    rw [prod_eq_two_mul hn,alone p pp pd reg,pow_one,Nat.add_comm] at dv
    exact dv
  refine ⟨md,ab,small,?_,?_,?_⟩
  · intro p c pp pd reg cp c2 hit
    exact ((Nat.coprime_primes cp Nat.prime_two).mpr c2).dvd_of_dvd_mul_left (hit.trans (block p pp pd reg))
  · intro p c s pp pd reg cp sp row diff hit
    have verify : ∀e∈fixed, e.1≠2 ∧ e.2≠2 ∧ e.1<1899 ∧ e.2<1899 ∧
        e.1∣e.2+1 ∧ e.1∈([3,5,7,19,31,223,991,1783]:List ℕ) ∧
        e.2∈([3,5,7,19,31,223,991,1783]:List ℕ) := by decide +kernel
    obtain ⟨c2,s2,cl,sl,edge,cn,sn⟩ := verify (c,s) row
    have cdiv := known c cn
    have sdiv := known s sn
    have oneS := little s sp s2 sdiv sl
    have oneC := little c cp c2 cdiv cl
    have oneP := alone p pp pd reg
    exact unique_supply hn cp c2 oneC (sp.mem_primeFactors sdiv hn.2.ne') (pp.mem_primeFactors pd hn.2.ne')
      diff (by rwa [oneS,pow_one]) (by rwa [oneP,pow_one])
  · intro p c pp pd reg cp c2 cl hit
    have both := ((Nat.coprime_primes cp Nat.prime_two).mpr c2).pow_left 2
    have cm := (hs c).mpr ⟨cp,c2,both.dvd_of_dvd_mul_left (hit.trans (block p pp pd reg))⟩
    rw [pair] at cm
    rcases mem_insert.mp cm with e|e
    · clear * - cl lo e; omega
    · have eq := mem_singleton.mp e
      clear * - cl hi eq; omega

theorem Ledger.low {n z b d : ℕ} (h : Ledger n z b) (big : 1<d) (le : d≤z) (hit : d∣shell z b)
    (nz : shell z b≠0) : False := by
  have dp := Nat.minFac_prime (Nat.ne_of_gt big)
  have mem := dp.mem_primeFactors ((Nat.minFac_dvd d).trans hit) nz
  exact (Nat.not_le_of_gt (h.above _ mem)) ((Nat.minFac_le (by omega)).trans le)


theorem Ledger.lo {n z b : ℕ} (h : Ledger n z b) (d : ℕ) (big : 1<d := by decide) (le : d≤z := by decide)
    (hit : d∣shell z b := by decide +kernel) (nz : shell z b≠0 := by decide +kernel) : False := h.low big le hit nz
theorem Ledger.dv {n z b : ℕ} (h : Ledger n z b) (d : ℕ) (hd : d∣shell z b := by decide +kernel) : d∣n := hd.trans h.root
theorem Ledger.nx {n z b : ℕ} (h : Ledger n z b) (p c : ℕ) (pp : p.Prime) (pd : p∣n) (cp : c.Prime)
    (reg : Regular z p := by decide +kernel) (c2 : c≠2 := by decide) (hit : c∣p+1 := by decide +kernel) : c∣n :=
  h.next p c pp pd reg cp c2 hit
theorem Ledger.us {n z b : ℕ} (h : Ledger n z b) (p c s : ℕ) (pp : p.Prime) (pd : p∣n) (cp : c.Prime) (sp : s.Prime)
    (reg : Regular z p := by decide +kernel) (row : (c,s)∈fixed := by decide) (diff : p≠s := by decide)
    (hit : c∣p+1 := by decide +kernel) : False := h.used p c s pp pd reg cp sp row diff hit
theorem Ledger.sm {n z b : ℕ} (h : Ledger n z b) (p : ℕ) (pp : p.Prime) (pd : p∣n) (lt : p<1899 := by decide)
    (nm : p∉smallPrimes := by decide) : False := nm (h.small p pp pd lt)
end OMA.HigherPair

/-! Kernel-checked arithmetic certificates for the explicit successor paths. -/
namespace OMA.HigherPair
namespace Pratt
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h






theorem certify (n g bits : ℕ) (fs : List ℕ) (hn : 1<n)
    (power : n-1 < 2^bits) (decomp : fs.prod = n-1)
    (primes : ∀ p ∈ fs, Nat.Prime p)
    (check : modPow n g bits (n-1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n-1)/p) == 1)) = true) : n.Prime := by
  have translate (e : ℕ) (he : e < 2^bits) :
      (g : ZMod n)^e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using
      (ZMod.natCast_eq_natCast_iff' (g^e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n-1) power).mpr check.1)
  intro p hp hd
  rw [←decomp] at hd
  obtain ⟨q,hq,d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have test := List.all_eq_true.mp check.2 p hq
  have notone : modPow n g bits ((n-1)/p) ≠ 1 := by simpa using test
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)



theorem cert (n g bits : ℕ) (fs : List ℕ) (primes : ∀ p ∈ fs, Nat.Prime p) (hn : 1<n := by decide)
    (power : n-1 < 2^bits := by decide +kernel) (decomp : fs.prod = n-1 := by decide +kernel)
    (check : modPow n g bits (n-1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n-1)/p) == 1)) = true := by decide +kernel) : n.Prime :=
  certify n g bits fs hn power decomp primes check
end Pratt
end OMA.HigherPair

/-! Primality certificates for the concrete successor chains. -/
namespace OMA.HigherPair.Primes

theorem p2 : Nat.Prime 2 := by norm_num

theorem p3 : Nat.Prime 3 := by norm_num

theorem p5 : Nat.Prime 5 := by norm_num

theorem p7 : Nat.Prime 7 := by norm_num

theorem p11 : Nat.Prime 11 := by norm_num

theorem p13 : Nat.Prime 13 := by norm_num

theorem p17 : Nat.Prime 17 := by norm_num

theorem p19 : Nat.Prime 19 := by norm_num

theorem p23 : Nat.Prime 23 := by norm_num

theorem p29 : Nat.Prime 29 := by norm_num

theorem p31 : Nat.Prime 31 := by norm_num

theorem p37 : Nat.Prime 37 := by norm_num

theorem p41 : Nat.Prime 41 := by norm_num

theorem p43 : Nat.Prime 43 := by norm_num

theorem p47 : Nat.Prime 47 := by norm_num

theorem p53 : Nat.Prime 53 := by norm_num

theorem p59 : Nat.Prime 59 := by norm_num

theorem p61 : Nat.Prime 61 := by norm_num

theorem p67 : Nat.Prime 67 := by norm_num

theorem p71 : Nat.Prime 71 := by norm_num

theorem p73 : Nat.Prime 73 := by norm_num

theorem p79 : Nat.Prime 79 := by norm_num

theorem p83 : Nat.Prime 83 := by norm_num

theorem p89 : Nat.Prime 89 := by norm_num

theorem p97 : Nat.Prime 97 := by norm_num

theorem p101 : Nat.Prime 101 := by norm_num

theorem p103 : Nat.Prime 103 := by norm_num

theorem p107 : Nat.Prime 107 := by norm_num

theorem p109 : Nat.Prime 109 := by norm_num

theorem p113 : Nat.Prime 113 := by norm_num

theorem p127 : Nat.Prime 127 := by norm_num

theorem p131 : Nat.Prime 131 := by norm_num

theorem p137 : Nat.Prime 137 := by norm_num

theorem p139 : Nat.Prime 139 := by norm_num

theorem p149 : Nat.Prime 149 := by norm_num

theorem p151 : Nat.Prime 151 := by norm_num

theorem p157 : Nat.Prime 157 := by norm_num

theorem p167 : Nat.Prime 167 := by norm_num

theorem p173 : Nat.Prime 173 := by norm_num

theorem p179 : Nat.Prime 179 := by norm_num

theorem p181 : Nat.Prime 181 := by norm_num

theorem p191 : Nat.Prime 191 := by norm_num

theorem p193 : Nat.Prime 193 := by norm_num

theorem p197 : Nat.Prime 197 := by norm_num

theorem p211 : Nat.Prime 211 := by norm_num

theorem p223 : Nat.Prime 223 := by norm_num

theorem p227 : Nat.Prime 227 := by norm_num

theorem p229 : Nat.Prime 229 := by norm_num

theorem p233 : Nat.Prime 233 := by norm_num

theorem p239 : Nat.Prime 239 := by norm_num

theorem p241 : Nat.Prime 241 := by norm_num

theorem p263 : Nat.Prime 263 := by norm_num

theorem p271 : Nat.Prime 271 := by norm_num

theorem p277 : Nat.Prime 277 := by norm_num

theorem p281 : Nat.Prime 281 := by norm_num

theorem p283 : Nat.Prime 283 := by norm_num

theorem p293 : Nat.Prime 293 := by norm_num

theorem p307 : Nat.Prime 307 := by norm_num

theorem p311 : Nat.Prime 311 := by norm_num

theorem p313 : Nat.Prime 313 := by norm_num

theorem p317 : Nat.Prime 317 := by norm_num

theorem p331 : Nat.Prime 331 := by norm_num

theorem p337 : Nat.Prime 337 := by norm_num

theorem p347 : Nat.Prime 347 := by norm_num

theorem p349 : Nat.Prime 349 := by norm_num

end OMA.HigherPair.Primes

/-! Primality certificates for the concrete successor chains. -/
namespace OMA.HigherPair.Primes

theorem p353 : Nat.Prime 353 := by norm_num

theorem p359 : Nat.Prime 359 := by norm_num

theorem p367 : Nat.Prime 367 := by norm_num

theorem p379 : Nat.Prime 379 := by norm_num

theorem p389 : Nat.Prime 389 := by norm_num

theorem p397 : Nat.Prime 397 := by norm_num

theorem p401 : Nat.Prime 401 := by norm_num

theorem p409 : Nat.Prime 409 := by norm_num

theorem p421 : Nat.Prime 421 := by norm_num

theorem p433 : Nat.Prime 433 := by norm_num

theorem p439 : Nat.Prime 439 := by norm_num

theorem p443 : Nat.Prime 443 := by norm_num

theorem p449 : Nat.Prime 449 := by norm_num

theorem p457 : Nat.Prime 457 := by norm_num

theorem p467 : Nat.Prime 467 := by norm_num

theorem p479 : Nat.Prime 479 := by norm_num

theorem p491 : Nat.Prime 491 := by norm_num

theorem p509 : Nat.Prime 509 := by norm_num

theorem p521 : Nat.Prime 521 := by norm_num

theorem p523 : Nat.Prime 523 := by norm_num

theorem p547 : Nat.Prime 547 := by norm_num

theorem p557 : Nat.Prime 557 := by norm_num

theorem p563 : Nat.Prime 563 := by norm_num

theorem p569 : Nat.Prime 569 := by norm_num

theorem p571 : Nat.Prime 571 := by norm_num

theorem p577 : Nat.Prime 577 := by norm_num

theorem p587 : Nat.Prime 587 := by norm_num

theorem p601 : Nat.Prime 601 := by norm_num

theorem p613 : Nat.Prime 613 := by norm_num

theorem p619 : Nat.Prime 619 := by norm_num

theorem p631 : Nat.Prime 631 := by norm_num

theorem p641 : Nat.Prime 641 := by norm_num

theorem p653 : Nat.Prime 653 := by norm_num

theorem p659 : Nat.Prime 659 := by norm_num

theorem p661 : Nat.Prime 661 := by norm_num

theorem p673 : Nat.Prime 673 := by norm_num

theorem p677 : Nat.Prime 677 := by norm_num

theorem p691 : Nat.Prime 691 := by norm_num

theorem p701 : Nat.Prime 701 := by norm_num

theorem p709 : Nat.Prime 709 := by norm_num

theorem p719 : Nat.Prime 719 := by norm_num

theorem p727 : Nat.Prime 727 := by norm_num

theorem p733 : Nat.Prime 733 := by norm_num

theorem p739 : Nat.Prime 739 := by norm_num

theorem p743 : Nat.Prime 743 := by norm_num

theorem p761 : Nat.Prime 761 := by norm_num

theorem p773 : Nat.Prime 773 := by norm_num

theorem p787 : Nat.Prime 787 := by norm_num

theorem p797 : Nat.Prime 797 := by norm_num

theorem p809 : Nat.Prime 809 := by norm_num

theorem p821 : Nat.Prime 821 := by norm_num

theorem p863 : Nat.Prime 863 := by norm_num

theorem p883 : Nat.Prime 883 := by norm_num

theorem p929 : Nat.Prime 929 := by norm_num

theorem p937 : Nat.Prime 937 := by norm_num

theorem p941 : Nat.Prime 941 := by norm_num

theorem p967 : Nat.Prime 967 := by norm_num

theorem p977 : Nat.Prime 977 := by norm_num

theorem p991 : Nat.Prime 991 := by norm_num

theorem p1013 : Nat.Prime 1013 := by norm_num

theorem p1021 : Nat.Prime 1021 := by norm_num

theorem p1039 : Nat.Prime 1039 := by norm_num

theorem p1049 : Nat.Prime 1049 := by norm_num

theorem p1063 : Nat.Prime 1063 := by norm_num

theorem p1117 : Nat.Prime 1117 := by norm_num

end OMA.HigherPair.Primes

/-! Primality certificates for the concrete successor chains. -/
namespace OMA.HigherPair.Primes

theorem p1129 : Nat.Prime 1129 := by norm_num

theorem p1151 : Nat.Prime 1151 := by norm_num

theorem p1153 : Nat.Prime 1153 := by norm_num

theorem p1163 : Nat.Prime 1163 := by norm_num

theorem p1213 : Nat.Prime 1213 := by norm_num

theorem p1223 : Nat.Prime 1223 := by norm_num

theorem p1231 : Nat.Prime 1231 := by norm_num

theorem p1249 : Nat.Prime 1249 := by norm_num

theorem p1291 : Nat.Prime 1291 := by norm_num

theorem p1367 : Nat.Prime 1367 := by norm_num

theorem p1423 : Nat.Prime 1423 := by norm_num

theorem p1439 : Nat.Prime 1439 := by norm_num

theorem p1471 : Nat.Prime 1471 := by norm_num

theorem p1511 : Nat.Prime 1511 := by norm_num

theorem p1553 : Nat.Prime 1553 := by norm_num

theorem p1559 : Nat.Prime 1559 := by norm_num

theorem p1609 : Nat.Prime 1609 := by norm_num

theorem p1613 : Nat.Prime 1613 := by norm_num

theorem p1621 : Nat.Prime 1621 := by norm_num

theorem p1657 : Nat.Prime 1657 := by norm_num

theorem p1667 : Nat.Prime 1667 := by norm_num

theorem p1697 : Nat.Prime 1697 := by norm_num

theorem p1759 : Nat.Prime 1759 := by norm_num

theorem p1801 : Nat.Prime 1801 := by norm_num

theorem p1933 : Nat.Prime 1933 := by norm_num

theorem p2017 : Nat.Prime 2017 := by norm_num

theorem p2069 : Nat.Prime 2069 := by norm_num

theorem p2087 : Nat.Prime 2087 := by norm_num

theorem p2089 : Nat.Prime 2089 := by norm_num

theorem p2131 : Nat.Prime 2131 := by norm_num

theorem p2179 : Nat.Prime 2179 := by norm_num

theorem p2213 : Nat.Prime 2213 := by norm_num

theorem p2267 : Nat.Prime 2267 := by norm_num

theorem p2269 : Nat.Prime 2269 := by norm_num

theorem p2293 : Nat.Prime 2293 := by norm_num

theorem p2357 : Nat.Prime 2357 := by norm_num

theorem p2377 : Nat.Prime 2377 := by norm_num

theorem p2393 : Nat.Prime 2393 := by norm_num

theorem p2467 : Nat.Prime 2467 := by norm_num

theorem p2477 : Nat.Prime 2477 := by norm_num

theorem p2617 : Nat.Prime 2617 := by norm_num

theorem p2647 : Nat.Prime 2647 := by norm_num

theorem p2657 : Nat.Prime 2657 := by norm_num

theorem p2683 : Nat.Prime 2683 := by norm_num

theorem p2687 : Nat.Prime 2687 := by norm_num

theorem p2729 : Nat.Prime 2729 := by norm_num

theorem p2789 : Nat.Prime 2789 := by norm_num

theorem p2879 : Nat.Prime 2879 := by norm_num

theorem p2927 : Nat.Prime 2927 := by norm_num

theorem p3037 : Nat.Prime 3037 := by norm_num

theorem p3169 : Nat.Prime 3169 := by norm_num

theorem p3209 : Nat.Prime 3209 := by norm_num

theorem p3217 : Nat.Prime 3217 := by norm_num

theorem p3491 : Nat.Prime 3491 := by norm_num

theorem p3517 : Nat.Prime 3517 := by norm_num

theorem p3607 : Nat.Prime 3607 := by norm_num

theorem p3691 : Nat.Prime 3691 := by norm_num

theorem p3719 : Nat.Prime 3719 := by norm_num

theorem p3793 : Nat.Prime 3793 := by norm_num

theorem p3847 : Nat.Prime 3847 := by norm_num

theorem p3907 : Nat.Prime 3907 := by norm_num

theorem p4057 : Nat.Prime 4057 := by norm_num

theorem p4201 : Nat.Prime 4201 := by norm_num

theorem p4231 : Nat.Prime 4231 := by norm_num

theorem p4253 : Nat.Prime 4253 := by norm_num

end OMA.HigherPair.Primes

/-! Primality certificates for the concrete successor chains. -/
namespace OMA.HigherPair.Primes

theorem p4273 : Nat.Prime 4273 := by norm_num

theorem p4289 : Nat.Prime 4289 := by norm_num

theorem p4339 : Nat.Prime 4339 := by norm_num

theorem p4513 : Nat.Prime 4513 := by norm_num

theorem p4663 : Nat.Prime 4663 := by norm_num

theorem p4673 : Nat.Prime 4673 := by norm_num

theorem p4723 : Nat.Prime 4723 := by norm_num

theorem p4787 : Nat.Prime 4787 := by norm_num

theorem p4831 : Nat.Prime 4831 := by norm_num

theorem p4861 : Nat.Prime 4861 := by norm_num

theorem p4903 : Nat.Prime 4903 := by norm_num

theorem p4933 : Nat.Prime 4933 := by norm_num

theorem p4993 : Nat.Prime 4993 := by norm_num

theorem p5077 : Nat.Prime 5077 := by norm_num

theorem p5081 : Nat.Prime 5081 := by norm_num

theorem p5113 : Nat.Prime 5113 := by norm_num

theorem p5209 : Nat.Prime 5209 := by norm_num

theorem p5231 : Nat.Prime 5231 := by norm_num

theorem p5233 : Nat.Prime 5233 := by norm_num

theorem p5471 : Nat.Prime 5471 := by norm_num

theorem p5741 : Nat.Prime 5741 := by norm_num

theorem p5857 : Nat.Prime 5857 := by norm_num

theorem p6323 : Nat.Prime 6323 := by norm_num

theorem p6763 : Nat.Prime 6763 := by norm_num

theorem p6869 : Nat.Prime 6869 := by norm_num

theorem p7573 : Nat.Prime 7573 := by norm_num

theorem p7789 : Nat.Prime 7789 := by norm_num

theorem p7937 : Nat.Prime 7937 := by norm_num

theorem p8101 : Nat.Prime 8101 := by norm_num

theorem p8737 : Nat.Prime 8737 := by norm_num

theorem p8837 : Nat.Prime 8837 := by norm_num

theorem p8893 : Nat.Prime 8893 := by norm_num

theorem p9281 : Nat.Prime 9281 := by norm_num

theorem p9437 : Nat.Prime 9437 := by norm_num

theorem p9479 : Nat.Prime 9479 := by norm_num

theorem p9631 : Nat.Prime 9631 := by norm_num

theorem p10009 : Nat.Prime 10009 := by norm_num

theorem p10529 : Nat.Prime 10529 := by norm_num

theorem p10739 : Nat.Prime 10739 := by norm_num

theorem p11369 : Nat.Prime 11369 := by norm_num

theorem p11617 : Nat.Prime 11617 := by norm_num

theorem p11909 : Nat.Prime 11909 := by norm_num

theorem p12473 : Nat.Prime 12473 := by norm_num

theorem p12491 : Nat.Prime 12491 := by norm_num

theorem p12841 : Nat.Prime 12841 := by norm_num

theorem p13009 : Nat.Prime 13009 := by norm_num

theorem p13049 : Nat.Prime 13049 := by norm_num

theorem p13337 : Nat.Prime 13337 := by norm_num

theorem p14249 : Nat.Prime 14249 := by norm_num

theorem p14561 : Nat.Prime 14561 := by norm_num

theorem p14639 : Nat.Prime 14639 := by norm_num

theorem p14897 : Nat.Prime 14897 := by norm_num

theorem p15137 : Nat.Prime 15137 := by norm_num

theorem p17681 : Nat.Prime 17681 := by norm_num

theorem p17761 : Nat.Prime 17761 := by norm_num

theorem p18289 : Nat.Prime 18289 := by norm_num

theorem p18401 : Nat.Prime 18401 := by norm_num

theorem p18433 : Nat.Prime 18433 := by norm_num

theorem p19553 : Nat.Prime 19553 := by norm_num

theorem p19697 : Nat.Prime 19697 := by norm_num

theorem p20719 : Nat.Prime 20719 := by norm_num

theorem p21059 : Nat.Prime 21059 := by norm_num

theorem p21379 : Nat.Prime 21379 := by norm_num

theorem p22147 : Nat.Prime 22147 := by norm_num

theorem p22369 : Nat.Prime 22369 := by norm_num

end OMA.HigherPair.Primes

/-! Primality certificates for the concrete successor chains. -/
namespace OMA.HigherPair.Primes

theorem p23041 : Nat.Prime 23041 := by norm_num

theorem p23371 : Nat.Prime 23371 := by norm_num

theorem p23417 : Nat.Prime 23417 := by norm_num

theorem p23833 : Nat.Prime 23833 := by norm_num

theorem p25639 : Nat.Prime 25639 := by norm_num

theorem p25673 : Nat.Prime 25673 := by norm_num

theorem p26449 : Nat.Prime 26449 := by norm_num

theorem p26641 : Nat.Prime 26641 := by norm_num

theorem p26669 : Nat.Prime 26669 := by norm_num

theorem p26993 : Nat.Prime 26993 := by norm_num

theorem p27061 : Nat.Prime 27061 := by norm_num

theorem p29363 : Nat.Prime 29363 := by norm_num

theorem p30313 : Nat.Prime 30313 := by norm_num

theorem p32363 : Nat.Prime 32363 := by norm_num

theorem p32999 : Nat.Prime 32999 := by norm_num

theorem p33013 : Nat.Prime 33013 := by norm_num

theorem p33349 : Nat.Prime 33349 := by norm_num

theorem p34033 : Nat.Prime 34033 := by norm_num

theorem p35521 : Nat.Prime 35521 := by norm_num

theorem p36809 : Nat.Prime 36809 := by norm_num

theorem p39233 : Nat.Prime 39233 := by norm_num

theorem p39733 : Nat.Prime 39733 := by norm_num

theorem p40961 : Nat.Prime 40961 := by norm_num

theorem p42373 : Nat.Prime 42373 := by norm_num

theorem p42409 : Nat.Prime 42409 := by norm_num

theorem p42929 : Nat.Prime 42929 := by norm_num

theorem p49369 : Nat.Prime 49369 := by norm_num

theorem p51521 : Nat.Prime 51521 := by norm_num

theorem p52289 : Nat.Prime 52289 := by norm_num

theorem p52721 : Nat.Prime 52721 := by norm_num

theorem p54521 : Nat.Prime 54521 := by norm_num

theorem p57787 : Nat.Prime 57787 := by norm_num

theorem p58073 : Nat.Prime 58073 := by norm_num

theorem p60661 : Nat.Prime 60661 := by norm_num

theorem p60689 : Nat.Prime 60689 := by norm_num

theorem p61151 : Nat.Prime 61151 := by norm_num

theorem p61553 : Nat.Prime 61553 := by norm_num

theorem p62213 : Nat.Prime 62213 := by norm_num

theorem p62761 : Nat.Prime 62761 := by norm_num

theorem p66697 : Nat.Prime 66697 := by norm_num

theorem p68473 : Nat.Prime 68473 := by norm_num

theorem p72313 : Nat.Prime 72313 := by norm_num

theorem p74941 : Nat.Prime 74941 := by norm_num

theorem p75833 : Nat.Prime 75833 := by norm_num

theorem p76081 : Nat.Prime 76081 := by norm_num

theorem p78467 : Nat.Prime 78467 := by norm_num

theorem p91153 : Nat.Prime 91153 := by norm_num

theorem p98737 : Nat.Prime 98737 := by norm_num

theorem p98897 : Nat.Prime 98897 := by norm_num

theorem p106129 : Nat.Prime 106129 := by norm_num

theorem p112097 : Nat.Prime 112097 := by norm_num

theorem p120641 : Nat.Prime 120641 := by norm_num

theorem p123719 : Nat.Prime 123719 := by norm_num

theorem p134161 : Nat.Prime 134161 := by norm_num

theorem p138401 : Nat.Prime 138401 := by norm_num

theorem p147089 : Nat.Prime 147089 := by norm_num

theorem p150151 : Nat.Prime 150151 := by norm_num

theorem p170057 : Nat.Prime 170057 := by norm_num

theorem p172127 : Nat.Prime 172127 := by norm_num

theorem p172993 : Nat.Prime 172993 := by norm_num

theorem p174877 : Nat.Prime 174877 := by norm_num

theorem p177553 : Nat.Prime 177553 := by norm_num

theorem p199721 : Nat.Prime 199721 := by norm_num

theorem p204667 : Nat.Prime 204667 := by norm_num

theorem p206177 : Nat.Prime 206177 := by norm_num

end OMA.HigherPair.Primes

/-! Primality certificates for the concrete successor chains. -/
namespace OMA.HigherPair.Primes

theorem p219829 : Nat.Prime 219829 := by norm_num

theorem p219937 : Nat.Prime 219937 := by norm_num

theorem p226433 : Nat.Prime 226433 := by norm_num

theorem p232153 : Nat.Prime 232153 := by norm_num

theorem p238673 : Nat.Prime 238673 := by norm_num

theorem p248851 : Nat.Prime 248851 := by norm_num

theorem p252869 : Nat.Prime 252869 := by norm_num

theorem p268529 : Nat.Prime 268529 := by norm_num

theorem p269473 : Nat.Prime 269473 := by norm_num

theorem p270913 : Nat.Prime 270913 := by norm_num

theorem p316201 : Nat.Prime 316201 := by norm_num

theorem p319681 : Nat.Prime 319681 := by norm_num

theorem p323233 : Nat.Prime 323233 := by norm_num

theorem p340519 : Nat.Prime 340519 := by norm_num

theorem p369013 : Nat.Prime 369013 := by norm_num

theorem p370241 : Nat.Prime 370241 := by norm_num

theorem p393697 : Nat.Prime 393697 := by norm_num

theorem p394721 : Nat.Prime 394721 := by norm_num

theorem p397297 : Nat.Prime 397297 := by norm_num

theorem p403061 : Nat.Prime 403061 := by norm_num

theorem p428161 : Nat.Prime 428161 := by norm_num

theorem p487049 : Nat.Prime 487049 := by norm_num

theorem p498301 : Nat.Prime 498301 := by norm_num

theorem p515149 : Nat.Prime 515149 := by norm_num

theorem p615337 : Nat.Prime 615337 := by norm_num

theorem p620033 : Nat.Prime 620033 := by norm_num

theorem p623041 : Nat.Prime 623041 := by norm_num

theorem p639361 : Nat.Prime 639361 := by norm_num

theorem p647261 : Nat.Prime 647261 := by norm_num

theorem p653929 : Nat.Prime 653929 := by norm_num

theorem p711397 : Nat.Prime 711397 := by norm_num

theorem p733813 : Nat.Prime 733813 := by norm_num

theorem p736181 : Nat.Prime 736181 := by norm_num

theorem p752819 : Nat.Prime 752819 := by norm_num

theorem p788429 : Nat.Prime 788429 := by norm_num

theorem p836971 : Nat.Prime 836971 := by norm_num

theorem p961633 : Nat.Prime 961633 := by norm_num

theorem p971561 : Nat.Prime 971561 := by norm_num

theorem p984491 : Nat.Prime 984491 := by norm_num

theorem p989753 : Nat.Prime 989753 := by norm_num

theorem p996601 : Nat.Prime 996601 := by norm_num

theorem p1030297 : Nat.Prime 1030297 := by norm_num

theorem p1095569 : Nat.Prime 1095569 := by norm_num

theorem p1125433 : Nat.Prime 1125433 := by norm_num

theorem p1141027 : Nat.Prime 1141027 := by norm_num

theorem p1177291 : Nat.Prime 1177291 := by norm_num

theorem p1196813 : Nat.Prime 1196813 := by norm_num

theorem p1256009 : Nat.Prime 1256009 := by norm_num

theorem p1257953 : Nat.Prime 1257953 := by norm_num

theorem p1276603 : Nat.Prime 1276603 := by norm_num

theorem p1389697 : Nat.Prime 1389697 := by norm_num

theorem p1414697 : Nat.Prime 1414697 := by norm_num

theorem p1421317 : Nat.Prime 1421317 := by norm_num

theorem p1534289 : Nat.Prime 1534289 := by norm_num

theorem p1573709 : Nat.Prime 1573709 := by norm_num

theorem p1605761 : Nat.Prime 1605761 := by norm_num

theorem p1607513 : Nat.Prime 1607513 := by norm_num

theorem p1744733 : Nat.Prime 1744733 := by norm_num

theorem p1870951 : Nat.Prime 1870951 := by norm_num

theorem p1972777 : Nat.Prime 1972777 := by norm_num

theorem p1977581 : Nat.Prime 1977581 := by norm_num

theorem p2055953 : Nat.Prime 2055953 := by norm_num

theorem p2075257 : Nat.Prime 2075257 := by norm_num

theorem p2472209 : Nat.Prime 2472209 := by norm_num

theorem p2735809 : Nat.Prime 2735809 := by norm_num

end OMA.HigherPair.Primes

/-! Primality certificates for the concrete successor chains. -/
namespace OMA.HigherPair.Primes

theorem p2788529 : Nat.Prime 2788529 := by norm_num

theorem p3213377 : Nat.Prime 3213377 := by norm_num

theorem p3436481 : Nat.Prime 3436481 := by norm_num

theorem p3743737 : Nat.Prime 3743737 := by norm_num

theorem p3763483 : Nat.Prime 3763483 := by norm_num

theorem p3766417 : Nat.Prime 3766417 := by norm_num

theorem p4100177 : Nat.Prime 4100177 := by norm_num

theorem p4388413 : Nat.Prime 4388413 := by norm_num

theorem p4501733 : Nat.Prime 4501733 := by norm_num

theorem p4736653 : Nat.Prime 4736653 := by norm_num

theorem p5091241 : Nat.Prime 5091241 := by norm_num

theorem p6022553 : Nat.Prime 6022553 := by norm_num

theorem p6598313 : Nat.Prime 6598313 := by norm_num

theorem p7320437 : Nat.Prime 7320437 := by norm_num

theorem p7325779 : Nat.Prime 7325779 := by norm_num

theorem p7652273 : Nat.Prime 7652273 := by norm_num

theorem p9985057 : Nat.Prime 9985057 := by norm_num

theorem p10932881 : Nat.Prime 10932881 := Pratt.cert 10932881 6 24 [2,2,2,2,5,7,7,2789] (by simp [p2,p5,p7,p2789])

theorem p10947437 : Nat.Prime 10947437 := Pratt.cert 10947437 2 24 [2,2,523,5233] (by simp [p2,p523,p5233])

theorem p11382353 : Nat.Prime 11382353 := Pratt.cert 11382353 3 24 [2,2,2,2,711397] (by simp [p2,p711397])

theorem p11524801 : Nat.Prime 11524801 := Pratt.cert 11524801 11 24 [2,2,2,2,2,2,3,5,5,7,7,7,7] (by simp [p2,p3,p5,p7])

theorem p12739637 : Nat.Prime 12739637 := Pratt.cert 12739637 2 24 [2,2,7,13,31,1129] (by simp [p2,p7,p13,p31,p1129])

theorem p14023649 : Nat.Prime 14023649 := Pratt.cert 14023649 3 24 [2,2,2,2,2,101,4339] (by simp [p2,p101,p4339])

theorem p14651557 : Nat.Prime 14651557 := Pratt.cert 14651557 5 24 [2,2,3,37,32999] (by simp [p2,p3,p37,p32999])

theorem p17537857 : Nat.Prime 17537857 := Pratt.cert 17537857 10 25 [2,2,2,2,2,2,3,7,13049] (by simp [p2,p3,p7,p13049])

theorem p17877289 : Nat.Prime 17877289 := Pratt.cert 17877289 14 25 [2,2,2,3,11,13,5209] (by simp [p2,p3,p11,p13,p5209])

theorem p18693601 : Nat.Prime 18693601 := Pratt.cert 18693601 17 25 [2,2,2,2,2,3,5,5,7789] (by simp [p2,p3,p5,p7789])

theorem p19443133 : Nat.Prime 19443133 := Pratt.cert 19443133 2 25 [2,2,3,3,3,67,2687] (by simp [p2,p3,p67,p2687])

theorem p19761697 : Nat.Prime 19761697 := Pratt.cert 19761697 5 25 [2,2,2,2,2,3,3,59,1163] (by simp [p2,p3,p59,p1163])

theorem p20216641 : Nat.Prime 20216641 := Pratt.cert 20216641 17 25 [2,2,2,2,2,2,3,5,21059] (by simp [p2,p3,p5,p21059])

theorem p23211889 : Nat.Prime 23211889 := Pratt.cert 23211889 22 25 [2,2,2,2,3,7,7,71,139] (by simp [p2,p3,p7,p71,p139])

theorem p26801633 : Nat.Prime 26801633 := Pratt.cert 26801633 3 25 [2,2,2,2,2,11,13,5857] (by simp [p2,p11,p13,p5857])

theorem p27027181 : Nat.Prime 27027181 := Pratt.cert 27027181 7 25 [2,2,3,3,5,150151] (by simp [p2,p3,p5,p150151])

theorem p31436129 : Nat.Prime 31436129 := Pratt.cert 31436129 3 25 [2,2,2,2,2,17,57787] (by simp [p2,p17,p57787])

theorem p31709089 : Nat.Prime 31709089 := Pratt.cert 31709089 7 25 [2,2,2,2,2,3,3,23,4787] (by simp [p2,p3,p23,p4787])

theorem p33735071 : Nat.Prime 33735071 := Pratt.cert 33735071 13 26 [2,5,19,177553] (by simp [p2,p5,p19,p177553])

theorem p34686121 : Nat.Prime 34686121 := Pratt.cert 34686121 13 26 [2,2,2,3,5,7,7,17,347] (by simp [p2,p3,p5,p7,p17,p347])

theorem p39970741 : Nat.Prime 39970741 := Pratt.cert 39970741 7 26 [2,2,3,5,17,149,263] (by simp [p2,p3,p5,p17,p149,p263])

theorem p46528529 : Nat.Prime 46528529 := Pratt.cert 46528529 3 26 [2,2,2,2,29,149,673] (by simp [p2,p29,p149,p673])

theorem p47248921 : Nat.Prime 47248921 := Pratt.cert 47248921 7 26 [2,2,2,3,3,3,3,3,5,4861] (by simp [p2,p3,p5,p4861])

theorem p52439927 : Nat.Prime 52439927 := Pratt.cert 52439927 5 26 [2,7,11,340519] (by simp [p2,p7,p11,p340519])

theorem p54808417 : Nat.Prime 54808417 := Pratt.cert 54808417 10 26 [2,2,2,2,2,3,3,13,14639] (by simp [p2,p3,p13,p14639])

theorem p56524249 : Nat.Prime 56524249 := Pratt.cert 56524249 14 26 [2,2,2,3,3,11,23,29,107] (by simp [p2,p3,p11,p23,p29,p107])

theorem p57306761 : Nat.Prime 57306761 := Pratt.cert 57306761 3 26 [2,2,2,5,7,204667] (by simp [p2,p5,p7,p204667])

theorem p63609797 : Nat.Prime 63609797 := Pratt.cert 63609797 2 26 [2,2,19,836971] (by simp [p2,p19,p836971])

theorem p63926413 : Nat.Prime 63926413 := Pratt.cert 63926413 2 26 [2,2,3,11,19,71,359] (by simp [p2,p3,p11,p19,p71,p359])

theorem p64991321 : Nat.Prime 64991321 := Pratt.cert 64991321 3 26 [2,2,2,5,29,179,313] (by simp [p2,p5,p29,p179,p313])

theorem p70214609 : Nat.Prime 70214609 := Pratt.cert 70214609 3 27 [2,2,2,2,4388413] (by simp [p2,p4388413])

theorem p83459329 : Nat.Prime 83459329 := Pratt.cert 83459329 13 27 [2,2,2,2,2,2,2,2,3,271,401] (by simp [p2,p3,p271,p401])

theorem p94231169 : Nat.Prime 94231169 := Pratt.cert 94231169 3 27 [2,2,2,2,2,2,2,736181] (by simp [p2,p736181])

theorem p98406593 : Nat.Prime 98406593 := Pratt.cert 98406593 3 27 [2,2,2,2,2,2,379,4057] (by simp [p2,p379,p4057])

theorem p148807921 : Nat.Prime 148807921 := Pratt.cert 148807921 7 28 [2,2,2,2,3,5,620033] (by simp [p2,p3,p5,p620033])

theorem p165796129 : Nat.Prime 165796129 := Pratt.cert 165796129 13 28 [2,2,2,2,2,3,3,19,41,739] (by simp [p2,p3,p19,p41,p739])

theorem p178371481 : Nat.Prime 178371481 := Pratt.cert 178371481 19 28 [2,2,2,3,5,7,17,12491] (by simp [p2,p3,p5,p7,p17,p12491])

theorem p324326173 : Nat.Prime 324326173 := Pratt.cert 324326173 2 29 [2,2,3,27027181] (by simp [p2,p3,p27027181])

theorem p458352053 : Nat.Prime 458352053 := Pratt.cert 458352053 2 29 [2,2,4903,23371] (by simp [p2,p4903,p23371])

theorem p784978609 : Nat.Prime 784978609 := Pratt.cert 784978609 11 30 [2,2,2,2,3,283,57787] (by simp [p2,p3,p283,p57787])

theorem p1020955777 : Nat.Prime 1020955777 := Pratt.cert 1020955777 15 30 [2,2,2,2,2,2,2,3,83,103,311] (by simp [p2,p3,p83,p103,p311])

theorem p1022822609 : Nat.Prime 1022822609 := Pratt.cert 1022822609 3 30 [2,2,2,2,63926413] (by simp [p2,p63926413])

theorem p2007689329 : Nat.Prime 2007689329 := Pratt.cert 2007689329 11 31 [2,2,2,2,3,3,3,3,3,3,172127] (by simp [p2,p3,p172127])

theorem p2042497409 : Nat.Prime 2042497409 := Pratt.cert 2042497409 6 31 [2,2,2,2,2,2,2,7,449,5077] (by simp [p2,p7,p449,p5077])

theorem p4565311649 : Nat.Prime 4565311649 := Pratt.cert 4565311649 3 33 [2,2,2,2,2,17,107,107,733] (by simp [p2,p17,p107,p733])

theorem p4687686217 : Nat.Prime 4687686217 := Pratt.cert 4687686217 5 33 [2,2,2,3,3,3,17,1276603] (by simp [p2,p3,p17,p1276603])

theorem p9435632369 : Nat.Prime 9435632369 := Pratt.cert 9435632369 3 34 [2,2,2,2,131,4501733] (by simp [p2,p131,p4501733])

theorem p33419729041 : Nat.Prime 33419729041 := Pratt.cert 33419729041 7 35 [2,2,2,2,3,5,37,3763483] (by simp [p2,p3,p5,p37,p3763483])

end OMA.HigherPair.Primes

/-! Primality certificates for the concrete successor chains. -/
namespace OMA.HigherPair.Primes

theorem p53942587081 : Nat.Prime 53942587081 := Pratt.cert 53942587081 21 36 [2,2,2,3,5,67,109,61553] (by simp [p2,p3,p5,p67,p109,p61553])

theorem p136309868281 : Nat.Prime 136309868281 := Pratt.cert 136309868281 7 37 [2,2,2,3,3,3,3,3,5,14023649] (by simp [p2,p3,p5,p14023649])

theorem p176007188353 : Nat.Prime 176007188353 := Pratt.cert 176007188353 5 38 [2,2,2,2,2,2,2,3,458352053] (by simp [p2,p3,p458352053])

theorem p220778013697 : Nat.Prime 220778013697 := Pratt.cert 220778013697 7 38 [2,2,2,2,2,2,2,2,2,2,3,73,984491] (by simp [p2,p3,p73,p984491])

theorem p272619736561 : Nat.Prime 272619736561 := Pratt.cert 272619736561 11 38 [2,2,2,2,3,3,3,3,3,5,14023649] (by simp [p2,p3,p5,p14023649])

theorem p306550619813 : Nat.Prime 306550619813 := Pratt.cert 306550619813 3 39 [2,2,19,19,29,7320437] (by simp [p2,p19,p29,p7320437])

theorem p497046953759 : Nat.Prime 497046953759 := Pratt.cert 497046953759 11 39 [2,3907,63609797] (by simp [p2,p3907,p63609797])

theorem p575792691433 : Nat.Prime 575792691433 := Pratt.cert 575792691433 13 40 [2,2,2,3,7,151,773,29363] (by simp [p2,p3,p7,p151,p773,p29363])

theorem p613101239627 : Nat.Prime 613101239627 := Pratt.cert 613101239627 2 40 [2,306550619813] (by simp [p2,p306550619813])

theorem p1204746855553 : Nat.Prime 1204746855553 := Pratt.cert 1204746855553 5 41 [2,2,2,2,2,2,2,3,3,31,33735071] (by simp [p2,p3,p31,p33735071])

theorem p1213250151073 : Nat.Prime 1213250151073 := Pratt.cert 1213250151073 5 41 [2,2,2,2,2,3,241,52439927] (by simp [p2,p3,p241,p52439927])

theorem p4846730329313 : Nat.Prime 4846730329313 := Pratt.cert 4846730329313 3 43 [2,2,2,2,2,467,324326173] (by simp [p2,p467,p324326173])

theorem p9084272768177 : Nat.Prime 9084272768177 := Pratt.cert 9084272768177 3 44 [2,2,2,2,103,4831,1141027] (by simp [p2,p103,p4831,p1141027])

theorem p11126021519009 : Nat.Prime 11126021519009 := Pratt.cert 11126021519009 3 44 [2,2,2,2,2,11,31,1657,615337] (by simp [p2,p11,p31,p1657,p615337])

theorem p27908196453877 : Nat.Prime 27908196453877 := Pratt.cert 27908196453877 2 45 [2,2,3,73,27061,1177291] (by simp [p2,p3,p73,p27061,p1177291])

theorem p33033825748201 : Nat.Prime 33033825748201 := Pratt.cert 33033825748201 7 45 [2,2,2,3,5,5,19,23,31,457,8893] (by simp [p2,p3,p5,p19,p23,p31,p457,p8893])

theorem p33499739936521 : Nat.Prime 33499739936521 := Pratt.cert 33499739936521 14 45 [2,2,2,3,3,3,5,11,13,41,53,173,577] (by simp [p2,p3,p5,p11,p13,p41,p53,p173,p577])

theorem p33684378826801 : Nat.Prime 33684378826801 := Pratt.cert 33684378826801 11 45 [2,2,2,2,3,5,5,13,71,131,232153] (by simp [p2,p3,p5,p13,p71,p131,p232153])

theorem p49326528224101 : Nat.Prime 49326528224101 := Pratt.cert 49326528224101 6 46 [2,2,3,5,5,557,743,397297] (by simp [p2,p3,p5,p557,p743,p397297])

theorem p51841459657681 : Nat.Prime 51841459657681 := Pratt.cert 51841459657681 13 46 [2,2,2,2,3,5,7,11,19,29,5091241] (by simp [p2,p3,p5,p7,p11,p19,p29,p5091241])

theorem p59228960614939 : Nat.Prime 59228960614939 := Pratt.cert 59228960614939 2 46 [2,3,3,61,53942587081] (by simp [p2,p3,p61,p53942587081])

theorem p60673495204561 : Nat.Prime 60673495204561 := Pratt.cert 60673495204561 11 46 [2,2,2,2,3,5,7,17,79,83,281,1153] (by simp [p2,p3,p5,p7,p17,p79,p83,p281,p1153])

theorem p61913992548481 : Nat.Prime 61913992548481 := Pratt.cert 61913992548481 11 46 [2,2,2,2,2,2,2,3,5,31,661,1573709] (by simp [p2,p3,p5,p31,p661,p1573709])

theorem p62737742813617 : Nat.Prime 62737742813617 := Pratt.cert 62737742813617 5 46 [2,2,2,2,3,3,3,3,13,4723,788429] (by simp [p2,p3,p13,p4723,p788429])

theorem p67326956295301 : Nat.Prime 67326956295301 := Pratt.cert 67326956295301 11 46 [2,2,3,3,3,3,5,5,13,53,1013,11909] (by simp [p2,p3,p5,p13,p53,p1013,p11909])

theorem p67368757653601 : Nat.Prime 67368757653601 := Pratt.cert 67368757653601 17 46 [2,2,2,2,2,3,5,5,13,71,131,232153] (by simp [p2,p3,p5,p13,p71,p131,p232153])

theorem p88286578506289 : Nat.Prime 88286578506289 := Pratt.cert 88286578506289 13 47 [2,2,2,2,3,3,613101239627] (by simp [p2,p3,p613101239627])

theorem p90804535745041 : Nat.Prime 90804535745041 := Pratt.cert 90804535745041 14 47 [2,2,2,2,3,3,3,5,13,17,29,61,293,367] (by simp [p2,p3,p5,p13,p17,p29,p61,p293,p367])

theorem p97721891587321 : Nat.Prime 97721891587321 := Pratt.cert 97721891587321 31 47 [2,2,2,3,5,7,11,13,17,89,109,4933] (by simp [p2,p3,p5,p7,p11,p13,p17,p89,p109,p4933])

theorem p98653056448201 : Nat.Prime 98653056448201 := Pratt.cert 98653056448201 13 47 [2,2,2,3,5,5,557,743,397297] (by simp [p2,p3,p5,p557,p743,p397297])

theorem p117702121433161 : Nat.Prime 117702121433161 := Pratt.cert 117702121433161 7 47 [2,2,2,3,5,11,89,653,1534289] (by simp [p2,p3,p5,p11,p89,p653,p1534289])

theorem p123827985096961 : Nat.Prime 123827985096961 := Pratt.cert 123827985096961 7 47 [2,2,2,2,2,2,2,2,3,5,31,661,1573709] (by simp [p2,p3,p5,p31,p661,p1573709])

theorem p134653912590601 : Nat.Prime 134653912590601 := Pratt.cert 134653912590601 11 47 [2,2,2,3,3,3,3,5,5,13,53,1013,11909] (by simp [p2,p3,p5,p13,p53,p1013,p11909])

theorem p152204644617121 : Nat.Prime 152204644617121 := Pratt.cert 152204644617121 7 48 [2,2,2,2,2,3,3,5,29,2089,1744733] (by simp [p2,p3,p5,p29,p2089,p1744733])

theorem p180185667967801 : Nat.Prime 180185667967801 := Pratt.cert 180185667967801 13 48 [2,2,2,3,3,5,5,11,11,313,1213,2179] (by simp [p2,p3,p5,p11,p313,p1213,p2179])

theorem p195541310802241 : Nat.Prime 195541310802241 := Pratt.cert 195541310802241 11 48 [2,2,2,2,2,2,3,3,5,13,19,139,1977581] (by simp [p2,p3,p5,p13,p19,p139,p1977581])

theorem p197306112896401 : Nat.Prime 197306112896401 := Pratt.cert 197306112896401 7 48 [2,2,2,2,3,5,5,557,743,397297] (by simp [p2,p3,p5,p557,p743,p397297])

theorem p214724284023889 : Nat.Prime 214724284023889 := Pratt.cert 214724284023889 14 48 [2,2,2,2,3,3,3,497046953759] (by simp [p2,p3,p497046953759])

theorem p217517423692561 : Nat.Prime 217517423692561 := Pratt.cert 217517423692561 14 48 [2,2,2,2,3,5,571,761,797,2617] (by simp [p2,p3,p5,p571,p761,p797,p2617])

theorem p265642053129601 : Nat.Prime 265642053129601 := Pratt.cert 265642053129601 17 48 [2,2,2,2,2,2,2,3,5,5,7,7,7,7,11524801] (by simp [p2,p3,p5,p7,p11524801])

theorem p273092166775501 : Nat.Prime 273092166775501 := Pratt.cert 273092166775501 6 48 [2,2,3,5,5,5,23,41,479,403061] (by simp [p2,p3,p5,p23,p41,p479,p403061])

theorem p290363573577481 : Nat.Prime 290363573577481 := Pratt.cert 290363573577481 7 49 [2,2,2,3,5,13,17,409,491,54521] (by simp [p2,p3,p5,p13,p17,p409,p491,p54521])

theorem p393631546143841 : Nat.Prime 393631546143841 := Pratt.cert 393631546143841 13 49 [2,2,2,2,2,3,5,37,331,883,75833] (by simp [p2,p3,p5,p37,p331,p883,p75833])

theorem p413952411818221 : Nat.Prime 413952411818221 := Pratt.cert 413952411818221 6 49 [2,2,3,5,11,17,29,1063,1196813] (by simp [p2,p3,p5,p11,p17,p29,p1063,p1196813])

theorem p429448568047777 : Nat.Prime 429448568047777 := Pratt.cert 429448568047777 7 49 [2,2,2,2,2,3,3,3,497046953759] (by simp [p2,p3,p497046953759])

theorem p546184333551001 : Nat.Prime 546184333551001 := Pratt.cert 546184333551001 13 49 [2,2,2,3,5,5,5,23,41,479,403061] (by simp [p2,p3,p5,p23,p41,p479,p403061])

theorem p652765083979321 : Nat.Prime 652765083979321 := Pratt.cert 652765083979321 7 50 [2,2,2,3,3,5,13,167,601,1389697] (by simp [p2,p3,p5,p13,p167,p601,p1389697])

theorem p682807963943041 : Nat.Prime 682807963943041 := Pratt.cert 682807963943041 7 50 [2,2,2,2,2,2,2,3,5,13,19,1013,1421317] (by simp [p2,p3,p5,p13,p19,p1013,p1421317])

theorem p744073986231721 : Nat.Prime 744073986231721 := Pratt.cert 744073986231721 7 50 [2,2,2,3,3,3,5,23,61,1553,316201] (by simp [p2,p3,p5,p23,p61,p1553,p316201])

theorem p827904823636441 : Nat.Prime 827904823636441 := Pratt.cert 827904823636441 26 50 [2,2,2,3,5,11,17,29,1063,1196813] (by simp [p2,p3,p5,p11,p17,p29,p1063,p1196813])

theorem p1012980702041881 : Nat.Prime 1012980702041881 := Pratt.cert 1012980702041881 7 50 [2,2,2,3,5,11,13,43,61,89,252869] (by simp [p2,p3,p5,p11,p13,p43,p61,p89,p252869])

theorem p1915166802258361 : Nat.Prime 1915166802258361 := Pratt.cert 1915166802258361 13 51 [2,2,2,3,3,5,7,17,19,23,53,281,6869] (by simp [p2,p3,p5,p7,p17,p19,p23,p53,p281,p6869])

theorem p2065463566649761 : Nat.Prime 2065463566649761 := Pratt.cert 2065463566649761 17 51 [2,2,2,2,2,3,5,19,167,211,241,26669] (by simp [p2,p3,p5,p19,p167,p211,p241,p26669])

theorem p2176886656315321 : Nat.Prime 2176886656315321 := Pratt.cert 2176886656315321 17 51 [2,2,2,3,5,31,131,677,6598313] (by simp [p2,p3,p5,p31,p131,p677,p6598313])

theorem p2250700503367681 : Nat.Prime 2250700503367681 := Pratt.cert 2250700503367681 19 51 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,7,13,41,101,8101] (by simp [p2,p3,p5,p7,p13,p41,p101,p8101])

theorem p2342189887957921 : Nat.Prime 2342189887957921 := Pratt.cert 2342189887957921 53 52 [2,2,2,2,2,3,5,7,11,13,41,47,197,12841] (by simp [p2,p3,p5,p7,p11,p13,p41,p47,p197,p12841])

theorem p2562458169483721 : Nat.Prime 2562458169483721 := Pratt.cert 2562458169483721 13 52 [2,2,2,3,3,5,47,97,4231,369013] (by simp [p2,p3,p5,p47,p97,p4231,p369013])

theorem p2658263686329721 : Nat.Prime 2658263686329721 := Pratt.cert 2658263686329721 11 52 [2,2,2,3,5,7,61,601,1423,60661] (by simp [p2,p3,p5,p7,p61,p601,p1423,p60661])

theorem p2772119068924441 : Nat.Prime 2772119068924441 := Pratt.cert 2772119068924441 14 52 [2,2,2,3,5,719,863,937,39733] (by simp [p2,p3,p5,p719,p863,p937,p39733])

theorem p2795321985115441 : Nat.Prime 2795321985115441 := Pratt.cert 2795321985115441 26 52 [2,2,2,2,3,5,11,23,47,131,277,26993] (by simp [p2,p3,p5,p11,p23,p47,p131,p277,p26993])

theorem p3379282250809561 : Nat.Prime 3379282250809561 := Pratt.cert 3379282250809561 13 52 [2,2,2,3,5,1511,1933,2267,4253] (by simp [p2,p3,p5,p1511,p1933,p2267,p4253])

theorem p3540100393778521 : Nat.Prime 3540100393778521 := Pratt.cert 3540100393778521 14 52 [2,2,2,3,5,11,13,139,2293,647261] (by simp [p2,p3,p5,p11,p13,p139,p2293,p647261])

theorem p3757987324633921 : Nat.Prime 3757987324633921 := Pratt.cert 3757987324633921 17 52 [2,2,2,2,2,2,3,5,7,7,19,89,97,487049] (by simp [p2,p3,p5,p7,p19,p89,p97,p487049])

theorem p4057120416902281 : Nat.Prime 4057120416902281 := Pratt.cert 4057120416902281 31 52 [2,2,2,3,5,7,13,73,113,601,74941] (by simp [p2,p3,p5,p7,p13,p73,p113,p601,p74941])

theorem p4384630176930121 : Nat.Prime 4384630176930121 := Pratt.cert 4384630176930121 7 52 [2,2,2,3,5,13,17,41,59,1613,42373] (by simp [p2,p3,p5,p13,p17,p41,p59,p1613,p42373])

end OMA.HigherPair.Primes

/-! Primality certificates for the concrete successor chains. -/
namespace OMA.HigherPair.Primes

theorem p4464920976830641 : Nat.Prime 4464920976830641 := Pratt.cert 4464920976830641 11 52 [2,2,2,2,3,3,3,3,3,5,4861,47248921] (by simp [p2,p3,p5,p4861,p47248921])

theorem p5363510095413121 : Nat.Prime 5363510095413121 := Pratt.cert 5363510095413121 17 53 [2,2,2,2,2,2,2,3,5,7,41,53,157,727,1609] (by simp [p2,p3,p5,p7,p41,p53,p157,p727,p1609])

theorem p6343408229110681 : Nat.Prime 6343408229110681 := Pratt.cert 6343408229110681 23 53 [2,2,2,3,5,7,13,29,37,61,379,23417] (by simp [p2,p3,p5,p7,p13,p29,p37,p61,p379,p23417])

theorem p7962616330541333 : Nat.Prime 7962616330541333 := Pratt.cert 7962616330541333 2 53 [2,2,17,6022553,19443133] (by simp [p2,p17,p6022553,p19443133])

theorem p8114917417192081 : Nat.Prime 8114917417192081 := Pratt.cert 8114917417192081 14 53 [2,2,2,2,3,3,3,5,11,17,19,83,12739637] (by simp [p2,p3,p5,p11,p17,p19,p83,p12739637])

theorem p8300542910365201 : Nat.Prime 8300542910365201 := Pratt.cert 8300542910365201 21 53 [2,2,2,2,3,5,5,11,29,43,227,701,3169] (by simp [p2,p3,p5,p11,p29,p43,p227,p701,p3169])

theorem p9424009690635961 : Nat.Prime 9424009690635961 := Pratt.cert 9424009690635961 13 54 [2,2,2,3,3,3,5,7,17,29,31,41,101,19697] (by simp [p2,p3,p5,p7,p17,p29,p31,p41,p101,p19697])

theorem p11263053934587001 : Nat.Prime 11263053934587001 := Pratt.cert 11263053934587001 17 54 [2,2,2,3,5,5,5,7,7,13,1021,1129,5113] (by simp [p2,p3,p5,p7,p13,p1021,p1129,p5113])

theorem p4395364214458815817 : Nat.Prime 4395364214458815817 := Pratt.cert 4395364214458815817 10 62 [2,2,2,3,23,7962616330541333] (by simp [p2,p3,p23,p7962616330541333])

theorem p10897905123110174382401 : Nat.Prime 10897905123110174382401 := Pratt.cert 10897905123110174382401 13 74 [2,2,2,2,2,2,5,5,11,11,2017,27908196453877] (by simp [p2,p5,p11,p2017,p27908196453877])

theorem p1461337755163843928470427401 : Nat.Prime 1461337755163843928470427401 := Pratt.cert 1461337755163843928470427401 11 91 [2,2,2,3,5,5,17,29,97,739,2377,174877,165796129] (by simp [p2,p3,p5,p17,p29,p97,p739,p2377,p174877,p165796129])

theorem p2922675510327687856940854801 : Nat.Prime 2922675510327687856940854801 := Pratt.cert 2922675510327687856940854801 7 92 [2,2,2,2,3,5,5,17,29,97,739,2377,174877,165796129] (by simp [p2,p3,p5,p17,p29,p97,p739,p2377,p174877,p165796129])

theorem p6238867471966995629304138001 : Nat.Prime 6238867471966995629304138001 := Pratt.cert 6238867471966995629304138001 11 93 [2,2,2,2,3,5,5,5,13,17,97,137,271,2269,575792691433] (by simp [p2,p3,p5,p13,p17,p97,p137,p271,p2269,p575792691433])

theorem p7433831871304980212936333041 : Nat.Prime 7433831871304980212936333041 := Pratt.cert 7433831871304980212936333041 7 93 [2,2,2,2,3,5,11,13,17,29,29,101,151,277,2657,7937,170057] (by simp [p2,p3,p5,p11,p13,p17,p29,p101,p151,p277,p2657,p7937,p170057])

theorem p180515049583689406175358304801 : Nat.Prime 180515049583689406175358304801 := Pratt.cert 180515049583689406175358304801 7 98 [2,2,2,2,2,3,3,5,5,11,17,17,619,42409,147089,2042497409] (by simp [p2,p3,p5,p11,p17,p619,p42409,p147089,p2042497409])

theorem p641199135402615924239606983201 : Nat.Prime 641199135402615924239606983201 := Pratt.cert 641199135402615924239606983201 7 100 [2,2,2,2,2,3,5,5,17,29,967,3217,989753,176007188353] (by simp [p2,p3,p5,p17,p29,p967,p3217,p989753,p176007188353])

theorem p4347488646554996077315997673121 : Nat.Prime 4347488646554996077315997673121 := Pratt.cert 4347488646554996077315997673121 14 102 [2,2,2,2,2,3,5,11,17,37,67,307,641,17681,733813,7652273] (by simp [p2,p3,p5,p11,p17,p37,p67,p307,p641,p17681,p733813,p7652273])

theorem p11580115765335601664901052325281 : Nat.Prime 11580115765335601664901052325281 := Pratt.cert 11580115765335601664901052325281 23 104 [2,2,2,2,2,3,5,7,7,17,89,347,809,34686121,33419729041] (by simp [p2,p3,p5,p7,p17,p89,p347,p809,p34686121,p33419729041])

theorem p20420142261830913650922659318161 : Nat.Prime 20420142261830913650922659318161 := Pratt.cert 20420142261830913650922659318161 14 105 [2,2,2,2,3,5,17,41,149,263,353,39970741,220778013697] (by simp [p2,p3,p5,p17,p41,p149,p263,p353,p39970741,p220778013697])

theorem p61733158903974217707034582596721 : Nat.Prime 61733158903974217707034582596721 := Pratt.cert 61733158903974217707034582596721 7 106 [2,2,2,2,3,5,17,29,59,151,1049,1117,9437,1414697,3743737] (by simp [p2,p3,p5,p17,p29,p59,p151,p1049,p1117,p9437,p1414697,p3743737])

theorem p71815767619073453890297691640961 : Nat.Prime 71815767619073453890297691640961 := Pratt.cert 71815767619073453890297691640961 7 106 [2,2,2,2,2,2,2,3,5,17,109,521,3793,5231,10947437,178371481] (by simp [p2,p3,p5,p17,p109,p521,p3793,p5231,p10947437,p178371481])

end OMA.HigherPair.Primes

/-! A wheel of small primes compresses the finite minimum check. -/
namespace OMA.HigherPair
def wheel : ℕ := 19361386640700823163471425054312320082662897612571563761906962414215012369856637179096947335243680669607531475629148240284399976570
def Allowed (z : ℕ) : Prop :=
  z.Coprime wheel ∧ ((2*z-1).Coprime wheel ∨ (4*z-1).Coprime wheel ∨
    (z<3200 ∧ (8*z-1).Coprime wheel))
instance (z : ℕ) : Decidable (Allowed z) := by unfold Allowed; infer_instance

theorem allowed_of_first {z q : ℕ} (zp : z.Prime) (qp : q.Prime) (lo : 2622≤z) (h : First z q) :
    Allowed z := by
  have wheelD : wheel∣Nat.factorial 317 := by decide +kernel
  have cp (d : ℕ) (dp : d.Prime) (lt : 317<d) : d.Coprime wheel :=
    (dp.coprime_factorial_of_lt lt).of_dvd_right wheelD
  refine ⟨cp z zp (by omega),?_⟩
  rcases h with eq|eq|⟨lt,eq⟩
  · exact Or.inl ((show 2*z-1=q by omega) ▸ cp q qp (by omega))
  · exact Or.inr (Or.inl ((show 4*z-1=q by omega) ▸ cp q qp (by omega)))
  · exact Or.inr (Or.inr ⟨lt,(show 8*z-1=q by omega) ▸ cp q qp (by omega)⟩)

end OMA.HigherPair

/-! Concrete obstructions for the quartic and eighth-power components. -/
namespace OMA.HigherPair
open Primes

theorem span2622 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 2622≤z) (hi : z<2878) : False := by
  have table : ∀i : Fin 256, Allowed (2622+i.val) →
      2622+i.val=2633 ∨ 2622+i.val=2657 ∨ 2622+i.val=2663 ∨ 2622+i.val=2693 ∨ 2622+i.val=2707 ∨ 2622+i.val=2719 ∨ 2622+i.val=2749 ∨ 2622+i.val=2791 ∨ 2622+i.val=2851 ∨ 2622+i.val=2861 := by decide +kernel
  let i : Fin 256 := ⟨z-2622,by omega⟩
  have eq : 2622+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 9435632369
      exact h.us 9435632369 3 5 p9435632369 h0 p3 p5
  · rcases hb with rfl|rfl
    · have h0 := h.dv 66697
      have h1 := h.nx 66697 33349 p66697 h0 p33349
      exact h.us 33349 5 19 p33349 h1 p5 p19
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 2729
      exact h.us 2729 3 5 p2729 h0 p3 p5
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 193
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 89
    · have h0 := h.dv 9084272768177
      exact h.us 9084272768177 3 5 p9084272768177 h0 p3 p5
  · rcases hb with rfl|rfl
    · have h0 := h.dv 76081
      have child := h.nx 76081 109 p76081 h0 p109
      exact h.sm 109 p109 child
    · exact h.lo 1153
  · rcases hb with rfl|rfl
    · exact h.lo 97
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 33033825748201
      have h1 := h.nx 33033825748201 20719 p33033825748201 h0 p20719
      exact h.us 20719 5 19 p20719 h1 p5 p19
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 33499739936521
      have child := h.nx 33499739936521 43 p33499739936521 h0 p43
      exact h.sm 43 p43 child
    · exact h.lo 17

theorem span2878 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 2878≤z) (hi : z<3134) : False := by
  have table : ∀i : Fin 256, Allowed (2878+i.val) →
      2878+i.val=2897 ∨ 2878+i.val=2953 ∨ 2878+i.val=2957 ∨ 2878+i.val=2971 ∨ 2878+i.val=3001 ∨ 2878+i.val=3011 ∨ 2878+i.val=3019 ∨ 2878+i.val=3037 ∨ 2878+i.val=3041 ∨ 2878+i.val=3049 ∨ 2878+i.val=3061 ∨ 2878+i.val=3067 ∨ 2878+i.val=3079 ∨ 2878+i.val=3109 ∨ 2878+i.val=3121 := by decide +kernel
  let i : Fin 256 := ⟨z-2878,by omega⟩
  have eq : 2878+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 1993
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 97
    · have h0 := h.dv 2922675510327687856940854801
      have h1 := h.nx 2922675510327687856940854801 1461337755163843928470427401 p2922675510327687856940854801 h0 p1461337755163843928470427401
      have h2 := h.nx 1461337755163843928470427401 4395364214458815817 p1461337755163843928470427401 h1 p4395364214458815817
      have child := h.nx 4395364214458815817 11 p4395364214458815817 h2 p11
      exact h.sm 11 p11 child
  · rcases hb with rfl|rfl
    · exact h.lo 73
    · have h0 := h.dv 52721
      exact h.us 52721 3 5 p52721 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 219937
      have child := h.nx 219937 277 p219937 h0 p277
      exact h.sm 277 p277 child
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 113
  · rcases hb with rfl|rfl
    · have h0 := h.dv 971561
      exact h.us 971561 3 5 p971561 h0 p3 p5
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 4565311649
      exact h.us 4565311649 3 5 p4565311649 h0 p3 p5
  · rcases hb with rfl|rfl
    · have h0 := h.dv 1972777
      exact h.us 1972777 31 991 p1972777 h0 p31 p991
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 193
  · rcases hb with rfl|rfl
    · have h0 := h.dv 40961
      exact h.us 40961 3 5 p40961 h0 p3 p5
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 4289
      exact h.us 4289 3 5 p4289 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 272619736561
      have h1 := h.nx 272619736561 136309868281 p272619736561 h0 p136309868281
      exact h.us 136309868281 7 223 p136309868281 h1 p7 p223
  · rcases hb with rfl|rfl
    · have h0 := h.dv 23833
      have child := h.nx 23833 17 p23833 h0 p17
      exact h.sm 17 p17 child
    · exact h.lo 17

theorem span3134 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 3134≤z) (hi : z<3390) : False := by
  have table : ∀i : Fin 256, Allowed (3134+i.val) →
      3134+i.val=3137 ∨ 3134+i.val=3163 ∨ 3134+i.val=3169 ∨ 3134+i.val=3181 ∨ 3134+i.val=3187 ∨ 3134+i.val=3191 ∨ 3134+i.val=3251 ∨ 3134+i.val=3319 ∨ 3134+i.val=3323 ∨ 3134+i.val=3331 := by decide +kernel
  let i : Fin 256 := ⟨z-3134,by omega⟩
  have eq : 3134+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 1020955777
      have child := h.nx 1020955777 353 p1020955777 h0 p353
      exact h.sm 353 p353 child
  · rcases hb with rfl|rfl
    · exact h.lo 241
    · have h0 := h.dv 18401
      exact h.us 18401 3 5 p18401 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 521
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 2609
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 19553
      exact h.us 19553 3 5 p19553 h0 p3 p5
  · rcases hb with rfl|rfl
    · have h0 := h.dv 51841459657681
      have child := h.nx 51841459657681 1039 p51841459657681 h0 p1039
      exact h.sm 1039 p1039 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 97
    · have h0 := h.dv 6238867471966995629304138001
      have h1 := h.nx 6238867471966995629304138001 14651557 p6238867471966995629304138001 h0 p14651557
      have h2 := h.nx 14651557 7325779 p14651557 h1 p7325779
      exact h.us 7325779 5 19 p7325779 h2 p5 p19
  · rcases hb with rfl|rfl
    · have h0 := h.dv 60673495204561
      have h1 := h.nx 60673495204561 3517 p60673495204561 h0 p3517
      have child := h.nx 3517 1759 p3517 h1 p1759
      exact h.sm 1759 p1759 child
    · exact h.lo 113
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 7433831871304980212936333041
      exact h.us 7433831871304980212936333041 7 223 p7433831871304980212936333041 h0 p7 p223
  · rcases hb with rfl|rfl
    · exact h.lo 97
    · exact h.lo 193

theorem span3390 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 3390≤z) (hi : z<3646) : False := by
  have table : ∀i : Fin 256, Allowed (3390+i.val) →
      3390+i.val=3391 ∨ 3390+i.val=3407 ∨ 3390+i.val=3491 ∨ 3390+i.val=3499 ∨ 3390+i.val=3527 ∨ 3390+i.val=3529 ∨ 3390+i.val=3581 ∨ 3390+i.val=3607 := by decide +kernel
  let i : Fin 256 := ⟨z-3390,by omega⟩
  have eq : 3390+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 577
  · rcases hb with rfl|rfl
    · have h0 := h.dv 67368757653601
      have h1 := h.nx 67368757653601 33684378826801 p67368757653601 h0 p33684378826801
      have child := h.nx 33684378826801 11 p33684378826801 h1 p11
      exact h.sm 11 p11 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 1257953
      exact h.us 1257953 3 5 p1257953 h0 p3 p5
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 577
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 241
    · exact h.lo 17

theorem span3646 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 3646≤z) (hi : z<3902) : False := by
  have table : ∀i : Fin 256, Allowed (3646+i.val) →
      3646+i.val=3671 ∨ 3646+i.val=3697 ∨ 3646+i.val=3709 ∨ 3646+i.val=3739 ∨ 3646+i.val=3769 ∨ 3646+i.val=3797 ∨ 3646+i.val=3833 ∨ 3646+i.val=3863 ∨ 3646+i.val=3877 := by decide +kernel
  let i : Fin 256 := ⟨z-3646,by omega⟩
  have eq : 3646+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · have h0 := h.dv 90804535745041
      exact h.us 90804535745041 7 223 p90804535745041 h0 p7 p223
    · have h0 := h.dv 34033
      exact h.us 34033 7 223 p34033 h0 p7 p223
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 226433
      exact h.us 226433 3 5 p226433 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 137
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 97721891587321
      exact h.us 97721891587321 31 991 p97721891587321 h0 p31 p991
    · have h0 := h.dv 26801633
      exact h.us 26801633 3 5 p26801633 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 5081
      exact h.us 5081 3 5 p5081 h0 p3 p5
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 193
  · rcases hb with rfl|rfl
    · exact h.lo 457
    · exact h.lo 193
  · rcases hb with rfl|rfl
    · exact h.lo 137
    · exact h.lo 113

theorem span3902 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 3902≤z) (hi : z<4158) : False := by
  have table : ∀i : Fin 256, Allowed (3902+i.val) →
      3902+i.val=3911 ∨ 3902+i.val=3917 ∨ 3902+i.val=3947 ∨ 3902+i.val=3967 ∨ 3902+i.val=4027 ∨ 3902+i.val=4051 ∨ 3902+i.val=4091 ∨ 3902+i.val=4111 := by decide +kernel
  let i : Fin 256 := ⟨z-3902,by omega⟩
  have eq : 3902+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 113
    · have h0 := h.dv 11126021519009
      exact h.us 11126021519009 3 5 p11126021519009 h0 p3 p5
  · rcases hb with rfl|rfl
    · have h0 := h.dv 117702121433161
      exact h.us 117702121433161 7 223 p117702121433161 h0 p7 p223
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 206177
      exact h.us 206177 3 5 p206177 h0 p3 p5
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 123827985096961
      have h1 := h.nx 123827985096961 61913992548481 p123827985096961 h0 p61913992548481
      have h2 := h.nx 61913992548481 5471 p61913992548481 h1 p5471
      exact h.us 5471 3 5 p5471 h2 p3 p5
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 9281
      exact h.us 9281 3 5 p9281 h0 p3 p5
  · rcases hb with rfl|rfl
    · have h0 := h.dv 134653912590601
      have h1 := h.nx 134653912590601 67326956295301 p134653912590601 h0 p67326956295301
      have child := h.nx 67326956295301 11 p67326956295301 h1 p11
      exact h.sm 11 p11 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 2753
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 2833
    · exact h.lo 17

theorem span4158 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 4158≤z) (hi : z<4414) : False := by
  have table : ∀i : Fin 256, Allowed (4158+i.val) →
      4158+i.val=4159 ∨ 4158+i.val=4177 ∨ 4158+i.val=4211 ∨ 4158+i.val=4231 ∨ 4158+i.val=4241 ∨ 4158+i.val=4253 ∨ 4158+i.val=4261 ∨ 4158+i.val=4339 ∨ 4158+i.val=4357 ∨ 4158+i.val=4373 := by decide +kernel
  let i : Fin 256 := ⟨z-4158,by omega⟩
  have eq : 4158+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 2609
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 152204644617121
      have child := h.nx 152204644617121 37 p152204644617121 h0 p37
      exact h.sm 37 p37 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 521
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 1697
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 97
  · rcases hb with rfl|rfl
    · have h0 := h.dv 4513
      have child := h.nx 4513 37 p4513 h0 p37
      exact h.sm 37 p37 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 3001
    · exact h.lo 1409
  · rcases hb with rfl|rfl
    · have h0 := h.dv 180185667967801
      exact h.us 180185667967801 7 223 p180185667967801 h0 p7 p223
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 97

end OMA.HigherPair

/-! Concrete obstructions for the quartic and eighth-power components. -/
namespace OMA.HigherPair
open Primes

theorem span4414 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 4414≤z) (hi : z<4670) : False := by
  have table : ∀i : Fin 256, Allowed (4414+i.val) →
      4414+i.val=4421 ∨ 4414+i.val=4447 ∨ 4414+i.val=4457 ∨ 4414+i.val=4463 ∨ 4414+i.val=4481 ∨ 4414+i.val=4493 ∨ 4414+i.val=4507 ∨ 4414+i.val=4567 ∨ 4414+i.val=4591 ∨ 4414+i.val=4621 ∨ 4414+i.val=4639 := by decide +kernel
  let i : Fin 256 := ⟨z-4414,by omega⟩
  have eq : 4414+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · have h0 := h.dv 428161
      exact h.us 428161 7 223 p428161 h0 p7 p223
    · exact h.lo 337
  · rcases hb with rfl|rfl
    · have h0 := h.dv 195541310802241
      have h1 := h.nx 195541310802241 2075257 p195541310802241 h0 p2075257
      have child := h.nx 2075257 17 p2075257 h1 p17
      exact h.sm 17 p17 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 197306112896401
      have h1 := h.nx 197306112896401 98653056448201 p197306112896401 h0 p98653056448201
      have h2 := h.nx 98653056448201 49326528224101 p98653056448201 h1 p49326528224101
      have child := h.nx 49326528224101 1697 p49326528224101 h2 p1697
      exact h.sm 1697 p1697 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 2007689329
      exact h.us 2007689329 5 19 p2007689329 h0 p5 p19
  · rcases hb with rfl|rfl
    · exact h.lo 1217
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 1601
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 2753
  · rcases hb with rfl|rfl
    · have h0 := h.dv 217517423692561
      exact h.us 217517423692561 7 223 p217517423692561 h0 p7 p223
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 89
    · exact h.lo 113
  · rcases hb with rfl|rfl
    · exact h.lo 73
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 370241
      exact h.us 370241 3 5 p370241 h0 p3 p5

theorem span4670 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 4670≤z) (hi : z<4926) : False := by
  have table : ∀i : Fin 256, Allowed (4670+i.val) →
      4670+i.val=4673 ∨ 4670+i.val=4801 ∨ 4670+i.val=4817 ∨ 4670+i.val=4831 ∨ 4670+i.val=4861 ∨ 4670+i.val=4871 ∨ 4670+i.val=4877 ∨ 4670+i.val=4909 := by decide +kernel
  let i : Fin 256 := ⟨z-4670,by omega⟩
  have eq : 4670+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 113
  · rcases hb with rfl|rfl
    · have h0 := h.dv 265642053129601
      have child := h.nx 265642053129601 349 p265642053129601 h0 p349
      exact h.sm 349 p349 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 97
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 13337
      exact h.us 13337 3 5 p13337 h0 p3 p5
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 8737
      have child := h.nx 8737 17 p8737 h0 p17
      exact h.sm 17 p17 child
    · have h0 := h.dv 31709089
      exact h.us 31709089 5 19 p31709089 h0 p5 p19
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 2055953
      exact h.us 2055953 3 5 p2055953 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 97
  · rcases hb with rfl|rfl
    · have h0 := h.dv 290363573577481
      have child := h.nx 290363573577481 211 p290363573577481 h0 p211
      exact h.sm 211 p211 child
    · exact h.lo 337

theorem span4926 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 4926≤z) (hi : z<5182) : False := by
  have table : ∀i : Fin 256, Allowed (4926+i.val) →
      4926+i.val=4951 ∨ 4926+i.val=4967 ∨ 4926+i.val=4973 ∨ 4926+i.val=4987 ∨ 4926+i.val=5003 ∨ 4926+i.val=5081 ∨ 4926+i.val=5087 ∨ 4926+i.val=5153 ∨ 4926+i.val=5167 ∨ 4926+i.val=5179 := by decide +kernel
  let i : Fin 256 := ⟨z-4926,by omega⟩
  have eq : 4926+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · have h0 := h.dv 147089
      exact h.us 147089 3 5 p147089 h0 p3 p5
    · have h0 := h.dv 180515049583689406175358304801
      exact h.us 180515049583689406175358304801 7 223 p180515049583689406175358304801 h0 p7 p223
  · rcases hb with rfl|rfl
    · exact h.lo 2953
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 1213250151073
      have child := h.nx 1213250151073 13 p1213250151073 h0 p13
      exact h.sm 13 p13 child
  · rcases hb with rfl|rfl
    · have h0 := h.dv 23041
      have child := h.nx 23041 41 p23041 h0 p41
      exact h.sm 41 p41 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 313
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 98737
      have h1 := h.nx 98737 49369 p98737 h0 p49369
      exact h.us 49369 5 19 p49369 h1 p5 p19
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · have h0 := h.dv 54808417
      exact h.us 54808417 7 223 p54808417 h0 p7 p223
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 97
  · rcases hb with rfl|rfl
    · exact h.lo 521
    · have h0 := h.dv 238673
      exact h.us 238673 3 5 p238673 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 353
    · exact h.lo 17

theorem span5182 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 5182≤z) (hi : z<5438) : False := by
  have table : ∀i : Fin 256, Allowed (5182+i.val) →
      5182+i.val=5227 ∨ 5182+i.val=5237 ∨ 5182+i.val=5297 ∨ 5182+i.val=5303 ∨ 5182+i.val=5381 ∨ 5182+i.val=5419 ∨ 5182+i.val=5431 := by decide +kernel
  let i : Fin 256 := ⟨z-5182,by omega⟩
  have eq : 5182+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 31436129
      exact h.us 31436129 3 5 p31436129 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 1009
    · have h0 := h.dv 35521
      have h1 := h.nx 35521 17761 p35521 h0 p17761
      have child := h.nx 17761 83 p17761 h1 p83
      exact h.sm 83 p83 child
  · rcases hb with rfl|rfl
    · have h0 := h.dv 393631546143841
      have h1 := h.nx 393631546143841 21379 p393631546143841 h0 p21379
      exact h.us 21379 5 19 p21379 h1 p5 p19
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · have h0 := h.dv 14897
      exact h.us 14897 3 5 p14897 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 1361
  · rcases hb with rfl|rfl
    · have h0 := h.dv 64991321
      exact h.us 64991321 3 5 p64991321 h0 p3 p5
    · exact h.lo 593
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 193

theorem span5438 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 5438≤z) (hi : z<5694) : False := by
  have table : ∀i : Fin 256, Allowed (5438+i.val) →
      5438+i.val=5479 ∨ 5438+i.val=5501 ∨ 5438+i.val=5507 ∨ 5438+i.val=5531 ∨ 5438+i.val=5557 ∨ 5438+i.val=5573 ∨ 5438+i.val=5581 ∨ 5438+i.val=5659 := by decide +kernel
  let i : Fin 256 := ⟨z-5438,by omega⟩
  have eq : 5438+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 97
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 58073
      exact h.us 58073 3 5 p58073 h0 p3 p5
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 60689
      exact h.us 60689 3 5 p60689 h0 p3 p5
    · exact h.lo 1361
  · rcases hb with rfl|rfl
    · exact h.lo 281
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 323233
      have child := h.nx 323233 29 p323233 h0 p29
      exact h.sm 29 p29 child
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 113
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 120641
      exact h.us 120641 3 5 p120641 h0 p3 p5

theorem span5694 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 5694≤z) (hi : z<5950) : False := by
  have table : ∀i : Fin 256, Allowed (5694+i.val) →
      5694+i.val=5741 ∨ 5694+i.val=5749 ∨ 5694+i.val=5783 ∨ 5694+i.val=5801 ∨ 5694+i.val=5807 ∨ 5694+i.val=5813 ∨ 5694+i.val=5839 ∨ 5694+i.val=5843 ∨ 5694+i.val=5851 := by decide +kernel
  let i : Fin 256 := ⟨z-5694,by omega⟩
  have eq : 5694+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · have h0 := h.dv 18289
      exact h.us 18289 5 19 p18289 h0 p5 p19
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 546184333551001
      have h1 := h.nx 546184333551001 273092166775501 p546184333551001 h0 p273092166775501
      have h2 := h.nx 273092166775501 3607 p273092166775501 h1 p3607
      have child := h.nx 3607 11 p3607 h2 p11
      exact h.sm 11 p11 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 25673
      exact h.us 25673 3 5 p25673 h0 p3 p5
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 3217
    · have h0 := h.dv 641199135402615924239606983201
      exact h.us 641199135402615924239606983201 7 223 p641199135402615924239606983201 h0 p7 p223
  · rcases hb with rfl|rfl
    · exact h.lo 113
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 233
    · exact h.lo 401
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 17537857
      have child := h.nx 17537857 13 p17537857 h0 p13
      exact h.sm 13 p13 child
  · rcases hb with rfl|rfl
    · have h0 := h.dv 26449
      exact h.us 26449 5 19 p26449 h0 p5 p19
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 268529
      exact h.us 268529 3 5 p268529 h0 p3 p5
    · exact h.lo 17

theorem span5950 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 5950≤z) (hi : z<6206) : False := by
  have table : ∀i : Fin 256, Allowed (5950+i.val) →
      5950+i.val=6011 ∨ 5950+i.val=6037 ∨ 5950+i.val=6079 ∨ 5950+i.val=6121 ∨ 5950+i.val=6143 ∨ 5950+i.val=6151 ∨ 5950+i.val=6173 := by decide +kernel
  let i : Fin 256 := ⟨z-5950,by omega⟩
  have eq : 5950+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · have h0 := h.dv 652765083979321
      have child := h.nx 652765083979321 151 p652765083979321 h0 p151
      exact h.sm 151 p151 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 113
  · rcases hb with rfl|rfl
    · have h0 := h.dv 682807963943041
      exact h.us 682807963943041 7 223 p682807963943041 h0 p7 p223
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 673
    · exact h.lo 1249
  · rcases hb with rfl|rfl
    · have h0 := h.dv 996601
      have h1 := h.nx 996601 498301 p996601 h0 p498301
      exact h.us 498301 7 223 p498301 h1 p7 p223
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 337
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 113

end OMA.HigherPair

/-! Concrete obstructions for the quartic and eighth-power components. -/
namespace OMA.HigherPair
open Primes

theorem span6206 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 6206≤z) (hi : z<6462) : False := by
  have table : ∀i : Fin 256, Allowed (6206+i.val) →
      6206+i.val=6211 ∨ 6206+i.val=6217 ∨ 6206+i.val=6229 ∨ 6206+i.val=6271 ∨ 6206+i.val=6277 ∨ 6206+i.val=6287 ∨ 6206+i.val=6301 ∨ 6206+i.val=6311 ∨ 6206+i.val=6353 ∨ 6206+i.val=6361 ∨ 6206+i.val=6379 ∨ 6206+i.val=6421 ∨ 6206+i.val=6427 := by decide +kernel
  let i : Fin 256 := ⟨z-6206,by omega⟩
  have eq : 6206+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · have h0 := h.dv 744073986231721
      have h1 := h.nx 744073986231721 4663 p744073986231721 h0 p4663
      have child := h.nx 4663 11 p4663 h1 p11
      exact h.sm 11 p11 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 17877289
      exact h.us 17877289 5 19 p17877289 h0 p5 p19
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 2735809
      exact h.us 2735809 5 19 p2735809 h0 p5 p19
  · rcases hb with rfl|rfl
    · exact h.lo 2609
    · exact h.lo 2417
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 977
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 1553
  · rcases hb with rfl|rfl
    · exact h.lo 1489
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 73
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 827904823636441
      have h1 := h.nx 827904823636441 413952411818221 p827904823636441 h0 p413952411818221
      have h2 := h.nx 413952411818221 5741 p413952411818221 h1 p5741
      exact h.us 5741 3 5 p5741 h2 p3 p5
    · have h0 := h.dv 393697
      have child := h.nx 393697 101 p393697 h0 p101
      exact h.sm 101 p101 child
  · rcases hb with rfl|rfl
    · exact h.lo 257
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 233
    · exact h.lo 257

theorem span6462 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 6462≤z) (hi : z<6718) : False := by
  have table : ∀i : Fin 256, Allowed (6462+i.val) →
      6462+i.val=6521 ∨ 6462+i.val=6547 ∨ 6462+i.val=6551 ∨ 6462+i.val=6563 ∨ 6462+i.val=6691 ∨ 6462+i.val=6709 := by decide +kernel
  let i : Fin 256 := ⟨z-6462,by omega⟩
  have eq : 6462+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 929
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 88286578506289
      exact h.us 88286578506289 5 19 p88286578506289 h0 p5 p19
  · rcases hb with rfl|rfl
    · exact h.lo 569
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 401
  · rcases hb with rfl|rfl
    · exact h.lo 1361
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 1012980702041881
      exact h.us 1012980702041881 7 223 p1012980702041881 h0 p7 p223
    · exact h.lo 17

theorem span6718 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 6718≤z) (hi : z<6974) : False := by
  have table : ∀i : Fin 256, Allowed (6718+i.val) →
      6718+i.val=6737 ∨ 6718+i.val=6761 ∨ 6718+i.val=6803 ∨ 6718+i.val=6841 ∨ 6718+i.val=6857 ∨ 6718+i.val=6961 ∨ 6718+i.val=6967 ∨ 6718+i.val=6971 := by decide +kernel
  let i : Fin 256 := ⟨z-6718,by omega⟩
  have eq : 6718+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · have h0 := h.dv 270913
      exact h.us 270913 7 223 p270913 h0 p7 p223
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 313
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 89
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 449
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 14561
      exact h.us 14561 3 5 p14561 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 199721
      exact h.us 199721 3 5 p199721 h0 p3 p5
    · exact h.lo 113

theorem span6974 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 6974≤z) (hi : z<7230) : False := by
  have table : ∀i : Fin 256, Allowed (6974+i.val) →
      6974+i.val=7013 ∨ 6974+i.val=7103 ∨ 6974+i.val=7151 ∨ 6974+i.val=7193 ∨ 6974+i.val=7211 ∨ 6974+i.val=7219 := by decide +kernel
  let i : Fin 256 := ⟨z-6974,by omega⟩
  have eq : 6974+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 94231169
      exact h.us 94231169 3 5 p94231169 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 73
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 20216641
      have child := h.nx 20216641 83 p20216641 h0 p83
      exact h.sm 83 p83 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 433
  · rcases hb with rfl|rfl
    · exact h.lo 97
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17

theorem span7230 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 7230≤z) (hi : z<7486) : False := by
  have table : ∀i : Fin 256, Allowed (7230+i.val) →
      7230+i.val=7283 ∨ 7230+i.val=7297 ∨ 7230+i.val=7369 ∨ 7230+i.val=7411 ∨ 7230+i.val=7451 := by decide +kernel
  let i : Fin 256 := ⟨z-7230,by omega⟩
  have eq : 7230+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · have h0 := h.dv 172993
      have child := h.nx 172993 67 p172993 h0 p67
      exact h.sm 67 p67 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 353
    · exact h.lo 113
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 4347488646554996077315997673121
      exact h.us 4347488646554996077315997673121 7 223 p4347488646554996077315997673121 h0 p7 p223
  · rcases hb with rfl|rfl
    · have h0 := h.dv 1605761
      exact h.us 1605761 3 5 p1605761 h0 p3 p5
    · exact h.lo 673
  · rcases hb with rfl|rfl
    · have h0 := h.dv 4687686217
      have child := h.nx 4687686217 157 p4687686217 h0 p157
      exact h.sm 157 p157 child
    · exact h.lo 17

theorem span7486 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 7486≤z) (hi : z<7742) : False := by
  have table : ∀i : Fin 256, Allowed (7486+i.val) →
      7486+i.val=7487 ∨ 7486+i.val=7507 ∨ 7486+i.val=7523 ∨ 7486+i.val=7537 ∨ 7486+i.val=7547 ∨ 7486+i.val=7561 ∨ 7486+i.val=7577 ∨ 7486+i.val=7607 ∨ 7486+i.val=7621 ∨ 7486+i.val=7639 ∨ 7486+i.val=7681 ∨ 7486+i.val=7687 ∨ 7486+i.val=7691 := by decide +kernel
  let i : Fin 256 := ⟨z-7486,by omega⟩
  have eq : 7486+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · have h0 := h.dv 51521
      exact h.us 51521 3 5 p51521 h0 p3 p5
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 313
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 113
  · rcases hb with rfl|rfl
    · have h0 := h.dv 4100177
      exact h.us 4100177 3 5 p4100177 h0 p3 p5
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 241
  · rcases hb with rfl|rfl
    · exact h.lo 3313
    · have h0 := h.dv 15137
      exact h.us 15137 3 5 p15137 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 89
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 3361
  · rcases hb with rfl|rfl
    · have h0 := h.dv 62761
      exact h.us 62761 7 223 p62761 h0 p7 p223
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 653929
      exact h.us 653929 5 19 p653929 h0 p5 p19
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 73
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 89
    · exact h.lo 17

theorem span7742 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 7742≤z) (hi : z<7998) : False := by
  have table : ∀i : Fin 256, Allowed (7742+i.val) →
      7742+i.val=7817 ∨ 7742+i.val=7867 ∨ 7742+i.val=7883 ∨ 7742+i.val=7907 ∨ 7742+i.val=7951 := by decide +kernel
  let i : Fin 256 := ⟨z-7742,by omega⟩
  have eq : 7742+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 1915166802258361
      have child := h.nx 1915166802258361 157 p1915166802258361 h0 p157
      exact h.sm 157 p157 child
    · exact h.lo 673
  · rcases hb with rfl|rfl
    · have h0 := h.dv 269473
      have child := h.nx 269473 67 p269473 h0 p67
      exact h.sm 67 p67 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 577
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17

end OMA.HigherPair

/-! Concrete obstructions for the quartic and eighth-power components. -/
namespace OMA.HigherPair
open Primes

theorem span7998 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 7998≤z) (hi : z<8254) : False := by
  have table : ∀i : Fin 256, Allowed (7998+i.val) →
      7998+i.val=8017 ∨ 7998+i.val=8081 ∨ 7998+i.val=8093 ∨ 7998+i.val=8111 ∨ 7998+i.val=8117 ∨ 7998+i.val=8123 ∨ 7998+i.val=8147 ∨ 7998+i.val=8167 ∨ 7998+i.val=8191 ∨ 7998+i.val=8209 ∨ 7998+i.val=8243 := by decide +kernel
  let i : Fin 256 := ⟨z-7998,by omega⟩
  have eq : 7998+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · have h0 := h.dv 2065463566649761
      exact h.us 2065463566649761 31 991 p2065463566649761 h0 p31 p991
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 73
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 73
    · exact h.lo 593
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 70214609
      exact h.us 70214609 3 5 p70214609 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 449
  · rcases hb with rfl|rfl
    · have h0 := h.dv 2176886656315321
      exact h.us 2176886656315321 7 223 p2176886656315321 h0 p7 p223
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 11617
      have child := h.nx 11617 37 p11617 h0 p37
      exact h.sm 37 p37 child
    · exact h.lo 337
  · rcases hb with rfl|rfl
    · exact h.lo 233
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 2250700503367681
      have h1 := h.nx 2250700503367681 59228960614939 p2250700503367681 h0 p59228960614939
      exact h.us 59228960614939 5 19 p59228960614939 h1 p5 p19
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 113
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 2417

theorem span8254 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 8254≤z) (hi : z<8510) : False := by
  have table : ∀i : Fin 256, Allowed (8254+i.val) →
      8254+i.val=8273 ∨ 8254+i.val=8287 ∨ 8254+i.val=8317 ∨ 8254+i.val=8329 ∨ 8254+i.val=8387 ∨ 8254+i.val=8461 := by decide +kernel
  let i : Fin 256 := ⟨z-8254,by omega⟩
  have eq : 8254+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · have h0 := h.dv 2342189887957921
      have h1 := h.nx 2342189887957921 4513 p2342189887957921 h0 p4513
      have child := h.nx 4513 37 p4513 h1 p37
      exact h.sm 37 p37 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 2609
  · rcases hb with rfl|rfl
    · exact h.lo 1409
    · exact h.lo 641
  · rcases hb with rfl|rfl
    · exact h.lo 89
    · have h0 := h.dv 11580115765335601664901052325281
      have h1 := h.nx 11580115765335601664901052325281 22147 p11580115765335601664901052325281 h0 p22147
      exact h.us 22147 7 223 p22147 h1 p7 p223
  · rcases hb with rfl|rfl
    · have h0 := h.dv 112097
      exact h.us 112097 3 5 p112097 h0 p3 p5
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 2562458169483721
      have child := h.nx 2562458169483721 157 p2562458169483721 h0 p157
      exact h.sm 157 p157 child
    · exact h.lo 17

theorem span8510 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 8510≤z) (hi : z<8766) : False := by
  have table : ∀i : Fin 256, Allowed (8510+i.val) →
      8510+i.val=8521 ∨ 8510+i.val=8527 ∨ 8510+i.val=8537 ∨ 8510+i.val=8539 ∨ 8510+i.val=8543 ∨ 8510+i.val=8629 ∨ 8510+i.val=8647 ∨ 8510+i.val=8663 ∨ 8510+i.val=8689 ∨ 8510+i.val=8741 := by decide +kernel
  let i : Fin 256 := ⟨z-8510,by omega⟩
  have eq : 8510+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · have h0 := h.dv 623041
      exact h.us 623041 7 223 p623041 h0 p7 p223
    · exact h.lo 353
  · rcases hb with rfl|rfl
    · have h0 := h.dv 57306761
      exact h.us 57306761 3 5 p57306761 h0 p3 p5
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 1489
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 2658263686329721
      have h1 := h.nx 2658263686329721 1870951 p2658263686329721 h0 p1870951
      have child := h.nx 1870951 17 p1870951 h1 p17
      exact h.sm 17 p17 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 1361
  · rcases hb with rfl|rfl
    · have h0 := h.dv 2772119068924441
      have h1 := h.nx 2772119068924441 219829 p2772119068924441 h0 p219829
      exact h.us 219829 5 19 p219829 h1 p5 p19
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 2795321985115441
      exact h.sq 2795321985115441 79 p2795321985115441 h0 (by decide +kernel) p79 (by decide) (by decide) (by decide +kernel)
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 4817
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 401
  · rcases hb with rfl|rfl
    · have h0 := h.dv 639361
      have h1 := h.nx 639361 319681 p639361 h0 p319681
      exact h.sq 319681 11 p319681 h1 (by decide +kernel) p11 (by decide) (by decide) (by decide +kernel)
    · exact h.lo 17

theorem span8766 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 8766≤z) (hi : z<9022) : False := by
  have table : ∀i : Fin 256, Allowed (8766+i.val) →
      8766+i.val=8807 ∨ 8766+i.val=8831 ∨ 8766+i.val=8933 ∨ 8766+i.val=8941 ∨ 8766+i.val=8951 ∨ 8766+i.val=8963 ∨ 8766+i.val=9007 := by decide +kernel
  let i : Fin 256 := ⟨z-8766,by omega⟩
  have eq : 8766+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 577
    · have h0 := h.dv 2472209
      exact h.us 2472209 3 5 p2472209 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 784978609
      exact h.us 784978609 5 19 p784978609 h0 p5 p19
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 429448568047777
      have h1 := h.nx 429448568047777 214724284023889 p429448568047777 h0 p214724284023889
      exact h.us 214724284023889 5 19 p214724284023889 h1 p5 p19
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · have h0 := h.dv 20420142261830913650922659318161
      exact h.us 20420142261830913650922659318161 7 223 p20420142261830913650922659318161 h0 p7 p223
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 97
  · rcases hb with rfl|rfl
    · have h0 := h.dv 10932881
      exact h.us 10932881 3 5 p10932881 h0 p3 p5
    · exact h.lo 257
  · rcases hb with rfl|rfl
    · exact h.lo 5273
    · exact h.lo 17

theorem span9022 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 9022≤z) (hi : z<9278) : False := by
  have table : ∀i : Fin 256, Allowed (9022+i.val) →
      9022+i.val=9049 ∨ 9022+i.val=9067 ∨ 9022+i.val=9091 ∨ 9022+i.val=9109 ∨ 9022+i.val=9127 ∨ 9022+i.val=9151 ∨ 9022+i.val=9157 ∨ 9022+i.val=9161 ∨ 9022+i.val=9173 ∨ 9022+i.val=9199 ∨ 9022+i.val=9241 ∨ 9022+i.val=9277 := by decide +kernel
  let i : Fin 256 := ⟨z-9022,by omega⟩
  have eq : 9022+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · have h0 := h.dv 30313
      have child := h.nx 30313 23 p30313 h0 p23
      exact h.sm 23 p23 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 3379282250809561
      have h1 := h.nx 3379282250809561 22369 p3379282250809561 h0 p22369
      exact h.us 22369 5 19 p22369 h1 p5 p19
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 961633
      have child := h.nx 961633 283 p961633 h0 p283
      exact h.sm 283 p283 child
    · exact h.lo 97
  · rcases hb with rfl|rfl
    · exact h.lo 113
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 1022822609
      exact h.us 1022822609 3 5 p1022822609 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 97
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 577
  · rcases hb with rfl|rfl
    · have h0 := h.dv 3540100393778521
      exact h.us 3540100393778521 7 223 p3540100393778521 h0 p7 p223
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 10897905123110174382401
      exact h.us 10897905123110174382401 3 5 p10897905123110174382401 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 433
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 3213377
      exact h.us 3213377 3 5 p3213377 h0 p3 p5
    · exact h.lo 17

theorem span9278 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 9278≤z) (hi : z<9534) : False := by
  have table : ∀i : Fin 256, Allowed (9278+i.val) →
      9278+i.val=9281 ∨ 9278+i.val=9293 ∨ 9278+i.val=9311 ∨ 9278+i.val=9319 ∨ 9278+i.val=9341 ∨ 9278+i.val=9371 ∨ 9278+i.val=9377 ∨ 9278+i.val=9397 ∨ 9278+i.val=9437 ∨ 9278+i.val=9491 ∨ 9278+i.val=9497 ∨ 9278+i.val=9521 := by decide +kernel
  let i : Fin 256 := ⟨z-9278,by omega⟩
  have eq : 9278+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 73
    · have h0 := h.dv 91153
      exact h.us 91153 7 223 p91153 h0 p7 p223
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 3757987324633921
      have child := h.nx 3757987324633921 37 p3757987324633921 h0 p37
      exact h.sm 37 p37 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 9985057
      have child := h.nx 9985057 41 p9985057 h0 p41
      exact h.sm 41 p41 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 1095569
      exact h.us 1095569 3 5 p1095569 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 2897
    · have h0 := h.dv 23211889
      exact h.us 23211889 5 19 p23211889 h0 p5 p19
  · rcases hb with rfl|rfl
    · exact h.lo 2609
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 113
    · exact h.lo 97
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 13009
      exact h.us 13009 5 19 p13009 h0 p5 p19
  · rcases hb with rfl|rfl
    · have h0 := h.dv 4057120416902281
      have h1 := h.nx 4057120416902281 4736653 p4057120416902281 h0 p4736653
      have child := h.nx 4736653 13 p4736653 h1 p13
      exact h.sm 13 p13 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 1217
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 449
    · exact h.lo 193

theorem span9534 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 9534≤z) (hi : z<9790) : False := by
  have table : ∀i : Fin 256, Allowed (9534+i.val) →
      9534+i.val=9619 ∨ 9534+i.val=9677 ∨ 9534+i.val=9721 ∨ 9534+i.val=9739 ∨ 9534+i.val=9743 := by decide +kernel
  let i : Fin 256 := ⟨z-9534,by omega⟩
  have eq : 9534+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · have h0 := h.dv 1256009
      exact h.us 1256009 3 5 p1256009 h0 p3 p5
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 4384630176930121
      exact h.us 4384630176930121 7 223 p4384630176930121 h0 p7 p223
    · exact h.lo 193
  · rcases hb with rfl|rfl
    · have h0 := h.dv 4464920976830641
      have child := h.nx 4464920976830641 397 p4464920976830641 h0 p397
      exact h.sm 397 p397 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 138401
      exact h.us 138401 3 5 p138401 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 337

end OMA.HigherPair

/-! Concrete obstructions for the quartic and eighth-power components. -/
namespace OMA.HigherPair
open Primes

theorem span9790 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 9790≤z) (hi : z<10046) : False := by
  have table : ∀i : Fin 256, Allowed (9790+i.val) →
      9790+i.val=9791 ∨ 9790+i.val=9859 ∨ 9790+i.val=9901 ∨ 9790+i.val=9907 ∨ 9790+i.val=9931 := by decide +kernel
  let i : Fin 256 := ⟨z-9790,by omega⟩
  have eq : 9790+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 1409
    · exact h.lo 113
  · rcases hb with rfl|rfl
    · have h0 := h.dv 11382353
      exact h.us 11382353 3 5 p11382353 h0 p3 p5
    · have h0 := h.dv 148807921
      have child := h.nx 148807921 47 p148807921 h0 p47
      exact h.sm 47 p47 child
  · rcases hb with rfl|rfl
    · have h0 := h.dv 1607513
      exact h.us 1607513 3 5 p1607513 h0 p3 p5
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 2788529
      exact h.us 2788529 3 5 p2788529 h0 p3 p5
    · exact h.lo 193
  · rcases hb with rfl|rfl
    · exact h.lo 89
    · exact h.lo 17

theorem span10046 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 10046≤z) (hi : z<10302) : False := by
  have table : ∀i : Fin 256, Allowed (10046+i.val) →
      10046+i.val=10133 ∨ 10046+i.val=10177 ∨ 10046+i.val=10193 ∨ 10046+i.val=10253 ∨ 10046+i.val=10267 ∨ 10046+i.val=10301 := by decide +kernel
  let i : Fin 256 := ⟨z-10046,by omega⟩
  have eq : 10046+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · have h0 := h.dv 72313
      have child := h.nx 72313 11 p72313 h0 p11
      exact h.sm 11 p11 child
    · exact h.lo 769
  · rcases hb with rfl|rfl
    · have h0 := h.dv 5363510095413121
      have h1 := h.nx 5363510095413121 248851 p5363510095413121 h0 p248851
      have h2 := h.nx 248851 62213 p248851 h1 p62213
      exact h.us 62213 3 5 p62213 h2 p3 p5
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 3049
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 1409
  · rcases hb with rfl|rfl
    · exact h.lo 1049
    · have h0 := h.dv 61733158903974217707034582596721
      exact h.us 61733158903974217707034582596721 7 223 p61733158903974217707034582596721 h0 p7 p223
  · rcases hb with rfl|rfl
    · exact h.lo 113
    · exact h.lo 337

theorem span10302 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 10302≤z) (hi : z<10558) : False := by
  have table : ∀i : Fin 256, Allowed (10302+i.val) →
      10302+i.val=10321 ∨ 10302+i.val=10429 ∨ 10302+i.val=10463 ∨ 10302+i.val=10487 ∨ 10302+i.val=10501 ∨ 10302+i.val=10531 := by decide +kernel
  let i : Fin 256 := ⟨z-10302,by omega⟩
  have eq : 10302+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 577
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 62737742813617
      exact h.us 62737742813617 31 991 p62737742813617 h0 p31 p991
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 71815767619073453890297691640961
      exact h.us 71815767619073453890297691640961 7 223 p71815767619073453890297691640961 h0 p7 p223
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 337
  · rcases hb with rfl|rfl
    · have h0 := h.dv 11369
      exact h.us 11369 3 5 p11369 h0 p3 p5
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 4177

theorem span10558 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 10558≤z) (hi : z<10814) : False := by
  have table : ∀i : Fin 256, Allowed (10558+i.val) →
      10558+i.val=10597 ∨ 10558+i.val=10601 ∨ 10558+i.val=10613 ∨ 10558+i.val=10639 ∨ 10558+i.val=10657 ∨ 10558+i.val=10667 ∨ 10558+i.val=10789 := by decide +kernel
  let i : Fin 256 := ⟨z-10558,by omega⟩
  have eq : 10558+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · have h0 := h.dv 52289
      exact h.us 52289 3 5 p52289 h0 p3 p5
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 257
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 6343408229110681
      have child := h.nx 6343408229110681 67 p6343408229110681 h0 p67
      exact h.sm 67 p67 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 953
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 113
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 977
  · rcases hb with rfl|rfl
    · exact h.lo 761
    · exact h.lo 17

theorem span10814 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 10814≤z) (hi : z<11070) : False := by
  have table : ∀i : Fin 256, Allowed (10814+i.val) →
      10814+i.val=10831 ∨ 10814+i.val=10837 ∨ 10814+i.val=10853 ∨ 10814+i.val=10909 ∨ 10814+i.val=10973 ∨ 10814+i.val=11047 := by decide +kernel
  let i : Fin 256 := ⟨z-10814,by omega⟩
  have eq : 10814+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 106129
      exact h.us 106129 5 19 p106129 h0 p5 p19
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 97
  · rcases hb with rfl|rfl
    · exact h.lo 241
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 97
  · rcases hb with rfl|rfl
    · exact h.lo 257
    · exact h.lo 17

theorem span11070 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 11070≤z) (hi : z<11326) : False := by
  have table : ∀i : Fin 256, Allowed (11070+i.val) →
      11070+i.val=11093 ∨ 11070+i.val=11171 ∨ 11070+i.val=11213 ∨ 11070+i.val=11243 ∨ 11070+i.val=11251 ∨ 11070+i.val=11287 ∨ 11070+i.val=11311 := by decide +kernel
  let i : Fin 256 := ⟨z-11070,by omega⟩
  have eq : 11070+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 2417
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 3766417
      have child := h.nx 3766417 17 p3766417 h0 p17
      exact h.sm 17 p17 child
  · rcases hb with rfl|rfl
    · exact h.lo 4721
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 7481
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 89
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 8114917417192081
      exact h.us 8114917417192081 7 223 p8114917417192081 h0 p7 p223
    · have h0 := h.dv 46528529
      exact h.us 46528529 3 5 p46528529 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 937
    · exact h.lo 17

theorem span11326 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 11326≤z) (hi : z<11582) : False := by
  have table : ∀i : Fin 256, Allowed (11326+i.val) →
      11326+i.val=11351 ∨ 11326+i.val=11423 ∨ 11326+i.val=11497 ∨ 11326+i.val=11527 := by decide +kernel
  let i : Fin 256 := ⟨z-11326,by omega⟩
  have eq : 11326+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · have h0 := h.dv 8300542910365201
      exact h.us 8300542910365201 7 223 p8300542910365201 h0 p7 p223
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 56524249
      exact h.us 56524249 5 19 p56524249 h0 p5 p19
    · exact h.lo 1777
  · rcases hb with rfl|rfl
    · exact h.lo 977
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 3617
    · exact h.lo 1777

end OMA.HigherPair

/-! Concrete obstructions for the quartic and eighth-power components. -/
namespace OMA.HigherPair
open Primes

theorem span11582 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 11582≤z) (hi : z<11838) : False := by
  have table : ∀i : Fin 256, Allowed (11582+i.val) →
      11582+i.val=11587 ∨ 11582+i.val=11681 ∨ 11582+i.val=11717 ∨ 11582+i.val=11779 ∨ 11582+i.val=11813 := by decide +kernel
  let i : Fin 256 := ⟨z-11582,by omega⟩
  have eq : 11582+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 1697
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 113
  · rcases hb with rfl|rfl
    · have h0 := h.dv 9424009690635961
      have child := h.nx 9424009690635961 397 p9424009690635961 h0 p397
      exact h.sm 397 p397 child
    · exact h.lo 113
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 18433
      have child := h.nx 18433 13 p18433 h0 p13
      exact h.sm 13 p13 child
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 83459329
      exact h.us 83459329 5 19 p83459329 h0 p5 p19

theorem span11838 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 11838≤z) (hi : z<12094) : False := by
  have table : ∀i : Fin 256, Allowed (11838+i.val) →
      11838+i.val=11839 ∨ 11838+i.val=11887 ∨ 11838+i.val=11959 ∨ 11838+i.val=11987 ∨ 11838+i.val=12041 ∨ 11838+i.val=12049 := by decide +kernel
  let i : Fin 256 := ⟨z-11838,by omega⟩
  have eq : 11838+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 241
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 6257
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 4846730329313
      exact h.us 4846730329313 3 5 p4846730329313 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 98406593
      exact h.us 98406593 3 5 p98406593 h0 p3 p5
  · rcases hb with rfl|rfl
    · exact h.lo 761
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 98897
      exact h.us 98897 3 5 p98897 h0 p3 p5
    · exact h.lo 113

theorem span12094 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 12094≤z) (hi : z<12350) : False := by
  have table : ∀i : Fin 256, Allowed (12094+i.val) →
      12094+i.val=12143 ∨ 12094+i.val=12197 ∨ 12094+i.val=12211 ∨ 12094+i.val=12227 ∨ 12094+i.val=12241 ∨ 12094+i.val=12251 ∨ 12094+i.val=12281 := by decide +kernel
  let i : Fin 256 := ⟨z-12094,by omega⟩
  have eq : 12094+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 257
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · have h0 := h.dv 3436481
      exact h.us 3436481 3 5 p3436481 h0 p3 p5
  · rcases hb with rfl|rfl
    · have h0 := h.dv 18693601
      have child := h.nx 18693601 587 p18693601 h0 p587
      exact h.sm 587 p587 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 4441
    · have h0 := h.dv 134161
      exact h.us 134161 7 223 p134161 h0 p7 p223
  · rcases hb with rfl|rfl
    · exact h.lo 569
    · have h0 := h.dv 1204746855553
      have child := h.nx 1204746855553 11 p1204746855553 h0 p11
      exact h.sm 11 p11 child
  · rcases hb with rfl|rfl
    · have h0 := h.dv 11263053934587001
      have child := h.nx 11263053934587001 37 p11263053934587001 h0 p37
      exact h.sm 37 p37 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 26641
      exact h.us 26641 7 223 p26641 h0 p7 p223
    · exact h.lo 17

theorem span12350 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 12350≤z) (hi : z<12606) : False := by
  have table : ∀i : Fin 256, Allowed (12350+i.val) →
      12350+i.val=12391 ∨ 12350+i.val=12401 ∨ 12350+i.val=12421 ∨ 12350+i.val=12437 ∨ 12350+i.val=12473 ∨ 12350+i.val=12517 ∨ 12350+i.val=12577 := by decide +kernel
  let i : Fin 256 := ⟨z-12350,by omega⟩
  have eq : 12350+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 353
  · rcases hb with rfl|rfl
    · exact h.lo 17
    · exact h.lo 401
  · rcases hb with rfl|rfl
    · have h0 := h.dv 19761697
      have child := h.nx 19761697 11 p19761697 h0 p11
      exact h.sm 11 p11 child
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 41
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 73
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 1609
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · exact h.lo 97
    · exact h.lo 17

theorem span12606 {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 12606≤z) (hi : z<12663) : False := by
  have table : ∀i : Fin 57, Allowed (12606+i.val) →
      12606+i.val=12619 ∨ 12606+i.val=12647 := by decide +kernel
  let i : Fin 57 := ⟨z-12606,by omega⟩
  have eq : 12606+i.val=z := by dsimp [i]; omega
  have use := table i
  rw [eq] at use
  rcases use keep with rfl|rfl
  · rcases hb with rfl|rfl
    · exact h.lo 73
    · exact h.lo 17
  · rcases hb with rfl|rfl
    · have h0 := h.dv 1030297
      have h1 := h.nx 1030297 515149 p1030297 h0 p515149
      exact h.us 515149 5 19 p515149 h1 p5 p19
    · exact h.lo 241

end OMA.HigherPair

/-! Complete rank-two component exclusions for the two lowest higher phases. -/
namespace OMA.HigherPair

theorem completion {n z b : ℕ} (h : Ledger n z b) (hb : b=2 ∨ b=3)
    (keep : Allowed z) (lo : 2622≤z) (hi : z≤12662) : False := by
  by_cases cut0 : z<7742
  · by_cases cut1 : z<5182
    · by_cases cut2 : z<3902
      · by_cases cut3 : z<3134
        · by_cases cut4 : z<2878
          · exact span2622 h hb keep (by omega) (by omega)
          · exact span2878 h hb keep (by omega) (by omega)
        · by_cases cut4 : z<3390
          · exact span3134 h hb keep (by omega) (by omega)
          · by_cases cut5 : z<3646
            · exact span3390 h hb keep (by omega) (by omega)
            · exact span3646 h hb keep (by omega) (by omega)
      · by_cases cut3 : z<4414
        · by_cases cut4 : z<4158
          · exact span3902 h hb keep (by omega) (by omega)
          · exact span4158 h hb keep (by omega) (by omega)
        · by_cases cut4 : z<4670
          · exact span4414 h hb keep (by omega) (by omega)
          · by_cases cut5 : z<4926
            · exact span4670 h hb keep (by omega) (by omega)
            · exact span4926 h hb keep (by omega) (by omega)
    · by_cases cut2 : z<6462
      · by_cases cut3 : z<5694
        · by_cases cut4 : z<5438
          · exact span5182 h hb keep (by omega) (by omega)
          · exact span5438 h hb keep (by omega) (by omega)
        · by_cases cut4 : z<5950
          · exact span5694 h hb keep (by omega) (by omega)
          · by_cases cut5 : z<6206
            · exact span5950 h hb keep (by omega) (by omega)
            · exact span6206 h hb keep (by omega) (by omega)
      · by_cases cut3 : z<6974
        · by_cases cut4 : z<6718
          · exact span6462 h hb keep (by omega) (by omega)
          · exact span6718 h hb keep (by omega) (by omega)
        · by_cases cut4 : z<7230
          · exact span6974 h hb keep (by omega) (by omega)
          · by_cases cut5 : z<7486
            · exact span7230 h hb keep (by omega) (by omega)
            · exact span7486 h hb keep (by omega) (by omega)
  · by_cases cut1 : z<10302
    · by_cases cut2 : z<9022
      · by_cases cut3 : z<8254
        · by_cases cut4 : z<7998
          · exact span7742 h hb keep (by omega) (by omega)
          · exact span7998 h hb keep (by omega) (by omega)
        · by_cases cut4 : z<8510
          · exact span8254 h hb keep (by omega) (by omega)
          · by_cases cut5 : z<8766
            · exact span8510 h hb keep (by omega) (by omega)
            · exact span8766 h hb keep (by omega) (by omega)
      · by_cases cut3 : z<9534
        · by_cases cut4 : z<9278
          · exact span9022 h hb keep (by omega) (by omega)
          · exact span9278 h hb keep (by omega) (by omega)
        · by_cases cut4 : z<9790
          · exact span9534 h hb keep (by omega) (by omega)
          · by_cases cut5 : z<10046
            · exact span9790 h hb keep (by omega) (by omega)
            · exact span10046 h hb keep (by omega) (by omega)
    · by_cases cut2 : z<11582
      · by_cases cut3 : z<10814
        · by_cases cut4 : z<10558
          · exact span10302 h hb keep (by omega) (by omega)
          · exact span10558 h hb keep (by omega) (by omega)
        · by_cases cut4 : z<11070
          · exact span10814 h hb keep (by omega) (by omega)
          · by_cases cut5 : z<11326
            · exact span11070 h hb keep (by omega) (by omega)
            · exact span11326 h hb keep (by omega) (by omega)
      · by_cases cut3 : z<12094
        · by_cases cut4 : z<11838
          · exact span11582 h hb keep (by omega) (by omega)
          · exact span11838 h hb keep (by omega) (by omega)
        · by_cases cut4 : z<12350
          · exact span12094 h hb keep (by omega) (by omega)
          · by_cases cut5 : z<12606
            · exact span12350 h hb keep (by omega) (by omega)
            · exact span12606 h hb keep (by omega) (by omega)

end OMA.HigherPair

/-! The large Fermat prime is the only repeated prime dividing the dyadic source. -/
namespace OMA.HigherPair
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.Erdos1052C17 (class_root)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1 (block_dvd binary_phase)

private theorem unique_candidate {z q : ℕ} (zp : z.Prime) (qp : q.Prime)
    (lo : 2622≤z) (hi : z≤12662) (phase : 256∣z-1) (first : First z q) : z=7681 := by
  let W := Nat.factorial 317
  have tab : ∀i : Fin 50, let k:=256*i.val+1
      2622≤k → k≤12662 → k.Coprime W →
      ((2*k-1).Coprime W ∨ (4*k-1).Coprime W ∨ (k<3200 ∧ (8*k-1).Coprime W)) →
      k=7681 := by decide +kernel
  have qbig : 317<q := by
    rcases first with h|h|⟨_,h⟩ <;> clear * - h lo <;> omega
  have sq := qp.coprime_factorial_of_lt qbig
  have one : ((2*z-1).Coprime W ∨ (4*z-1).Coprime W ∨ (z<3200 ∧ (8*z-1).Coprime W)) := by
    rcases first with h|h|⟨lt,h⟩
    · exact Or.inl ((show 2*z-1=q by omega) ▸ sq)
    · exact Or.inr (Or.inl ((show 4*z-1=q by omega) ▸ sq))
    · exact Or.inr (Or.inr ⟨lt,(show 8*z-1=q by omega) ▸ sq⟩)
  obtain ⟨j,hj⟩:=phase
  have jhi : j<50 := by clear * - hj hi lo; omega
  have eq : 256*j+1=z := by clear * - hj lo; omega
  have use := tab ⟨j,jhi⟩
  change 2622≤256*j+1 → 256*j+1≤12662 → _ at use
  rw [eq] at use
  exact use lo hi (zp.coprime_factorial_of_lt (by omega)) one

theorem unique_binary {n z : ℕ} {S : Finset ℕ}
    (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (mz : z∈S) (lo : 2622≤z)
    (h128 : 128∣padicValNat 2 n)
    (small : ∀p,p.Prime → p∣n → p<1899 → p∈([2,3,5,7,19,31,223,991,1783]:List ℕ))
    (out : Outcome n z S) :
    ∃r∈S, 974849≤r ∧ r%3=2 ∧ r∣2^(padicValNat 2 n)+1 ∧
      (∀p∈S,p∣2^(padicValNat 2 n)+1 ↔ p=r) := by
  obtain ⟨r,mr,pair,hi,r3,seed,bound,q,mq,_,first,_⟩ := out
  have zp := ((hs z).mp mz).1
  have notseed : ¬z∣2^(padicValNat 2 n)+1 := by
    intro hits
    have phase := binary_phase zp ((by decide : 2<2622).trans_le lo) h128 hits
    obtain rfl := unique_candidate zp (Nat.prime_of_mem_primeFactors mq) lo bound phase first
    have lift : 23569921∣2^(padicValNat 2 n)+1 := by
      apply class_root ((by decide : 64∣128).trans h128) hits
        (o:=60) (t:=30) (by decide +kernel) _ (by decide) (by decide) (by decide +kernel)
      have t : ∀i : Fin 60,7681∣(2^64)^i.val+1 → i.val=30 := by decide +kernel
      exact fun j hj => t ⟨j,hj⟩
    have pos : 0<padicValNat 2 n := by
      by_contra! no
      have e := Nat.eq_zero_of_le_zero no
      rw [e] at hits
      exact (by decide : ¬7681∣2^0+1) hits
    have two := Nat.prime_two.mem_primeFactors (dvd_of_one_le_padicValNat pos) good.2.ne'
    have pp : Nat.Prime 23569921 := by norm_num1
    have pd := block_dvd good two pp (by decide) (by
      simpa only [Nat.factorization_def n Nat.prime_two] using lift)
    have nr : (23569921:ℕ)≠r := fun e => (by decide : ¬23569921%3=2) (e ▸ r3)
    have notS : 23569921∉S := by rw [pair]; simp [nr]
    have no : ¬2≤n.factorization 23569921 := fun e => notS ((hs _).mpr
      ⟨pp,by decide,(pp.pow_dvd_iff_le_factorization good.2.ne').mpr e⟩)
    have posP := pp.factorization_pos_of_dvd good.2.ne' pd
    have e1 : n.factorization 23569921=1 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge no)) posP
    have forbidden := block_dvd good (pp.mem_primeFactors pd good.2.ne') (by decide : Nat.Prime 17)
      (by decide) (by rw [e1,pow_one]; decide)
    exact (by decide : 17∉([2,3,5,7,19,31,223,991,1783]:List ℕ)) (small 17 (by decide) forbidden (by decide))
  refine ⟨r,mr,hi,r3,seed,?_⟩
  intro p mp
  constructor
  · intro h
    rw [pair] at mp
    rcases mem_insert.mp mp with e|e
    · exact (notseed (e ▸ h)).elim
    · exact mem_singleton.mp e
  · rintro rfl
    exact seed

end OMA.HigherPair

/-! Under the original H3 data, exactly two repeated odd primes exclude phases 2 and 3. -/
namespace OMA.HigherPair
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1 (binary_phase)

theorem rank_two_higher : ∀ z b : ℕ,
  ∀ (n : ℕ) (S : Finset ℕ),
    let a:=padicValNat 2 n
    z.Prime → 2622≤z → z<250100 → Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z∈S → (∀p∈S,z≤p) → S.card≤20 →
    (∀p∈S,128≤p ∧ S.card+3≤p) →
    (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097 →
    2501/2500<(∏p∈S,(1+5/(p:ℚ))) → 128∣a →
    (∀N : Finset ℕ,S⊆N → (∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏p∈N,(((p:ℚ)+1)/((p:ℚ)-2-N.card)))≤2101/2097 →
      (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) →
    (∀q : ℕ,q.Prime → q∣n → q<1899 → q∈([2,3,5,7,19,31,223,991,1783] : List ℕ)) →
    (∀q∈([3,5,7,19,31,223,991,1783] : List ℕ),q∣n) →
    2≤S.card → 2≤b → b≤7 → ∀u : ℕ, Odd u → n.factorization z=2^b*u →
    let M:=(z^(2^b)+1)/2
    1<M → Odd M → M∣n → M.primeFactorsList.length<2^b →
    (∀p∈M.primeFactors,z<p ∧ orderOf (z:ZMod p)=2^(b+1) ∧ 2^(b+1)∣p-1 ∧
      (z^(n.factorization z)+1).factorization p=M.factorization p+u.factorization p ∧
      M.factorization p+u.factorization p≤n.factorization p) → S.card=2 → Outcome n z S ∧ (∃r∈S, 974849≤r ∧ r%3=2 ∧ r∣2^a+1 ∧ (∀p∈S,p∣2^a+1 ↔ p=r)) ∧ 4≤b := by
  intro z b n S
  dsimp only
  intro zp lo hi good sieve mz minz _ geo adm mass div allN small known _ lower _ u _ _ _ _ md _ vals card
  obtain out := registered_pair good sieve mz lo hi minz card geo adm mass div allN small known
  refine ⟨out,unique_binary good sieve mz lo div small out,?_⟩
  by_contra! upper
  have hb : b=2 ∨ b=3 := by clear * - lower upper; omega
  obtain ⟨r,mr,pair,rlo,r3,root,bound,q,mq,one,first,_⟩ := out
  have rp := ((sieve r).mp mr).1
  have phase := binary_phase rp ((by decide : 2<974849).trans_le rlo) div root
  have context := ledger good sieve pair lo rlo r3 phase small known md (fun p hp => (vals p hp).1)
  have ok := allowed_of_first zp (Nat.prime_of_mem_primeFactors mq) lo first
  exact completion context hb ok lo bound

end OMA.HigherPair

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z b n S
  dsimp only
  intro zp lo up good hs mz minz cap geo adm thick div allN small known rank lb ub u ou eu pos oddM md len vals card
  obtain ⟨out,⟨r,mr,_,_,_,unique⟩,phase⟩ := OMA.HigherPair.rank_two_higher z b n S zp lo up good hs mz minz cap geo adm thick div allN small known rank lb ub u ou eu pos oddM md len vals card
  obtain ⟨s,ms,pair,large,s3,seed,bound,q,mq,one,first,one3,two3⟩ := out
  have same : s=r := (unique s ms).mp seed
  subst s
  exact ⟨phase,bound,⟨r,mr,pair,large,s3,seed,unique⟩,⟨q,mq,one,first,one3,two3⟩⟩
