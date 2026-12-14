import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1_H1_R2
import Mathlib.NumberTheory.LucasPrimality

/- References:
- R. L. Graham-style weight (path/leaf) argument as formalized in reductions/Erdos1052.erdos_1052.R1.H2.R1.lean (merged reduction).
- E. Lucas primality criterion, Mathlib lucas_primality (Mathlib.NumberTheory.LucasPrimality).
- Factorizations of Fermat numbers F6..F9 (Landry 1880; Morrison-Brillhart 1975; Brent-Pollard 1981; Lenstra-Lenstra-Manasse-Pollard 1993), tables at https://www.prothsearch.com/fermat.html
-/

namespace OMA.FermatWindow
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private def W (p : ℕ) : ℚ := if p = 3 then 40/29 else B p

private lemma w_bounds {p : ℕ} (hp : 2 ≤ p) : 1 + 1 / (p : ℚ) ≤ W p ∧ W p ≤ B p := by
  by_cases h : p = 3
  · subst p; norm_num [W, B]
  · simpa [W, B, h] using (show 1 + 1 / (p : ℚ) ≤ B p ∧ B p ≤ B p from ⟨one_add_le_B hp, le_rfl⟩)

lemma regular {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hcap : (∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097)
    (ha : 64 ≤ padicValNat 2 n) :
    ∀ t ∈ n.primeFactors.erase 2, n.factorization t = 1 → 59 ≤ t → t % 3 = 1 := by
  intro t ht ht1 ht59
  classical
  have htp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase ht)
  have ht3 : t % 3 ≠ 0 := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three htp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  by_contra hbad
  have htd : 3 ∣ t + 1 := by omega
  have hn0 := hn.2.ne'
  have h3S : 3 ∉ S := fun h => by have := (hmin 3 h).1; omega
  have hm : 10 ≤ n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  let P := (n.primeFactors.erase 2).filter (fun x => x ∉ S)
  let M := (n.primeFactors.erase 2).filter (fun x => x ∈ S)
  let K := ∏ z ∈ M, z ^ n.factorization z
  let K' := ∏ z ∈ M, (1 + z ^ n.factorization z)
  have htP : t ∈ P := Finset.mem_filter.mpr ⟨ht, fun h => by
    have := (htp.pow_dvd_iff_le_factorization hn0).mp ((hS t).mp h).2.2
    omega⟩
  have hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => by
    obtain ⟨h2, hn⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors hn, h2⟩
  have hM : ∀ z ∈ M, z ∈ S ∧ 1 ≤ n.factorization z := fun z hz => by
    obtain ⟨hp, hs⟩ := Finset.mem_filter.mp hz
    refine ⟨hs, ?_⟩
    have hf := Finset.mem_of_mem_erase hp
    exact (Nat.prime_of_mem_primeFactors hf).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hf)
  have hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S := fun c hc hd => by
    obtain ⟨z, hz, hd⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    rw [(Nat.prime_dvd_prime_iff_eq hc ((hS z).mp (hM z hz).1).1).mp (hc.dvd_of_dvd_pow hd)]
    exact (hM z hz).1
  have E : (2 ^ n.factorization 2 + 1) * K' * ∏ p ∈ P, (p+1) =
      2 ^ (n.factorization 2 + 1) * K * ∏ p ∈ P, p := kernel_balance hn h2 (N := S) (by
    intro r hr hr2 hrS
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h =>
      hrS ((hS r).mpr ⟨hpr, hr2, (hpr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega)
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hp hK E
  obtain ⟨g, hg⟩ := exists_child S
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp hn =>
    F1 _ ((hg p).2.2.1 hn).1 ((hg p).2.2.1 hn).2.1 ((hg p).2.2.1 hn).2.2 p hp (hg p).1
  have hgc : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h => (hp _ h).1.ne_one
  have hsize : ∀ p ∈ P, g p ∈ P → 2 * g p ≤ p+1 := fun p pp gp =>
    two_mul_le (hp _ gp).1 (hp _ gp).2 (hp _ pp).1 (hp _ pp).2 (hg p).1
  have path := path_bound g W P.card P rfl (fun p pp => (hp _ pp).1.pos)
    (fun p pp gp => by have := hsize p pp gp; have := (hp _ gp).1.two_le; omega)
    (fun p pp p' pp' gp he =>
      F3 _ (hp _ gp).1 (hp _ gp).2 ((hg p).2.2.1 (hgc p pp gp)).2.2 p pp p' pp'
        (hg p).1 (he ▸ (hg p').1))
    (fun p pp => (w_bounds (hp _ pp).1.two_le).1)
    (fun p pp gp => by
      by_cases h : g p = 3
      · have hp3 : 3 ∣ p+1 := h ▸ (hg p).1
        have he := F3 3 Nat.prime_three (by decide) h3S p pp t htP hp3 htd
        have hb := B_anti (a := 59) (by decide) ht59
        rw [h, he]
        have htne : t ≠ 3 := by omega
        simp [W, B, htne] at hb ⊢
        norm_num at hb ⊢
        linarith
      · have hd : W (g p) = B (g p) := if_neg h
        rw [hd]
        exact (mul_le_mul_of_nonneg_left (w_bounds (hp _ pp).1.two_le).2 (by positivity)).trans
          (B_step (hp _ gp).1.two_le (hsize p pp gp)))
  let L := P.filter (fun p => g p ∉ P)
  have hlP : ∀ p ∈ L, p ∈ P := fun _ h => (Finset.mem_filter.mp h).1
  have hl : ∀ p ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ S := fun p h =>
    (hg p).2.1 (by by_contra hn; exact (Finset.mem_filter.mp h).2 (hgP p (hlP p h) hn))
  let T := L.filter (fun p => ordCompl[2] (p+1) ≠ 1)
  let U := L.filter (fun p => ¬ ordCompl[2] (p+1) ≠ 1)
  have hv : ∀ p ∈ P, (0 : ℚ) < W p := fun p pp => lt_of_lt_of_le (by positivity) (w_bounds (hp _ pp).1.two_le).1
  have hT : ∏ p ∈ T, W p ≤ ∏ z ∈ S, ((z : ℚ) / ((z : ℚ)-2-(S.card : ℚ))) := by
    refine (Finset.prod_le_prod (fun p ph => (hv p (hlP p (Finset.mem_filter.mp ph).1)).le)
      (fun p ph => (w_bounds (hp _ (hlP p (Finset.mem_filter.mp ph).1)).1.two_le).2)).trans ?_
    apply nleaf_bound (fun z hz => ⟨((hS z).mp hz).1, (hmin z hz).2⟩)
    intro p ph
    obtain ⟨pL, pe⟩ := Finset.mem_filter.mp ph
    have ho := (hp _ (hlP p pL)).1.odd_of_ne_two (hp _ (hlP p pL)).2
    exact ⟨by obtain ⟨k,hk⟩ := ho; omega, pe, hl p pL⟩
  have hU : ∏ p ∈ U, W p ≤ 40/29 * (4/3) * (16/15) * (64/63) * (2048/2047) := by
    refine (mersenne_bound W U (fun p ph => (hp _ (hlP p (Finset.mem_filter.mp ph).1)).1)
        (fun p ph => ⟨(p+1).factorization 2, LTS1052S4E.power_two_exponent (not_not.mp (Finset.mem_filter.mp ph).2)⟩)
        (fun p ph => ⟨hv p (hlP p (Finset.mem_filter.mp ph).1),
          (w_bounds (hp _ (hlP p (Finset.mem_filter.mp ph).1)).1.two_le).2⟩) (by norm_num [W, B])).trans ?_
    norm_num [W, B]
  have hL : ∏ p ∈ L, W p = (∏ p ∈ T, W p) * (∏ p ∈ U, W p) :=
    (Finset.prod_filter_mul_prod_filter_not L (fun p => ordCompl[2] (p+1) ≠ 1) W).symm
  have hzq : ∀ z ∈ S, (S.card : ℚ) + 3 ≤ z := fun z hz => by exact_mod_cast (hmin z hz).2
  have hD : ∀ z ∈ S, 0 < (z : ℚ) - 2 - S.card := fun z hz => by linarith [hzq z hz]
  have hX : (0 : ℚ) ≤ ∏ z ∈ S, ((z : ℚ) / ((z : ℚ)-2-(S.card : ℚ))) :=
    Finset.prod_nonneg fun z hz => div_nonneg (by positivity) (hD z hz).le
  have hWP := path.trans (show ∏ p ∈ L, W p ≤
      (∏ z ∈ S, ((z : ℚ) / ((z : ℚ)-2-(S.card : ℚ)))) * (40/29 * (4/3) * (16/15) * (64/63) * (2048/2047)) from by
    rw [hL]; exact mul_le_mul hT hU (Finset.prod_nonneg fun p ph => (hv p (hlP p (Finset.mem_filter.mp ph).1)).le) hX)
  have hKpos : 0 < K := Finset.prod_pos fun z hz => pow_pos ((hS z).mp (hM z hz).1).1.pos _
  have hEq : (1 + 1/(2:ℚ)^n.factorization 2) * ((K' : ℚ)/K) * ∏ p ∈ P, (1 + 1/(p:ℚ)) = 2 := by
    have ey : ∏ p ∈ P, (1 + 1/(p:ℚ)) = (∏ p ∈ P, ((p:ℚ)+1)) / ∏ p ∈ P, (p:ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p ph => ?_
      have : (0:ℚ) < p := by exact_mod_cast (hp _ ph).1.pos
      field_simp
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p ph => by exact_mod_cast (hp _ ph).1.pos
    have hKq : (0 : ℚ) < K := by exact_mod_cast hKpos
    have e := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at e
    rw [pow_succ] at e
    rw [ey]
    have : (0 : ℚ) < (2 : ℚ)^n.factorization 2 := by positivity
    field_simp
    linarith
  have hR : (K' : ℚ)/K ≤ ∏ z ∈ S, (1 + 1/(z:ℚ)) := by
    unfold K K'
    push_cast
    rw [← Finset.prod_div_distrib]
    refine (Finset.prod_le_prod (fun z hz => by positivity) (fun z hz => ?_)).trans
      (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hM z hz).1)
        (fun z _ => by positivity) (fun z _ _ => le_add_of_nonneg_right (by positivity)))
    have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast ((hS z).mp (hM z hz).1).1.one_lt.le
    have hpow : (z : ℚ) ≤ (z : ℚ)^n.factorization z := by
      simpa using (pow_le_pow_right₀ hz1 (hM z hz).2)
    rw [add_div, div_self (by positivity)]
    simpa only [add_comm] using add_le_add_right (one_div_le_one_div_of_le (by linarith) hpow) 1
  have hcombine : (∏ z ∈ S, (1+1/(z:ℚ))) * (∏ z ∈ S, ((z : ℚ) / ((z : ℚ)-2-(S.card : ℚ)))) =
      ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z hz => ?_
    have : (0 : ℚ) < z := by linarith [hzq z hz, Nat.cast_nonneg (α := ℚ) S.card]
    field_simp [ne_of_gt (hD z hz), ne_of_gt this]
  have htwo : (1 + 1/(2:ℚ)^n.factorization 2) ≤ 1025/1024 := by
    calc
      _ ≤ 1 + 1/(2:ℚ)^10 := add_le_add_right
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)) 1
      _ = _ := by norm_num
  have hA : (0 : ℚ) ≤ (K' : ℚ)/K := by positivity
  have hcoeff : (0 : ℚ) ≤ (1 + 1/(2:ℚ)^n.factorization 2) * ((K' : ℚ)/K) :=
    mul_nonneg (by positivity) hA
  have hbig := mul_le_mul_of_nonneg_left hWP hcoeff
  rw [hEq] at hbig
  have hle : (2 : ℚ) ≤ 1025/1024 * (2101/2097) * (40/29 * (4/3) * (16/15) * (64/63) * (2048/2047)) := by
    calc
      _ ≤ _ := hbig
      _ ≤ (1025/1024) * (∏ z ∈ S, (1+1/(z:ℚ))) *
          ((∏ z ∈ S, ((z : ℚ) / ((z : ℚ)-2-(S.card : ℚ)))) * (40/29 * (4/3) * (16/15) * (64/63) * (2048/2047))) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul htwo hR hA (by norm_num)) (mul_nonneg hX (by norm_num))
      _ = (1025/1024) * ((∏ z ∈ S, (1+1/(z:ℚ))) * (∏ z ∈ S, ((z : ℚ) / ((z : ℚ)-2-(S.card : ℚ))))) *
          (40/29 * (4/3) * (16/15) * (64/63) * (2048/2047)) := by ring
      _ ≤ _ := by
        rw [hcombine]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (by norm_num)) (by norm_num)
  norm_num at hle

private def residue (a e p : ℕ) : ℕ :=
  if e = 0 then 1 % p else Nat.pow (residue a (e / 16) p) 16 * Nat.pow a (e % 16) % p
termination_by e
decreasing_by omega

private lemma residue_eq (a e p : ℕ) : residue a e p = a ^ e % p := by
  fun_induction residue a e p with
  | case1 => simp
  | case2 e _ ih =>
    simp [ih, ← ZMod.natCast_eq_natCast_iff', ← pow_mul, ← pow_add, Nat.div_add_mod']

private theorem certify (p a : ℕ) (l : List ℕ) (hl : ∀ q ∈ l, q.Prime)
    (h : 1 < p ∧ l.prod ^ 99 % (p - 1) = 0 ∧ residue a (p - 1) p = 1 ∧
      l.all (fun q => residue a ((p - 1) / q) p ≠ 1) := by decide +kernel) : p.Prime := by
  obtain ⟨hp, hprod, hpow, hall⟩ := h
  have k (e : ℕ) : (a : ZMod p)^e = 1 ↔ residue a e p = 1 := by
    rw [residue_eq, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
      Nat.one_mod_eq_one.mpr (by omega)]
  refine lucas_primality p a ((k _).mpr hpow) fun q hq hd => ?_
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp
    (hq.dvd_of_dvd_pow (hd.trans (Nat.dvd_of_mod_eq_zero hprod)))
  rw [(Nat.prime_dvd_prime_iff_eq hq (hl r hr)).mp hqr, Ne, k]
  simpa using List.all_eq_true.mp hall r hr

private lemma p6 : Nat.Prime 67280421310721 := certify _ 3 [2,5,47,373,2998279] (by norm_num)
private lemma p71 : Nat.Prime 18533742247 := certify _ 6 [2, 3, 181, 1896229] (by norm_num)
private lemma p72 : Nat.Prime 116503103764643 :=
  certify _ 2 [2, 7, 449, 18533742247] (by simp [p71]; norm_num)
private lemma p73 : Nat.Prime 59649589127497217 :=
  certify _ 3 [2, 116503103764643] (by simp [p72]; norm_num)
private lemma p74 : Nat.Prime 55515497 := certify _ 3 [2,6939437] (by norm_num)
private lemma p75 : Nat.Prime 733803839347 := certify _ 2 [2, 3, 2203, 55515497] (by simp [p74]; norm_num)
private lemma p76 : Nat.Prime 5704689200685129054721 :=
  certify _ 21 [2, 3, 5, 12497, 733803839347] (by simp [p75]; norm_num)
private lemma p77 : Nat.Prime 324942424281449593 :=
  certify _ 5 [2, 3, 17, 509, 1677019, 933019] (by norm_num)
private lemma p78 : Nat.Prime 407477800048937789623 :=
  certify _ 3 [2, 3, 11, 19, 324942424281449593] (by simp [p77]; norm_num)

private lemma two_factors {s x y : ℕ} (hs : s.Prime) (hx : x.Prime) (hy : y.Prime)
    (hd : s ∣ x*y) : s = x ∨ s = y :=
  (hs.dvd_mul.mp hd).imp ((Nat.prime_dvd_prime_iff_eq hs hx).mp) ((Nat.prime_dvd_prime_iff_eq hs hy).mp)

lemma no64 {z q : ℕ} (hz : z.Prime) (hq : q.Prime) (hz24 : z%24=17) (hq3 : q%3=1)
    (hzd : z ∣ 2^64+1) (hqd : q ∣ 2^64+1) (hle : 4*z-1 ≤ q) : False := by
  have h : (2:ℕ)^64+1 = 274177 * 67280421310721 := by decide
  rw [h] at hzd hqd
  rcases two_factors hz (by norm_num) p6 hzd with rfl | rfl
  · norm_num at hz24
  · rcases two_factors hq (by norm_num) p6 hqd with rfl | rfl
    · norm_num at hle
    · norm_num at hq3

lemma no128 {R : ℕ → ℕ → Prop} {z p q : ℕ} (hz : z.Prime) (hq : q.Prime)
    (hp : p.Prime) (hz24 : z%24=17) (hq3 : q%3=1) (hzd : z ∣ 2^128+1)
    (hqd : q ∣ 2^128+1) (hlo : 4*z-1 ≤ p) (hpd : z ∣ p+1)
    (hR : ∀ {u v}, u.Prime → R u v → v.Prime ∧ u ∣ v+1 ∧ u ≤ v)
    (path : Relation.ReflTransGen R p q) : False := by
  have reached : ∀ {r}, Relation.ReflTransGen R p r → r.Prime ∧ p ≤ r := by
    intro r h
    induction h with
    | refl => exact ⟨hp, le_rfl⟩
    | tail _ h ih => exact ⟨(hR ih.1 h).1, ih.2.trans (hR ih.1 h).2.2⟩
  have h : (2:ℕ)^128+1 = 59649589127497217 * 5704689200685129054721 := by decide
  rw [h] at hzd hqd
  rcases two_factors hz p73 p76 hzd with rfl | rfl
  · rcases two_factors hq p73 p76 hqd with rfl | rfl
    · norm_num at hq3
    · have nq : ¬59649589127497217 ∣ (5704689200685129054721:ℕ)+1 := by decide
      rcases path.cases_tail with h | ⟨r, hr, hlast⟩
      · exact nq (h ▸ hpd)
      · have ⟨hrp, hpr⟩ := reached hr
        have hrd := (hR hrp hlast).2.1
        have eq₁ : (5704689200685129054721:ℕ)+1 = 2*(7*407477800048937789623) := by decide
        rw [eq₁] at hrd
        rcases hrp.dvd_mul.mp hrd with hrd | hrd
        · have := Nat.le_of_dvd (by decide : 0 < 2) hrd
          omega
        · rcases two_factors hrp (by norm_num) p78 hrd with rfl | rfl
          · omega
          · rcases hr.cases_tail with h | ⟨s, hs, hs'⟩
            · have nd : ¬59649589127497217 ∣ (407477800048937789623:ℕ)+1 := by decide
              exact nd (h ▸ hpd)
            · have ⟨hsp, hps⟩ := reached hs
              have d := (hR hsp hs').2.1
              have eq₂ : (407477800048937789623:ℕ)+1 = (8*59*71699)*12040620145783 := by decide
              rw [eq₂] at d
              rcases hsp.dvd_mul.mp d with d | d
              · have := Nat.le_of_dvd (by decide : 0 < 8*59*71699) d
                omega
              · have := Nat.le_of_dvd (by decide : 0 < 12040620145783) d
                omega
  · norm_num at hz24

private lemma c0 : Nat.Prime 3853149761 :=
  certify _ 6 [2, 5, 719, 16747] (by norm_num)
private lemma c1 : Nat.Prime 1238926361552897 :=
  certify _ 3 [2, 157, 3853149761] (by simp [c0]; norm_num)
private lemma c2 : Nat.Prime 31618624099079 :=
  certify _ 17 [2, 1789, 10079, 876769] (by norm_num)
private lemma c3 : Nat.Prime 10608557 :=
  certify _ 2 [2, 7, 223, 1699] (by norm_num)
private lemma c4 : Nat.Prime 41723579 :=
  certify _ 2 [2, 13, 1604753] (by norm_num)
private lemma c5 : Nat.Prime 83447159 :=
  certify _ 11 [2, 41723579] (by simp [c4]; norm_num)
private lemma c6 : Nat.Prime 25353082741699 :=
  certify _ 2 [2, 3, 16879, 83447159] (by simp [c5]; norm_num)
private lemma c7 : Nat.Prime 10948139 :=
  certify _ 2 [2, 23, 29, 283] (by norm_num)
private lemma c8 : Nat.Prime 6130957841 :=
  certify _ 3 [2, 5, 7, 10948139] (by simp [c7]; norm_num)
private lemma c9 : Nat.Prime 220714482277 :=
  certify _ 5 [2, 3, 6130957841] (by simp [c8]; norm_num)
private lemma c10 : Nat.Prime 9243081088796207 :=
  certify _ 5 [2, 20939, 220714482277] (by simp [c9]; norm_num)
private lemma c11 : Nat.Prime 1057372046781162536274034354686893329625329 :=
  certify _ 11 [2, 3, 8861, 10608557, 25353082741699, 9243081088796207] (by simp [c3, c6, c10]; norm_num)
private lemma c12 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 :=
  certify _ 43 [2, 3, 5, 7, 13, 31618624099079, 1057372046781162536274034354686893329625329] (by simp [c2, c11]; norm_num)
private lemma c13 : Nat.Prime 2020468111 :=
  certify _ 15 [2, 3, 5, 41, 1642657] (by norm_num)
private lemma c14 : Nat.Prime 11051587 :=
  certify _ 2 [2, 3, 7, 13, 173] (by norm_num)
private lemma c15 : Nat.Prime 2084307205027 :=
  certify _ 3 [2, 3, 17, 43, 11051587] (by simp [c14]; norm_num)
private lemma c16 : Nat.Prime 1396485827368091 :=
  certify _ 2 [2, 5, 67, 2084307205027] (by simp [c15]; norm_num)
private lemma c17 : Nat.Prime 595163623 :=
  certify _ 3 [2, 3, 6173, 16069] (by norm_num)
private lemma c18 : Nat.Prime 2324748392237119 :=
  certify _ 3 [2, 3, 509, 1279, 595163623] (by simp [c17]; norm_num)
private lemma c19 : Nat.Prime 6858383112618019943789085627966716441736433191317 :=
  certify _ 2 [2, 11, 13, 1827937, 2020468111, 1396485827368091, 2324748392237119] (by simp [c13, c16, c18]; norm_num)
private lemma c20 : Nat.Prime 35217776647 :=
  certify _ 5 [2, 3, 13, 83, 239, 281] (by norm_num)
private lemma c21 : Nat.Prime 47024113654586987 :=
  certify _ 2 [2, 431, 1549, 35217776647] (by simp [c20]; norm_num)
private lemma c22 : Nat.Prime 13793476527666135489124403358859 :=
  certify _ 10 [2, 3, 11, 23, 227489, 283139, 47024113654586987] (by simp [c21]; norm_num)
private lemma c23 : Nat.Prime 82488781 :=
  certify _ 2 [2, 3, 5, 11, 1543] (by norm_num)
private lemma c24 : Nat.Prime 45177623 :=
  certify _ 5 [2, 7, 47, 68659] (by norm_num)
private lemma c25 : Nat.Prime 1084262953 :=
  certify _ 5 [2, 3, 45177623] (by simp [c24]; norm_num)
private lemma c26 : Nat.Prime 1143290228161321 :=
  certify _ 26 [2, 3, 5, 29, 101, 1084262953] (by simp [c25]; norm_num)
private lemma c27 : Nat.Prime 72174509311 :=
  certify _ 3 [2, 3, 5, 11299, 212923] (by norm_num)
private lemma c28 : Nat.Prime 514601075709020317 :=
  certify _ 5 [2, 3, 594163, 72174509311] (by simp [c27]; norm_num)
private lemma c29 : Nat.Prime 43226490359557706629 :=
  certify _ 6 [2, 3, 7, 514601075709020317] (by simp [c28]; norm_num)
private lemma c30 : Nat.Prime 7455602825647884208337395736200454918783366342657 :=
  certify _ 3 [2, 19, 47, 82488781, 1143290228161321, 43226490359557706629] (by simp [c23, c26, c29]; norm_num)
private lemma c31 : Nat.Prime 40644377 :=
  certify _ 3 [2, 71, 163, 439] (by norm_num)
private lemma c32 : Nat.Prime 17338437577121 :=
  certify _ 3 [2, 5, 11, 1217, 8094811] (by norm_num)
private lemma c33 : Nat.Prime 12088361983 :=
  certify _ 6 [2, 3, 19, 37, 2865899] (by norm_num)
private lemma c34 : Nat.Prime 37785317 :=
  certify _ 2 [2, 9446329] (by norm_num)
private lemma c35 : Nat.Prime 7871739519977 :=
  certify _ 3 [2, 26041, 37785317] (by simp [c34]; norm_num)
private lemma c36 : Nat.Prime 1392542208042011209 :=
  certify _ 11 [2, 3, 7, 13, 7871739519977] (by simp [c35]; norm_num)
private lemma c37 : Nat.Prime 41856465617 :=
  certify _ 3 [2, 7, 487, 15661] (by norm_num)
private lemma c38 : Nat.Prime 47967509597083 :=
  certify _ 2 [2, 3, 191, 41856465617] (by simp [c37]; norm_num)
private lemma c39 : Nat.Prime 53531740710344629 :=
  certify _ 2 [2, 3, 31, 47967509597083] (by simp [c38]; norm_num)
private lemma c40 : Nat.Prime 3088888502468305782559 :=
  certify _ 3 [2, 3, 59, 163, 53531740710344629] (by simp [c39]; norm_num)
private lemma c41 : Nat.Prime 16975143302271505426897585653131126520182328037821729720833840187223 :=
  certify _ 3 [2, 3, 13, 1531, 173897, 1746751, 12088361983, 1392542208042011209, 3088888502468305782559] (by simp [c33, c36, c40]; norm_num)
private lemma c42 : Nat.Prime 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 :=
  certify _ 3 [2, 1129, 26813, 40644377, 17338437577121, 16975143302271505426897585653131126520182328037821729720833840187223] (by simp [c31, c32, c41]; norm_num)

lemma no256 {R : ℕ → ℕ → Prop} {z p q : ℕ} (hz : z.Prime) (hq : q.Prime)
    (hp : p.Prime) (hz24 : z%24=17) (hq3 : q%3=1) (hzd : z ∣ 2^256+1)
    (hqd : q ∣ 2^256+1) (hlo : 4*z-1 ≤ p) (hpd : z ∣ p+1)
    (hR : ∀ {u v}, u.Prime → R u v → v.Prime ∧ u ∣ v+1 ∧ u ≤ v)
    (path : Relation.ReflTransGen R p q) : False := by
  have reached : ∀ {r}, Relation.ReflTransGen R p r → r.Prime ∧ p ≤ r := by
    intro r h
    induction h with
    | refl => exact ⟨hp, le_rfl⟩
    | tail _ h ih => exact ⟨(hR ih.1 h).1, ih.2.trans (hR ih.1 h).2.2⟩
  have h : (2:ℕ)^256+1 = 1238926361552897 *
      93461639715357977769163558199606896584051237541638188580280321 := by decide
  rw [h] at hzd hqd
  rcases two_factors hz c1 c12 hzd with rfl | rfl
  · clear hzd
    rcases two_factors hq c1 c12 hqd with rfl | rfl
    · norm_num at hq3
    · clear hqd
      rcases path.cases_tail with h | ⟨r, hr, hlast⟩
      · have nq : ¬1238926361552897 ∣
            (93461639715357977769163558199606896584051237541638188580280321:ℕ)+1 := by decide
        exact nq (h ▸ hpd)
      · have ⟨hrp, hpr⟩ := reached hr
        have hrd := (hR hrp hlast).2.1
        have eq₁ : (93461639715357977769163558199606896584051237541638188580280321:ℕ)+1 =
            (2*6813678835133)*6858383112618019943789085627966716441736433191317 := by norm_num
        rw [eq₁] at hrd
        rcases hrp.dvd_mul.mp hrd with hrd | hrd
        · have := Nat.le_of_dvd (by norm_num) hrd
          omega
        · have e := (Nat.prime_dvd_prime_iff_eq hrp c19).mp hrd
          subst e
          rcases hr.cases_tail with h | ⟨s, hs, hs'⟩
          · have nd : ¬1238926361552897 ∣
                (6858383112618019943789085627966716441736433191317:ℕ)+1 := by decide
            exact nd (h ▸ hpd)
          · have ⟨hsp, hps⟩ := reached hs
            have d := (hR hsp hs').2.1
            have eq₂ : (6858383112618019943789085627966716441736433191317:ℕ)+1 =
                ((2*3*151*1899797)*288876761)*13793476527666135489124403358859 := by norm_num
            rw [eq₂] at d
            rcases hsp.dvd_mul.mp d with d | d
            · rcases hsp.dvd_mul.mp d with d | d
              · have := Nat.le_of_dvd (by norm_num) d
                omega
              · have := Nat.le_of_dvd (by norm_num) d
                omega
            · have e := (Nat.prime_dvd_prime_iff_eq hsp c22).mp d
              subst e
              rcases hs.cases_tail with h | ⟨t, ht, ht'⟩
              · have nd : ¬1238926361552897 ∣
                    (13793476527666135489124403358859:ℕ)+1 := by decide
                exact nd (h ▸ hpd)
              · have ⟨htp, hpt⟩ := reached ht
                have d := (hR htp ht').2.1
                have eq₃ : (13793476527666135489124403358859:ℕ)+1 =
                    (20*1635983245661111)*421565335838513 := by norm_num
                rw [eq₃] at d
                rcases htp.dvd_mul.mp d with d | d
                · rcases htp.dvd_mul.mp d with d | d
                  · have := Nat.le_of_dvd (by norm_num) d
                    omega
                  · have := Nat.le_of_dvd (by norm_num) d
                    omega
                · have := Nat.le_of_dvd (by norm_num) d
                  omega
  · norm_num at hz24

lemma no512 {q : ℕ} (hq : q.Prime) (hq3 : q%3=1) (hqd : q ∣ 2^512+1) : False := by
  have h : (2:ℕ)^512+1 = (2424833 * 7455602825647884208337395736200454918783366342657) *
      741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 := by
    decide +kernel
  rw [h] at hqd
  rcases hq.dvd_mul.mp hqd with d | d
  · rcases two_factors hq (by norm_num) c30 d with rfl | rfl <;> norm_num at hq3
  · rw [(Nat.prime_dvd_prime_iff_eq hq c42).mp d] at hq3
    norm_num at hq3

lemma modulus {a q : ℕ} (ha : ordCompl[2] a = 1) (hq : q%3=1) (hd : 4*a ∣ q-1) : 12*a ∣ q-1 := by
  have ha' := LTS1052S4E.power_two_exponent ha
  have cop : Nat.Coprime 3 (4*a) := by
    rw [ha']
    exact (show Nat.Coprime 3 4 by decide).mul_right ((show Nat.Coprime 3 2 by decide).pow_right _)
  simpa only [← Nat.mul_assoc] using cop.mul_dvd_of_dvd_of_dvd (show 3 ∣ q-1 by omega) hd

lemma full_window {n a : ℕ} (ha64 : 64 ≤ a) (ha : ordCompl[2] a = 1)
    (reg : ∀ t ∈ n.primeFactors.erase 2, n.factorization t = 1 → 59 ≤ t → t % 3 = 1)
    {z p q : ℕ} (hz : z.Prime) (hz24 : z % 24 = 17) (hzd : z ∣ 2^a+1)
    (hp : p ∈ n.primeFactors.erase 2) (hpd : z ∣ p+1) (hlo : 4*z-1 ≤ p)
    (hpq : p ≤ q) (hq : q ∈ n.primeFactors.erase 2) (hq1 : n.factorization q = 1)
    (hqd : q ∣ 2^a+1) (hmod : 4*a ∣ q-1)
    (path : Relation.ReflTransGen
      (fun u v => v ∈ n.primeFactors.erase 2 ∧ n.factorization v = 1 ∧ u ∣ v+1 ∧ 2*u ≤ v+1) p q) :
    1024 ≤ a ∧ 12*a ∣ q-1 := by
  have qprime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
  have pprime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have zlo : 17 ≤ z := by omega
  have q3 := reg q hq hq1 (by omega)
  refine ⟨?_, modulus ha q3 hmod⟩
  by_contra! hb
  have he := LTS1052S4E.power_two_exponent ha
  have hklo : 6 ≤ a.factorization 2 := by
    by_contra! hk
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show a.factorization 2 ≤ 5 by omega)
    rw [← he] at hh
    norm_num at hh
    omega
  have hkhi : a.factorization 2 ≤ 9 := by
    by_contra! hk
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ a.factorization 2 by omega)
    rw [← he] at hh
    norm_num at hh
    omega
  generalize a.factorization 2 = k at he hklo hkhi
  interval_cases k <;> norm_num at he
  · subst a
    exact no64 hz qprime hz24 q3 hzd hqd (by omega)
  · subst a
    apply no128 hz qprime pprime hz24 q3 hzd hqd hlo hpd _ path
    intro u v hu hv
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hv.1), hv.2.2.1,
      by have := hu.two_le; have := hv.2.2.2; omega⟩
  · subst a
    apply no256 hz qprime pprime hz24 q3 hzd hqd hlo hpd _ path
    intro u v hu hv
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hv.1), hv.2.2.1,
      by have := hu.two_le; have := hv.2.2.2; omega⟩
  · subst a
    exact no512 qprime q3 hqd

end OMA.FermatWindow

open OMA.FermatWindow in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1_H1_R2.H1 := by
  intro n hn S hS hmin hprod
  dsimp only
  intro ha64 hord
  have reg := regular hn hS hmin hprod ha64
  refine ⟨reg, ?_⟩
  intro z p q hz hz24 hzd hp hpd hlo hpq hq hq1 hqd hmod path
  exact full_window ha64 hord reg hz hz24 hzd hp hpd hlo hpq hq hq1 hqd hmod path
