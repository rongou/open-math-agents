import OMAReductions.R_OeisA55487_conjecture_R2
import Mathlib

/-! Lucas certificates give short shifted-prime splits for indices 5 through 100. -/

namespace OMA.OeisA55487Finite

open OeisA55487
open scoped BigOperators

/-- Euler's product formula bounds the totient by retaining one prime factor. -/
private theorem totient_le_of_prime_factor {r k : ℕ} (hr : r.Prime) (hk : k ≠ 0) :
    (r * k).totient ≤ (r - 1) * k := by
  let m := r * k
  let S := m.primeFactors
  have hrS : r ∈ S := Nat.mem_primeFactors.mpr
    ⟨hr, dvd_mul_right r k, mul_ne_zero hr.ne_zero hk⟩
  have hpos : 0 < ∏ s ∈ S, s :=
    Finset.prod_pos fun s hs => Nat.pos_of_mem_primeFactors hs
  have heuler := Nat.totient_mul_prod_primeFactors m
  change m.totient * (∏ s ∈ S, s) = m * ∏ s ∈ S, (s - 1) at heuler
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    m.totient * (∏ s ∈ S, s) = m * (∏ s ∈ S.erase r, (s - 1)) * (r - 1) := by
      rw [heuler, ← Finset.prod_erase_mul S (fun s => s - 1) hrS]
      exact (mul_assoc m _ _).symm
    _ ≤ m * (∏ s ∈ S.erase r, s) * (r - 1) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Finset.prod_le_prod' fun s _ => Nat.sub_le s 1))
    _ = (r - 1) * k * (∏ s ∈ S, s) := by
      rw [← Finset.prod_erase_mul S (fun s => s) hrS]
      dsimp only [m]
      ring

/-- A composite with small totient loss has a prime cofactor at its least prime. -/
private theorem two_primes_of_small_loss {m : ℕ} (hm : 1 < m) (hc : ¬ m.Prime)
    (hshort : (m - m.totient) ^ 3 ≤ m.totient ^ 2) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ m = r * s := by
  obtain ⟨k, hk⟩ := Nat.minFac_dvd m
  have hr : m.minFac.Prime := Nat.minFac_prime hm.ne'
  have hk0 : k ≠ 0 := by
    intro hz
    simp [hz] at hk
    omega
  have hk1 : k ≠ 1 := by
    intro he
    apply hc
    rw [hk, he, mul_one]
    exact hr
  have hdvd : k ∣ m := ⟨_, hk.trans (mul_comm _ _)⟩
  have hkp : k.Prime := by
    by_contra hnc
    have hmin : m.minFac ≤ k.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime hk1).two_le ((Nat.minFac_dvd k).trans hdvd)
    have hsq : m.minFac ^ 2 ≤ k :=
      (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (Nat.pos_of_ne_zero hk0) hnc)
    have hbound : m.totient + k ≤ m := by
      rw [hk]
      calc
        (m.minFac * k).totient + k ≤ (m.minFac - 1) * k + k :=
          Nat.add_le_add_right (totient_le_of_prime_factor hr hk0) k
        _ = m.minFac * k := by rw [← add_one_mul, Nat.sub_add_cancel hr.one_lt.le]
    have hcube := Nat.pow_le_pow_left (show k ≤ m - m.totient by omega) 3
    have hm2 : m ^ 2 ≤ k ^ 3 := by
      rw [hk, mul_pow, Nat.pow_succ' (m := k) (n := 2)]
      exact Nat.mul_le_mul_right _ hsq
    exact (Nat.pow_lt_pow_left (Nat.totient_lt m hm) (by decide : 2 ≠ 0)).not_ge
      (hm2.trans (hcube.trans hshort))
  exact ⟨m.minFac, k, hr, hkp, Nat.minFac_le_of_dvd hkp.two_le hdvd, hk⟩

/-- A short shifted-prime split gives an upper bound on the least inverse.
The canonical choice of shift minimizes the product among two-prime inverses. -/
private theorem inverse_of_short_split {n x y : ℕ} (hn : 4 ≤ n)
    (hcom : ¬ isFactorialPrime n) (hlarge : n ^ 2 < n.factorial)
    (hsquare : n.factorial.sqrt ^ 2 < n.factorial)
    (hprod : n.factorial = x * y) (hx : (x + 1).Prime) (hy : (y + 1).Prime)
    (hshort : (x + y + 1) ^ 3 ≤ n.factorial ^ 2) :
    (p n).Prime ∧ a n = p n * q n := by
  have distinct (u v : ℕ) (h : u * v = n.factorial) : u ≠ v := by
    rintro rfl
    rw [← h, Nat.sqrt_eq, pow_two] at hsquare
    exact (lt_irrefl _ hsquare)
  have hxy : x + 1 ≠ y + 1 := by
    exact fun h => distinct x y hprod.symm (Nat.add_right_cancel h)
  let T := {m : ℕ | 0 < m ∧ m.totient = n.factorial}
  have hw : (x + 1) * (y + 1) ∈ T := by
    refine ⟨Nat.mul_pos hx.pos hy.pos, ?_⟩
    rw [Nat.totient_mul ((Nat.coprime_primes hx hy).mpr hxy),
      Nat.totient_prime hx, Nat.totient_prime hy, Nat.add_sub_cancel, Nat.add_sub_cancel, hprod]
  have hm : a n ∈ T := Nat.sInf_mem ⟨_, hw⟩
  obtain ⟨_, hphi⟩ := hm
  have hmin : a n ≤ (x + 1) * (y + 1) := Nat.sInf_le hw
  have hwadd : (x + 1) * (y + 1) = n.factorial + (x + y + 1) := by rw [hprod]; ring
  have hf : 1 < n.factorial :=
    (show 1 ≤ n ^ 2 from Nat.pow_le_pow_left (by omega : 1 ≤ n) 2).trans_lt hlarge
  have hamp : 1 < a n := by
    have := Nat.totient_le (a n)
    omega
  have hcomp : ¬ (a n).Prime := by
    intro hp
    apply hcom
    change (n.factorial + 1).Prime
    rw [Nat.totient_prime hp] at hphi
    rwa [← hphi, Nat.sub_add_cancel hp.one_lt.le]
  have hloss : (a n - (a n).totient) ^ 3 ≤ (a n).totient ^ 2 := by
    rw [hphi]
    exact (Nat.pow_le_pow_left (show a n - n.factorial ≤ x + y + 1 by omega) 3).trans hshort
  obtain ⟨r, s, hr, hs, hrs, hsem⟩ := two_primes_of_small_loss hamp hcomp hloss
  have hne : r ≠ s := by
    intro he
    have ht : r * (r - 1) = n.factorial := by
      rw [← hphi, hsem, ← he, ← pow_two, Nat.totient_prime_pow_succ hr 1, pow_one]
    have hrn := hr.dvd_factorial.mp ⟨r - 1, ht.symm⟩
    apply (not_le_of_gt hlarge)
    rw [← ht, pow_two]
    exact Nat.mul_le_mul hrn ((Nat.sub_le _ _).trans hrn)
  let u := r - 1
  let v := s - 1
  have hru : u + 1 = r := Nat.sub_add_cancel hr.one_lt.le
  have hsv : v + 1 = s := Nat.sub_add_cancel hs.one_lt.le
  have huv : u ≤ v := Nat.sub_le_sub_right hrs _
  have hv : 0 < v := by dsimp [v]; have := hs.one_lt; omega
  have huvprod : u * v = n.factorial := by
    rw [← hphi, hsem, Nat.totient_mul ((Nat.coprime_primes hr hs).mpr hne),
      Nat.totient_prime hr, Nat.totient_prime hs]
  let S := {t : ℕ | t.Prime ∧ n.factorial.sqrt < t ∧ (t - 1) ∣ n.factorial ∧
    (n.factorial / (t - 1) + 1).Prime}
  have hsS : v + 1 ∈ S := by
    change (v + 1).Prime ∧ n.factorial.sqrt < v + 1 ∧ (v + 1 - 1) ∣ n.factorial ∧
      (n.factorial / (v + 1 - 1) + 1).Prime
    simp only [Nat.add_sub_cancel]
    refine ⟨by rwa [hsv], Nat.sqrt_lt.mpr ?_, ⟨u, huvprod.symm.trans (mul_comm _ _)⟩, ?_⟩
    · nlinarith only [huvprod, Nat.mul_le_mul_right v huv, hv]
    · rwa [← huvprod, Nat.mul_div_cancel _ hv, hru]
  have hpS : p n ∈ S := Nat.sInf_mem ⟨_, hsS⟩
  obtain ⟨hp, hcut, hdiv, hq⟩ := hpS
  have hple : p n ≤ v + 1 := Nat.sInf_le hsS
  have hus : u ≤ n.factorial.sqrt := Nat.le_sqrt.mpr (by
    rw [← huvprod]
    exact Nat.mul_le_mul_left u huv)
  let d := p n - 1
  let e := n.factorial / d
  have hdp : d + 1 = p n := Nat.sub_add_cancel hp.one_lt.le
  have hqe : e + 1 = q n := rfl
  have hq' : (q n).Prime := hq
  have hde : d * e = n.factorial := Nat.mul_div_cancel' hdiv
  have hud : u ≤ d := by omega
  have hdv : d ≤ v := by omega
  have hdpos : 0 < d := by have := hp.one_lt; omega
  have hsum : d + e ≤ u + v := by
    apply Nat.le_of_mul_le_mul_left _ hdpos
    have hsame := hde.trans huvprod.symm
    zify at hud hdv hsame ⊢
    nlinarith only [hsame, mul_nonneg (sub_nonneg.mpr hud) (sub_nonneg.mpr hdv)]
  have hpqle : p n * q n ≤ a n := by
    rw [← hdp, ← hqe, hsem, ← hru, ← hsv]
    nlinarith only [hsum, hde, huvprod]
  have hpqne : p n ≠ q n := by
    rw [← hdp, ← hqe]
    exact fun h => distinct d e hde (Nat.add_right_cancel h)
  have hpqT : p n * q n ∈ T := by
    refine ⟨Nat.mul_pos hp.pos hq'.pos, ?_⟩
    rw [Nat.totient_mul ((Nat.coprime_primes hp hq').mpr hpqne), Nat.totient_prime hp,
      Nat.totient_prime hq', ← hdp, ← hqe, Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact hde
  exact ⟨hp, le_antisymm (Nat.sInf_le hpqT) hpqle⟩

private theorem binary_power {M : Type*} [Monoid M] (a : M) (k : ℕ) :
    npowBinRec k a = a ^ k := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

/-- Check the Lucas congruences for the shift of a divisor of `n!`. -/
private def checkLucas (n d g : ℕ) : Bool :=
  let base : ZMod (d + 1) := g
  decide (npowBinRec d base = 1) &&
    (List.range (n + 1)).all fun r =>
      if r.Prime ∧ r ∣ d then decide (npowBinRec (d / r) base ≠ 1) else true

private theorem prime_of_checkLucas {n d g : ℕ} (hd : d ∣ n.factorial)
    (h : checkLucas n d g = true) : (d + 1).Prime := by
  simp only [checkLucas, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  apply lucas_primality (d + 1) (g : ZMod (d + 1))
  · simpa only [Nat.add_sub_cancel, binary_power] using h.1
  · intro r hr hdr
    rw [Nat.add_sub_cancel] at hdr ⊢
    have hrn := hr.dvd_factorial.mp (hdr.trans hd)
    have hne := h.2 r (List.mem_range.mpr (Nat.lt_succ_of_le hrn))
    have hrd : r.Prime ∧ r ∣ d := ⟨hr, hdr⟩
    simpa only [if_pos hrd, decide_eq_true_eq, binary_power] using hne

/-- Each row gives the first divisor and the Lucas bases for both shifts. -/
private def checkSplit (n : ℕ) (row : ℕ × ℕ × ℕ) : Bool :=
  let d := row.1
  let e := n.factorial / d
  decide (n ^ 2 < n.factorial ∧ n.factorial.sqrt ^ 2 < n.factorial ∧
      n.factorial = d * e ∧ (d + e + 1) ^ 3 ≤ n.factorial ^ 2) &&
    checkLucas n d row.2.1 && checkLucas n e row.2.2

private theorem verified_block (start : ℕ) (rows : List (ℕ × ℕ × ℕ))
    (checked : ∀ i : Fin rows.length, checkSplit (start + i.val) (rows.get i) = true)
    {n : ℕ} (hn : 4 ≤ n) (hlo : start ≤ n) (hhi : n < start + rows.length)
    (hcom : ¬ isFactorialPrime n) : (p n).Prime ∧ a n = p n * q n := by
  let i : Fin rows.length := ⟨n - start, by omega⟩
  have h : checkSplit n (rows.get i) = true := by
    simpa only [i, Nat.add_sub_of_le hlo] using checked i
  simp only [checkSplit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlarge, hsquare, hprod, hshort⟩, hd⟩, he⟩ := h
  have hp := prime_of_checkLucas ⟨_, hprod⟩ hd
  have hq := prime_of_checkLucas ⟨_, hprod.trans (Nat.mul_comm _ _)⟩ he
  exact inverse_of_short_split hn hcom hlarge hsquare hprod hp hq hshort

private theorem through_four {n : ℕ} (hn : 1 ≤ n) (hn4 : n ≤ 4)
    (hcom : ¬ isFactorialPrime n) : (p n).Prime ∧ a n = p n * q n := by
  by_cases hn' : n < 4
  · exfalso
    apply hcom
    interval_cases n <;> (unfold isFactorialPrime; decide +kernel)
  have heq : n = 4 := by omega
  subst n
  have hp : p 4 = 5 := by
    unfold p
    apply IsLeast.csInf_eq
    constructor
    · decide +kernel
    · intro t ht
      have hlt : (4 : ℕ).factorial.sqrt < t := ht.2.1
      have hroot : (4 : ℕ).factorial.sqrt = 4 := by norm_num
      rw [hroot] at hlt
      exact Nat.succ_le_of_lt hlt
  rw [a_4, q, hp]
  decide

end OMA.OeisA55487Finite

-- The factorial splits and Lucas bases come from OeisA55487.conjecture.R1.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
open OMA.OeisA55487Finite in
theorem OMA.solution : OMA.R_OeisA55487_conjecture_R2.H1 := by
  intro n hn ht hcom
  by_cases small : n ≤ 4
  · exact through_four hn small hcom
  by_cases hb5 : n < 15
  · refine verified_block 5 [
      (10, 2, 2),
      (18, 2, 6),
      (70, 7, 5),
      (192, 5, 2),
      (576, 5, 3),
      (1800, 11, 5),
      (6300, 10, 10),
      (20160, 13, 7),
      (66528, 19, 22),
      (285120, 34, 29)] (by decide +kernel) (by omega) (by omega) ?_ hcom
    exact hb5
  by_cases hb15 : n < 25
  · refine verified_block 15 [
      (1143072, 5, 3),
      (4299750, 3, 7),
      (18849600, 53, 29),
      (77616000, 13, 7),
      (346705920, 46, 29),
      (1510913250, 3, 17),
      (7131013120, 13, 22),
      (33381089280, 13, 21),
      (160672512000, 17, 11),
      (783433728000, 39, 29)] (by decide +kernel) (by omega) (by omega) ?_ hcom
    exact hb15
  by_cases hb25 : n < 35
  · refine verified_block 25 [
      (3926707200000, 7, 13),
      (20080172077056, 29, 17),
      (104342224896000, 19, 10),
      (551972322720000, 22, 38),
      (2972741094400000, 6, 19),
      (16270845315379200, 17, 19),
      (90666280925220000, 93, 13),
      (512776871998390272, 5, 13),
      (2944853936640000000, 39, 10),
      (17181282958430062500, 2, 29)] (by decide +kernel) (by omega) (by omega) ?_ hcom
    exact hb25
  by_cases hb35 : n < 45
  · refine verified_block 35 [
      (101618283013632000000, 37, 41),
      (609895697210557857792, 19, 37),
      (3709820742318093312000, 79, 29),
      (22869371294790451200000, 13, 53),
      (142805840918690157035520, 13, 19),
      (903278455429618099814400, 7, 29),
      (5783814386039595309465600, 43, 23),
      (37482398332777484255232000, 86, 31),
      (764104057375178520000, 19, 17),
      (42723769244356561600512, 10, 53)] (by decide +kernel) (by omega) (by omega) ?_ hcom
    exact hb35
  by_cases hb45 : n < 55
  · refine verified_block 45 [
      (3893113183244313600000, 7, 109),
      (50106095908932984921000, 17, 14),
      (189541479322800000000, 39, 43),
      (2597729000854561879864859688960, 7, 37),
      (1539169025801430676004352000000, 59, 37),
      (303813837503242040246272000000, 15, 46),
      (16411973632751336218951680000, 26, 106),
      (7861956572803437232128000, 53, 57),
      (1524654817230936961858928640000000, 67, 55),
      (169656255585880533550080000, 58, 31)] (by decide +kernel) (by omega) (by omega) ?_ hcom
    exact hb45
  by_cases hb55 : n < 65
  · refine verified_block 55 [
      (1313983112157174415097374045312500000, 37, 41),
      (6768284713728022833161958144000, 19, 22),
      (93244310472686731335065088, 19, 124),
      (82450132900781835104341096552801920, 76, 59),
      (839801546391130154551387472805000000000, 109, 97),
      (529240748236231439067339423744000, 67, 31),
      (42602650923518317477211132812500000, 22, 15),
      (4122782147814463019175950472109704806400, 67, 22),
      (54203410915568659444895507812500, 18, 34),
      (309600951410348708583330396040320, 11, 26)] (by decide +kernel) (by omega) (by omega) ?_ hcom
    exact hb55
  by_cases hb65 : n < 75
  · refine verified_block 65 [
      (344010805606513229987864490456498831360, 29, 37),
      (387544816972101858141868389264080566406250, 2, 33),
      (208275247820950321627556709268500, 10, 62),
      (8609384255099416318486010742187500, 14, 83),
      (918320505900180929912416770084666686586652459008, 59, 34),
      (76910395626172578989968189666308497866752, 5, 23),
      (4571758916701034445431537802157902435817881600, 67, 73),
      (117616834445792761811886814603736448638976, 5, 53),
      (154074495309636155522059540889662500000, 87, 34),
      (50345467858119213595194380727910500476160000000000, 46, 31)] (by decide +kernel) (by omega) (by omega) ?_ hcom
    exact hb65
  by_cases hb75 : n < 85
  · refine verified_block 75 [
      (1206147432664890889738022466605551383000000, 28, 86),
      (480045846645036139368156741274485915648000000000000000, 28, 79),
      (202032014271077988875554747040105158498320384000000000000, 13, 127),
      (193622521254877424060720328387298590720000000000000000, 106, 79),
      (587532600594327203850360908235040358400000000, 7, 101),
      (75056926125347473501647472540898754452717731933593750000, 58, 89),
      (578869097743729400265451738441641817748275200000000000000, 57, 58),
      (348074768394469918517074957172736000000000000000000, 11, 87),
      (14825115251112588089061186604010373541615632384000, 46, 57),
      (1554277513584905047303824094715431211297587500857425920, 37, 51)] (by decide +kernel) (by omega) (by omega) ?_ hcom
    exact hb75
  by_cases hb85 : n < 95
  · refine verified_block 85 [
      (1527357492575202261694107233905563210224762880000000000000000, 11, 86),
      (1342467016994164734486013227211826872706416424672821248000, 31, 95),
      (17537574049142402535549469281354427014807073583308057700399579136, 5, 67),
      (16505522178150712785478150938147811839122331402240000000000000000, 31, 17),
      (30358870659756957731128629267450655184550191614049438505369600000, 58, 78),
      (59798266355036524914811717660921469687244007969811524200439453125000, 107, 59),
      (2131060467874266836505138121000202985599735210490089472, 20, 67),
      (4473238091977534332478673425810129371373261900616155791360000000000000, 34, 62),
      (5455908863521981594471532160239408990781017215016278068949942272, 20, 118),
      (461110065056072003882686490986386520839383002252800000, 82, 38)] (by decide +kernel) (by omega) (by omega) ?_ hcom
    exact hb85
  by_cases hb95 : n < 101
  · refine verified_block 95 [
      (474610734216147334165526712374300534897190088212480000000000, 107, 71),
      (9272956123726296461710005907050425806925064928702164062400000000000000, 59, 38),
      (5081239764295501212701465712934633788931090666277818500000000000, 17, 97),
      (180371481948414522203317466291707478100172104126937190223965087292456960000, 79, 41),
      (19538984672959088669890213110420126654577686793254866300751052800000000000, 59, 71),
      (240414329120437883813955593492854175127347237227295371460715290296320000000, 29, 38)] (by decide +kernel) (by omega) (by omega) ?_ hcom
    exact hb95
  omega
