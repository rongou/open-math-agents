import OMAReductions.R_oeis_a209320_R1
import Mathlib

namespace OeisA209320R1H1

private def maskB : ℕ := 198950479374916195285335379774983716723120988104876
private def primB : ℕ := 962947420735983927056946215901134429196419130606213075415963491270

private def isPrime_small (n : ℕ) : Bool :=
  if n ≤ 167 then Nat.testBit maskB n else (Nat.gcd n primB == 1)

private lemma isPrime_small_le : (List.range 168).all (fun n => isPrime_small n == decide n.Prime) = true := by
  decide +kernel

private lemma primB_eq : primB = ∏ p ∈ (Finset.range 168).filter Nat.Prime, p := by
  decide +kernel

private lemma primB_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 167) : p ∣ primB := by
  rw [primB_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private lemma isPrime_small_iff (n : ℕ) (hn : n ≤ 29928) : isPrime_small n = true ↔ n.Prime := by
  by_cases hle : n ≤ 167
  · have h := List.all_eq_true.mp isPrime_small_le n (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at h
    rw [h, decide_eq_true_eq]
  · simp only [isPrime_small, hle, ↓reduceIte, beq_iff_eq]
    constructor
    · intro hgcd
      by_contra hnp
      have hne1 : n ≠ 1 := by omega
      have hmp : n.minFac.Prime := Nat.minFac_prime hne1
      have hmd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmle : n.minFac ≤ 167 := by
        by_contra hgt
        have hnext : 173 ≤ n.minFac := by
          have hgap : (List.range 5).all (fun k => !decide (168 + k).Prime) = true := by decide +kernel
          by_contra hlt
          have hk := List.all_eq_true.mp hgap (n.minFac - 168) (List.mem_range.mpr (by omega))
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hk
          rw [show 168 + (n.minFac - 168) = n.minFac by omega] at hk
          exact hk hmp
        nlinarith
      have hdp : n.minFac ∣ primB := primB_dvd_of_prime _ hmp hmle
      have hdg : n.minFac ∣ Nat.gcd n primB := Nat.dvd_gcd hmd hdp
      rw [hgcd] at hdg
      exact hmp.ne_one (Nat.eq_one_of_dvd_one hdg)
    · intro hp
      rw [primB_eq]
      exact Nat.Coprime.prod_right fun q hq => by
        have hq' := Finset.mem_filter.mp hq
        have hql : q < 168 := Finset.mem_range.mp hq'.1
        exact (Nat.coprime_primes hp hq'.2).mpr (by omega)

private def IsPract (m : ℕ) : Prop :=
  0 < m ∧ ∀ k : ℕ, k ≤ ∑ d ∈ m.divisors, d → ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = k

private lemma isPract_one : IsPract 1 := by
  refine ⟨by omega, fun k hk => ?_⟩
  simp only [Nat.divisors_one, Finset.sum_singleton] at hk
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private lemma exists_digits_le (S p : ℕ) (hp : 2 ≤ p) (hstep : p ≤ S + 1) :
    ∀ e k : ℕ, k ≤ S * ∑ j ∈ Finset.range (e + 1), p ^ j →
      ∃ f : ℕ → ℕ, (∀ j ≤ e, f j ≤ S) ∧ ∑ j ∈ Finset.range (e + 1), f j * p ^ j = k
  | 0, k, hk => by
      simp at hk ⊢
      exact ⟨fun _ => k, hk, rfl⟩
  | e + 1, k, hk => by
      have hgeom : ∑ j ∈ Finset.range (e + 2), p ^ j = 1 + p * ∑ j ∈ Finset.range (e + 1), p ^ j := by
        rw [Finset.sum_range_succ', pow_zero, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']
      rw [hgeom, mul_add, mul_one] at hk
      set M := S * ∑ j ∈ Finset.range (e + 1), p ^ j
      have hMul : S * (p * ∑ j ∈ Finset.range (e + 1), p ^ j) = p * M := by ring
      rw [hMul] at hk
      have hqr : ∃ q r : ℕ, q ≤ M ∧ r ≤ S ∧ r + p * q = k := by
        by_cases hle : k ≤ p * M
        · refine ⟨k / p, k % p, ?_, ?_, ?_⟩
          · exact Nat.div_le_of_le_mul hle
          · have := Nat.mod_lt k (show 0 < p by omega); omega
          · have := Nat.div_add_mod k p; omega
        · refine ⟨M, k - p * M, le_rfl, by omega, by omega⟩
      rcases hqr with ⟨q, r, hqM, hrS, hkr⟩
      obtain ⟨g, hgS, hgsum⟩ := exists_digits_le S p hp hstep e q hqM
      refine ⟨fun j => match j with | 0 => r | j' + 1 => g j', ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => exact hrS
        | succ j' => exact hgS j' (by omega)
      · rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
        have htail : ∑ x ∈ Finset.range (e + 1), g x * p ^ (x + 1) = p * q := by
          rw [← hgsum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ']; ring
        rw [htail, hkr]

private lemma mul_pow_inj {a p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime a p)
    {u1 u2 j1 j2 : ℕ} (hu1 : u1 ∣ a) (hu2 : u2 ∣ a) (heq : u1 * p ^ j1 = u2 * p ^ j2) :
    u1 = u2 ∧ j1 = j2 := by
  have hc1 : ¬ p ∣ u1 := fun h => hp.ne_one (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_trans h hu1) dvd_rfl))
  have hc2 : ¬ p ∣ u2 := fun h => hp.ne_one (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_trans h hu2) dvd_rfl))
  have hj : j1 = j2 := by
    rcases lt_trichotomy j1 j2 with hlt | he | hgt
    · exfalso
      have h1 : p ^ j1 * u1 = p ^ j1 * (u2 * p ^ (j2 - j1)) := by
        have : p ^ j2 = p ^ j1 * p ^ (j2 - j1) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        rw [this] at heq; linarith
      have h2 : u1 = u2 * p ^ (j2 - j1) := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j1) h1
      have h3 : p ∣ p ^ (j2 - j1) := dvd_pow_self p (by omega)
      exact hc1 (h2 ▸ dvd_mul_of_dvd_right h3 u2)
    · exact he
    · exfalso
      have h1 : p ^ j2 * (u1 * p ^ (j1 - j2)) = p ^ j2 * u2 := by
        have : p ^ j1 = p ^ j2 * p ^ (j1 - j2) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        rw [this] at heq; linarith
      have h2 : u1 * p ^ (j1 - j2) = u2 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j2) h1
      have h3 : p ∣ p ^ (j1 - j2) := dvd_pow_self p (by omega)
      exact hc2 (h2 ▸ dvd_mul_of_dvd_right h3 u1)
  subst hj
  exact ⟨Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos j1) heq, rfl⟩

private lemma divisors_mul_prime_pow_eq {a p e : ℕ} (ha : 0 < a) (hp : p.Prime) (hcop : Nat.Coprime a p) :
    (a * p ^ e).divisors = (a.divisors ×ˢ Finset.range (e + 1)).image (fun x => x.1 * p ^ x.2) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨hd, _⟩
    set u := Nat.gcd d a
    have hud : u ∣ d := Nat.gcd_dvd_left d a
    have hua : u ∣ a := Nat.gcd_dvd_right d a
    set v := d / u
    have huv : u * v = d := Nat.mul_div_cancel' hud
    have hu_pos : 0 < u := Nat.gcd_pos_of_pos_right d ha
    have hv_cop : Nat.Coprime v (a / u) := by
      have h := Nat.coprime_div_gcd_div_gcd hu_pos
      exact h
    have hv_dvd : v ∣ (a / u) * p ^ e := by
      have h1 : u * v ∣ u * ((a / u) * p ^ e) := by
        rw [huv, ← mul_assoc, Nat.mul_div_cancel' hua]; exact hd
      exact (mul_dvd_mul_iff_left (by omega)).mp h1
    have hv_pe : v ∣ p ^ e := hv_cop.dvd_of_dvd_mul_left hv_dvd
    obtain ⟨j, hje, hv_eq⟩ := (Nat.dvd_prime_pow hp).mp hv_pe
    exact ⟨u, j, ⟨⟨hua, by omega⟩, by omega⟩, hv_eq ▸ huv⟩
  · rintro ⟨u, j, ⟨⟨hua, _⟩, hje⟩, rfl⟩
    refine ⟨mul_dvd_mul hua (pow_dvd_pow p (by omega)), ?_⟩
    exact mul_ne_zero (by omega) (pow_ne_zero e hp.ne_zero)

private lemma sum_divisors_mul_prime_pow {a p e : ℕ} (ha : 0 < a) (hp : p.Prime) (hcop : Nat.Coprime a p) :
    ∑ d ∈ (a * p ^ e).divisors, d = (∑ u ∈ a.divisors, u) * ∑ j ∈ Finset.range (e + 1), p ^ j := by
  rw [divisors_mul_prime_pow_eq ha hp hcop, Finset.sum_image]
  · rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hx hy
    obtain ⟨h1, h2⟩ := mul_pow_inj hp hcop hx.1.1 hy.1.1 hxy
    exact Prod.ext h1 h2

private lemma isPract_mul_prime_pow {a p e : ℕ} (ha : IsPract a) (hp : p.Prime) (hcop : Nat.Coprime a p)
    (hstep : p ≤ (∑ d ∈ a.divisors, d) + 1) : IsPract (a * p ^ e) := by
  classical
  refine ⟨Nat.mul_pos ha.1 (pow_pos hp.pos e), fun k hk => ?_⟩
  rw [sum_divisors_mul_prime_pow ha.1 hp hcop] at hk
  obtain ⟨f, hfS, hfsum⟩ := exists_digits_le (∑ d ∈ a.divisors, d) p hp.two_le hstep e k hk
  have hchoose : ∀ j : ℕ, ∃ s : Finset ℕ, s ⊆ a.divisors ∧ (j ≤ e → ∑ u ∈ s, u = f j) := by
    intro j
    by_cases hj : j ≤ e
    · obtain ⟨s, hs1, hs2⟩ := ha.2 (f j) (hfS j hj)
      exact ⟨s, hs1, fun _ => hs2⟩
    · exact ⟨∅, Finset.empty_subset _, fun h => absurd h hj⟩
  choose s hs_sub hs_sum using hchoose
  set T := ((Finset.range (e + 1)).sigma (fun j => s j)).image (fun x => x.2 * p ^ x.1)
  refine ⟨T, ?_, ?_⟩
  · intro d hd
    simp only [T, Finset.mem_image, Finset.mem_sigma, Finset.mem_range] at hd
    rcases hd with ⟨⟨j, u⟩, ⟨hj, hu⟩, rfl⟩
    rw [divisors_mul_prime_pow_eq ha.1 hp hcop]
    exact Finset.mem_image.mpr ⟨(u, j), Finset.mem_product.mpr ⟨hs_sub j hu, Finset.mem_range.mpr hj⟩, rfl⟩
  · rw [Finset.sum_image]
    · rw [Finset.sum_sigma, ← hfsum]
      refine Finset.sum_congr rfl fun j hj => ?_
      dsimp only
      rw [← Finset.sum_mul, hs_sum j (by have := Finset.mem_range.mp hj; omega)]
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_sigma] at hx hy
      have hx1 : x.2 ∣ a := (Nat.mem_divisors.mp (hs_sub x.1 hx.2)).1
      have hy1 : y.2 ∣ a := (Nat.mem_divisors.mp (hs_sub y.1 hy.2)).1
      obtain ⟨hu, hj⟩ := mul_pow_inj hp hcop hx1 hy1 hxy
      exact Sigma.ext hj (heq_of_eq hu)

private def stripPow : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, m, _ => (0, m, 1)
  | fuel + 1, m, p =>
      if p ≤ 1 then (0, m, 1)
      else if m % p == 0 then
        let res := stripPow fuel (m / p) p
        (res.1 + 1, res.2.1, 1 + p * res.2.2)
      else (0, m, 1)

private lemma stripPow_spec {p : ℕ} (hp : p.Prime) :
    ∀ fuel m, 0 < m → m < 2 ^ fuel →
      let res := stripPow fuel m p
      m = res.2.1 * p ^ res.1 ∧ ¬ p ∣ res.2.1 ∧ 0 < res.2.1 ∧
      res.2.2 = ∑ j ∈ Finset.range (res.1 + 1), p ^ j
  | 0, m, hm0, hm => by omega
  | fuel + 1, m, hm0, hm => by
      simp only [stripPow]
      have hp1 : ¬ p ≤ 1 := by have := hp.two_le; omega
      simp only [hp1, ↓reduceIte]
      split_ifs with hmod
      · simp only [beq_iff_eq] at hmod
        have hpd : p ∣ m := Nat.dvd_of_mod_eq_zero hmod
        have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpd
        have hqpos : 0 < m / p := by
          match h0 : m / p with
          | 0 => rw [h0, mul_zero] at hmul; omega
          | _ + 1 => exact Nat.succ_pos _
        have hqlt : m / p < 2 ^ fuel := by
          have hp2 := hp.two_le
          have : 2 * (m / p) ≤ p * (m / p) := Nat.mul_le_mul_right _ hp2
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        obtain ⟨h1, h2, h3, h4⟩ := stripPow_spec hp fuel (m / p) hqpos hqlt
        refine ⟨?_, h2, h3, ?_⟩
        · dsimp only
          rw [pow_succ]
          calc m = p * (m / p) := hmul.symm
            _ = p * ((stripPow fuel (m / p) p).2.1 * p ^ (stripPow fuel (m / p) p).1) := by rw [← h1]
            _ = (stripPow fuel (m / p) p).2.1 * (p ^ (stripPow fuel (m / p) p).1 * p) := by ring
        · dsimp only
          rw [h4]
          symm
          rw [Finset.sum_range_succ', pow_zero, add_comm]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ']
      · simp only [beq_iff_eq] at hmod
        refine ⟨by simp, fun hd => hmod (Nat.mod_eq_zero_of_dvd hd), hm0, by simp⟩

private def isPractAux : ℕ → ℕ → ℕ → Bool
  | 0, m, _ => m == 1
  | fuel + 1, m, sig =>
      if m == 0 then false
      else if m == 1 then true
      else
        let p := m.minFac
        if p ≤ sig + 1 then
          let res := stripPow (fuel + 1) m p
          isPractAux fuel res.2.1 (sig * res.2.2)
        else false

private lemma isPractAux_spec :
    ∀ fuel m acc sig, 0 < m → m < 2 ^ fuel → IsPract acc → Nat.Coprime acc m →
      sig = ∑ d ∈ acc.divisors, d →
      isPractAux fuel m sig = true → IsPract (acc * m)
  | 0, m, acc, sig, hm0, hm, hacc, _, _, _ => by omega
  | fuel + 1, m, acc, sig, hm0, hm, hacc, hcop, hsig, haux => by
      simp only [isPractAux] at haux
      have hm_ne0 : (m == 0) = false := beq_false_of_ne (by omega)
      simp only [hm_ne0, Bool.false_eq_true, ↓reduceIte] at haux
      by_cases hm1 : m = 1
      · subst hm1; simpa using hacc
      · have hm_ne1 : (m == 1) = false := beq_false_of_ne hm1
        simp only [hm_ne1, Bool.false_eq_true, ↓reduceIte] at haux
        set p := m.minFac
        have hp : p.Prime := Nat.minFac_prime hm1
        have hpd : p ∣ m := Nat.minFac_dvd m
        split_ifs at haux with hstep
        obtain ⟨hm_eq, hndvd, hr_pos, hsum_eq⟩ := stripPow_spec hp (fuel + 1) m hm0 hm
        set res := stripPow (fuel + 1) m p
        have hcop_p : Nat.Coprime acc p := hcop.coprime_dvd_right hpd
        have hacc' : IsPract (acc * p ^ res.1) := isPract_mul_prime_pow hacc hp hcop_p (hsig ▸ hstep)
        have hsig' : sig * res.2.2 = ∑ d ∈ (acc * p ^ res.1).divisors, d := by
          rw [sum_divisors_mul_prime_pow hacc.1 hp hcop_p, hsig, hsum_eq]
        have hcop_r1 : Nat.Coprime acc res.2.1 := hcop.coprime_dvd_right ⟨p ^ res.1, hm_eq⟩
        have hcop_r2 : Nat.Coprime (p ^ res.1) res.2.1 :=
          (hp.coprime_iff_not_dvd.mpr hndvd).pow_left res.1
        have hcop' : Nat.Coprime (acc * p ^ res.1) res.2.1 := hcop_r1.mul_left hcop_r2
        have hr_lt : res.2.1 < 2 ^ fuel := by
          have he_pos : 0 < res.1 := by
            by_contra he0; have : res.1 = 0 := by omega
            rw [this, pow_zero, mul_one] at hm_eq
            exact hndvd (hm_eq ▸ hpd)
          have hp2 : 2 ≤ p ^ res.1 := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
          have : 2 * res.2.1 ≤ res.2.1 * p ^ res.1 := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ hp2
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        have hfinal := isPractAux_spec fuel res.2.1 (acc * p ^ res.1) (sig * res.2.2) hr_pos hr_lt hacc' hcop' hsig' haux
        have heq_prod : acc * p ^ res.1 * res.2.1 = acc * m := by
          rw [hm_eq]; ring
        rwa [heq_prod] at hfinal

private def isPractFast (fuel m : ℕ) : Bool :=
  (0 < m) && isPractAux fuel m 1

private lemma isPractFast_spec (fuel m : ℕ) (hm : m < 2 ^ fuel) (h : isPractFast fuel m = true) : IsPract m := by
  simp only [isPractFast, Bool.and_eq_true, decide_eq_true_eq] at h
  have := isPractAux_spec fuel m 1 1 h.1 hm isPract_one (Nat.coprime_one_left m) (by simp) h.2
  simpa using this


private lemma isPractical_of_isPract {m : ℕ} (h : IsPract m) : OMA.S_oeis_a209320.IsPractical m := by
  refine ⟨h.1, fun k hk => h.2 k (le_trans hk ?_)⟩
  have hmem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.ne_of_gt h.1⟩
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem

private def wWords : Array ℕ := #[59436017564377544530795235776873275792058691853081096516362171704299456518581422768050434170811574095071583694848791098126498031344173262249674455787533045624405655408620564421854340031308898954323535647244479529109669789249221358869253684444790784, 360088571994708434089869987978107052351949916670681696344745814945904105476679234631133580694925094060682880399161012327005863158888788869340518657611815974187984460747334880650189140082098718309113170121481501797248344768839405964515769548248473619, 10501110704460332274089911249119911911823911574483765171443949299989766617567094120921825430740194603308835944056409400868319063836569696270281374052361238011667726470482255581032025461564058914816515501578072407718409248440857801679651917046882363, 80427137249977031622091678720410278502095741969524441913316838759168132376802385336226369991669952613995324465653569791366291842895982227013833681930653296007291688329474584479034626544539190808492035617210537794834451430551505174148167901053509637, 24473853577920937452992980222497715738604698511543411724532173804807040538485903693582835285140683797052263345930181416451128370944777314339388979639330112411067504459005835935975642449337947005745976493119086943651874130138082379890718781561282639, 17481080274188074681239157489691416576458375106795928476596122133563432382640058845634577037482192669860782818419632639179679903369089326883760060862666479475340601817912163570817371471815902141625231867543476303486734777336228459335211243897184279, 38460254107692428029254531172700437398925414951422394986768380658319054825407483472914954693664718196761264006167878759916560029345567460555570284948321073160876741658823741948644696952096049141088100099347828437719997997027049730634513181040599047, 108379457399116154626616895598541379733864850891653807637566267601154074895132081978369957196734967368377237964798425351309494099365559870146556194065131664297466108231678480817479956580114966193409309705026220668535246602138114637936175094226362495, 688712219536546122730690472810650590128100168628385803627324515834498716333539693758217079603563109108156157495604268214056684481030918098779415761037458990358092351926117686311538518319644484403661111887028359524713079178947983161627045925155282947, 101408022366898397147530717794753767718527391060758810028101632377651652372424594177764398562892431627353131889380078867097033913487540420550187920400845013412870004395669309320568397255484205454253858975035946338345182539300488926828578354277638167, 276190652955959385435686463630947133316102696719609867786830508007042309021103183769779352196070412231921590944080724468508816226757520940213520400394254447830849213770570148238747199724600110772954672815044482401104063465660716887680404814726537247, 10521595470077185530405139758390801641433862092103276440281547745616897427215104205733108501224243110493803442618922897625648426552857735215640327486590449204427790754602350255180097460729019042114470882369463742300633885878360158604716007303127087, 17481086629995477120169966295038038478781301779339845977637888381768297950156969936613404652360030967267780262365163420126818460652538892075340546461195201935589728170625212094333266920828805837620410379185842767763522687295736744407853765658468357, 24473853577844618767856233875615921887872469379242471176663767498588493577800652789574816733627642070391161385481340784722254586636676441017265308721768661162297315081144397935957072193730634518933218926565961217166056729302348097248331180221440007, 59490639959070405435774462984088703481935394180885009448234426477596896382889352428390939627820909905263326792627334524412914339785297549459437243489813547015245770497750687438354247842927014813333923480234926216061966114550324422223757719669661767, 59579404046262328825265629333449370289717840792360655348666215176327088329279493367795788096379444764805781821383184120665282889677826215669492476568217844257516801305709697730093709763519521316685382875993046333808552575088576366663540405485789203, 108379454898610742296671542818592813899600144717552774626228353140651964100894554115587017476411082154013896350086864424733345102145017444632798023438906644043965717319755567576671902343052971896590232469796652559339501796518753610513822215979573267, 17481080900357676451818001597860499538328885008268695194373325365843502415275383340359398422173055627982654892880042352277312460424465474236150189239773649081893621352924920162727092183937389204393314535757236336746090820179843379163597667326631983, 185305968286207801323221269959184960505280187112649864892868043010120759405723040341339137814813783129903049477789213247817978500668594483115515778924430461311340117085024606210773131711700049069309603982232867262152304531642977910176149998570299399, 24473853577819186978837636918242504280665377424343981058570167329670927334869857719572461661432745876778112618993687147063711046083299745953914484005317598495851048697489516856091005648187966557263538981708559040694147593984259257777839462200713487, 185340079660205926242462481221810101795974115529391506289447696682115846517180172694129716630032544185955476429473390677745450595378836032651982810524429888444333716117599285152460030005740865905757069863631388912068276036659322546797255846948544515, 80411774144660057344256278280955969262616156503989886454706661637271866693674187916048149710836106012421654750564469556475311207807992623826967210882038418579639538839226289515648813697706939890087671601058558826067701714711281276999832196034420777, 2835233355831291921473729734415714460038435185170415995597765265999962946385592779118089826038874000849039854141035923143122854460844084608328486819901169076060419537592500720020709244146996030364558719922032828264562377526347589106652051290263265407, 10490867383911670782350727390380301414317127337139039982256001737761965319077289677207099204110940924794595115257220148312195159232273056888522492780848832047055330182375124992888438930687378902286653069577859213799310273157727999840326107137286227, 38480738248030234941963328926820575847875424862673361867278335154961414099059361095887675724834521746238673833074944655725028857221903466932555884664934307337234701275640366344599659594473508657002890737989422701925806615471030315667976706651643909, 24473853577844618767854151727300151855369048743767277603433385568250023538376239968503417398921352320739878219157194084801487979872335886459925184185653370794882815865722626869932614624718775276602518528965839887521233100593822032675693840046039059, 688712219535706803504661634716118380509303145325376367688145485092673235344892333671316722466537847981032388745794413112561925694708572140603679862753392490931434668875940800898566027305914369311964635327804479427767378580495205802988269337424519239, 38537069633959203953145229799446203610652720938596025640925519137027920016238635470101635510123611802225874912714974532728863517775393537235212857457640279966116886817721517530355578698301608023131592098750979051180870149799218037367362362209722391, 66426226599682872898308642125655925128508545559647037255221029162477215730893584700190924906934100271276808129076622102244197173120145209846154582772913811170659232998174607436030190665379189019657663400263373264855139595742032745282899993979035775, 1569745337222464045949353386437912844211336295404808295287926637605819930277689866515497583925999039143496270873088447392858428128995228314716791993190953174413907718854360658367936593373361468042726846871644136636090045763092891552615734289497202699, 80519315881497283823987758250191155817275306212103840005642363653384550252631014102949673610490857791840728104516074817243867424665670764001753642597566652808054850130800537637656807870135354452111418950449140920451206638429918445352942186765901841, 947422645723045638028927766752547333572269730940999662243136792816560889456723975726990406003004927969482495707112067393525792766446326232755824401852357142831648479011424695024655214556356731792414238330834190944423441402912959989131669771626061903, 1611645646596621941548700957585778980361648694359428318981744336559370448276007031246562007642436423189955755560167613024063774831561987155057045581067041346356767981615948871438303317810759954611888700991412209277854921286489654686659550531815514115, 311165636929884303198852417281096188333454137665391082684343515451876562643907444902153176934142689384378316566132390031971245615426923397369154460094775331121537505482619058596525581250015247417256123239743936239177217893272369807050970737577353239, 108387137076516405686659340711544328832416552972947833654667372515916149252169646883119892689272573177916092620799965820454401795209624383066872846225831643829888772754108217544666706651631733770632551071089607158215412822298652347482855028407541839, 10798129802660950157495747729189855007672113728925120808674853346380184773449419292163005734549242181382034861655505263180558216683053181443169247192205846954539379240849307370843790774958395315126895013098068480463217386546625342029075607720370235, 248217854917606048563829836591019581356034435373722512712092751556518452098745629856635742934800725167168820190050393302218699211174243002428890383907419306976034735440133589107257362759455207275956563239248079928259037062528058666339622608907067397, 108387136452458383781951392239622514447185029448031447937235967573365644518340319177541610036317847067593249081140230585588582500369641618023247429180138516349009328495073752689738449875608537698938161593144428039373604583430833532108952553144754179, 940421336007364852017960468877179782567702378707151169555040366428735742555106811407382989744121694399824935774852397604909906854897626207736517442962094354963516188481615625270047254225806637617151713687131276234053636577069428392596706726873440259, 17481104133228312252592979959134315892986173840761821198649265843467183102050970076111727787225509839049436983254828298029100672574917263833719791133203076711197415600678248521699601881702677118947435151765527903511650329054525433307353931715239959, 66426226599682872898308642125655925128508455257000071031251670699170333437906108279399875791402040912770746449470223320290914747765323564306196651316452999928822903790720313346176224910156564521412569600223792848163799433081425797238277369669427207, 1947309012554428963260527307163069873142107063995153193529023316123875306342352998427940371168285959843303916272700060487909558288042811076388612664168457465021443767241889659264089400154101329196922296324379821170566501434042138923303046504886968331, 80432258285061492665282725850839163321960932593103488391427876639358637912545182738105179128193834343740663826628772347837601030465961669890247974257626858923954094308557909456320021211502711657468621887314889487273212757838158681909695160747548701, 1618649534958966872053481244977916301733966716281010698086678035070162190966997311183494964829407545027684396251788906902445116839918040358726798160559613351603542609244021182840406304690257422175343440418612016927691069610474700834871201327688491011, 59705721869801439418182474867453948323954071295900887560515829660888484738965728547733173466482651919588401514059094048675192178163240640382128361923631983414584537076836823413685248384836020870599581287608859260751527911102749873792467739282415747, 17481081628756637231962003231071153796516703930734478889314925329835914922300142814197197086095389484061694482149979140297321720501125603071940081443255569108862244514477037718979809506116734864870768643543629806226232432503503100100877845547606033, 26831065722733709321858712754971535368694638343780995882423745079997978166644936455891552106473354092054571939837133927371232948799299084234817084655634057979936474977215285812193696620212247880235240389122502595084754951]
private def wVal (n : ℕ) : ℕ := (wWords[n / 64]! >>> (13 * (n % 64))) % 8192

private def okOne (n : ℕ) : Bool :=
  let p := wVal n
  let q := 2 * n - p
  (p + q == 2 * n) && isPrime_small p && isPrime_small q &&
  isPractFast 13 (p + 1) && isPractFast 13 (q - 1)

private lemma c0 : (List.range 1500).all (fun j => okOne (3 + j)) = true := by decide +kernel
private lemma c1 : (List.range 1498).all (fun j => okOne (1503 + j)) = true := by decide +kernel

private lemma okAll (n : ℕ) (h1 : 2 < n) (h2 : n ≤ 3000) : okOne n = true := by
  by_cases h0 : n < 1503
  · have := List.all_eq_true.mp c0 (n - 3) (List.mem_range.mpr (by omega))
    rwa [show 3 + (n - 3) = n by omega] at this
  · have := List.all_eq_true.mp c1 (n - 1503) (List.mem_range.mpr (by omega))
    rwa [show 1503 + (n - 1503) = n by omega] at this


end OeisA209320R1H1

theorem OMA.solution : OMA.R_oeis_a209320_R1.H1 := by
  intro n h1 h2
  have h := OeisA209320R1H1.okAll n h1 h2
  simp only [OeisA209320R1H1.okOne, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hsum, hpp⟩, hqp⟩, hpp1⟩, hqm1⟩
  set p := OeisA209320R1H1.wVal n
  set q := 2 * n - p
  exact ⟨p, q, hsum,
    (OeisA209320R1H1.isPrime_small_iff p (by omega)).mp hpp,
    (OeisA209320R1H1.isPrime_small_iff q (by omega)).mp hqp,
    OeisA209320R1H1.isPractical_of_isPract (OeisA209320R1H1.isPractFast_spec 13 (p + 1) (by omega) hpp1),
    OeisA209320R1H1.isPractical_of_isPract (OeisA209320R1H1.isPractFast_spec 13 (q - 1) (by omega) hqm1)⟩
