import OMAReductions.R_LegendreConjecture_legendre_conjecture_R2

-- Reduction LegendreConjecture.legendre_conjecture.R2.H2.R1 of step LegendreConjecture.legendre_conjecture.R2.H2
-- Credit: @zainhash

/-!
# A weighted sieve for even-base square intervals

The lower bound is motivated by Michael Ross, A Pair-Credit Sieve Bound for
Primes and Rough Semiprimes Between P² and (P+2)², doi 10.5281/zenodo.24657317.
Here we change the weights, roughness threshold and interval. No analytic
estimate is assumed outside the two explicitly stated open hypotheses.

For the lower estimate one needs only counts of divisibility by individual
prime powers and by products of two distinct primes. Divide the logarithm
of each side of H1 by 14 to recover the additive weight. In the proof we
enlarge the credits to all pairs of positions in a prime-factor list.
A factor pair of product y earns at most C² y where C = n+1. The product
over all such y is x^(k-1) for k prime factors. This controls every k from
five through eight. Products of complementary pairs control k = 4. At k = 3
an eligible pair forces the remaining prime above n. At k = 2 we count
the larger primes by reciprocal intervals, except for a short band where
their product divides a binomial coefficient.
The product bounds imply 2^n < (n+1)^(128R), where R is the number of
primes among the rough odd integers in the interval. The finite test
uses packed offsets and the small-divisor idea from the earlier prefix.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/LegendreConjecture.legendre_conjecture.R1.H1.lean

namespace OMA.R_LegendreConjecture_legendre_conjecture_R2_H2_R1

open Finset



namespace SquareSieve

/- Each digit selects an odd offset. The first check guarantees that every
possible least prime divisor of a composite candidate meets the certificate.
The second verifies each selected number, using primality directly below
the cutoff. The witness and product are just integers, verified by the kernel. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma initial (k : ℕ) (hk : k < 1024) :
    let n := 2*k+2
    ∃ p ∈ Set.Ioo (n^2) ((n+1)^2), Nat.Prime p := by
  let C : ℕ := 19715709508360953114374661372140832573527668916105872794926333060297871449651734582409991668843441820266278378118728485148168052527337670919674223469012969178672977227072795398306263493830356381829963553984977106476223553289236874490965490814683907479774989742598973059492724655933525009014366770606113797909787756429946279379148422779873023509692425578789431844457340362331184484513003069790241825471100067435615791316203952602424495432459080705440658240652502007397553198195118594362221080000427604407098288753451636312836956904634164235592657407712347190431248214702715894315629036857892557110457128346323257946583100638693178044822811318079790804932655795200315297303921003642387711141261860563345607520337980150595956420269786329953669494070024182468864254588770792312987994835613679486548183532710482875782243678422568782859055176331229157823021755575280190
  let A : ℕ := 3716427933996305133855000672549646481911262043788517697448792854738019964717788521283103624803988064829293217990438029067934271863831857197029602441308428808615325686096935611180261215442868425964438698752327924884458984399241178255257409257279998206345899236263814255882515663408376459690681387078666735544931524583603615592659395519336825198336050963331585792186315444936284014323275590729430996326500903776304911634441207527184427272084835968772686364948443573627971541203280480359937242501501736351811232165051328538404194229301538355629668774402311623778417490401082907197928812155466524499342497802949854390875562657535796322853038962362717275953345228274150060345402113879200025780361955544310211172545083045421290860486579780676727514246820135807344863186040174189817685194261060538249779587616941232591625103968203612735284301546652360866136805524880322925403352872549184219256916854564937801442798190996248990071616065330140124218054824990536091246799571278091552490659855156997283657069718167097028735044832398961532876407024583708592136769880769759285111905534835120659270961076555340025306960172335679752417798959695502662279035529555515484181771227850902114197418939575445017755313940636568822615019540078017338432340099640005408768793593532843971202457082162521263771056470222832274899356437857592399137874101727498823387107049085962853421122685353273071507565726202511369777155061002346962750745172107983738396951920199575811522667559165990094174332147719286270731903088522335986970483926445196119413299158772570399864776688906933192547721247114533585299969991729337831600965805382683619285158373534316070826743953665994514400931555246439798165613648295419078809098719136162245247091313416439269987012093300566646740194259010347285590399666553375973030074447384973776537566992370438528864487172157537938988610790895448016816580067328
  have hC : ∀ j < 32, ∀ t < 64, Nat.gcd (64*j + t + 2) C ≠ 1 := by
    unfold C
    decide +kernel
  have hA : ∀ j < 16, ∀ t < 64,
      let i := 64*j + t
      let n := 2*i+2
      let p := n^2 + 1 + 2*((A >>> (6*i)) % 64)
      p < (n+1)^2 ∧ (if p ≤ 2048 then p.Prime else Nat.gcd p C = 1) := by
    unfold A C
    decide +kernel
  let n := 2*k+2
  let p := n^2 + 1 + 2*((A >>> (6*k)) % 64)
  have hp : p < (n+1)^2 ∧ (if p ≤ 2048 then p.Prime else Nat.gcd p C = 1) := by
    have hm := hA (k/64) (by omega) (k%64) (by omega)
    rw [show 64*(k/64)+k%64=k by omega] at hm
    exact hm
  have hlo : n^2 < p := by unfold p; omega
  refine ⟨p, ⟨hlo, hp.1⟩, ?_⟩
  by_cases h : p ≤ 2048
  · simpa only [if_pos h] using hp.2
  have hg : Nat.gcd p C = 1 := by simpa only [if_neg h] using hp.2
  by_contra hc
  have hfac := Nat.minFac_sq_le_self (by omega : 0 < p) hc
  have hle : p.minFac ≤ n := by
    by_contra! hgt
    exact hp.1.not_ge ((Nat.pow_le_pow_left hgt 2).trans hfac)
  have hn : n ≤ 2048 := by unfold n; omega
  have htwo := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  have hm := hC ((p.minFac-2)/64) (by omega) ((p.minFac-2)%64) (by omega)
  rw [show 64*((p.minFac-2)/64)+(p.minFac-2)%64+2 = p.minFac by omega] at hm
  apply hm
  exact Nat.eq_one_of_dvd_one (hg ▸ Nat.gcd_dvd_gcd_of_dvd_left C (Nat.minFac_dvd p))

end SquareSieve

namespace SquareSieve

/-- The binomial coefficient pays for all distinct prime cofactors in the short band. -/
lemma binomial_budget (n r : ℕ) (_hr : 1 ≤ r) (s : Finset ℕ)
    (hs : ∀ q ∈ s, Nat.Prime q ∧ n < q ∧ q ≤ n + n / r) :
    (∏ q ∈ s, q) ≤ (n + n / r).choose n := by
  apply Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_right _ _))
  refine Finset.prod_primes_dvd _ (fun q hq => (hs q hq).1.prime) ?_
  intro q hq
  obtain ⟨hp, h, h'⟩ := hs q hq
  exact hp.dvd_choose_add h (lt_of_le_of_lt (Nat.div_le_self n r) h) h'

lemma entropy_bound (n r c : ℕ) (hn : 0 < n) (hr : 1 ≤ r)
    (hc : (r+1)^(r+1) < c * r^r) :
    ((n + n / r).choose n) ^ r < c ^ n := by
  let m := n / r
  have h : r ^ n * (n + m).choose n ≤ (r+1)^(n+m) := by
    rw [add_pow]
    have ht := Finset.single_le_sum (f := fun i : ℕ =>
      r ^ i * 1 ^ (n + m - i) * ((n + m).choose i : ℕ))
      (fun i _ => Nat.zero_le _) (show n ∈ range (n + m + 1) by simp)
    simpa only [one_pow, mul_one, Nat.cast_id] using ht
  have hmr : m*r ≤ n := Nat.div_mul_le_self n r
  have hh : (r ^ n * (n + m).choose n)^r < (c * r^r)^n := by
    calc
      _ ≤ ((r+1)^(n+m))^r := Nat.pow_le_pow_left h _
      _ ≤ ((r+1)^(r+1))^n := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ < _ := Nat.pow_lt_pow_left hc hn.ne'
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n r, mul_comm (c ^ n)] at hh
  exact Nat.lt_of_mul_lt_mul_left hh

lemma same_cofactor (n p p' q : ℕ) (hp : Odd p) (hp' : Odd p') (hq : n < q)
    (hl : n^2 < p*q) (hu : p'*q < (n+1)^2) : p' ≤ p := by
  by_contra hc
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hp'
  have : (p + 2)*q ≤ p'*q := Nat.mul_le_mul_right q (by omega)
  nlinarith

/-- The smaller prime factors of distinct products with the larger factor just above
n have total logarithmic weight bounded by a short binomial coefficient. -/
lemma near_product (n r : ℕ) (hr : 1 ≤ r) (s : Finset ℕ)
    (hs : ∀ x ∈ s, n^2 < x ∧ x < (n+1)^2 ∧ Odd x.minFac ∧
      x.minFac ≤ n ∧ (x / x.minFac).Prime ∧ r * (n+2) < (r+1) * x.minFac) :
    (∏ x ∈ s, x.minFac) ≤ (n + n / r).choose n := by
  let f := fun x : ℕ => x / x.minFac
  have he (x : ℕ) : x.minFac * f x = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hq (x : ℕ) (hx : x ∈ s) : (f x).Prime ∧ n < f x ∧ f x ≤ n + n / r := by
    obtain ⟨hl, hu, _, hp, hprime, hbound⟩ := hs x hx
    have hgt : n < f x := by
      by_contra! h
      have := Nat.mul_le_mul hp h
      nlinarith [he x]
    refine ⟨hprime, hgt, ?_⟩
    have hsx : x ≤ n*(n+2) := by nlinarith
    have hi := Nat.mul_le_mul_right (f x) hbound.le
    rw [mul_assoc (r+1), he] at hi
    have hi' : (n+2)*(r*f x) ≤ (n+2)*((r+1)*n) := by
      calc
        _ = r*(n+2)*f x := by ring
        _ ≤ (r+1)*x := hi
        _ ≤ (r+1)*(n*(n+2)) := Nat.mul_le_mul_left _ hsx
        _ = _ := by ring
    have hj := Nat.le_of_mul_le_mul_left hi' (by omega)
    have hd : f x - n ≤ n / r := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < r)).2
      rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
      nlinarith
    omega
  have hinj : Set.InjOn f ↑s := by
    intro x hx y hy hxy
    have hl := (hs x hx).1
    have hu := (hs x hx).2.1
    have hl' := (hs y hy).1
    have hu' := (hs y hy).2.1
    have hx' := (hs x hx).2.2.1
    have hy' := (hs y hy).2.2.1
    have e : x.minFac = y.minFac := by
      apply Nat.le_antisymm
      · exact same_cofactor n _ _ (f x) hy' hx' (hq x hx).2.1
          (by rw [hxy, he]; exact hl') (by rw [he]; exact hu)
      · exact same_cofactor n _ _ (f x) hx' hy' (hq x hx).2.1
          (by rw [he]; exact hl) (by rw [hxy, he]; exact hu')
    calc
      x = x.minFac * f x := (he x).symm
      _ = y.minFac * f y := by rw [e, hxy]
      _ = y := he y
  calc
    _ ≤ ∏ x ∈ s, f x := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun x hx => (hs x hx).2.2.2.1.trans (hq x hx).2.1.le)
    _ = ∏ q ∈ s.image f, q := by rw [Finset.prod_image hinj]
    _ ≤ _ := binomial_budget n r hr _ (by
      intro q hmem
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hmem
      exact hq x hx)

end SquareSieve

namespace SquareSieve

lemma reciprocal_fiber {n p : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hs : ∀ x ∈ s, n^2 < x ∧ x < (n+1)^2 ∧ (x / x.minFac).Prime) :
    (s.filter fun x => x.minFac = p).card ≤
      Nat.primeCounting ((n^2 + 2*n) / p) - Nat.primeCounting (n^2 / p) := by
  let U := (n^2 + 2*n) / p
  let L := n^2 / p
  have hLU : L ≤ U := Nat.div_le_div_right (Nat.le_add_right _ _)
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    ← Finset.card_sdiff_of_subset (Nat.primesLE_mono hLU)]
  apply Finset.card_le_card_of_injOn (fun x : ℕ => x / p)
  · intro x hx
    obtain ⟨hxs, he⟩ := Finset.mem_filter.mp hx
    obtain ⟨hl, hu, hq⟩ := hs x hxs
    rw [he] at hq
    have hdiv := Nat.minFac_dvd x
    rw [he] at hdiv
    have hb : x ≤ n^2 + 2*n := by nlinarith
    have hlt : L < x/p := by
      apply (Nat.div_lt_iff_lt_mul hp.pos).2
      rwa [Nat.div_mul_cancel hdiv]
    rw [Finset.mem_coe, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    exact ⟨⟨Nat.div_le_div_right hb, hq⟩, fun h => hlt.not_ge h.1⟩
  · intro x hx y hy h
    have hdx := Nat.minFac_dvd x
    have hdy := Nat.minFac_dvd y
    rw [(Finset.mem_filter.mp hx).2] at hdx
    rw [(Finset.mem_filter.mp hy).2] at hdy
    change x / p = y / p at h
    rw [← Nat.div_mul_cancel hdx, h, Nat.div_mul_cancel hdy]

lemma reciprocal_product {n : ℕ} (s t : Finset ℕ)
    (ht : ∀ p ∈ t, Nat.Prime p)
    (hs : ∀ x ∈ s, n^2 < x ∧ x < (n+1)^2 ∧ (x / x.minFac).Prime)
    (hm : ∀ x ∈ s, x.minFac ∈ t) :
    (∏ x ∈ s, x.minFac) ≤
      ∏ p ∈ t, p ^ (Nat.primeCounting ((n^2 + 2*n) / p) - Nat.primeCounting (n^2 / p)) := by
  rw [← Finset.prod_fiberwise_of_maps_to' (g := Nat.minFac) hm (fun p : ℕ => p)]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  rw [Finset.prod_const]
  exact Nat.pow_le_pow_right (ht p hp).pos (reciprocal_fiber (ht p hp) s hs)

end SquareSieve

namespace SquareSieve

/-- The two estimates actually force more than n·log 2 / (128·log(n+1))
primes in the interval, even after reserving the whole short band. -/
lemma quota {n W B R : ℕ} (hn : 0 < n) (hW : 4^n ≤ W * (n+1)^R)
    (hB : 5^n * B ≤ 19^n)
    (hcov : W ≤ B * (n+n/128).choose n) :
    2^n < (n+1)^(128*R) := by
  let C := (n+n/128).choose n
  have hw : 20^n ≤ 19^n * C * (n+1)^R := by
    calc
      _ = (5*4)^n := rfl
      _ = 5^n * 4^n := mul_pow _ _ _
      _ ≤ 5^n * (W * (n+1)^R) := Nat.mul_le_mul_left _ hW
      _ ≤ 5^n * (B * C * (n+1)^R) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcov)
      _ = 5^n * B * C * (n+1)^R := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hB)
  have hs : C^128 ≤ 351^n :=
    (entropy_bound n 128 351 hn (by decide) (by decide +kernel)).le
  have hx : 19^128*351*2 < 20^128 := by decide +kernel
  by_contra! h
  have he : ((n+1)^R)^128 ≤ 2^n := by rw [← pow_mul, Nat.mul_comm R]; exact h
  have ha := Nat.pow_le_pow_left hw 128
  rw [mul_pow,mul_pow, ← pow_mul 19, ← pow_mul 20, Nat.mul_comm n 128, pow_mul 19,
    pow_mul 20] at ha
  have hb := ha.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) he)
  rw [← mul_pow, ← mul_pow] at hb
  exact (Nat.pow_lt_pow_left hx hn.ne').not_ge hb

lemma gap_cover {n : ℕ} (hn : 4 ≤ n)
    (s t : Finset ℕ)
    (hs : ∀ x ∈ s, n^2 < x ∧ x < (n+1)^2 ∧ Odd x ∧ (n+1)^3 < x.minFac^13 ∧
      (x / x.minFac).Prime)
    (ht : ∀ p ∈ t, Nat.Prime p)
    (ht' : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → (n+1)^3 < p^13 →
      129*p ≤ 128*(n+2) → p ∈ t) :
    (∏ x ∈ s, min x.minFac (n+1)) ≤
      (∏ p ∈ t, p ^ (Nat.primeCounting ((n^2 + 2*n) / p) - Nat.primeCounting (n^2 / p))) *
      (n + n/128).choose n := by
  have hd : ∀ x ∈ s, x.minFac.Prime ∧ Odd x.minFac ∧ x.minFac ≤ n ∧
      (x / x.minFac).Prime := by
    intro x hx
    obtain ⟨hl, hu, hodd, _, hh⟩ := hs x hx
    have hx1 : 1 < x := by nlinarith
    have hnp : ¬x.Prime := by
      intro hp
      rw [hp.minFac_eq, Nat.div_self hp.pos] at hh
      exact Nat.not_prime_one hh
    have hp := Nat.minFac_prime hx1.ne'
    have ho : Odd x.minFac := by
      apply hp.odd_of_ne_two
      intro htwo
      have h := Nat.minFac_dvd x
      rw [htwo] at h
      obtain ⟨k, hk⟩ := h
      obtain ⟨j, hj⟩ := hodd
      omega
    have ple : x.minFac ≤ n := by
      by_contra! hgt
      exact hu.not_ge ((Nat.pow_le_pow_left hgt 2).trans
        (Nat.minFac_sq_le_self (by omega) hnp))
    exact ⟨hp, ho, ple, hh⟩
  let f := fun x : ℕ => 129*x.minFac ≤ 128*(n+2)
  have hf : (∏ x ∈ s.filter f, x.minFac) ≤
      ∏ p ∈ t, p ^ (Nat.primeCounting ((n^2 + 2*n) / p) - Nat.primeCounting (n^2 / p)) := by
    refine reciprocal_product _ _ ht ?_ ?_
    · intro x hx
      have hx' := (mem_filter.mp hx).1
      exact ⟨(hs x hx').1, (hs x hx').2.1, (hd x hx').2.2.2⟩
    · intro x hx
      obtain ⟨hx', hf⟩ := mem_filter.mp hx
      obtain ⟨hp, ho, ple, _⟩ := hd x hx'
      exact ht' x.minFac hp ho ple (hs x hx').2.2.2.1 hf
  have hb : (∏ x ∈ s.filter (fun x => ¬ f x), x.minFac) ≤ (n + n/128).choose n := by
    apply near_product n 128 (by decide)
    intro x hx
    obtain ⟨hx', hf⟩ := mem_filter.mp hx
    obtain ⟨_, ho, ple, hq⟩ := hd x hx'
    exact ⟨(hs x hx').1, (hs x hx').2.1, ho, ple, hq, Nat.lt_of_not_ge hf⟩
  calc
    _ = ∏ x ∈ s, x.minFac := Finset.prod_congr rfl (fun x hx =>
      min_eq_left ((hd x hx).2.2.1.trans (Nat.le_succ n)))
    _ = _ := (Finset.prod_filter_mul_prod_filter_not s f Nat.minFac).symm
    _ ≤ _ := Nat.mul_le_mul hf hb

end SquareSieve

namespace SquareSieve

/-- Count pairs by positions, so repeated prime factors are counted with multiplicity. -/
lemma pairs_cons (a : ℕ) (l : List ℕ) :
    ((a :: l).sublistsLen 2).map List.prod =
      (l.sublistsLen 2).map List.prod ++ (l.reverse.map (fun b => a*b)) := by
  rw [List.sublistsLen_succ_cons, List.sublistsLen_one]
  simp [List.map_map, Function.comp_def]

lemma scale_prod (a : ℕ) (l : List ℕ) :
    (l.map (fun b => a*b)).prod = a^l.length * l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ, List.prod_cons]
    ring

lemma pairs_prod (l : List ℕ) :
    ((l.sublistsLen 2).map List.prod).prod * l.prod = l.prod ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [pairs_cons, List.prod_append, scale_prod, List.length_reverse, List.prod_reverse,
      List.prod_cons, List.length_cons, pow_succ, mul_pow]
    rw [← ih]
    ring

lemma map_bound (c : ℕ → ℕ) (l : List ℕ) (a : ℕ)
    (hc : ∀ y, 0 < y → c y ≤ a*y) (hl : 0 < l.prod) :
    (l.map c).prod ≤ a^l.length*l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.prod_cons] at hl
    have hp : 0 < p := Nat.pos_of_mul_pos_right hl
    have htail : 0 < l.prod := Nat.pos_of_mul_pos_left hl
    rw [List.map_cons, List.prod_cons, List.length_cons, List.prod_cons, pow_succ]
    exact (Nat.mul_le_mul (hc p hp) (ih htail)).trans_eq (by ring)

lemma clipped_le (k : ℕ) (l : List ℕ) : (l.map (fun p => min p k)).prod ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.map_cons, List.prod_cons, List.prod_cons]
      exact Nat.mul_le_mul (min_le_left _ _) ih

lemma rough_size {C : ℕ} (hC : 0 < C) (l : List ℕ)
    (h : ∀ p ∈ l, C^3 ≤ p^13) (hl : l.prod < C^2) : l.length ≤ 8 := by
  have hp : C^(3*l.length) ≤ l.prod^13 := by
    clear hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons, Nat.mul_succ, pow_add, List.prod_cons, mul_pow, Nat.mul_comm (a^13)]
      exact Nat.mul_le_mul (ih (fun p he => h p (by simp [he]))) (h a (by simp))
  have hh := hp.trans_lt (Nat.pow_lt_pow_left hl (by decide : (13:ℕ) ≠ 0))
  rw [← pow_mul] at hh
  by_contra! he
  exact hh.not_ge (Nat.pow_le_pow_right hC (by omega))

lemma large_capacity (k : ℕ) (hl : 5 ≤ k) (hu : k ≤ 8) :
    14+2*(k.choose 2)+2*(k-1)+28 ≤ 14*k := by
  have h : ∀ j ≤ 8, 5 ≤ j → 14+2*(j.choose 2)+2*(j-1)+28 ≤ 14*j := by decide
  exact h k hu hl

/-- At five through eight factors, each prime factor occurs exactly k-1
times in the product of all pair products. -/
lemma many_credits {C : ℕ} (hC : 0 < C) (c : ℕ → ℕ)
    (hc : ∀ y, 0 < y → c y ≤ C^2*y)
    (l : List ℕ) (hl : 5 ≤ l.length) (hu : l.length ≤ 8)
    (hp : 0 < l.prod) (hx : l.prod < C^2) :
    C^14 * (((l.sublistsLen 2).map List.prod).map c).prod *
      (l.map (fun p => min p C)).prod ^ 14 ≤ C^(14*l.length) := by
  let t := (l.sublistsLen 2).map List.prod
  have ht : t.prod * l.prod = l.prod^l.length := pairs_prod l
  have htpos : 0 < t.prod := Nat.pos_of_mul_pos_right (by rw [ht]; positivity : 0 < t.prod*l.prod)
  have htp : t.prod ≤ (C^2)^(l.length-1) := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [ht]
    have he : l.prod^l.length = l.prod^(l.length-1) * l.prod := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [he]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx.le _)
  have hb := (map_bound c t (C^2) hc htpos).trans (Nat.mul_le_mul_left _ htp)
  have he : t.length = l.length.choose 2 := by simp [t]
  rw [he] at hb
  have hd := Nat.pow_le_pow_left ((clipped_le C l).trans hx.le) 14
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left (C^14) hb) hd).trans ?_
  simp only [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right hC
  have := large_capacity l.length hl hu
  omega

end SquareSieve

namespace SquareSieve

lemma complementary (n : ℕ) (c : ℕ → ℕ)
    (hc : ∀ y, c y ≤ (n+1)^3) (hoff : ∀ y, n < y → c y = 1)
    {u v : ℕ} (hx : n^2 < u*v) : c u * c v ≤ (n+1)^3 := by
  by_cases hu : n < u
  · rw [hoff u hu, one_mul]
    exact hc _
  have hv : n < v := by
    by_contra! h
    rw [sq] at hx
    exact hx.not_ge (Nat.mul_le_mul (Nat.le_of_not_gt hu) h)
  rw [hoff v hv, mul_one]
  exact hc _

lemma four_credits (n : ℕ) (c : ℕ → ℕ)
    (hc : ∀ y, c y ≤ (n+1)^3) (hoff : ∀ y, n < y → c y = 1)
    (l : List ℕ) (hlen : l.length = 4)
    (hl : n^2 < l.prod) (hu : l.prod < (n+1)^2) :
    (n+1)^14 * (((l.sublistsLen 2).map List.prod).map c).prod *
      (l.map (fun p => min p (n+1))).prod ^ 14 ≤ (n+1)^(14*l.length) := by
  have hp : (((l.sublistsLen 2).map List.prod).map c).prod ≤ ((n+1)^3)^3 := by
    obtain ⟨a, b, d, e, rfl⟩ : ∃ a b d e, l = [a,b,d,e] := by
      match l with
      | [a,b,d,e] => exact ⟨a,b,d,e,rfl⟩
      | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hlen
    simp only [List.prod_cons, List.prod_nil, mul_one] at hl
    have h₁ := complementary n c hc hoff (u := a*b) (v := d*e) (by simpa [mul_assoc] using hl)
    have h₂ := complementary n c hc hoff (u := a*d) (v := b*e) (by
      rw [show a*d*(b*e) = a*(b*(d*e)) by ring]; exact hl)
    have h₃ := complementary n c hc hoff (u := a*e) (v := b*d) (by
      rw [show a*e*(b*d) = a*(b*(d*e)) by ring]; exact hl)
    simp
    convert Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃ using 1 <;> ring
  have hd := Nat.pow_le_pow_left ((clipped_le (n+1) l).trans hu.le) 14
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hd).trans ?_
  rw [hlen]
  simp only [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)

set_option maxHeartbeats 900000 in
lemma three_bound (n : ℕ) (c : ℕ → ℕ)
    (hoff : ∀ y, n < y → c y = 1)
    (hcap : ∀ y, y ≤ n → c y * y^14 ≤ (n+1)^14)
    {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hx : n^2 < a*b*d) (hab : a*b ≤ n) :
    c (a*b) * c (a*d) * c (b*d) * (min a (n+1)*min b (n+1)*min d (n+1))^14 ≤
      ((n+1)^2)^14 := by
  have hd : n < d := by
    by_contra! h
    rw [sq] at hx
    exact hx.not_ge (Nat.mul_le_mul hab h)
  rw [hoff _ (hd.trans_le (Nat.le_mul_of_pos_left d ha)),
      hoff _ (hd.trans_le (Nat.le_mul_of_pos_left d hb)), mul_one, mul_one]
  have he : min a (n+1) * min b (n+1) * min d (n+1) ≤ a*b*(n+1) :=
    Nat.mul_le_mul (Nat.mul_le_mul (min_le_left _ _) (min_le_left _ _)) (min_le_right _ _)
  refine (Nat.mul_le_mul_left (c (a*b)) (Nat.pow_le_pow_left he 14)).trans ?_
  rw [mul_pow, ← mul_assoc, sq (n+1), mul_pow (n+1) (n+1)]
  exact Nat.mul_le_mul_right ((n+1)^14) (hcap _ hab)

end SquareSieve

namespace SquareSieve

set_option maxHeartbeats 900000 in
lemma three_credits (n : ℕ) (c : ℕ → ℕ)
    (hoff : ∀ y, n < y → c y = 1)
    (hcap : ∀ y, y ≤ n → c y * y^14 ≤ (n+1)^14)
    (l : List ℕ) (hlen : l.length = 3)
    (hl : n^2 < l.prod) (hu : l.prod < (n+1)^2) :
    (n+1)^14 * (((l.sublistsLen 2).map List.prod).map c).prod *
      (l.map (fun p => min p (n+1))).prod ^ 14 ≤ (n+1)^(14*l.length) := by
  rw [mul_assoc, hlen, show 14 * 3 = 14 + 2*14 by rfl, pow_add, pow_mul]
  apply Nat.mul_le_mul_left
  obtain ⟨a,b,d,rfl⟩ : ∃ a b d, l = [a,b,d] := by
    match l with
    | [a,b,d] => exact ⟨a,b,d,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at hlen
  have hm := clipped_le (n+1) [a,b,d]
  simp only [List.prod_cons, List.prod_nil, List.map_cons, List.map_nil, mul_one] at hl hu hm
  have ha : 0 < a := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hl)
  have hbd : 0 < b*d := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hl)
  have hb : 0 < b := Nat.pos_of_mul_pos_right hbd
  have hd : 0 < d := Nat.pos_of_mul_pos_left hbd
  simp
  by_cases h : a*b ≤ n
  · have hh := three_bound n c hoff hcap ha hb (d := d) (by simpa [mul_assoc] using hl) h
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hh
  by_cases h' : a*d ≤ n
  · have hh := three_bound n c hoff hcap ha hd (d := b)
      (by rw [show a*d*b = a*(b*d) by ring]; exact hl) h'
    rw [mul_comm d b] at hh
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hh
  by_cases h'' : b*d ≤ n
  · have hh := three_bound n c hoff hcap hb hd (d := a)
      (by rw [mul_comm (b*d)]; exact hl) h''
    rw [mul_comm b a, mul_comm d a] at hh
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hh
  rw [hoff _ (Nat.lt_of_not_ge h), hoff _ (Nat.lt_of_not_ge h'), hoff _ (Nat.lt_of_not_ge h'')]
  simp only [one_mul]
  exact Nat.pow_le_pow_left (hm.trans hu.le) _

end SquareSieve

namespace SquareSieve

lemma cofactor_list {x : ℕ} (hx : 1 < x) :
    x.primeFactorsList =
      x.minFac :: (x / x.minFac).primeFactorsList := by
  obtain ⟨m, hm⟩ : ∃ m, x = m+2 := ⟨x-2, by omega⟩
  rw [hm, Nat.primeFactorsList_add_two]

lemma cofactor_two {x : ℕ} (hx : 1 < x) (h : ¬ x.Prime)
    (hh : ¬(x / x.minFac).Prime) : 3 ≤ x.primeFactorsList.length := by
  let q := x / x.minFac
  have hq : 1 < q := (Nat.minFac_prime hx.ne').two_le.trans (Nat.minFac_le_div (by omega) h)
  have hq' : 1 < q / q.minFac :=
    (Nat.minFac_prime hq.ne').two_le.trans (Nat.minFac_le_div (by omega) hh)
  have he := (Nat.primeFactorsList_ne_nil _).mpr hq'
  rw [cofactor_list hx, cofactor_list hq, List.length_cons, List.length_cons]
  have hh' := List.length_pos_of_ne_nil he
  exact Nat.succ_le_succ (Nat.succ_le_succ hh')

set_option maxHeartbeats 800000 in
lemma projection (n : ℕ) (hn : 2 ≤ n) (c : ℕ → ℕ)
    (hc : ∀ y, c y ≤ (n+1)^3)
    (hoff : ∀ y, n < y → c y = 1)
    (hcap : ∀ y, y ≤ n → c y * y^14 ≤ (n+1)^14)
    (hlin : ∀ y, 0 < y → c y ≤ (n+1)^2*y)
    (x : ℕ) (hl : n^2 < x) (hu : x < (n+1)^2) (hrough : (n+1)^3 < x.minFac^13)
    (hm : ¬x.Prime) :
    let l := x.primeFactorsList
    (n+1)^14 * (((l.sublistsLen 2).map List.prod).map c).prod *
      (l.map (fun p => min p (n+1))).prod ^ 14 ≤
      (if (x / x.minFac).Prime then min x.minFac (n+1) else 1)^14 *
        (n+1)^(14*l.length) := by
  have hx : 1 < x := by nlinarith
  have he := Nat.prod_primeFactorsList (by omega : x ≠ 0)
  dsimp only
  by_cases hq : (x / x.minFac).Prime
  · rw [if_pos hq, cofactor_list hx, Nat.primeFactorsList_prime hq]
    have hlarge : n < x := by nlinarith
    have hc1 := hoff x hlarge
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have hpair : ((([x.minFac,x / x.minFac].sublistsLen 2).map List.prod).map c).prod = 1 := by
      simpa [Nat.mul_div_cancel' (Nat.minFac_dvd x)] using hc1
    rw [hpair, mul_one, mul_pow]
    have hm' := Nat.pow_le_pow_left (min_le_right (x / x.minFac) (n+1)) 14
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm')).trans_eq ?_
    rw [show 14*(0+1+1) = 14+14 by rfl, pow_add]
    exact mul_left_comm _ _ _
  rw [if_neg hq, one_pow, one_mul]
  have hlen := cofactor_two hx hm hq
  have hmax : x.primeFactorsList.length ≤ 8 := by
    refine rough_size (by omega : 0 < n+1) _ ?_ (by rwa [he])
    intro p hp
    exact hrough.le.trans (Nat.pow_le_pow_left
      (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
        (Nat.dvd_of_mem_primeFactorsList hp)) _)
  have hl' : n^2 < x.primeFactorsList.prod := by rwa [he]
  have hu' : x.primeFactorsList.prod < (n+1)^2 := by rwa [he]
  rcases Nat.eq_or_lt_of_le hlen with h3 | h4
  · exact three_credits n c hoff hcap _ h3.symm hl' hu'
  rcases Nat.eq_or_lt_of_le h4 with h4 | h5
  · exact four_credits n c hc hoff _ h4.symm hl' hu'
  exact many_credits (by omega) c hlin _ h5 hmax (by omega) hu'

end SquareSieve

namespace SquareSieve

/-- Two distinct prime divisors determine a product in the pair list. -/
lemma pair_mem {p q : ℕ} (hpq : p ≠ q) (l : List ℕ) (hp : p ∈ l) (hq : q ∈ l) :
    p*q ∈ (l.sublistsLen 2).map List.prod := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    rw [pairs_cons, List.mem_append]
    rcases List.mem_cons.mp hp with ha | ht
    · subst a
      have hq' : q ∈ l := (List.mem_cons.mp hq).resolve_left (Ne.symm hpq)
      exact Or.inr (List.mem_map.mpr ⟨q,List.mem_reverse.mpr hq',rfl⟩)
    · rcases List.mem_cons.mp hq with ha | hu
      · subst a
        exact Or.inr (List.mem_map.mpr ⟨p,List.mem_reverse.mpr ht,Nat.mul_comm q p⟩)
      · exact Or.inl (ih ht hu)

lemma label_prod (c : ℕ → ℕ) (hc : ∀ y, 1 ≤ c y) (l : List ℕ)
    (s : Finset ℕ) (hs : ∀ y ∈ s, y ∈ l) :
    (∏ y ∈ s, c y) ≤ (l.map c).prod := by
  induction l generalizing s with
  | nil =>
    have h : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun y hy => List.not_mem_nil (hs y hy))
    simp [h]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    have ht := ih (s.erase a) (by
      intro y hy
      obtain ⟨hne,hys⟩ := mem_erase.mp hy
      exact (List.mem_cons.mp (hs y hys)).resolve_left hne)
    by_cases ha : a ∈ s
    · exact (le_of_eq (Finset.mul_prod_erase s c ha).symm).trans (Nat.mul_le_mul_left _ ht)
    · rw [Finset.erase_eq_of_notMem ha] at ht
      exact ht.trans (Nat.le_mul_of_pos_left _ (hc a))

lemma distinct_credits {x : ℕ} (hx : 0 < x) (c : ℕ → ℕ) (hc : ∀ y, 1 ≤ c y)
    (Y : Finset ℕ) (hY : ∀ y ∈ Y, ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p*q = y) :
    (∏ y ∈ Y, if y ∣ x then c y else 1) ≤
      (((x.primeFactorsList.sublistsLen 2).map List.prod).map c).prod := by
  rw [← Finset.prod_filter]
  apply label_prod c hc
  intro y hy
  obtain ⟨hy',hd⟩ := mem_filter.mp hy
  obtain ⟨p,q,hp,hq,hlt,rfl⟩ := hY y hy'
  exact pair_mem hlt.ne _ ((Nat.mem_primeFactorsList_iff_dvd hx.ne' hp).mpr
    ((dvd_mul_right p q).trans hd)) ((Nat.mem_primeFactorsList_iff_dvd hx.ne' hq).mpr
      ((dvd_mul_left q p).trans hd))

end SquareSieve

namespace SquareSieve

lemma counts_cons (t : Finset ℕ) (f : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    (∏ p ∈ t, f p ^ (a::l).count p) =
      (∏ p ∈ t, f p ^ l.count p) * (if a ∈ t then f a else 1) := by
  simp only [List.count_cons, beq_iff_eq, pow_add, Finset.prod_mul_distrib]
  congr 1
  simp

/-- The factors above n cancel. All remaining single penalties depend only
on the total exponents of primes at most n. -/
lemma counts_eq (n : ℕ) (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p) :
    (∏ p ∈ n.primesLE, p ^ l.count p) * (n+1)^l.length =
      (∏ p ∈ n.primesLE, (n+1)^l.count p) * (l.map (fun p => min p (n+1))).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hp := hl a (List.mem_cons_self ..)
    specialize ih (fun p h => hl p (List.mem_cons_of_mem _ h))
    rw [counts_cons n.primesLE (fun p => p) l a, counts_cons n.primesLE (fun _ => n+1) l a,
      List.length_cons, pow_succ, List.map_cons, List.prod_cons]
    simp only [Nat.mem_primesLE,hp,and_true]
    by_cases ha : a ≤ n
    · rw [if_pos ha,if_pos ha,min_eq_left (by omega : a ≤ n+1)]
      calc
        _ = (∏ p ∈ n.primesLE, p ^ l.count p) * (n+1)^l.length * (a*(n+1)) := by ring
        _ = _ := by rw [ih]; ring
    · rw [if_neg ha,if_neg ha,min_eq_right (by omega : n+1 ≤ a),mul_one,mul_one,← mul_assoc,ih]
      ring

lemma counted_powers (n x : ℕ) :
    (∏ p ∈ n.primesLE, p^(14*x.factorization p)) * (n+1)^(14*x.primeFactorsList.length) =
      (∏ p ∈ n.primesLE, (n+1)^(14*x.factorization p)) *
        (x.primeFactorsList.map (fun p => min p (n+1))).prod^14 := by
  have he := congrArg (fun z : ℕ => z^14) (counts_eq n x.primeFactorsList
    (fun _ h => Nat.prime_of_mem_primeFactorsList h))
  simp only [mul_pow, ← Finset.prod_pow, ← pow_mul, Nat.primeFactorsList_count_eq] at he
  simp only [Nat.mul_comm 14]
  exact he

end SquareSieve

namespace SquareSieve

lemma single_total (n : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) :
    (∏ p ∈ n.primesLE, f p ^ (14 * ∑ x ∈ s, x.factorization p)) =
      ∏ x ∈ s, ∏ p ∈ n.primesLE, f p ^ (14 * x.factorization p) := by
  rw [Finset.prod_comm (s := s)]
  simp only [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

lemma pair_total (s Y : Finset ℕ) (c : ℕ → ℕ) :
    (∏ y ∈ Y, c y ^ (s.filter (fun x => y ∣ x)).card) =
      ∏ x ∈ s, ∏ y ∈ Y, if y ∣ x then c y else 1 := by
  rw [Finset.prod_comm (s := s)]
  refine Finset.prod_congr rfl ?_
  intro y _
  rw [← Finset.prod_filter, Finset.prod_const]

lemma tally (n : ℕ) (s Y : Finset ℕ) (c : ℕ → ℕ) (hc : ∀ y, 1 ≤ c y)
    (hs : ∀ x ∈ s, 0 < x)
    (hY : ∀ y ∈ Y, ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p*q = y)
    (h :
      (4^n)^14 * (∏ p ∈ n.primesLE, (n+1)^(14 * ∑ x ∈ s, x.factorization p)) ≤
        (n+1)^(14*s.card) * (∏ p ∈ n.primesLE, p^(14 * ∑ x ∈ s, x.factorization p)) *
        (∏ y ∈ Y, c y ^ (s.filter (fun x => y ∣ x)).card)) :
    (4^n)^14 * (∏ x ∈ s, (n+1)^(14*x.primeFactorsList.length)) ≤
      ∏ x ∈ s, (n+1)^14 * (((x.primeFactorsList.sublistsLen 2).map List.prod).map c).prod *
        (x.primeFactorsList.map (fun p => min p (n+1))).prod^14 := by
  let b := fun x : ℕ => ∏ p ∈ n.primesLE, (n+1)^(14 * x.factorization p)
  let z := fun x : ℕ => ∏ p ∈ n.primesLE, p^(14 * x.factorization p)
  let j := fun x : ℕ => ∏ y ∈ Y, if y ∣ x then c y else 1
  let d := fun x : ℕ => (n+1)^(14*x.primeFactorsList.length)
  let W := fun x : ℕ => (n+1)^14 * (((x.primeFactorsList.sublistsLen 2).map List.prod).map c).prod *
    (x.primeFactorsList.map (fun p => min p (n+1))).prod^14
  rw [single_total n s (fun _ => n+1),single_total n s (fun p => p),pair_total,
    pow_mul (n+1) 14 s.card, ← Finset.prod_const, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib] at h
  have hb : 0 < ∏ x ∈ s, b x :=
    prod_pos fun _ _ => prod_pos fun _ _ => by positivity
  apply Nat.le_of_mul_le_mul_right _ hb
  change (4^n)^14 * (∏ x ∈ s, d x) * (∏ x ∈ s, b x) ≤ (∏ x ∈ s, W x) * ∏ x ∈ s, b x
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro x hx
  let D := (x.primeFactorsList.map (fun p => min p (n+1))).prod
  let J := (((x.primeFactorsList.sublistsLen 2).map List.prod).map c).prod
  have hiz : z x * d x = b x * D^14 := counted_powers n x
  have hij : j x ≤ J := distinct_credits (hs x hx) c hc Y hY
  change (n+1)^14 * z x * j x * d x ≤ (n+1)^14 * J * D^14 * b x
  calc
    _ = (n+1)^14 * j x * (z x * d x) := by ring
    _ ≤ (n+1)^14 * J * (b x * D^14) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hij) hiz.le
    _ = _ := by ring

end SquareSieve

namespace SquareSieve

set_option maxHeartbeats 1000000 in
lemma lift_weights (n : ℕ) (hn : 4 ≤ n)
    (s : Finset ℕ) (hs : ∀ x ∈ s, n^2 < x ∧ x < (n+1)^2 ∧ (n+1)^3 < x.minFac^13)
    (h : let c := fun y : ℕ =>
           if 0 < y ∧ y^7 ≤ n^6 then min ((n+1)^2*y) ((n+1)^14 / y^14) else 1
         (4^n)^14 * (∏ x ∈ s, (n+1)^(14*x.primeFactorsList.length)) ≤
           ∏ x ∈ s, (n+1)^14 * (((x.primeFactorsList.sublistsLen 2).map List.prod).map c).prod *
             (x.primeFactorsList.map (fun p => min p (n+1))).prod^14) :
    4^n ≤ (∏ x ∈ s.filter (fun x => (x / x.minFac).Prime), min x.minFac (n+1)) *
      (n+1)^(s.filter Nat.Prime).card := by
  let c := fun y : ℕ =>
    if 0 < y ∧ y^7 ≤ n^6 then min ((n+1)^2*y) ((n+1)^14 / y^14) else 1
  have ht : ∀ y : ℕ, n < y → ¬ y^7 ≤ n^6 := by
    intro y hy
    exact Nat.not_le_of_lt ((Nat.pow_le_pow_right (by omega : 0 < n)
      (by decide : 6 ≤ 7)).trans_lt (Nat.pow_lt_pow_left hy (by decide)))
  have hc : ∀ y, c y ≤ (n+1)^3 := by
    intro y
    unfold c
    split
    · rename_i hsel
      have hy : y ≤ n := by by_contra! hgt; exact ht _ hgt hsel.2
      rw [show (3:ℕ) = 2+1 by rfl, pow_succ]
      exact (min_le_left _ _).trans (Nat.mul_le_mul_left _ (by omega))
    · exact Nat.one_le_pow _ _ (by omega)
  have hoff : ∀ y, n < y → c y = 1 := by
    intro y hy
    exact if_neg (fun h => ht y hy h.2)
  have hcap : ∀ y, y ≤ n → c y*y^14 ≤ (n+1)^14 := by
    intro y hy
    unfold c
    split
    · exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
    · rw [one_mul]
      exact Nat.pow_le_pow_left (by omega) _
  have hlin : ∀ y, 0 < y → c y ≤ (n+1)^2*y := by
    intro y hy
    unfold c
    split
    · exact min_le_left _ _
    · exact Nat.succ_le_of_lt (by positivity)
  let f := fun x : ℕ => (n+1)^14 * (((x.primeFactorsList.sublistsLen 2).map List.prod).map c).prod *
    (x.primeFactorsList.map (fun p => min p (n+1))).prod^14
  let g := fun x : ℕ =>
    (if (x / x.minFac).Prime then min x.minFac (n+1) else 1) *
    (if x.Prime then n+1 else 1)
  let d := fun x : ℕ => (n+1)^(14*x.primeFactorsList.length)
  have hbound : (∏ x ∈ s, f x) ≤ ∏ x ∈ s, g x^14 * d x := by
    refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro x hx
    obtain ⟨hl, hu, hr⟩ := hs x hx
    by_cases hp : x.Prime
    · have hlarge : n+1 ≤ x := by nlinarith
      have hc' : x / x.minFac = 1 := by rw [hp.minFac_eq, Nat.div_self hp.pos]
      have hpair : ((([x].sublistsLen 2).map List.prod).map c).prod = 1 := by rfl
      simp only [f, g, d, Nat.primeFactorsList_prime hp, hpair, hc', Nat.not_prime_one,
        hp, if_false, if_true, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, min_eq_right hlarge, mul_one, one_mul, zero_add, le_refl]
    · unfold g
      rw [if_neg hp, mul_one]
      exact projection n (by omega) c hc hoff hcap hlin x hl hu hr hp
  have he : (∏ x ∈ s, g x^14*d x) = (∏ x ∈ s, g x)^14 * ∏ x ∈ s, d x := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow]
  have hpos : 0 < ∏ x ∈ s, d x := Finset.prod_pos (fun i _ => by unfold d; positivity)
  have hu : (4^n)^14 ≤ (∏ x ∈ s, g x)^14 :=
    Nat.le_of_mul_le_mul_right (h.trans (hbound.trans_eq he)) hpos
  have hfilter : (∏ x ∈ s, g x) =
      (∏ x ∈ s.filter (fun x => (x / x.minFac).Prime), min x.minFac (n+1)) *
      (n+1)^(s.filter Nat.Prime).card := by
    unfold g
    rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter, Finset.prod_const]
  rw [← hfilter]
  by_contra! hlt
  exact hu.not_gt (Nat.pow_lt_pow_left hlt (by decide))

end SquareSieve

namespace SquareSieve

/-- Convert the lower sieve on counts of multiples to a statement about
the primes and semiprimes in the sifted set. -/
lemma lower (n : ℕ) (hn : 4 ≤ n)
    (s : Finset ℕ) (hs : ∀ x ∈ s, n^2 < x ∧ x < (n+1)^2 ∧ (n+1)^3 < x.minFac^13)
    (h :
      let b := fun p => ∑ x ∈ s, x.factorization p
      let Y := ((n.primesLE ×ˢ n.primesLE).filter fun a =>
        a.1 < a.2 ∧ (a.1*a.2)^7 ≤ n^6).image fun a => a.1*a.2
      let c := fun y : ℕ => min ((n+1)^2*y) ((n+1)^14 / y^14)
      (4^n)^14 * (∏ p ∈ n.primesLE, (n+1)^(14*b p)) ≤
        (n+1)^(14*s.card) * (∏ p ∈ n.primesLE, p^(14*b p)) *
        (∏ y ∈ Y, c y ^ (s.filter (fun x => y ∣ x)).card)) :
    4^n ≤ (∏ x ∈ s.filter (fun x => (x / x.minFac).Prime), min x.minFac (n+1)) *
      (n+1)^(s.filter Nat.Prime).card := by
  let Y := ((n.primesLE ×ˢ n.primesLE).filter fun a =>
    a.1 < a.2 ∧ (a.1*a.2)^7 ≤ n^6).image fun a => a.1*a.2
  let c := fun y : ℕ =>
    if 0 < y ∧ y^7 ≤ n^6 then min ((n+1)^2*y) ((n+1)^14 / y^14) else 1
  have hc : ∀ y, 1 ≤ c y := by
    intro y
    unfold c
    split
    · rename_i hy
      have hy0 := hy.1
      have hy' : y ≤ n := by
        by_contra! hgt
        have hb := Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 6 ≤ 7)
        exact hy.2.not_gt (hb.trans_lt (Nat.pow_lt_pow_left hgt (by decide)))
      refine le_min (by exact Nat.succ_le_of_lt (by positivity)) ?_
      rw [Nat.le_div_iff_mul_le (by positivity), one_mul]
      exact Nat.pow_le_pow_left (by omega) _
    · exact le_rfl
  have hY : ∀ y ∈ Y, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p*q = y := by
    intro y hy
    obtain ⟨⟨p,q⟩,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨hb,hpq,_⟩ := mem_filter.mp ha
    obtain ⟨hp,hq⟩ := mem_product.mp hb
    exact ⟨p,q,(Nat.mem_primesLE.mp hp).2,(Nat.mem_primesLE.mp hq).2,hpq,rfl⟩
  refine lift_weights n hn s hs (tally n s Y c hc
    (fun x hx => Nat.zero_lt_of_lt (hs x hx).1) hY ?_)
  refine le_trans h (le_of_eq ?_)
  refine congrArg₂ Nat.mul rfl ?_
  refine Finset.prod_congr rfl ?_
  intro y hy
  obtain ⟨p,q,hp,hq,_,heq⟩ := hY y hy
  have hy0 : 0 < y := heq ▸ Nat.mul_pos hp.pos hq.pos
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  unfold c
  rw [if_pos ⟨hy0,(mem_filter.mp ha).2.2⟩]

end SquareSieve

open Finset

/-- Lower sieve on the sifted set s. The quantity b counts a prime's total
multiplicity across all rows. Each product of two distinct small primes
receives one credit for every row divisible by it. -/
def H1 : Prop :=
  ∀ n : ℕ, 2048 < n → Even n →
    let s := (Ioo (n^2) ((n+1)^2)).filter fun x => Odd x ∧ (n+1)^3 < x.minFac^13
    let b := fun p => ∑ x ∈ s, x.factorization p
    let Y := ((n.primesLE ×ˢ n.primesLE).filter fun a =>
      a.1 < a.2 ∧ (a.1*a.2)^7 ≤ n^6).image fun a => a.1*a.2
    let c := fun y : ℕ => min ((n+1)^2*y) ((n+1)^14 / y^14)
    (4^n)^14 * (∏ p ∈ n.primesLE, (n+1)^(14*b p)) ≤
      (n+1)^(14*s.card) * (∏ p ∈ n.primesLE, p^(14*b p)) *
      (∏ y ∈ Y, c y ^ (s.filter (fun x => y ∣ x)).card)

/-- Upper bound on a weighted average of prime counts in reciprocal
intervals. The cofactor arguments are all strictly below the lower square.
The near-diagonal region is omitted and bounded in the proof. -/
def H2 : Prop :=
  ∀ n : ℕ, 2048 < n → Even n →
    let t := (range (n+1)).filter fun p =>
      p.Prime ∧ Odd p ∧ (n+1)^3 < p^13 ∧ 129*p ≤ 128*(n+2)
    5^n * (∏ p ∈ t, p ^ (Nat.primeCounting ((n^2 + 2*n) / p) -
      Nat.primeCounting (n^2 / p))) ≤ 19^n

/-- Quantitative consequence of the estimates, stated without logarithms. -/
lemma population (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 2048 < n) (he : Even n) :
    let s := (Ioo (n^2) ((n+1)^2)).filter fun x => Odd x ∧ (n+1)^3 < x.minFac^13
    2^n < (n+1)^(128*(s.filter Nat.Prime).card) := by
  let s := (Ioo (n^2) ((n+1)^2)).filter fun x => Odd x ∧ (n+1)^3 < x.minFac^13
  let t := (range (n+1)).filter fun p =>
    p.Prime ∧ Odd p ∧ (n+1)^3 < p^13 ∧ 129*p ≤ 128*(n+2)
  have hs : ∀ x ∈ s, n^2 < x ∧ x < (n+1)^2 ∧ (n+1)^3 < x.minFac^13 := by
    intro x hx
    obtain ⟨hi, _, hr⟩ := mem_filter.mp hx
    exact ⟨(mem_Ioo.mp hi).1, (mem_Ioo.mp hi).2, hr⟩
  have hlow := SquareSieve.lower n (by omega) s hs (h₁ n hn he)
  refine SquareSieve.quota (by omega : 0 < n) hlow (h₂ n hn he) ?_
  apply SquareSieve.gap_cover (by omega) _ t
  · intro x hx
    obtain ⟨hx', hq⟩ := mem_filter.mp hx
    obtain ⟨hl, hu, hr⟩ := hs x hx'
    exact ⟨hl, hu, (mem_filter.mp hx').2.1, hr, hq⟩
  · intro p hp
    exact (mem_filter.mp hp).2.1
  · intro p hp ho hle hr hb
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp, ho, hr, hb⟩

theorem main : H1 → H2 → OMA.R_LegendreConjecture_legendre_conjecture_R2.H2 := by
  intro h₁ h₂ k
  let n := 2*k+2
  apply (OMA.R_LegendreConjecture_legendre_conjecture_R2.interval_correct n).mpr
  by_cases hk : k < 1024
  · exact SquareSieve.initial k hk
  have hn : 2048 < n := by unfold n; omega
  have he : Even n := ⟨k+1, by unfold n; omega⟩
  let s := (Ioo (n^2) ((n+1)^2)).filter fun x => Odd x ∧ (n+1)^3 < x.minFac^13
  have hh : 2^n < (n+1)^(128*(s.filter Nat.Prime).card) := population h₁ h₂ n hn he
  have hpos : 0 < (s.filter Nat.Prime).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero, pow_zero] at hh
    exact hh.not_ge (Nat.one_le_pow _ _ (by decide))
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hpos
  obtain ⟨hp',hp''⟩ := mem_filter.mp hp
  exact ⟨p, mem_Ioo.mp (mem_filter.mp hp').1, hp''⟩

end OMA.R_LegendreConjecture_legendre_conjecture_R2_H2_R1
