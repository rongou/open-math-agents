import OMAReductions.R_Erdos396_erdos_396_R11_H2_R2_H1_R1_H1_R1

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
-- Target from @bennybuoy's reduction #104467.
-- Reuse our integer decoding proof from #268996 for the large square factors.
-- The surrounding moment method also appears in @Pixelstorm44's reduction
-- Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R4.

namespace SquareSlots
open Finset

/-- Recover both the square base and its positive cofactor from one slot. -/
def decode (N u : ℕ) : ℕ :=
  (N / u + 1)^2 * (u - N / (N / u + 1))

/-- The slot u lies strictly above sqrt N and determines q by N / u + 1.
The intervals belonging to different bases are therefore disjoint. -/
lemma pack {N K q k : ℕ} (hK : 0 < K) (hq : K < q) (hk : 0 < k)
    (hN : q^2 * k ≤ N) :
    ∃ u ∈ Ioc N.sqrt ((N-1)/K), decode N u = q^2 * k := by
  let u := N / q + k
  have pos : 0 < q := by omega
  have hdiv : q*k ≤ N/q := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rwa [show q*k*q = q^2*k by ring]
  have low : q < u := by
    have := Nat.le_mul_of_pos_right q hk
    unfold u
    omega
  have hi : N < q*u :=
    (Nat.lt_mul_div_succ N pos).trans_le (Nat.mul_le_mul_left q (by unfold u; omega))
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have small : (q-1)*u < N := by
    have eq : q*u = q*(N/q) + q*k := by rw [show u = N/q+k from rfl, mul_add]
    have := Nat.mul_div_le N q
    rw [Nat.sub_mul, one_mul]
    unfold u at *
    omega
  have upper : u ≤ (N-1)/K := by
    apply (Nat.le_div_iff_mul_le hK).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right u (show K ≤ q-1 by omega)).trans (by omega)
  have get : N / u + 1 = q := by
    have eq := Nat.div_eq_of_lt_le small.le (by rwa [Nat.sub_add_cancel pos])
    omega
  refine ⟨u,mem_Ioc.mpr ⟨Nat.sqrt_lt.mpr (hi.trans_le (Nat.mul_le_mul_right u low.le)),upper⟩,?_⟩
  rw [decode, get, show u = N/q + k from rfl, Nat.add_sub_cancel_left]

end SquareSlots

-- SPDX-License-Identifier: Apache-2.0
-- A quantitative version of the fixed-prime estimates in the Erdős 396 tree.
-- See @futurum-dev (#90260) and @kumagi's R12 (#81001) for density
-- estimates, @RGerhardt-Pressmind (#91016) for repeated prime factors,
-- and @davidiach (#90269) for geometric_tail and dyadic_tail.
-- https://github.com/lefttosolve2/open-math-agents/pull/90269
-- The improvement here comes from counting after removing p or p² and
-- choosing the digit depth separately for each prime.
-- Count digits in the upper half of the alphabet. A factor of 1/2 for
-- each such digit reduces the total weight by at least 1/6 per position.

namespace SquareDigits
open Finset

private def hits (p d n : ℕ) : ℕ :=
  ((range d).filter fun j => p ≤ 2 * (n / p^j % p)).card

-- Each upper-half digit gives a distinct carry when doubling n.
private lemma hits_le (p d n : ℕ) (hp : p.Prime) :
    hits p d n ≤ n.centralBinom.factorization p := by
  unfold Nat.centralBinom hits
  rw [Nat.factorization_choose hp (by omega)
    (b := Nat.log p (2*n) + d + 1) (by omega),
    show 2*n-n = n by omega]
  apply card_le_card_of_injOn (fun j => j+1)
  · intro j hj
    obtain ⟨hj, h⟩ := mem_filter.mp hj
    have := mem_range.mp hj
    dsimp only
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [pow_succ]
    rw [← Nat.mod_mul_right_div_self] at h
    calc
      _ ≤ p^j * (2 * (n % (p^j*p) / p^j)) := Nat.mul_le_mul_left _ h
      _ = 2 * (p^j * (n % (p^j*p) / p^j)) := by ring
      _ ≤ _ := by
        rw [two_mul]
        exact Nat.add_le_add (Nat.mul_div_le ..) (Nat.mul_div_le ..)
  · intro a _ b _ hab
    exact Nat.add_right_cancel hab

private lemma hits_succ (p d n : ℕ) :
    hits p (d+1) n = hits p d (n/p) + if p ≤ 2*(n%p) then 1 else 0 := by
  unfold hits
  rw [card_filter, card_filter, sum_range_succ']
  simp only [pow_succ', Nat.div_div_eq_div_mul, pow_zero, Nat.div_one]

private def few (p d t N : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun n => hits p d n < t)

-- Read the units digit first. A digit below a leaves the allowance t+1
-- unchanged. A digit at or above a consumes one unit.
private lemma few_succ (p d t N : ℕ) (hp : 2 ≤ p) :
    let a := (p+1)/2
    (few p (d+1) (t+1) N).card ≤
      a * (few p d (t+1) (N/p)).card + (p-a) * (few p d t (N/p)).card := by
  intro a
  let pair := fun x : ℕ × ℕ => x.1 + p*x.2
  let L := range a ×ˢ few p d (t+1) (N/p)
  let H := Ico a p ×ˢ few p d t (N/p)
  have sub : few p (d+1) (t+1) N ⊆ (L ∪ H).image pair := by
    intro n hn
    obtain ⟨hn, h⟩ := mem_filter.mp hn
    have hle := Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp hn)) (c := p)
    have hmem := mem_range.mpr (Nat.lt_succ_of_le hle)
    rw [hits_succ] at h
    refine mem_image.mpr ⟨(n%p, n/p), mem_union.mpr ?_, Nat.mod_add_div n p⟩
    split at h
    · have hmod := Nat.mod_lt n (show 0 < p by omega)
      exact Or.inr (mem_product.mpr ⟨mem_Ico.mpr ⟨by unfold a; omega, hmod⟩,
        mem_filter.mpr ⟨hmem, by dsimp only; omega⟩⟩)
    · exact Or.inl (mem_product.mpr ⟨mem_range.mpr (by unfold a; omega),
        mem_filter.mpr ⟨hmem, by dsimp only; omega⟩⟩)
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simpa only [L, H, card_product, card_range, Nat.card_Ico] using card_union_le L H

-- Integer form of the exponential moment bound. The factor 5/6 holds
-- also at p=3, where only one of the three digits forces a carry.
private lemma count_few (p d t N : ℕ) (hp : 2 ≤ p) :
    6^d * (few p d t N).card ≤ 2^t * (5*p)^d * (N / p^d + 1) := by
  induction d generalizing t N with
  | zero =>
    simp only [pow_zero, one_mul, Nat.div_one, mul_one]
    exact ((card_filter_le _ _).trans_eq (card_range _)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  | succ d ih =>
    cases t with
    | zero => simp [few]
    | succ t =>
      let a := (p+1)/2
      have hratio : 6*a*2 + 6*(p-a) ≤ 2*(5*p) := by
        unfold a
        omega
      calc
        _ ≤ 6^(d+1) * (a * (few p d (t+1) (N/p)).card +
            (p-a) * (few p d t (N/p)).card) :=
              Nat.mul_le_mul_left _ (few_succ p d t N hp)
        _ = 6*a * (6^d * (few p d (t+1) (N/p)).card) +
            6*(p-a) * (6^d * (few p d t (N/p)).card) := by rw [pow_succ]; ring
        _ ≤ 6*a * (2^(t+1)*(5*p)^d*(N/p/p^d+1)) +
            6*(p-a) * (2^t*(5*p)^d*(N/p/p^d+1)) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ (ih _ _)) (Nat.mul_le_mul_left _ (ih _ _))
        _ = (6*a*2 + 6*(p-a)) * (2^t*(5*p)^d*(N/p/p^d+1)) := by rw [pow_succ]; ring
        _ ≤ 2*(5*p) * (2^t*(5*p)^d*(N/p/p^d+1)) := Nat.mul_le_mul_right _ hratio
        _ = _ := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ', pow_succ 2, pow_succ (5*p)]
          ring

-- d=4(w+t) positions suffice to make fewer than t hits cost
-- a proportion at most 2/2^w. Indeed 2·5^4 ≤ 6^4.
private lemma few_cost (p w t N : ℕ) (hp : p.Prime)
    (hN : p^(4*(w+t)) ≤ N) :
    2^w * (few p (4*(w+t)) t N).card ≤ 2*N := by
  let d := 4*(w+t)
  have he : 2^(w+t) * 5^d ≤ 6^d := by
    simpa only [d, pow_mul, mul_pow] using
      (Nat.pow_le_pow_left (by decide : 2*5^4 ≤ 6^4) (w+t))
  have hbox : p^d*(N/p^d+1) ≤ 2*N := by
    rw [mul_add, mul_one]
    change p^d ≤ N at hN
    have := Nat.mul_div_le N (p^d)
    omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 6^d)
  calc
    _ = 2^w * (6^d * (few p d t N).card) := by change 6^d * (2^w * (few p d t N).card) = _; ring
    _ ≤ 2^w * (2^t * (5*p)^d * (N/p^d+1)) :=
      Nat.mul_le_mul_left _ (count_few _ _ _ _ hp.two_le)
    _ = 2^(w+t)*5^d * (p^d*(N/p^d+1)) := by rw [pow_add, mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul he hbox

private lemma hits_shift (p d n j : ℕ) : hits p d (n / p^j) ≤ hits p (d+j) n := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.add_assoc, hits_succ]
    exact (ih (n/p)).trans (Nat.le_add_right _ _)

-- Factor out the j guaranteed initial zero digits before counting.
-- A multiple of p^j needs a further saving of only 2^w, with
-- w = 2r − j⌊log₂ p⌋. This also shortens the required digit string.
private theorem scale_rate (p r j N : ℕ) (hp : p.Prime)
    (hN : p^(4*((2*r - j*Nat.log 2 p) + Nat.log p (2^(2*r))) + j) ≤ N) :
    2^(2*r) * ((range N).filter (fun n => p^j ∣ n ∧
      n.centralBinom.factorization p < n.factorization p)).card ≤ 3*N := by
  let s := Nat.log 2 p
  let t := Nat.log p (2^(2*r))
  let w := 2*r - j*s
  let d := 4*(w+t)
  let A := p^j
  let B := p^(t+1)
  have hs : 2^s ≤ p := Nat.pow_log_le_self _ hp.ne_zero
  have hlo : 2^(2*r) ≤ A * 2^w := calc
    _ ≤ 2^(s*j + w) := Nat.pow_le_pow_right (by decide) (by unfold w; rw [Nat.mul_comm s j]; omega)
    _ = (2^s)^j * 2^w := by rw [pow_add, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _)
  have hhi : 2^(2*r) < B := Nat.lt_pow_succ_log_self hp.one_lt _
  have hlarge : p^d ≤ N/A := by
    apply (Nat.le_div_iff_mul_le (show 0 < A from Nat.pow_pos hp.pos)).mpr
    unfold A
    rw [← pow_add]
    exact hN
  let F := (few p d t (N/A)).image (fun x => A*x)
  let G := (Icc 1 (N/B)).image (fun x => B*x)
  have hF : 2^(2*r)*F.card ≤ 2*N := calc
    _ ≤ A*2^w * (few p d t (N/A)).card := Nat.mul_le_mul hlo card_image_le
    _ ≤ A * (2*(N/A)) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (few_cost p w t (N/A) hp hlarge)
    _ = 2*(A*(N/A)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
  have hG : 2^(2*r)*G.card ≤ N := by
    have hc : G.card ≤ N/B := by
      refine card_image_le.trans ?_
      simp
    exact (Nat.mul_le_mul hhi.le hc).trans (Nat.mul_div_le ..)
  have sub : (range N).filter (fun n => p^j ∣ n ∧
      n.centralBinom.factorization p < n.factorization p) ⊆ F ∪ G := by
    intro n hn
    obtain ⟨hn', hd, hbad⟩ := mem_filter.mp hn
    have hn0 : n ≠ 0 := by intro e; subst n; simp at hbad
    have hle := (mem_range.mp hn').le
    apply mem_union.mpr
    by_cases h : B ∣ n
    · right
      have hpos : 1 ≤ n/B := by
        by_contra! hsmall
        have hmul := Nat.mul_div_cancel' h
        rw [show n/B = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hsmall), mul_zero] at hmul
        exact hn0 hmul.symm
      exact mem_image.mpr ⟨n/B, mem_Icc.mpr ⟨hpos, Nat.div_le_div_right hle⟩,
        Nat.mul_div_cancel' h⟩
    · left
      have he : n.factorization p ≤ t := Nat.le_of_not_gt
        (fun h' => h ((hp.pow_dvd_iff_le_factorization hn0).mpr h'))
      have hbound := le_trans (hits_shift p d n j) (hits_le p (d+j) n hp)
      exact mem_image.mpr ⟨n/A, mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle)),
          (hbound.trans_lt hbad).trans_le he⟩, Nat.mul_div_cancel' hd⟩
  have htotal := Nat.mul_le_mul_left (2^(2*r)) ((card_le_card sub).trans (card_union_le F G))
  rw [mul_add] at htotal
  omega

private theorem scale_bound (p r j : ℕ) (hl : p ≤ 2^r) :
    p^(4*((2*r - j*Nat.log 2 p) + Nat.log p (2^(2*r))) + j) ≤
      2^(4*((Nat.log 2 p+1)*(2*r - j*Nat.log 2 p)) + 8*r + r*j) := by
  let s := Nat.log 2 p
  let w := 2*r - j*s
  let t := Nat.log p (2^(2*r))
  have hs : p ≤ 2^(s+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
  have ht : p^t ≤ 2^(2*r) := Nat.pow_log_le_self _ (by positivity)
  calc
    _ = ((p^w)^4 * (p^t)^4)*p^j := by
      change p^(4*(w+t)+j) = _
      rw [pow_add, Nat.mul_comm 4, pow_mul, pow_add, mul_pow]
    _ ≤ (((2^(s+1))^w)^4 * (2^(2*r))^4)*(2^r)^j :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left hs w) 4)
        (Nat.pow_le_pow_left ht 4)) (Nat.pow_le_pow_left hl j)
    _ = _ := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      unfold w s
      ring

private lemma four_mul (x y : ℕ) : 4*x*y ≤ (x+y)^2 := by
  rcases le_total x y with h | h <;> obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h <;> nlinarith

private lemma log_small {p r : ℕ} (hp : p.Prime) (hl : p ≤ 2^r) : Nat.log 2 p ≤ r := by
  by_contra! h
  have hle : 2^(r+1) ≤ p := (Nat.pow_le_pow_right (by decide) h).trans (Nat.pow_log_le_self _ hp.ne_zero)
  rw [pow_succ] at hle
  have := hp.pos
  omega

-- For s = floor(log₂ p), a repeated-prime deficit only costs
-- 4(s+1)(2r−2s) + 10r binary places. The product is largest
-- near s = (r−1)/2, giving a uniform cutoff for p ≤ 2^r.
theorem repeated_rate (p r N : ℕ) (hp : p.Prime) (hl : p ≤ 2^r)
    (hN : 2^(2*r^2 + 14*r + 2) ≤ N) :
    2^(2*r) * ((range N).filter (fun n => p^2 ∣ n ∧
      n.centralBinom.factorization p < n.factorization p)).card ≤ 3*N := by
  apply scale_rate p r 2 N hp
  refine (scale_bound p r 2 hl).trans ((Nat.pow_le_pow_right (by decide) ?_).trans hN)
  let s := Nat.log 2 p
  have hs : s ≤ r := log_small hp hl
  have h := four_mul (s+1) (r-s)
  rw [show s+1+(r-s)=r+1 by omega] at h
  change 4*((s+1)*(2*r - 2*s)) + 8*r + r*2 ≤ _
  rw [show 2*r - 2*s = 2*(r-s) by omega]
  nlinarith only [h]

end SquareDigits

namespace SquareDigits
open Finset

/-- Add the repeated-prime estimates for primes up to K. -/
theorem smallBound (r N : ℕ) (hN : 2^(2*r^2 + 14*r + 2) ≤ N)
    (K : ℕ) (hK : K ≤ 2^r) :
    ∃ E : Finset ℕ, 2^(2*r) * E.card ≤ K * (3*N) ∧
      ∀ n < N, ∀ p ≤ K, Nat.Prime p → p^2 ∣ n →
        n.centralBinom.factorization p < n.factorization p → n ∈ E := by
  induction K with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    intro n hn p hp pr
    have := pr.two_le
    omega
  | succ K ih =>
    obtain ⟨E,hE,he⟩ := ih (by omega)
    by_cases h : Nat.Prime (K+1)
    · let F := (range N).filter (fun n =>
        (K+1)^2 ∣ n ∧ n.centralBinom.factorization (K+1) < n.factorization (K+1))
      have hF : 2^(2*r) * F.card ≤ 3*N := repeated_rate (K+1) r N h hK hN
      refine ⟨E ∪ F,?_,?_⟩
      · refine (Nat.mul_le_mul_left _ (card_union_le E F)).trans ?_
        rw [mul_add,add_mul,one_mul]
        exact Nat.add_le_add hE hF
      intro n hn p hp pr div bad
      rcases lt_or_eq_of_le hp with lt | rfl
      · exact mem_union_left _ (he n hn p (by omega) pr div bad)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hn,div,bad⟩)
    · refine ⟨E,hE.trans (Nat.mul_le_mul_right _ (by omega)),?_⟩
      intro n hn p hp pr
      have ne : p ≠ K+1 := by rintro rfl; contradiction
      exact he n hn p (by omega) pr

/-- Small primes cost 3N and the square cover costs N after scaling by 2^r. -/
theorem exceptional (r N : ℕ) (hN : 2^(2*r^2 + 14*r + 2) ≤ N) :
    ∃ T : Finset ℕ, 2^r * T.card ≤ 4*N ∧
      ∀ n < N, ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p →
        n.centralBinom.factorization p < n.factorization p → n ∈ T := by
  have pos : 0 < 2^r := by positivity
  obtain ⟨E,hE,he⟩ := smallBound r N hN (2^r) le_rfl
  rw [two_mul r, pow_add, mul_assoc] at hE
  have cap := Nat.le_of_mul_le_mul_left hE pos
  let F := (Ioc N.sqrt ((N-1)/2^r)).image (SquareSlots.decode N)
  have fcap : 2^r * F.card ≤ N := by
    have hcard : F.card ≤ (N-1)/2^r :=
      card_image_le.trans (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _)
    exact (Nat.mul_le_mul_left _ hcard).trans ((Nat.mul_div_le _ _).trans (Nat.sub_le _ _))
  refine ⟨E ∪ F,?_,?_⟩
  · have h := Nat.mul_le_mul_left (2^r) (card_union_le E F)
    rw [mul_add] at h
    omega
  intro n hn p hp high bad
  obtain ⟨pr,_,nz⟩ := Nat.mem_primeFactors.mp hp
  have div := (pr.pow_dvd_iff_le_factorization nz).mpr high
  rcases le_or_gt p (2^r) with lo | big
  · exact mem_union_left _ (he n hn p lo pr div bad)
  obtain ⟨k,eq⟩ := div
  have hk : 0 < k := by by_contra! h; simp [show k=0 by omega] at eq; contradiction
  obtain ⟨u,hu,hu'⟩ := SquareSlots.pack pos big hk (eq ▸ hn.le : p^2*k ≤ N)
  exact mem_union_right _ (mem_image.mpr ⟨u,hu,hu'.trans eq.symm⟩)

/-- An explicit finite bound, uniform in the window length. -/
theorem windowRate (L r N : ℕ) (hN : 2^(2*r^2 + 14*r + 2) ≤ N+L) :
    2^r * ((range N).filter (fun a =>
      ∃ i ∈ range (L + 1), ∃ p ∈ (a + i).primeFactors,
        2 ≤ (a + i).factorization p ∧
        (a + i).centralBinom.factorization p < (a + i).factorization p)).card ≤
    4*(L+1)*(N+L) := by
  classical
  obtain ⟨T,hT,hit⟩ := exceptional r (N+L) hN
  let W := (range (L+1) ×ˢ T).image (fun z => z.2 - z.1)
  have hcard : W.card ≤ (L+1)*T.card := card_image_le.trans (by simp [card_product])
  have cost : 2^r * W.card ≤ 4*(L+1)*(N+L) := by
    refine (Nat.mul_le_mul_left _ hcard).trans ?_
    rw [mul_left_comm, mul_comm 4 (L+1), mul_assoc]
    exact Nat.mul_le_mul_left _ hT
  refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans cost
  intro a ha
  obtain ⟨ha',i,hi,p,hp,h2,bad⟩ := mem_filter.mp ha
  have := mem_range.mp ha'
  have := mem_range.mp hi
  have hm := hit (a+i) (by omega) p hp h2 bad
  exact mem_image.mpr ⟨(i,a+i),mem_product.mpr ⟨hi,hm⟩,Nat.add_sub_cancel a i⟩

end SquareDigits

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11_H2_R2_H1_R1_H1_R1.H2 := by
  intro L D
  let r := Nat.log 2 (8*(L+1)*D) + 1
  refine ⟨max L (2^(2*r^2+14*r+2)),?_⟩
  intro N hN
  have hr : 8*(L+1)*D ≤ 2^r := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have bound := SquareDigits.windowRate L r N (by omega)
  have hL : N+L ≤ 2*N := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8*(L+1))
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ hr).trans (bound.trans ?_)
  exact (Nat.mul_le_mul_left _ hL).trans_eq (by ring)
