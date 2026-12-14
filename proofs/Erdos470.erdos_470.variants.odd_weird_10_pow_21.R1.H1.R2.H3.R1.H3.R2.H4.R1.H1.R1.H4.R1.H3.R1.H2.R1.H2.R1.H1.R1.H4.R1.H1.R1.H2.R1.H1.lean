import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1

/-!
Link Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H2.R1.H1: no odd weird number below 10^21 with prefix 3^2*5*7*463^a and next prime in [465, 469); the rest is the premise.
Method: a kernel-checked exhaustive search over the remaining primes (abundance and size caps), with a
pseudoperfect witness or a non-deficient proper divisor at every abundant end; exponents of 463 above 2 are too big.
The divisor-sum lemmas and the complement lemma follow the box-method files of `bdolan02` (PRs 235310 and 235023).
-/

namespace Erdos470S165L463

/- ### Part 1: Pure-`ℕ` `sigmaPE` and multiplicative divisor sum -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]


private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega





/- ### Part 2: products over factor lists, the search and its soundness (s165) -/

private def pp (l : List (ℕ × ℕ)) : ℕ := (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod
private def ps (l : List (ℕ × ℕ)) : ℕ := (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod

private lemma pp_nil : pp [] = 1 := rfl
private lemma ps_nil : ps [] = 1 := rfl
private lemma pp_cons (p e : ℕ) (l : List (ℕ × ℕ)) : pp ((p, e) :: l) = p ^ e * pp l := by
  simp [pp]
private lemma ps_cons (p e : ℕ) (l : List (ℕ × ℕ)) : ps ((p, e) :: l) = sigmaPE p e * ps l := by
  simp [ps]
private lemma pp_append (a b : List (ℕ × ℕ)) : pp (a ++ b) = pp a * pp b := by
  simp [pp, List.map_append, List.prod_append]
private lemma ps_append (a b : List (ℕ × ℕ)) : ps (a ++ b) = ps a * ps b := by
  simp [ps, List.map_append, List.prod_append]

private lemma pp_pos : ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, 0 < x.1) → 0 < pp l
  | [], _ => by simp [pp]
  | (p, e) :: t, h => by
    rw [pp_cons]
    have hp : 0 < p := h (p, e) (by simp)
    exact Nat.mul_pos (pow_pos hp e) (pp_pos t (fun x hx => h x (by simp [hx])))

private lemma sigma_pp (l : List (ℕ × ℕ)) (h1 : ∀ x ∈ l, x.1.Prime)
    (h2 : l.Pairwise (fun x y => x.1 < y.1)) : ∑ d ∈ (pp l).divisors, d = ps l :=
  sum_divisors_eq_prod_sigmaPE l h1 h2

private lemma two_lt_sigma {n : ℕ} (hn : 0 < n) (hW : n.Weird) : 2 * n < ∑ d ∈ n.divisors, d := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  have h1 : n < ∑ i ∈ n.properDivisors, i := hW.1
  omega

private lemma tail_ratio {p : ℕ} (hp : 2 ≤ p) : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, p ≤ y.1) →
    ps ys * (p - 1) ^ ys.length ≤ pp ys * p ^ ys.length
  | [], _ => by simp [pp, ps]
  | (q, a) :: t, h => by
    have hq : p ≤ q := h (q, a) (by simp)
    have ih := tail_ratio hp t (fun y hy => h y (by simp [hy]))
    have h1 := sigmaPE_mul_sub_lt_of_le hp hq a
    rw [ps_cons, pp_cons, List.length_cons, pow_succ, pow_succ]
    calc sigmaPE q a * ps t * ((p - 1) ^ t.length * (p - 1))
        = (sigmaPE q a * (p - 1)) * (ps t * (p - 1) ^ t.length) := by ring
      _ ≤ (q ^ a * p) * (pp t * p ^ t.length) := Nat.mul_le_mul h1.le ih
      _ = q ^ a * pp t * (p ^ t.length * p) := by ring

private lemma tail_size {p : ℕ} : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, p ≤ y.1 ∧ 0 < y.2) →
    p ^ ys.length ≤ pp ys
  | [], _ => by simp [pp]
  | (q, a) :: t, h => by
    have hq := h (q, a) (by simp)
    have ha : 0 < a := hq.2
    have hq1 : p ≤ q := hq.1
    have ih := tail_size t (fun y hy => h y (by simp [hy]))
    rw [pp_cons, List.length_cons, pow_succ']
    have h1 : p ≤ q ^ a := le_trans hq1 (Nat.le_self_pow (by omega) q)
    exact Nat.mul_le_mul h1 ih

private def F : ℕ × ℕ → (ℕ → Prop) → ℕ → Prop := fun x rest cutoff =>
  cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)

private lemma foldr_all : ∀ (ys : List (ℕ × ℕ)) (c : ℕ), ys.foldr F (fun _ => True) c →
    ∀ y ∈ ys, c ≤ y.1 ∧ 0 < y.2
  | [], _, _ => by simp
  | (q, a) :: t, c, h => by
    simp only [List.foldr_cons, F] at h
    obtain ⟨hc, _, _, _, ha, hr⟩ := h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hc, ha⟩
    · have h2 := foldr_all t (q + 2) hr y hy
      have h3 := h2.1
      exact ⟨by omega, h2.2⟩

private def drops : List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | [] => []
  | (p, e) :: t => ((p, e - 1) :: t) :: (drops t).map (fun g => (p, e) :: g)

private lemma drops_spec : ∀ (fs : List (ℕ × ℕ)), (∀ x ∈ fs, 0 < x.2) → ∀ g ∈ drops fs,
    g.map Prod.fst = fs.map Prod.fst ∧ ∃ x ∈ fs, pp g * x.1 = pp fs
  | [], _, g, hg => by simp [drops] at hg
  | (p, e) :: t, hpos, g, hg => by
    simp only [drops, List.mem_cons, List.mem_map] at hg
    have he : 0 < e := hpos (p, e) (by simp)
    rcases hg with rfl | ⟨g', hg', rfl⟩
    · refine ⟨by simp, (p, e), by simp, ?_⟩
      rw [pp_cons, pp_cons]
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]; ring
    · obtain ⟨hmap, x, hx, hxe⟩ := drops_spec t (fun y hy => hpos y (by simp [hy])) g' hg'
      refine ⟨by simp [hmap], x, by simp [hx], ?_⟩
      rw [pp_cons, pp_cons, ← hxe]; ring

private def hasDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if p < d * d then false else if p % d = 0 then true else hasDiv p f (d + 2)

private lemma hasDiv_spec {p : ℕ} (hp : p.Prime) : ∀ f d, 2 ≤ d → hasDiv p f d = true → False
  | 0, d, _, h => by simp [hasDiv] at h
  | f + 1, d, hd, h => by
    simp only [hasDiv] at h
    by_cases h1 : p < d * d
    · rw [if_pos h1] at h; simp at h
    · rw [if_neg h1] at h
      by_cases h2 : p % d = 0
      · have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h2
        rcases hp.eq_one_or_self_of_dvd d hdvd with h3 | h3
        · omega
        · have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd
          omega
      · rw [if_neg h2] at h
        exact hasDiv_spec hp f (d + 2) (by omega) h

private def decode : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 1
  | (p, e) :: t, c => p ^ (c % (e + 1)) * decode t (c / (e + 1))

private def descB : List ℕ → Bool
  | a :: b :: t => decide (b < a) && descB (b :: t)
  | _ => true

private lemma descB_pw : ∀ l : List ℕ, descB l = true → l.Pairwise (fun a b => b < a)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | a :: b :: t, h => by
    simp only [descB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := descB_pw (b :: t) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans (List.rel_of_pairwise_cons ih hx) h.1

private def witOK (N S : ℕ) (ds : List ℕ) : Bool :=
  descB ds && ds.all (fun d => decide (N % d = 0) && decide (d < N)) && decide (ds.sum + 2 * N = S)

private def leafF (fs : List (ℕ × ℕ)) (N S : ℕ) (ws : List (List ℕ)) : Option (List (List ℕ)) :=
  if S ≤ 2 * N then some ws
  else if (drops fs).any (fun g => decide (2 * pp g ≤ ps g)) then some ws
  else match ws with
    | [] => none
    | w :: ws' => if witOK N S (w.map (decode fs)) then some ws' else none

private abbrev Fn := List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))

private def Ext (fs : List (ℕ × ℕ)) (start U k : ℕ) : Prop :=
  ∀ ys : List (ℕ × ℕ), (U = 0 ∨ ∀ x ∈ ys.head?, x.1 < U) →
    ys.foldr F (fun _ => True) start → ys.length = k →
    (∀ x ∈ fs ++ ys, x.1.Prime) → (fs ++ ys).Pairwise (fun x y => x.1 < y.1) →
    pp (fs ++ ys) < 10 ^ 21 → (pp (fs ++ ys)).Weird →
    (∀ d ∈ (pp (fs ++ ys)).properDivisors, d.Deficient) → False

private def Sound (g : Fn) (k : ℕ) : Prop :=
  ∀ fs N S start U ws ws', g fs N S start U ws = some ws' → N = pp fs → S = ps fs →
    (∀ x ∈ fs, 0 < x.2) → start % 2 = 1 → 3 ≤ start → Ext fs start U k

private lemma leaf_sound : Sound (fun fs N S _ _ ws => leafF fs N S ws) 0 := by
  intro fs N S start U ws ws' h hN hS hpos _ _ ys _ _ hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨y, ys⟩
  swap
  · simp at hlen
  simp only [List.append_nil] at hpr hpw hlt hW hD
  rw [← hN] at hW hD
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hpr x hx).pos)
  have hsig : ∑ d ∈ N.divisors, d = S := by rw [hN, hS]; exact sigma_pp fs hpr hpw
  have hab := two_lt_sigma hNpos hW
  simp only [leafF] at h
  by_cases h1 : S ≤ 2 * N
  · omega
  rw [if_neg h1] at h
  by_cases h2 : (drops fs).any (fun g => decide (2 * pp g ≤ ps g)) = true
  · obtain ⟨g, hg, hgc⟩ := List.any_eq_true.mp h2
    have hgc' : 2 * pp g ≤ ps g := of_decide_eq_true hgc
    obtain ⟨hmap, x, hx, hxe⟩ := drops_spec fs hpos g hg
    have hxp : x.1.Prime := hpr x hx
    have hgpr : ∀ y ∈ g, y.1.Prime := by
      intro y hy
      have h3 : y.1 ∈ g.map Prod.fst := List.mem_map_of_mem hy
      rw [hmap] at h3
      obtain ⟨z, hz, hzy⟩ := List.mem_map.mp h3
      rw [← hzy]; exact hpr z hz
    have hgpw : g.Pairwise (fun x y => x.1 < y.1) := by
      have h3 : (fs.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr hpw
      rw [← hmap] at h3
      exact List.pairwise_map.mp h3
    have hgσ := sigma_pp g hgpr hgpw
    have hgpos : 0 < pp g := pp_pos g (fun y hy => (hgpr y hy).pos)
    have hmem : pp g ∈ N.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨x.1, by rw [hN, ← hxe]⟩, ?_⟩
      rw [hN, ← hxe]
      have h4 := hxp.two_le
      have h5 : pp g * 2 ≤ pp g * x.1 := Nat.mul_le_mul_left _ h4
      omega
    have hdef : ∑ d ∈ (pp g).properDivisors, d < pp g := hD _ hmem
    have hsplit : ∑ d ∈ (pp g).divisors, d = (∑ d ∈ (pp g).properDivisors, d) + pp g := by
      rw [← Nat.insert_self_properDivisors hgpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  rw [if_neg h2] at h
  rcases ws with _ | ⟨w, ws''⟩
  · simp at h
  simp only at h
  by_cases h3 : witOK N S (w.map (decode fs)) = true
  · simp only [witOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h3
    obtain ⟨⟨hdesc, hall⟩, hsum⟩ := h3
    have hnd : (w.map (decode fs)).Nodup :=
      (descB_pw _ hdesc).imp (fun h => (Nat.ne_of_lt h).symm)
    have hT : (w.map (decode fs)).toFinset ⊆ N.properDivisors := by
      intro d hd
      rw [List.mem_toFinset] at hd
      have h4 := hall d hd
      try simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4.1, h4.2⟩
    have hTs : ∑ d ∈ (w.map (decode fs)).toFinset, d = (∑ d ∈ N.divisors, d) - 2 * N := by
      rw [List.sum_toFinset _ hnd, hsig, List.map_id']
      omega
    exact hW.2 (pseudoperfect_of_complement hNpos (by omega) hT hTs)
  · rw [if_neg h3] at h; simp at h

private def loopE (g : Fn) (fs : List (ℕ × ℕ)) (N S k p : ℕ) :
    ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _ => none
  | f + 1, e, ws =>
    if 10 ^ 21 ≤ N * p ^ e * (p + 2) ^ k then some ws
    else match g (fs ++ [(p, e)]) (N * p ^ e) (S * sigmaPE p e) (p + 2) 0 ws with
      | none => none
      | some ws' => loopE g fs N S k p f (e + 1) ws'

private lemma loopE_sound {g : Fn} {k : ℕ} (hg : Sound g k) {fs : List (ℕ × ℕ)} {N S p : ℕ}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hp : p % 2 = 1) (hp3 : 3 ≤ p) :
    ∀ f e ws ws', 1 ≤ e → loopE g fs N S k p f e ws = some ws' →
    ∀ a ys, e ≤ a → ys.foldr F (fun _ => True) (p + 2) → ys.length = k →
    (∀ x ∈ fs ++ (p, a) :: ys, x.1.Prime) → (fs ++ (p, a) :: ys).Pairwise (fun x y => x.1 < y.1) →
    pp (fs ++ (p, a) :: ys) < 10 ^ 21 → (pp (fs ++ (p, a) :: ys)).Weird →
    (∀ d ∈ (pp (fs ++ (p, a) :: ys)).properDivisors, d.Deficient) → False := by
  intro f
  induction f with
  | zero => intro e ws ws' _ h; simp [loopE] at h
  | succ f ih =>
    intro e ws ws' he h a ys hea hF hlen hpr hpw hlt hW hD
    simp only [loopE] at h
    by_cases hbig : 10 ^ 21 ≤ N * p ^ e * (p + 2) ^ k
    · have h1 : (p + 2) ^ k ≤ pp ys := by
        have h0 := tail_size ys (fun y hy => foldr_all ys (p + 2) hF y hy)
        rwa [hlen] at h0
      have h2 : p ^ e ≤ p ^ a := Nat.pow_le_pow_right (by omega) hea
      have h3 : pp (fs ++ (p, a) :: ys) = N * (p ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
      have h4 : N * p ^ e * (p + 2) ^ k ≤ N * (p ^ a * pp ys) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h1)
      omega
    · rw [if_neg hbig] at h
      cases hres : g (fs ++ [(p, e)]) (N * p ^ e) (S * sigmaPE p e) (p + 2) 0 ws with
      | none => rw [hres] at h; simp at h
      | some ws'' =>
        rw [hres] at h
        simp only at h
        rcases Nat.eq_or_lt_of_le hea with rfl | hlt'
        · have hext := hg _ _ _ _ _ _ _ hres
            (by rw [pp_append, pp_cons, pp_nil, hN]; ring)
            (by rw [ps_append, ps_cons, ps_nil, hS]; ring)
            (by
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hpos x hx
              · simp only [List.mem_singleton] at hx
                subst hx
                show 0 < e
                omega)
            (by omega) (by omega)
          have heq : fs ++ [(p, e)] ++ ys = fs ++ (p, e) :: ys := by simp
          have h5 := hext ys (Or.inl rfl) hF hlen
          rw [heq] at h5
          exact h5 hpr hpw hlt hW hD
        · exact ih (e + 1) ws'' ws' (by omega) h a ys hlt' hF hlen hpr hpw hlt hW hD

private def loopP (g : Fn) (fs : List (ℕ × ℕ)) (N S k U : ℕ) :
    ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _ => none
  | f + 1, p, ws =>
    if (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨ 10 ^ 21 ≤ N * p ^ (k + 1) then
      some ws
    else if hasDiv p p 3 then loopP g fs N S k U f (p + 2) ws
    else match loopE g fs N S k p 64 1 ws with
      | none => none
      | some ws' => loopP g fs N S k U f (p + 2) ws'

private lemma loopP_sound {g : Fn} {k : ℕ} (hg : Sound g k) {fs : List (ℕ × ℕ)} {N S U : ℕ}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) :
    ∀ f p ws ws', p % 2 = 1 → 3 ≤ p → loopP g fs N S k U f p ws = some ws' → Ext fs p U (k + 1) := by
  intro f
  induction f with
  | zero => intro p ws ws' _ _ h; simp [loopP] at h
  | succ f ih =>
    intro p ws ws' hp hp3 h ys hU hF hlen hpr hpw hlt hW hD
    rcases ys with _ | ⟨⟨q, a⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = k := by simpa using hlen
    have hF0 := hF
    simp only [List.foldr_cons, F] at hF0
    obtain ⟨hpq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
    simp only [loopP] at h
    have hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hpq, ha⟩
      · have h4 := foldr_all ys (q + 2) hF' y hy
        have h5 := h4.1
        exact ⟨by omega, h4.2⟩
    have hn : pp (fs ++ (q, a) :: ys) = N * pp ((q, a) :: ys) := by rw [pp_append, hN]
    by_cases hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨
        10 ^ 21 ≤ N * p ^ (k + 1)
    · rcases hstop with ⟨hU0, hUp⟩ | hcap | hsize
      · rcases hU with h0 | hU
        · exact hU0 h0
        · have h4 := hU (q, a) (by simp)
          simp only at h4 hpq
          omega
      · have hnpos : 0 < pp (fs ++ (q, a) :: ys) := pp_pos _ (fun x hx => (hpr x hx).pos)
        have hab := two_lt_sigma hnpos hW
        rw [sigma_pp _ hpr hpw, ps_append, ← hS, hn] at hab
        have hr := tail_ratio (p := p) (by omega) ((q, a) :: ys) (fun y hy => (hall y hy).1)
        rw [List.length_cons, hlen'] at hr
        have hpow : 0 < (p - 1) ^ (k + 1) := pow_pos (by omega) _
        have h4 : S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1) ≤
            2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by
          calc S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1)
              = S * (ps ((q, a) :: ys) * (p - 1) ^ (k + 1)) := by ring
            _ ≤ S * (pp ((q, a) :: ys) * p ^ (k + 1)) := Nat.mul_le_mul_left _ hr
            _ = (S * p ^ (k + 1)) * pp ((q, a) :: ys) := by ring
            _ ≤ (2 * N * (p - 1) ^ (k + 1)) * pp ((q, a) :: ys) := Nat.mul_le_mul_right _ hcap
            _ = 2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by ring
        have h5 := Nat.le_of_mul_le_mul_right h4 hpow
        omega
      · have h1 := tail_size ((q, a) :: ys) hall
        rw [List.length_cons, hlen'] at h1
        have h4 : N * p ^ (k + 1) ≤ N * pp ((q, a) :: ys) := Nat.mul_le_mul_left _ h1
        omega
    · rw [if_neg hstop] at h
      try simp only at hpq h2q hqp hqodd ha
      have hcase : q = p ∨ p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
      have hF2 : p + 2 ≤ q → ((q, a) :: ys).foldr F (fun _ => True) (p + 2) := by
        intro h2
        simp only [List.foldr_cons, F]
        exact ⟨h2, h2q, hqp, hqodd, ha, hF'⟩
      by_cases hd : hasDiv p p 3 = true
      · rw [if_pos hd] at h
        rcases hcase with rfl | h2
        · exact hasDiv_spec hqp _ _ (by norm_num) hd
        · exact ih (p + 2) ws ws' (by omega) (by omega) h ((q, a) :: ys) hU (hF2 h2) hlen hpr hpw
            hlt hW hD
      · rw [if_neg hd] at h
        cases hres : loopE g fs N S k p 64 1 ws with
        | none => rw [hres] at h; simp at h
        | some ws'' =>
          rw [hres] at h
          simp only at h
          rcases hcase with rfl | h2
          · exact loopE_sound hg hN hS hpos hp hp3 64 1 ws ws'' le_rfl hres a ys ha hF' hlen' hpr
              hpw hlt hW hD
          · exact ih (p + 2) ws'' ws' (by omega) (by omega) h ((q, a) :: ys) hU (hF2 h2) hlen hpr
              hpw hlt hW hD

private def go : ℕ → Fn
  | 0 => fun fs N S _ _ ws => leafF fs N S ws
  | k + 1 => fun fs N S start U ws => loopP (go k) fs N S k U 100000 start ws

private lemma go_sound : ∀ k, Sound (go k) k
  | 0 => leaf_sound
  | k + 1 => by
    intro fs N S start U ws ws' h hN hS hpos hodd h3
    exact loopP_sound (go_sound k) hN hS hpos 100000 start ws ws' hodd h3 h

private lemma run_sound {k : ℕ} {fs : List (ℕ × ℕ)} {N S start U : ℕ} {ws : List (List ℕ)}
    (h : (go k fs N S start U ws).isSome = true) (hN : N = pp fs) (hS : S = ps fs)
    (hpos : ∀ x ∈ fs, 0 < x.2) (hodd : start % 2 = 1) (h3 : 3 ≤ start) : Ext fs start U k := by
  obtain ⟨ws', h'⟩ := Option.isSome_iff_exists.mp h
  exact go_sound k fs N S start U ws ws' h' hN hS hpos hodd h3

theorem ext_split {fs : List (ℕ × ℕ)} {s m U k : ℕ} (h1 : Ext fs s m k) (h2 : Ext fs m U k) :
    Ext fs s U k := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨y, ys⟩
  · exact h1 [] (Or.inr (by simp)) hF hlen hpr hpw hlt hW hD
  · by_cases hy : y.1 < m
    · exact h1 (y :: ys) (Or.inr (by simpa using hy)) hF hlen hpr hpw hlt hW hD
    · refine h2 (y :: ys) hU ?_ hlen hpr hpw hlt hW hD
      simp only [List.foldr_cons, F] at hF ⊢
      exact ⟨by omega, hF.2⟩

theorem ext_peel {fs : List (ℕ × ℕ)} {s U k p E : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (h1 : Ext fs s p (k + 1)) (h2 : Ext fs (p + 2) U (k + 1))
    (h3 : ∀ e, 0 < e → e ≤ E → Ext (fs ++ [(p, e)]) (p + 2) 0 k)
    (hE : 10 ^ 21 ≤ pp fs * p ^ (E + 1) * (p + 2) ^ k) : Ext fs s U (k + 1) := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  have hF0 := hF
  simp only [List.foldr_cons, F] at hF0
  obtain ⟨hsq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
  have hlen' : ys.length = k := by simpa using hlen
  rcases lt_trichotomy q p with hqlt | heq | hgt
  · exact h1 _ (Or.inr (by simpa using hqlt)) hF hlen hpr hpw hlt hW hD
  · rw [heq] at hF' hpr hpw hlt hW hD
    by_cases haE : a ≤ E
    · have e1 : fs ++ (p, a) :: ys = (fs ++ [(p, a)]) ++ ys := by simp
      rw [e1] at hpr hpw hlt hW hD
      exact h3 a ha haE ys (Or.inl rfl) hF' hlen' hpr hpw hlt hW hD
    · have hall := foldr_all ys _ hF'
      have h5 := tail_size ys hall
      rw [hlen'] at h5
      have h6 : p ^ (E + 1) ≤ p ^ a := Nat.pow_le_pow_right hp.pos (by omega)
      have h7 : pp fs * p ^ (E + 1) * (p + 2) ^ k ≤ pp fs * p ^ a * pp ys :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h5
      rw [pp_append, pp_cons] at hlt
      have h8 : pp fs * (p ^ a * pp ys) = pp fs * p ^ a * pp ys := by ring
      exact lt_irrefl _ (lt_of_le_of_lt (hE.trans (h7.trans h8.symm.le)) hlt)
  · have hge : p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
    refine h2 _ hU ?_ hlen hpr hpw hlt hW hD
    simp only [List.foldr_cons, F]
    exact ⟨hge, h2q, hqp, hqodd, ha, hF'⟩

theorem ext_all_e {fs : List (ℕ × ℕ)} {p s U k E : ℕ} (hp : 0 < p)
    (hE : 10 ^ 21 ≤ pp fs * p ^ (E + 1) * s ^ k)
    (h : ∀ e, 0 < e → e ≤ E → Ext (fs ++ [(p, e)]) s U k) :
    ∀ e, 0 < e → Ext (fs ++ [(p, e)]) s U k := by
  intro e he
  by_cases heE : e ≤ E
  · exact h e he heE
  intro ys hU hF hlen hpr hpw hlt hW hD
  have hall := foldr_all ys _ hF
  have h5 := tail_size ys hall
  rw [hlen] at h5
  have h6 : p ^ (E + 1) ≤ p ^ e := Nat.pow_le_pow_right hp (by omega)
  have h7 : pp fs * p ^ (E + 1) * s ^ k ≤ pp fs * p ^ e * pp ys :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h5
  rw [pp_append, pp_append, pp_cons, pp_nil] at hlt
  have h8 : pp fs * (p ^ e * 1) * pp ys = pp fs * p ^ e * pp ys := by ring
  exact lt_irrefl _ (lt_of_le_of_lt (hE.trans (h7.trans h8.symm.le)) hlt)

private def Closes (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False


/- ### Part 3: the certificate (pseudoperfect witnesses in visiting order) and the step -/

private def wit0 : List (List ℕ) :=
  [[370, 358, 365, 366, 360, 233, 298, 295, 289, 34, 192, 8, 7, 2],
  [370, 358, 329, 345, 336, 312, 130, 203, 197, 192, 96, 9, 3, 0],
  [370, 358, 369, 361, 180, 339, 300, 288, 240, 200, 195, 11, 8, 9],
  [370, 358, 189, 346, 307, 147, 194, 193, 4, 1],
  [370, 358, 187, 346, 340, 156, 288, 144, 5, 1],
  [370, 358, 364, 360, 347, 341, 339, 298, 226, 288, 36, 192, 96, 8, 7, 6, 1, 0],
  [370, 334, 347, 344, 343, 298, 293, 289, 194, 192, 8, 7, 6, 0],
  [370, 190, 366, 143, 337, 299, 80, 202, 200, 194, 193, 8, 7, 3],
  [370, 368, 367, 277, 338, 253, 290, 202, 199, 192, 96, 10, 8, 5, 2, 1],
  [370, 368, 187, 360, 340, 298, 46, 288, 144, 55, 10, 7, 3, 0],
  [370, 368, 184, 239, 86, 289, 60, 97, 2, 0],
  [370, 368, 362, 360, 348, 165, 225, 26, 8, 7, 4, 0],
  [370, 368, 186, 272, 288, 106, 99, 6, 1, 0],
  [370, 284, 346, 338, 336, 312, 154, 148, 288, 200, 103, 9, 3, 0],
  [370, 188, 186, 346, 322, 338, 336, 312, 295, 288, 34, 192, 96, 10, 5, 0],
  [370, 188, 360, 95, 336, 312, 223, 202, 106, 104, 192, 24, 1, 0],
  [370, 188, 343, 336, 298, 151, 289, 202, 195, 8, 6, 0],
  [370, 329, 346, 177, 303, 244, 34, 192, 96, 10, 9, 0],
  [370, 369, 183, 346, 233, 298, 250, 107, 104, 10, 2, 3],
  [370, 369, 360, 255, 148, 288, 107, 198, 5, 4],
  [370, 333, 311, 156, 288, 104, 96, 8, 7, 0],
  [370, 367, 183, 180, 308, 209, 199, 192, 96, 10, 8, 5, 9, 6, 1, 0],
  [370, 187, 361, 142, 336, 298, 152, 38, 200, 194, 192, 10, 5, 4],
  [370, 187, 360, 180, 321, 299, 243, 193, 7, 6, 1, 0],
  [370, 184, 361, 346, 94, 155, 225, 107, 34, 96, 10, 7, 3, 0],
  [370, 362, 324, 231, 152, 150, 144, 104, 100, 97, 11, 9, 2, 1],
  [370, 363, 180, 238, 336, 155, 152, 147, 107, 106, 96, 8, 4, 0],
  [370, 183, 360, 321, 155, 224, 288, 104, 198, 96, 8, 4, 6, 0],
  [334, 322, 169, 298, 154, 145, 200, 50, 5, 1],
  [190, 189, 361, 346, 178, 340, 155, 224, 288, 107, 192, 7],
  [190, 189, 179, 86, 291, 144, 99, 10, 8, 5, 9, 7, 2, 1],
  [190, 283, 341, 172, 312, 108, 192, 10, 4, 3],
  [190, 364, 321, 298, 154, 292, 288, 106, 198, 192, 96, 10, 8, 4],
  [190, 184, 360, 346, 142, 336, 155, 211, 101, 97, 10, 5, 3, 0],
  [190, 182, 179, 178, 172, 169, 153, 144, 202, 192, 11, 2, 1, 0],
  [190, 181, 347, 341, 171, 227, 36, 195, 5, 4],
  [368, 183, 341, 172, 169, 298, 293, 148, 145, 202, 105, 97, 10, 8, 5, 9, 7, 2],
  [368, 177, 169, 155, 154, 42, 102, 10, 8, 5, 4, 0],
  [332, 340, 336, 293, 148, 196, 10, 5, 6, 0],
  [365, 184, 181, 311, 336, 299, 149, 39, 196, 195, 5, 2, 1, 0],
  [365, 278, 341, 172, 169, 132, 145, 107, 100, 10, 1, 0],
  [365, 182, 360, 178, 340, 138, 297, 288, 197, 196, 11, 9, 3, 0],
  [365, 181, 347, 178, 177, 162, 146, 203, 106, 15, 3, 0],
  [365, 347, 340, 169, 298, 154, 126, 100, 1, 0],
  [188, 181, 344, 259, 149, 145, 202, 55, 10, 5, 2, 1],
  [333, 179, 344, 77, 196, 102, 11, 7, 2, 1],
  [185, 361, 344, 343, 169, 155, 152, 289, 202, 197, 100, 10, 8, 7],
  [185, 181, 275, 296, 225, 144, 98, 96, 8, 7, 6, 0],
  [367, 181, 324, 342, 84, 288, 36, 193, 11, 10, 7, 6, 1, 0],
  [367, 181, 142, 155, 296, 146, 288, 197, 194, 11, 5, 3],
  [367, 341, 133, 199, 8, 7, 3, 0],
  [283, 346, 173, 169, 300, 240, 102, 10, 8, 5, 9, 2],
  [364, 360, 173, 337, 155, 294, 101, 198, 96, 10, 9, 2],
  [362, 360, 143, 169, 155, 146, 216, 194, 96, 9],
  [326, 173, 342, 249, 107, 104, 98, 10, 8, 4],
  [366, 324, 174, 298, 82, 200, 98, 192, 8, 7, 1, 0],
  [363, 360, 179, 340, 301, 150, 105, 10, 8, 7, 6, 0],
  [360, 339, 336, 155, 212, 202, 201, 198, 24, 1]]

private def chk0 : PLift ((go 1 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1), (487, 1)] 15888134219895 31740187115520 489 0 wit0).isSome = true) := ⟨by decide +kernel⟩

private lemma main0 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1), (487, 1)] 489 0 1 :=
  run_sound chk0.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit1 : List (List ℕ) :=
  [[539, 269, 529, 251, 484, 85, 386, 107, 101, 289, 11, 10, 7, 1]]

private def chk1 : PLift ((go 1 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1), (487, 2)] 7737521365088865 15457536166625280 489 0 wit1).isSome = true) := ⟨by decide +kernel⟩

private lemma main1 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1), (487, 2)] 489 0 1 :=
  run_sound chk1.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit2 : List (List ℕ) :=
  []

private def chk2 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 32624505585 65041367040 481 487 wit2).isSome = true) := ⟨by decide +kernel⟩

private lemma main2 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 481 487 2 :=
  run_sound chk2.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit3 : List (List ℕ) :=
  []

private def chk3 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 32624505585 65041367040 489 491 wit3).isSome = true) := ⟨by decide +kernel⟩

private lemma main3 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 489 491 2 :=
  run_sound chk3.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit4 : List (List ℕ) :=
  [[370, 358, 369, 361, 347, 338, 337, 336, 250, 202, 200, 193, 192, 10, 8, 5, 9, 7, 1, 0],
  [370, 358, 333, 346, 336, 299, 296, 295, 288, 202, 106, 197, 26, 8, 7, 6, 1, 0],
  [370, 358, 367, 363, 360, 346, 337, 298, 290, 288, 36, 198, 11, 4, 1, 0],
  [370, 358, 184, 347, 271, 296, 295, 202, 193, 11, 10, 5],
  [370, 358, 362, 325, 159, 289, 288, 200, 193, 9],
  [370, 190, 366, 179, 304, 149, 144, 4],
  [370, 190, 181, 344, 170, 131, 243, 53, 11, 8, 9, 2],
  [370, 368, 187, 360, 143, 336, 45, 202, 104, 195, 11, 7, 2, 0],
  [370, 368, 184, 360, 317, 298, 224, 202, 106, 199, 192, 96, 10, 8, 4, 0],
  [370, 368, 182, 275, 135, 202, 106, 193, 10, 7, 2, 0],
  [370, 368, 186, 346, 322, 141, 298, 153, 121, 192, 10, 9, 3, 0],
  [370, 368, 180, 273, 296, 288, 120, 102, 11, 8, 4, 1],
  [370, 188, 186, 141, 155, 45, 203, 194, 192, 10, 8, 2, 6, 0],
  [370, 188, 360, 177, 168, 152, 289, 104, 193, 96, 9, 6],
  [370, 365, 346, 140, 168, 152, 202, 200, 99, 11],
  [370, 329, 262, 298, 154, 246, 199, 99, 8, 1],
  [370, 369, 183, 176, 128, 107, 199, 193, 5, 6],
  [370, 185, 346, 313, 148, 144, 103, 192, 96, 10, 8, 9],
  [370, 189, 327, 175, 337, 298, 296, 148, 106, 97, 10, 4, 1, 0],
  [370, 189, 361, 346, 238, 168, 152, 288, 240, 101, 102, 96, 10, 0],
  [370, 331, 346, 344, 336, 155, 98, 192, 96, 2, 6, 0],
  [370, 184, 181, 346, 322, 174, 168, 151, 107, 52, 8, 2, 6, 0],
  [370, 184, 360, 346, 266, 248, 202, 106, 198, 96, 7, 0],
  [370, 362, 346, 254, 38, 200, 192, 96, 10, 2, 6, 0],
  [370, 363, 176, 171, 155, 152, 288, 107, 200, 194, 192, 10, 8, 5, 7, 1],
  [370, 360, 271, 296, 111, 96, 9, 1],
  [358, 179, 260, 47, 61, 192, 8, 7, 6, 0],
  [190, 189, 179, 177, 339, 293, 40, 202, 100, 9],
  [190, 367, 360, 179, 170, 153, 145, 202, 106, 103, 97, 10, 5, 4],
  [190, 364, 183, 180, 346, 340, 169, 293, 241, 33, 11, 8, 6, 0],
  [190, 364, 274, 154, 153, 144, 202, 194, 2, 1],
  [190, 184, 346, 261, 248, 288, 59, 54, 8, 0],
  [190, 182, 346, 178, 343, 298, 293, 288, 107, 200, 102, 11, 10, 3],
  [190, 360, 179, 317, 312, 288, 202, 197, 196, 11, 7, 3],
  [368, 360, 347, 342, 248, 288, 105, 97, 11, 10, 3, 0],
  [332, 179, 140, 131, 144, 197, 196, 192, 96, 10, 5, 3],
  [365, 187, 172, 169, 298, 154, 148, 288, 144, 195, 11, 5, 1, 0],
  [365, 184, 360, 347, 340, 169, 299, 154, 291, 202, 105, 49, 4, 3],
  [365, 330, 341, 160, 149, 145, 203, 100, 10, 6, 1, 0],
  [365, 183, 347, 321, 299, 154, 149, 192, 10, 8, 4, 3],
  [365, 360, 347, 341, 170, 299, 154, 153, 147, 107, 197, 100, 192, 96, 10, 1],
  [281, 346, 178, 337, 288, 202, 197, 99, 96, 10, 5, 6],
  [188, 361, 341, 231, 292, 145, 203, 202, 105, 102, 10, 7, 4, 0],
  [333, 346, 176, 154, 292, 216, 100, 97, 11, 8, 7, 3],
  [185, 361, 346, 94, 82, 107, 105, 192, 96, 5, 1, 0],
  [367, 361, 173, 170, 299, 298, 290, 145, 202, 33, 10, 9, 2, 1],
  [367, 181, 179, 176, 299, 296, 127, 32, 48, 0],
  [364, 361, 347, 272, 299, 298, 40, 197, 103, 192, 10, 8, 7, 0],
  [364, 325, 177, 146, 202, 200, 98, 96, 9, 0],
  [364, 360, 346, 169, 299, 152, 291, 193, 8, 9, 1, 0],
  [364, 179, 149, 146, 101, 193, 96, 10, 8, 5, 7, 6],
  [362, 181, 179, 344, 175, 46, 203, 202, 104, 97, 11, 1],
  [363, 179, 166, 296, 79, 200, 196, 97, 96, 10, 7, 2],
  [186, 94, 295, 203, 200, 98, 192, 11, 6, 0],
  [361, 341, 174, 227, 294, 202, 57, 10, 9, 3],
  [360, 179, 344, 340, 299, 296, 292, 288, 107, 10, 8, 5, 9, 7, 2, 3]]

private def chk4 : PLift ((go 1 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1), (491, 1)] 16018632242235 32000352583680 493 0 wit4).isSome = true) := ⟨by decide +kernel⟩

private lemma main4 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1), (491, 1)] 493 0 1 :=
  run_sound chk4.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit5 : List (List ℕ) :=
  []

private def chk5 : PLift ((go 1 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1), (491, 2)] 7865148430937385 15712238159953920 493 0 wit5).isSome = true) := ⟨by decide +kernel⟩

private lemma main5 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1), (491, 2)] 493 0 1 :=
  run_sound chk5.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit6 : List (List ℕ) :=
  []

private def chk6 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 32624505585 65041367040 491 491 wit6).isSome = true) := ⟨by decide +kernel⟩

private lemma main6 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 491 491 2 :=
  run_sound chk6.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit7 : List (List ℕ) :=
  []

private def chk7 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 32624505585 65041367040 493 499 wit7).isSome = true) := ⟨by decide +kernel⟩

private lemma main7 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 493 499 2 :=
  run_sound chk7.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit8 : List (List ℕ) :=
  [[370, 358, 367, 361, 346, 322, 341, 337, 290, 73, 194, 192, 11, 7, 1, 0],
  [370, 358, 364, 360, 348, 347, 343, 337, 84, 290, 288, 240, 29, 10, 8, 5, 9, 7, 4, 2, 3, 0],
  [370, 358, 183, 269, 312, 289, 288, 194, 192, 6, 1, 0],
  [370, 358, 360, 348, 346, 344, 343, 298, 250, 297, 106, 192],
  [370, 368, 367, 361, 276, 340, 336, 155, 126, 194, 193, 11, 10, 2, 1, 0],
  [370, 368, 187, 360, 346, 343, 339, 298, 149, 288, 107, 192, 96, 7, 4, 0],
  [370, 368, 362, 346, 322, 343, 336, 312, 298, 152, 288, 144, 57, 11, 8, 2, 6, 0],
  [370, 368, 361, 180, 341, 298, 154, 107, 194, 192, 11, 1],
  [370, 332, 179, 234, 290, 202, 106, 52, 5, 3],
  [370, 284, 360, 274, 336, 168, 249, 200, 27, 5],
  [370, 188, 361, 180, 87, 296, 78, 200, 103, 192, 11, 7, 4, 0],
  [370, 365, 347, 233, 151, 202, 197, 193, 24, 0],
  [370, 185, 186, 344, 336, 312, 154, 290, 288, 144, 103, 10, 8, 5, 9, 7, 4, 1],
  [370, 369, 180, 343, 298, 152, 147, 200, 10, 8, 5, 7, 3, 0],
  [370, 333, 346, 344, 171, 119, 288, 202, 200, 19, 5, 2, 6, 0],
  [370, 189, 181, 346, 178, 172, 298, 81, 203, 55, 10, 4, 6, 0],
  [370, 367, 361, 347, 175, 84, 76, 22, 10, 8, 5, 9, 2, 1],
  [370, 367, 263, 336, 155, 290, 104, 194, 192, 10, 7, 2],
  [370, 283, 239, 171, 152, 147, 200, 99, 48, 3],
  [370, 184, 344, 174, 44, 216, 51, 11, 8, 9],
  [370, 183, 346, 176, 318, 149, 144, 104, 192, 10, 8, 5, 9, 7],
  [370, 181, 346, 344, 342, 298, 296, 294, 201, 30, 6, 0],
  [358, 275, 336, 154, 148, 145, 106, 199, 192, 11, 3, 0],
  [286, 361, 178, 174, 298, 295, 202, 201, 198, 192, 2, 1],
  [190, 367, 360, 180, 177, 171, 298, 65, 200, 194, 10, 8, 7, 6, 1, 0],
  [190, 367, 275, 266, 153, 288, 216, 10, 8, 2, 6, 0],
  [190, 364, 341, 169, 47, 207, 194, 11, 5, 6],
  [190, 184, 181, 323, 336, 298, 154, 241, 32, 192, 5, 1],
  [190, 362, 180, 94, 298, 45, 22, 10, 8, 7, 4, 0],
  [190, 363, 347, 316, 298, 154, 288, 60, 192, 96, 9, 2],
  [190, 347, 136, 154, 247, 197, 194, 10, 9, 6],
  [368, 181, 346, 178, 172, 336, 168, 293, 294, 107, 106, 98, 10, 8, 5, 9, 3, 0],
  [284, 360, 178, 235, 225, 144, 100, 96, 10, 8, 7, 6, 1, 0],
  [365, 184, 263, 133, 75, 57, 4, 1],
  [365, 330, 344, 168, 291, 201, 10, 3],
  [365, 183, 179, 341, 160, 148, 202, 30, 5, 6, 1, 0],
  [365, 360, 179, 272, 336, 298, 149, 145, 107, 197, 103, 96, 10, 4, 6, 0],
  [281, 180, 229, 129, 197, 196, 97, 96],
  [188, 347, 317, 212, 103, 10, 8, 7, 3, 0],
  [369, 181, 179, 340, 171, 118, 32, 96, 10, 8, 5, 7, 6, 0],
  [285, 347, 178, 174, 293, 148, 288, 202, 197, 103, 96, 10, 5, 6],
  [185, 186, 178, 177, 171, 155, 293, 148, 61, 96, 48, 10, 1, 0],
  [367, 361, 263, 169, 298, 294, 202, 196, 30, 1],
  [283, 179, 341, 162, 146, 240, 196, 99, 96, 8, 2, 1],
  [328, 173, 138, 45, 197, 98, 192, 10, 5, 6],
  [187, 360, 347, 170, 296, 125, 202, 197, 198, 96, 10, 8, 4, 1],
  [362, 346, 140, 46, 288, 23, 192, 10, 8, 9, 2, 1],
  [278, 176, 174, 84, 39, 101, 27, 5, 6, 0],
  [282, 346, 169, 168, 107, 58, 97, 8, 9, 0],
  [182, 347, 344, 340, 337, 46, 107, 101, 98, 192, 7, 6, 1, 0],
  [181, 268, 296, 151, 121, 28, 10, 2]]

private def chk8 : PLift ((go 1 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1), (499, 1)] 16279628286915 32520683520000 501 0 wit8).isSome = true) := ⟨by decide +kernel⟩

private lemma main8 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1), (499, 1)] 501 0 1 :=
  run_sound chk8.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit9 : List (List ℕ) :=
  []

private def chk9 : PLift ((go 1 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1), (499, 2)] 8123534515170585 16227886117847040 501 0 wit9).isSome = true) := ⟨by decide +kernel⟩

private lemma main9 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1), (499, 2)] 501 0 1 :=
  run_sound chk9.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit10 : List (List ℕ) :=
  []

private def chk10 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 32624505585 65041367040 499 499 wit10).isSome = true) := ⟨by decide +kernel⟩

private lemma main10 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 499 499 2 :=
  run_sound chk10.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit11 : List (List ℕ) :=
  []

private def chk11 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 32624505585 65041367040 501 503 wit11).isSome = true) := ⟨by decide +kernel⟩

private lemma main11 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 501 503 2 :=
  run_sound chk11.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit12 : List (List ℕ) :=
  [[370, 358, 362, 361, 360, 345, 299, 290, 288, 240, 202, 199, 195, 11, 8, 4, 1, 0],
  [370, 334, 360, 348, 346, 322, 141, 298, 295, 294, 202, 51, 10, 6, 1, 0],
  [370, 334, 346, 344, 336, 298, 116, 200, 27, 7, 1, 0],
  [370, 368, 331, 338, 336, 83, 288, 203, 101, 10, 8, 2],
  [370, 368, 280, 239, 299, 80, 288, 106, 50, 8, 7, 0],
  [370, 368, 327, 314, 77, 57, 8, 7, 1, 0],
  [370, 332, 360, 346, 344, 338, 336, 298, 154, 38, 20, 10, 8, 7, 3, 0],
  [370, 188, 363, 179, 336, 299, 245, 120, 193, 11, 8, 7, 1, 0],
  [370, 188, 361, 276, 338, 336, 299, 221, 202, 106, 55, 11, 10, 4, 1, 0],
  [370, 365, 279, 176, 267, 130, 202, 106, 56, 192, 1, 0],
  [370, 185, 186, 140, 83, 243, 202, 192, 11, 8, 2, 1],
  [370, 185, 276, 271, 155, 295, 288, 240, 106, 194, 192, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1, 0],
  [370, 189, 183, 346, 139, 224, 288, 202, 58, 97, 2, 1],
  [370, 189, 181, 346, 177, 47, 288, 107, 101, 51, 5, 0],
  [370, 367, 361, 180, 336, 264, 148, 202, 32, 96, 8, 2],
  [370, 283, 347, 177, 337, 71, 197, 96, 8, 9, 1, 0],
  [370, 187, 360, 346, 85, 223, 202, 103, 11, 10, 7, 3],
  [370, 364, 346, 322, 266, 46, 200, 194, 192, 48, 3, 0],
  [370, 282, 237, 298, 154, 148, 288, 107, 105, 96, 7, 3],
  [358, 262, 298, 154, 151, 288, 202, 104, 54, 10, 4, 1],
  [334, 360, 346, 178, 270, 290, 105, 97, 11, 9],
  [286, 361, 346, 310, 227, 288, 144, 200, 194, 48, 4, 3],
  [190, 367, 179, 172, 264, 151, 145, 58, 11, 0],
  [190, 364, 361, 236, 300, 288, 216, 193, 2, 1],
  [190, 364, 360, 348, 342, 336, 77, 202, 199, 97, 8, 7, 2, 0],
  [190, 184, 344, 337, 154, 291, 202, 106, 105, 97, 10, 7, 1, 0],
  [190, 278, 343, 83, 122, 100, 192, 10, 8, 5, 9, 7, 2, 3],
  [190, 363, 178, 172, 169, 298, 148, 288, 202, 106, 194, 96, 8, 7, 2, 0],
  [190, 360, 173, 155, 153, 289, 50, 8, 9, 1],
  [368, 181, 95, 339, 214, 144, 200, 10, 8, 5, 1, 0],
  [284, 181, 347, 269, 336, 168, 64, 193, 8, 2],
  [365, 184, 346, 341, 172, 130, 288, 106, 196, 99, 10, 8, 5, 9, 7, 4, 2, 3],
  [365, 363, 179, 341, 170, 298, 293, 294, 240, 57, 96, 8, 7, 6],
  [365, 181, 346, 166, 298, 297, 107, 197, 30, 5],
  [329, 179, 341, 342, 155, 246, 106, 102, 10, 5, 4, 0],
  [281, 179, 237, 154, 146, 106, 105, 96, 10, 8, 5, 0],
  [369, 181, 347, 274, 336, 155, 293, 109, 98, 10, 8, 5, 2, 0],
  [333, 347, 178, 342, 336, 73, 101, 99, 96, 10, 8, 4, 6, 0],
  [285, 179, 171, 155, 293, 148, 145, 196, 54, 9, 3, 0],
  [185, 360, 179, 178, 342, 83, 246, 202, 99, 10, 8, 5, 4, 1],
  [367, 182, 346, 140, 155, 145, 105, 97, 5, 6, 1, 0],
  [283, 323, 336, 71, 108, 96, 5, 0],
  [364, 346, 341, 91, 154, 148, 197, 100, 192, 10, 8, 5, 4, 0],
  [362, 276, 336, 155, 149, 150, 107, 101, 54, 9],
  [362, 340, 336, 168, 34, 8],
  [279, 173, 336, 298, 41, 100, 96, 10, 8, 6],
  [361, 347, 236, 252, 72, 198, 11, 10, 4, 3],
  [181, 179, 139, 296, 292, 203, 106, 104, 10, 9, 1, 0],
  [360, 346, 134, 149, 203, 106, 98, 96, 10, 8, 5, 7, 6, 0]]

private def chk12 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 32624505585 65041367040 503 509 wit12).isSome = true) := ⟨by decide +kernel⟩

private lemma main12 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 503 509 2 :=
  run_sound chk12.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit13 : List (List ℕ) :=
  [[370, 286, 360, 311, 336, 299, 248, 288, 36, 193, 192, 7, 2, 0],
  [370, 190, 360, 348, 89, 336, 312, 293, 289, 203, 199, 50, 5, 2, 1, 0],
  [370, 368, 184, 311, 85, 213, 194, 193, 11, 5, 2, 0],
  [370, 368, 366, 179, 90, 249, 58, 99, 48, 4, 6, 0],
  [370, 332, 272, 313, 290, 202, 194, 192, 96, 8, 7, 3],
  [370, 188, 361, 275, 338, 336, 251, 289, 199, 50, 1, 0],
  [370, 365, 351, 175, 298, 226, 59, 196, 192, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1, 0],
  [370, 365, 361, 238, 336, 292, 107, 97, 5, 6, 1, 0],
  [370, 281, 360, 276, 343, 87, 154, 288, 202, 194, 97, 8, 4, 3],
  [370, 333, 346, 322, 338, 296, 290, 288, 202, 58, 192, 6, 1, 0],
  [370, 189, 360, 276, 175, 298, 80, 288, 202, 106, 100, 10, 8, 5, 9, 7, 4, 3],
  [370, 367, 361, 346, 272, 336, 83, 147, 35, 193, 10, 8, 6, 0],
  [370, 367, 360, 347, 177, 298, 208, 194, 192, 96, 8, 9, 1, 0],
  [370, 187, 360, 276, 270, 116, 99, 5, 1, 0],
  [370, 184, 360, 276, 133, 220, 101, 49, 4, 1],
  [370, 362, 360, 94, 159, 150, 202, 101, 198, 2],
  [370, 278, 346, 322, 337, 153, 75, 99, 10, 8, 5, 9, 7, 3],
  [358, 179, 233, 251, 290, 107, 100, 10, 8, 7],
  [286, 360, 324, 337, 294, 105, 96, 11, 10, 7, 6, 0],
  [286, 179, 161, 295, 204, 192, 96, 10, 8, 7, 6, 0],
  [190, 187, 361, 176, 169, 81, 107, 53, 192, 10, 8, 5, 4, 3],
  [190, 328, 178, 172, 224, 106, 103, 193, 5, 2],
  [190, 184, 180, 177, 133, 288, 144, 199, 11, 10, 4, 0],
  [190, 362, 360, 178, 172, 336, 298, 152, 150, 203, 102, 11, 10, 7],
  [190, 183, 178, 259, 248, 288, 144, 105, 51, 8, 2, 1],
  [190, 360, 179, 235, 131, 202, 58, 193, 10, 8, 5, 3],
  [368, 282, 178, 270, 154, 112, 103, 99, 11, 7, 2, 0],
  [368, 360, 179, 94, 336, 298, 293, 75, 200, 192, 10, 8, 7, 1],
  [284, 360, 346, 177, 155, 248, 217, 100, 97, 11, 5, 0],
  [365, 326, 178, 343, 298, 293, 144, 201, 99, 10, 8, 5, 9, 1],
  [365, 361, 178, 316, 298, 154, 53, 96, 10, 8, 1, 0],
  [329, 322, 336, 155, 293, 288, 106, 100, 96, 10, 4, 0],
  [188, 180, 234, 245, 144, 106, 198, 192, 11, 10, 4, 3],
  [369, 181, 346, 341, 86, 154, 294, 107, 197, 196, 192, 11, 10, 3],
  [369, 269, 299, 42, 56, 9, 3, 0],
  [185, 183, 233, 228, 148, 107, 200, 96, 10, 8, 5, 4, 1, 0],
  [185, 346, 269, 299, 298, 288, 202, 197, 194, 8, 4, 0],
  [189, 186, 346, 340, 169, 84, 115, 104, 8, 9, 3, 0],
  [189, 347, 176, 336, 251, 122, 196, 26, 9, 3],
  [283, 347, 317, 299, 154, 294, 240, 196, 10, 8, 5, 9, 7, 4, 6, 0],
  [187, 347, 344, 169, 80, 203, 29, 10, 8, 5, 9, 7, 4, 2, 6, 1],
  [278, 346, 341, 342, 154, 153, 145, 203, 56, 11, 9, 2],
  [361, 341, 169, 155, 212, 202, 197, 55, 10, 8, 5, 9, 7, 0],
  [181, 179, 341, 342, 298, 80, 107, 106, 10, 8, 5, 9, 7, 4, 2, 1]]

private def chk13 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 32624505585 65041367040 509 521 wit13).isSome = true) := ⟨by decide +kernel⟩

private lemma main13 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 509 521 2 :=
  run_sound chk13.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit14 : List (List ℕ) :=
  [[370, 368, 283, 94, 85, 293, 289, 197, 11, 4],
  [370, 368, 346, 269, 132, 288, 203, 200, 194, 192, 96, 4],
  [370, 284, 360, 346, 238, 293, 288, 240, 58, 13, 3, 0],
  [370, 365, 277, 94, 90, 297, 288, 240, 200, 194, 193, 10, 7, 6],
  [370, 281, 360, 348, 346, 177, 336, 75, 202, 101, 193, 10, 8, 0],
  [370, 185, 238, 336, 298, 130, 59, 52, 11, 5, 1, 0],
  [370, 369, 338, 312, 147, 200, 26, 8, 9, 1],
  [370, 189, 360, 275, 172, 298, 247, 288, 22, 10, 8, 5, 4, 0],
  [370, 367, 176, 87, 64, 51, 10, 8, 2, 1],
  [370, 364, 360, 305, 82, 219, 55, 96, 5, 0],
  [370, 362, 360, 348, 178, 265, 149, 288, 240, 200, 49, 8, 1, 0],
  [370, 362, 179, 268, 227, 150, 107, 105, 48, 6, 1, 0],
  [370, 279, 346, 317, 298, 128, 288, 200, 194, 10, 8, 5, 4, 3],
  [370, 89, 148, 288, 107, 57, 192, 96, 10, 7, 2, 1],
  [334, 95, 175, 336, 168, 297, 202, 201, 25, 9],
  [286, 366, 344, 86, 290, 106, 194, 96, 8, 6, 1, 0],
  [190, 280, 360, 320, 336, 250, 146, 197, 96, 7, 1, 0],
  [190, 278, 95, 268, 153, 145, 202, 58, 192, 10, 5, 6, 1, 0],
  [190, 366, 346, 177, 337, 46, 202, 103, 192, 96, 10, 8, 4, 1],
  [190, 327, 236, 336, 154, 43, 34, 48, 4, 0],
  [190, 360, 179, 172, 296, 288, 59, 28, 8, 7, 2, 0],
  [368, 326, 178, 340, 168, 297, 288, 72, 199, 11, 10, 2],
  [368, 366, 179, 345, 336, 251, 75, 194, 11, 8, 9, 2],
  [356, 346, 339, 298, 77, 288, 107, 104, 96, 4],
  [284, 183, 180, 93, 336, 83, 294, 203, 193, 10, 8, 7, 2, 0],
  [284, 346, 94, 339, 292, 202, 106, 97, 10, 8, 9, 1],
  [365, 282, 262, 225, 144, 101, 11, 10, 4, 1],
  [365, 95, 171, 292, 72, 52, 10, 8, 5, 9, 2, 3],
  [281, 347, 177, 336, 131, 241, 104, 194, 8, 4, 1, 0],
  [369, 336, 298, 242, 202, 100, 10, 8, 5, 9, 7, 4, 3, 0],
  [185, 360, 347, 274, 90, 298, 41, 29, 3, 0],
  [189, 363, 178, 170, 298, 293, 146, 196, 192, 10, 8, 5, 9, 0],
  [189, 181, 346, 169, 250, 75, 56, 192, 11, 4, 6, 0],
  [189, 341, 171, 299, 293, 289, 201, 49, 8, 7],
  [364, 277, 273, 169, 155, 80, 202, 57, 192, 96, 4, 1],
  [328, 178, 91, 168, 148, 288, 101, 96, 8, 7, 3, 0],
  [184, 183, 179, 161, 225, 144, 200, 48, 7, 1],
  [278, 323, 336, 298, 249, 288, 106, 21, 10, 7],
  [282, 179, 273, 336, 298, 149, 288, 107, 105, 11, 7, 3],
  [371, 365, 182, 437, 432, 77, 144, 202, 98, 11, 8, 7, 3, 0],
  [552, 429, 491, 437, 433, 389, 342, 298, 96, 4, 6, 0]]

private def chk14 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 32624505585 65041367040 521 523 wit14).isSome = true) := ⟨by decide +kernel⟩

private lemma main14 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 521 523 2 :=
  run_sound chk14.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit15 : List (List ℕ) :=
  [[370, 332, 346, 343, 171, 80, 288, 240, 200, 54, 7, 6, 1, 0],
  [370, 188, 360, 276, 93, 298, 250, 45, 202, 199, 192, 2],
  [370, 365, 347, 340, 212, 202, 58, 193, 3, 0],
  [370, 281, 346, 273, 336, 84, 295, 216, 54, 10, 8, 9, 1, 0],
  [370, 333, 180, 340, 110, 102, 5, 6, 1, 0],
  [370, 285, 360, 276, 270, 295, 75, 202, 101, 193, 10, 3],
  [370, 367, 282, 346, 344, 338, 336, 117, 101, 11, 8, 0],
  [370, 283, 346, 94, 336, 298, 250, 247, 202, 198, 9, 0],
  [370, 280, 347, 264, 77, 144, 199, 27, 4, 0],
  [370, 362, 163, 149, 288, 240, 57, 192, 96, 10, 8, 9, 2, 1],
  [370, 366, 346, 178, 230, 296, 222, 201, 10, 8, 5, 6],
  [370, 181, 346, 176, 171, 288, 106, 54, 10, 8, 5, 9, 7, 4, 2, 3],
  [334, 360, 346, 274, 231, 81, 120, 192, 96, 5, 4, 0],
  [286, 330, 272, 265, 152, 42, 194, 48, 7, 0],
  [286, 186, 308, 298, 118, 202, 194, 10, 8, 5, 9, 2],
  [190, 184, 360, 346, 317, 168, 288, 59, 100, 49, 2, 1],
  [190, 282, 272, 171, 119, 202, 106, 103, 193, 2, 6, 0],
  [190, 186, 176, 90, 250, 294, 204, 10, 8, 5, 7, 3],
  [190, 277, 142, 336, 129, 202, 106, 199, 25, 4, 1, 0],
  [368, 184, 178, 88, 224, 59, 100, 10, 3, 0],
  [368, 182, 95, 171, 155, 153, 144, 192, 96, 10, 8, 7, 4, 0],
  [368, 363, 346, 178, 340, 168, 152, 110, 194, 1],
  [284, 279, 346, 344, 298, 77, 288, 144, 198, 192, 11, 8, 6, 0],
  [284, 181, 178, 172, 293, 242, 202, 192, 96, 10, 4, 1],
  [365, 362, 322, 336, 297, 288, 201, 192, 11, 5, 2, 3],
  [365, 183, 276, 343, 336, 298, 154, 246, 107, 104, 194, 10, 7, 3],
  [188, 360, 323, 155, 128, 202, 57, 192, 96, 7, 2, 1],
  [369, 183, 346, 176, 251, 124, 106, 103, 97, 8, 6, 0],
  [285, 360, 347, 274, 169, 132, 241, 104, 97, 10, 7, 6],
  [189, 182, 95, 168, 144, 106, 33, 10, 8, 7, 2, 1],
  [189, 361, 314, 154, 148, 288, 107, 101, 97, 10, 7, 1],
  [367, 276, 318, 293, 148, 240, 201, 51, 10, 8, 5, 0],
  [283, 360, 178, 141, 293, 246, 58, 54, 7, 1],
  [364, 263, 169, 77, 145, 106, 105, 97, 11, 2, 1, 0],
  [184, 183, 346, 273, 336, 154, 144, 196, 54, 6, 1, 0],
  [184, 360, 95, 339, 298, 80, 144, 202, 100, 192, 10, 8, 5, 9, 7, 4, 2, 6, 1, 0],
  [282, 346, 341, 336, 84, 81, 202, 106, 192, 11, 7, 6, 1, 0],
  [279, 166, 128, 197, 52, 24]]

private def chk15 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 32624505585 65041367040 523 541 wit15).isSome = true) := ⟨by decide +kernel⟩

private lemma main15 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 523 541 2 :=
  run_sound chk15.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit16 : List (List ℕ) :=
  [[370, 369, 360, 347, 237, 79, 288, 203, 31, 8, 1, 0],
  [370, 367, 282, 142, 336, 83, 81, 106, 192, 48, 7, 1],
  [370, 367, 275, 338, 251, 289, 202, 194, 11, 10, 2, 1],
  [370, 364, 360, 344, 138, 76, 58, 194, 5, 2, 6, 0],
  [370, 280, 360, 95, 319, 82, 74, 202, 106, 199, 195, 10, 9, 6],
  [370, 362, 343, 336, 84, 149, 194, 192, 96, 10, 9, 3],
  [370, 346, 322, 336, 264, 245, 241, 200, 99, 10, 8, 9, 6, 0],
  [286, 362, 360, 239, 336, 298, 82, 38, 197, 192, 12, 1],
  [286, 186, 346, 267, 298, 242, 203, 101, 97, 5, 2, 0],
  [286, 183, 178, 46, 288, 202, 106, 50, 10, 8],
  [190, 362, 337, 248, 241, 32, 10, 8, 7, 2],
  [190, 363, 305, 152, 42, 55, 10, 9, 2, 1],
  [190, 181, 346, 93, 336, 124, 202, 52, 48, 0],
  [190, 360, 346, 304, 148, 72, 19, 8, 1, 0],
  [368, 278, 344, 87, 296, 51, 10, 8, 9, 6],
  [368, 275, 89, 148, 144, 105, 192, 96, 4, 3],
  [332, 360, 346, 176, 315, 144, 103, 192, 10, 8, 5, 7, 4, 0],
  [284, 186, 179, 342, 153, 202, 105, 11, 10, 7, 4, 0],
  [284, 360, 346, 94, 86, 129, 202, 52, 192, 10, 8, 9, 6, 0],
  [365, 282, 346, 170, 154, 206, 53, 12],
  [365, 327, 89, 83, 242, 100, 192, 11, 8, 7, 1, 0],
  [281, 183, 257, 288, 107, 32, 192, 5, 6, 0],
  [281, 276, 341, 234, 293, 291, 202, 101, 193, 8, 9, 2],
  [369, 180, 88, 154, 288, 101, 192, 96, 8, 6, 1, 0],
  [185, 275, 172, 336, 155, 293, 243, 26, 4, 1],
  [189, 360, 275, 343, 251, 247, 288, 202, 106, 97, 10, 8, 2, 1],
  [283, 181, 272, 90, 250, 217, 57, 97, 10, 5, 4, 0],
  [187, 347, 166, 125, 202, 104, 100, 11, 5, 1],
  [184, 346, 341, 174, 154, 74, 106, 57, 11, 6],
  [282, 275, 304, 293, 150, 56, 96, 10, 8, 2, 6, 0],
  [183, 346, 160, 125, 107, 20, 4, 0],
  [360, 346, 175, 336, 154, 79, 240, 192, 48, 5, 1, 0]]

private def chk16 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 32624505585 65041367040 541 547 wit16).isSome = true) := ⟨by decide +kernel⟩

private lemma main16 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 541 547 2 :=
  run_sound chk16.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit17 : List (List ℕ) :=
  [[370, 367, 346, 343, 298, 249, 144, 26, 7, 3],
  [370, 364, 347, 338, 336, 83, 247, 288, 203, 101, 192, 8, 4, 0],
  [370, 362, 360, 346, 254, 244, 196, 192, 10, 7, 6, 0],
  [370, 278, 180, 338, 122, 197, 192, 96, 10, 8, 9, 6],
  [370, 361, 344, 87, 83, 122, 53, 192, 96, 10, 8, 5, 6, 0],
  [286, 362, 360, 323, 267, 250, 76, 288, 202, 106, 49, 10, 7, 2, 1, 0],
  [286, 186, 178, 336, 84, 221, 72, 195, 8, 7, 1, 0],
  [286, 347, 93, 264, 242, 202, 106, 53, 193, 10, 7, 6, 1, 0],
  [190, 366, 92, 85, 247, 288, 144, 194, 192, 96, 4, 1],
  [190, 361, 140, 251, 249, 288, 144, 192, 11, 8, 4, 0],
  [368, 364, 95, 177, 336, 83, 76, 144, 201, 4, 1, 0],
  [368, 184, 360, 94, 134, 296, 288, 240, 52, 10, 9, 3],
  [368, 362, 360, 276, 271, 85, 44, 104, 50, 2, 1, 0],
  [368, 360, 276, 305, 44, 202, 104, 198, 10, 8, 5, 9, 7, 4, 2, 6, 3, 0],
  [284, 279, 178, 266, 151, 72, 100, 11, 8, 7, 4, 0],
  [284, 349, 172, 84, 151, 240, 103, 192, 96, 10, 5, 6],
  [284, 274, 313, 76, 288, 106, 100, 48, 9, 2],
  [365, 279, 94, 266, 336, 288, 59, 57, 49, 48, 9, 1],
  [365, 346, 341, 85, 154, 147, 202, 58, 99, 1],
  [329, 179, 306, 244, 288, 107, 56, 49, 5, 6],
  [369, 360, 272, 342, 153, 120, 98, 192, 11, 5, 2, 1],
  [185, 277, 346, 340, 227, 58, 28, 10, 3, 0],
  [285, 178, 170, 131, 289, 202, 101, 99, 11, 1],
  [189, 360, 95, 266, 168, 221, 202, 106, 103, 51, 10, 8, 5, 9, 7, 3],
  [283, 360, 173, 336, 154, 220, 202, 104, 100, 10, 8, 5, 9, 7, 4, 6],
  [187, 143, 174, 153, 144, 106, 10, 9, 2, 1],
  [278, 347, 178, 250, 246, 144, 198, 10, 8, 5, 9, 7, 2, 3],
  [183, 347, 272, 135, 292, 145, 202, 104, 193, 7],
  [347, 91, 336, 208, 198, 96, 9, 2]]

private def chk17 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 32624505585 65041367040 547 557 wit17).isSome = true) := ⟨by decide +kernel⟩

private lemma main17 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 547 557 2 :=
  run_sound chk17.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit18 : List (List ℕ) :=
  [[370, 282, 346, 305, 293, 291, 202, 106, 197, 193, 192, 2],
  [370, 347, 337, 248, 242, 240, 55, 192, 96, 10, 8, 9, 6, 0],
  [334, 360, 348, 346, 142, 299, 74, 202, 57, 51, 10, 2, 1, 0],
  [286, 362, 360, 348, 346, 269, 313, 81, 288, 202, 106, 57, 192, 96, 10, 8, 7, 0],
  [286, 277, 274, 338, 264, 292, 288, 49, 8, 7, 3, 0],
  [190, 349, 337, 250, 218, 53, 10, 8, 5, 9, 2, 0],
  [368, 187, 180, 235, 47, 75, 22, 10, 6, 0],
  [368, 364, 346, 274, 339, 151, 202, 192, 11, 8, 7, 2],
  [368, 362, 360, 275, 273, 169, 79, 202, 58, 192, 11, 5, 4, 0],
  [368, 282, 272, 85, 298, 247, 200, 10, 8, 5, 9, 7, 4, 1],
  [368, 277, 346, 344, 336, 152, 73, 202, 56, 10, 8, 5, 9, 7, 4, 2, 6, 0],
  [368, 360, 346, 176, 336, 168, 81, 202, 101, 192, 96, 8, 2, 3],
  [284, 361, 270, 298, 82, 242, 202, 199, 96, 5],
  [188, 277, 178, 266, 298, 128, 56, 48, 8, 0],
  [188, 360, 346, 178, 170, 82, 146, 106, 52, 10, 8, 5, 9, 7, 6, 0],
  [329, 95, 273, 84, 150, 104, 51, 10, 8, 5, 7, 3],
  [281, 181, 346, 173, 336, 82, 147, 202, 55, 192, 11, 10, 7, 2],
  [369, 180, 273, 336, 297, 100, 10, 8, 2, 1],
  [333, 275, 340, 228, 242, 72, 33, 10, 8, 5, 2, 1],
  [189, 277, 250, 145, 199, 192, 7, 2, 1, 0],
  [189, 233, 155, 244, 288, 202, 101, 51, 9, 0],
  [283, 277, 346, 237, 298, 149, 145, 58, 98, 96, 8, 3],
  [364, 346, 321, 298, 124, 106, 196, 192, 10, 9, 1, 0],
  [362, 346, 89, 337, 226, 288, 101, 51, 2, 0],
  [186, 91, 298, 77, 240, 31, 10, 8, 5, 7, 6, 0]]

private def chk18 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 32624505585 65041367040 557 563 wit18).isSome = true) := ⟨by decide +kernel⟩

private lemma main18 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 557 563 2 :=
  run_sound chk18.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit19 : List (List ℕ) :=
  [[286, 280, 360, 346, 274, 339, 298, 81, 240, 20, 8, 7, 2, 0],
  [286, 362, 325, 89, 298, 293, 243, 202, 105, 5, 2, 0],
  [286, 282, 276, 269, 264, 241, 58, 193, 96, 6],
  [190, 360, 275, 316, 298, 76, 203, 17, 10, 8, 2, 3],
  [368, 364, 360, 346, 94, 338, 46, 200, 194, 10, 8, 5, 9, 7, 4, 1],
  [368, 362, 277, 336, 298, 77, 240, 199, 192, 9, 6, 0],
  [368, 362, 276, 91, 298, 247, 288, 203, 192, 6, 1, 0],
  [368, 363, 89, 242, 107, 100, 11, 8, 7, 3],
  [368, 346, 344, 85, 82, 76, 59, 54, 5, 0],
  [284, 278, 360, 137, 228, 246, 202, 199, 192, 10, 7, 2, 1, 0],
  [284, 354, 171, 152, 201, 99, 10, 8, 2, 0],
  [188, 361, 275, 136, 46, 240, 55, 5, 1, 0],
  [281, 186, 239, 85, 240, 104, 54, 96, 4, 3],
  [281, 279, 345, 298, 81, 144, 51, 8, 9, 3],
  [281, 360, 346, 166, 155, 222, 34, 10, 8, 0],
  [333, 95, 268, 336, 83, 247, 202, 106, 199, 10, 7, 1],
  [285, 360, 95, 338, 226, 73, 106, 97, 10, 8, 5, 9, 7, 3],
  [285, 345, 250, 148, 107, 105, 192, 10, 8, 7],
  [367, 299, 240, 98, 192, 10, 8, 1],
  [283, 360, 178, 314, 154, 289, 59, 52, 6, 0],
  [328, 178, 86, 155, 151, 100, 10, 7, 3, 0],
  [362, 347, 177, 264, 293, 38, 104, 50, 10, 8, 7, 2, 1, 0],
  [183, 95, 93, 83, 220, 34, 192, 10, 7, 2, 1, 0]]

private def chk19 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 32624505585 65041367040 563 569 wit19).isSome = true) := ⟨by decide +kernel⟩

private lemma main19 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 563 569 2 :=
  run_sound chk19.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit20 : List (List ℕ) :=
  [[286, 278, 341, 298, 293, 75, 23, 192, 11, 7, 2, 1],
  [286, 360, 348, 272, 86, 119, 37, 199, 195, 10, 4, 0],
  [368, 364, 276, 344, 87, 244, 35, 195, 7, 2, 1, 0],
  [368, 362, 360, 276, 272, 315, 69, 57, 99, 4, 6, 0],
  [368, 282, 346, 317, 245, 288, 203, 57, 99, 10, 7, 6],
  [368, 279, 346, 140, 264, 248, 242, 52, 192, 11, 8, 2, 6, 0],
  [356, 94, 169, 292, 72, 57, 97, 0],
  [284, 282, 276, 344, 227, 121, 54, 48, 4, 1],
  [284, 361, 275, 174, 82, 242, 240, 58, 193, 11, 10, 9, 1, 0],
  [284, 360, 348, 93, 336, 250, 73, 58, 98, 10, 8, 5, 9, 7, 4, 2, 6, 1],
  [329, 276, 319, 250, 151, 59, 199, 192, 10, 7, 1, 0],
  [281, 239, 168, 147, 202, 104, 192, 96, 10, 5, 4, 0],
  [369, 180, 338, 47, 37, 100, 48, 7, 1, 0],
  [185, 180, 338, 336, 41, 202, 200, 102, 7, 2],
  [285, 346, 176, 264, 248, 109, 15, 2, 1, 0],
  [189, 344, 266, 83, 223, 202, 106, 97, 10, 9],
  [367, 181, 346, 92, 47, 243, 32, 8, 2, 3],
  [364, 239, 270, 146, 202, 103, 49, 10, 5, 2, 6, 0],
  [280, 180, 341, 157, 147, 202, 52, 192, 4, 1],
  [362, 274, 256, 244, 107, 48, 8, 4, 1, 0],
  [279, 274, 338, 155, 45, 202, 58, 192, 10, 8, 7, 6, 1, 0],
  [286, 275, 89, 87, 82, 242, 288, 202, 106, 30, 8, 4, 1, 0],
  [368, 280, 360, 348, 135, 77, 219, 57, 49, 9],
  [368, 362, 344, 87, 82, 290, 202, 106, 57, 97, 3, 0],
  [368, 279, 94, 232, 248, 75, 202, 56, 51, 11, 8, 9, 3, 0],
  [368, 277, 142, 336, 82, 202, 50, 8, 4, 0],
  [284, 362, 347, 93, 135, 76, 288, 202, 53, 11, 8, 2, 6, 0],
  [284, 363, 340, 250, 53, 11, 7, 2, 1, 0],
  [284, 360, 276, 94, 336, 131, 246, 200, 194, 10, 8, 5, 9, 7, 2, 0],
  [284, 95, 134, 81, 73, 202, 57, 49, 2, 1],
  [281, 282, 346, 178, 313, 79, 240, 57, 49, 10, 5, 2, 6, 0],
  [369, 346, 344, 227, 75, 58, 193, 10],
  [333, 272, 313, 242, 240, 200, 49, 10, 8, 5, 9, 0],
  [285, 277, 346, 260, 149, 288, 34, 192, 11, 7, 1, 0],
  [189, 181, 137, 298, 45, 106, 15, 2, 1, 0],
  [367, 360, 276, 344, 336, 299, 290, 202, 57, 11],
  [367, 275, 237, 155, 247, 288, 202, 200, 10, 8, 5, 9, 7, 4, 2, 6, 1, 0],
  [280, 360, 275, 271, 336, 132, 206, 53, 97, 10, 8, 6],
  [184, 276, 94, 336, 298, 292, 98, 11, 8, 7, 3, 0],
  [278, 272, 162, 294, 106, 193, 10, 6, 1, 0],
  [277, 343, 336, 251, 295, 72, 53, 48, 7, 0]]

private def chk20 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 32624505585 65041367040 569 577 wit20).isSome = true) := ⟨by decide +kernel⟩

private lemma main20 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 569 577 2 :=
  run_sound chk20.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit21 : List (List ℕ) :=
  [[368, 326, 94, 266, 242, 72, 21, 2],
  [368, 361, 276, 175, 80, 73, 202, 200, 18, 7],
  [332, 360, 88, 336, 248, 111, 55, 192, 96, 6],
  [284, 362, 347, 309, 249, 288, 201, 10, 8, 2],
  [284, 327, 272, 134, 249, 202, 106, 51, 48, 0],
  [284, 346, 175, 298, 226, 72, 56, 54, 192, 2, 6, 0],
  [188, 95, 93, 252, 240, 52, 192, 96, 10, 9],
  [365, 360, 274, 232, 127, 58, 10, 2, 6, 0],
  [281, 360, 344, 306, 247, 75, 52, 10, 8, 9, 3, 0],
  [285, 360, 324, 265, 298, 82, 76, 288, 59, 103, 192, 8, 9, 3],
  [285, 275, 270, 251, 147, 53, 10, 8, 9, 2],
  [189, 180, 92, 336, 299, 289, 202, 200, 11, 6, 1, 0],
  [367, 347, 175, 298, 77, 288, 202, 192, 11, 9, 2, 1],
  [283, 180, 140, 248, 289, 202, 106, 55, 192, 10],
  [364, 360, 346, 269, 265, 83, 291, 53, 49, 10, 4, 1],
  [278, 360, 346, 265, 148, 72, 201, 193, 4, 3],
  [282, 346, 177, 84, 249, 202, 58, 100, 10, 9],
  [181, 269, 85, 245, 145, 202, 104, 51, 8, 6, 1, 0],
  [284, 278, 360, 95, 91, 299, 81, 288, 202, 200, 10, 8, 5, 6, 1, 0],
  [284, 361, 275, 92, 87, 251, 77, 288, 72, 200, 193, 4, 6, 0],
  [284, 360, 348, 266, 336, 250, 79, 72, 56, 50, 192, 1],
  [365, 360, 276, 272, 306, 81, 123, 55, 24, 6],
  [281, 282, 360, 274, 88, 298, 221, 59, 52, 192, 96, 8, 7, 2],
  [281, 361, 275, 176, 131, 219, 56, 193, 11, 10, 7, 6],
  [281, 360, 348, 272, 266, 298, 76, 202, 200, 198, 192, 6],
  [285, 360, 141, 82, 246, 107, 192, 48, 5, 0],
  [367, 95, 173, 228, 202, 56, 54, 10, 4, 1],
  [283, 361, 143, 90, 149, 72, 55, 11, 10, 4, 1, 0],
  [283, 347, 337, 83, 247, 241, 55, 10, 8, 5, 9, 7, 1, 0],
  [280, 360, 346, 165, 249, 288, 72, 56, 98, 48, 8, 7],
  [362, 343, 336, 84, 245, 246, 57, 99, 8, 7],
  [278, 275, 92, 298, 125, 59, 201, 99, 10, 8, 5, 9, 1, 0],
  [371, 460, 277, 442, 235, 82, 384, 202, 106, 195, 48, 9, 6, 0],
  [276, 426, 137, 319, 298, 104, 98, 6],
  [365, 361, 346, 233, 298, 248, 74, 240, 199, 49, 10, 3],
  [365, 360, 347, 313, 79, 240, 34, 192, 10, 8, 7, 0],
  [281, 282, 360, 346, 273, 313, 249, 243, 199, 192, 96, 10, 9, 1],
  [281, 360, 348, 273, 267, 82, 43, 202, 50, 96, 11, 4],
  [333, 346, 237, 227, 241, 59, 197, 192, 10, 8, 5, 9, 7, 4, 2, 6, 1, 0],
  [285, 186, 268, 250, 242, 202, 57, 48, 6, 0],
  [367, 277, 346, 233, 41, 58, 25, 1],
  [283, 307, 79, 73, 101, 49, 10, 8, 5, 9, 2, 0],
  [364, 91, 131, 241, 29, 10, 8, 7, 3, 0],
  [280, 239, 155, 290, 59, 199, 96, 0],
  [278, 360, 273, 85, 226, 59, 29, 10, 8, 5, 2, 0],
  [279, 94, 47, 288, 72, 201, 99, 8, 7, 0],
  [277, 346, 94, 298, 297, 200, 192, 48, 8, 2, 6, 0]]

private def chk21 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 32624505585 65041367040 577 599 wit21).isSome = true) := ⟨by decide +kernel⟩

private lemma main21 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 577 599 2 :=
  run_sound chk21.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit22 : List (List ℕ) :=
  [[369, 282, 360, 346, 272, 88, 251, 249, 241, 197, 192, 96, 10, 4, 1, 0],
  [369, 360, 324, 85, 298, 293, 288, 204, 192, 10, 8, 7, 4, 0],
  [285, 363, 322, 300, 241, 29, 11, 8, 2, 0],
  [285, 360, 348, 344, 318, 209, 57, 192, 10, 8, 2, 1],
  [285, 275, 92, 174, 45, 202, 51, 11, 8, 7],
  [283, 277, 238, 155, 288, 72, 98, 5, 3, 0],
  [184, 347, 258, 56, 98, 10, 8, 3],
  [362, 360, 272, 336, 44, 202, 200, 50, 8, 9, 1, 0],
  [366, 346, 92, 337, 298, 80, 240, 200, 99, 8, 4, 1],
  [361, 238, 168, 67, 54, 192, 8, 9, 1, 0],
  [369, 346, 272, 338, 85, 82, 244, 202, 106, 196, 7, 6],
  [285, 361, 347, 314, 246, 200, 194, 48, 8, 7, 3, 0],
  [285, 275, 92, 303, 242, 202, 200, 54, 5, 2, 6, 0],
  [367, 363, 343, 337, 78, 58, 55, 11, 8, 7],
  [283, 276, 344, 338, 83, 295, 240, 106, 51, 7, 6, 0],
  [362, 276, 320, 83, 113, 202, 51, 11, 5, 1],
  [366, 360, 167, 85, 296, 290, 288, 58, 10, 8, 5, 9, 1, 0],
  [282, 346, 173, 336, 295, 289, 202, 101, 192, 96, 10, 4],
  [360, 275, 268, 85, 298, 295, 75, 103, 192, 11, 8, 9, 1, 0],
  [367, 327, 235, 82, 76, 216, 54, 11, 8, 7, 4, 0],
  [367, 360, 276, 136, 250, 72, 57, 193, 11, 2],
  [367, 346, 271, 300, 288, 59, 55, 97, 7, 0],
  [280, 276, 272, 265, 298, 296, 288, 202, 55, 192, 11, 8, 2, 1],
  [186, 237, 84, 125, 72, 201, 51, 10, 7, 6, 1, 0],
  [183, 176, 264, 127, 56, 10, 8, 9, 1, 0],
  [276, 344, 300, 289, 55, 192, 10, 8, 9, 0],
  [283, 360, 348, 346, 270, 299, 290, 72, 200, 10, 9, 6],
  [283, 347, 91, 85, 248, 42, 56, 194, 192, 11, 8, 1],
  [366, 275, 272, 251, 290, 59, 56, 194, 192, 5, 1, 0],
  [95, 343, 84, 290, 288, 59, 56, 51, 96, 4, 1, 0],
  [280, 360, 348, 346, 270, 264, 290, 288, 60, 192, 10, 8, 5, 3],
  [279, 276, 271, 84, 116, 201, 192, 48, 3, 0],
  [361, 270, 299, 41, 59, 56, 11, 8, 9, 1]]

private def chk22 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 32624505585 65041367040 599 0 wit22).isSome = true) := ⟨by decide +kernel⟩

private lemma main22 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 1)] 599 0 2 :=
  run_sound chk22.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit23 : List (List ℕ) :=
  [[539, 533, 133, 482, 440, 103, 14, 2],
  [271, 264, 489, 445, 40, 290, 49, 4]]

private def chk23 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 2)] 15627138175215 31154950315008 481 499 wit23).isSome = true) := ⟨by decide +kernel⟩

private lemma main23 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 2)] 481 499 2 :=
  run_sound chk23.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit24 : List (List ℕ) :=
  []

private def chk24 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 2)] 15627138175215 31154950315008 499 521 wit24).isSome = true) := ⟨by decide +kernel⟩

private lemma main24 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 2)] 499 521 2 :=
  run_sound chk24.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit25 : List (List ℕ) :=
  [[552, 538, 532, 135, 187, 437, 432, 298, 154, 150, 10, 8, 3, 0]]

private def chk25 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 2)] 15627138175215 31154950315008 521 547 wit25).isSome = true) := ⟨by decide +kernel⟩

private lemma main25 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 2)] 521 547 2 :=
  run_sound chk25.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit26 : List (List ℕ) :=
  [[274, 265, 131, 391, 346, 160, 53, 144, 10, 6],
  [538, 269, 409, 394, 120, 100, 154, 288, 144, 8, 1, 0]]

private def chk26 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 2)] 15627138175215 31154950315008 547 569 wit26).isSome = true) := ⟨by decide +kernel⟩

private lemma main26 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 2)] 547 569 2 :=
  run_sound chk26.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit27 : List (List ℕ) :=
  [[552, 142, 487, 241, 340, 192, 149, 289, 10, 7, 4, 0],
  [143, 411, 251, 217, 77, 290, 10, 8, 5, 9, 4, 3],
  [538, 535, 528, 131, 127, 121, 106, 432, 72, 51, 10, 8, 5, 9, 2, 1]]

private def chk27 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 2)] 15627138175215 31154950315008 569 0 wit27).isSome = true) := ⟨by decide +kernel⟩

private lemma main27 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (479, 2)] 569 0 2 :=
  run_sound chk27.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit28 : List (List ℕ) :=
  []

private def chk28 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 68109615 135502848 469 479 wit28).isSome = true) := ⟨by decide +kernel⟩

private lemma main28 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 469 479 3 :=
  run_sound chk28.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit29 : List (List ℕ) :=
  []

private def chk29 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 68109615 135502848 481 487 wit29).isSome = true) := ⟨by decide +kernel⟩

private lemma main29 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 481 487 3 :=
  run_sound chk29.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit30 : List (List ℕ) :=
  [[370, 358, 367, 366, 347, 340, 336, 312, 298, 250, 38, 200, 199, 193, 10, 5, 2, 3],
  [370, 358, 367, 361, 237, 298, 250, 295, 289, 288, 202, 197, 192, 96, 10, 8, 7, 6, 1, 0],
  [370, 358, 364, 360, 348, 346, 338, 85, 290, 203, 202, 11, 8, 7, 2, 1],
  [370, 358, 361, 360, 343, 339, 228, 288, 200, 194, 193, 10, 8, 5, 4, 1],
  [370, 358, 360, 180, 340, 299, 46, 288, 203, 193, 192, 10, 5, 2, 1, 0],
  [370, 368, 367, 361, 346, 322, 319, 132, 290, 289, 194, 10, 8, 6, 1, 0],
  [370, 368, 187, 347, 272, 296, 124, 200, 196, 192, 96, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1, 0],
  [370, 368, 362, 134, 298, 225, 216, 196, 192, 48, 3, 0],
  [370, 368, 361, 346, 322, 131, 146, 203, 103, 49],
  [370, 332, 360, 233, 336, 296, 147, 202, 106, 194, 10, 9, 3, 0],
  [370, 188, 182, 347, 344, 245, 202, 200, 194, 192, 96, 10, 8, 2],
  [370, 188, 361, 346, 140, 336, 252, 288, 240, 200, 194, 192, 96, 10, 8, 5, 7, 1],
  [370, 365, 346, 141, 336, 41, 203, 103, 193, 1],
  [370, 185, 363, 236, 169, 288, 120, 102, 7, 2, 1, 0],
  [370, 369, 346, 176, 315, 154, 40, 202, 20, 4, 1, 0],
  [370, 333, 346, 322, 337, 295, 288, 240, 200, 97, 10, 8, 5, 9, 7, 6, 1, 0],
  [370, 189, 360, 348, 346, 342, 336, 295, 288, 144, 104, 194, 192, 10, 8, 5, 9, 7, 2, 3],
  [370, 367, 361, 346, 337, 155, 220, 202, 106, 101, 99, 10, 8, 5, 6, 0],
  [370, 367, 344, 342, 227, 289, 202, 34, 192, 10, 8, 5, 7, 2],
  [370, 187, 183, 178, 171, 130, 288, 202, 106, 33, 10, 8, 5, 9, 7, 4],
  [370, 362, 360, 347, 153, 288, 144, 104, 28, 10, 7, 2],
  [370, 361, 143, 336, 312, 297, 288, 144, 34, 10, 7, 0],
  [370, 360, 348, 89, 154, 124, 202, 104, 193, 11, 5, 4],
  [358, 142, 168, 45, 202, 106, 21, 3],
  [334, 346, 161, 226, 216, 194, 11, 8, 7, 3],
  [190, 367, 360, 346, 177, 171, 298, 74, 11, 8, 7, 1],
  [190, 367, 178, 339, 228, 151, 288, 106, 198, 96, 8, 7, 4, 0],
  [190, 187, 178, 338, 227, 64, 199, 97, 11, 4],
  [190, 184, 181, 178, 172, 169, 155, 148, 145, 202, 106, 31, 10, 7, 2, 1],
  [190, 362, 346, 341, 172, 153, 202, 106, 97, 96, 5, 4],
  [190, 363, 346, 336, 168, 154, 43, 197, 52, 5, 1, 0],
  [190, 322, 336, 148, 288, 107, 197, 97, 10, 8, 7, 0],
  [368, 360, 347, 238, 132, 202, 19, 6],
  [365, 280, 338, 129, 144, 196, 7, 3],
  [365, 184, 178, 171, 298, 130, 288, 19, 8, 6, 1, 0],
  [365, 182, 347, 173, 133, 210, 103, 11, 7, 6, 1, 0],
  [365, 183, 173, 169, 148, 288, 202, 196, 26, 9, 3, 0],
  [365, 360, 345, 293, 124, 197, 100, 193, 7, 3],
  [188, 361, 137, 155, 292, 147, 202, 52, 9, 1],
  [188, 346, 173, 171, 292, 288, 60, 10, 8, 5, 7, 0],
  [369, 360, 347, 236, 133, 125, 107, 198, 11, 8, 4, 0],
  [185, 182, 346, 140, 336, 154, 129, 101, 192, 10, 8, 5, 1, 0],
  [185, 361, 347, 346, 169, 298, 145, 202, 196, 102, 10, 8, 5, 9, 6, 0],
  [367, 361, 344, 230, 153, 288, 106, 103, 10, 8, 9, 0],
  [364, 186, 179, 343, 155, 219, 197, 99, 11, 8, 6, 0],
  [187, 181, 346, 142, 299, 293, 147, 202, 97, 96, 10, 8],
  [187, 360, 238, 169, 168, 43, 106, 201, 96, 10, 8, 2],
  [326, 346, 93, 290, 288, 200, 196, 11, 8, 7, 2, 0],
  [366, 324, 162, 294, 202, 101, 98, 97, 10, 8, 2, 1],
  [182, 360, 238, 169, 227, 145, 107, 98, 192, 96, 5, 1],
  [182, 143, 174, 131, 246, 101, 11, 8, 2, 0],
  [360, 238, 169, 227, 290, 202, 12, 1]]

private def chk30 : PLift ((go 1 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1), (491, 1)] 16286166809955 32533691793408 493 0 wit30).isSome = true) := ⟨by decide +kernel⟩

private lemma main30 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1), (491, 1)] 493 0 1 :=
  run_sound chk30.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit31 : List (List ℕ) :=
  []

private def chk31 : PLift ((go 1 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1), (491, 2)] 7996507903687905 15974108795953152 493 0 wit31).isSome = true) := ⟨by decide +kernel⟩

private lemma main31 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1), (491, 2)] 493 0 1 :=
  run_sound chk31.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit32 : List (List ℕ) :=
  []

private def chk32 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 33169382505 66125389824 489 491 wit32).isSome = true) := ⟨by decide +kernel⟩

private lemma main32 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 489 491 2 :=
  run_sound chk32.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit33 : List (List ℕ) :=
  []

private def chk33 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 33169382505 66125389824 493 499 wit33).isSome = true) := ⟨by decide +kernel⟩

private lemma main33 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 493 499 2 :=
  run_sound chk33.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit34 : List (List ℕ) :=
  [[370, 358, 328, 346, 273, 298, 295, 291, 203, 202, 198, 8, 7, 2, 1, 0],
  [370, 358, 366, 347, 343, 135, 79, 197, 194, 192, 11, 9, 3, 0],
  [370, 286, 360, 322, 253, 38, 196, 10, 8, 5, 9, 2],
  [370, 190, 361, 346, 322, 92, 299, 296, 295, 202, 106, 201, 10, 8, 1, 0],
  [370, 368, 352, 341, 313, 293, 107, 199, 11, 10, 2, 1],
  [370, 368, 362, 237, 298, 293, 217, 199, 51, 5, 2, 1],
  [370, 356, 319, 168, 290, 202, 196, 6],
  [370, 188, 363, 236, 155, 288, 202, 200, 194, 10, 8, 5, 9, 7],
  [370, 188, 274, 298, 79, 201, 96, 2, 1, 0],
  [370, 365, 279, 259, 221, 288, 200, 11, 7, 0],
  [370, 329, 360, 179, 343, 336, 152, 243, 29, 192, 10, 8, 5, 7, 3, 0],
  [370, 185, 346, 343, 303, 146, 202, 106, 199, 193, 10, 5, 2, 3],
  [370, 189, 361, 346, 238, 296, 290, 288, 23, 192, 96, 8, 7, 2],
  [370, 367, 327, 173, 336, 154, 146, 203, 100, 192, 48, 6, 1, 0],
  [370, 367, 361, 274, 336, 149, 147, 106, 97, 5, 3, 0],
  [370, 187, 361, 346, 178, 169, 224, 203, 57, 10, 8, 5, 7, 6],
  [370, 328, 346, 322, 338, 336, 298, 152, 146, 35, 192, 96, 9, 6],
  [370, 184, 346, 94, 336, 215, 288, 35, 192, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1, 0],
  [370, 362, 360, 176, 170, 296, 218, 202, 200, 99, 10, 8, 5, 9, 7, 4, 2, 1],
  [370, 360, 166, 131, 145, 100, 48, 1],
  [286, 360, 179, 343, 228, 147, 202, 106, 98, 11, 8, 6, 1, 0],
  [286, 236, 133, 297, 288, 106, 199, 25, 5, 1],
  [190, 283, 236, 336, 312, 150, 202, 106, 194, 96, 8, 6],
  [190, 364, 360, 178, 84, 150, 36, 192, 2, 0],
  [190, 184, 181, 320, 336, 295, 107, 105, 30, 1],
  [190, 184, 360, 142, 229, 151, 36, 194, 192, 10, 8, 5, 9, 7, 6, 0],
  [190, 363, 341, 338, 298, 153, 288, 200, 10, 8, 4, 3],
  [190, 349, 339, 70, 202, 106, 98, 9],
  [368, 366, 360, 318, 294, 288, 102, 7, 1, 0],
  [368, 361, 345, 155, 153, 39, 198, 192, 10, 8, 5, 9, 7, 4, 2, 1],
  [332, 178, 342, 168, 153, 145, 202, 200, 192, 10, 8, 5, 9, 3],
  [365, 184, 179, 320, 336, 131, 202, 106, 105, 11, 10, 7, 3, 0],
  [365, 279, 254, 122, 106, 100, 192, 24, 3, 0],
  [365, 178, 177, 229, 295, 34, 10, 8, 5, 9, 7, 4, 2, 1],
  [281, 178, 172, 155, 145, 106, 105, 193, 7, 0],
  [369, 183, 179, 94, 298, 219, 104, 97, 3, 0],
  [369, 360, 179, 178, 336, 299, 114, 198, 192, 10, 8, 2, 6, 0],
  [185, 279, 231, 41, 72, 96, 10, 6],
  [185, 360, 347, 341, 172, 336, 84, 219, 34, 96, 10, 6, 1, 0],
  [189, 182, 179, 341, 258, 292, 145, 108, 10, 8, 7, 6, 1, 0],
  [189, 181, 179, 172, 336, 168, 124, 106, 196, 102, 8, 7, 4, 0],
  [367, 346, 272, 152, 60, 97, 11, 5, 2, 3],
  [328, 143, 169, 299, 118, 107, 197, 98, 96, 8, 9, 2],
  [362, 360, 312, 147, 202, 53, 10, 7, 6, 0],
  [186, 180, 299, 41, 106, 103, 97, 10, 4, 3],
  [361, 347, 88, 293, 146, 107, 99, 10, 2, 0],
  [275, 533, 265, 491, 358, 394, 389, 293, 100, 288, 10, 5, 2, 0]]

private def chk34 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 33169382505 66125389824 499 503 wit34).isSome = true) := ⟨by decide +kernel⟩

private lemma main34 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 499 503 2 :=
  run_sound chk34.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit35 : List (List ℕ) :=
  [[370, 358, 361, 233, 47, 294, 196, 192, 10, 7, 2, 1],
  [370, 190, 347, 314, 292, 199, 192, 11, 4, 0],
  [370, 368, 367, 366, 347, 142, 296, 288, 106, 11, 2, 1],
  [370, 368, 362, 360, 346, 92, 295, 72, 102, 7, 4, 0],
  [370, 368, 183, 178, 131, 219, 201, 192, 11, 9, 1, 0],
  [370, 188, 363, 346, 322, 343, 267, 115, 197, 102, 5, 2, 1, 0],
  [370, 188, 346, 322, 175, 132, 219, 193, 11, 10, 2, 1],
  [370, 365, 360, 180, 314, 298, 128, 288, 202, 200, 194, 97, 8, 3],
  [370, 365, 175, 336, 298, 225, 144, 57, 6, 0],
  [370, 185, 361, 263, 336, 168, 295, 243, 105, 5, 3, 0],
  [370, 189, 361, 143, 170, 298, 149, 202, 106, 199, 99, 8, 4, 1],
  [370, 367, 363, 176, 85, 295, 145, 104, 192, 7, 3, 0],
  [370, 367, 178, 318, 296, 290, 107, 195, 10, 8, 5, 7, 3, 0],
  [370, 283, 346, 342, 132, 76, 202, 105, 4, 3],
  [370, 328, 179, 152, 39, 32, 10, 8, 5, 6, 1, 0],
  [370, 362, 360, 345, 337, 298, 154, 290, 288, 59, 99, 11, 10, 7, 1, 0],
  [370, 366, 155, 295, 288, 202, 105, 192, 10, 7],
  [370, 186, 346, 170, 130, 288, 200, 192, 11, 9, 2, 1],
  [334, 360, 347, 172, 251, 150, 107, 101, 102, 10, 7, 0],
  [190, 187, 361, 346, 233, 168, 288, 144, 103, 97, 10, 8, 5, 9, 7, 4, 2, 3, 1, 0],
  [190, 187, 181, 338, 299, 218, 101, 102, 5, 2, 1, 0],
  [190, 352, 164, 250, 107, 104, 194, 192, 10, 8, 5, 6],
  [190, 184, 180, 178, 342, 155, 152, 288, 216, 97, 11, 9],
  [190, 366, 360, 344, 336, 154, 292, 194, 11, 8, 4, 0],
  [190, 366, 172, 154, 150, 106, 50, 7, 2, 1],
  [190, 179, 171, 296, 63, 52, 5, 2, 6, 0],
  [368, 366, 166, 298, 249, 202, 104, 198, 192, 4, 6, 0],
  [368, 361, 346, 142, 336, 83, 42, 20, 10, 9, 1, 0],
  [332, 360, 179, 92, 298, 224, 145, 106, 21, 7],
  [365, 184, 179, 173, 298, 225, 288, 105, 51, 2],
  [365, 363, 347, 177, 171, 155, 293, 291, 106, 33, 8, 7, 4, 0],
  [365, 230, 128, 202, 201, 99, 10, 7, 2, 0],
  [188, 179, 336, 298, 225, 144, 99, 11, 2, 1],
  [369, 181, 346, 178, 342, 293, 148, 288, 107, 201, 97, 96, 8, 6, 1, 0],
  [333, 347, 341, 169, 84, 291, 196, 97, 10, 8, 5, 9, 4, 3],
  [185, 183, 347, 341, 298, 293, 146, 107, 196, 192, 10, 8, 5, 9, 7, 1],
  [185, 138, 154, 112, 198, 192, 96, 7, 1, 0],
  [189, 183, 274, 133, 126, 100, 192, 10, 8, 5, 9, 6],
  [189, 360, 346, 344, 298, 77, 107, 106, 98, 10, 8, 5, 7, 6, 1, 0],
  [364, 183, 323, 318, 298, 148, 107, 103, 192, 10, 5, 3],
  [364, 360, 347, 340, 169, 84, 147, 202, 192, 8, 2, 3],
  [362, 360, 337, 155, 220, 196, 102, 5, 3, 0],
  [182, 178, 336, 298, 106, 196, 195, 6],
  [335, 534, 179, 413, 299, 128, 107, 99, 8, 1],
  [552, 461, 372, 241, 394, 41, 107, 293, 100, 96, 5, 6, 1, 0],
  [430, 265, 251, 94, 408, 390, 107, 34, 288, 10, 8, 5, 9, 7, 4, 2]]

private def chk35 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 33169382505 66125389824 503 509 wit35).isSome = true) := ⟨by decide +kernel⟩

private lemma main35 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 503 509 2 :=
  run_sound chk35.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit36 : List (List ℕ) :=
  [[370, 368, 367, 361, 344, 271, 298, 250, 223, 202, 32, 192, 10, 5, 4, 0],
  [370, 368, 367, 360, 139, 298, 44, 288, 202, 197, 97, 2],
  [370, 368, 361, 346, 322, 177, 298, 249, 288, 202, 21, 8, 7, 0],
  [370, 332, 347, 256, 247, 34, 192, 10, 5, 3],
  [370, 365, 186, 322, 336, 298, 250, 225, 202, 194, 193, 5, 2, 3],
  [370, 365, 346, 322, 338, 336, 84, 290, 288, 144, 52, 8, 2, 1],
  [370, 185, 361, 346, 344, 268, 47, 289, 200, 55, 10, 8, 2, 1],
  [370, 185, 360, 347, 343, 229, 295, 147, 58, 193, 12, 1],
  [370, 285, 360, 309, 296, 202, 34, 192, 10, 2, 6, 0],
  [370, 367, 361, 346, 173, 229, 129, 216, 55, 10, 8, 7, 3, 0],
  [370, 283, 178, 337, 151, 288, 202, 106, 103, 192, 11, 5],
  [370, 328, 140, 336, 228, 124, 102, 10, 2, 3],
  [370, 184, 360, 178, 342, 298, 250, 150, 32, 48, 7, 1],
  [370, 366, 324, 336, 312, 76, 101, 192, 96, 8, 7, 0],
  [370, 361, 346, 340, 154, 150, 107, 201, 11, 5, 4, 3],
  [370, 178, 313, 146, 202, 200, 98, 8],
  [334, 183, 233, 299, 145, 99, 10, 8, 5, 9, 7, 4, 2, 6, 3, 0],
  [190, 187, 181, 343, 131, 294, 204, 193, 8, 1],
  [190, 184, 180, 176, 46, 121, 33, 192, 9, 2],
  [190, 362, 360, 143, 174, 155, 153, 241, 101, 98, 192, 10, 8, 5, 9, 7, 2, 1],
  [190, 366, 360, 344, 171, 168, 150, 199, 97, 11],
  [190, 279, 94, 336, 298, 154, 290, 202, 98, 192, 8, 7, 2, 0],
  [190, 360, 346, 269, 223, 144, 198, 192, 7, 6],
  [190, 238, 336, 298, 152, 40, 202, 104, 194, 192, 9, 0],
  [368, 325, 340, 336, 168, 152, 38, 200, 26, 10, 7, 2],
  [368, 346, 341, 231, 33, 192, 7, 0],
  [284, 181, 274, 336, 168, 248, 288, 35, 198, 192, 96, 5],
  [365, 362, 239, 172, 312, 222, 104, 25, 9, 0],
  [365, 183, 346, 273, 228, 124, 202, 104, 103, 11, 5, 2, 1, 0],
  [329, 360, 272, 336, 298, 288, 104, 50, 8, 6],
  [369, 361, 178, 141, 168, 293, 294, 144, 197, 192, 4, 1],
  [333, 179, 91, 298, 125, 36, 100, 192, 8, 6],
  [185, 181, 344, 155, 225, 120, 51, 8, 9, 1],
  [189, 363, 346, 345, 130, 144, 197, 97, 96, 7],
  [189, 183, 178, 340, 159, 202, 34, 192, 8, 7, 6, 0],
  [355, 341, 170, 131, 210, 96, 48, 5, 4, 3],
  [364, 325, 336, 250, 145, 36, 198, 192, 96, 5, 2, 0],
  [364, 347, 178, 338, 152, 101, 97, 96, 8, 7, 1, 0],
  [184, 277, 269, 155, 45, 107, 53, 10, 8, 5, 9, 7, 2, 1],
  [362, 347, 310, 131, 150, 99, 11, 8, 7, 1],
  [361, 344, 343, 169, 132, 147, 203, 57, 96, 10, 5, 2]]

private def chk36 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 33169382505 66125389824 509 521 wit36).isSome = true) := ⟨by decide +kernel⟩

private lemma main36 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 509 521 2 :=
  run_sound chk36.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit37 : List (List ℕ) :=
  [[370, 368, 326, 346, 345, 298, 248, 196, 10, 6, 1, 0],
  [370, 365, 278, 346, 341, 133, 249, 240, 196, 10, 5, 1],
  [370, 365, 360, 348, 346, 274, 298, 290, 203, 100, 10, 5, 3, 0],
  [370, 185, 346, 322, 339, 44, 288, 105, 192, 24, 2, 0],
  [370, 285, 360, 142, 336, 296, 290, 203, 199, 30, 7, 3],
  [370, 367, 186, 320, 264, 122, 202, 196, 11, 8, 1, 0],
  [370, 367, 361, 360, 91, 251, 244, 202, 105, 12, 3, 0],
  [370, 283, 360, 261, 225, 199, 195, 10, 7, 2],
  [370, 362, 360, 348, 344, 168, 242, 107, 199, 10, 8, 9],
  [370, 186, 311, 295, 145, 56, 192, 10, 8, 7, 3, 0],
  [370, 360, 178, 339, 153, 288, 240, 200, 98, 8, 7, 6],
  [358, 95, 251, 150, 192, 10, 9, 0],
  [286, 282, 346, 338, 298, 296, 146, 100, 96, 5, 4, 3],
  [286, 360, 180, 234, 225, 202, 102, 48, 7, 6],
  [190, 184, 360, 276, 177, 336, 312, 295, 106, 194, 96, 11, 8, 9],
  [190, 184, 347, 271, 70, 199, 193, 10, 8, 5, 9, 7, 4, 2, 6, 1],
  [190, 279, 175, 264, 288, 202, 106, 57, 192, 11, 8, 2, 1, 0],
  [368, 184, 143, 314, 154, 124, 101, 97, 10, 8],
  [368, 362, 276, 302, 149, 202, 97, 10, 8, 5, 9, 7, 2, 3],
  [368, 366, 176, 171, 155, 247, 240, 57, 192, 10, 8, 7, 6, 0],
  [368, 325, 236, 312, 246, 56, 97, 8, 9, 1],
  [332, 360, 348, 88, 298, 45, 107, 56, 192, 48, 7, 3],
  [332, 347, 245, 288, 107, 98, 192, 10, 8, 5, 9, 7, 4, 2, 1, 0],
  [365, 366, 180, 172, 168, 81, 288, 202, 106, 102, 48, 4],
  [365, 363, 166, 298, 225, 35, 99, 10, 8, 5, 9, 7, 4, 2, 3, 0],
  [365, 360, 346, 142, 336, 155, 152, 100, 96, 8, 1, 0],
  [281, 360, 143, 134, 128, 288, 144, 103, 195, 4, 6, 0],
  [369, 95, 172, 168, 296, 106, 199, 192, 96, 10, 3, 0],
  [185, 360, 346, 272, 155, 224, 73, 53, 192, 7, 2, 0],
  [189, 181, 179, 341, 306, 247, 107, 199, 96, 8, 7, 2, 1, 0],
  [331, 239, 160, 41, 144, 104, 26, 5, 1, 0],
  [364, 181, 95, 85, 246, 202, 25, 2, 6, 0],
  [280, 347, 177, 299, 226, 145, 107, 196, 51, 5, 2, 3],
  [184, 181, 347, 271, 149, 106, 33, 7, 6, 0],
  [366, 347, 140, 83, 246, 202, 31, 10, 7, 2, 1, 0],
  [279, 346, 170, 298, 292, 56, 11, 9, 2, 1],
  [181, 347, 178, 172, 298, 74, 24, 6]]

private def chk37 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 33169382505 66125389824 521 523 wit37).isSome = true) := ⟨by decide +kernel⟩

private lemma main37 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 521 523 2 :=
  run_sound chk37.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit38 : List (List ℕ) :=
  [[370, 365, 186, 178, 228, 203, 200, 8, 6, 0],
  [370, 365, 346, 343, 315, 152, 194, 96, 7, 0],
  [370, 369, 347, 319, 299, 77, 288, 202, 106, 105, 192, 12],
  [370, 189, 360, 346, 344, 336, 46, 288, 240, 26, 7, 6],
  [370, 367, 361, 347, 318, 298, 127, 203, 57, 192, 8, 7, 4, 0],
  [370, 367, 360, 276, 90, 211, 29, 96, 7, 3],
  [370, 187, 347, 237, 300, 288, 240, 199, 96, 5, 1, 0],
  [370, 350, 273, 298, 220, 199, 97, 10, 5, 2, 1, 0],
  [370, 183, 237, 132, 289, 202, 106, 101, 10, 4, 1, 0],
  [334, 183, 346, 320, 336, 252, 107, 199, 193, 10, 8, 5, 9, 7, 4, 3],
  [334, 181, 346, 273, 168, 244, 202, 106, 199, 192, 11, 8, 7, 6, 1, 0],
  [286, 279, 346, 139, 298, 224, 288, 72, 199, 11, 7, 3],
  [190, 280, 346, 320, 84, 247, 202, 106, 101, 193, 7, 6],
  [190, 362, 360, 348, 345, 228, 147, 202, 100, 96, 8, 4, 1, 0],
  [190, 362, 180, 343, 85, 151, 288, 107, 53, 192, 96, 10, 7, 0],
  [190, 181, 344, 169, 245, 106, 196, 10, 7, 2],
  [368, 362, 178, 338, 152, 288, 202, 198, 10, 8, 6, 0],
  [368, 366, 180, 93, 132, 121, 201, 48, 4, 3],
  [368, 351, 174, 298, 154, 290, 107, 104, 10, 9, 1, 0],
  [368, 180, 272, 336, 128, 288, 144, 103, 97, 9, 3, 0],
  [284, 183, 179, 87, 295, 199, 25, 5, 1, 0],
  [284, 277, 133, 148, 288, 202, 97, 10, 8, 5, 7, 3],
  [365, 363, 239, 264, 43, 106, 48, 7, 6, 0],
  [365, 361, 254, 127, 106, 55, 11, 10, 7, 2],
  [329, 360, 143, 342, 84, 121, 198, 192, 96, 5, 4, 3],
  [369, 183, 276, 237, 292, 241, 104, 198, 192, 48, 2, 0],
  [333, 174, 297, 288, 107, 201, 30, 8, 6, 0],
  [189, 363, 347, 237, 300, 75, 106, 103, 192, 10, 8, 5, 9, 7, 4, 2, 1, 0],
  [189, 346, 236, 169, 151, 106, 194, 10, 8, 5, 9, 7, 3, 0],
  [364, 183, 346, 306, 290, 99, 10, 8, 5, 9, 7, 2],
  [364, 178, 46, 145, 197, 98, 10, 8, 5, 9, 7, 4, 2, 0],
  [184, 181, 180, 234, 245, 145, 36, 195, 11, 4, 1, 0],
  [184, 179, 172, 336, 155, 212, 106, 100, 96, 7],
  [182, 273, 336, 298, 148, 288, 197, 55, 11, 7, 3, 0],
  [181, 347, 340, 336, 292, 240, 196, 192, 11, 10, 2, 1],
  [179, 341, 339, 246, 196, 192, 10, 8, 7, 2, 1, 0]]

private def chk38 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 33169382505 66125389824 523 541 wit38).isSome = true) := ⟨by decide +kernel⟩

private lemma main38 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 523 541 2 :=
  run_sound chk38.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit39 : List (List ℕ) :=
  [[370, 367, 363, 347, 345, 248, 219, 56, 195, 10, 4, 1],
  [370, 364, 360, 348, 274, 336, 84, 288, 203, 56, 10, 8, 2, 1],
  [370, 362, 277, 343, 336, 251, 247, 107, 11, 8, 2, 0],
  [370, 282, 94, 339, 298, 296, 243, 58, 10, 8, 5, 9, 1, 0],
  [370, 279, 269, 85, 248, 288, 120, 100, 7, 3],
  [334, 183, 322, 231, 46, 240, 53, 11, 10, 4],
  [286, 186, 233, 70, 202, 194, 192, 48, 7, 6],
  [286, 263, 336, 154, 194, 10, 8, 0],
  [190, 279, 233, 336, 152, 200, 50, 10, 8, 5, 9, 7, 2, 1],
  [190, 361, 234, 79, 55, 11, 10, 0],
  [368, 187, 317, 155, 79, 57, 7, 2, 1, 0],
  [368, 184, 269, 264, 223, 202, 57, 192, 10, 7, 1, 0],
  [368, 278, 275, 93, 298, 82, 246, 202, 200, 49, 8, 7],
  [368, 182, 345, 264, 288, 240, 100, 7],
  [332, 324, 270, 298, 107, 105, 192, 10, 8, 5, 9, 7, 4, 2],
  [188, 278, 95, 91, 227, 202, 199, 96, 9, 1],
  [188, 330, 346, 226, 217, 53, 5, 6],
  [188, 279, 233, 228, 151, 202, 105, 192, 96, 5, 4, 0],
  [365, 346, 233, 336, 298, 152, 39, 104, 98, 96, 5, 2, 6, 0],
  [281, 277, 178, 87, 291, 58, 54, 10, 8, 9, 1, 0],
  [281, 360, 346, 178, 86, 298, 295, 104, 194, 192],
  [185, 360, 305, 118, 202, 106, 52, 48, 4, 1],
  [189, 363, 239, 336, 47, 110, 51, 10, 8, 5, 4, 3],
  [189, 360, 324, 340, 133, 294, 98, 192, 24, 2],
  [331, 347, 344, 155, 44, 288, 202, 199, 192, 96, 10, 7, 3, 0],
  [328, 179, 177, 312, 126, 106, 25, 5, 2, 3],
  [184, 346, 177, 85, 249, 147, 52, 48, 9, 6],
  [279, 233, 155, 293, 78, 199, 10, 8, 4, 3],
  [371, 506, 179, 215, 384, 198, 96, 5],
  [468, 463, 252, 480, 394, 342, 31, 10, 8, 5, 9, 7, 4, 2, 6, 0]]

private def chk39 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 33169382505 66125389824 541 547 wit39).isSome = true) := ⟨by decide +kernel⟩

private lemma main39 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 541 547 2 :=
  run_sound chk39.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit40 : List (List ℕ) :=
  [[370, 362, 360, 348, 346, 273, 336, 83, 81, 56, 51, 10, 8, 9],
  [370, 363, 347, 139, 130, 240, 98, 9, 2, 1],
  [370, 346, 268, 336, 296, 290, 202, 196, 192, 10, 8, 5, 9, 7],
  [334, 361, 275, 141, 300, 288, 240, 106, 96, 2, 1, 0],
  [286, 362, 346, 93, 133, 80, 121, 201, 11, 5, 2, 1],
  [286, 347, 337, 82, 203, 52, 192, 96, 8, 4],
  [190, 277, 170, 293, 289, 199, 99, 7, 4, 0],
  [368, 187, 346, 94, 315, 154, 288, 202, 104, 192, 48, 3],
  [368, 352, 272, 339, 248, 78, 104, 10, 9, 1],
  [368, 362, 360, 274, 170, 225, 59, 52, 192, 10, 2, 3],
  [368, 186, 322, 87, 82, 241, 55, 192, 10, 9],
  [368, 181, 178, 135, 296, 109, 49, 9],
  [368, 276, 177, 131, 205, 97, 10, 2],
  [284, 360, 275, 141, 83, 244, 57, 193, 5, 6],
  [188, 181, 233, 336, 298, 80, 75, 202, 101, 193, 10, 8, 5, 1],
  [188, 324, 172, 264, 297, 241, 56, 192, 10, 6, 1, 0],
  [329, 180, 271, 336, 298, 154, 288, 36, 54, 10, 8, 5, 9, 7, 4, 2, 1, 0],
  [281, 360, 346, 269, 265, 298, 241, 20, 10, 9, 3, 0],
  [369, 346, 272, 84, 147, 105, 10, 7, 1, 0],
  [333, 180, 268, 83, 243, 202, 194, 24, 2, 3],
  [189, 181, 85, 151, 145, 104, 26, 9],
  [367, 277, 141, 298, 154, 107, 56, 27, 5, 6],
  [283, 181, 298, 296, 98, 192, 4, 0],
  [352, 298, 292, 288, 202, 101, 97, 10, 7, 3],
  [326, 346, 92, 251, 148, 216, 192, 10, 8, 5, 9, 7, 4, 2, 1, 0],
  [183, 276, 89, 169, 298, 292, 202, 201, 192, 11, 5, 2]]

private def chk40 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 33169382505 66125389824 547 557 wit40).isSome = true) := ⟨by decide +kernel⟩

private lemma main40 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 547 557 2 :=
  run_sound chk40.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit41 : List (List ℕ) :=
  [[334, 360, 346, 341, 336, 228, 219, 50, 10, 8, 5, 9, 7, 4, 2, 6, 3, 0],
  [286, 278, 276, 341, 313, 151, 202, 200, 199, 96],
  [286, 282, 347, 308, 298, 79, 240, 29, 192, 5, 4, 3],
  [286, 360, 346, 317, 296, 72, 53, 195, 10, 4, 1, 0],
  [368, 187, 346, 274, 338, 251, 295, 107, 194, 11, 8, 7, 3, 0],
  [368, 184, 346, 271, 336, 298, 154, 203, 53, 51, 10, 8, 5, 2],
  [368, 366, 141, 84, 125, 200, 30, 8, 7, 2, 1, 0],
  [368, 186, 343, 251, 40, 202, 53, 49, 5, 2, 6, 0],
  [368, 323, 299, 81, 57, 192, 96, 8, 3, 0],
  [284, 282, 180, 267, 298, 242, 202, 200, 195, 5, 3, 0],
  [284, 361, 143, 266, 299, 292, 59, 105, 192, 96, 2, 0],
  [284, 360, 324, 268, 242, 202, 106, 29, 10, 8, 5, 9, 7, 4, 2, 6, 1, 0],
  [365, 346, 178, 265, 130, 72, 199, 192, 11, 10, 3, 0],
  [281, 180, 137, 298, 154, 217, 56, 99, 8, 7, 1, 0],
  [369, 360, 180, 237, 336, 46, 288, 72, 101, 193, 11, 4, 1, 0],
  [333, 347, 139, 155, 247, 37, 29, 10, 8, 7, 6, 0],
  [285, 180, 271, 169, 250, 124, 202, 58, 193, 8, 9, 0],
  [189, 360, 274, 229, 74, 58, 192, 24, 1, 0],
  [367, 361, 95, 141, 77, 288, 202, 55, 10, 4, 6, 0],
  [364, 360, 275, 172, 168, 77, 107, 100, 8, 2, 1, 0],
  [280, 360, 263, 336, 83, 38, 58, 51, 7, 6],
  [184, 269, 336, 84, 221, 34, 192, 7, 2, 0],
  [363, 346, 164, 77, 288, 107, 54, 6],
  [538, 422, 442, 328, 322, 147, 34, 49, 10, 2, 6, 0],
  [286, 361, 347, 341, 84, 242, 202, 106, 54, 24, 4, 0],
  [286, 360, 324, 268, 264, 248, 288, 33, 2, 3],
  [368, 331, 237, 298, 296, 288, 202, 32, 48, 4, 6, 0],
  [368, 362, 181, 141, 336, 128, 120, 194, 48, 5, 4, 0],
  [368, 282, 323, 251, 247, 241, 58, 194, 192, 11],
  [368, 360, 95, 93, 85, 77, 219, 200, 19, 11, 8, 4, 1, 0],
  [356, 346, 238, 336, 264, 44, 72, 55, 5, 2],
  [284, 282, 143, 266, 209, 202, 101, 5, 4, 0],
  [284, 360, 275, 90, 298, 69, 103, 10, 8, 5, 9, 3],
  [188, 361, 136, 130, 217, 192, 48, 7, 3, 0],
  [188, 360, 323, 85, 249, 289, 101, 11, 2, 1],
  [281, 277, 346, 272, 158, 147, 58, 54, 10, 8, 2, 0],
  [185, 272, 171, 82, 242, 120, 52, 192, 10, 8, 5, 9, 7, 6, 1, 0],
  [285, 181, 346, 271, 169, 248, 146, 194, 11, 5, 2, 3],
  [189, 361, 346, 344, 85, 77, 72, 199, 193, 10, 8, 5, 9, 2],
  [367, 361, 346, 343, 85, 38, 57, 96, 2, 3],
  [331, 346, 136, 83, 151, 197, 11, 10, 9, 6],
  [283, 360, 275, 343, 298, 248, 241, 202, 56, 25, 6, 0],
  [184, 180, 339, 217, 196, 7, 1, 0],
  [278, 360, 237, 298, 148, 240, 199, 11, 2, 1],
  [279, 275, 138, 226, 59, 195, 9, 1],
  [191, 333, 179, 268, 226, 384, 202, 106, 196, 25, 9, 0],
  [515, 458, 89, 133, 317, 384, 294, 10, 9, 6]]

private def chk41 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 33169382505 66125389824 557 569 wit41).isSome = true) := ⟨by decide +kernel⟩

private lemma main41 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 557 569 2 :=
  run_sound chk41.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit42 : List (List ℕ) :=
  [[368, 283, 277, 346, 272, 267, 298, 248, 42, 32, 48, 6, 1, 0],
  [368, 328, 346, 269, 229, 295, 197, 51, 8, 7, 4, 0],
  [368, 282, 346, 93, 83, 295, 36, 194, 192, 96, 10, 8, 2, 0],
  [368, 276, 344, 251, 295, 240, 56, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1, 0],
  [284, 278, 95, 230, 292, 72, 49, 10, 5, 2, 1, 0],
  [284, 282, 95, 232, 298, 296, 63, 97, 5, 6, 1, 0],
  [284, 360, 346, 320, 336, 299, 81, 75, 200, 50, 10, 8, 5, 9, 7, 4, 2, 3],
  [188, 346, 272, 253, 246, 202, 58, 49, 8, 9],
  [353, 346, 229, 127, 53, 25],
  [329, 239, 315, 82, 289, 50, 192, 5],
  [333, 360, 140, 298, 46, 288, 72, 53, 8, 9, 3, 0],
  [189, 360, 276, 233, 242, 202, 194, 96, 7, 3],
  [189, 275, 298, 221, 202, 98, 11, 10, 1, 0],
  [367, 360, 324, 229, 152, 72, 201, 11, 10, 7, 6, 0],
  [283, 360, 180, 136, 47, 74, 58, 194, 192, 6],
  [187, 133, 242, 54, 2, 3],
  [280, 360, 322, 288, 108, 193, 10, 8, 5, 7, 4, 0],
  [363, 275, 339, 79, 33, 10, 8, 5, 9, 7, 2, 1],
  [361, 135, 296, 240, 33, 48, 8, 7],
  [190, 504, 439, 341, 147, 298, 58, 289, 10, 7, 4, 0],
  [368, 280, 275, 273, 83, 81, 75, 202, 106, 199, 193, 11, 8, 2],
  [368, 279, 272, 86, 250, 244, 53, 27, 5, 1],
  [332, 360, 348, 346, 343, 298, 295, 288, 49, 10, 8, 6],
  [284, 282, 95, 93, 336, 251, 40, 106, 192, 11, 5, 1],
  [284, 279, 95, 141, 226, 39, 200, 198, 10, 3],
  [188, 277, 346, 272, 337, 80, 202, 104, 49, 10, 8, 5, 3, 0],
  [365, 360, 320, 336, 298, 249, 241, 202, 200, 50, 11, 10, 4, 0],
  [329, 346, 319, 299, 45, 120, 100, 192, 5, 0],
  [281, 363, 271, 227, 126, 33, 10, 5, 4, 3],
  [285, 279, 94, 267, 80, 59, 192, 11, 8, 9],
  [189, 140, 336, 298, 82, 217, 56, 51, 10, 4, 1, 0],
  [367, 325, 272, 84, 151, 216, 55, 192, 10, 7, 1, 0],
  [367, 178, 155, 124, 202, 48, 2, 3],
  [364, 360, 348, 235, 298, 80, 73, 202, 57, 193, 8, 2, 1, 0],
  [280, 180, 341, 85, 298, 244, 103, 7, 2, 0],
  [184, 360, 272, 86, 298, 45, 200, 54, 10, 9],
  [183, 346, 236, 336, 152, 73, 202, 55, 192, 10, 8, 5, 9, 0],
  [360, 310, 155, 117, 199, 192, 48, 8, 2, 1]]

private def chk42 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 33169382505 66125389824 569 577 wit42).isSome = true) := ⟨by decide +kernel⟩

private lemma main42 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 569 577 2 :=
  run_sound chk42.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit43 : List (List ℕ) :=
  [[332, 360, 324, 268, 299, 209, 202, 57, 192, 24, 2, 0],
  [284, 282, 347, 267, 245, 288, 202, 199, 51, 8, 7, 3],
  [284, 360, 346, 94, 170, 148, 200, 31, 11, 4, 6, 0],
  [188, 360, 180, 339, 249, 75, 59, 57, 192, 48, 5, 2, 6, 0],
  [365, 239, 265, 298, 130, 37, 201, 11, 8, 0],
  [281, 279, 347, 139, 129, 59, 199, 11, 7, 6],
  [281, 360, 275, 317, 298, 296, 32, 192, 48, 4, 6, 0],
  [281, 272, 133, 115, 199, 49, 7, 2],
  [189, 360, 275, 343, 336, 130, 241, 202, 52, 48, 2, 0],
  [331, 260, 298, 249, 121, 10, 8, 5, 9, 7, 4, 1],
  [283, 360, 276, 337, 47, 122, 202, 52, 192, 48, 7, 2],
  [187, 276, 91, 85, 224, 109, 198, 96, 9, 2],
  [184, 360, 269, 315, 116, 202, 56, 198, 10, 8, 5, 0],
  [278, 95, 89, 336, 298, 248, 39, 198, 10, 8, 5, 9, 7, 6, 1, 0],
  [182, 136, 41, 202, 53, 8],
  [365, 361, 346, 91, 299, 80, 75, 200, 196, 192, 10, 8, 9, 6],
  [329, 275, 266, 250, 124, 200, 50, 10, 8, 5, 9, 2, 1, 0],
  [281, 282, 347, 268, 251, 249, 73, 202, 106, 50, 11, 3],
  [281, 360, 95, 88, 336, 299, 209, 202, 56, 193, 11, 4],
  [285, 279, 347, 265, 248, 242, 59, 194, 192, 96, 10, 8, 2, 0],
  [285, 360, 275, 337, 250, 79, 240, 58, 31, 10, 8, 5, 4, 1],
  [285, 302, 241, 202, 106, 33, 192, 5, 3, 0],
  [283, 360, 348, 272, 158, 247, 217, 201, 54, 5],
  [184, 311, 46, 288, 101, 192, 10, 5, 3, 0],
  [362, 360, 273, 336, 251, 72, 56, 49, 7, 2],
  [278, 178, 132, 290, 72, 56, 50, 10, 7, 1],
  [361, 272, 314, 298, 116, 202, 200, 192, 48, 4],
  [281, 361, 274, 336, 298, 77, 75, 192, 96, 10, 8, 7, 3, 0],
  [281, 360, 275, 304, 79, 199, 192, 4, 1, 0],
  [285, 279, 347, 131, 75, 194, 10, 5],
  [189, 180, 338, 80, 241, 202, 200, 194, 192, 2, 6, 0],
  [367, 361, 320, 47, 75, 57, 48, 7, 6, 0],
  [367, 360, 275, 173, 251, 246, 60, 192, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1],
  [280, 360, 276, 142, 337, 248, 75, 56, 193, 10, 8, 5, 9, 7, 4, 2, 6, 3],
  [282, 324, 271, 265, 45, 59, 101, 49, 10, 8, 5, 9, 7, 2],
  [186, 336, 83, 151, 33, 10, 8, 5, 9, 7, 4, 2],
  [181, 341, 78, 98, 9, 3]]

private def chk43 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 33169382505 66125389824 577 599 wit43).isSome = true) := ⟨by decide +kernel⟩

private lemma main43 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 577 599 2 :=
  run_sound chk43.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit44 : List (List ℕ) :=
  [[285, 279, 276, 92, 265, 247, 219, 54, 192, 10, 9, 1],
  [189, 346, 273, 337, 298, 248, 242, 202, 200, 50, 10, 8, 9, 6],
  [367, 360, 346, 273, 135, 242, 59, 101, 11, 9],
  [283, 349, 133, 288, 20, 10, 8, 3],
  [283, 360, 95, 273, 300, 121, 100, 10, 8, 4, 6, 0],
  [326, 274, 337, 79, 288, 198, 10, 8, 5, 9, 7, 0],
  [360, 275, 270, 248, 121, 103, 9, 6],
  [272, 338, 249, 241, 202, 98, 10, 8, 5, 9, 7, 3],
  [367, 279, 167, 336, 298, 82, 246, 202, 57, 54, 10, 5],
  [331, 347, 235, 82, 75, 72, 19, 8, 3, 0],
  [283, 360, 95, 338, 336, 82, 242, 203, 193, 10],
  [187, 346, 344, 298, 80, 288, 107, 198, 2, 0],
  [366, 272, 342, 298, 129, 59, 105, 192, 10, 9, 3, 0],
  [467, 452, 143, 397, 386, 107, 198, 11, 5, 0],
  [276, 373, 91, 216, 313, 290, 11, 8, 9, 2],
  [187, 338, 336, 298, 81, 75, 200, 52],
  [280, 360, 346, 344, 312, 59, 57, 193, 10, 9, 2, 1],
  [184, 273, 83, 122, 52, 96, 11, 6],
  [277, 93, 80, 246, 203, 33, 192, 8, 6, 0],
  [366, 360, 272, 85, 83, 40, 202, 57, 193, 8, 7, 6, 1, 0],
  [282, 360, 346, 233, 298, 79, 288, 58, 52, 192, 48, 5, 2, 3],
  [361, 239, 342, 264, 250, 73, 55, 192, 10, 8, 5, 9, 4, 3]]

private def chk44 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 33169382505 66125389824 599 0 wit44).isSome = true) := ⟨by decide +kernel⟩

private lemma main44 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 1)] 599 0 2 :=
  run_sound chk44.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit45 : List (List ℕ) :=
  [[275, 536, 235, 251, 386, 345, 35, 147, 11, 1]]

private def chk45 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 2)] 16153489279935 32203200347136 489 503 wit45).isSome = true) := ⟨by decide +kernel⟩

private lemma main45 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 2)] 489 503 2 :=
  run_sound chk45.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit46 : List (List ℕ) :=
  [[552, 536, 532, 251, 485, 385, 175, 149, 147, 10, 8, 1],
  [538, 257, 453, 436, 193, 154, 53, 10, 8, 9, 2, 1]]

private def chk46 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 2)] 16153489279935 32203200347136 503 523 wit46).isSome = true) := ⟨by decide +kernel⟩

private lemma main46 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 2)] 503 523 2 :=
  run_sound chk46.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit47 : List (List ℕ) :=
  [[552, 500, 250, 486, 296, 25, 5, 2],
  [275, 401, 223, 40, 52, 144, 4, 0],
  [516, 232, 488, 351, 337, 288, 10, 8, 2, 3]]

private def chk47 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 2)] 16153489279935 32203200347136 523 569 wit47).isSome = true) := ⟨by decide +kernel⟩

private lemma main47 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 2)] 523 569 2 :=
  run_sound chk47.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit48 : List (List ℕ) :=
  [[239, 410, 191, 88, 197, 193, 17, 5],
  [538, 257, 466, 219, 104, 97, 57, 144, 7, 1],
  [552, 536, 414, 95, 126, 346, 40, 298, 52, 288, 10, 8, 5, 1]]

private def chk48 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 2)] 16153489279935 32203200347136 569 0 wit48).isSome = true) := ⟨by decide +kernel⟩

private lemma main48 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (487, 2)] 569 0 2 :=
  run_sound chk48.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit49 : List (List ℕ) :=
  []

private def chk49 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 68109615 135502848 487 487 wit49).isSome = true) := ⟨by decide +kernel⟩

private lemma main49 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 487 487 3 :=
  run_sound chk49.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit50 : List (List ℕ) :=
  []

private def chk50 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 68109615 135502848 489 491 wit50).isSome = true) := ⟨by decide +kernel⟩

private lemma main50 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 489 491 3 :=
  run_sound chk50.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit51 : List (List ℕ) :=
  [[370, 358, 362, 347, 337, 336, 292, 203, 58, 10, 8, 4, 6, 0],
  [370, 358, 325, 338, 337, 47, 290, 288, 240, 202, 201, 195, 12, 1],
  [370, 190, 346, 322, 338, 336, 312, 298, 124, 199, 102, 10, 5, 1],
  [370, 368, 367, 366, 275, 336, 132, 40, 35, 194, 193, 11, 1, 0],
  [370, 368, 362, 360, 341, 133, 225, 202, 105, 192, 10, 8, 5, 7, 1, 0],
  [370, 368, 361, 360, 178, 336, 298, 130, 98, 11, 8, 7],
  [370, 188, 363, 346, 235, 298, 292, 107, 199, 54, 2, 1],
  [370, 188, 346, 338, 85, 291, 200, 98, 10, 2, 6, 0],
  [370, 365, 360, 239, 337, 298, 46, 39, 104, 192, 10, 8, 5, 7, 2, 0],
  [370, 353, 178, 339, 202, 199, 193, 11, 10, 6, 1, 0],
  [370, 185, 361, 346, 94, 298, 46, 145, 34, 192, 10, 8, 5, 9, 7, 2],
  [370, 189, 361, 346, 309, 224, 217, 194, 192, 96, 10, 9, 1, 0],
  [370, 367, 327, 94, 299, 295, 147, 202, 200, 25, 7, 1],
  [370, 355, 344, 336, 312, 154, 40, 194, 10, 8, 5, 7, 4, 0],
  [370, 187, 361, 94, 298, 250, 151, 288, 202, 106, 102, 10, 5, 0],
  [370, 328, 346, 178, 337, 298, 296, 206, 98, 192, 10, 8, 7, 6, 1, 0],
  [370, 362, 180, 341, 152, 207, 28, 10, 4, 1],
  [370, 182, 230, 245, 36, 96, 3, 0],
  [370, 186, 171, 227, 110, 55, 10, 1],
  [334, 181, 345, 313, 152, 110, 96, 8, 7, 0],
  [190, 187, 361, 345, 313, 151, 288, 144, 200, 194, 96, 5, 4, 3],
  [190, 187, 360, 324, 135, 152, 242, 104, 198, 10, 7, 6],
  [190, 328, 179, 176, 171, 168, 151, 216, 198, 11, 9, 0],
  [190, 184, 323, 306, 127, 106, 100, 193, 4, 0],
  [190, 366, 180, 238, 313, 150, 202, 200, 50, 8, 1, 0],
  [190, 330, 178, 340, 83, 106, 27, 10, 2, 1],
  [190, 346, 338, 251, 202, 106, 105, 49, 1, 0],
  [368, 330, 346, 341, 312, 243, 192, 10, 8, 5, 9, 7, 1, 0],
  [368, 361, 94, 155, 125, 288, 202, 104, 11, 8, 7, 2, 1, 0],
  [332, 360, 347, 236, 169, 293, 148, 202, 101, 192, 7, 0],
  [365, 184, 346, 177, 171, 228, 292, 145, 196, 25, 5, 0],
  [365, 363, 179, 177, 171, 155, 297, 288, 202, 106, 105, 192, 96, 10, 7, 3],
  [353, 178, 172, 169, 155, 154, 150, 197, 196, 11, 10, 2, 1, 0],
  [188, 238, 171, 250, 107, 106, 195, 5, 6, 0],
  [369, 181, 178, 174, 293, 148, 288, 202, 100, 10, 5, 3],
  [333, 347, 178, 154, 129, 144, 202, 195, 10, 5, 3, 0],
  [185, 183, 179, 341, 172, 298, 154, 291, 197, 198, 192, 9, 3, 0],
  [189, 182, 95, 87, 292, 147, 202, 105, 192, 9, 6, 0],
  [189, 361, 235, 298, 293, 148, 288, 202, 197, 196, 192, 10, 5, 3],
  [189, 360, 320, 299, 154, 292, 145, 107, 100, 192, 10, 8, 5, 7, 3, 0],
  [364, 183, 179, 172, 336, 44, 288, 99, 96, 5, 4, 0],
  [364, 360, 179, 321, 336, 298, 292, 121, 29, 10, 2, 0],
  [362, 347, 341, 313, 295, 144, 10, 8, 5, 9, 7, 2, 6, 0],
  [363, 178, 298, 293, 148, 145, 202, 100, 10, 5, 6, 0],
  [536, 530, 491, 232, 153, 145, 106, 28, 8, 2, 6, 0],
  [539, 430, 529, 413, 395, 394, 147, 100, 288, 11, 5, 2]]

private def chk51 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 33441820965 66667401216 493 503 wit51).isSome = true) := ⟨by decide +kernel⟩

private lemma main51 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 493 503 2 :=
  run_sound chk51.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit52 : List (List ℕ) :=
  [[370, 334, 361, 346, 345, 228, 147, 196, 192, 11, 10, 5],
  [370, 368, 367, 363, 320, 336, 298, 296, 290, 288, 35, 194, 193, 11, 10, 7, 4, 0],
  [370, 368, 367, 349, 314, 296, 291, 106, 192, 11, 10, 0],
  [370, 368, 363, 346, 322, 338, 84, 74, 201, 192, 10, 8, 5, 9, 4, 3],
  [370, 356, 317, 298, 250, 220, 202, 106, 197, 192, 96, 8],
  [370, 188, 263, 336, 128, 288, 120, 193, 11, 8, 6, 0],
  [370, 365, 360, 348, 346, 238, 336, 312, 126, 202, 199, 102, 11, 5, 6, 0],
  [370, 281, 143, 230, 298, 220, 200, 103, 11, 10, 7, 1],
  [370, 185, 361, 347, 336, 312, 224, 202, 200, 194, 192, 96, 10, 8, 5, 0],
  [370, 357, 344, 172, 47, 290, 288, 202, 32, 10, 8, 9],
  [370, 367, 363, 346, 175, 248, 288, 202, 58, 11, 8, 2],
  [370, 367, 346, 134, 44, 288, 203, 197, 2, 3],
  [370, 187, 233, 264, 291, 192, 96, 6],
  [370, 328, 179, 316, 298, 80, 107, 20, 4, 1],
  [370, 362, 180, 344, 339, 153, 37, 197, 192, 10, 9, 1],
  [370, 363, 274, 312, 223, 202, 101, 98, 10, 5, 2, 0],
  [370, 360, 348, 344, 336, 299, 289, 202, 104, 194, 192, 11, 5, 6, 1, 0],
  [370, 239, 134, 148, 288, 202, 106, 101, 99, 96, 5, 2, 1, 0],
  [286, 336, 168, 125, 105, 192, 10, 2, 1, 0],
  [190, 184, 277, 174, 228, 208, 105, 193, 2, 3],
  [190, 184, 360, 275, 336, 168, 46, 240, 18, 4, 1, 0],
  [190, 362, 360, 176, 297, 150, 107, 201, 102, 2, 6, 0],
  [190, 330, 93, 298, 295, 288, 144, 201, 99, 10, 7, 0],
  [190, 361, 346, 271, 290, 120, 196, 10, 5, 6, 1, 0],
  [190, 181, 141, 119, 144, 197, 192, 8, 7, 6, 1, 0],
  [368, 186, 172, 336, 155, 209, 194, 10, 8, 5, 2, 1],
  [368, 181, 346, 135, 152, 148, 288, 202, 34, 192, 96, 8, 2, 3],
  [332, 181, 137, 154, 148, 202, 200, 102, 10, 8, 5, 6],
  [365, 184, 360, 179, 177, 171, 83, 288, 103, 96, 10, 8, 2, 0],
  [365, 363, 179, 341, 169, 155, 45, 288, 20, 96, 5, 4],
  [365, 347, 178, 340, 171, 150, 195, 10, 8, 5, 9, 7, 4, 2, 3, 0],
  [369, 363, 178, 155, 241, 193, 10, 6, 1, 0],
  [369, 347, 258, 145, 107, 197, 31, 10, 8, 5, 9, 7, 2, 0],
  [285, 178, 177, 298, 148, 144, 195, 7, 2, 1],
  [185, 324, 141, 293, 107, 197, 100, 11, 8, 4],
  [189, 363, 346, 172, 85, 292, 145, 202, 197, 100, 192, 96, 9, 1],
  [189, 360, 346, 140, 250, 288, 144, 105, 192, 96, 8, 3],
  [331, 169, 132, 145, 202, 105, 15, 6, 1, 0],
  [364, 277, 172, 85, 292, 288, 107, 194, 8, 2, 6, 0],
  [187, 360, 178, 172, 336, 250, 288, 35, 98, 6],
  [362, 325, 170, 299, 115, 100, 192, 11, 8, 2, 1, 0],
  [363, 344, 336, 298, 293, 74, 100, 8, 7, 0],
  [179, 341, 299, 245, 203, 202, 32, 49, 4, 1]]

private def chk52 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 33441820965 66667401216 503 509 wit52).isSome = true) := ⟨by decide +kernel⟩

private lemma main52 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 503 509 2 :=
  run_sound chk52.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit53 : List (List ℕ) :=
  [[370, 368, 283, 178, 298, 296, 208, 28, 10, 8, 5, 9, 7, 4, 1, 0],
  [370, 368, 364, 360, 348, 344, 163, 295, 202, 200, 199, 54, 8, 0],
  [370, 332, 360, 348, 346, 267, 288, 240, 105, 10, 8, 5, 4, 3],
  [370, 188, 360, 348, 346, 142, 336, 312, 73, 8, 2, 0],
  [370, 365, 360, 344, 304, 44, 288, 102, 10, 8, 5, 9, 4, 1],
  [370, 185, 361, 239, 298, 226, 288, 197, 195, 10, 8, 2, 1, 0],
  [370, 369, 344, 46, 217, 104, 99, 10, 3, 0],
  [370, 333, 346, 176, 336, 298, 129, 216, 194, 192, 2, 0],
  [370, 367, 366, 175, 296, 290, 202, 106, 29, 10, 8, 5, 2, 0],
  [370, 283, 346, 176, 227, 122, 106, 98, 24, 4, 1, 0],
  [370, 328, 346, 319, 264, 210, 103, 11, 8, 9],
  [370, 362, 95, 170, 121, 197, 10, 8, 5, 9, 7, 4, 2, 6, 3, 0],
  [370, 366, 180, 164, 298, 221, 196, 8, 7, 3],
  [370, 361, 233, 224, 216, 194, 25, 6],
  [334, 183, 239, 270, 290, 203, 97, 10, 8, 5, 9, 3],
  [334, 360, 346, 89, 168, 213, 34, 192, 10, 8, 5, 9, 4, 0],
  [286, 361, 346, 319, 155, 153, 203, 29, 10, 6],
  [190, 184, 360, 180, 343, 151, 202, 106, 103, 192, 96, 6, 1, 0],
  [190, 330, 178, 338, 298, 296, 35, 194, 8, 6],
  [190, 186, 179, 345, 168, 295, 120, 103, 192, 10, 8, 5, 1, 0],
  [190, 361, 346, 343, 336, 84, 107, 103, 193, 11],
  [368, 184, 311, 336, 168, 148, 288, 107, 199, 27, 10, 1],
  [368, 366, 310, 132, 76, 202, 8, 2, 1, 0],
  [368, 363, 180, 178, 342, 168, 77, 107, 16, 5, 3, 0],
  [332, 360, 239, 172, 133, 68, 106, 198, 10, 8, 7, 2],
  [284, 360, 142, 135, 130, 241, 199, 10, 5, 4],
  [365, 362, 180, 264, 147, 107, 32, 192, 10, 5, 2, 0],
  [365, 327, 172, 169, 47, 62, 100, 97, 10, 8, 5, 4, 1, 0],
  [329, 360, 346, 273, 224, 241, 201, 192, 11, 7, 4, 0],
  [369, 183, 347, 341, 336, 154, 206, 198, 192, 8, 4, 0],
  [333, 346, 317, 336, 155, 293, 145, 106, 97, 11, 7, 2],
  [185, 274, 149, 199, 192, 10, 8, 4, 6, 0],
  [189, 183, 346, 317, 336, 298, 77, 144, 196, 97, 11, 9, 2, 1],
  [189, 179, 133, 81, 196, 99, 96, 2],
  [331, 179, 255, 292, 145, 202, 197, 100, 97, 48, 6, 0],
  [364, 360, 161, 249, 288, 105, 192, 96, 5, 1],
  [187, 178, 336, 246, 202, 192, 10, 8, 9, 2],
  [184, 181, 86, 247, 197, 28, 5, 1],
  [354, 235, 131, 222, 202, 197, 103, 5],
  [363, 172, 41, 107, 32, 192, 10, 6, 1, 0]]

private def chk53 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 33441820965 66667401216 509 521 wit53).isSome = true) := ⟨by decide +kernel⟩

private lemma main53 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 509 521 2 :=
  run_sound chk53.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit54 : List (List ℕ) :=
  [[370, 368, 361, 324, 271, 227, 76, 202, 106, 194, 192, 96, 10, 8, 5, 9, 7, 4, 2, 3, 1, 0],
  [370, 365, 361, 346, 322, 270, 298, 243, 56, 192, 11, 8, 2, 1],
  [370, 329, 140, 336, 132, 146, 202, 52, 10, 7, 2, 0],
  [370, 285, 360, 180, 343, 169, 38, 202, 15, 2],
  [370, 367, 282, 238, 298, 250, 109, 192, 96, 7, 2, 1],
  [370, 367, 324, 174, 46, 73, 98, 11, 8, 9, 3, 0],
  [370, 331, 346, 344, 128, 288, 104, 192, 10, 2],
  [370, 328, 347, 235, 248, 288, 106, 51, 8, 1],
  [370, 282, 175, 221, 288, 240, 104, 192, 96, 10, 2, 0],
  [370, 360, 346, 90, 149, 109, 26, 10, 8, 7, 1, 0],
  [334, 360, 348, 346, 269, 290, 202, 101, 195, 10, 8, 5, 7, 3],
  [334, 347, 267, 80, 288, 200, 55, 11, 8, 9],
  [286, 360, 239, 136, 131, 288, 104, 192, 96, 10, 8, 5, 7, 3],
  [190, 362, 360, 276, 234, 151, 288, 203, 103, 192, 10, 5, 4, 0],
  [190, 278, 346, 176, 267, 297, 202, 58, 192, 96, 8, 9, 3, 0],
  [190, 366, 237, 298, 247, 202, 106, 101, 24, 2, 1, 0],
  [368, 280, 346, 341, 298, 130, 289, 104, 102, 10, 8, 5, 9, 7, 4, 6, 1, 0],
  [368, 282, 346, 133, 242, 202, 106, 194, 192, 10, 9, 2],
  [368, 363, 175, 336, 168, 153, 288, 202, 201, 192, 10, 8, 1, 0],
  [368, 181, 92, 336, 81, 200, 194, 192, 10, 8, 5, 9, 7, 4, 2, 6],
  [332, 360, 347, 230, 298, 124, 202, 106, 33, 192, 10, 5, 6, 0],
  [284, 360, 141, 154, 74, 103, 49, 1],
  [365, 184, 238, 336, 298, 151, 288, 199, 8, 7, 3, 0],
  [365, 325, 86, 298, 224, 59, 11, 5, 2, 1],
  [365, 346, 89, 44, 104, 52, 10, 8, 5, 9, 7, 4, 2, 6],
  [281, 360, 179, 177, 227, 147, 104, 99, 10, 8, 5, 9, 7, 3],
  [369, 360, 179, 341, 270, 298, 153, 37, 197, 25, 5, 2],
  [185, 347, 178, 313, 249, 288, 72, 98, 10, 6, 1, 0],
  [189, 361, 171, 46, 288, 107, 103, 10, 7, 3],
  [331, 346, 272, 47, 218, 106, 54, 9, 6, 0],
  [364, 347, 342, 155, 293, 148, 144, 100, 192, 11, 10, 2],
  [184, 325, 341, 339, 246, 32, 5, 2, 6, 0],
  [362, 178, 271, 299, 154, 292, 202, 100, 96, 10, 7, 2, 1, 0],
  [366, 173, 299, 43, 107, 105, 97, 11, 8, 4, 1, 0],
  [325, 137, 153, 106, 55, 5, 2, 0],
  [191, 429, 491, 485, 435, 78, 196, 192, 10, 8, 4, 3],
  [539, 466, 267, 251, 487, 389, 124, 106, 105, 25, 8, 1]]

private def chk54 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 33441820965 66667401216 521 523 wit54).isSome = true) := ⟨by decide +kernel⟩

private lemma main54 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 521 523 2 :=
  run_sound chk54.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit55 : List (List ℕ) :=
  [[370, 365, 360, 346, 269, 336, 299, 293, 37, 33, 192, 10, 9, 3],
  [370, 281, 239, 336, 298, 296, 148, 202, 106, 32, 192, 10, 8, 5, 9, 6],
  [370, 189, 360, 347, 137, 336, 131, 74, 197, 193, 192, 5, 6, 0],
  [370, 367, 183, 344, 172, 118, 59, 194, 192, 96, 10, 2, 1, 0],
  [370, 331, 342, 130, 288, 101, 10, 5, 2, 1],
  [370, 187, 348, 133, 80, 107, 103, 10, 5, 2, 1, 0],
  [370, 184, 347, 171, 220, 59, 193, 10, 8, 5, 7, 6],
  [370, 183, 142, 337, 81, 72, 25, 7, 2, 0],
  [334, 363, 257, 46, 144, 103, 7, 2],
  [334, 94, 267, 46, 109, 98, 24, 2],
  [286, 279, 178, 336, 132, 147, 58, 99, 8, 9, 1, 0],
  [190, 184, 360, 346, 138, 78, 55, 96, 4, 0],
  [190, 326, 346, 93, 168, 81, 202, 199, 97, 8, 1, 0],
  [190, 282, 70, 56, 96, 8, 7, 1],
  [190, 327, 274, 339, 124, 35, 28, 10, 9, 3],
  [368, 184, 179, 231, 113, 104, 192, 11, 9, 3],
  [368, 183, 347, 172, 336, 131, 246, 202, 104, 194, 192, 96, 6, 0],
  [368, 325, 173, 116, 34, 192, 96, 10, 5, 6],
  [368, 176, 47, 288, 202, 201, 96, 5, 2, 3],
  [284, 361, 178, 232, 131, 294, 202, 104, 198, 10, 4, 3],
  [365, 362, 276, 318, 245, 202, 106, 29, 10, 8, 5, 9, 1, 0],
  [365, 326, 345, 298, 151, 216, 103, 192, 10, 8, 5, 9, 7, 4, 2, 3, 1, 0],
  [365, 180, 230, 295, 202, 104, 99, 96, 5, 3],
  [188, 89, 336, 152, 39, 32, 11, 10, 7, 0],
  [369, 183, 324, 340, 336, 152, 38, 202, 201, 192, 11, 6],
  [333, 360, 95, 136, 155, 288, 103, 11, 8, 1],
  [189, 363, 346, 321, 336, 148, 288, 202, 34, 97, 11, 10, 7, 6],
  [189, 347, 238, 337, 120, 100, 49, 3],
  [364, 361, 134, 293, 145, 202, 103, 51, 9, 2],
  [187, 178, 340, 336, 83, 222, 202, 104, 102, 10, 2, 0],
  [184, 347, 272, 157, 123, 201, 99, 96, 4, 1],
  [366, 165, 293, 290, 106, 53, 10, 8, 5, 9, 7, 3],
  [327, 274, 174, 145, 107, 105, 97, 48, 4, 3],
  [347, 321, 336, 298, 293, 246, 202, 58, 96, 10, 7, 2]]

private def chk55 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 33441820965 66667401216 523 541 wit55).isSome = true) := ⟨by decide +kernel⟩

private lemma main55 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 523 541 2 :=
  run_sound chk55.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit56 : List (List ℕ) :=
  [[370, 367, 276, 338, 336, 298, 82, 294, 202, 200, 199, 193, 7, 6, 1, 0],
  [370, 362, 361, 346, 317, 155, 145, 50, 10, 8, 4, 1],
  [370, 330, 344, 231, 115, 29, 11, 10, 7, 2],
  [370, 360, 346, 177, 336, 82, 73, 103, 10, 8, 5, 2, 1, 0],
  [358, 346, 94, 258, 223, 59, 100, 0],
  [334, 142, 337, 298, 250, 216, 195, 10, 8, 4, 6, 0],
  [286, 347, 93, 336, 264, 81, 73, 201, 7, 2, 1, 0],
  [190, 361, 275, 337, 43, 202, 106, 101, 193, 11, 10, 7],
  [368, 187, 360, 346, 262, 298, 221, 72, 100, 4],
  [368, 364, 360, 316, 155, 291, 202, 196, 192, 9],
  [368, 362, 360, 348, 346, 160, 125, 200, 51, 96, 4, 0],
  [368, 282, 239, 336, 264, 249, 107, 199, 195, 10, 7, 6, 1, 0],
  [368, 361, 95, 232, 296, 219, 104, 192, 96, 7, 1, 0],
  [368, 360, 276, 233, 336, 156, 37, 199, 25, 8, 3, 0],
  [284, 360, 348, 233, 336, 45, 101, 25, 7, 1],
  [188, 361, 346, 177, 336, 248, 150, 34, 24, 2, 6, 0],
  [188, 360, 348, 314, 80, 73, 104, 192, 10, 5, 6, 0],
  [329, 360, 348, 94, 231, 154, 73, 56, 11, 7, 4, 0],
  [281, 360, 276, 161, 154, 122, 202, 105, 192, 96, 9, 6],
  [369, 360, 346, 142, 81, 288, 58, 26, 8, 2, 6, 0],
  [369, 235, 227, 36, 193, 7, 6, 0],
  [189, 361, 341, 169, 298, 82, 126, 53, 192, 10, 8, 5, 9, 7, 6, 0],
  [189, 180, 336, 298, 81, 288, 107, 101, 99, 10, 8, 5, 9, 7, 2, 1],
  [355, 172, 84, 122, 101, 192, 11, 10, 9, 6],
  [364, 276, 141, 336, 77, 73, 106, 98, 192, 48, 4, 3],
  [362, 276, 235, 147, 104, 52, 8, 1],
  [363, 274, 138, 250, 218, 103, 10, 3],
  [369, 183, 269, 336, 392, 74, 106, 33, 96, 10, 3, 0],
  [275, 237, 490, 369, 480, 394, 200, 74, 34, 288, 11, 7]]

private def chk56 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 33441820965 66667401216 541 547 wit56).isSome = true) := ⟨by decide +kernel⟩

private lemma main56 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 541 547 2 :=
  run_sound chk56.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit57 : List (List ℕ) :=
  [[370, 282, 95, 87, 298, 82, 78, 202, 106, 199, 192, 96, 8, 6],
  [370, 180, 266, 128, 240, 199, 192, 48, 7, 1],
  [334, 360, 346, 344, 339, 298, 130, 288, 59, 52, 192, 10, 7, 6],
  [286, 362, 347, 271, 264, 40, 202, 200, 55, 192, 10, 7, 2, 0],
  [286, 279, 142, 337, 40, 202, 106, 29, 192, 4],
  [190, 360, 276, 338, 298, 250, 241, 197, 11, 10, 7, 6, 1, 0],
  [368, 187, 346, 319, 299, 288, 202, 106, 103, 10, 8, 7, 2, 0],
  [368, 184, 94, 336, 296, 147, 104, 192, 10, 3],
  [368, 362, 360, 272, 174, 295, 202, 103, 11, 0],
  [368, 363, 346, 236, 336, 298, 293, 104, 51, 10, 8, 5, 4, 0],
  [368, 311, 336, 155, 208, 197, 49, 6],
  [332, 360, 94, 87, 298, 249, 288, 240, 194, 192, 10, 8, 9, 3],
  [284, 186, 95, 271, 336, 83, 242, 202, 106, 52, 9, 6],
  [188, 183, 238, 171, 296, 59, 55, 192, 10, 8, 5, 9, 2, 3],
  [329, 95, 175, 298, 297, 241, 98, 10, 7, 3],
  [281, 361, 346, 142, 84, 241, 202, 104, 11, 9],
  [281, 275, 336, 132, 151, 216, 198, 10, 8, 5, 7, 2],
  [333, 360, 179, 93, 298, 224, 145, 101, 54, 192, 5, 6, 1, 0],
  [285, 180, 344, 171, 119, 288, 59, 98, 11, 8],
  [189, 279, 346, 178, 336, 121, 54, 10, 8, 5, 9, 7, 4, 6, 1, 0],
  [367, 346, 165, 152, 288, 199, 96, 1],
  [283, 324, 84, 76, 216, 26, 10, 4],
  [352, 173, 336, 152, 126, 106, 103, 51, 10, 5, 4, 3],
  [362, 360, 336, 293, 75, 202, 199, 10, 7, 6],
  [183, 347, 134, 145, 101, 54, 4, 3],
  [538, 237, 528, 161, 46, 18, 6, 0]]

private def chk57 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 33441820965 66667401216 547 557 wit57).isSome = true) := ⟨by decide +kernel⟩

private lemma main57 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 547 557 2 :=
  run_sound chk57.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit58 : List (List ℕ) :=
  [[286, 350, 233, 80, 123, 192, 10, 8, 5, 9, 4, 1],
  [286, 361, 239, 90, 250, 246, 202, 105, 8, 2],
  [286, 360, 347, 233, 248, 241, 202, 197, 4, 0],
  [368, 331, 276, 317, 251, 81, 61, 54, 10, 8, 5, 9, 4, 3],
  [368, 184, 346, 309, 149, 53, 24, 4, 6, 0],
  [368, 182, 233, 336, 215, 73, 56, 193, 10, 8, 4, 0],
  [368, 360, 348, 274, 337, 45, 72, 105, 8, 1],
  [368, 275, 336, 298, 245, 204, 49, 5, 4, 0],
  [284, 282, 275, 232, 125, 34, 193, 10, 8, 5, 9, 4],
  [284, 360, 347, 271, 298, 82, 126, 202, 53, 11, 10, 7, 3, 0],
  [188, 361, 347, 93, 336, 251, 295, 202, 200, 28, 10, 8, 5, 9, 7, 4, 3, 0],
  [188, 181, 236, 264, 80, 241, 202, 58, 54, 10, 4, 1],
  [281, 361, 272, 159, 148, 144, 96, 5, 1, 0],
  [333, 346, 341, 248, 75, 202, 104, 11, 8, 2],
  [285, 277, 346, 176, 336, 225, 202, 106, 199, 49, 9, 2],
  [285, 302, 129, 104, 198, 0],
  [189, 142, 135, 129, 101, 102, 9, 1],
  [355, 317, 336, 125, 202, 58, 192, 96, 10, 7, 3, 0],
  [283, 181, 338, 247, 288, 202, 29, 48, 7, 6, 1, 0],
  [184, 360, 95, 86, 148, 107, 56, 54, 11, 6, 1, 0],
  [362, 178, 171, 81, 288, 202, 55, 192, 96, 2, 1, 0],
  [363, 346, 178, 169, 81, 37, 29, 96, 10, 4],
  [143, 230, 298, 248, 145, 202, 199, 10, 9, 6],
  [368, 367, 360, 346, 256, 244, 202, 197, 193, 24, 3, 0],
  [368, 331, 323, 318, 81, 288, 120, 192, 96, 10, 2, 1],
  [368, 364, 94, 85, 245, 197, 49, 10, 7, 2],
  [368, 282, 180, 267, 82, 73, 56, 193, 11, 4, 1, 0],
  [368, 360, 179, 336, 298, 118, 35, 193, 10, 5, 3, 0],
  [332, 274, 338, 227, 243, 197, 97, 7, 4, 0],
  [284, 282, 346, 274, 302, 37, 197, 97, 4, 3],
  [284, 360, 346, 142, 135, 242, 53, 25, 4, 3],
  [188, 276, 164, 298, 82, 109, 48, 2],
  [365, 95, 255, 76, 288, 202, 31, 8, 9, 0],
  [329, 360, 95, 93, 133, 247, 288, 202, 10, 8, 5, 9, 7, 6],
  [357, 346, 91, 336, 298, 120, 194, 192, 96, 9],
  [189, 277, 265, 298, 80, 42, 200, 11, 10, 1],
  [189, 360, 344, 336, 84, 247, 121, 103, 24, 3],
  [367, 277, 321, 228, 62, 51, 7, 2],
  [283, 181, 337, 224, 145, 58, 193, 10, 8, 5, 4, 1],
  [364, 346, 272, 265, 298, 245, 202, 103, 97, 5],
  [280, 360, 323, 268, 156, 288, 202, 58, 193, 10, 7, 0],
  [282, 95, 337, 298, 148, 202, 58, 194, 96, 8],
  [183, 178, 266, 83, 242, 107, 56, 49, 7, 6, 1, 0],
  [335, 360, 337, 225, 288, 104, 98, 96, 10, 2],
  [276, 273, 264, 90, 152, 122, 56, 49, 10, 8, 4, 0]]

private def chk58 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 33441820965 66667401216 557 569 wit58).isSome = true) := ⟨by decide +kernel⟩

private lemma main58 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 557 569 2 :=
  run_sound chk58.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit59 : List (List ℕ) :=
  [[368, 364, 336, 83, 81, 73, 56, 195, 10, 8, 5, 9, 7, 4, 2, 3],
  [368, 362, 347, 136, 74, 72, 192, 10, 5, 0],
  [368, 360, 341, 336, 251, 43, 203, 194, 192, 10, 8, 5, 1, 0],
  [284, 278, 95, 177, 131, 242, 202, 192, 7, 1],
  [284, 325, 273, 265, 248, 121, 56, 15, 2, 1],
  [284, 360, 346, 93, 265, 82, 40, 200, 51, 10, 8, 5, 9, 7, 4, 6, 1, 0],
  [365, 277, 346, 92, 298, 248, 78, 200, 50, 11, 8, 4, 6, 0],
  [329, 275, 273, 265, 226, 204, 48, 6],
  [281, 361, 346, 320, 85, 82, 288, 200, 98, 10, 8, 5, 9, 7, 2, 1],
  [281, 360, 276, 314, 297, 200, 194, 48, 2, 1],
  [285, 360, 88, 228, 288, 202, 101, 49, 8, 0],
  [367, 360, 346, 345, 124, 107, 57, 192, 11, 8, 9, 3],
  [355, 137, 250, 288, 199, 192, 11, 10, 9, 0],
  [283, 348, 337, 214, 202, 200, 198, 11, 10, 3],
  [280, 360, 180, 235, 154, 288, 202, 50, 10, 4, 6, 0],
  [362, 276, 345, 245, 217, 201, 11, 5, 2, 3],
  [326, 137, 298, 125, 288, 58, 99, 8, 2, 1],
  [180, 337, 250, 242, 202, 11, 7, 6],
  [368, 278, 275, 93, 87, 298, 65, 53, 30, 7, 3, 0],
  [332, 325, 309, 288, 202, 106, 196, 11, 8, 2],
  [284, 282, 239, 313, 293, 288, 202, 106, 7, 6, 1, 0],
  [284, 360, 346, 237, 81, 145, 56, 26, 9, 0],
  [188, 360, 348, 322, 267, 298, 81, 241, 202, 10, 9, 1],
  [365, 324, 342, 250, 79, 33, 10, 8, 9, 3],
  [281, 327, 237, 298, 249, 241, 202, 106, 57, 11, 9, 2],
  [281, 360, 347, 314, 113, 101, 49, 8, 9, 3],
  [281, 142, 135, 128, 288, 120, 55, 192, 11, 2, 1, 0],
  [189, 360, 348, 235, 298, 209, 200, 28, 10, 8, 5, 7, 4, 0],
  [331, 347, 304, 222, 33, 96, 5, 1],
  [283, 360, 348, 233, 116, 202, 106, 194, 11, 8, 3, 0],
  [187, 360, 346, 271, 85, 214, 72, 57, 10, 8, 5, 9, 7, 4, 2, 3, 1, 0],
  [184, 360, 239, 168, 242, 240, 101, 193, 11, 6, 1, 0],
  [278, 180, 176, 250, 220, 202, 58, 18, 4, 0],
  [330, 166, 298, 118, 202, 16, 5, 6]]

private def chk59 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 33441820965 66667401216 569 577 wit59).isSome = true) := ⟨by decide +kernel⟩

private lemma main59 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 569 577 2 :=
  run_sound chk59.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit60 : List (List ℕ) :=
  [[284, 282, 276, 316, 152, 202, 198, 7, 3, 0],
  [284, 360, 95, 336, 299, 44, 203, 103, 10, 5],
  [365, 360, 348, 321, 250, 73, 106, 49, 10, 8, 7, 6],
  [365, 95, 136, 83, 242, 203, 52, 48, 4, 0],
  [281, 279, 179, 318, 82, 75, 202, 52, 10, 8],
  [369, 324, 342, 250, 242, 72, 56, 193, 11, 10, 9, 1],
  [285, 327, 269, 250, 202, 106, 55, 192, 96, 10, 8, 7],
  [285, 361, 346, 319, 298, 200, 1, 0],
  [367, 360, 95, 85, 298, 247, 241, 193, 11, 4, 6, 0],
  [187, 235, 84, 81, 203, 97, 10, 8, 4, 1],
  [280, 360, 180, 235, 81, 240, 101, 99, 5, 6],
  [184, 346, 139, 83, 247, 36, 31, 11, 10, 6],
  [330, 346, 268, 336, 298, 247, 288, 202, 56, 54, 10, 8, 9, 6],
  [277, 95, 336, 298, 243, 107, 28, 5],
  [360, 143, 337, 250, 222, 104, 96, 7, 6, 0],
  [329, 324, 87, 298, 293, 288, 203, 57, 49, 10, 8, 5, 9, 4, 1, 0],
  [281, 325, 94, 336, 251, 76, 240, 200, 195, 2, 6, 0],
  [281, 360, 346, 308, 250, 115, 194, 4, 1, 0],
  [285, 279, 239, 80, 288, 36, 194, 25, 1, 0],
  [189, 276, 94, 298, 46, 57, 192, 11, 10, 6, 1, 0],
  [367, 361, 346, 141, 252, 121, 197, 10, 5, 2],
  [367, 360, 180, 337, 298, 218, 55, 10, 8, 9, 3, 0],
  [280, 360, 324, 340, 298, 128, 288, 203, 194, 192, 11, 8, 4, 1],
  [330, 265, 298, 149, 59, 10, 8, 2, 1, 0],
  [186, 344, 266, 336, 298, 246, 202, 56, 192, 10, 8, 5],
  [277, 91, 251, 39, 58, 192, 10, 8, 5, 9, 7, 0],
  [333, 95, 91, 336, 250, 292, 199, 193, 24, 4, 1, 0],
  [285, 279, 275, 273, 265, 82, 242, 200, 52, 11, 8, 7, 3, 0],
  [189, 346, 272, 267, 248, 146, 58, 50, 5, 1],
  [367, 360, 346, 272, 90, 250, 290, 202, 56, 54, 7, 2, 1, 0],
  [283, 325, 259, 66, 55, 193, 10, 8, 5, 7, 1, 0],
  [283, 360, 346, 272, 135, 248, 123, 28, 9, 0],
  [326, 346, 269, 81, 219, 100, 11, 8, 4, 1],
  [360, 275, 237, 82, 78, 202, 104, 51, 10, 8, 5, 7, 2, 0],
  [238, 337, 298, 247, 73, 202, 58, 100, 10, 8, 5, 7, 3, 0]]

private def chk60 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 33441820965 66667401216 577 599 wit60).isSome = true) := ⟨by decide +kernel⟩

private lemma main60 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 577 599 2 :=
  run_sound chk60.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit61 : List (List ℕ) :=
  [[367, 282, 239, 298, 248, 242, 288, 59, 57, 49, 10, 8, 9, 1],
  [367, 360, 272, 270, 298, 79, 72, 200, 193, 10, 8, 5, 9, 2],
  [283, 360, 274, 134, 76, 203, 199, 49, 10, 7, 2, 0],
  [328, 274, 338, 312, 288, 72, 27, 8, 1, 0],
  [280, 360, 322, 231, 247, 288, 72, 199, 195, 8, 1, 0],
  [279, 85, 80, 246, 240, 33, 192, 7, 4, 0],
  [331, 347, 338, 336, 227, 241, 56, 193, 7, 2, 1, 0],
  [364, 276, 235, 202, 58, 49, 8, 6, 1, 0],
  [280, 360, 238, 336, 298, 248, 147, 57, 192, 96, 8, 2, 1, 0],
  [362, 360, 348, 274, 139, 129, 107, 50, 48, 8, 7, 1],
  [181, 343, 133, 81, 73, 106, 192, 96, 10, 7, 6, 0],
  [362, 360, 348, 338, 336, 298, 82, 75, 34, 10, 2, 3],
  [366, 276, 178, 298, 248, 78, 59, 53, 25, 5, 2, 0],
  [282, 360, 137, 298, 224, 202, 57, 11, 10, 7, 3, 0],
  [361, 346, 270, 299, 81, 144, 49, 11, 2, 1],
  [360, 347, 271, 85, 46, 288, 58, 194, 10, 7, 4, 0]]

private def chk61 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 33441820965 66667401216 599 0 wit61).isSome = true) := ⟨by decide +kernel⟩

private lemma main61 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 1)] 599 0 2 :=
  run_sound chk61.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit62 : List (List ℕ) :=
  [[539, 538, 268, 327, 437, 198, 154, 292, 10, 2, 6, 0],
  [400, 244, 480, 180, 318, 154, 33, 10, 8, 3]]

private def chk62 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 2)] 16419934093815 32733829499904 493 509 wit62).isSome = true) := ⟨by decide +kernel⟩

private lemma main62 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 2)] 493 509 2 :=
  run_sound chk62.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit63 : List (List ℕ) :=
  [[552, 506, 332, 480, 179, 169, 293, 288, 11, 8, 7, 2]]

private def chk63 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 2)] 16419934093815 32733829499904 509 523 wit63).isSome = true) := ⟨by decide +kernel⟩

private lemma main63 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 2)] 509 523 2 :=
  run_sound chk63.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit64 : List (List ℕ) :=
  [[539, 268, 408, 127, 179, 342, 298, 34, 11, 8, 1, 0],
  [275, 269, 464, 107, 433, 152, 28, 5, 2, 1],
  [552, 530, 224, 480, 442, 176, 432, 154, 147, 5, 3, 0]]

private def chk64 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 2)] 16419934093815 32733829499904 523 569 wit64).isSome = true) := ⟨by decide +kernel⟩

private lemma main64 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 2)] 523 569 2 :=
  run_sound chk64.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit65 : List (List ℕ) :=
  [[404, 490, 480, 203, 163, 294, 5, 1]]

private def chk65 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 2)] 16419934093815 32733829499904 569 0 wit65).isSome = true) := ⟨by decide +kernel⟩

private lemma main65 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (491, 2)] 569 0 2 :=
  run_sound chk65.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit66 : List (List ℕ) :=
  []

private def chk66 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 68109615 135502848 491 491 wit66).isSome = true) := ⟨by decide +kernel⟩

private lemma main66 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 491 491 3 :=
  run_sound chk66.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit67 : List (List ℕ) :=
  []

private def chk67 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 68109615 135502848 493 499 wit67).isSome = true) := ⟨by decide +kernel⟩

private lemma main67 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 493 499 3 :=
  run_sound chk67.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit68 : List (List ℕ) :=
  [[370, 368, 367, 326, 346, 322, 86, 290, 288, 203, 192, 96, 11, 5, 2, 0],
  [370, 368, 364, 360, 179, 342, 154, 289, 199, 26, 10, 8, 7, 1],
  [370, 368, 328, 143, 336, 312, 298, 250, 295, 34, 193, 192, 10, 8, 7, 3],
  [370, 332, 346, 322, 343, 318, 289, 202, 51, 1],
  [370, 365, 182, 346, 238, 313, 44, 217, 197, 14, 7, 1],
  [370, 329, 360, 347, 343, 87, 122, 202, 200, 98, 11, 10, 3, 0],
  [370, 185, 180, 345, 336, 298, 250, 291, 199, 195, 8, 6, 1, 0],
  [370, 285, 346, 231, 298, 294, 197, 193, 8, 0],
  [370, 189, 360, 348, 346, 177, 130, 202, 106, 105, 10, 5, 2, 0],
  [370, 367, 183, 346, 176, 337, 221, 202, 106, 101, 25, 8, 1, 0],
  [370, 187, 178, 171, 298, 207, 103, 192, 10, 8, 5, 7, 1, 0],
  [370, 184, 314, 298, 224, 288, 203, 105, 193, 11, 7, 0],
  [370, 330, 346, 269, 296, 290, 288, 107, 99, 10, 8, 5, 9, 7, 3, 0],
  [370, 363, 178, 342, 299, 153, 37, 200, 98, 10, 7, 6],
  [370, 346, 178, 312, 151, 216, 99, 9, 2, 1],
  [334, 361, 346, 93, 149, 289, 106, 55, 8, 3],
  [334, 238, 336, 298, 154, 219, 103, 27, 6, 0],
  [190, 187, 360, 180, 176, 298, 152, 145, 101, 102, 11, 9],
  [190, 362, 360, 176, 168, 149, 288, 106, 194, 10, 8, 5, 2, 3],
  [190, 183, 167, 336, 152, 146, 288, 202, 199, 99, 10, 8, 7, 0],
  [190, 325, 344, 169, 46, 289, 8, 7, 2, 1],
  [190, 239, 171, 155, 151, 288, 36, 27, 10, 5, 3, 0],
  [368, 326, 346, 342, 299, 147, 107, 200, 97, 8, 9, 3],
  [368, 183, 360, 230, 298, 297, 291, 29, 192, 6, 1, 0],
  [368, 361, 178, 340, 168, 45, 107, 105, 96, 8, 4, 0],
  [284, 346, 236, 336, 155, 294, 144, 104, 100, 97, 11, 10, 9, 0],
  [365, 184, 179, 177, 227, 146, 106, 103, 195, 8, 3, 0],
  [365, 354, 177, 169, 131, 40, 202, 201, 30, 7, 2, 1],
  [365, 181, 141, 168, 146, 202, 32, 96, 10, 2, 1, 0],
  [369, 182, 341, 336, 168, 224, 144, 104, 100, 192, 10, 8, 5, 9, 7, 2],
  [369, 360, 346, 320, 169, 77, 199, 96, 7, 6],
  [185, 360, 180, 314, 155, 225, 288, 106, 196, 10, 8, 7],
  [189, 183, 347, 340, 155, 221, 107, 197, 97, 10, 8, 5, 9, 1],
  [189, 347, 236, 85, 288, 107, 200, 192, 10, 8, 9, 3],
  [331, 178, 177, 155, 293, 107, 105, 192, 11, 7, 6, 0],
  [364, 181, 347, 231, 41, 107, 197, 195, 11, 8, 3, 0],
  [187, 179, 315, 298, 218, 32, 192, 24, 4, 0],
  [184, 360, 94, 153, 288, 36, 98, 10, 4, 1],
  [366, 360, 346, 89, 149, 144, 106, 192, 8, 7, 4, 0],
  [186, 176, 298, 292, 42, 197, 100, 97, 24, 0],
  [181, 179, 320, 313, 292, 147, 107, 99, 10, 8, 5, 2, 1, 0]]

private def chk68 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 33986697885 67751424000 501 509 wit68).isSome = true) := ⟨by decide +kernel⟩

private lemma main68 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 501 509 2 :=
  run_sound chk68.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit69 : List (List ℕ) :=
  [[370, 368, 362, 347, 236, 336, 312, 289, 203, 197, 192, 11, 10, 7, 2, 0],
  [370, 368, 366, 323, 338, 336, 312, 298, 293, 219, 201, 193, 192, 10, 8, 7, 2, 0],
  [370, 365, 366, 260, 154, 39, 32, 25, 7, 6],
  [370, 365, 360, 322, 313, 46, 199, 192, 96, 10, 8, 5, 9, 7, 4, 2, 6, 3],
  [370, 369, 360, 323, 338, 133, 223, 202, 106, 101, 25, 5, 3, 0],
  [370, 189, 360, 348, 346, 233, 46, 202, 192, 96, 10, 8, 5, 9, 7, 4, 1, 0],
  [370, 367, 279, 345, 336, 298, 77, 202, 195, 7, 2, 1],
  [370, 367, 325, 343, 336, 228, 295, 289, 194, 192, 10, 8, 1, 0],
  [370, 187, 360, 347, 312, 218, 202, 106, 199, 192, 11, 9, 1, 0],
  [370, 362, 276, 230, 298, 128, 202, 106, 50, 5, 6, 0],
  [370, 327, 346, 271, 127, 144, 199, 99, 8, 9, 3, 0],
  [358, 180, 176, 313, 288, 144, 199, 25, 4, 3],
  [334, 186, 179, 160, 288, 203, 103, 192, 96, 8, 2, 1],
  [334, 360, 344, 342, 298, 290, 288, 202, 106, 194, 192, 96, 10, 8, 7, 2, 1, 0],
  [190, 328, 323, 338, 336, 298, 128, 144, 57, 10, 8, 5, 9, 6],
  [190, 184, 347, 173, 47, 150, 202, 100, 192, 96, 8, 9, 1, 0],
  [190, 362, 360, 347, 177, 336, 154, 123, 196, 11, 10, 6, 1, 0],
  [190, 361, 346, 141, 131, 290, 202, 101, 192, 96, 10, 2, 1, 0],
  [368, 362, 360, 236, 157, 126, 202, 57, 4, 0],
  [368, 326, 346, 320, 336, 312, 288, 107, 105, 97, 8, 7, 2, 1],
  [368, 186, 180, 178, 266, 44, 145, 202, 17, 10, 8, 6],
  [368, 360, 180, 177, 169, 298, 154, 36, 103, 99, 8, 7, 2, 0],
  [332, 181, 344, 171, 155, 221, 107, 201, 51, 6],
  [332, 276, 133, 223, 216, 100, 192, 96, 9, 1],
  [365, 330, 342, 298, 46, 145, 201, 198, 192, 8, 4, 3],
  [365, 183, 179, 261, 46, 147, 202, 106, 33, 192, 10, 8, 5, 9],
  [365, 178, 338, 152, 110, 193, 10, 8],
  [369, 363, 346, 174, 154, 288, 144, 103, 18, 6, 1, 0],
  [333, 360, 347, 321, 168, 154, 294, 202, 104, 192, 8, 7, 4, 0],
  [185, 142, 171, 168, 292, 104, 194, 11, 7, 2],
  [189, 360, 346, 177, 313, 41, 288, 107, 197, 100, 97, 11, 6, 0],
  [283, 346, 340, 154, 127, 100, 192, 11, 5, 2, 6, 0],
  [364, 360, 92, 156, 145, 120, 196, 192, 10, 8, 5, 9, 7, 6, 1, 0],
  [184, 183, 346, 341, 155, 130, 126, 201, 11, 8, 4, 0],
  [184, 360, 346, 178, 230, 131, 40, 106, 105, 193, 5, 1],
  [330, 137, 336, 299, 81, 199, 10, 9],
  [183, 179, 229, 144, 199, 8, 9, 1],
  [360, 179, 141, 154, 153, 145, 53, 11, 8, 7, 4, 0]]

private def chk69 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 33986697885 67751424000 509 521 wit69).isSome = true) := ⟨by decide +kernel⟩

private lemma main69 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 509 521 2 :=
  run_sound chk69.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit70 : List (List ℕ) :=
  [[370, 284, 360, 346, 322, 343, 337, 298, 250, 203, 199, 192, 10, 7, 2, 0],
  [370, 185, 346, 274, 336, 312, 293, 205, 198, 10, 9, 1],
  [370, 333, 239, 298, 152, 288, 240, 202, 56, 192, 96, 2, 1, 0],
  [370, 367, 360, 348, 346, 322, 343, 336, 312, 295, 217, 196, 192, 96, 8, 7, 6, 0],
  [370, 187, 323, 227, 242, 58, 193, 2],
  [370, 184, 346, 230, 129, 288, 200, 16, 4, 1],
  [370, 362, 360, 323, 338, 336, 298, 46, 243, 29, 48, 7],
  [370, 363, 346, 272, 336, 298, 296, 202, 106, 28, 8, 3],
  [334, 183, 346, 344, 338, 298, 295, 289, 32, 192, 8, 3],
  [286, 361, 346, 238, 336, 312, 224, 289, 202, 55, 5, 2],
  [190, 362, 360, 323, 170, 44, 31, 192, 9, 2],
  [190, 362, 346, 321, 336, 155, 203, 101, 10, 7, 6, 0],
  [190, 363, 346, 233, 228, 45, 36, 103, 192, 96, 6, 0],
  [190, 360, 346, 142, 267, 224, 289, 192, 96, 10, 8, 6],
  [368, 328, 347, 232, 298, 45, 202, 199, 99, 8, 7, 0],
  [368, 184, 360, 180, 320, 248, 240, 102, 7, 6],
  [368, 183, 143, 86, 225, 200, 193, 11, 7, 1],
  [332, 360, 167, 298, 82, 61, 98, 192, 10, 8, 5, 9],
  [332, 321, 133, 147, 23, 192, 8, 2, 6, 0],
  [188, 362, 360, 323, 158, 81, 202, 199, 11, 8],
  [365, 330, 176, 130, 202, 106, 103, 51, 8, 6, 1, 0],
  [365, 181, 346, 238, 339, 145, 202, 104, 192, 5, 2, 3],
  [365, 360, 238, 265, 247, 144, 32, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1, 0],
  [369, 361, 346, 341, 270, 298, 120, 199, 13, 0],
  [369, 180, 176, 298, 130, 126, 194, 24, 7, 6],
  [285, 276, 229, 152, 147, 202, 22, 8, 9, 2],
  [189, 183, 346, 340, 168, 294, 120, 199, 25, 0],
  [367, 141, 293, 241, 199, 96, 10, 5, 6, 0],
  [364, 360, 346, 94, 251, 39, 98, 10, 8, 0],
  [184, 324, 89, 47, 145, 17, 8, 0],
  [182, 179, 338, 155, 124, 202, 29, 11, 10, 7, 3, 0],
  [325, 272, 155, 129, 288, 202, 25, 9],
  [514, 456, 230, 394, 37, 197, 48, 2],
  [539, 377, 368, 360, 199, 297, 11, 8, 9, 1]]

private def chk70 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 33986697885 67751424000 521 523 wit70).isSome = true) := ⟨by decide +kernel⟩

private lemma main70 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 521 523 2 :=
  run_sound chk70.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit71 : List (List ℕ) :=
  [[370, 369, 360, 347, 320, 336, 252, 202, 32, 96, 11, 4],
  [370, 189, 360, 346, 343, 336, 299, 80, 288, 120, 194, 192, 96, 8, 2, 1],
  [370, 367, 346, 176, 41, 144, 196, 192, 11, 8, 4, 1],
  [370, 364, 347, 317, 147, 196, 8, 7, 4, 0],
  [370, 362, 360, 346, 233, 336, 312, 244, 107, 195, 10, 8, 2, 0],
  [370, 326, 94, 336, 69, 200, 196, 10, 8, 5],
  [370, 361, 322, 298, 43, 240, 100, 10, 7, 6, 1, 0],
  [334, 360, 348, 238, 135, 45, 288, 104, 195, 8, 7, 0],
  [286, 360, 323, 336, 312, 127, 203, 105, 27, 8, 4, 3],
  [190, 326, 94, 336, 298, 250, 42, 57, 10, 8, 5, 9, 1, 0],
  [190, 366, 94, 313, 294, 202, 106, 192, 96, 10, 8, 0],
  [190, 361, 142, 171, 298, 221, 36, 194, 11, 8, 7, 1],
  [368, 364, 239, 336, 228, 247, 31, 10, 9, 0],
  [368, 184, 360, 346, 227, 124, 203, 8, 4, 3],
  [368, 362, 360, 324, 268, 152, 147, 33, 2, 3],
  [368, 360, 348, 230, 289, 17, 10, 4],
  [284, 360, 348, 271, 132, 151, 288, 36, 100, 25],
  [284, 275, 266, 153, 288, 107, 56, 192, 10, 8, 7, 3],
  [188, 326, 142, 337, 297, 42, 52, 10, 3, 0],
  [365, 279, 232, 168, 37, 101, 50, 8, 2, 3],
  [365, 346, 178, 231, 38, 202, 101, 192, 10, 8, 2, 3],
  [329, 181, 262, 168, 293, 121, 200, 98, 96, 10, 7, 1],
  [369, 360, 238, 339, 131, 288, 59, 27, 10, 7, 6, 0],
  [333, 360, 178, 174, 152, 147, 104, 25, 6, 0],
  [189, 182, 340, 132, 220, 34, 30, 5, 2, 0],
  [189, 360, 179, 342, 298, 296, 145, 35, 192, 10, 8, 5, 7, 6],
  [283, 346, 317, 336, 168, 295, 107, 194, 11, 10, 6, 0],
  [328, 346, 345, 336, 155, 148, 104, 30, 8, 0],
  [326, 178, 174, 247, 199, 11, 8, 7, 2, 0],
  [183, 347, 238, 336, 155, 293, 107, 104, 100, 97, 10, 8, 5, 7, 1, 0],
  [347, 317, 133, 41, 288, 120, 31, 96, 10, 9, 3, 0]]

private def chk71 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 33986697885 67751424000 523 541 wit71).isSome = true) := ⟨by decide +kernel⟩

private lemma main71 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 523 541 2 :=
  run_sound chk71.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit72 : List (List ℕ) :=
  [[370, 362, 361, 346, 344, 267, 295, 288, 36, 31, 10, 2, 6, 0],
  [370, 325, 136, 298, 243, 58, 30, 10, 8, 7, 3, 0],
  [334, 327, 94, 234, 248, 37, 32, 193, 10, 8, 5, 9, 7, 4, 2, 6],
  [286, 330, 346, 274, 157, 288, 203, 192, 96, 8, 7, 1],
  [286, 363, 308, 47, 289, 101, 192, 96, 3, 0],
  [190, 363, 346, 274, 267, 295, 202, 56, 192, 10, 8, 7],
  [368, 283, 236, 336, 298, 296, 78, 202, 200, 50, 5, 6, 1, 0],
  [368, 280, 346, 130, 37, 100, 10, 8, 9, 6],
  [368, 278, 346, 322, 133, 77, 288, 202, 197, 11, 5, 2, 1, 0],
  [368, 330, 268, 84, 117, 33, 10, 9],
  [368, 360, 347, 177, 84, 148, 202, 200, 52, 8, 7, 6],
  [332, 360, 263, 133, 295, 202, 34, 51, 5, 6, 1, 0],
  [284, 361, 271, 298, 224, 75, 106, 98, 48, 7, 4, 0],
  [284, 360, 179, 229, 245, 202, 104, 193, 11, 2, 1, 0],
  [188, 346, 316, 298, 248, 147, 202, 31, 10, 8, 5, 0],
  [281, 180, 343, 168, 217, 34, 192, 10, 8, 5, 9, 4, 1, 0],
  [369, 325, 92, 124, 202, 103, 11, 8, 4, 3],
  [369, 273, 336, 148, 107, 33, 10, 2, 6, 0],
  [285, 324, 93, 336, 298, 224, 145, 202, 29, 192, 10, 8, 5, 4, 1, 0],
  [189, 181, 178, 86, 45, 202, 200, 192, 48, 6],
  [189, 360, 230, 298, 123, 56, 7, 3],
  [364, 277, 341, 339, 43, 56, 51, 10, 7, 3],
  [364, 272, 131, 242, 106, 28, 11, 8, 2, 1],
  [184, 360, 178, 230, 70, 107, 53, 192, 48, 2, 6, 0],
  [182, 346, 142, 133, 152, 146, 202, 34, 193, 10, 7, 2],
  [95, 336, 298, 81, 202, 21, 4, 0]]

private def chk72 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 33986697885 67751424000 541 547 wit72).isSome = true) := ⟨by decide +kernel⟩

private lemma main72 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 541 547 2 :=
  run_sound chk72.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit73 : List (List ℕ) :=
  [[334, 279, 346, 338, 336, 214, 59, 26, 192, 5],
  [286, 182, 93, 83, 120, 54, 11, 6, 1, 0],
  [286, 360, 348, 135, 295, 241, 52, 10, 8, 9, 3, 0],
  [286, 274, 134, 213, 32, 8, 7, 6],
  [368, 331, 360, 346, 89, 336, 43, 202, 200, 194, 96, 3],
  [368, 184, 346, 272, 337, 298, 113, 199, 195, 10, 7, 3],
  [368, 182, 320, 85, 46, 120, 50, 11, 4, 0],
  [368, 360, 348, 346, 88, 130, 217, 103, 192, 11, 7, 6],
  [368, 275, 319, 228, 219, 196, 11, 8, 7, 1],
  [332, 346, 94, 336, 298, 226, 288, 36, 31, 11, 4, 3],
  [284, 180, 93, 336, 227, 211, 194, 192, 96, 7],
  [188, 183, 172, 249, 202, 106, 29, 10, 8, 2, 1, 0],
  [188, 181, 142, 336, 298, 126, 202, 103],
  [281, 181, 346, 89, 312, 292, 50, 11, 4, 0],
  [185, 276, 232, 155, 208, 197, 8, 4, 6, 0],
  [285, 181, 178, 318, 298, 130, 101, 30, 5, 2, 1, 0],
  [189, 183, 239, 85, 130, 144, 52, 10, 8, 5, 2, 1],
  [189, 310, 168, 297, 217, 101, 30, 48, 9, 1],
  [355, 344, 315, 154, 243, 202, 200, 192, 24, 3],
  [331, 344, 171, 298, 293, 288, 107, 103, 48, 7],
  [184, 360, 143, 266, 47, 148, 59, 196, 10, 7, 2, 0],
  [362, 322, 336, 299, 42, 56, 192, 10, 7, 2],
  [363, 143, 337, 292, 200, 102, 8, 7, 3, 0],
  [179, 271, 336, 298, 130, 75, 200, 50, 11, 7, 1, 0]]

private def chk73 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 33986697885 67751424000 547 557 wit73).isSome = true) := ⟨by decide +kernel⟩

private lemma main73 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 547 557 2 :=
  run_sound chk73.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit74 : List (List ℕ) :=
  [[190, 346, 274, 87, 298, 296, 291, 193, 5, 1],
  [368, 283, 276, 268, 300, 75, 32, 10, 9, 0],
  [368, 364, 360, 143, 138, 78, 35, 194, 192, 0],
  [368, 362, 360, 348, 346, 336, 298, 80, 288, 216, 194, 192, 96, 10, 3, 0],
  [368, 277, 308, 298, 130, 39, 28, 10, 2, 3],
  [332, 360, 348, 94, 265, 154, 75, 56, 97, 9, 2, 1],
  [284, 361, 346, 269, 265, 250, 78, 31, 10, 5, 4, 0],
  [284, 360, 347, 314, 298, 82, 73, 103, 192, 10, 8, 5, 9, 7, 4, 3],
  [188, 360, 322, 313, 128, 288, 200, 192, 48, 6],
  [329, 325, 235, 336, 224, 120, 193, 10, 8, 5, 9, 7, 2, 0],
  [281, 183, 346, 236, 337, 249, 72, 28, 10, 8, 5, 7, 1, 0],
  [281, 277, 137, 264, 68, 202, 28, 11, 1, 0],
  [285, 360, 276, 140, 336, 227, 127, 202, 58, 192, 5, 6, 1, 0],
  [367, 325, 235, 131, 112, 199, 192, 48, 3, 0],
  [367, 360, 346, 238, 87, 76, 240, 103, 192, 96],
  [331, 272, 171, 74, 102, 2, 6, 0],
  [364, 143, 136, 298, 297, 145, 56, 51, 10, 8, 5, 6, 1, 0],
  [184, 276, 271, 83, 114, 55, 192, 10, 7, 0],
  [362, 360, 321, 155, 151, 240, 103, 192, 10, 8, 7, 0],
  [181, 142, 265, 250, 288, 202, 200, 192, 96, 4, 1, 0],
  [538, 365, 360, 233, 84, 292, 101, 97, 9, 1],
  [467, 508, 334, 169, 305, 298, 297, 288, 8, 7, 3, 0],
  [368, 280, 346, 166, 245, 288, 202, 55, 192, 96, 10, 8, 5, 0],
  [368, 362, 360, 324, 88, 251, 225, 53, 49, 7, 2, 1],
  [368, 186, 268, 336, 47, 78, 200, 49, 1, 0],
  [332, 360, 275, 340, 83, 73, 202, 194, 10, 8, 5, 4, 1, 0],
  [284, 361, 322, 337, 154, 243, 26, 10, 8, 5, 9, 2],
  [188, 360, 346, 262, 132, 288, 202, 200, 194, 11, 10, 3],
  [365, 361, 143, 336, 47, 244, 53, 49, 8, 0],
  [329, 360, 324, 266, 228, 81, 73, 200, 52, 48, 8, 1],
  [281, 360, 348, 85, 124, 202, 194, 10, 8, 5, 9, 7, 4, 6],
  [369, 276, 341, 336, 299, 77, 202, 55, 192, 48, 4, 1],
  [185, 347, 273, 299, 59, 100, 192, 10, 5, 0],
  [367, 279, 346, 272, 226, 73, 105, 96, 11, 5, 4, 3],
  [283, 324, 343, 265, 122, 202, 53, 99, 5, 1],
  [187, 360, 347, 271, 228, 69, 56, 192, 11, 8, 9, 0],
  [328, 272, 169, 153, 216, 192, 11, 5, 2, 3],
  [362, 276, 345, 83, 151, 107, 201, 96, 7, 2],
  [282, 269, 298, 82, 241, 200, 194, 9, 2, 1],
  [279, 346, 178, 133, 296, 288, 203, 54, 11, 8, 6, 0]]

private def chk74 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 33986697885 67751424000 557 569 wit74).isSome = true) := ⟨by decide +kernel⟩

private lemma main74 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 557 569 2 :=
  run_sound chk74.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit75 : List (List ℕ) :=
  [[368, 363, 95, 343, 264, 80, 205, 195, 2, 1],
  [368, 274, 87, 248, 288, 216, 49, 10, 9, 3],
  [284, 361, 346, 236, 132, 291, 202, 106, 48, 5, 4, 3],
  [188, 346, 94, 230, 129, 200, 27, 10, 3, 0],
  [353, 271, 84, 129, 202, 194, 49, 9, 3, 0],
  [329, 360, 346, 141, 336, 226, 200, 52, 10, 8, 5, 9, 7, 4, 2, 6, 1, 0],
  [281, 360, 311, 300, 200, 52, 192, 10, 8, 5, 9, 7],
  [333, 360, 161, 298, 225, 240, 54, 10, 8, 5, 9, 7, 2, 0],
  [285, 360, 324, 89, 227, 75, 51, 10, 8, 5, 7, 2],
  [285, 95, 93, 336, 83, 246, 107, 10, 8, 5, 9, 6, 1, 0],
  [331, 179, 339, 247, 288, 72, 199, 192, 96, 10, 7, 2, 1, 0],
  [280, 275, 235, 298, 82, 242, 36, 193, 10, 4, 1, 0],
  [184, 275, 268, 247, 58, 30, 10, 8, 5, 0],
  [326, 346, 229, 212, 200, 194, 8, 7, 3, 0],
  [279, 346, 142, 264, 221, 104, 30, 5, 2, 0],
  [346, 166, 83, 203, 99, 11, 8, 2, 6, 0],
  [332, 325, 94, 86, 82, 243, 199, 54, 10, 8, 5, 9, 1, 0],
  [284, 360, 347, 271, 85, 298, 247, 288, 202, 31, 11, 10],
  [365, 277, 346, 272, 174, 46, 219, 199, 51, 10, 5, 1],
  [329, 360, 176, 132, 75, 58, 26, 10, 8, 5, 7, 6, 1, 0],
  [281, 327, 272, 336, 264, 247, 288, 202, 106, 201, 192, 11, 10, 2, 1, 0],
  [369, 360, 95, 316, 251, 126, 200, 31, 10, 8, 5, 9, 2, 3],
  [285, 361, 346, 94, 86, 73, 193, 10, 8, 5, 7, 3],
  [285, 346, 321, 298, 290, 106, 25, 8, 6, 0],
  [189, 324, 319, 131, 292, 199, 192, 96, 1, 0],
  [283, 360, 238, 336, 228, 75, 202, 106, 199, 51, 10, 7, 4, 0],
  [184, 178, 336, 227, 67, 53, 192, 96, 10, 7, 4, 0],
  [362, 275, 271, 76, 107, 199, 192, 96, 8, 7, 1, 0],
  [330, 346, 137, 85, 43, 202, 58, 198, 192, 10, 8, 5, 9, 7, 6, 0],
  [277, 322, 267, 82, 73, 202, 54, 11, 9, 6]]

private def chk75 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 33986697885 67751424000 569 577 wit75).isSome = true) := ⟨by decide +kernel⟩

private lemma main75 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 569 577 2 :=
  run_sound chk75.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit76 : List (List ℕ) :=
  [[365, 277, 92, 336, 298, 82, 74, 202, 106, 53, 10, 8, 5, 2, 1, 0],
  [329, 347, 93, 47, 55, 192, 96, 8, 6, 0],
  [281, 360, 95, 172, 298, 292, 58, 50, 10, 9],
  [369, 324, 138, 76, 59, 196, 10, 8, 5, 7, 2, 0],
  [285, 361, 273, 336, 83, 150, 57, 192, 96, 8, 9, 3],
  [189, 266, 251, 210, 199, 97, 7, 0],
  [367, 181, 272, 86, 249, 199, 51, 10, 8, 5, 9, 7, 1, 0],
  [367, 276, 319, 336, 298, 107, 193, 10, 8, 5, 2, 1],
  [280, 276, 261, 226, 78, 202, 58, 52, 96, 5, 6, 0],
  [282, 92, 336, 47, 75, 202, 200, 52, 192, 11, 10, 1],
  [279, 346, 343, 336, 132, 290, 58, 194, 192, 0],
  [360, 167, 336, 298, 126, 200, 28, 10, 8, 5, 9, 3],
  [333, 360, 346, 262, 298, 248, 216, 54, 10, 8, 1, 0],
  [285, 360, 346, 320, 47, 76, 59, 4, 6, 0],
  [189, 346, 94, 230, 212, 202, 200, 194, 11, 10, 9, 3],
  [367, 360, 275, 306, 291, 199, 193, 11, 8, 6, 1, 0],
  [283, 360, 346, 273, 313, 76, 199, 193, 11, 10, 7, 0],
  [328, 276, 137, 81, 75, 202, 199, 51, 11, 5, 2, 0],
  [280, 360, 95, 266, 251, 151, 36, 199, 11, 8, 2, 1],
  [279, 346, 94, 264, 224, 72, 29, 11, 10, 2, 1, 0]]

private def chk76 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 33986697885 67751424000 577 593 wit76).isSome = true) := ⟨by decide +kernel⟩

private lemma main76 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 577 593 2 :=
  run_sound chk76.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit77 : List (List ℕ) :=
  [[367, 325, 94, 314, 293, 217, 57, 51, 10, 4, 6, 0],
  [367, 360, 346, 317, 265, 298, 293, 241, 202, 50, 10, 8, 7, 6, 1, 0],
  [283, 360, 320, 171, 41, 199, 192, 11, 8, 9, 3, 0],
  [280, 360, 272, 266, 264, 247, 73, 201, 192, 11, 9, 6],
  [362, 180, 85, 298, 293, 216, 11, 8, 7, 0],
  [278, 360, 274, 268, 250, 292, 60, 8, 9, 3],
  [326, 95, 438, 168, 79, 202, 58, 49, 10, 7, 2, 0],
  [464, 373, 226, 138, 346, 146, 298, 56, 49, 8, 4, 3],
  [283, 360, 238, 87, 250, 76, 288, 203, 201, 192, 8, 9, 3, 0],
  [280, 360, 266, 336, 82, 219, 200, 198, 9, 3],
  [366, 276, 344, 231, 293, 288, 202, 58, 52, 192, 10, 8, 5, 7, 6, 0],
  [327, 274, 338, 312, 242, 202, 56, 26, 8, 7],
  [361, 346, 92, 337, 83, 79, 288, 72, 50, 192, 8, 6],
  [362, 360, 348, 336, 118, 72, 33, 192, 10, 9, 6, 0],
  [282, 276, 94, 336, 47, 202, 30, 10, 9, 1],
  [361, 322, 135, 81, 75, 35, 193, 5, 3, 0],
  [360, 347, 314, 298, 78, 192, 48, 7, 3, 0],
  [360, 239, 91, 298, 82, 73, 202, 106, 55, 192, 96, 10, 5, 3]]

private def chk77 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 33986697885 67751424000 593 0 wit77).isSome = true) := ⟨by decide +kernel⟩

private lemma main77 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 1)] 593 0 2 :=
  run_sound chk77.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit78 : List (List ℕ) :=
  [[539, 274, 508, 264, 115, 81, 298, 294, 24, 7, 1, 0]]

private def chk78 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 2)] 16959362244615 33808096078848 501 541 wit78).isSome = true) := ⟨by decide +kernel⟩

private lemma main78 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 2)] 501 541 2 :=
  run_sound chk78.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit79 : List (List ℕ) :=
  [[276, 536, 267, 226, 219, 105, 96, 7, 4, 0]]

private def chk79 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 2)] 16959362244615 33808096078848 541 569 wit79).isSome = true) := ⟨by decide +kernel⟩

private lemma main79 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 2)] 541 569 2 :=
  run_sound chk79.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit80 : List (List ℕ) :=
  [[514, 373, 485, 480, 83, 102, 298, 33, 10, 5, 4, 3],
  [143, 417, 528, 490, 92, 384, 168, 55, 49, 0]]

private def chk80 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 2)] 16959362244615 33808096078848 569 0 wit80).isSome = true) := ⟨by decide +kernel⟩

private lemma main80 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (499, 2)] 569 0 2 :=
  run_sound chk80.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit81 : List (List ℕ) :=
  []

private def chk81 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 68109615 135502848 499 499 wit81).isSome = true) := ⟨by decide +kernel⟩

private lemma main81 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 499 499 3 :=
  run_sound chk81.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit82 : List (List ℕ) :=
  []

private def chk82 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 68109615 135502848 501 503 wit82).isSome = true) := ⟨by decide +kernel⟩

private lemma main82 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 501 503 3 :=
  run_sound chk82.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit83 : List (List ℕ) :=
  [[370, 368, 363, 344, 230, 296, 290, 120, 192, 48, 6, 0],
  [370, 368, 361, 162, 43, 203, 194, 192, 11, 10, 2, 0],
  [370, 365, 360, 348, 346, 322, 343, 339, 298, 296, 294, 192, 96, 10, 6, 0],
  [370, 329, 344, 314, 298, 250, 39, 32, 192, 7, 2, 0],
  [370, 285, 142, 336, 299, 80, 103, 192, 11, 7, 4, 0],
  [370, 367, 363, 346, 322, 337, 298, 81, 27, 10, 2, 0],
  [370, 355, 344, 268, 290, 288, 202, 106, 30, 10, 8, 4],
  [370, 283, 305, 298, 290, 288, 202, 193, 24, 2, 6, 0],
  [370, 328, 173, 155, 222, 105, 192, 96, 3, 0],
  [370, 363, 346, 177, 155, 124, 203, 197, 99, 10, 8, 2, 6, 0],
  [370, 346, 235, 156, 37, 32, 97, 10, 8, 2, 6, 0],
  [334, 361, 347, 338, 222, 202, 32, 192, 8, 7],
  [334, 360, 348, 233, 336, 298, 148, 216, 194, 192, 24, 2],
  [190, 328, 175, 312, 117, 200, 99, 11, 5, 2],
  [190, 362, 324, 315, 148, 216, 194, 192, 48, 0],
  [190, 366, 346, 344, 336, 252, 288, 199, 193, 11, 10, 4, 1, 0],
  [190, 186, 180, 176, 337, 298, 250, 126, 19, 5, 1, 0],
  [368, 184, 360, 347, 154, 126, 202, 22, 10, 8, 5, 9, 7, 4, 1, 0],
  [368, 186, 346, 238, 171, 298, 288, 107, 104, 11, 8, 9],
  [368, 183, 143, 170, 154, 37, 104, 97, 7, 3],
  [368, 360, 346, 235, 228, 153, 202, 33, 96, 10, 4, 3],
  [332, 181, 315, 298, 152, 294, 107, 102, 96, 5, 3, 0],
  [365, 184, 179, 141, 298, 149, 100, 11, 9, 3],
  [365, 362, 180, 232, 155, 223, 120, 97, 10, 8, 5, 7, 3, 0],
  [365, 360, 180, 178, 172, 157, 145, 106, 193, 10, 8, 5, 4, 3],
  [188, 360, 346, 336, 298, 221, 104, 100, 97, 10, 5, 1],
  [369, 363, 179, 321, 336, 154, 148, 288, 202, 199, 97, 6],
  [369, 239, 172, 133, 129, 288, 107, 100, 1, 0],
  [189, 330, 160, 153, 22, 10, 8, 4, 1, 0],
  [189, 181, 345, 336, 154, 223, 288, 104, 31, 96, 10, 5, 1, 0],
  [283, 345, 155, 296, 202, 100, 192, 10, 8, 5, 9, 7, 4, 6],
  [328, 276, 336, 155, 113, 194, 11, 7, 4, 0],
  [184, 181, 321, 47, 145, 36, 50, 9],
  [278, 139, 298, 293, 42, 100, 13, 6],
  [182, 179, 137, 336, 155, 293, 146, 100, 192, 10, 8, 5, 9, 7, 4, 2, 6, 3],
  [181, 237, 312, 148, 216, 199, 11, 8, 4, 3]]

private def chk83 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 1)] 34259136345 68293435392 505 521 wit83).isSome = true) := ⟨by decide +kernel⟩

private lemma main83 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 1)] 505 521 2 :=
  run_sound chk83.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit84 : List (List ℕ) :=
  [[370, 365, 366, 347, 344, 338, 336, 299, 225, 203, 199, 30, 10, 8, 4, 1],
  [370, 333, 360, 348, 317, 336, 299, 125, 196, 5],
  [370, 367, 366, 346, 344, 139, 113, 106, 51, 8, 7, 1],
  [370, 283, 94, 85, 125, 107, 55, 11, 5, 2],
  [370, 184, 324, 133, 224, 121, 100, 10, 8, 5, 7, 6],
  [370, 182, 346, 322, 343, 336, 299, 225, 202, 106, 53, 192, 10, 8, 5, 7, 3, 0],
  [370, 186, 346, 236, 296, 121, 199, 97, 4, 0],
  [370, 347, 91, 298, 82, 288, 203, 194, 97, 10, 5, 0],
  [334, 346, 322, 136, 149, 288, 202, 32, 193, 10, 8, 9],
  [190, 362, 360, 140, 337, 298, 46, 37, 55, 10, 8, 2, 6, 0],
  [190, 186, 239, 235, 84, 289, 202, 31, 192, 12, 3, 0],
  [190, 327, 141, 132, 223, 288, 105, 192, 24, 7, 2, 0],
  [190, 323, 259, 295, 121, 200, 50, 10, 5, 1],
  [368, 184, 360, 347, 141, 336, 131, 220, 202, 106, 105, 97, 8, 2],
  [368, 362, 324, 177, 300, 288, 107, 105, 97, 10],
  [368, 326, 166, 251, 38, 53, 24, 7, 2, 0],
  [356, 319, 336, 152, 42, 56, 192, 10, 8, 5, 9, 7, 3, 0],
  [188, 362, 180, 345, 243, 192, 96, 4],
  [188, 326, 346, 230, 46, 42, 106, 102, 10, 8, 7, 3],
  [188, 186, 348, 133, 295, 202, 106, 105, 10, 8, 5, 7, 2, 0],
  [365, 360, 324, 316, 132, 220, 202, 104, 28, 10, 8, 4, 6, 0],
  [329, 360, 143, 268, 223, 216, 99, 10, 5, 4],
  [329, 320, 313, 152, 147, 101, 193, 10, 8, 5, 9, 6, 1, 0],
  [333, 360, 179, 174, 41, 202, 58, 10, 8, 5, 4, 1],
  [285, 340, 336, 220, 105, 97, 11, 10, 9, 1],
  [189, 183, 346, 266, 154, 208, 103, 99, 10, 7, 2, 1],
  [367, 360, 143, 131, 74, 100, 192, 11, 10, 7],
  [364, 360, 95, 171, 298, 211, 102, 24, 7, 2],
  [184, 360, 324, 336, 245, 202, 100, 10, 8, 2, 6, 0],
  [182, 310, 168, 212, 202, 34, 97, 10, 8, 5, 9, 3],
  [360, 179, 236, 168, 294, 120, 103, 192, 96, 5, 6, 0]]

private def chk84 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 1)] 34259136345 68293435392 521 523 wit84).isSome = true) := ⟨by decide +kernel⟩

private lemma main84 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 1)] 521 523 2 :=
  run_sound chk84.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit85 : List (List ℕ) :=
  [[370, 285, 360, 94, 337, 226, 203, 200, 192, 96, 10, 8, 5, 9, 7, 4, 2, 6, 1, 0],
  [370, 367, 363, 346, 340, 250, 202, 106, 198, 9, 1, 0],
  [370, 364, 360, 347, 338, 336, 298, 250, 43, 204, 192, 10, 2, 3],
  [370, 362, 360, 348, 320, 337, 298, 242, 202, 53, 192, 10, 8, 5, 9, 7, 6, 0],
  [370, 363, 323, 307, 68, 31, 10, 3],
  [370, 361, 180, 237, 336, 41, 36, 28, 10, 7, 2, 1],
  [334, 330, 346, 322, 319, 227, 290, 203, 29, 192, 96, 8, 9, 1],
  [286, 360, 348, 136, 298, 296, 288, 120, 194, 25, 8, 2, 6, 0],
  [190, 182, 324, 338, 298, 224, 75, 15, 4, 0],
  [190, 183, 336, 299, 290, 103, 192, 96, 8, 7, 2, 1],
  [190, 181, 322, 128, 105, 5, 4, 0],
  [368, 364, 275, 254, 295, 202, 53, 11, 10, 7, 2, 1],
  [368, 362, 360, 324, 264, 56, 192, 10, 8, 2, 1, 0],
  [368, 366, 180, 92, 71, 240, 103, 192, 24, 2, 1, 0],
  [368, 282, 260, 126, 104, 98, 10, 9, 1, 0],
  [332, 181, 178, 231, 298, 128, 200, 28, 10, 5, 2, 3],
  [188, 366, 323, 175, 131, 39, 100, 192, 10, 8, 5, 9, 7, 3],
  [188, 282, 238, 313, 154, 147, 202, 104, 192, 96, 8, 3],
  [188, 183, 346, 137, 47, 124, 202, 200, 192, 10, 8, 5, 7, 3],
  [188, 94, 336, 298, 154, 112, 100, 192, 11, 8, 2, 1],
  [281, 276, 316, 298, 153, 288, 202, 34, 99, 96, 5, 2, 1, 0],
  [369, 183, 276, 91, 148, 144, 101, 97, 10, 8, 5, 9, 7, 4, 2, 3, 1, 0],
  [285, 239, 314, 155, 297, 288, 202, 105, 25, 9],
  [189, 363, 237, 336, 298, 128, 144, 200, 27, 8],
  [189, 360, 179, 340, 168, 45, 288, 36, 198, 48, 4, 0],
  [331, 324, 340, 83, 217, 106, 100, 49, 9, 3],
  [187, 95, 312, 147, 202, 201, 96, 4, 6, 0],
  [362, 239, 232, 298, 223, 216, 33, 10, 8, 1],
  [183, 180, 336, 299, 242, 106, 99, 7, 3, 0],
  [275, 463, 326, 202, 386, 294, 11, 9, 3, 0]]

private def chk85 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 1)] 34259136345 68293435392 523 541 wit85).isSome = true) := ⟨by decide +kernel⟩

private lemma main85 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 1)] 523 541 2 :=
  run_sound chk85.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit86 : List (List ℕ) :=
  [[370, 278, 232, 247, 216, 194, 193, 8, 4, 0],
  [334, 330, 137, 296, 218, 194, 11, 8, 4, 3],
  [334, 324, 136, 79, 144, 54, 8, 7, 1, 0],
  [286, 360, 348, 346, 177, 298, 149, 203, 28, 10, 8, 5, 7, 0],
  [286, 95, 270, 82, 73, 194, 192, 24, 7, 3],
  [190, 347, 176, 336, 168, 76, 34, 193, 10, 8, 5, 9, 7, 4, 2, 6, 3, 0],
  [368, 280, 275, 88, 251, 288, 202, 24, 7, 6, 1, 0],
  [368, 326, 344, 336, 298, 82, 289, 200, 25, 3],
  [368, 361, 143, 314, 221, 36, 199, 99, 2, 3],
  [368, 360, 276, 268, 226, 205, 195, 8, 9, 2],
  [332, 360, 348, 236, 133, 221, 73, 196, 10, 8, 5, 9, 7, 4, 2, 0],
  [284, 360, 143, 337, 226, 147, 104, 97, 10, 8, 9, 3],
  [188, 363, 271, 264, 218, 202, 58, 54, 10, 8, 5, 9, 2, 3],
  [188, 361, 323, 319, 44, 197, 192, 96, 10, 2, 1, 0],
  [329, 346, 274, 264, 148, 36, 100, 192, 10, 8, 7, 6, 1, 0],
  [185, 360, 348, 94, 253, 217, 202, 192, 10, 4, 1, 0],
  [185, 180, 176, 87, 209, 202, 53, 192, 96, 8, 7, 6],
  [285, 143, 172, 312, 42, 101, 102, 10, 8, 5, 9, 7, 4, 3],
  [189, 360, 143, 316, 298, 65, 56, 10, 8, 5, 9, 7],
  [367, 360, 346, 169, 41, 18, 4, 1],
  [355, 321, 336, 130, 37, 55, 96, 5, 2, 3],
  [280, 274, 336, 168, 148, 216, 199, 11, 10, 6],
  [184, 322, 339, 122, 106, 51, 7, 1],
  [330, 346, 316, 250, 122, 106, 27, 8, 7, 2, 1, 0],
  [360, 347, 140, 336, 298, 249, 200, 99, 10, 8, 5, 9, 7, 4, 1, 0],
  [334, 275, 235, 84, 73, 200, 54, 10, 5, 1],
  [286, 325, 93, 296, 217, 195, 11, 10],
  [190, 347, 272, 265, 245, 288, 202, 200, 196, 96, 7, 1],
  [368, 367, 346, 322, 135, 129, 72, 196, 192, 8, 2, 3],
  [368, 364, 360, 344, 336, 250, 146, 29, 192, 96, 10, 8, 5, 2, 1, 0],
  [368, 182, 346, 322, 265, 45, 288, 35, 100, 192, 2, 0],
  [368, 181, 142, 174, 226, 202, 53, 25, 9, 1],
  [332, 277, 273, 85, 202, 96, 1, 0],
  [332, 324, 273, 133, 82, 39, 197, 10, 8, 5, 9, 7, 2, 3],
  [284, 276, 266, 298, 248, 123, 58, 30, 10, 7, 6, 0],
  [188, 360, 276, 237, 336, 298, 250, 36, 194, 10, 8, 2, 6, 0],
  [365, 360, 346, 238, 138, 241, 200, 28, 10, 6, 1, 0],
  [353, 346, 343, 336, 152, 288, 203, 192, 10, 8, 5, 9, 7, 1],
  [369, 324, 302, 148, 202, 34, 193, 10, 8, 3],
  [189, 361, 143, 85, 242, 107, 31, 2, 1, 0],
  [189, 360, 348, 320, 169, 46, 288, 100, 96, 7, 6, 0],
  [367, 361, 179, 235, 155, 247, 203, 26, 10, 7],
  [331, 360, 177, 336, 227, 242, 202, 200, 192, 96, 7, 2, 1, 0],
  [364, 360, 346, 341, 169, 65, 106, 52, 5, 0],
  [352, 272, 264, 148, 101, 195, 8, 4],
  [366, 320, 87, 41, 288, 107, 104, 96, 7, 0],
  [279, 346, 272, 336, 248, 240, 98, 24, 4, 0],
  [180, 272, 312, 151, 288, 35, 31, 4, 6, 0]]

private def chk86 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 1)] 34259136345 68293435392 541 557 wit86).isSome = true) := ⟨by decide +kernel⟩

private lemma main86 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 1)] 541 557 2 :=
  run_sound chk86.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit87 : List (List ℕ) :=
  [[368, 283, 360, 347, 248, 222, 200, 195, 10, 1],
  [368, 280, 360, 310, 77, 288, 200, 31, 10, 0],
  [368, 362, 325, 272, 135, 293, 288, 57, 25, 8, 7, 6],
  [368, 330, 344, 250, 242, 36, 194, 192, 5, 2, 6, 0],
  [332, 349, 342, 81, 107, 49, 10, 3],
  [284, 361, 275, 172, 296, 288, 53, 192, 96, 10, 8, 6],
  [188, 181, 136, 251, 81, 202, 106, 54, 10, 8, 5, 9, 7, 2],
  [188, 276, 141, 336, 128, 203, 57, 192, 96, 10, 8, 7, 4, 0],
  [353, 266, 46, 219, 105, 24, 6, 0],
  [281, 277, 235, 130, 288, 216, 103, 192, 5, 6],
  [369, 360, 276, 136, 298, 80, 288, 35, 55, 10, 8, 4],
  [369, 346, 236, 69, 51, 7, 2, 1],
  [189, 347, 232, 129, 288, 194, 11, 7, 2, 0],
  [283, 360, 180, 228, 78, 202, 106, 194, 10, 8, 4, 0],
  [283, 346, 92, 133, 81, 73, 52, 11, 8, 4, 1, 0],
  [352, 140, 229, 128, 217, 106, 100, 96, 9, 3],
  [184, 274, 313, 79, 202, 101, 10, 8, 5, 9, 1, 0],
  [330, 346, 341, 169, 242, 72, 103, 192, 11, 9, 6, 0],
  [363, 95, 235, 155, 123, 202, 101, 192, 8, 2, 6, 0],
  [368, 278, 347, 268, 298, 224, 73, 34, 192, 24, 9, 1],
  [368, 282, 179, 312, 247, 37, 32, 193, 48, 9, 2, 1],
  [368, 360, 313, 250, 294, 200, 50, 10, 8, 5, 9, 7],
  [284, 361, 275, 271, 298, 77, 36, 199, 195, 10, 8, 5, 7, 2],
  [188, 360, 274, 162, 242, 202, 104, 49, 8, 7, 1, 0],
  [365, 95, 163, 152, 107, 31, 5, 2],
  [329, 181, 272, 133, 46, 98, 5, 4],
  [281, 360, 348, 177, 336, 47, 219, 202, 57, 10, 8, 5, 9, 1],
  [185, 346, 94, 231, 82, 222, 58, 51, 4, 3],
  [285, 277, 340, 126, 106, 50, 11, 8, 7, 2, 1, 0],
  [285, 324, 141, 132, 81, 51, 10, 4],
  [331, 360, 143, 88, 130, 240, 105, 11, 10, 6],
  [280, 360, 346, 343, 336, 131, 64, 53, 11, 8, 2, 1],
  [184, 360, 346, 178, 313, 154, 289, 101, 5, 6],
  [362, 346, 178, 171, 152, 202, 29, 192, 11, 7],
  [363, 346, 175, 264, 153, 72, 54, 10, 8, 5, 9, 0],
  [360, 274, 234, 295, 60, 49, 10, 3],
  [431, 450, 436, 336, 225, 144, 196, 96, 5, 3],
  [276, 188, 490, 221, 341, 337, 106, 19, 7, 3]]

private def chk87 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 1)] 34259136345 68293435392 557 569 wit87).isSome = true) := ⟨by decide +kernel⟩

private lemma main87 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 1)] 557 569 2 :=
  run_sound chk87.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit88 : List (List ℕ) :=
  [[368, 276, 319, 79, 288, 59, 33, 10, 8, 5, 9, 2],
  [332, 275, 87, 47, 78, 203, 52, 10, 5, 2],
  [188, 346, 175, 298, 73, 199, 192, 10, 5, 2, 1, 0],
  [353, 346, 317, 336, 132, 242, 27, 8, 7, 3],
  [281, 361, 346, 238, 84, 45, 288, 202, 34, 195, 9, 1],
  [281, 360, 180, 135, 295, 59, 100, 5],
  [333, 360, 346, 142, 85, 129, 101, 25, 8, 2],
  [285, 95, 138, 249, 58, 194, 192, 96, 8, 9],
  [367, 327, 346, 251, 75, 202, 57, 49, 10, 8, 4, 3],
  [367, 361, 346, 257, 218, 107, 96, 7, 1, 0],
  [364, 346, 320, 265, 247, 61, 26, 10, 5, 4],
  [278, 276, 302, 123, 52, 192, 8, 7, 2, 1],
  [182, 346, 235, 336, 247, 101, 99, 8, 4, 0],
  [183, 346, 344, 336, 299, 242, 32, 10, 8, 5, 9, 7, 2, 0],
  [371, 183, 442, 270, 154, 217, 101, 51, 7, 3],
  [539, 379, 362, 394, 320, 145, 290, 48, 5, 2, 1, 0],
  [284, 186, 237, 299, 74, 33, 192, 10, 8, 5, 9, 7, 4, 1],
  [365, 361, 94, 230, 250, 76, 72, 105, 10, 8, 5, 2],
  [329, 360, 347, 319, 336, 241, 53, 10, 3, 0],
  [281, 360, 347, 237, 298, 130, 37, 56, 195, 5, 1, 0],
  [281, 272, 336, 251, 211, 57, 192, 96, 10, 8, 7, 2, 1, 0],
  [285, 361, 95, 162, 241, 202, 199, 27, 10, 8, 2, 0],
  [189, 347, 265, 298, 80, 288, 36, 199, 49, 10, 7, 6],
  [367, 361, 175, 264, 244, 22, 11, 7, 2, 0],
  [367, 360, 179, 264, 211, 27, 9, 0],
  [280, 360, 346, 238, 301, 40, 203, 28, 9, 1],
  [282, 347, 86, 298, 288, 72, 31, 96, 7, 2],
  [327, 346, 272, 86, 224, 200, 54, 10, 2, 1],
  [181, 312, 76, 288, 199, 97, 8, 2],
  [329, 360, 95, 85, 293, 203, 201, 10, 8, 5, 9, 7, 4, 0],
  [281, 360, 347, 93, 265, 45, 59, 55, 192, 96, 10, 8, 7, 6],
  [333, 347, 172, 298, 128, 59, 194, 192, 96, 8, 7, 6],
  [285, 361, 322, 265, 79, 107, 192, 96, 10, 7, 6, 0],
  [367, 186, 238, 312, 247, 202, 106, 50, 10, 8, 4, 1],
  [367, 276, 315, 226, 102, 10],
  [283, 360, 276, 269, 251, 225, 34, 11, 9, 6],
  [283, 346, 320, 87, 122, 106, 192, 10, 8, 7, 3, 0],
  [278, 360, 271, 228, 81, 241, 202, 104, 4, 0],
  [360, 89, 336, 131, 148, 54, 11, 2, 1, 0],
  [538, 512, 490, 236, 85, 118, 53, 192, 10, 8, 7, 3],
  [431, 506, 490, 139, 116, 56, 3, 0],
  [285, 360, 323, 265, 248, 75, 59, 52, 10, 8, 5, 9, 7, 1],
  [367, 361, 346, 317, 85, 298, 151, 202, 199, 48, 4, 0],
  [367, 360, 347, 268, 298, 82, 78, 202, 197, 192, 96, 7, 2, 1],
  [283, 360, 346, 272, 170, 41, 202, 50, 7, 0],
  [280, 360, 346, 142, 215, 144, 19, 8, 3, 0],
  [362, 360, 344, 146, 58, 49, 10, 8, 5, 6, 1, 0],
  [326, 346, 236, 264, 248, 75, 59, 53, 99, 8, 6, 0],
  [287, 320, 299, 79, 384, 107, 51, 10, 1, 0],
  [275, 267, 490, 136, 81, 107, 98, 8, 7, 6, 1, 0]]

private def chk88 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 1)] 34259136345 68293435392 569 593 wit88).isSome = true) := ⟨by decide +kernel⟩

private lemma main88 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 1)] 569 593 2 :=
  run_sound chk88.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit89 : List (List ℕ) :=
  [[283, 325, 94, 85, 298, 77, 75, 202, 106, 194, 11, 8, 7, 2, 1, 0],
  [283, 360, 346, 273, 83, 249, 241, 59, 11, 8, 7, 6],
  [280, 360, 274, 336, 298, 225, 288, 202, 199, 192, 48, 7, 3, 0],
  [278, 360, 238, 265, 250, 73, 202, 56, 194, 10, 1, 0],
  [363, 272, 90, 250, 241, 202, 56, 192, 11, 9, 6, 0],
  [361, 275, 273, 248, 288, 59, 194, 192, 48, 8, 4, 3],
  [280, 360, 238, 313, 250, 43, 36, 5, 4, 3],
  [366, 324, 343, 337, 298, 151, 202, 194, 192, 11, 6, 0],
  [361, 346, 343, 337, 248, 75, 23, 192, 10, 4],
  [274, 338, 312, 76, 288, 202, 22, 5],
  [282, 324, 271, 337, 78, 59, 57, 27, 3, 0],
  [360, 323, 235, 248, 78, 202, 19, 9, 6, 0]]

private def chk89 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 1)] 34259136345 68293435392 593 0 wit89).isSome = true) := ⟨by decide +kernel⟩

private lemma main89 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 1)] 593 0 2 :=
  run_sound chk89.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit90 : List (List ℕ) :=
  [[383, 373, 390, 202, 100, 152, 294, 288, 144, 8, 6, 0]]

private def chk90 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 2)] 17232345581535 34351733505024 505 541 wit90).isSome = true) := ⟨by decide +kernel⟩

private lemma main90 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 2)] 505 541 2 :=
  run_sound chk90.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit91 : List (List ℕ) :=
  [[552, 134, 485, 217, 169, 28, 48, 7, 3, 0]]

private def chk91 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 2)] 17232345581535 34351733505024 541 569 wit91).isSome = true) := ⟨by decide +kernel⟩

private lemma main91 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 2)] 541 569 2 :=
  run_sound chk91.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit92 : List (List ℕ) :=
  [[516, 379, 491, 246, 172, 72, 151, 288, 144, 8, 7, 6],
  [276, 537, 468, 208, 196, 296, 289, 5, 3, 0],
  [420, 268, 490, 209, 343, 169, 28, 11, 8, 6]]

private def chk92 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 2)] 17232345581535 34351733505024 569 0 wit92).isSome = true) := ⟨by decide +kernel⟩

private lemma main92 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (503, 2)] 569 0 2 :=
  run_sound chk92.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit93 : List (List ℕ) :=
  []

private def chk93 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 68109615 135502848 503 503 wit93).isSome = true) := ⟨by decide +kernel⟩

private lemma main93 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 503 503 3 :=
  run_sound chk93.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit94 : List (List ℕ) :=
  []

private def chk94 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 68109615 135502848 505 509 wit94).isSome = true) := ⟨by decide +kernel⟩

private lemma main94 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 505 509 3 :=
  run_sound chk94.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit95 : List (List ℕ) :=
  [[370, 365, 360, 313, 298, 223, 288, 202, 200, 199, 195, 11, 2, 1],
  [370, 367, 330, 140, 336, 296, 292, 108, 192, 96, 5, 3],
  [370, 367, 239, 338, 298, 224, 288, 35, 28, 11, 10, 2, 1, 0],
  [370, 362, 361, 255, 40, 36, 199, 26, 10, 8, 9, 2],
  [370, 330, 321, 116, 202, 199, 102, 10, 8, 5, 7, 0],
  [370, 324, 89, 298, 82, 120, 33, 192, 11, 10],
  [358, 269, 298, 221, 288, 60, 192, 11, 4, 0],
  [334, 361, 346, 344, 234, 128, 288, 120, 192, 11, 8, 2],
  [190, 182, 346, 344, 133, 296, 243, 33, 48, 6],
  [190, 361, 346, 141, 312, 41, 288, 202, 33, 192, 10, 7, 2, 0],
  [368, 187, 360, 176, 133, 148, 98, 11, 10, 2, 6, 0],
  [368, 364, 347, 343, 336, 300, 289, 202, 199, 192, 96, 2],
  [368, 362, 360, 324, 136, 298, 296, 289, 198, 10, 8, 9, 3, 0],
  [368, 282, 342, 153, 203, 55, 10, 8, 5, 4, 6, 0],
  [368, 361, 142, 298, 146, 35, 28, 96, 8, 4, 1, 0],
  [368, 360, 323, 339, 130, 147, 202, 105, 25, 8, 9, 1],
  [188, 362, 143, 41, 288, 107, 8, 7, 4, 0],
  [188, 325, 346, 338, 298, 130, 74, 194, 11, 10, 4, 1],
  [188, 360, 347, 232, 155, 41, 216, 54],
  [329, 361, 346, 176, 90, 117, 96, 5, 2, 3],
  [281, 344, 336, 131, 151, 120, 29, 11, 8, 1],
  [369, 360, 261, 298, 223, 144, 104, 97, 10, 4],
  [357, 316, 124, 216, 33, 192, 11, 8, 7, 1],
  [189, 325, 237, 336, 132, 148, 288, 202, 200, 102, 11, 5, 1, 0],
  [189, 346, 142, 234, 226, 147, 201, 192, 11, 5, 2, 3],
  [331, 360, 143, 306, 145, 32, 24, 3],
  [364, 239, 141, 228, 294, 202, 196, 10, 9, 6],
  [362, 239, 340, 336, 128, 288, 201, 30, 8, 4],
  [186, 346, 341, 336, 227, 127, 120, 103, 99, 8, 7, 6],
  [538, 508, 402, 196, 384, 106, 30, 10, 8, 3]]

private def chk95 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (509, 1)] 34667794035 69106452480 511 523 wit95).isSome = true) := ⟨by decide +kernel⟩

private lemma main95 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (509, 1)] 511 523 2 :=
  run_sound chk95.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit96 : List (List ℕ) :=
  [[370, 367, 183, 93, 299, 128, 22, 8, 4, 3],
  [370, 331, 346, 140, 46, 291, 199, 25, 8, 4, 1, 0],
  [370, 362, 180, 271, 250, 37, 106, 9, 2, 1],
  [370, 183, 178, 296, 37, 31, 10, 8, 2, 0],
  [334, 326, 344, 315, 298, 250, 145, 192, 11, 10, 6, 0],
  [334, 330, 142, 336, 312, 226, 122, 202, 57, 10, 5, 2, 6, 0],
  [334, 360, 346, 303, 288, 120, 194, 11, 9, 6],
  [190, 363, 346, 140, 336, 299, 39, 202, 16, 5, 2, 1],
  [190, 360, 344, 135, 298, 81, 202, 33, 192, 11, 5, 6],
  [368, 364, 274, 336, 299, 225, 121, 106, 98, 10, 5, 2],
  [368, 280, 346, 233, 336, 168, 67, 101, 11, 10, 7, 2],
  [368, 326, 275, 337, 76, 34, 195, 5, 2, 0],
  [368, 183, 346, 341, 298, 46, 241, 105, 11, 8, 4, 3],
  [368, 360, 314, 152, 241, 201, 11, 10, 7, 2],
  [356, 340, 292, 106, 198, 9],
  [188, 366, 346, 140, 227, 45, 202, 106, 103, 192, 11, 8, 7, 2],
  [188, 180, 236, 157, 246, 200, 51, 5],
  [353, 346, 140, 208, 56, 10, 8, 5, 9, 7, 2, 0],
  [329, 360, 238, 174, 251, 202, 106, 103, 25, 10],
  [369, 349, 230, 299, 123, 29, 97, 10, 9, 3],
  [333, 360, 348, 341, 229, 40, 104, 25, 5, 2, 1, 0],
  [333, 180, 177, 336, 41, 60, 192, 8],
  [189, 323, 235, 155, 151, 288, 36, 105, 96, 7, 4, 0],
  [367, 360, 178, 172, 298, 46, 42, 34, 97, 11, 8, 9],
  [364, 183, 231, 249, 202, 106, 195, 3],
  [280, 178, 316, 224, 288, 144, 193, 5, 3, 0],
  [366, 167, 300, 288, 202, 105, 97, 10, 8, 2, 1, 0],
  [325, 175, 226, 145, 35, 97, 48, 0]]

private def chk96 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (509, 1)] 34667794035 69106452480 523 541 wit96).isSome = true) := ⟨by decide +kernel⟩

private lemma main96 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (509, 1)] 523 541 2 :=
  run_sound chk96.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit97 : List (List ℕ) :=
  [[370, 276, 343, 336, 224, 289, 202, 56, 193, 5],
  [334, 180, 299, 117, 106, 192, 96, 8, 7, 2],
  [286, 276, 93, 296, 110, 55, 6, 0],
  [368, 367, 360, 346, 317, 336, 38, 202, 194, 192, 96, 2],
  [368, 331, 360, 346, 274, 299, 148, 107, 26, 10, 8, 9, 3, 0],
  [368, 364, 322, 234, 77, 203, 101, 192, 10, 7],
  [368, 330, 346, 172, 47, 40, 202, 199, 30, 5, 2, 1],
  [368, 360, 275, 170, 298, 226, 58, 30, 6, 0],
  [332, 181, 93, 336, 298, 250, 73, 33, 11, 8, 9, 1],
  [332, 347, 233, 336, 299, 295, 73, 199, 192, 96, 10, 3],
  [188, 363, 322, 231, 298, 46, 205, 193, 10, 8, 5, 7],
  [188, 324, 233, 336, 228, 294, 200, 25, 9, 2],
  [365, 143, 268, 298, 224, 121, 199, 192, 5, 2, 1, 0],
  [329, 361, 175, 250, 241, 56, 97, 8],
  [369, 314, 84, 223, 288, 57, 24, 4, 6, 0],
  [189, 181, 346, 94, 229, 152, 59, 54, 10, 5, 4, 3],
  [189, 360, 274, 231, 289, 104, 24, 7, 3, 0],
  [367, 277, 235, 132, 146, 202, 200, 52, 8, 7, 4, 0],
  [331, 346, 94, 336, 155, 148, 120, 103, 192, 11, 1, 0],
  [364, 346, 238, 229, 154, 207, 192, 11, 10, 9, 1, 0],
  [328, 95, 266, 298, 221, 107, 101, 54, 2, 0],
  [182, 136, 298, 152, 202, 106, 100, 192, 96, 10, 5, 2, 1, 0],
  [183, 346, 339, 298, 124, 28, 96, 8, 4, 0],
  [371, 463, 490, 153, 202, 98, 10, 5, 2, 3],
  [468, 534, 91, 113, 29, 25, 10, 2]]

private def chk97 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (509, 1)] 34667794035 69106452480 541 547 wit97).isSome = true) := ⟨by decide +kernel⟩

private lemma main97 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (509, 1)] 541 547 2 :=
  run_sound chk97.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit98 : List (List ℕ) :=
  [[286, 360, 167, 312, 210, 48, 2, 3],
  [368, 367, 276, 314, 84, 76, 203, 196, 192, 48, 7, 6, 1, 0],
  [368, 364, 360, 346, 178, 227, 36, 33, 192, 24, 2, 1],
  [368, 328, 324, 261, 153, 202, 194, 11, 5, 6, 1, 0],
  [368, 362, 346, 317, 293, 202, 57, 24, 7, 1],
  [368, 347, 271, 155, 151, 33, 13, 6, 1, 0],
  [332, 360, 346, 142, 299, 148, 58, 51, 10, 2],
  [284, 95, 336, 251, 79, 203, 100, 10, 5, 2, 6, 0],
  [188, 361, 323, 336, 298, 70, 106, 192, 96, 10, 8, 5, 2, 3],
  [365, 181, 345, 336, 297, 288, 197, 97, 7, 2],
  [329, 360, 347, 237, 336, 47, 127, 36, 57, 10, 9, 1],
  [281, 360, 143, 175, 298, 248, 32, 193, 10, 7, 2, 0],
  [369, 361, 261, 76, 203, 97, 10, 5, 2, 1],
  [189, 361, 95, 174, 65, 101, 99, 8, 7, 0],
  [367, 324, 157, 217, 34, 192, 96, 6, 1, 0],
  [331, 360, 346, 178, 138, 298, 130, 120, 102, 10, 8, 5, 9, 7, 2, 0],
  [187, 277, 320, 90, 298, 43, 203, 192, 11, 7, 2, 1],
  [280, 276, 136, 226, 146, 202, 199, 27, 10, 7, 2, 1],
  [362, 179, 232, 154, 217, 202, 192, 8, 7, 6],
  [278, 239, 172, 168, 151, 288, 202, 199, 97, 10, 8, 2, 1, 0],
  [346, 269, 336, 76, 58, 25, 8, 6]]

private def chk98 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (509, 1)] 34667794035 69106452480 547 557 wit98).isSome = true) := ⟨by decide +kernel⟩

private lemma main98 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (509, 1)] 547 557 2 :=
  run_sound chk98.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit99 : List (List ℕ) :=
  [[368, 362, 361, 346, 269, 83, 40, 202, 106, 193, 11, 5, 3, 0],
  [368, 330, 95, 136, 297, 288, 196, 192, 11, 3],
  [368, 363, 237, 228, 76, 216, 199, 30, 8, 0],
  [356, 346, 321, 298, 250, 210, 194, 192, 11, 5, 2, 3],
  [284, 360, 347, 272, 149, 288, 199, 192, 9, 1],
  [365, 183, 346, 337, 298, 76, 107, 54, 10, 5],
  [329, 361, 346, 165, 150, 202, 106, 199, 27, 8, 4, 3],
  [329, 360, 323, 343, 47, 292, 102, 10, 8, 5, 2, 3],
  [281, 346, 178, 85, 81, 22, 5, 2, 1, 0],
  [333, 360, 346, 93, 336, 36, 55, 192, 11, 5, 4, 3],
  [285, 324, 268, 251, 292, 36, 31, 12],
  [189, 181, 269, 312, 288, 36, 102, 10, 8, 4, 1, 0],
  [331, 143, 264, 289, 33, 192, 11, 1],
  [184, 360, 239, 231, 77, 107, 29, 11, 10, 9, 1, 0],
  [184, 94, 135, 130, 123, 22, 10, 8, 5, 9, 2, 1],
  [278, 323, 319, 336, 154, 288, 59, 193, 10, 8, 5, 9, 4, 0],
  [183, 143, 172, 298, 224, 36, 57, 10, 8, 5, 9, 1],
  [503, 277, 343, 132, 388, 72, 28, 10, 8, 7, 4, 0],
  [468, 273, 179, 436, 390, 59, 295, 10, 8, 5, 9, 7, 4, 2],
  [368, 360, 346, 93, 336, 264, 220, 72, 194, 192, 24, 7],
  [356, 160, 297, 203, 57, 193, 7, 2, 1, 0],
  [284, 363, 346, 344, 86, 44, 36, 196, 192, 10, 8, 7, 6, 0],
  [365, 361, 275, 232, 45, 288, 202, 105, 10, 5],
  [329, 277, 142, 336, 44, 241, 19, 5, 4, 0],
  [281, 360, 323, 314, 298, 69, 200, 31, 7, 2, 1, 0],
  [281, 314, 84, 243, 20, 10, 7, 6],
  [333, 346, 178, 299, 289, 32, 49, 8, 4, 0],
  [189, 360, 176, 84, 81, 288, 202, 106, 199, 192, 11, 10, 9, 6],
  [367, 361, 95, 271, 336, 130, 62, 193, 10, 8, 5, 9, 7, 3],
  [367, 360, 324, 232, 298, 128, 75, 104, 192, 11, 5, 4],
  [328, 346, 272, 265, 248, 207, 50, 10, 8, 5, 9, 7, 4, 3],
  [182, 346, 89, 336, 298, 152, 216, 199, 9, 0],
  [186, 346, 236, 301, 288, 106, 192, 10, 7, 2, 1, 0],
  [277, 236, 336, 168, 122, 59, 103, 192, 10, 8, 5, 4]]

private def chk99 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (509, 1)] 34667794035 69106452480 557 569 wit99).isSome = true) := ⟨by decide +kernel⟩

private lemma main99 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (509, 1)] 557 569 2 :=
  run_sound chk99.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit100 : List (List ℕ) :=
  [[284, 282, 233, 46, 210, 194, 13, 0],
  [284, 95, 338, 47, 43, 35, 31, 10, 8, 7, 3, 0],
  [329, 360, 348, 310, 293, 288, 240, 199, 49, 7, 1, 0],
  [281, 360, 143, 267, 298, 76, 120, 192, 10, 2, 1, 0],
  [333, 360, 346, 320, 85, 296, 288, 35, 30, 10, 8, 2, 1, 0],
  [285, 361, 317, 336, 132, 220, 202, 199, 30, 10, 7, 1],
  [189, 92, 298, 297, 203, 194, 11, 10, 9, 3],
  [367, 360, 92, 312, 81, 202, 199, 27, 7, 1],
  [283, 360, 324, 171, 147, 102, 10, 7, 4, 0],
  [283, 346, 142, 134, 46, 288, 200, 194, 11, 10, 7, 2, 1, 0],
  [326, 346, 272, 138, 298, 209, 202, 57, 192, 10, 8, 5, 9, 2, 1, 0],
  [360, 346, 236, 337, 298, 246, 58, 49, 5, 6],
  [515, 361, 233, 480, 124, 193, 10, 8, 5, 4, 1, 0],
  [468, 421, 487, 168, 338, 298, 106, 51, 10, 9, 6, 0],
  [365, 327, 346, 94, 230, 298, 202, 57, 192, 96, 2, 3],
  [329, 346, 166, 251, 45, 288, 32, 96, 11, 6, 1, 0],
  [185, 360, 178, 133, 81, 240, 56, 192, 96, 5, 2, 0],
  [285, 361, 266, 84, 129, 200, 52, 10, 8, 7, 3, 0],
  [285, 360, 346, 166, 251, 243, 202, 104, 97, 8, 6, 0],
  [367, 183, 178, 336, 226, 288, 57, 10, 8, 7],
  [331, 360, 274, 87, 298, 294, 32, 10, 8, 5, 9, 7, 2, 1],
  [283, 274, 155, 247, 20, 10, 8, 7, 3, 0],
  [364, 347, 134, 248, 107, 50, 2, 1],
  [182, 94, 228, 247, 61, 98, 10, 8, 4, 0],
  [538, 424, 177, 83, 295, 120, 105, 11, 2, 1],
  [191, 427, 419, 439, 408, 127, 336, 101, 288, 8, 9, 1],
  [185, 179, 336, 226, 240, 199, 54, 10, 7, 3],
  [285, 325, 274, 266, 264, 149, 72, 53, 192, 96, 8, 9, 3, 0],
  [367, 363, 317, 265, 82, 242, 203, 55, 192, 96, 10, 8, 6, 0],
  [367, 361, 95, 237, 248, 75, 202, 58, 51, 10, 8, 5, 9, 7, 4, 2, 3, 0],
  [331, 275, 271, 156, 73, 53, 25, 5, 4, 0],
  [352, 272, 90, 297, 35, 28, 11, 5],
  [184, 323, 175, 131, 76, 202, 106, 57, 25, 8, 4, 3],
  [362, 360, 346, 142, 265, 298, 245, 144, 28, 10, 8, 7, 2, 1],
  [360, 95, 271, 298, 77, 288, 56, 25, 4, 0]]

private def chk100 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (509, 1)] 34667794035 69106452480 569 587 wit100).isSome = true) := ⟨by decide +kernel⟩

private lemma main100 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (509, 1)] 569 587 2 :=
  run_sound chk100.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit101 : List (List ℕ) :=
  [[367, 360, 346, 274, 234, 298, 80, 240, 31, 10, 7, 2],
  [283, 324, 88, 336, 298, 149, 199, 193, 10, 5, 6, 0],
  [364, 276, 317, 83, 76, 288, 202, 58, 194, 5],
  [362, 360, 348, 341, 298, 249, 121, 199, 193, 10, 5, 2, 6, 0],
  [330, 172, 298, 81, 73, 201, 192, 96, 8, 7, 2, 0],
  [361, 346, 305, 288, 72, 101, 192, 10, 8, 5, 7, 6, 1, 0],
  [360, 180, 271, 336, 228, 74, 53, 193, 7, 3],
  [280, 347, 317, 264, 80, 288, 36, 33, 192, 96, 9, 2],
  [362, 360, 276, 269, 264, 224, 288, 52, 192, 10, 8, 5, 9, 4],
  [282, 275, 233, 336, 155, 120, 192, 96, 5, 2],
  [360, 346, 344, 270, 299, 221, 53, 51, 5, 2, 6, 0],
  [282, 275, 336, 71, 216, 199, 30, 10, 8, 5, 9, 0],
  [360, 344, 266, 247, 53, 193, 11, 10, 7, 0],
  [538, 533, 491, 434, 432, 250, 75, 22, 5, 3],
  [538, 464, 459, 442, 400, 341, 37, 33, 288, 11, 8, 7, 6, 0]]

private def chk101 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (509, 1)] 34667794035 69106452480 587 0 wit101).isSome = true) := ⟨by decide +kernel⟩

private lemma main101 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (509, 1)] 587 0 2 :=
  run_sound chk101.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit102 : List (List ℕ) :=
  [[538, 473, 485, 480, 197, 432, 96, 294, 288, 10, 8, 5, 9, 7, 6, 0],
  [540, 267, 227, 451, 436, 296, 146, 48, 1, 0],
  [552, 513, 372, 486, 83, 318, 33, 11, 9, 1]]

private def chk102 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (509, 2)] 17645907163815 35175319815168 511 569 wit102).isSome = true) := ⟨by decide +kernel⟩

private lemma main102 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (509, 2)] 511 569 2 :=
  run_sound chk102.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit103 : List (List ℕ) :=
  [[552, 511, 372, 386, 343, 298, 296, 30, 10, 8, 9, 1],
  [515, 141, 490, 487, 480, 80, 63, 294, 8, 7, 1, 0],
  [515, 415, 504, 463, 346, 339, 298, 296, 289, 8, 7, 2, 1, 0]]

private def chk103 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (509, 2)] 17645907163815 35175319815168 569 0 wit103).isSome = true) := ⟨by decide +kernel⟩

private lemma main103 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (509, 2)] 569 0 2 :=
  run_sound chk103.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit104 : List (List ℕ) :=
  []

private def chk104 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 68109615 135502848 509 509 wit104).isSome = true) := ⟨by decide +kernel⟩

private lemma main104 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 509 509 3 :=
  run_sound chk104.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit105 : List (List ℕ) :=
  []

private def chk105 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 68109615 135502848 511 521 wit105).isSome = true) := ⟨by decide +kernel⟩

private lemma main105 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 511 521 3 :=
  run_sound chk105.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit106 : List (List ℕ) :=
  [[370, 362, 361, 344, 338, 336, 312, 298, 211, 200, 196, 192, 96, 7],
  [370, 330, 340, 46, 39, 106, 192, 11, 9, 1],
  [334, 326, 346, 344, 136, 298, 44, 289, 107, 31, 192, 10, 2, 0],
  [334, 325, 344, 231, 43, 31, 10, 4, 1, 0],
  [190, 363, 346, 298, 154, 42, 107, 196, 192, 10, 8, 5, 4, 0],
  [190, 361, 347, 141, 336, 298, 154, 289, 202, 106, 33, 193, 10, 5, 4, 3],
  [368, 331, 360, 324, 170, 155, 151, 288, 104, 193, 8, 9, 3, 0],
  [368, 184, 344, 168, 129, 205, 192, 11, 8, 7, 6, 0],
  [368, 354, 87, 37, 100, 192, 11, 8, 1, 0],
  [368, 360, 348, 235, 226, 122, 200, 11, 8, 4],
  [368, 346, 238, 313, 130, 42, 200, 27, 10, 5, 2, 1],
  [332, 181, 346, 236, 234, 128, 288, 202, 106, 201, 192, 96, 7, 3],
  [188, 330, 236, 138, 44, 288, 203, 33, 11, 7, 3, 0],
  [188, 361, 239, 139, 298, 296, 288, 100, 97, 10, 5, 0],
  [188, 360, 348, 322, 298, 224, 222, 197, 192, 11, 8, 2],
  [329, 346, 142, 157, 107, 197, 192, 8, 7, 6, 1, 0],
  [185, 323, 177, 336, 299, 127, 202, 101, 30, 5, 2, 0],
  [333, 323, 343, 114, 30, 10, 8, 5, 7, 6, 1, 0],
  [189, 183, 346, 176, 313, 130, 42, 35, 25, 8, 2, 1],
  [189, 40, 202, 199, 10, 8, 9, 3],
  [331, 360, 348, 341, 229, 292, 216, 101, 98, 10, 8, 5, 9, 1],
  [331, 180, 177, 336, 295, 202, 97, 7, 4, 0],
  [184, 360, 346, 230, 227, 218, 28, 8, 9, 2],
  [362, 336, 168, 43, 106, 193, 10, 8, 7, 0],
  [363, 322, 172, 298, 212, 202, 103, 97, 10, 8, 5, 7, 6, 0],
  [346, 237, 336, 298, 110, 100, 24, 7, 4, 0],
  [286, 325, 274, 336, 299, 221, 288, 203, 200, 54, 8, 7, 1, 0],
  [368, 331, 360, 143, 83, 222, 202, 106, 196, 4],
  [368, 328, 360, 346, 175, 47, 295, 203, 105, 7, 6, 0],
  [368, 362, 344, 336, 155, 126, 200, 28, 192, 2, 1, 0],
  [368, 182, 343, 336, 298, 213, 202, 194, 193, 9],
  [368, 360, 348, 343, 229, 122, 202, 56, 24, 2, 1, 0],
  [332, 346, 322, 316, 298, 81, 202, 56, 24, 3],
  [188, 360, 348, 346, 266, 152, 66, 98, 10, 8, 9, 3],
  [365, 360, 143, 163, 296, 288, 120, 100, 10, 8, 5, 9, 7, 6],
  [353, 346, 319, 133, 297, 37, 202, 103, 11, 8, 7, 0],
  [329, 236, 116, 52, 10, 8, 4, 1],
  [369, 346, 238, 130, 288, 106, 97, 7, 3, 0],
  [333, 360, 322, 234, 298, 118, 36, 195, 5, 6],
  [285, 180, 140, 40, 288, 104, 192, 11, 8, 6],
  [367, 180, 236, 87, 128, 217, 202, 29, 192, 3],
  [328, 360, 346, 140, 227, 150, 104, 193, 8, 4, 6, 0],
  [280, 346, 178, 169, 40, 35, 55, 8, 4, 1],
  [362, 360, 95, 270, 224, 37, 200, 192, 10, 4],
  [330, 173, 85, 223, 144, 31, 192, 11, 10, 7, 4, 0],
  [181, 320, 133, 223, 107, 53, 192, 10, 8, 7, 1, 0],
  [324, 135, 297, 34, 102, 10, 3, 0]]

private def chk106 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (521, 1)] 35485109415 70732486656 523 547 wit106).isSome = true) := ⟨by decide +kernel⟩

private lemma main106 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (521, 1)] 523 547 2 :=
  run_sound chk106.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit107 : List (List ℕ) :=
  [[368, 328, 324, 319, 264, 291, 202, 200, 31, 48],
  [368, 326, 347, 158, 151, 35, 26, 8, 7, 2],
  [368, 361, 346, 159, 43, 202, 20, 7, 6, 0],
  [368, 360, 346, 322, 134, 154, 288, 203, 102, 7],
  [332, 361, 344, 342, 154, 75, 200, 196, 192, 10, 8, 6],
  [188, 180, 237, 298, 152, 75, 200, 31, 192, 5, 4, 3],
  [365, 239, 313, 46, 200, 194, 10, 8, 9, 6],
  [329, 323, 336, 131, 223, 202, 103, 192, 10, 7, 2, 1],
  [281, 324, 312, 206, 57, 192, 10, 8, 5, 9, 7, 2, 1, 0],
  [333, 361, 317, 151, 202, 101, 8, 9],
  [189, 361, 177, 131, 81, 120, 101, 193, 7, 6],
  [189, 94, 229, 298, 127, 288, 202, 106, 31, 192, 10, 7],
  [367, 183, 94, 229, 45, 288, 120, 53, 10, 8, 5, 7, 3, 0],
  [187, 239, 338, 298, 296, 288, 107, 33, 192, 11, 8, 2],
  [326, 180, 338, 130, 144, 198, 7, 2, 1, 0],
  [366, 346, 176, 336, 228, 297, 120, 53, 192, 5, 4, 3],
  [327, 92, 298, 152, 37, 55, 10, 8, 7, 6],
  [346, 178, 169, 41, 200, 25, 10, 5],
  [332, 282, 346, 140, 298, 219, 202, 58, 10, 2, 6, 0],
  [332, 347, 134, 295, 288, 202, 20, 10, 8, 9],
  [284, 277, 338, 299, 153, 202, 106, 52, 11, 8, 1, 0],
  [365, 327, 344, 298, 197, 195, 10, 9, 2, 1],
  [329, 324, 236, 298, 148, 202, 200, 193, 10, 8, 5, 4, 1, 0],
  [185, 180, 319, 336, 312, 220, 22, 10],
  [285, 360, 324, 177, 152, 144, 33, 192, 7, 1],
  [285, 346, 164, 298, 149, 202, 193, 11, 8, 7, 4, 0],
  [367, 361, 323, 268, 251, 39, 202, 34, 10, 8, 5, 9, 7, 1],
  [331, 360, 346, 93, 312, 44, 120, 28, 48, 4, 1, 0],
  [187, 360, 341, 168, 242, 202, 200, 194, 192, 8, 7, 6],
  [364, 346, 176, 157, 288, 36, 96, 2],
  [330, 142, 342, 46, 288, 120, 55, 10, 8, 9, 6, 0],
  [512, 371, 88, 155, 121, 298, 31, 10, 8, 5, 9, 2, 1, 0],
  [365, 282, 346, 320, 298, 82, 288, 202, 197, 27, 9, 1],
  [365, 279, 274, 234, 83, 219, 202, 197, 195, 10, 8, 4, 6, 0],
  [329, 183, 336, 312, 116, 202, 58, 195, 10, 8, 7, 2, 1, 0],
  [369, 346, 178, 133, 151, 203, 53, 10, 8, 7, 4, 0],
  [285, 360, 323, 298, 117, 55, 192, 4, 1, 0],
  [367, 327, 172, 298, 46, 121, 30, 10, 7, 1],
  [367, 325, 262, 296, 144, 25, 10, 9],
  [331, 346, 178, 299, 150, 202, 195, 10],
  [328, 360, 175, 47, 122, 200, 26, 0],
  [184, 316, 154, 37, 58, 26, 8, 7, 2, 1],
  [362, 180, 86, 152, 147, 104, 192, 96, 8, 7, 6, 0],
  [180, 345, 85, 245, 59, 97, 9, 1]]

private def chk107 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (521, 1)] 35485109415 70732486656 547 569 wit107).isSome = true) := ⟨by decide +kernel⟩

private lemma main107 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (521, 1)] 547 569 2 :=
  run_sound chk107.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit108 : List (List ℕ) :=
  [[329, 361, 276, 93, 312, 40, 202, 200, 199, 4, 6, 0],
  [281, 360, 324, 343, 264, 249, 202, 33, 11, 10, 7, 1],
  [285, 360, 95, 271, 298, 70, 56, 27, 2, 1],
  [367, 183, 91, 228, 220, 203, 33, 97],
  [331, 360, 346, 320, 87, 130, 288, 120, 55, 192, 5, 2, 6, 0],
  [283, 360, 346, 269, 265, 45, 37, 31, 192, 10, 8, 5, 7, 3],
  [328, 346, 141, 155, 127, 144, 48, 6],
  [326, 324, 172, 44, 31, 192, 11, 8, 7, 2, 1, 0],
  [282, 344, 298, 44, 202, 200, 51, 8],
  [279, 346, 134, 129, 240, 201, 192, 10, 8, 5, 9, 7, 4, 6],
  [281, 346, 343, 299, 246, 200, 16, 4, 1, 0],
  [189, 275, 336, 251, 206, 28, 7, 2],
  [367, 360, 348, 94, 337, 46, 210, 199, 30, 5, 6, 0],
  [283, 360, 274, 138, 248, 37, 200, 102, 10, 6],
  [187, 95, 228, 124, 202, 31, 192, 11, 8, 7],
  [184, 346, 94, 171, 146, 35, 52, 11, 5, 6],
  [366, 272, 171, 250, 62, 98, 8, 9, 1, 0],
  [183, 346, 273, 47, 40, 202, 199, 192, 96, 5, 3, 0],
  [277, 269, 336, 298, 37, 200, 28, 10, 1, 0],
  [367, 360, 276, 237, 264, 44, 193, 12],
  [283, 324, 236, 300, 203, 101, 8, 1],
  [280, 276, 269, 336, 298, 151, 202, 52, 24, 5, 1, 0],
  [362, 360, 348, 346, 92, 251, 246, 202, 199, 193, 11, 8, 7, 6],
  [330, 346, 137, 298, 76, 107, 192, 10, 8, 5, 3, 0],
  [360, 276, 318, 245, 36, 199, 195, 10, 8, 0],
  [362, 346, 266, 298, 296, 288, 202, 32, 193, 6, 1, 0],
  [279, 346, 94, 342, 242, 202, 56, 192, 10, 0],
  [325, 271, 336, 249, 73, 201, 13, 6, 1, 0],
  [464, 423, 442, 412, 394, 224, 384, 120, 8, 9, 1, 0],
  [512, 507, 365, 325, 317, 37, 296, 292, 7, 0]]

private def chk108 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (521, 1)] 35485109415 70732486656 569 0 wit108).isSome = true) := ⟨by decide +kernel⟩

private lemma main108 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (521, 1)] 569 0 2 :=
  run_sound chk108.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit109 : List (List ℕ) :=
  [[538, 235, 504, 489, 200, 35, 151, 25, 10, 4, 1, 0],
  [538, 142, 230, 112, 339, 295, 288, 10, 8, 9, 2, 1]]

private def chk109 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (521, 2)] 18487742005215 36851761050624 523 0 wit109).isSome = true) := ⟨by decide +kernel⟩

private lemma main109 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (521, 2)] 523 0 2 :=
  run_sound chk109.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit110 : List (List ℕ) :=
  []

private def chk110 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 68109615 135502848 521 521 wit110).isSome = true) := ⟨by decide +kernel⟩

private lemma main110 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 521 521 3 :=
  run_sound chk110.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit111 : List (List ℕ) :=
  []

private def chk111 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 68109615 135502848 523 523 wit111).isSome = true) := ⟨by decide +kernel⟩

private lemma main111 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 523 523 3 :=
  run_sound chk111.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit112 : List (List ℕ) :=
  [[286, 347, 343, 337, 152, 203, 28, 10, 5, 2],
  [368, 283, 141, 298, 39, 202, 199, 27, 8, 4],
  [368, 184, 308, 298, 296, 291, 197, 51, 9, 0],
  [368, 366, 298, 250, 288, 32, 193, 192, 7, 2, 1, 0],
  [368, 363, 322, 337, 298, 226, 288, 203, 53, 192, 7, 1],
  [356, 346, 322, 314, 298, 226, 121, 28, 10, 8, 5, 1],
  [284, 346, 142, 229, 244, 201, 10, 8, 4, 3],
  [188, 140, 264, 288, 203, 51, 5, 2, 1, 0],
  [329, 327, 341, 229, 121, 200, 98, 8, 7, 6],
  [329, 325, 346, 316, 296, 288, 202, 106, 100, 96, 9, 3],
  [369, 325, 346, 345, 299, 217, 52, 10, 8, 5, 3, 0],
  [333, 181, 90, 225, 217, 99, 10, 8, 5, 9, 2, 0],
  [285, 346, 228, 244, 202, 106, 57, 192, 6, 0],
  [189, 181, 346, 87, 297, 32, 24, 1],
  [331, 360, 260, 71, 202, 56, 11, 7, 1, 0],
  [184, 360, 323, 321, 336, 298, 43, 2, 1, 0],
  [184, 346, 321, 298, 247, 101, 14, 3],
  [326, 346, 176, 336, 131, 129, 120, 105, 96, 8, 7, 2, 1, 0],
  [183, 323, 267, 147, 104, 194, 11, 7, 2, 0],
  [176, 46, 146, 106, 103, 8, 3, 0],
  [368, 362, 361, 320, 336, 47, 37, 202, 194, 192, 96, 10, 8, 5, 9, 7, 6, 0],
  [368, 330, 346, 320, 171, 288, 240, 105, 48, 4],
  [368, 360, 92, 336, 226, 222, 34, 30, 10, 4],
  [332, 330, 346, 236, 337, 298, 226, 288, 202, 106, 29, 193, 11, 10, 3, 0],
  [332, 360, 346, 336, 45, 37, 55, 11, 9, 2],
  [365, 361, 346, 238, 313, 293, 288, 240, 31, 10, 4, 3],
  [329, 361, 179, 174, 129, 288, 107, 194, 192, 10, 8, 4, 6, 0],
  [281, 346, 344, 174, 220, 105, 11, 7, 6, 0],
  [369, 360, 180, 321, 313, 240, 198, 8, 7, 2, 1, 0],
  [333, 360, 321, 299, 220, 32, 30, 10, 8, 7],
  [189, 324, 175, 132, 41, 105, 11, 7, 6, 0],
  [367, 361, 346, 141, 132, 40, 202, 34, 195, 5, 4, 3],
  [367, 360, 180, 336, 251, 40, 108, 192, 8, 6, 1, 0],
  [328, 239, 230, 247, 202, 105, 24, 4, 6, 0],
  [182, 236, 70, 202, 106, 100, 5, 4],
  [186, 142, 169, 125, 72, 25, 10, 5, 2, 3],
  [181, 346, 314, 298, 224, 288, 36, 8, 6, 0]]

private def chk112 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (523, 1)] 35621328645 71003492352 525 557 wit112).isSome = true) := ⟨by decide +kernel⟩

private lemma main112 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (523, 1)] 525 557 2 :=
  run_sound chk112.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit113 : List (List ℕ) :=
  [[332, 279, 273, 227, 244, 202, 200, 199, 11, 10, 2, 3],
  [284, 360, 348, 238, 234, 298, 78, 53, 192, 10, 8, 5, 7, 0],
  [284, 346, 344, 314, 293, 35, 194, 48, 7, 6, 1, 0],
  [365, 181, 235, 298, 226, 74, 29, 49, 8, 7, 3, 0],
  [281, 360, 346, 322, 234, 250, 150, 197, 192, 6, 1, 0],
  [333, 325, 178, 253, 114, 103, 10, 7],
  [189, 360, 276, 314, 168, 124, 107, 26, 10, 5, 3, 0],
  [189, 346, 341, 131, 294, 202, 50, 8, 6, 0],
  [367, 360, 143, 175, 168, 124, 144, 194, 192, 11, 8, 6],
  [283, 346, 272, 265, 128, 217, 30, 8, 9, 3],
  [328, 360, 95, 342, 131, 150, 202, 31, 192, 11, 8, 6, 1, 0],
  [280, 347, 141, 251, 151, 199, 10, 8, 5, 9, 7, 6, 1, 0],
  [279, 140, 336, 224, 288, 204, 25, 8, 7, 2],
  [365, 361, 324, 269, 298, 46, 37, 202, 199, 54, 8, 7],
  [365, 360, 348, 238, 266, 298, 248, 75, 202, 26, 10, 8, 5, 2, 6, 0],
  [329, 360, 348, 319, 298, 81, 288, 202, 192, 96, 10, 8, 4, 1],
  [333, 360, 348, 346, 137, 336, 224, 202, 200, 26, 10, 8, 7, 0],
  [189, 324, 271, 228, 148, 202, 34, 194, 8, 6],
  [367, 181, 270, 298, 130, 241, 56, 192, 11, 10, 7, 1],
  [367, 347, 271, 336, 245, 145, 104, 192, 48, 4, 6, 0],
  [187, 324, 88, 298, 149, 144, 30, 8, 7, 6],
  [184, 324, 318, 292, 58, 192, 96, 5, 4, 0],
  [362, 94, 171, 152, 73, 197, 96, 9, 2, 1],
  [278, 322, 88, 155, 126, 33, 192, 11, 9, 0]]

private def chk113 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (523, 1)] 35621328645 71003492352 557 569 wit113).isSome = true) := ⟨by decide +kernel⟩

private lemma main113 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (523, 1)] 557 569 2 :=
  run_sound chk113.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit114 : List (List ℕ) :=
  [[329, 360, 276, 321, 298, 224, 288, 202, 197, 192, 10, 8, 7, 2, 1, 0],
  [185, 346, 269, 312, 224, 241, 202, 194, 10, 8, 5, 9, 7, 4, 2, 1],
  [189, 322, 90, 244, 216, 28, 192, 8, 4, 3],
  [367, 360, 180, 266, 298, 152, 32, 10, 5, 4],
  [283, 180, 314, 150, 32, 25, 8, 9, 1, 0],
  [187, 269, 336, 47, 247, 202, 194, 25, 5, 2, 1, 0],
  [184, 316, 152, 107, 192, 11, 8, 7, 6, 0],
  [330, 275, 232, 298, 249, 203, 199, 192, 96, 8, 4, 1],
  [361, 347, 88, 152, 123, 32, 11, 10, 1, 0],
  [360, 348, 178, 171, 154, 36, 199, 10, 8, 5, 9, 7, 3, 0],
  [333, 361, 323, 235, 336, 47, 220, 288, 202, 200, 194, 192, 96, 10, 7, 2, 1, 0],
  [367, 363, 232, 155, 203, 53, 192, 48, 2, 0],
  [367, 229, 242, 203, 55, 24, 7, 6],
  [364, 360, 305, 224, 39, 194, 192, 96, 10, 0],
  [328, 360, 274, 133, 245, 35, 54, 10, 8, 5, 7, 2],
  [362, 347, 336, 251, 295, 199, 49, 5, 4, 3],
  [351, 172, 130, 121, 201, 97, 10, 2, 6, 0],
  [360, 324, 266, 215, 240, 20, 10, 8, 5, 2, 6, 0],
  [346, 142, 312, 209, 202, 199, 51, 4, 6, 0],
  [331, 360, 348, 344, 336, 264, 221, 60, 13, 6, 1, 0],
  [364, 347, 268, 215, 37, 22, 10, 5, 3, 0],
  [362, 360, 180, 303, 244, 33, 11, 5, 1, 0],
  [362, 238, 336, 84, 220, 200, 50, 10, 7, 2],
  [279, 346, 344, 336, 119, 144, 199, 192, 11, 9],
  [287, 511, 360, 47, 42, 56, 5, 3],
  [467, 423, 140, 347, 121, 289, 8, 6, 1, 0],
  [278, 265, 288, 202, 56, 54, 10, 8, 2, 0],
  [360, 348, 274, 230, 227, 45, 35, 199, 192, 96, 10, 5, 1, 0],
  [275, 316, 264, 245, 73, 11, 5, 2, 1, 0]]

private def chk114 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (523, 1)] 35621328645 71003492352 569 0 wit114).isSome = true) := ⟨by decide +kernel⟩

private lemma main114 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (523, 1)] 569 0 2 :=
  run_sound chk114.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit115 : List (List ℕ) :=
  [[539, 513, 504, 365, 321, 432, 298, 154, 57, 288, 11, 2, 1, 0]]

private def chk115 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (523, 2)] 18629954881335 37134962002944 525 0 wit115).isSome = true) := ⟨by decide +kernel⟩

private lemma main115 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (523, 2)] 525 0 2 :=
  run_sound chk115.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit116 : List (List ℕ) :=
  []

private def chk116 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 68109615 135502848 523 523 wit116).isSome = true) := ⟨by decide +kernel⟩

private lemma main116 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 523 523 3 :=
  run_sound chk116.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit117 : List (List ℕ) :=
  []

private def chk117 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 68109615 135502848 525 541 wit117).isSome = true) := ⟨by decide +kernel⟩

private lemma main117 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 525 541 3 :=
  run_sound chk117.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit118 : List (List ℕ) :=
  [[332, 325, 176, 46, 291, 202, 192, 10, 8, 1],
  [365, 330, 235, 312, 68, 202, 106, 31, 24, 2, 6, 0],
  [365, 263, 293, 291, 203, 100, 10, 8, 5, 2, 6, 0],
  [329, 363, 346, 319, 336, 298, 128, 202, 198, 10, 9, 0],
  [281, 346, 142, 229, 290, 203, 11, 10, 9, 6],
  [285, 346, 172, 47, 41, 36, 192, 11, 3, 0],
  [367, 361, 324, 119, 202, 104, 193, 10, 8, 5, 9, 4],
  [331, 360, 324, 176, 133, 123, 202, 103, 8, 4],
  [331, 346, 320, 313, 298, 153, 217, 30, 11, 5, 4, 3],
  [328, 347, 314, 84, 200, 102, 10, 8, 4, 1],
  [326, 360, 320, 342, 242, 33, 25, 8, 7, 6, 1, 0],
  [186, 239, 171, 44, 288, 202, 106, 105, 25, 10, 8, 7, 6, 0],
  [183, 143, 141, 169, 296, 203, 100, 10, 1, 0],
  [329, 325, 346, 238, 312, 296, 218, 203, 199, 10, 8, 5, 9, 7, 6, 0],
  [369, 360, 86, 296, 218, 144, 194, 48],
  [333, 279, 176, 298, 220, 288, 202, 32, 192, 11, 7, 2],
  [189, 276, 299, 37, 202, 104, 10, 8, 5, 9],
  [331, 360, 348, 346, 320, 230, 298, 221, 202, 193, 10, 7, 3, 0],
  [364, 346, 233, 313, 248, 35, 31, 192, 96, 10, 4, 3],
  [362, 360, 346, 142, 313, 46, 242, 202, 33, 27, 10, 9, 3, 0],
  [326, 360, 177, 336, 127, 107, 196, 24, 5, 6, 1, 0],
  [183, 142, 234, 298, 293, 203, 28, 11, 8, 2, 6, 0],
  [333, 528, 491, 321, 394, 152, 387, 199, 25, 10, 8, 9, 6, 0],
  [514, 232, 143, 139, 394, 128, 35, 33, 10, 8, 5, 9, 7, 4],
  [333, 239, 267, 296, 150, 103, 2, 0],
  [189, 346, 319, 265, 221, 36, 197, 30, 8, 7, 2, 1],
  [367, 360, 348, 346, 320, 318, 152, 288, 200, 55, 11, 10, 4, 1],
  [328, 360, 324, 237, 228, 221, 217, 29, 8, 2, 6, 0],
  [362, 347, 237, 298, 226, 146, 202, 106, 26, 11, 8, 7, 2, 0],
  [327, 179, 133, 46, 288, 203, 199, 30, 10, 9, 3, 0],
  [361, 274, 169, 152, 202, 199, 30, 10, 7, 6],
  [367, 360, 348, 322, 315, 46, 291, 29, 193, 11, 10, 2],
  [283, 180, 228, 295, 203, 31, 192, 96, 10, 7],
  [362, 346, 233, 228, 44, 202, 106, 29, 192, 9, 1, 0],
  [279, 322, 174, 118, 36, 199, 11, 8, 7, 0],
  [430, 282, 268, 394, 81, 202, 200, 194, 192, 10, 8, 5, 9, 7, 4, 2, 6, 3],
  [538, 379, 418, 410, 320, 299, 101, 11, 5, 2],
  [364, 360, 341, 336, 47, 290, 202, 200, 193, 4],
  [278, 322, 90, 152, 203, 194, 11, 8, 7, 0],
  [277, 93, 312, 74, 200, 194, 192, 11, 10, 6, 1, 0],
  [360, 348, 322, 134, 68, 29, 10, 8, 5, 2]]

private def chk118 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (541, 1)] 36847301715 73442543616 543 0 wit118).isSome = true) := ⟨by decide +kernel⟩

private lemma main118 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (541, 1)] 543 0 2 :=
  run_sound chk118.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit119 : List (List ℕ) :=
  [[538, 535, 528, 224, 241, 442, 98, 295, 288, 10, 8, 5, 9, 7, 4, 2, 6, 1],
  [538, 512, 507, 465, 180, 318, 298, 148, 10, 7, 6, 0]]

private def chk119 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (541, 2)] 19934390227815 39732551599104 543 0 wit119).isSome = true) := ⟨by decide +kernel⟩

private lemma main119 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1), (541, 2)] 543 0 2 :=
  run_sound chk119.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit120 : List (List ℕ) :=
  []

private def chk120 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 68109615 135502848 541 541 wit120).isSome = true) := ⟨by decide +kernel⟩

private lemma main120 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 541 541 3 :=
  run_sound chk120.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit121 : List (List ℕ) :=
  []

private def chk121 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 68109615 135502848 543 547 wit121).isSome = true) := ⟨by decide +kernel⟩

private lemma main121 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 543 547 3 :=
  run_sound chk121.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit122 : List (List ℕ) :=
  [[369, 263, 336, 47, 295, 35, 29, 30, 10, 8, 5, 4, 6, 0],
  [333, 239, 313, 41, 36, 28, 24, 5, 1, 0],
  [367, 182, 314, 336, 298, 293, 288, 203, 56, 24],
  [367, 360, 348, 136, 224, 216, 197, 193, 10, 8, 9, 3],
  [328, 360, 347, 319, 313, 47, 292, 288, 202, 33, 193, 8, 4, 3],
  [362, 346, 238, 174, 223, 288, 202, 33, 11, 10, 7, 1],
  [327, 346, 338, 215, 288, 34, 26, 192, 7, 3],
  [325, 346, 140, 337, 116, 202, 106, 25, 9, 0],
  [367, 361, 239, 321, 298, 240, 194, 10, 7, 1],
  [367, 360, 347, 233, 336, 227, 223, 216, 104, 10, 7, 2, 1, 0],
  [283, 238, 230, 47, 220, 288, 200, 25, 10, 8, 5, 7, 1, 0],
  [326, 360, 346, 264, 218, 202, 34, 28, 3, 0],
  [361, 276, 336, 298, 224, 104, 10, 8, 5, 6],
  [283, 322, 339, 47, 220, 35, 199, 198, 10, 5, 2, 0],
  [362, 349, 230, 298, 248, 288, 202, 16, 9, 3],
  [361, 346, 238, 90, 247, 35, 199, 195, 8, 7],
  [362, 360, 322, 336, 252, 39, 202, 106, 33, 10, 8, 4],
  [360, 323, 232, 46, 288, 60, 25, 10, 5, 2, 6, 0],
  [352, 341, 86, 223, 289, 200, 198, 2, 1, 0],
  [328, 347, 343, 226, 220, 202, 32, 192, 10, 5, 2, 3],
  [326, 346, 238, 232, 336, 221, 219, 202, 106, 199, 30, 11, 10, 9, 3, 0],
  [512, 530, 143, 411, 46, 384, 216, 20, 10, 7, 3, 0],
  [514, 506, 504, 416, 409, 149, 296, 290, 288, 8],
  [326, 346, 316, 228, 296, 288, 36, 104, 5, 2],
  [181, 232, 336, 298, 36, 200, 198, 5, 2, 3],
  [323, 233, 231, 215, 203, 101, 8, 6, 1, 0],
  [538, 264, 457, 178, 147, 6],
  [360, 348, 238, 338, 227, 223, 288, 35, 33, 27, 10, 8, 5, 4, 6, 0]]

private def chk122 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 68109615 135502848 547 0 wit122).isSome = true) := ⟨by decide +kernel⟩

private lemma main122 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 1)] 547 0 3 :=
  run_sound chk122.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit123 : List (List ℕ) :=
  [[539, 536, 400, 513, 227, 436, 432, 296, 294, 10, 7, 2],
  [353, 515, 512, 218, 290, 10, 8, 5, 9, 7, 2, 0]]

private def chk123 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (479, 1)] 15235644108195 30374457384960 481 499 wit123).isSome = true) := ⟨by decide +kernel⟩

private lemma main123 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (479, 1)] 481 499 2 :=
  run_sound chk123.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit124 : List (List ℕ) :=
  []

private def chk124 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (479, 1)] 15235644108195 30374457384960 499 521 wit124).isSome = true) := ⟨by decide +kernel⟩

private lemma main124 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (479, 1)] 499 521 2 :=
  run_sound chk124.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit125 : List (List ℕ) :=
  [[552, 538, 533, 529, 251, 393, 437, 219, 168, 72, 7, 2, 1, 0]]

private def chk125 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (479, 1)] 15235644108195 30374457384960 521 547 wit125).isSome = true) := ⟨by decide +kernel⟩

private lemma main125 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (479, 1)] 521 547 2 :=
  run_sound chk125.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit126 : List (List ℕ) :=
  [[418, 211, 512, 325, 217, 298, 154, 144, 24, 3],
  [538, 536, 118, 368, 216, 149, 75, 11, 5, 6]]

private def chk126 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (479, 1)] 15235644108195 30374457384960 547 569 wit126).isSome = true) := ⟨by decide +kernel⟩

private lemma main126 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (479, 1)] 547 569 2 :=
  run_sound chk126.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit127 : List (List ℕ) :=
  [[552, 418, 210, 236, 365, 174, 74, 10, 8, 5, 9, 7, 4, 2, 6, 3],
  [143, 413, 344, 368, 99, 76, 288, 72, 8, 1],
  [538, 416, 354, 393, 442, 321, 82, 79, 288, 11, 7, 0]]

private def chk127 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (479, 1)] 15235644108195 30374457384960 569 0 wit127).isSome = true) := ⟨by decide +kernel⟩

private lemma main127 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (479, 1)] 569 0 2 :=
  run_sound chk127.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit128 : List (List ℕ) :=
  []

private def chk128 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 31807190205 63280119552 469 479 wit128).isSome = true) := ⟨by decide +kernel⟩

private lemma main128 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 469 479 3 :=
  run_sound chk128.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit129 : List (List ℕ) :=
  []

private def chk129 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 31807190205 63280119552 481 487 wit129).isSome = true) := ⟨by decide +kernel⟩

private lemma main129 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 481 487 3 :=
  run_sound chk129.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit130 : List (List ℕ) :=
  [[491, 265, 514, 508, 57, 216, 294, 10, 8, 7, 2, 0]]

private def chk130 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (487, 1)] 15490101629835 30880698341376 489 503 wit130).isSome = true) := ⟨by decide +kernel⟩

private lemma main130 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (487, 1)] 489 503 2 :=
  run_sound chk130.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit131 : List (List ℕ) :=
  [[552, 538, 535, 265, 515, 512, 508, 63, 436, 99, 153, 11, 8, 4, 1, 0],
  [263, 528, 510, 311, 299, 298, 149, 145, 10, 8, 9, 6],
  [471, 199, 437, 219, 298, 292, 74, 10, 8, 5]]

private def chk131 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (487, 1)] 15490101629835 30880698341376 503 523 wit131).isSome = true) := ⟨by decide +kernel⟩

private lemma main131 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (487, 1)] 503 523 2 :=
  run_sound chk131.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit132 : List (List ℕ) :=
  [[552, 538, 531, 250, 442, 308, 298, 34, 11, 10, 7, 0],
  [419, 269, 207, 130, 504, 437, 432, 83, 295, 288, 10, 8, 5, 9, 4, 3],
  [552, 353, 528, 71, 385, 308, 83, 151, 75, 8, 2, 0]]

private def chk132 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (487, 1)] 15490101629835 30880698341376 523 569 wit132).isSome = true) := ⟨by decide +kernel⟩

private lemma main132 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (487, 1)] 523 569 2 :=
  run_sound chk132.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit133 : List (List ℕ) :=
  [[419, 411, 511, 442, 101, 360, 293, 291, 24, 1],
  [143, 268, 466, 111, 434, 296, 288, 5, 2, 1],
  [552, 538, 139, 205, 391, 504, 442, 368, 362, 299, 290, 288, 3, 0]]

private def chk133 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (487, 1)] 15490101629835 30880698341376 569 0 wit133).isSome = true) := ⟨by decide +kernel⟩

private lemma main133 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (487, 1)] 569 0 2 :=
  run_sound chk133.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit134 : List (List ℕ) :=
  []

private def chk134 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 31807190205 63280119552 487 487 wit134).isSome = true) := ⟨by decide +kernel⟩

private lemma main134 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 487 487 3 :=
  run_sound chk134.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit135 : List (List ℕ) :=
  []

private def chk135 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 31807190205 63280119552 489 491 wit135).isSome = true) := ⟨by decide +kernel⟩

private lemma main135 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 489 491 3 :=
  run_sound chk135.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit136 : List (List ℕ) :=
  [[552, 535, 65, 443, 436, 432, 155, 34, 145, 10, 8, 5, 9, 2, 1, 0],
  [536, 530, 528, 514, 509, 442, 224, 155, 152, 146, 11, 6, 1, 0]]

private def chk136 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (491, 1)] 15617330390655 31133818819584 493 509 wit136).isSome = true) := ⟨by decide +kernel⟩

private lemma main136 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (491, 1)] 493 509 2 :=
  run_sound chk136.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit137 : List (List ℕ) :=
  [[552, 274, 267, 346, 504, 53, 298, 293, 148, 5, 2, 3]]

private def chk137 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (491, 1)] 15617330390655 31133818819584 509 523 wit137).isSome = true) := ⟨by decide +kernel⟩

private lemma main137 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (491, 1)] 509 523 2 :=
  run_sound chk137.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit138 : List (List ℕ) :=
  [[539, 274, 133, 250, 384, 57, 298, 73, 6, 0],
  [419, 137, 409, 201, 442, 176, 432, 153, 11, 8, 7, 2, 1, 0],
  [552, 214, 264, 200, 384, 320, 432, 30, 10, 9, 6, 0]]

private def chk138 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (491, 1)] 15617330390655 31133818819584 523 569 wit138).isSome = true) := ⟨by decide +kernel⟩

private lemma main138 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (491, 1)] 523 569 2 :=
  run_sound chk138.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit139 : List (List ℕ) :=
  [[538, 402, 195, 320, 360, 296, 288, 1]]

private def chk139 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (491, 1)] 15617330390655 31133818819584 569 0 wit139).isSome = true) := ⟨by decide +kernel⟩

private lemma main139 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (491, 1)] 569 0 2 :=
  run_sound chk139.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit140 : List (List ℕ) :=
  []

private def chk140 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 31807190205 63280119552 491 491 wit140).isSome = true) := ⟨by decide +kernel⟩

private lemma main140 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 491 491 3 :=
  run_sound chk140.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit141 : List (List ℕ) :=
  []

private def chk141 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 31807190205 63280119552 493 499 wit141).isSome = true) := ⟨by decide +kernel⟩

private lemma main141 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 493 499 3 :=
  run_sound chk141.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit142 : List (List ℕ) :=
  [[552, 414, 68, 61, 436, 312, 81, 11, 9, 1]]

private def chk142 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (499, 1)] 15871787912295 31640059776000 501 541 wit142).isSome = true) := ⟨by decide +kernel⟩

private lemma main142 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (499, 1)] 501 541 2 :=
  run_sound chk142.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit143 : List (List ℕ) :=
  [[540, 514, 125, 444, 219, 298, 151, 10, 8, 5, 9, 7, 4, 2, 6, 3]]

private def chk143 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (499, 1)] 15871787912295 31640059776000 541 569 wit143).isSome = true) := ⟨by decide +kernel⟩

private lemma main143 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (499, 1)] 541 569 2 :=
  run_sound chk143.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit144 : List (List ℕ) :=
  [[538, 214, 411, 387, 442, 101, 80, 147, 10, 5, 6, 0],
  [419, 140, 255, 127, 456, 309, 77, 4, 1, 0]]

private def chk144 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (499, 1)] 15871787912295 31640059776000 569 0 wit144).isSome = true) := ⟨by decide +kernel⟩

private lemma main144 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (499, 1)] 569 0 2 :=
  run_sound chk144.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit145 : List (List ℕ) :=
  []

private def chk145 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 31807190205 63280119552 499 499 wit145).isSome = true) := ⟨by decide +kernel⟩

private lemma main145 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 499 499 3 :=
  run_sound chk145.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit146 : List (List ℕ) :=
  []

private def chk146 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 31807190205 63280119552 501 503 wit146).isSome = true) := ⟨by decide +kernel⟩

private lemma main146 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 501 503 3 :=
  run_sound chk146.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit147 : List (List ℕ) :=
  [[274, 532, 265, 202, 504, 59, 217, 148, 288, 11, 8, 0],
  [539, 477, 509, 507, 437, 318, 155, 294, 10, 8, 5, 9, 7, 4, 2, 6, 1, 0]]

private def chk147 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (503, 1)] 15999016673115 31893180254208 505 541 wit147).isSome = true) := ⟨by decide +kernel⟩

private lemma main147 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (503, 1)] 505 541 2 :=
  run_sound chk147.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit148 : List (List ℕ) :=
  [[552, 418, 411, 506, 107, 314, 289, 5, 4, 0]]

private def chk148 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (503, 1)] 15999016673115 31893180254208 541 569 wit148).isSome = true) := ⟨by decide +kernel⟩

private lemma main148 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (503, 1)] 541 569 2 :=
  run_sound chk148.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit149 : List (List ℕ) :=
  [[552, 536, 349, 391, 456, 316, 294, 9, 1, 0],
  [492, 405, 512, 504, 179, 96, 77, 147, 4, 0],
  [540, 409, 514, 65, 384, 368, 98, 148, 8, 9, 1, 0],
  [481, 392, 195, 317, 432, 298, 296, 78, 11, 8, 7, 2, 1, 0]]

private def chk149 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (503, 1)] 15999016673115 31893180254208 569 0 wit149).isSome = true) := ⟨by decide +kernel⟩

private lemma main149 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (503, 1)] 569 0 2 :=
  run_sound chk149.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit150 : List (List ℕ) :=
  []

private def chk150 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 31807190205 63280119552 503 503 wit150).isSome = true) := ⟨by decide +kernel⟩

private lemma main150 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 503 503 3 :=
  run_sound chk150.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit151 : List (List ℕ) :=
  []

private def chk151 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 31807190205 63280119552 505 509 wit151).isSome = true) := ⟨by decide +kernel⟩

private lemma main151 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 505 509 3 :=
  run_sound chk151.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit152 : List (List ℕ) :=
  [[275, 140, 466, 442, 175, 312, 149, 25, 8, 2, 6, 0],
  [552, 490, 265, 462, 225, 295, 25, 8],
  [552, 538, 273, 528, 132, 112, 105, 96, 33, 10, 8, 4, 1, 0]]

private def chk152 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (509, 1)] 16189859814345 32272860971520 511 569 wit152).isSome = true) := ⟨by decide +kernel⟩

private lemma main152 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (509, 1)] 511 569 2 :=
  run_sound chk152.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit153 : List (List ℕ) :=
  [[552, 538, 139, 528, 512, 385, 370, 100, 168, 29, 8, 2, 6, 0],
  [420, 417, 528, 202, 126, 175, 312, 146, 10, 5, 1, 0],
  [420, 533, 508, 456, 366, 360, 76, 288, 11, 10, 7, 1]]

private def chk153 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (509, 1)] 16189859814345 32272860971520 569 0 wit153).isSome = true) := ⟨by decide +kernel⟩

private lemma main153 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2), (509, 1)] 569 0 2 :=
  run_sound chk153.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit154 : List (List ℕ) :=
  []

private def chk154 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 31807190205 63280119552 509 509 wit154).isSome = true) := ⟨by decide +kernel⟩

private lemma main154 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 509 509 3 :=
  run_sound chk154.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit155 : List (List ℕ) :=
  []

private def chk155 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 31807190205 63280119552 511 521 wit155).isSome = true) := ⟨by decide +kernel⟩

private lemma main155 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 511 521 3 :=
  run_sound chk155.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit156 : List (List ℕ) :=
  [[359, 534, 514, 376, 225, 298, 296, 294, 10, 8, 7, 6],
  [353, 515, 64, 323, 217, 77, 289, 11, 10, 9, 1, 0],
  [491, 532, 466, 507, 362, 48, 33, 10, 8, 5, 2, 1]]

private def chk156 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 31807190205 63280119552 521 523 wit156).isSome = true) := ⟨by decide +kernel⟩

private lemma main156 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 521 523 3 :=
  run_sound chk156.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit157 : List (List ℕ) :=
  [[485, 207, 514, 340, 456, 437, 171, 298, 154, 151, 10, 5, 1, 0],
  [210, 514, 344, 504, 102, 32, 144, 7, 1, 0],
  [552, 486, 250, 63, 370, 361, 34, 288, 10, 8, 5, 9, 6, 0],
  [491, 211, 466, 61, 58, 174, 149, 288, 144, 10, 8, 9, 2, 1],
  [539, 410, 245, 504, 442, 58, 362, 32, 150, 10, 7, 2]]

private def chk157 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 31807190205 63280119552 523 547 wit157).isSome = true) := ⟨by decide +kernel⟩

private lemma main157 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 523 547 3 :=
  run_sound chk157.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit158 : List (List ℕ) :=
  [[538, 410, 127, 38, 288, 5, 4, 0],
  [491, 357, 481, 69, 442, 437, 35, 29, 27, 10, 8, 9, 2, 1]]

private def chk158 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 31807190205 63280119552 547 0 wit158).isSome = true) := ⟨by decide +kernel⟩

private lemma main158 : Ext [(3, 2), (5, 1), (7, 1), (463, 1), (467, 2)] 547 0 3 :=
  run_sound chk158.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit159 : List (List ℕ) :=
  []

private def chk159 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (463, 1)] 145845 289536 465 467 wit159).isSome = true) := ⟨by decide +kernel⟩

private lemma main159 : Ext [(3, 2), (5, 1), (7, 1), (463, 1)] 465 467 4 :=
  run_sound chk159.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit160 : List (List ℕ) :=
  []

private def chk160 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (463, 1)] 145845 289536 469 469 wit160).isSome = true) := ⟨by decide +kernel⟩

private lemma main160 : Ext [(3, 2), (5, 1), (7, 1), (463, 1)] 469 469 4 :=
  run_sound chk160.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit161 : List (List ℕ) :=
  [[551, 548, 547, 515, 507, 504, 365, 299, 294, 144, 8, 7],
  [142, 240, 253, 442, 441, 219, 149, 291, 288, 7, 4, 0]]

private def chk161 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (479, 1)] 15105146085855 30114293114880 481 499 wit161).isSome = true) := ⟨by decide +kernel⟩

private lemma main161 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (479, 1)] 481 499 2 :=
  run_sound chk161.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit162 : List (List ℕ) :=
  []

private def chk162 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (479, 1)] 15105146085855 30114293114880 499 521 wit162).isSome = true) := ⟨by decide +kernel⟩

private lemma main162 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (479, 1)] 499 521 2 :=
  run_sound chk162.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit163 : List (List ℕ) :=
  [[552, 550, 416, 265, 509, 100, 217, 83, 294, 144, 10, 4, 1, 0]]

private def chk163 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (479, 1)] 15105146085855 30114293114880 521 547 wit163).isSome = true) := ⟨by decide +kernel⟩

private lemma main163 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (479, 1)] 521 547 2 :=
  run_sound chk163.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit164 : List (List ℕ) :=
  [[550, 414, 131, 470, 223, 84, 145, 8, 4, 3],
  [143, 136, 262, 256, 442, 118, 109, 82, 38, 8]]

private def chk164 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (479, 1)] 15105146085855 30114293114880 547 569 wit164).isSome = true) := ⟨by decide +kernel⟩

private lemma main164 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (479, 1)] 547 569 2 :=
  run_sound chk164.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit165 : List (List ℕ) :=
  [[552, 418, 544, 203, 123, 440, 366, 83, 77, 144, 5, 6],
  [215, 135, 400, 442, 223, 300, 72, 1],
  [550, 524, 404, 442, 116, 362, 360, 79, 10, 8, 5, 2, 1, 0]]

private def chk165 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (479, 1)] 15105146085855 30114293114880 569 0 wit165).isSome = true) := ⟨by decide +kernel⟩

private lemma main165 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (479, 1)] 569 0 2 :=
  run_sound chk165.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit166 : List (List ℕ) :=
  []

private def chk166 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 31534751745 62738110656 469 479 wit166).isSome = true) := ⟨by decide +kernel⟩

private lemma main166 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 469 479 3 :=
  run_sound chk166.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit167 : List (List ℕ) :=
  []

private def chk167 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 31534751745 62738110656 481 487 wit167).isSome = true) := ⟨by decide +kernel⟩

private lemma main167 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 481 487 3 :=
  run_sound chk167.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit168 : List (List ℕ) :=
  [[491, 271, 515, 512, 195, 436, 217, 298, 152, 147, 10, 5, 2, 1]]

private def chk168 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (487, 1)] 15357424099815 30616198000128 489 503 wit168).isSome = true) := ⟨by decide +kernel⟩

private lemma main168 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (487, 1)] 489 503 2 :=
  run_sound chk168.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit169 : List (List ℕ) :=
  [[552, 550, 140, 442, 329, 432, 154, 41, 144, 8, 2, 0],
  [275, 542, 540, 512, 261, 442, 224, 219, 155, 293, 151, 144, 10, 7, 3, 0],
  [544, 263, 129, 370, 432, 23, 144, 7, 1, 0]]

private def chk169 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (487, 1)] 15357424099815 30616198000128 503 523 wit169).isSome = true) := ⟨by decide +kernel⟩

private lemma main169 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (487, 1)] 503 523 2 :=
  run_sound chk169.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit170 : List (List ℕ) :=
  [[552, 550, 520, 129, 442, 162, 37, 9, 2, 1],
  [491, 266, 70, 119, 439, 181, 44, 288, 11, 8, 7, 6],
  [552, 545, 265, 514, 254, 437, 325, 73, 8, 2, 6, 0]]

private def chk170 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (487, 1)] 15357424099815 30616198000128 523 569 wit170).isSome = true) := ⟨by decide +kernel⟩

private lemma main170 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (487, 1)] 523 569 2 :=
  run_sound chk170.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit171 : List (List ℕ) :=
  [[419, 484, 407, 122, 436, 432, 298, 154, 148, 11, 4, 3],
  [143, 547, 203, 398, 333, 48, 10, 5, 6, 0],
  [552, 550, 547, 409, 514, 405, 335, 83, 290, 288, 2, 0]]

private def chk171 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (487, 1)] 15357424099815 30616198000128 569 0 wit171).isSome = true) := ⟨by decide +kernel⟩

private lemma main171 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (487, 1)] 569 0 2 :=
  run_sound chk171.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit172 : List (List ℕ) :=
  []

private def chk172 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 31534751745 62738110656 487 487 wit172).isSome = true) := ⟨by decide +kernel⟩

private lemma main172 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 487 487 3 :=
  run_sound chk172.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit173 : List (List ℕ) :=
  []

private def chk173 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 31534751745 62738110656 489 491 wit173).isSome = true) := ⟨by decide +kernel⟩

private lemma main173 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 489 491 3 :=
  run_sound chk173.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit174 : List (List ℕ) :=
  [[552, 357, 480, 510, 59, 181, 149, 146, 10, 7],
  [548, 273, 263, 508, 504, 60, 217, 298, 22, 10, 9, 6]]

private def chk174 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (491, 1)] 15483563106795 30867150442752 493 509 wit174).isSome = true) := ⟨by decide +kernel⟩

private lemma main174 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (491, 1)] 493 509 2 :=
  run_sound chk174.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit175 : List (List ℕ) :=
  [[552, 274, 412, 264, 256, 226, 218, 292, 78, 8]]

private def chk175 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (491, 1)] 15483563106795 30867150442752 509 523 wit175).isSome = true) := ⟨by decide +kernel⟩

private lemma main175 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (491, 1)] 509 523 2 :=
  run_sound chk175.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit176 : List (List ℕ) :=
  [[551, 274, 268, 262, 66, 166, 298, 145, 10, 8, 5, 2, 1, 0],
  [276, 349, 261, 119, 436, 153, 8, 7, 1, 0],
  [552, 274, 410, 64, 119, 110, 80, 288, 72, 5, 4, 0]]

private def chk176 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (491, 1)] 15483563106795 30867150442752 523 569 wit176).isSome = true) := ⟨by decide +kernel⟩

private lemma main176 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (491, 1)] 523 569 2 :=
  run_sound chk176.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit177 : List (List ℕ) :=
  [[550, 544, 203, 397, 225, 108, 81, 288, 11, 5, 6, 0]]

private def chk177 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (491, 1)] 15483563106795 30867150442752 569 0 wit177).isSome = true) := ⟨by decide +kernel⟩

private lemma main177 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (491, 1)] 569 0 2 :=
  run_sound chk177.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit178 : List (List ℕ) :=
  []

private def chk178 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 31534751745 62738110656 491 491 wit178).isSome = true) := ⟨by decide +kernel⟩

private lemma main178 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 491 491 3 :=
  run_sound chk178.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit179 : List (List ℕ) :=
  []

private def chk179 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 31534751745 62738110656 493 499 wit179).isSome = true) := ⟨by decide +kernel⟩

private lemma main179 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 493 499 3 :=
  run_sound chk179.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit180 : List (List ℕ) :=
  [[552, 544, 265, 130, 189, 216, 154, 81, 11, 4, 6, 0]]

private def chk180 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (499, 1)] 15735841120755 31369055328000 501 541 wit180).isSome = true) := ⟨by decide +kernel⟩

private lemma main180 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (499, 1)] 501 541 2 :=
  run_sound chk180.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit181 : List (List ℕ) :=
  [[552, 546, 127, 113, 155, 149, 11, 9, 3, 0]]

private def chk181 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (499, 1)] 15735841120755 31369055328000 541 569 wit181).isSome = true) := ⟨by decide +kernel⟩

private lemma main181 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (499, 1)] 541 569 2 :=
  run_sound chk181.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit182 : List (List ℕ) :=
  [[143, 410, 514, 129, 120, 181, 149, 288, 11, 9],
  [491, 138, 106, 368, 114, 298, 82, 292, 9, 1]]

private def chk182 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (499, 1)] 15735841120755 31369055328000 569 0 wit182).isSome = true) := ⟨by decide +kernel⟩

private lemma main182 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (499, 1)] 569 0 2 :=
  run_sound chk182.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit183 : List (List ℕ) :=
  []

private def chk183 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 31534751745 62738110656 499 499 wit183).isSome = true) := ⟨by decide +kernel⟩

private lemma main183 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 499 499 3 :=
  run_sound chk183.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit184 : List (List ℕ) :=
  []

private def chk184 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 31534751745 62738110656 501 503 wit184).isSome = true) := ⟨by decide +kernel⟩

private lemma main184 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 501 503 3 :=
  run_sound chk184.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit185 : List (List ℕ) :=
  [[358, 267, 515, 70, 253, 59, 54, 288, 11, 5, 2, 3],
  [551, 413, 478, 474, 226, 331, 108, 147, 11, 5, 1, 0]]

private def chk185 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (503, 1)] 15861980127735 31620007770624 505 541 wit185).isSome = true) := ⟨by decide +kernel⟩

private lemma main185 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (503, 1)] 505 541 2 :=
  run_sound chk185.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit186 : List (List ℕ) :=
  [[552, 490, 210, 472, 189, 298, 152, 147, 10, 8, 5, 1]]

private def chk186 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (503, 1)] 15861980127735 31620007770624 541 569 wit186).isSome = true) := ⟨by decide +kernel⟩

private lemma main186 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (503, 1)] 541 569 2 :=
  run_sound chk186.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit187 : List (List ℕ) :=
  [[552, 274, 540, 399, 325, 46, 288, 72, 9, 1],
  [552, 133, 512, 397, 225, 83, 77, 144, 5, 1],
  [552, 542, 71, 103, 116, 363, 296, 288, 10, 8, 9, 1],
  [139, 540, 131, 511, 397, 365, 432, 108, 79, 289, 7, 6]]

private def chk187 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (503, 1)] 15861980127735 31620007770624 569 0 wit187).isSome = true) := ⟨by decide +kernel⟩

private lemma main187 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (503, 1)] 569 0 2 :=
  run_sound chk187.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit188 : List (List ℕ) :=
  []

private def chk188 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 31534751745 62738110656 503 503 wit188).isSome = true) := ⟨by decide +kernel⟩

private lemma main188 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 503 503 3 :=
  run_sound chk188.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit189 : List (List ℕ) :=
  []

private def chk189 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 31534751745 62738110656 505 509 wit189).isSome = true) := ⟨by decide +kernel⟩

private lemma main189 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 505 509 3 :=
  run_sound chk189.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit190 : List (List ℕ) :=
  [[275, 545, 265, 343, 442, 331, 180, 151, 147, 9, 6, 0],
  [552, 550, 207, 346, 471, 224, 30, 292, 10, 8, 5, 4],
  [552, 550, 549, 516, 337, 334, 302, 146, 144, 8, 2, 3]]

private def chk190 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (509, 1)] 16051188638205 31996436434560 511 569 wit190).isSome = true) := ⟨by decide +kernel⟩

private lemma main190 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (509, 1)] 511 569 2 :=
  run_sound chk190.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit191 : List (List ℕ) :=
  [[552, 550, 213, 514, 236, 442, 190, 432, 180, 79, 10, 8, 5, 6, 1, 0],
  [420, 140, 207, 125, 190, 432, 83, 81, 288, 11, 10, 7, 1, 0],
  [420, 416, 242, 506, 370, 432, 296, 290, 288, 10, 8, 5, 9, 7, 4, 2, 6, 1]]

private def chk191 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (509, 1)] 16051188638205 31996436434560 569 0 wit191).isSome = true) := ⟨by decide +kernel⟩

private lemma main191 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1), (509, 1)] 569 0 2 :=
  run_sound chk191.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit192 : List (List ℕ) :=
  []

private def chk192 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 31534751745 62738110656 509 509 wit192).isSome = true) := ⟨by decide +kernel⟩

private lemma main192 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 509 509 3 :=
  run_sound chk192.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit193 : List (List ℕ) :=
  []

private def chk193 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 31534751745 62738110656 511 521 wit193).isSome = true) := ⟨by decide +kernel⟩

private lemma main193 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 511 521 3 :=
  run_sound chk193.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit194 : List (List ℕ) :=
  [[359, 415, 203, 66, 332, 49, 298, 147, 10, 8, 5, 7, 2, 1],
  [212, 540, 203, 196, 86, 43, 288, 11, 7, 3],
  [491, 357, 540, 347, 403, 311, 298, 7, 2, 1]]

private def chk194 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 31534751745 62738110656 521 523 wit194).isSome = true) := ⟨by decide +kernel⟩

private lemma main194 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 521 523 3 :=
  run_sound chk194.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit195 : List (List ℕ) :=
  [[392, 203, 196, 468, 331, 432, 48, 292, 10, 8, 5, 9, 7, 4, 2, 6, 1, 0],
  [271, 262, 195, 190, 49, 151, 10, 8, 1, 0],
  [552, 415, 514, 375, 436, 299, 41, 6, 1, 0],
  [491, 213, 540, 480, 504, 52, 432, 298, 46, 146, 36, 7, 6, 0],
  [551, 544, 71, 129, 190, 51, 295, 42, 10, 9, 2, 1]]

private def chk195 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 31534751745 62738110656 523 547 wit195).isSome = true) := ⟨by decide +kernel⟩

private lemma main195 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 523 547 3 :=
  run_sound chk195.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit196 : List (List ℕ) :=
  [[550, 391, 476, 253, 185, 180, 295, 36, 8, 4],
  [491, 461, 473, 63, 334, 222, 44, 10, 8, 5, 9, 3]]

private def chk196 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 31534751745 62738110656 547 0 wit196).isSome = true) := ⟨by decide +kernel⟩

private lemma main196 : Ext [(3, 2), (5, 1), (7, 1), (463, 2), (467, 1)] 547 0 3 :=
  run_sound chk196.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit197 : List (List ℕ) :=
  []

private def chk197 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (463, 2)] 67526235 134055792 465 467 wit197).isSome = true) := ⟨by decide +kernel⟩

private lemma main197 : Ext [(3, 2), (5, 1), (7, 1), (463, 2)] 465 467 4 :=
  run_sound chk197.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit198 : List (List ℕ) :=
  []

private def chk198 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (463, 2)] 67526235 134055792 469 469 wit198).isSome = true) := ⟨by decide +kernel⟩

private lemma main198 : Ext [(3, 2), (5, 1), (7, 1), (463, 2)] 469 469 4 :=
  run_sound chk198.down (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma g1 : Ext [(3, 2), (5, 1), (7, 1), (463, 1)] 465 469 4 :=
  ext_peel (p := 467) (E := 2) (by norm_num) (by decide) (main159) (main160) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (ext_peel (p := 479) (E := 2) (by norm_num) (by decide) (main28) (main29) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (ext_split (ext_peel (p := 487) (E := 2) (by norm_num) (by decide) (main2) (main3) (fun e he0 heE => by interval_cases e; exacts [main0, main1]) (by decide)) (ext_peel (p := 491) (E := 2) (by norm_num) (by decide) (main6) (main7) (fun e he0 heE => by interval_cases e; exacts [main4, main5]) (by decide))) (ext_split (ext_peel (p := 499) (E := 2) (by norm_num) (by decide) (main10) (main11) (fun e he0 heE => by interval_cases e; exacts [main8, main9]) (by decide)) (ext_split (main12) (main13)))) (ext_split (ext_split (main14) (ext_split (main15) (main16))) (ext_split (main17) (ext_split (main18) (main19))))) (ext_split (ext_split (main20) (main21)) (main22)), ext_split (ext_split (ext_split (main23) (main24)) (ext_split (main25) (main26))) (main27)]) (by decide)) (ext_split (ext_peel (p := 487) (E := 2) (by norm_num) (by decide) (main49) (main50) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (ext_split (ext_peel (p := 491) (E := 2) (by norm_num) (by decide) (main32) (main33) (fun e he0 heE => by interval_cases e; exacts [main30, main31]) (by decide)) (main34)) (ext_split (main35) (ext_split (main36) (main37)))) (ext_split (ext_split (main38) (main39)) (ext_split (main40) (main41)))) (ext_split (ext_split (main42) (main43)) (main44)), ext_split (ext_split (ext_split (main45) (main46)) (main47)) (main48)]) (by decide)) (ext_peel (p := 491) (E := 2) (by norm_num) (by decide) (main66) (main67) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (ext_split (main51) (main52)) (ext_split (main53) (main54))) (ext_split (ext_split (main55) (main56)) (ext_split (main57) (main58)))) (ext_split (ext_split (main59) (main60)) (main61)), ext_split (ext_split (ext_split (main62) (main63)) (main64)) (main65)]) (by decide)))) (ext_split (ext_peel (p := 499) (E := 2) (by norm_num) (by decide) (main81) (main82) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (ext_split (main68) (main69)) (ext_split (main70) (main71))) (ext_split (ext_split (main72) (main73)) (main74))) (ext_split (ext_split (main75) (main76)) (main77)), ext_split (ext_split (main78) (main79)) (main80)]) (by decide)) (ext_split (ext_peel (p := 503) (E := 2) (by norm_num) (by decide) (main93) (main94) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main83) (ext_split (main84) (main85))) (ext_split (main86) (main87))) (ext_split (main88) (main89)), ext_split (ext_split (main90) (main91)) (main92)]) (by decide)) (ext_peel (p := 509) (E := 2) (by norm_num) (by decide) (main104) (main105) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main95) (ext_split (main96) (main97))) (ext_split (main98) (main99))) (ext_split (main100) (main101)), ext_split (main102) (main103)]) (by decide))))) (ext_split (ext_split (ext_peel (p := 521) (E := 2) (by norm_num) (by decide) (main110) (main111) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main106) (main107)) (main108), main109]) (by decide)) (ext_split (ext_peel (p := 523) (E := 2) (by norm_num) (by decide) (main116) (main117) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main112) (main113)) (main114), main115]) (by decide)) (ext_peel (p := 541) (E := 2) (by norm_num) (by decide) (main120) (main121) (fun e he0 heE => by interval_cases e; exacts [main118, main119]) (by decide)))) (main122)), ext_split (ext_split (ext_split (ext_peel (p := 479) (E := 1) (by norm_num) (by decide) (main128) (main129) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main123) (main124)) (ext_split (main125) (main126))) (main127)]) (by decide)) (ext_split (ext_peel (p := 487) (E := 1) (by norm_num) (by decide) (main134) (main135) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main130) (main131)) (main132)) (main133)]) (by decide)) (ext_peel (p := 491) (E := 1) (by norm_num) (by decide) (main140) (main141) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main136) (main137)) (main138)) (main139)]) (by decide)))) (ext_split (ext_peel (p := 499) (E := 1) (by norm_num) (by decide) (main145) (main146) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main142) (main143)) (main144)]) (by decide)) (ext_split (ext_peel (p := 503) (E := 1) (by norm_num) (by decide) (main150) (main151) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main147) (main148)) (main149)]) (by decide)) (ext_peel (p := 509) (E := 1) (by norm_num) (by decide) (main154) (main155) (fun e he0 heE => by interval_cases e; exacts [ext_split (main152) (main153)]) (by decide))))) (ext_split (ext_split (main156) (main157)) (main158))]) (by decide)

private lemma g2 : Ext [(3, 2), (5, 1), (7, 1), (463, 2)] 465 469 4 :=
  ext_peel (p := 467) (E := 1) (by norm_num) (by decide) (main197) (main198) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (ext_peel (p := 479) (E := 1) (by norm_num) (by decide) (main166) (main167) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main161) (main162)) (ext_split (main163) (main164))) (main165)]) (by decide)) (ext_split (ext_peel (p := 487) (E := 1) (by norm_num) (by decide) (main172) (main173) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main168) (main169)) (main170)) (main171)]) (by decide)) (ext_peel (p := 491) (E := 1) (by norm_num) (by decide) (main178) (main179) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main174) (main175)) (main176)) (main177)]) (by decide)))) (ext_split (ext_peel (p := 499) (E := 1) (by norm_num) (by decide) (main183) (main184) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main180) (main181)) (main182)]) (by decide)) (ext_split (ext_peel (p := 503) (E := 1) (by norm_num) (by decide) (main188) (main189) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main185) (main186)) (main187)]) (by decide)) (ext_peel (p := 509) (E := 1) (by norm_num) (by decide) (main192) (main193) (fun e he0 heE => by interval_cases e; exacts [ext_split (main190) (main191)]) (by decide))))) (ext_split (ext_split (main194) (main195)) (main196))]) (by decide)


private lemma gapAll : ∀ e, 0 < e → Ext ([(3, 2), (5, 1), (7, 1)] ++ [(463, e)]) 465 469 4 :=
  ext_all_e (E := 2) (by norm_num) (by decide) (fun e he0 heE => by interval_cases e; exacts [g1, g2])

private lemma link : Closes [(3, 2, true), (5, 1, true), (7, 1, true), (463, 1, false)] 469 4 (10 ^ 21) →
    Closes [(3, 2, true), (5, 1, true), (7, 1, true), (463, 1, false)] 465 4 (10 ^ 21) := by
  intro H xs ys ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
  rcases ys with _ | ⟨⟨q, b⟩, ys⟩
  · simp at hlen
  have hys0 := hys
  simp only [List.foldr_cons] at hys0
  obtain ⟨hq, hq2, hqp, hqodd, hb, hrest⟩ := hys0
  by_cases hbig : 469 ≤ q
  · exact H xs ((q, b) :: ys) ⟨hxs0, by simp only [List.foldr_cons]; exact ⟨hbig, hq2, hqp, hqodd, hb, hrest⟩, hlen⟩
      ⟨hpr, hpw⟩ hlt hW hD
  rcases List.forall₂_cons_left_iff.mp hxs0 with ⟨⟨p0, e0⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1, e1⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2, e2⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p3, e3⟩, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases hs0 with ⟨_, rfl, _, he0⟩
  obtain rfl : e0 = 2 := (he0 rfl).symm
  rcases hs1 with ⟨_, rfl, _, he1⟩
  obtain rfl : e1 = 1 := (he1 rfl).symm
  rcases hs2 with ⟨_, rfl, _, he2⟩
  obtain rfl : e2 = 1 := (he2 rfl).symm
  rcases hs3 with ⟨_, rfl, ha3, _⟩
  exact gapAll e3 ha3 ((q, b) :: ys) (Or.inr (by simpa using (show q < 469 by omega))) hys hlen hpr hpw hlt hW hD

end Erdos470S165L463

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := Erdos470S165L463.link
